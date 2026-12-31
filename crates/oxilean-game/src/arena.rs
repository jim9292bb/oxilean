//! Ephemeral kernel-expression handles for a tactic frontend.
//!
//! A handle denotes an immutable expression in this session. Indices into
//! the expression pool never name declarations in the library. Type checking
//! always runs on the assembled Expr, with all supplied arguments included.
use super::{decision, metered, ProofLibrary, QUERY_BUDGET};
use oxilean_export::writer::push_json_str;
use oxilean_kernel::{
    expr_util::lift_loose_bvars, instantiate::instantiate_one, BinderInfo, Expr, Level, Literal,
    Name, Node, TypeChecker,
};
use std::collections::HashMap;
use wasm_bindgen::prelude::*;

#[derive(Default)]
pub(super) struct Arena {
    data: Vec<Expr>,
    base: usize,
    keys: HashMap<Expr, Expr>,
    ids: HashMap<Expr, u32>,
}

impl Arena {
    fn store(&mut self, expr: Expr) -> Result<u32, String> {
        if let Some(id) = self.ids.get(&expr) {
            return Ok(*id);
        }
        let id = u32::try_from(self.data.len() + 1).map_err(|e| e.to_string())?;
        if id > 250_000 {
            return Err("Expression pool full".into());
        }
        self.data.push(expr.clone());
        self.ids.insert(expr, id);
        Ok(id)
    }
    // Binder spelling and elaboration annotations are immaterial after
    // elaboration. Keep every universe level, argument and definition.
    fn erase_names(&mut self, e: &Expr) -> Expr {
        if let Some(key) = self.keys.get(e) {
            return key.clone();
        }
        let mut next = |x: &Node| Node::new(self.erase_names(x));
        let key = match e {
            Expr::Pi(_, _, t, b) => {
                Expr::Pi(BinderInfo::Default, Name::anonymous(), next(t), next(b))
            }
            Expr::Lam(_, _, t, b) => {
                Expr::Lam(BinderInfo::Default, Name::anonymous(), next(t), next(b))
            }
            Expr::Let(_, t, v, b) => Expr::Let(Name::anonymous(), next(t), next(v), next(b)),
            Expr::App(f, a) => Expr::App(next(f), next(a)),
            Expr::Proj(n, i, s) => Expr::Proj(n.clone(), *i, next(s)),
            _ => return e.clone(),
        };
        self.keys.insert(e.clone(), key.clone());
        key
    }
    pub(super) fn get(&self, id: u32) -> Result<&Expr, String> {
        self.data
            .get(id.wrapping_sub(1) as usize)
            .ok_or_else(|| "Unknown expression".into())
    }
    fn node(&self, id: u32) -> Result<Node, String> {
        self.get(id).cloned().map(Node::new)
    }
}

fn level(n: u32) -> Result<Level, String> {
    if n > 64 {
        return Err("Universe level out of range".into());
    }
    Ok((0..n).fold(Level::zero(), |l, _| Level::succ(l)))
}

fn quoted(text: &str) -> String {
    let mut result = String::new();
    push_json_str(&mut result, text);
    result
}

#[wasm_bindgen]
impl ProofLibrary {
    /// Keep immutable module handles when starting new proofs.
    pub fn freeze(&mut self) {
        self.arena.base = self.arena.data.len();
        self.arena.keys.clear();
    }
    /// Discard the last proof without rebuilding the library index.
    pub fn reset(&mut self) {
        let a = &mut self.arena;
        for expr in a.data.drain(a.base..) {
            a.ids.remove(&expr);
        }
        a.keys.clear();
    }
    /// A structural index key for elaborated expressions. This is a
    /// candidate selector; it never substitutes for a kernel check.
    pub fn key(&mut self, id: u32) -> Result<u32, String> {
        let e = self.arena.get(id)?.clone();
        let key = self.arena.erase_names(&e);
        self.arena.store(key)
    }
    /// Independent type of the specified exercise, fixed by the module.
    pub fn goal(&mut self, problem: u32) -> Result<u32, String> {
        let ty = self.goals.get(&problem).ok_or("Unknown exercise")?;
        self.arena.store(ty.clone())
    }
    /// The conclusion followed by the premise types of a closed rule. The
    /// arity selects a prefix of nondependent premise binders.
    pub fn schema(&mut self, id: u32, count: u32) -> Result<Vec<u32>, String> {
        let r = self.rules.get(&id).ok_or("Unknown rule")?;
        let mut ty = &r.common.ty;
        let mut ids = vec![0];
        for _ in 0..count {
            let Expr::Pi(_, _, arg, body) = ty else {
                return Err("Missing premise".into());
            };
            if body.range() != 0 {
                return Err("Dependent premise".into());
            }
            ids.push(self.arena.store((**arg).clone())?);
            ty = body;
        }
        ids[0] = self.arena.store(ty.clone())?;
        Ok(ids)
    }
    /// Apply the actual transformer to subproofs, in order. The transformer
    /// is inlined: the proof contains no references to the rule collection.
    pub fn apply(&mut self, id: u32, args: &[u32]) -> Result<u32, String> {
        let mut expr = self.rules.get(&id).ok_or("Unknown rule")?.value.clone();
        for arg in args {
            expr = Expr::App(Node::new(expr), self.arena.node(*arg)?);
        }
        self.arena.store(expr)
    }
    /// Decompose a single node. Child positions are expression handles.
    /// Names and universe levels refer to the original Lean expressions.
    pub fn inspect(&mut self, id: u32) -> Result<String, String> {
        let e = self.arena.get(id)?.clone();
        let mut child = |e: &Node| self.arena.store((**e).clone());
        Ok(match &e {
            Expr::BVar(i) => format!(r#"["bvar",{i}]"#),
            Expr::Sort(l) => format!(r#"["sort",{}]"#, l.to_nat().unwrap_or(u32::MAX)),
            Expr::Lit(Literal::Nat(n)) => format!(r#"["nat","{n}"]"#),
            Expr::Lit(Literal::Str(s)) => format!(r#"["str",{}]"#, quoted(s)),
            Expr::Const(n, levels) => {
                let ls: Vec<_> = levels
                    .iter()
                    .map(|l| l.to_nat().unwrap_or(u32::MAX))
                    .collect();
                format!(r#"["const",{},{ls:?}]"#, quoted(&n.to_string()))
            }
            Expr::App(f, a) => format!(r#"["app",{},{}]"#, child(f)?, child(a)?),
            Expr::Pi(b, n, t, v) | Expr::Lam(b, n, t, v) => {
                let kind = if e.is_pi() { "pi" } else { "lam" };
                format!(
                    r#"["{kind}",{},{},{},{}]"#,
                    quoted(&n.to_string()),
                    child(t)?,
                    child(v)?,
                    *b as u8
                )
            }
            Expr::Let(n, t, v, b) => format!(
                r#"["let",{},{},{},{}]"#,
                quoted(&n.to_string()),
                child(t)?,
                child(v)?,
                child(b)?
            ),
            Expr::Proj(n, i, v) => {
                format!(r#"["proj",{},{i},{}]"#, quoted(&n.to_string()), child(v)?)
            }
            Expr::FVar(_) => return Err("Unexpected free variable".into()),
        })
    }
    /// A bound variable, with de Bruijn index zero denoting the most recent binder.
    pub fn bound(&mut self, index: u32) -> Result<u32, String> {
        if index > 4096 {
            return Err("Bound variable out of range".into());
        }
        self.arena.store(Expr::BVar(index))
    }
    /// Build a natural number literal.
    pub fn natural(&mut self, n: u32) -> Result<u32, String> {
        self.arena.store(Expr::Lit(Literal::nat(u64::from(n))))
    }
    /// Reference a symbol already available in the pinned environment.
    pub fn symbol(&mut self, name: &str, levels: &[u32]) -> Result<u32, String> {
        let n = Name::from_str(name);
        let c = self
            .env
            .find(&n)
            .ok_or_else(|| format!("Unknown constant {name}"))?;
        if levels.len() != c.level_params().len() {
            return Err("Invalid level count".into());
        }
        self.arena.store(Expr::Const(
            n,
            levels
                .iter()
                .copied()
                .map(level)
                .collect::<Result<_, _>>()?,
        ))
    }
    /// Construct a sort.
    pub fn sort(&mut self, n: u32) -> Result<u32, String> {
        self.arena.store(Expr::Sort(level(n)?))
    }
    /// Function application.
    pub fn app(&mut self, f: u32, arg: u32) -> Result<u32, String> {
        self.arena
            .store(Expr::App(self.arena.node(f)?, self.arena.node(arg)?))
    }
    /// A dependent function (pi = false) or dependent function type (pi = true).
    pub fn bind(
        &mut self,
        pi: bool,
        name: &str,
        ty: u32,
        body: u32,
        info: u8,
    ) -> Result<u32, String> {
        let bi = match info {
            0 => BinderInfo::Default,
            1 => BinderInfo::Implicit,
            2 => BinderInfo::StrictImplicit,
            3 => BinderInfo::InstImplicit,
            _ => return Err("Unknown binder kind".into()),
        };
        let ctor = if pi { Expr::Pi } else { Expr::Lam };
        self.arena.store(ctor(
            bi,
            Name::str(name),
            self.arena.node(ty)?,
            self.arena.node(body)?,
        ))
    }
    /// A local definition.
    pub fn define(&mut self, name: &str, ty: u32, value: u32, body: u32) -> Result<u32, String> {
        self.arena.store(Expr::Let(
            Name::str(name),
            self.arena.node(ty)?,
            self.arena.node(value)?,
            self.arena.node(body)?,
        ))
    }
    /// Capture-avoiding substitution for de Bruijn variable zero.
    pub fn instantiate(&mut self, body: u32, arg: u32) -> Result<u32, String> {
        let e = instantiate_one(self.arena.get(body)?, self.arena.get(arg)?);
        self.arena.store(e)
    }
    /// Weaken a term when passing under additional binders.
    pub fn lift(&mut self, id: u32, count: u32, offset: u32) -> Result<u32, String> {
        if count > 4096 {
            return Err("Too many binders".into());
        }
        let e = lift_loose_bvars(self.arena.get(id)?, count, offset);
        self.arena.store(e)
    }
    /// Infer a closed expression's type, returning zero on a type error.
    pub fn infer(&mut self, id: u32) -> Result<u32, String> {
        let e = self.arena.get(id)?;
        if e.range() != 0 {
            return Ok(0);
        }
        let Some(ty) = metered(QUERY_BUDGET, || {
            TypeChecker::new(&self.env).infer_type(e).ok()
        })?
        else {
            return Ok(0);
        };
        self.arena.store(ty)
    }
    /// Kernel definitional equality on closed terms.
    pub fn equivalent(&self, a: u32, b: u32) -> Result<bool, String> {
        let a = self.arena.get(a)?;
        let b = self.arena.get(b)?;
        decision(QUERY_BUDGET, || {
            a.range() == 0 && b.range() == 0 && TypeChecker::new(&self.env).is_def_eq(a, b)
        })
    }
    /// Check a fully assembled expression against a closed candidate type.
    pub fn checks(&self, value: u32, ty: u32) -> Result<bool, String> {
        let v = self.arena.get(value)?;
        let t = self.arena.get(ty)?;
        decision(QUERY_BUDGET, || {
            t.range() == 0 && v.range() == 0 && TypeChecker::new(&self.env).try_check(v, t)
        })
    }
    /// Test a specific loose de Bruijn variable, including underneath binders.
    pub fn depends(&self, expr: u32, index: u32) -> Result<bool, String> {
        if index > 4096 {
            return Err("Variable out of range".into());
        }
        Ok(oxilean_kernel::expr_util::has_loose_bvar(
            self.arena.get(expr)?,
            index,
        ))
    }
    /// Return the universe arity, or -1 for an unknown constant.
    pub fn universes(&self, name: &str) -> i32 {
        self.env
            .find(&Name::from_str(name))
            .and_then(|c| i32::try_from(c.level_params().len()).ok())
            .unwrap_or(-1)
    }
    /// Unfold only an actual definition with these level arguments.
    /// Theorems and opaque values cannot be opened by a player.
    pub fn definition(&mut self, id: u32) -> Result<u32, String> {
        let Expr::Const(name, levels) = self.arena.get(id)? else {
            return Ok(0);
        };
        let Some(oxilean_kernel::ConstantInfo::Definition(d)) = self.env.find(name) else {
            return Ok(0);
        };
        let body = oxilean_kernel::instantiate::instantiate_type_lparams(
            &d.value,
            &d.common.level_params,
            levels,
        );
        self.arena.store(body)
    }
    /// Rebuild a projection after abstracting part of its argument.
    pub fn project(&mut self, original: u32, arg: u32) -> Result<u32, String> {
        let Expr::Proj(n, i, _) = self.arena.get(original)? else {
            return Err("Expected projection".into());
        };
        self.arena
            .store(Expr::Proj(n.clone(), *i, self.arena.node(arg)?))
    }
}
