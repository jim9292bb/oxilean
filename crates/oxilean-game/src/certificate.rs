//! Export the proof checked in the browser, including its inferred arguments.
//! The packet uses the ordinary Lean export format with one theorem and
//! references only to the original library. There are no special game rules
//! or tactic invocations for the independent Lean checker to trust.
use super::{decision, ProofLibrary, PROOF_BUDGET};
use oxilean_export::{write_export, ExportDecl, KernelRecords, WriteOptions};
use oxilean_kernel::{ConstantVal, Name, TheoremVal, TypeChecker};
use wasm_bindgen::prelude::*;

#[wasm_bindgen]
impl ProofLibrary {
    /// The only completion gate. The caller selects an exercise, never a
    /// replacement statement. The kernel must type-check every application
    /// in the inlined proof, including specialized automation certificates.
    pub fn certify(&self, problem: u32, candidate: u32) -> Result<String, String> {
        let expected = self.goals.get(&problem).ok_or("Unknown exercise")?;
        let term = self.arena.get(candidate)?;
        if term.range() != 0 {
            return Err("Proof contains unbound variables".into());
        }
        let ok = decision(PROOF_BUDGET, || {
            TypeChecker::new(&self.env).try_check(term, expected)
        })?;
        if !ok {
            return Err("Proof does not have the required type".into());
        }
        let name = Name::str("playerProof");
        let mut dag = KernelRecords::new_exact(self.meta.clone().ok_or("Missing header")?);
        let index = dag.add_decl(&ExportDecl::Theorem(TheoremVal {
            common: ConstantVal {
                name: name.clone(),
                level_params: vec![],
                ty: expected.clone(),
            },
            all: vec![name],
            value: term.clone(),
        }))?;
        let mut data = vec![];
        write_export(&dag.finish(), &[index], WriteOptions::default(), &mut data)
            .map_err(|e| e.to_string())?;
        String::from_utf8(data).map_err(|e| e.to_string())
    }
}
