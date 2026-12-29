//! Read theorem declarations on stdin and export their checked proof terms as JSON.
//! Run with `cargo run -p oxilean-elab --example proof_dump < proofs.lean`.
//! The optional `--classical` flag includes the classical prelude proofs for replay.

use oxilean_elab::frontend::{
    elaborate_source, export_proof, proof_environment, DeclStatus, FrontendOptions,
};
use oxilean_kernel::Name;
use serde_json::json;
use std::io::Read;

fn main() -> Result<(), String> {
    let mut source = String::new();
    std::io::stdin()
        .read_to_string(&mut source)
        .map_err(|e| e.to_string())?;
    let mut env = proof_environment()?;
    let mut opts = FrontendOptions::default();
    opts.build_tactic_proofs = true;
    opts.timing = false;
    let mut names = Vec::new();
    if std::env::args().skip(1).any(|a| a == "--classical") {
        names.extend(["Classical.em", "Classical.not_not", "not_not"].map(Name::str));
    }
    let file = elaborate_source(&source, &mut env, &opts);
    if !file.diagnostics.is_empty() {
        return Err(file
            .diagnostics
            .iter()
            .map(|d| d.message.clone())
            .collect::<Vec<_>>()
            .join("\n"));
    }
    for d in file.decls {
        if d.status != DeclStatus::Checked
            || !d.admitted.is_empty()
            || !d.unverified_deps.is_empty()
        {
            return Err(format!("unverified declaration: {:?}", d.name));
        }
        names.push(d.kernel_name.ok_or("missing declaration name")?);
    }
    let mut proofs = Vec::new();
    for name in names {
        let c = env.find(&name).ok_or("missing declaration")?;
        if !c.is_theorem() {
            return Err(format!("{name} is not a theorem"));
        }
        let proof = export_proof(&env, c.ty(), c.value().ok_or("missing proof term")?)?;
        proofs.push(
            json!({"name":name.to_string(),"ty":proof.ty,"term":proof.term,"axioms":proof.axioms}),
        );
    }
    println!("{}", json!(proofs));
    Ok(())
}
