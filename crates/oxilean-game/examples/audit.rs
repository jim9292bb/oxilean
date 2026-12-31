//! Independently type-check every transformer against the compiled environment.
use oxilean_game::ProofLibrary;
use std::time::Instant;

fn main() -> Result<(), String> {
    let data = std::fs::read(std::env::args().nth(1).ok_or("Pass a compiled library")?)
        .map_err(|e| e.to_string())?;
    let t = Instant::now();
    let lib = ProofLibrary::new(&data)?;
    println!("Loaded {} rules in {:?}", lib.count(), t.elapsed());
    let t = Instant::now();
    let mut errors = Vec::new();
    for i in lib.rule_ids() {
        let now = Instant::now();
        if !lib.audit(i)? {
            errors.push(i);
        }
        if now.elapsed().as_millis() >= 25 {
            println!("{i} {:?}", now.elapsed());
        }
    }
    println!("Verified in {:?}", t.elapsed());
    if errors.is_empty() {
        Ok(())
    } else {
        Err(format!("Invalid rules: {errors:?}"))
    }
}
