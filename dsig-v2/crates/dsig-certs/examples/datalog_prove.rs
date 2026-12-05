//! End to end for a user program:
//!
//! ```text
//! lean/.lake/build/bin/dsig-emit datalog policy.dl policy.dsig.cbor     # prints both pins
//! cargo run --release -p dsig-certs --example datalog_prove -- \
//!     policy.dsig.cbor <cbor_pin> <manifest_pin> facts.txt 'allow(7, 42)'
//! ```
//!
//! `facts.txt` holds the public EDB, one ground atom per line (`role(7, 1).`; blank lines and
//! `//` comments are skipped). The example proves the goal, verifies the proof, and then checks
//! that the verifier rejects the same proof for a goal with its last argument changed.

use dsig_certs::datalog::{DatalogCircuit, Fact, Program};
use dsig_field::rng::XofRng;

fn ground_atom(p: &Program, text: &str) -> Result<Fact, String> {
    let text = text.trim().trim_end_matches('.').trim();
    let (name, rest) = text.split_once('(').ok_or_else(|| format!("expected `rel(...)`: {text}"))?;
    let args = rest.strip_suffix(')').ok_or_else(|| format!("missing `)`: {text}"))?;
    let args: Vec<u64> = if args.trim().is_empty() {
        Vec::new()
    } else {
        args.split(',').map(|a| a.trim().parse().map_err(|_| format!("not a number: {a}"))).collect::<Result<_, _>>()?
    };
    p.fact(name.trim(), &args)
}

fn pin(hex: &str) -> Result<[u8; 32], String> {
    if hex.len() != 64 {
        return Err("the pin is 64 hex digits".into());
    }
    let mut out = [0u8; 32];
    for (i, b) in out.iter_mut().enumerate() {
        *b = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).map_err(|_| "bad hex in pin".to_string())?;
    }
    Ok(out)
}

fn run(args: &[String]) -> Result<(), String> {
    let [_, desc_path, pin_hex, manifest_pin_hex, facts_path, goal_text] = args else {
        return Err("usage: datalog_prove DESCRIPTOR CBOR_PIN MANIFEST_PIN FACTS GOAL".into());
    };
    let bytes = std::fs::read(desc_path).map_err(|e| format!("{desc_path}: {e}"))?;
    let manifest = std::fs::read_to_string(format!("{desc_path}.dlprog")).map_err(|e| format!("{desc_path}.dlprog: {e}"))?;
    let desc = dsig_certs::pinned::load_user(&bytes, &pin(pin_hex)?).map_err(|e| format!("descriptor: {e:?}"))?;
    let c = DatalogCircuit::load(desc, &manifest, &pin(manifest_pin_hex)?)?;
    let p = c.program();
    let facts = std::fs::read_to_string(facts_path).map_err(|e| format!("{facts_path}: {e}"))?;
    let edb = facts
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with("//"))
        .map(|l| ground_atom(p, l))
        .collect::<Result<Vec<_>, _>>()?;
    let goal = ground_atom(p, goal_text)?;
    // blinding randomness must be fresh and secret: a known seed would undo zero knowledge
    let mut rng = XofRng::from_os().map_err(|e| format!("os randomness: {e}"))?;
    let proof = c.prove(&edb, &goal, &mut rng)?;
    c.verify(&edb, &goal, &proof).map_err(|e| format!("verify: {e:?}"))?;
    println!("proved and verified {goal_text}");
    let arity = p.relations[goal.rel as usize - 1].1;
    if arity == 0 {
        println!("nullary goal: no argument to tamper with");
        return Ok(());
    }
    let mut other = goal.clone();
    other.args[arity - 1] += 1;
    match c.verify(&edb, &other, &proof) {
        Err(e) => println!("tampered goal {other:?} rejected: {e:?}"),
        Ok(()) => return Err("the tampered goal verified".into()),
    }
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if let Err(e) = run(&args) {
        eprintln!("datalog_prove: {e}");
        std::process::exit(1);
    }
}
