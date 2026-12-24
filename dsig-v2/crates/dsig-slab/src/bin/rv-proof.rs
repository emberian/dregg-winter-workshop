// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prove what a RISC-V guest wrote, and check it. The key and the witness are those that `rv-key` and `rv-wit` (`rvlift/lean`) write.
//!
//! ```text
//! rv-proof key   <guest.slcl>                                       print the digest that a receiver registers
//! rv-proof prove <key directory> <witness directory>                write guest.proof beside the witness
//! rv-proof check <guest.slcl> <digest> <output.bin> <guest.proof>   end with 0 where the proof is good
//! ```
//!
//! A proof hides the input. Its randomness is the system's, and without that there is no proof. `--bits standard128` (the default), `common128` or `everyday80` says with which
//! parameters, and `--for <text>` what the proof is for: a proof made for one text is refused for another. Both sides give the same.
//!
//! A receiver takes the digest from whoever it trusts to have derived the key, and never from the prover: a proof under another key is of another program. What it then
//! knows is Lean's `RvLift.Arx.registered_received`: on some private input the guest halts with code 0 having written that output.
//! `check` runs the receivers compiled from Lean, which `RvLift.Arx.hiding_received` is about, and says so; for a key with lookups or
//! Keccak-f calls it runs the ones written in Rust, and says that.

use std::process::ExitCode;

use dsig_binfield::BinZkProfile;
use dsig_binfield::pcs_plan::Destination;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, Receivers, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit_compiled};

const USAGE: &str = "rv-proof key <guest.slcl>
rv-proof prove <key directory> <witness directory> [--bits standard128|common128|everyday80] [--for <text>]
rv-proof check <guest.slcl> <digest> <output.bin> <guest.proof> [--bits ...] [--for <text>]";

fn read(path: &str) -> Result<Vec<u8>, String> {
    std::fs::read(path).map_err(|e| format!("{path}: {e}"))
}

fn key(path: &str) -> Result<LoadedSlabCircuit, String> {
    LoadedSlabCircuit::from_slcl_bytes(&read(path)?).map_err(|e| format!("{path} is not a key: {e:?}"))
}

fn digest(key: &LoadedSlabCircuit) -> String {
    key.digest50().iter().map(|b| format!("{b:02x}")).collect()
}

/// The public words of a guest that wrote `output`: a byte each.
fn public(output: &[u8]) -> Vec<u64> {
    output.iter().map(|&b| u64::from(b)).collect()
}

/// Take the option `name` and its value out of `args`.
fn option(args: &mut Vec<String>, name: &str) -> Result<Option<String>, String> {
    let Some(at) = args.iter().position(|a| a == name) else { return Ok(None) };
    if at + 1 == args.len() {
        return Err(format!("{name} without a value"));
    }
    args.remove(at);
    Ok(Some(args.remove(at)))
}

fn run(mut args: Vec<String>) -> Result<(), String> {
    let profile = match option(&mut args, "--bits")?.as_deref() {
        None | Some("standard128") => BinZkProfile::Standard128,
        Some("common128") => BinZkProfile::Common128,
        Some("everyday80") => BinZkProfile::Everyday80,
        Some(x) => return Err(format!("--bits {x}: standard128, common128 or everyday80")),
    };
    let context = [b"rvlift/guest".to_vec(), option(&mut args, "--for")?.map_or(vec![], |t| format!("/{t}").into_bytes())].concat();
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["key", slcl] => println!("{}", digest(&key(slcl)?)),
        ["prove", keys, wit] => {
            let key = key(&format!("{keys}/guest.slcl"))?;
            let free = read(&format!("{wit}/free.bin"))?;
            let (free, rest) = free.as_chunks::<8>();
            if !rest.is_empty() {
                return Err(format!("{wit}/free.bin is not whole words"));
            }
            let free: Vec<u64> = free.iter().map(|b| u64::from_le_bytes(*b)).collect();
            let io = public(&read(&format!("{wit}/output.bin"))?);
            let w = key.run(&read(&format!("{keys}/guest.slrn"))?, &free).map_err(|e| format!("the witness is not of this key: {e:?}"))?;
            let mut rng = XofRng::from_os().map_err(|e| format!("the system's randomness: {e}"))?;
            let proof = prove_slab_circuit(&key, &io, &w, &context, profile, Destination::Offchain, &mut rng).map_err(|e| format!("no proof: {e:?}"))?.to_bytes();
            let to = format!("{wit}/guest.proof");
            std::fs::write(&to, &proof).map_err(|e| format!("{to}: {e}"))?;
            println!("{to}: {} bytes, under the key {}", proof.len(), digest(&key));
        }
        ["check", slcl, registered, output, proof] => {
            let key = key(slcl)?;
            if !digest(&key).eq_ignore_ascii_case(registered) {
                return Err(format!("another key than the registered one: {}", digest(&key)));
            }
            let proof = SlabCircuitProof::from_bytes(&read(proof)?).ok_or_else(|| format!("{proof} is no proof"))?;
            let ran = verify_slab_circuit_compiled(&key, &public(&read(output)?), &context, profile, Destination::Offchain, &proof)
                .map_err(|e| format!("refused: {e:?}"))?;
            println!("good: on some input the program of this key wrote {output} and ended with 0");
            println!("checked by the receivers {}", match ran {
                Receivers::Lean => "compiled from Lean",
                Receivers::Rust => "written in Rust: this key has lookups or Keccak-f calls, which have none compiled from Lean",
            });
        }
        _ => return Err(USAGE.into()),
    }
    Ok(())
}

fn main() -> ExitCode {
    match run(std::env::args().skip(1).collect()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
