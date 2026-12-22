//! A whole RISC-V guest proved and verified under its key: `rv-key` (rvlift/lean/RvKeyMain.lean)
//! derives the key once per program from the ELF and the plan (`RvLift.Arx.Guest.key`, the key of
//! `RvLift.Arx.rvCanon`) and writes it as `SLCL` bytes; [`dsig_slab::slab_circuit`] proves and
//! verifies under it. A receiver reads the key named by its registered digest and the proof, never
//! the ELF or the plan; `RvLift.Arx.registered_received` is what it then establishes.
//!
//! Two processes, so each side's instructions and memory are its own (scripts/rv_bench.sh):
//! `guest_proves` reads `RV_KEY=<rv-key output directory>` and writes `guest.proof` there;
//! `guest_receives` reads the key and the proof. Both take `RV_TARGET=common128|classical128|
//! everyday80`, `RV_DEST=offchain|chain` and `RV_TRIALS=3`, and print per phase
//! `phase <name> <best seconds>`, then `bytes <proof> <key>`.

use std::time::Instant;

use dsig_binfield::BinTarget;
use dsig_binfield::pcs_plan::Destination;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitTransparentProof, prove_slab_circuit_transparent, verify_slab_circuit_transparent};

const CONTEXT: &[u8] = b"rvlift/guest";

struct Opts {
    dir: String,
    target: BinTarget,
    dest: Destination,
    trials: usize,
}

fn opts() -> Opts {
    let env = |n: &str| std::env::var(n).ok().filter(|v| !v.is_empty());
    Opts {
        dir: env("RV_KEY").expect("RV_KEY=<rv-key output directory>"),
        target: match env("RV_TARGET").as_deref() {
            None | Some("common128") => BinTarget::Common128,
            Some("classical128") => BinTarget::Classical128,
            Some("everyday80") => BinTarget::Everyday80,
            Some(x) => panic!("RV_TARGET={x}"),
        },
        dest: match env("RV_DEST").as_deref() {
            None | Some("offchain") => Destination::Offchain,
            Some("chain") => Destination::Chain,
            Some(x) => panic!("RV_DEST={x}"),
        },
        trials: env("RV_TRIALS").map_or(3, |v| v.parse().expect("trials")).max(1),
    }
}

fn read(dir: &str, name: &str) -> Vec<u8> {
    std::fs::read(format!("{dir}/{name}")).unwrap_or_else(|e| panic!("{dir}/{name}: {e}"))
}

fn timed<T>(best: &mut f64, f: impl FnOnce() -> T) -> T {
    let t = Instant::now();
    let out = f();
    *best = best.min(t.elapsed().as_secs_f64());
    out
}

#[test]
#[ignore = "measurement; run with RV_KEY set"]
fn guest_proves() {
    let o = opts();
    let (slcl, slrn) = (read(&o.dir, "guest.slcl"), read(&o.dir, "guest.slrn"));
    let (mut load, mut witness, mut prove) = (f64::INFINITY, f64::INFINITY, f64::INFINITY);
    for _ in 0..o.trials {
        let circuit = timed(&mut load, || LoadedSlabCircuit::from_slcl_bytes(&slcl).expect("a key"));
        let w = timed(&mut witness, || circuit.run(&slrn, &[]).expect("the witness definitions run"));
        let proof = timed(&mut prove, || {
            let mut rng = XofRng::from_seed([7; 32]);
            prove_slab_circuit_transparent(&circuit, &[], &w, CONTEXT, o.target, o.dest, &mut rng).expect("proves").to_bytes()
        });
        std::fs::write(format!("{}/guest.proof", o.dir), proof).expect("writes the proof");
    }
    println!("phase prover-key-load {load:.6}\nphase witness {witness:.6}\nphase prove {prove:.6}");
}

#[test]
#[ignore = "measurement; run with RV_KEY set, after guest_proves"]
fn guest_receives() {
    let o = opts();
    let (slcl, proof) = (read(&o.dir, "guest.slcl"), read(&o.dir, "guest.proof"));
    let (mut load, mut first, mut again) = (f64::INFINITY, f64::INFINITY, f64::INFINITY);
    let check = |key: &LoadedSlabCircuit, proof: &[u8]| {
        SlabCircuitTransparentProof::from_bytes(proof)
            .is_some_and(|p| verify_slab_circuit_transparent(key, &[], CONTEXT, o.target, o.dest, &p).is_ok())
    };
    for trial in 0..o.trials {
        // the key once, then proofs under it: the first check also derives the wiring's program
        let key = timed(&mut load, || LoadedSlabCircuit::from_slcl_bytes(&slcl).expect("a key"));
        assert!(timed(&mut first, || check(&key, &proof)), "the receiver accepts the proof");
        assert!(timed(&mut again, || check(&key, &proof)), "and accepts it again");
        if trial == 0 {
            let digest: String = key.digest50().iter().map(|b| format!("{b:02x}")).collect();
            let p = SlabCircuitTransparentProof::from_bytes(&proof).expect("a proof");
            println!("key {digest} {} words, {} arx and {} multiplier proofs", key.num_words(), p.arx_proofs.len(), p.mul_proofs.len());
            let mut changed = proof.clone();
            changed[proof.len() / 2] ^= 1;
            assert!(!check(&key, &changed), "one bit of the proof changed");
        }
    }
    println!("phase key-load {load:.6}\nphase receive-first {first:.6}\nphase receive {again:.6}");
    println!("bytes {} {}", proof.len(), slcl.len());
}
