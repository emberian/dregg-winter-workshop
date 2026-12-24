//! A whole RISC-V guest proved and verified under its key: `rv-key` (rvlift/lean/RvKeyMain.lean)
//! derives the key once per program from the ELF and the plan (`RvLift.Arx.Guest.key`, the key of
//! `RvLift.Arx.rvCanon`) and writes it as `SLCL` bytes; [`dsig_slab::slab_circuit`] proves and
//! verifies under it. The key's public words are the bytes the guest writes, one a word. Its private
//! input is free words of the witness: `rv-wit` computes them, with the plan's other free words, from
//! the input (`free.bin`), and the bytes written (`output.bin`). A receiver reads the key named by its
//! registered digest, the output and the proof, never the ELF, the plan or the input;
//! `RvLift.Arx.registered_received` is what it then establishes: on some private input the guest halts
//! with code 0 having written that output.
//!
//! Two processes, so each side's instructions and memory are its own (scripts/rv_bench.sh):
//! `guest_proves` reads `RV_KEY=<rv-key output directory>` and `RV_WIT=<rv-wit output directory>` and
//! writes `guest.proof` in the latter; `guest_receives` reads the key, the output and the proof. Both
//! take `RV_MODE=hiding|transparent`, `RV_TARGET`, `RV_DEST=offchain|chain` and `RV_TRIALS=3`, and
//! print per phase `phase <name> <best seconds>`, then `bytes <proof> <key>`. A hiding proof is
//! [`prove_slab_circuit`]'s (`RV_TARGET=everyday80|standard128|common128`); a transparent one shows the
//! witness, the private input with it, and is for guests that have none
//! (`common128|classical128|everyday80`).

use std::time::Instant;

use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::{BinTarget, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitProof, SlabCircuitTransparentProof, prove_slab_circuit, prove_slab_circuit_transparent, verify_slab_circuit,
    verify_slab_circuit_transparent,
};

const CONTEXT: &[u8] = b"rvlift/guest";

enum Mode {
    Hiding(BinZkProfile),
    Transparent(BinTarget),
}

struct Opts {
    key: String,
    wit: String,
    mode: Mode,
    dest: Destination,
    trials: usize,
}

fn opts() -> Opts {
    let env = |n: &str| std::env::var(n).ok().filter(|v| !v.is_empty());
    let target = env("RV_TARGET");
    Opts {
        key: env("RV_KEY").expect("RV_KEY=<rv-key output directory>"),
        wit: env("RV_WIT").expect("RV_WIT=<rv-wit output directory>"),
        mode: match (env("RV_MODE").as_deref(), target.as_deref()) {
            (None | Some("hiding"), None | Some("everyday80")) => Mode::Hiding(BinZkProfile::Everyday80),
            (None | Some("hiding"), Some("standard128")) => Mode::Hiding(BinZkProfile::Standard128),
            (None | Some("hiding"), Some("common128")) => Mode::Hiding(BinZkProfile::Common128),
            (Some("transparent"), None | Some("common128")) => Mode::Transparent(BinTarget::Common128),
            (Some("transparent"), Some("classical128")) => Mode::Transparent(BinTarget::Classical128),
            (Some("transparent"), Some("everyday80")) => Mode::Transparent(BinTarget::Everyday80),
            x => panic!("RV_MODE, RV_TARGET = {x:?}"),
        },
        dest: match env("RV_DEST").as_deref() {
            None | Some("offchain") => Destination::Offchain,
            Some("chain") => Destination::Chain,
            Some(x) => panic!("RV_DEST={x}"),
        },
        trials: env("RV_TRIALS").map_or(3, |v| v.parse().expect("RV_TRIALS")),
    }
}

fn read(dir: &str, name: &str) -> Vec<u8> {
    std::fs::read(format!("{dir}/{name}")).unwrap_or_else(|e| panic!("{dir}/{name}: {e}"))
}

/// The free words of a witness, as `rv-wit` writes them.
fn words(bytes: &[u8]) -> Vec<u64> {
    bytes.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().expect("eight bytes"))).collect()
}

/// The public words of a guest that wrote `output`.
fn public(output: &[u8]) -> Vec<u64> {
    output.iter().map(|&b| u64::from(b)).collect()
}

fn timed<T>(best: &mut f64, f: impl FnOnce() -> T) -> T {
    let t = Instant::now();
    let out = f();
    *best = best.min(t.elapsed().as_secs_f64());
    out
}

impl Mode {
    fn prove(&self, key: &LoadedSlabCircuit, io: &[u64], w: &[u64], dest: Destination, seed: [u8; 32]) -> Vec<u8> {
        let mut rng = XofRng::from_seed(seed);
        match self {
            Mode::Hiding(p) => prove_slab_circuit(key, io, w, CONTEXT, *p, dest, &mut rng).expect("proves").to_bytes(),
            Mode::Transparent(t) => prove_slab_circuit_transparent(key, io, w, CONTEXT, *t, dest, &mut rng).expect("proves").to_bytes(),
        }
    }

    fn accepts(&self, key: &LoadedSlabCircuit, io: &[u64], dest: Destination, proof: &[u8]) -> bool {
        match self {
            Mode::Hiding(p) => {
                SlabCircuitProof::from_bytes(proof).is_some_and(|x| verify_slab_circuit(key, io, CONTEXT, *p, dest, &x).is_ok())
            }
            Mode::Transparent(t) => SlabCircuitTransparentProof::from_bytes(proof)
                .is_some_and(|x| verify_slab_circuit_transparent(key, io, CONTEXT, *t, dest, &x).is_ok()),
        }
    }
}

/// The Fibonacci guest (1.5 million instructions) under the key `scripts/emit-all rvlift/fib-key` derives, proved without
/// showing its run.
#[test]
fn a_guest_proves_its_run_and_shows_what_it_wrote() {
    let dir = |d: &str| format!("{}/tests/data/rvlift/fib/{d}", env!("CARGO_MANIFEST_DIR"));
    let key = LoadedSlabCircuit::from_slcl_bytes(&read(&dir("key"), "guest.slcl")).expect("a key");
    let io = public(&read(&dir("wit"), "output.bin"));
    let w = key.run(&read(&dir("key"), "guest.slrn"), &words(&read(&dir("wit"), "free.bin"))).expect("the witness definitions run");
    let hiding = Mode::Hiding(BinZkProfile::Everyday80);
    let proof = hiding.prove(&key, &io, &w, Destination::Offchain, [7; 32]);
    println!("{} words, {} output bytes, {} proof bytes", key.num_words(), io.len(), proof.len());
    assert!(hiding.accepts(&key, &io, Destination::Offchain, &proof));
    // every byte of the output is in the statement
    for k in 0..io.len() {
        let mut other = io.clone();
        other[k] ^= 1;
        assert!(!hiding.accepts(&key, &other, Destination::Offchain, &proof), "output byte {k}");
    }
}

/// A guest that branches on its secret (`rvlift/guests/src/bin/gen_art_ship.rs`), planned with both arms of each such branch
/// (`rv-arx --forks`; Lean `RvLift.Arx.liftFork_lifts`): two secrets whose runs differ in length are proved under one key,
/// and neither proof shows the other's output.
#[test]
fn one_key_for_both_ways_of_every_branch() {
    let dir = |d: &str| format!("{}/tests/data/rvlift/ship/{d}", env!("CARGO_MANIFEST_DIR"));
    let key = LoadedSlabCircuit::from_slcl_bytes(&read(&dir("key"), "guest.slcl")).expect("a key");
    let slrn = read(&dir("key"), "guest.slrn");
    let hiding = Mode::Hiding(BinZkProfile::Everyday80);
    let runs = ["wit", "wit2"].map(|d| {
        let io = public(&read(&dir(d), "output.bin"));
        let w = key.run(&slrn, &words(&read(&dir(d), "free.bin"))).expect("the witness definitions run");
        let proof = hiding.prove(&key, &io, &w, Destination::Offchain, [7; 32]);
        println!("{d}: {} words, {} output bytes, {} proof bytes", key.num_words(), io.len(), proof.len());
        (io, proof)
    });
    assert_ne!(runs[0].0, runs[1].0);
    for (i, (_, proof)) in runs.iter().enumerate() {
        for (j, (io, _)) in runs.iter().enumerate() {
            assert_eq!(hiding.accepts(&key, io, Destination::Offchain, proof), i == j, "proof {i}, output {j}");
        }
    }
}

#[test]
#[ignore = "measurement; run with RV_KEY and RV_WIT set"]
fn guest_proves() {
    let o = opts();
    let (slcl, slrn) = (read(&o.key, "guest.slcl"), read(&o.key, "guest.slrn"));
    let (free, io) = (words(&read(&o.wit, "free.bin")), public(&read(&o.wit, "output.bin")));
    let (mut load, mut witness, mut prove) = (f64::INFINITY, f64::INFINITY, f64::INFINITY);
    for _ in 0..o.trials {
        let circuit = timed(&mut load, || LoadedSlabCircuit::from_slcl_bytes(&slcl).expect("a key"));
        let w = timed(&mut witness, || circuit.run(&slrn, &free).expect("the witness definitions run"));
        let proof = timed(&mut prove, || o.mode.prove(&circuit, &io, &w, o.dest, [7; 32]));
        std::fs::write(format!("{}/guest.proof", o.wit), proof).expect("writes the proof");
    }
    println!("phase prover-key-load {load:.6}\nphase witness {witness:.6}\nphase prove {prove:.6}");
}

#[test]
#[ignore = "measurement; run with RV_KEY and RV_WIT set, after guest_proves"]
fn guest_receives() {
    let o = opts();
    let (slcl, proof) = (read(&o.key, "guest.slcl"), read(&o.wit, "guest.proof"));
    let io = public(&read(&o.wit, "output.bin"));
    let (mut load, mut first, mut again) = (f64::INFINITY, f64::INFINITY, f64::INFINITY);
    for trial in 0..o.trials {
        // the key once, then proofs under it: the first check also derives the wiring's program
        let key = timed(&mut load, || LoadedSlabCircuit::from_slcl_bytes(&slcl).expect("a key"));
        assert!(timed(&mut first, || o.mode.accepts(&key, &io, o.dest, &proof)), "the receiver accepts the proof");
        assert!(timed(&mut again, || o.mode.accepts(&key, &io, o.dest, &proof)), "and accepts it again");
        if trial == 0 {
            let digest: String = key.digest50().iter().map(|b| format!("{b:02x}")).collect();
            println!("key {digest} {} words, {} programs", key.num_words(), key.arx_block_count());
            for k in [0, io.len() / 2, io.len() - 1] {
                let mut other = io.clone();
                other[k] ^= 1;
                assert!(!o.mode.accepts(&key, &other, o.dest, &proof), "output byte {k} changed");
            }
        }
    }
    println!("phase key-load {load:.6}\nphase receive-first {first:.6}\nphase receive {again:.6}");
    println!("bytes {} {}", proof.len(), slcl.len());
}
