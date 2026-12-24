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
//! take `RV_MODE=hiding|transparent`, `RV_TARGET`, `RV_DEST=offchain|chain` and `RV_TRIALS=3`;
//! `guest_receives` takes `RV_RECEIVERS=rust|lean` too ([`Receivers`]). They print per phase `phase <name> <best seconds>`, then `bytes <proof> <key>`. A hiding proof is
//! [`prove_slab_circuit`]'s (`RV_TARGET=everyday80|standard128|common128`); a transparent one shows the
//! witness, the private input with it, and is for guests that have none
//! (`common128|classical128|everyday80`).

use std::time::Instant;

use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::{BinTarget, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, Receivers, SlabCircuitProof, SlabCircuitTransparentProof, prove_slab_circuit, prove_slab_circuit_transparent,
    verify_slab_circuit_by, verify_slab_circuit_transparent_by,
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
    receivers: Receivers,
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
        receivers: match env("RV_RECEIVERS").as_deref() {
            None | Some("rust") => Receivers::Rust,
            Some("lean") => Receivers::Lean,
            Some(x) => panic!("RV_RECEIVERS={x}"),
        },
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

/// The same randomness each time, for tests whose private input is in the repository. A proof that is to hide something
/// draws its own, as [`guest_proves`] does: whoever knows a proof's randomness reads the witness off it.
fn fixed() -> XofRng {
    XofRng::from_seed([7; 32])
}

impl Mode {
    fn prove(&self, key: &LoadedSlabCircuit, io: &[u64], w: &[u64], dest: Destination, mut rng: XofRng) -> Vec<u8> {
        match self {
            Mode::Hiding(p) => prove_slab_circuit(key, io, w, CONTEXT, *p, dest, &mut rng).expect("proves").to_bytes(),
            Mode::Transparent(t) => prove_slab_circuit_transparent(key, io, w, CONTEXT, *t, dest, &mut rng).expect("proves").to_bytes(),
        }
    }

    fn accepts(&self, key: &LoadedSlabCircuit, io: &[u64], dest: Destination, proof: &[u8]) -> bool {
        self.accepts_by(key, io, dest, proof, Receivers::Rust)
    }

    fn accepts_by(&self, key: &LoadedSlabCircuit, io: &[u64], dest: Destination, proof: &[u8], receivers: Receivers) -> bool {
        match self {
            Mode::Hiding(p) => {
                SlabCircuitProof::from_bytes(proof).is_some_and(|x| verify_slab_circuit_by(key, io, CONTEXT, *p, dest, &x, receivers).is_ok())
            }
            Mode::Transparent(t) => SlabCircuitTransparentProof::from_bytes(proof)
                .is_some_and(|x| verify_slab_circuit_transparent_by(key, io, CONTEXT, *t, dest, &x, receivers).is_ok()),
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
    let proof = hiding.prove(&key, &io, &w, Destination::Offchain, fixed());
    println!("{} words, {} output bytes, {} proof bytes", key.num_words(), io.len(), proof.len());
    assert!(hiding.accepts(&key, &io, Destination::Offchain, &proof));
    // every byte of the output is in the statement
    for k in 0..io.len() {
        let mut other = io.clone();
        other[k] ^= 1;
        assert!(!hiding.accepts(&key, &other, Destination::Offchain, &proof), "output byte {k}");
    }
}

/// The commands of the guide (`docs/guide/private-programs.md`): one process proves, and another that has the key, its registered digest, the output and the proof checks.
#[test]
fn the_guides_commands_prove_and_check() {
    let data = |d: &str| format!("{}/tests/data/rvlift/fib/{d}", env!("CARGO_MANIFEST_DIR"));
    let wit = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("rv-proof-{}", std::process::id()));
    std::fs::create_dir_all(&wit).expect("a directory");
    for f in ["free.bin", "output.bin"] {
        std::fs::write(wit.join(f), read(&data("wit"), f)).expect("a copy");
    }
    let (wit, slcl) = (wit.to_str().expect("a path"), format!("{}/guest.slcl", data("key")));
    let run = |args: &[&str]| {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_rv-proof")).args(args).output().expect("runs");
        (out.status.success(), String::from_utf8(out.stdout).expect("text").trim().to_string(), String::from_utf8(out.stderr).expect("text"))
    };
    let (_, digest, _) = run(&["key", &slcl]);
    assert_eq!(digest.len(), 100);
    let (output, proof) = (format!("{wit}/output.bin"), format!("{wit}/guest.proof"));
    let (made, said, why) = run(&["prove", &data("key"), wit, "--bits", "everyday80", "--for", "a test"]);
    assert!(made && said.contains(&digest), "{said}{why}");
    let check = |digest: &str, bits: &str, what: &str| run(&["check", &slcl, digest, &output, &proof, "--bits", bits, "--for", what]);
    let (good, _, why) = check(&digest, "everyday80", "a test");
    assert!(good, "{why}");
    for (digest, bits, what) in [(&*"00".repeat(50), "everyday80", "a test"), (&digest, "standard128", "a test"), (&digest, "everyday80", "another")] {
        assert!(!check(digest, bits, what).0, "{bits}, for {what}");
    }
    let mut other = read(&data("wit"), "output.bin");
    other[0] ^= 1;
    std::fs::write(&output, other).expect("writes");
    assert!(!check(&digest, "everyday80", "a test").0, "another output");
    std::fs::remove_dir_all(wit).expect("removes its own");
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
        let proof = hiding.prove(&key, &io, &w, Destination::Offchain, fixed());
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

/// A guest that writes the picture it drew from a secret seed and secret rules (`rvlift/guests/src/bin/gen_art_show.rs`):
/// the public words are the picture, 32 colours and five planes of 64 x 64 bits, and the only free words are the secret.
#[test]
fn a_picture_is_what_its_proof_states() {
    let dir = |d: &str| format!("{}/tests/data/rvlift/show/{d}", env!("CARGO_MANIFEST_DIR"));
    let key = LoadedSlabCircuit::from_slcl_bytes(&read(&dir("key"), "guest.slcl")).expect("a key");
    let (picture, free) = (public(&read(&dir("wit"), "output.bin")), words(&read(&dir("wit"), "free.bin")));
    assert_eq!((picture.len(), free.len()), (128 + 5 * 512, 5));
    let w = key.run(&read(&dir("key"), "guest.slrn"), &free).expect("the witness definitions run");
    let hiding = Mode::Hiding(BinZkProfile::Standard128);
    let proof = hiding.prove(&key, &picture, &w, Destination::Offchain, fixed());
    println!("{} words, {} proof bytes", key.num_words(), proof.len());
    assert!(hiding.accepts(&key, &picture, Destination::Offchain, &proof));
    assert!(hiding.accepts_by(&key, &picture, Destination::Offchain, &proof, Receivers::Lean));
    // one colour, then one pixel in each plane
    for at in [0, 128, 128 + 512 + 77, 128 + 1024 + 200, 128 + 1536 + 311, 128 + 2560 - 1] {
        let mut other = picture.clone();
        other[at] ^= 1;
        assert!(!hiding.accepts(&key, &other, Destination::Offchain, &proof), "byte {at} of the picture");
        assert!(!hiding.accepts_by(&key, &other, Destination::Offchain, &proof, Receivers::Lean), "byte {at}, the compiled receivers");
    }
    assert!(!hiding.accepts(&key, &picture[1..], Destination::Offchain, &proof), "a picture short of a byte");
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
        let proof = timed(&mut prove, || o.mode.prove(&circuit, &io, &w, o.dest, XofRng::from_os().expect("the system's randomness")));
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
        assert!(timed(&mut first, || o.mode.accepts_by(&key, &io, o.dest, &proof, o.receivers)), "the receiver accepts the proof");
        assert!(timed(&mut again, || o.mode.accepts_by(&key, &io, o.dest, &proof, o.receivers)), "and accepts it again");
        if trial == 0 {
            let digest: String = key.digest50().iter().map(|b| format!("{b:02x}")).collect();
            println!("key {digest} {} words, {} programs", key.num_words(), key.arx_block_count());
            for k in [0, io.len() / 2, io.len() - 1] {
                let mut other = io.clone();
                other[k] ^= 1;
                assert!(!o.mode.accepts_by(&key, &other, o.dest, &proof, o.receivers), "output byte {k} changed");
            }
        }
    }
    println!("phase key-load {load:.6}\nphase receive-first {first:.6}\nphase receive {again:.6}");
    println!("bytes {} {}", proof.len(), slcl.len());
}
