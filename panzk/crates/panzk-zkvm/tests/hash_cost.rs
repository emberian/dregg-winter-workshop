//! What one hash compression costs on the slab prover, in the hiding mode its consumers prove in
//! (`BinZkProfile::Everyday80`, as `solana_lattice_term.rs` proves the lattice hash).
//!
//! Each case proves `N` independent compressions in one proof for every `N` in [`SIZES`] and
//! prints one line per `N` (prove and verify time, proof bytes, committed bits, rows, the slab
//! table's size) and one slope line per pair of sizes, `(t(N2) - t(N1)) / (N2 - N1)`, so the fixed
//! cost of the commitment and the opening cancels. Prove and verify times are the best of [`REPS`].
//!
//! * BLAKE3, SHA-256, SHA-512: the circuits `PanZk.HashCost.{blake3,sha256,sha512}Bench N`
//!   (`panzk/lean/PanZk/HashCost.lean`), `N` copies of the rows the consumers use
//!   (`Blake3Slab.compressRows`, `Sha256Slab.compressRows`, `WordProg.compile Sha512.compressProg`),
//!   each copy reading its own input words; `blake3Bench_sound`, `sha256Bench_sound` and
//!   `sha512Bench_sound` say every copy computes the compression function. The witness is solved
//!   from the rows (`CompiledWordWitness`) on random inputs, except that compression 0 hashes a
//!   known message whose output the emitter computed with the Lean specification and which this
//!   test also checks against the `blake3` crate and the FIPS 180-2 `"abc"` digests. Committed
//!   bits are the circuit's words times 64.
//! * Keccak-p\[1600\]: `KeccakCo` (the GKR coprocessor of `dsig-slab`) on its own segment of `N`
//!   permutations under `ZkSlabProver::commit_uniform` / `run_hidden` / `open_uniform`, as its
//!   `hidden_tests` run it, for `Variant::TurboShake12` and `Variant::Keccak24`. Committed bits are
//!   the segment, `2 x 2048` per permutation.
//!
//! * After: `ArxCo` (`dsig_slab::arx`) on its own segment of `N` runs of the Lean-emitted
//!   add-rotate-xor program of the compression (`dsig-slab/descriptors/{blake3,sha256,sha512}_compress.arxp`,
//!   Lean `Blake3Arx.prog_eval`, `Sha256Arx.prog_eval`, `Sha512Arx.prog_eval`), under the same
//!   hiding run as `KeccakCo`, on random inputs; run 0 hashes the same known message as the
//!   circuits' compression 0, checked against the same references. Committed bits are the segments:
//!   per run, the inputs, carries, AND values and outputs in two power-of-two sub-slots
//!   (`ArxCo::segments`; BLAKE3 8,192 + 4,096, SHA-256 16,384 + 8,192, SHA-512 one 65,536).
//!
//! Each hash has one function per mode (`blake3_before` and `blake3_after`, ...), called from the
//! same test over the same sizes and printed by [`report`].
//!
//! The circuits are tens of megabytes and are not committed. On a quiet machine:
//!
//! ```sh
//! (cd panzk/lean && lake exe panzk-hash-cost-emit "$DIR")
//! HASH_COST_DIR="$DIR" DSIG_THREADS=16 cargo test --locked -p panzk-zkvm --test hash_cost -- \
//!     --ignored --nocapture --test-threads=1
//! ```
use std::collections::HashMap;
use std::time::Instant;

use dsig_binfield::{BinTranscript, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_slab::Layout;
use dsig_slab::arx::{ArxCo, ArxProgram};
use dsig_slab::hidden::{Coprocessor, HiddenProof};
use dsig_slab::keccak::{KeccakCo, Variant};
use dsig_slab::slab_circuit::{LoadedSlabCircuit, prove_slab_circuit, verify_slab_circuit};
use dsig_slab::zk::{ZkSlabError, ZkSlabProver, ZkSlabVerifier, ZkUniformOpening};
use panzk_zkvm::simd_jit::CompiledWordWitness;

/// Compressions per proof.
const SIZES: [usize; 3] = [16, 64, 256];
/// Runs per proof of the BLAKE3 coprocessor, one size beyond the circuits'.
const BLAKE3_AFTER_SIZES: [usize; 4] = [16, 64, 256, 1024];
const BLAKE3_ARXP: &[u8] = include_bytes!("../../../../dsig-v2/crates/dsig-slab/descriptors/blake3_compress.arxp");
const SHA256_ARXP: &[u8] = include_bytes!("../../../../dsig-v2/crates/dsig-slab/descriptors/sha256_compress.arxp");
const SHA512_ARXP: &[u8] = include_bytes!("../../../../dsig-v2/crates/dsig-slab/descriptors/sha512_compress.arxp");
/// Provings per size; the best time is reported.
const REPS: usize = 3;
const PROFILE: BinZkProfile = BinZkProfile::Everyday80;
const CONTEXT: &[u8] = b"panzk-zkvm/tests/hash_cost";

/// One proof of `n` compressions.
struct Cost {
    n: usize,
    prove_ms: f64,
    verify_ms: f64,
    proof_bytes: usize,
    committed_bits: usize,
    /// AND rows of the circuit (`None` for a coprocessor without rows).
    rows: Option<usize>,
    table_bits: usize,
    witness_ms: f64,
}

fn machine() -> String {
    format!(
        "threads {:?}, DSIG_THREADS {:?}",
        std::thread::available_parallelism().map(|n| n.get()).ok(),
        std::env::var("DSIG_THREADS").ok()
    )
}

/// One line per size, then one slope line per consecutive pair of sizes.
fn report(hash: &str, mode: &str, costs: &[Cost]) {
    for c in costs {
        println!(
            "hash_cost {hash} {mode} N={}: prove {:.1} ms, verify {:.1} ms, proof {} B, committed {} bits \
             ({:.0} bits/compression), rows {}, table 2^{} bits, witness {:.1} ms | {}",
            c.n,
            c.prove_ms,
            c.verify_ms,
            c.proof_bytes,
            c.committed_bits,
            c.committed_bits as f64 / c.n as f64,
            c.rows.map_or_else(|| "-".to_string(), |r| r.to_string()),
            c.table_bits,
            c.witness_ms,
            machine()
        );
    }
    for w in costs.windows(2) {
        let (a, b) = (&w[0], &w[1]);
        let dn = (b.n - a.n) as f64;
        println!(
            "hash_cost {hash} {mode} slope N={}->{}: prove {:.2} us/compression, verify {:.3} us/compression, \
             proof {:.2} B/compression, committed {:.0} bits/compression",
            a.n,
            b.n,
            (b.prove_ms - a.prove_ms) * 1e3 / dn,
            (b.verify_ms - a.verify_ms) * 1e3 / dn,
            (b.proof_bytes as f64 - a.proof_bytes as f64) / dn,
            (b.committed_bits as f64 - a.committed_bits as f64) / dn,
        );
    }
}

/// The vector `panzk-hash-cost-emit` writes beside a circuit.
struct Vector {
    mask: u64,
    inputs: Vec<usize>,
    fixed: Vec<(usize, u64)>,
    outputs: Vec<(usize, u64)>,
}

fn vector(bytes: &[u8]) -> Vector {
    let words: Vec<u64> = bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
    let mut at = 0usize;
    let mut next = || {
        at += 1;
        words[at - 1]
    };
    let mask = next();
    let inputs = (0..next()).map(|_| next() as usize).collect();
    let fixed = (0..next()).map(|_| (next() as usize, next())).collect();
    let outputs = (0..next()).map(|_| (next() as usize, next())).collect();
    assert_eq!(at, words.len(), "trailing words in the vector");
    Vector { mask, inputs, fixed, outputs }
}

fn emitted(name: &str, n: usize) -> (LoadedSlabCircuit, Vector) {
    let dir = std::env::var("HASH_COST_DIR").expect("HASH_COST_DIR: the directory `lake exe panzk-hash-cost-emit` wrote");
    let slbc = std::fs::read(format!("{dir}/hash_cost_{name}_{n}.slbc")).unwrap();
    let vec = std::fs::read(format!("{dir}/hash_cost_{name}_{n}.vec")).unwrap();
    (LoadedSlabCircuit::from_slbc_bytes(&slbc).unwrap(), vector(&vec))
}

/// Solve, check, prove and verify the emitted bench circuit `hash_cost_{name}_{n}`. Returns the
/// cost and compression 0's output words as the specification computed them.
fn slbc_cost(name: &str, n: usize, seed: u8) -> (Cost, Vec<u64>) {
    let (circuit, v) = emitted(name, n);
    let mut rng = XofRng::from_seed([seed; 32]);
    let mut values: Vec<u64> = v.inputs.iter().map(|_| rng.next_u64() & v.mask).collect();
    let pos: HashMap<usize, usize> = v.inputs.iter().enumerate().map(|(k, &w)| (w, k)).collect();
    for &(w, x) in &v.fixed {
        values[pos[&w]] = x;
    }

    let t = Instant::now();
    let solver = CompiledWordWitness::compile(circuit.word_system(), &v.inputs).unwrap();
    let mut witness = solver.eval_1_vec(&values);
    witness.truncate(circuit.num_words());
    let witness_ms = t.elapsed().as_secs_f64() * 1e3;
    for &(w, x) in &v.outputs {
        assert_eq!(witness[w] & v.mask, x, "{name} x {n}: compression 0 output word {w}");
    }
    let io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
    circuit.check_witness(&io, &witness).unwrap();

    let mut prove_ms = f64::MAX;
    let mut verify_ms = f64::MAX;
    let mut proof_bytes = 0;
    for _ in 0..REPS {
        let t = Instant::now();
        let proof = prove_slab_circuit(&circuit, &io, &witness, CONTEXT, PROFILE, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
        prove_ms = prove_ms.min(t.elapsed().as_secs_f64() * 1e3);
        let t = Instant::now();
        verify_slab_circuit(&circuit, &io, CONTEXT, PROFILE, dsig_binfield::Destination::Offchain, &proof).unwrap();
        verify_ms = verify_ms.min(t.elapsed().as_secs_f64() * 1e3);
        proof_bytes = proof.byte_len();
    }
    let table_bits = circuit.build_plan(&io).unwrap().layout.bit_vars();
    let cost = Cost {
        n,
        prove_ms,
        verify_ms,
        proof_bytes,
        committed_bits: circuit.num_words() * 64,
        rows: Some(circuit.word_system().num_rows()),
        table_bits,
        witness_ms,
    };
    (cost, v.outputs.iter().map(|&(_, x)| x).collect())
}

/// The digest words of a big-endian hex string.
fn be_words(hex: &str, bytes_per_word: usize) -> Vec<u64> {
    let bytes: Vec<u8> = (0..hex.len()).step_by(2).map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap()).collect();
    bytes.chunks(bytes_per_word).map(|c| c.iter().fold(0u64, |acc, &b| acc << 8 | b as u64)).collect()
}

/// `Blake3Slab.compressRows` per compression; compression 0 is the root chunk of the 64 bytes
/// `0 .. 63`, whose first eight output words are its BLAKE3 hash.
fn blake3_before(n: usize) -> Cost {
    let (cost, out) = slbc_cost("blake3", n, 0x31);
    let message: Vec<u8> = (0u8..64).collect();
    let words: Vec<u64> =
        blake3::hash(&message).as_bytes().chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap()) as u64).collect();
    assert_eq!(out[..8], words[..], "BLAKE3 of 0..63");
    cost
}

/// `Sha256Slab.compressRows` per compression; compression 0 is SHA-256 of `"abc"`.
fn sha256_before(n: usize) -> Cost {
    let (cost, out) = slbc_cost("sha256", n, 0x32);
    assert_eq!(out, be_words("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", 4));
    cost
}

/// `WordProg.compile Sha512.compressProg` per compression; compression 0 is SHA-512 of `"abc"`.
fn sha512_before(n: usize) -> Cost {
    let (cost, out) = slbc_cost("sha512", n, 0x35);
    assert_eq!(
        out,
        be_words(
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a\
             2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f",
            8
        )
    );
    cost
}

/// Commit, run `co` hidden and open, retrying on the general-position check.
fn prove_hidden<C: Coprocessor>(
    layout: &Layout,
    words: &[u64],
    shapes: &[Vec<Vec<usize>>],
    co: &C,
    rng: &mut XofRng,
) -> (HiddenProof<C::Proof>, ZkUniformOpening)
where
    C::Error: std::fmt::Debug,
{
    for _ in 0..16 {
        let mut t = BinTranscript::new(CONTEXT);
        let mut p = ZkSlabProver::commit_uniform(layout.clone(), words, shapes, CONTEXT, PROFILE, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), rng, &mut t).unwrap();
        let proof = p.run_hidden(co, rng, &mut t).unwrap();
        match p.open_uniform(&mut t) {
            Ok(opening) => return (proof, opening),
            Err(ZkSlabError::GeneralPosition) => continue,
            Err(e) => panic!("opening: {e:?}"),
        }
    }
    panic!("general-position retries exhausted");
}

/// Prove and verify `co`, the only coprocessor of `layout`, on `words` in the hiding mode; best
/// of [`REPS`]. Committed bits are the layout's segments (the slab table is `2^table_bits`).
fn hidden_cost<C: Coprocessor>(
    layout: &Layout,
    words: &[u64],
    co: &C,
    n: usize,
    witness_ms: f64,
    inner_bytes: impl Fn(&C::Proof) -> usize,
) -> Cost
where
    C::Error: std::fmt::Debug,
{
    let shapes = vec![co.hidden_shape(layout).mask_shape()];
    let mut rng = XofRng::from_seed([0x4C; 32]);
    let mut prove_ms = f64::MAX;
    let mut verify_ms = f64::MAX;
    let mut proof_bytes = 0;
    for _ in 0..REPS {
        let t = Instant::now();
        let (proof, opening) = prove_hidden(layout, words, &shapes, co, &mut rng);
        prove_ms = prove_ms.min(t.elapsed().as_secs_f64() * 1e3);
        let t = Instant::now();
        let mut vt = BinTranscript::new(CONTEXT);
        let mut v = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &opening, CONTEXT, PROFILE, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut vt).unwrap();
        v.run_hidden(co, &proof, &mut vt).unwrap();
        v.finish_uniform(&opening, &mut vt).unwrap();
        verify_ms = verify_ms.min(t.elapsed().as_secs_f64() * 1e3);
        proof_bytes = inner_bytes(proof.inner()) + proof.added_bytes() + opening.byte_len();
    }
    Cost {
        n,
        prove_ms,
        verify_ms,
        proof_bytes,
        committed_bits: layout.committed_data_bits(),
        rows: None,
        table_bits: layout.bit_vars(),
        witness_ms,
    }
}

/// `KeccakCo` on a segment of `n` permutations of random states.
fn keccak_before(variant: Variant, n: usize) -> Cost {
    let rounds = match variant {
        Variant::TurboShake12 => 12,
        Variant::Keccak24 => 24,
        Variant::Keccak24Checkpointed => unreachable!("KeccakCo refuses a committed midpoint"),
    };
    let layout = Layout::new(&[("k", KeccakCo::vars(n))]).unwrap();
    let seg = layout.id("k").unwrap();
    let co = KeccakCo { variant, seg, instances: n };
    let range = layout.word_range(seg);
    let half = range.len() / 2;
    let stride = half / n;
    let mut rng = XofRng::from_seed([0x4B; 32]);
    let mut words = vec![0u64; layout.words()];
    let t = Instant::now();
    for i in 0..n {
        let mut state: [u64; 25] = core::array::from_fn(|_| rng.next_u64());
        words[range.start + i * stride..][..25].copy_from_slice(&state);
        dsig_field::keccak::keccak_p(&mut state, rounds);
        words[range.start + half + i * stride..][..25].copy_from_slice(&state);
    }
    let witness_ms = t.elapsed().as_secs_f64() * 1e3;
    hidden_cost(&layout, &words, &co, n, witness_ms, |p| p.to_bytes().len())
}

/// `ArxCo` on the segments of `n` runs of `program`: run 0 on `first`, the others on random inputs.
/// Returns the cost and run 0's outputs.
fn arx_after(program: &[u8], n: usize, first: &[u64]) -> (Cost, Vec<u64>) {
    let p = ArxProgram::from_bytes(program).unwrap();
    let segments = ArxCo::segments(&p, "arx", n);
    let named: Vec<(&str, usize)> = segments.iter().map(|(s, v)| (s.as_str(), *v)).collect();
    let layout = Layout::new(&named).unwrap();
    let co = ArxCo::in_layout(&p, &layout, "arx", n).unwrap();
    let mask = if p.width == 64 { u64::MAX } else { (1u64 << p.width) - 1 };
    let mut rng = XofRng::from_seed([0x41; 32]);
    let mut inputs: Vec<Vec<u64>> = (0..n).map(|_| (0..p.inputs).map(|_| rng.next_u64() & mask).collect()).collect();
    inputs[0] = first.to_vec();
    let mut words = vec![0u64; layout.words()];
    let t = Instant::now();
    co.fill(&layout, &inputs, &mut words);
    let witness_ms = t.elapsed().as_secs_f64() * 1e3;
    let out = p.outputs_of(first);
    (hidden_cost(&layout, &words, &co, n, witness_ms, |proof| proof.to_bytes().len()), out)
}

/// BLAKE3 IV words.
const BLAKE3_IV: [u64; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];

/// `blake3_compress.arxp` per compression; run 0 is the root chunk of the 64 bytes `0 .. 63`
/// (chaining value, block, counter low and high, block length, flags).
fn blake3_after(n: usize) -> Cost {
    let message: Vec<u8> = (0u8..64).collect();
    let mut first = BLAKE3_IV.to_vec();
    first.extend(message.chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap()) as u64));
    first.extend([0, 0, 64, 1 | 2 | 8]);
    let (cost, out) = arx_after(BLAKE3_ARXP, n, &first);
    let words: Vec<u64> =
        blake3::hash(&message).as_bytes().chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap()) as u64).collect();
    assert_eq!(out[..8], words[..], "BLAKE3 of 0..63");
    cost
}

/// The initial hash value `h0`, then the block of `"abc"` padded, as words of `bytes_per_word` bytes.
fn abc_inputs(h0: &str, bytes_per_word: usize) -> Vec<u64> {
    let mut v = be_words(h0, bytes_per_word);
    v.push(0x6162_6380u64 << (8 * (bytes_per_word - 4)));
    v.extend([0u64; 14]);
    v.push(0x18);
    v
}

/// `sha256_compress.arxp` per compression; run 0 is SHA-256 of `"abc"`.
fn sha256_after(n: usize) -> Cost {
    let first = abc_inputs("6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19", 4);
    let (cost, out) = arx_after(SHA256_ARXP, n, &first);
    assert_eq!(out, be_words("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", 4));
    cost
}

/// `sha512_compress.arxp` per compression; run 0 is SHA-512 of `"abc"`.
fn sha512_after(n: usize) -> Cost {
    let first = abc_inputs(
        "6a09e667f3bcc908bb67ae8584caa73b3c6ef372fe94f82ba54ff53a5f1d36f1\
         510e527fade682d19b05688c2b3e6c1f1f83d9abfb41bd6b5be0cd19137e2179",
        8,
    );
    let (cost, out) = arx_after(SHA512_ARXP, n, &first);
    assert_eq!(
        out,
        be_words(
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a\
             2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f",
            8
        )
    );
    cost
}

#[test]
#[ignore = "measurement: emit the circuits, set HASH_COST_DIR, run on a quiet machine"]
fn blake3_compression() {
    let before: Vec<Cost> = SIZES.iter().map(|&n| blake3_before(n)).collect();
    report("BLAKE3", "before (Blake3Slab.compressRows)", &before);
    let after: Vec<Cost> = BLAKE3_AFTER_SIZES.iter().map(|&n| blake3_after(n)).collect();
    report("BLAKE3", "after (ArxCo blake3_compress.arxp)", &after);
}

#[test]
#[ignore = "measurement: emit the circuits, set HASH_COST_DIR, run on a quiet machine"]
fn sha256_compression() {
    let before: Vec<Cost> = SIZES.iter().map(|&n| sha256_before(n)).collect();
    report("SHA-256", "before (Sha256Slab.compressRows)", &before);
    let after: Vec<Cost> = SIZES.iter().map(|&n| sha256_after(n)).collect();
    report("SHA-256", "after (ArxCo sha256_compress.arxp)", &after);
}

#[test]
#[ignore = "measurement: emit the circuits, set HASH_COST_DIR, run on a quiet machine"]
fn sha512_compression() {
    let before: Vec<Cost> = SIZES.iter().map(|&n| sha512_before(n)).collect();
    report("SHA-512", "before (WordProg Sha512.compressProg)", &before);
    let after: Vec<Cost> = SIZES.iter().map(|&n| sha512_after(n)).collect();
    report("SHA-512", "after (ArxCo sha512_compress.arxp)", &after);
}

#[test]
#[ignore = "measurement: run on a quiet machine"]
fn keccak_p_permutation() {
    for (variant, label) in [(Variant::TurboShake12, "Keccak-p[1600,12]"), (Variant::Keccak24, "Keccak-f[1600]")] {
        let before: Vec<Cost> = SIZES.iter().map(|&n| keccak_before(variant, n)).collect();
        report(label, "before (KeccakCo, GKR)", &before);
    }
}
