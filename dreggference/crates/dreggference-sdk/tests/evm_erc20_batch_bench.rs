//! A batch of WETH9 transfers proved as one circuit between two Ethereum state roots.
//!
//! The circuit is `Dreggference.Evm.Weth9BlockCircuit.batchCircuit` of the batch's shape: the token's
//! storage trie and account opened once and closed once by node templates, every holder's balance slot
//! computed from its address, and every transfer a subtraction and an addition on the holders' current
//! balances. Its public words are seventeen for any number of transfers: the state roots before and
//! after, the token's address, the digest of the posted batch, the number of transfers.
//! `Weth9BlockCircuit.batch_sound` states what an accepted witness means: the posted transfers run the
//! deployed bytecode to success, one after the other, and the state they leave is held by exactly the
//! tries with the root after.
//!
//! `emit-evm-weth9-batch <dir> <name> <transfers> <holders> <population>`
//! (`dreggference/lean/Dreggference/Evm/Weth9BatchEmit.lean`) writes the circuit (`.slcl`), its public
//! words, the witness, the bytes a receiver computes the circuit from (`.key`) and the posted words.
//! The batch of 24 is emitted beside the other artifacts (`weth9_batch24`) and has every case: accounts
//! that held nothing, senders that send all they hold, zero amounts, transfers to oneself.
//!
//! The measurement reads any emitted batch:
//!
//! ```sh
//! EVM_BATCH=<dir>/<name> EVM_BATCH_PROFILE=common|standard|everyday EVM_BATCH_DEST=chain|offchain \
//!   cargo test --locked --profile measure -p dreggference-sdk --test evm_erc20_batch_bench measured -- --ignored --nocapture
//! ```

use std::time::Instant;

use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::keccak::keccak256;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{prove_slab_circuit, verify_slab_circuit, LoadedSlabCircuit};

// As the provers run: large blocks from the pool of whole pages, not mapped again for every table.
dsig_field::huge_pages_allocator!();

const CONTEXT: &[u8] = b"weth9-batch";
/// Words to a chunk of the posted batch (Lean `Weth9BlockCircuit.chunkLen`).
const CHUNK: usize = 84;

struct Batch {
    slcl: Vec<u8>,
    circuit: LoadedSlabCircuit,
    pub_io: Vec<u64>,
    witness: Vec<u64>,
    posted: Vec<u8>,
    key_bytes: usize,
}

fn le_words(bytes: &[u8]) -> Vec<u64> {
    bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes"))).collect()
}

fn load(path: &str) -> Batch {
    let read = |ext: &str| {
        std::fs::read(format!("{path}.{ext}")).unwrap_or_else(|e| panic!("{path}.{ext}: {e} (run scripts/emit-all dregg/weth9-batch)"))
    };
    let slcl = read("slcl");
    let circuit = LoadedSlabCircuit::from_slcl_bytes(&slcl).expect("Lean-emitted SLCL loads");
    Batch { circuit, pub_io: le_words(&read("pub")), witness: le_words(&read("wit")), posted: read("posted"), key_bytes: read("key").len(), slcl }
}

/// The digest of the posted words as a contract computes it (Lean `Weth9BlockCircuit.digestOf`).
fn batch_digest(posted: &[u8]) -> [u8; 32] {
    let chunks: Vec<u8> = posted.chunks_exact(8 * CHUNK).flat_map(keccak256).collect();
    keccak256(&chunks)
}

/// Peak resident memory, in MiB.
fn peak_rss() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    let line = status.lines().find_map(|l| l.strip_prefix("VmHWM:"));
    line.and_then(|l| l.split_whitespace().next()?.parse::<u64>().ok()).unwrap_or(0) / 1024
}

/// The statement of `b` against the posted words: seventeen words, the digest of what was posted, and
/// the count its header names.
fn check_statement(b: &Batch) {
    assert_eq!(b.pub_io.len(), 17);
    assert_eq!(b.circuit.pub_io_len(), 17);
    assert_eq!(b.posted.len() % (8 * CHUNK), 0);
    let digest: Vec<u8> = b.pub_io[12..16].iter().flat_map(|w| w.to_le_bytes()).collect();
    assert_eq!(digest, batch_digest(&b.posted));
    assert_eq!(le_words(&b.posted[..8])[0] >> 32, b.pub_io[16]);
}

#[test]
fn a_batch_of_every_kind_of_transfer_proves_and_verifies() {
    let dir = std::env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR names the dreggference-sdk directory");
    let b = load(&format!("{dir}/artifacts/evm/weth9_batch24"));
    check_statement(&b);
    b.circuit.check_witness(&b.pub_io, &b.witness).expect("the emitted witness satisfies the circuit with calls");
    let (profile, dest) = (BinZkProfile::Common128, Destination::Offchain);
    let proof = prove_slab_circuit(&b.circuit, &b.pub_io, &b.witness, CONTEXT, profile, dest, &mut XofRng::from_seed([0x61; 32]))
        .expect("prove");
    verify_slab_circuit(&b.circuit, &b.pub_io, CONTEXT, profile, dest, &proof).expect("verify");
    // The proof is for these roots, this token, this batch and this count, and no other.
    for word in 0..17 {
        let mut other = b.pub_io.clone();
        other[word] ^= 1;
        assert!(verify_slab_circuit(&b.circuit, &other, CONTEXT, profile, dest, &proof).is_err(), "public word {word}");
    }
    // A posted amount the balances do not follow is no witness: the first transfer's low amount limb.
    let holders = (le_words(&b.posted[..8])[0] & 0xffff_ffff) as usize;
    let amount = le_words(&b.posted)[1 + 3 * holders + 1];
    assert_ne!(amount, 0, "the emitted batch moves something first");
    let at: Vec<usize> = (0..b.witness.len()).filter(|&i| b.witness[i] == amount).collect();
    assert!(!at.is_empty(), "the witness has the first amount");
    for i in at {
        let mut wrong = b.witness.clone();
        wrong[i] ^= 1;
        assert!(b.circuit.check_witness(&b.pub_io, &wrong).is_err(), "word {i}");
    }
}

#[test]
#[ignore = "measures the batch EVM_BATCH names"]
fn measured() {
    let path = std::env::var("EVM_BATCH").expect("EVM_BATCH: <dir>/<name> of an emitted batch");
    let profile = match std::env::var("EVM_BATCH_PROFILE").as_deref() {
        Ok("standard") => BinZkProfile::Standard128,
        Ok("everyday") => BinZkProfile::Everyday80,
        _ => BinZkProfile::Common128,
    };
    let dest = match std::env::var("EVM_BATCH_DEST").as_deref() {
        Ok("chain") => Destination::Chain,
        _ => Destination::Offchain,
    };
    let t = Instant::now();
    let b = load(&path);
    let loaded = t.elapsed();
    check_statement(&b);
    let t = Instant::now();
    b.circuit.check_witness(&b.pub_io, &b.witness).expect("the emitted witness satisfies the circuit with calls");
    let checked = t.elapsed();
    let before = peak_rss();
    let t = Instant::now();
    let proof = prove_slab_circuit(&b.circuit, &b.pub_io, &b.witness, CONTEXT, profile, dest, &mut XofRng::from_seed([0x62; 32]))
        .expect("prove");
    let prove = t.elapsed();
    let peak = peak_rss();
    // The first verification builds the process's tables; the median of the next five is the figure.
    let mut verify: Vec<f64> = (0..6)
        .map(|_| {
            let t = Instant::now();
            verify_slab_circuit(&b.circuit, &b.pub_io, CONTEXT, profile, dest, &proof).expect("verify");
            t.elapsed().as_secs_f64() * 1e3
        })
        .collect();
    let first = verify.remove(0);
    verify.sort_by(f64::total_cmp);
    let calls: usize = proof.call_proofs.iter().map(|p| p.byte_len()).sum();
    let opening = proof.opening.byte_len();
    let total = proof.byte_len();
    eprintln!(
        "EVM_ERC20_BATCH {} | {profile:?} {dest:?} | {} transfers | {} words {} rows {} Keccak-f | circuit {} B from {} B of shape, posted {} B, public 136 B | loaded {:.0} ms, witness checked {:.0} ms | prove {:.1} ms | verify {:.1} ms (first {first:.1}) | proof {total} B = opening {opening} + Keccak {calls} + rows and wiring {} | peak RSS {peak} MiB (before proving {before})",
        path.rsplit('/').next().unwrap_or(&path),
        b.pub_io[16],
        b.circuit.num_words(),
        b.circuit.word_system().num_rows(),
        b.circuit.call_instances(),
        b.slcl.len(),
        b.key_bytes,
        b.posted.len(),
        loaded.as_secs_f64() * 1e3,
        checked.as_secs_f64() * 1e3,
        prove.as_secs_f64() * 1e3,
        verify[2],
        total - opening - calls,
    );
}
