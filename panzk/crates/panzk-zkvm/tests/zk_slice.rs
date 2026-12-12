//! The slice in zero knowledge: an honest run proves and verifies; a wrong digest in the
//! statement, a flipped program wire, a flipped payload bit read by the call and a changed
//! revealed value are each rejected. Proving test: run on a build box.

use dsig_binfield::BinExt;
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::sha256;
use panzk_zkvm::{Message, SliceError, Statement, System};

const BASE: u64 = 4096;

fn setup(k: usize) -> (System, Statement, Message) {
    let system = System::embedded_zk(k).expect("artifacts");
    let payload: Vec<u8> = (0..8 * k).map(|i| (7 * i + 3) as u8).collect();
    let msg = Message::well_formed(&payload);
    (system, Statement { base: BASE, digest: sha256(&msg.payload) }, msg)
}

fn rejected(r: Result<(), SliceError>) -> String {
    match r {
        Err(SliceError::Rejected { coprocessor, .. }) => coprocessor.to_string(),
        Err(SliceError::Opening(e)) => format!("opening {e}"),
        other => panic!("expected a rejection, got {other:?}"),
    }
}

#[test]
fn the_zero_knowledge_slice_verifies_and_rejects_each_forgery() {
    let (system, stmt, msg) = setup(4);
    assert!(system.is_zero_knowledge());
    let start = std::time::Instant::now();
    let proof = system.zk_prove(&stmt, &msg, [1; 32]).unwrap();
    let proved = start.elapsed();
    system.zk_verify(&stmt, &proof).unwrap();
    let (total, parts) = proof.byte_len();
    println!(
        "zero-knowledge slice, 32-byte payload: table 2^{} bits, proof {total} B [opening, prog, sha, ram, wiring] = {parts:?}, prove {proved:?}, prove+verify {:?}",
        system.layout().bit_vars() + 1,
        start.elapsed()
    );

    // A statement with another digest.
    let mut other = stmt;
    other.digest[0] ^= 1;
    let r = rejected(system.zk_verify(&other, &proof));
    assert!(r == "wiring" || r.starts_with("opening") || r == "prog", "{r}");

    // A program wire flipped in the committed table: an internal gate of the compiled program.
    let mut rng = XofRng::from_seed([2; 32]);
    let words = system.zk_table(&stmt, &msg, &mut rng).unwrap();
    let mut bad = words.clone();
    let p = system.layout().position(system.layout().id("prog").unwrap(), system.gates() / 2);
    bad[p / 64] ^= 1 << (p % 64);
    let forged = system.zk_prove_table(&stmt, &bad, &mut rng).unwrap();
    let r = rejected(system.zk_verify(&stmt, &forged));
    assert!(r == "prog" || r.starts_with("opening"), "{r}");

    // A payload bit as the call reads it (cycle `call_reads`, bit 0) flipped: memory, the
    // message schedule and the digest no longer agree.
    let sh = system.shape();
    let ram = system.layout().id("ram/rv").unwrap();
    let mut bad = words.clone();
    // Bit 0 of the word read at cycle `call_reads` is index `64 * cycle` of `ram/rv` (b = 0).
    let p = system.layout().position(ram, 64 * sh.call_reads());
    bad[p / 64] ^= 1 << (p % 64);
    let forged = system.zk_prove_table(&stmt, &bad, &mut rng).unwrap();
    let r = rejected(system.zk_verify(&stmt, &forged));
    assert!(r == "ram" || r == "wiring" || r.starts_with("opening"), "{r}");

    // A revealed value of the SHA-256 circuit changed after proving.
    let mut forged = proof.clone();
    forged.sha[0].finals[1] += BinExt::ONE;
    let r = rejected(system.zk_verify(&stmt, &forged));
    assert_eq!(r, "sha");
}

/// A zero-knowledge system refuses the plain prover and verifier, and a plain system the
/// zero-knowledge ones.
#[test]
fn the_two_systems_do_not_mix() {
    let (system, stmt, msg) = setup(4);
    assert!(system.prove(&stmt, &msg, [1; 32]).is_err());
    let plain = System::embedded_with(4, panzk_zkvm::Backend::XorAnd).unwrap();
    assert!(plain.zk_prove(&stmt, &msg, [1; 32]).is_err());
}

/// The hiding slice prover's blinds under one seed: two messages of one length draw unrelated
/// blinds in the program segment's blinding half, one message draws the same; and one seed with
/// one message gives one proof.
#[test]
fn the_slice_blinds_are_bound_to_the_message() {
    let (system, stmt_a, msg_a) = setup(4);
    let payload_b: Vec<u8> = (0..32).map(|i| (5 * i + 1) as u8).collect();
    let msg_b = Message::well_formed(&payload_b);
    let stmt_b = Statement { base: BASE, digest: sha256(&msg_b.payload) };
    let seg = system.layout().word_range(system.layout().id("prog").expect("prog segment"));
    let seed = [0x51; 32];
    let blinds = |stmt: &Statement, msg: &Message| {
        let words = system.zk_table(stmt, msg, &mut system.zk_prover_rng(stmt, msg, seed)).unwrap();
        words[seg.start + seg.len() / 2..seg.end].to_vec()
    };
    let a = blinds(&stmt_a, &msg_a);
    assert_eq!(a, blinds(&stmt_a, &msg_a));
    assert!(a.iter().zip(blinds(&stmt_b, &msg_b)).all(|(x, y)| *x != y), "blinds shared across messages");
    assert_eq!(system.zk_prove(&stmt_a, &msg_a, seed).unwrap(), system.zk_prove(&stmt_a, &msg_a, seed).unwrap());
}
