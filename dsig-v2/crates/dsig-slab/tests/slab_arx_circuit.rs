//! A Lean-emitted circuit with an `arx` call (`Dsig.Compiler.SlabArx.sha256OneBlock` as `SLCL`
//! bytes, written by `arx-emit`):
//! one SHA-256 compression as an arx block whose inputs are witness words `0 .. 23` and whose
//! outputs, words `24 .. 31`, are the public words. Lean `sha256OneBlock_sound` says a satisfying
//! witness has public words equal to `sha256Compress` of its inputs.
//!
//! The same compression as an `arx2` call (`Dsig.Compiler.SlabCall.sha256OneBlockPacked`): two
//! values a port word, inputs in words `0 .. 11` and outputs in words `12 .. 15`, the public
//! words. Lean `sha256OneBlockPacked_sound` says their values are `sha256Compress` of the values
//! the input words pack.
//!
//! Both blocks in one circuit (`SlabCall.sha256MixedPair`, `sha256MixedPair_sound`): two blocks of
//! one program are proved by one `ArxCo`.

use dsig_binfield::{BinTranscript, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_binfield::BinTarget;
use dsig_binfield::pcs_plan::Destination;
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SLAB_CIRCUIT_TRANSCRIPT_TAG, SlabCircuitError, SlabCircuitProof, prove_slab_circuit,
    prove_slab_circuit_transparent, verify_slab_circuit, verify_slab_circuit_transparent,
};
use dsig_slab::{ZkSlabError, ZkSlabProver};

const SLCL: &[u8] = include_bytes!("../descriptors/sha256_one_block.slcl");
const SLCL_PACKED: &[u8] = include_bytes!("../descriptors/sha256_one_block_packed.slcl");
const SLCL_MIXED: &[u8] = include_bytes!("../descriptors/sha256_mixed_pair.slcl");

const IV: [u64; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
const ABC: [u64; 16] = [0x61626380, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x18];
/// FIPS 180-2 appendix B.1: `SHA-256("abc")`.
const DIGEST: [u64; 8] = [0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad];

fn circuit() -> LoadedSlabCircuit {
    LoadedSlabCircuit::from_slcl_bytes(SLCL).expect("sha256_one_block.slcl loads")
}

/// The block's inputs, then `fill_arx` writes the compression.
fn witness(c: &LoadedSlabCircuit) -> Vec<u64> {
    let mut w = vec![0u64; c.num_words()];
    w[..8].copy_from_slice(&IV);
    w[8..24].copy_from_slice(&ABC);
    c.fill_arx(&mut w);
    w
}

/// Values two a word: value `2 k` in bits `0 .. 31` of word `k`, value `2 k + 1` above.
fn pack(values: &[u64]) -> Vec<u64> {
    values.chunks(2).map(|p| p[0] | (p[1] << 32)).collect()
}

fn packed_circuit() -> LoadedSlabCircuit {
    LoadedSlabCircuit::from_slcl_bytes(SLCL_PACKED).expect("sha256_one_block_packed.slcl loads")
}

/// The packed block's input words, then `fill_arx` writes the packed compression.
fn packed_witness(c: &LoadedSlabCircuit) -> Vec<u64> {
    let mut w = vec![0u64; c.num_words()];
    w[..4].copy_from_slice(&pack(&IV));
    w[4..12].copy_from_slice(&pack(&ABC));
    c.fill_arx(&mut w);
    w
}

/// Prove `w` against `pub_io` skipping the prover's witness check. The prover checks every ARX
/// instance as it writes its slot (`fill_table_words` refuses `w`), so the table is written from
/// `honest` (the same inputs, the outputs the program computes) and its word segment then takes
/// `w`'s words: the arx segment holds the honest run and the word segment the other output words.
/// Then the wiring between them does not hold: the hiding prover refuses to send it, and any proof
/// it did send is not accepted.
fn assert_wiring_binds_outputs(c: &LoadedSlabCircuit, honest: &[u64], w: &[u64], pub_io: &[u64]) {
    let profile = BinZkProfile::Everyday80;
    let plan = c.build_plan(pub_io).unwrap();
    let shapes = plan.shapes();
    let statement = c.statement_bytes(pub_io, b"ctx");
    let mut rng = XofRng::from_seed([9; 32]);
    assert!(matches!(c.fill_table_words(&plan, w, &statement, &mut rng), Err(SlabCircuitError::ArxUnsatisfied(..))));
    let mut data = c.fill_table_words(&plan, honest, &statement, &mut rng).unwrap();
    let words = plan.layout.word_range(plan.word_co.seg);
    assert!(honest.iter().zip(w).any(|(a, b)| a != b), "the witnesses differ");
    data[words.start..words.start + w.len()].copy_from_slice(w);
    let proof = loop {
        let mut t = BinTranscript::new(SLAB_CIRCUIT_TRANSCRIPT_TAG);
        let mut prover =
            ZkSlabProver::commit_uniform(plan.layout.clone(), &data, &shapes, &statement, profile, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut rng, &mut t)
                .unwrap();
        let and_proof = prover.run_hidden(&plan.word_co, &mut rng, &mut t).unwrap();
        let arx_proofs = plan.arx_cos.iter().map(|co| prover.run_hidden(co, &mut rng, &mut t).unwrap()).collect();
        // The hiding prover evaluates its own linear checks on the bank before sending them: a
        // wiring that does not hold is refused there (`ZkSlabError::Masks`), and no proof exists.
        let wiring_proof = match prover.run_hidden(&plan.wiring, &mut rng, &mut t) {
            Ok(p) => p,
            Err(e) => {
                assert!(matches!(e, ZkSlabError::Masks), "{e:?}");
                return;
            }
        };
        match prover.open_slab(&mut t) {
            Ok(opening) => {
                break SlabCircuitProof {
                    and_proof,
                    mul_proofs: Vec::new(),
                    shout_proofs: Vec::new(),
                    arx_proofs,
                    call_proofs: Vec::new(),
                    wiring_proof,
                    opening,
                };
            }
            Err(ZkSlabError::GeneralPosition) => continue,
            Err(e) => panic!("{e:?}"),
        }
    };
    assert!(verify_slab_circuit(c, pub_io, b"ctx", profile, dsig_binfield::Destination::Offchain, &proof).is_err());
}

#[test]
fn slab_arx_circuit_proves_one_sha256_compression() {
    let c = circuit();
    assert_eq!(c.arx_block_count(), 1);
    assert_eq!(c.arx_output_words(), (24..32).collect::<Vec<_>>());
    let w = witness(&c);
    assert_eq!(w[24..32], DIGEST);
    let pub_io = DIGEST.to_vec();
    assert_eq!(c.check_witness(&pub_io, &w), Ok(()));

    let profile = BinZkProfile::Everyday80;
    let proof = prove_slab_circuit(&c, &pub_io, &w, b"ctx", profile, dsig_binfield::Destination::Offchain, &mut XofRng::from_seed([7; 32])).unwrap();
    assert_eq!(proof.arx_proofs.len(), 1);
    assert_eq!(verify_slab_circuit(&c, &pub_io, b"ctx", profile, dsig_binfield::Destination::Offchain, &proof), Ok(()));
    let wire = proof.to_wire_bytes();
    assert_eq!(SlabCircuitProof::from_wire_bytes(&wire), Ok(proof.clone()));

    let mut other = pub_io.clone();
    other[3] ^= 1;
    assert!(verify_slab_circuit(&c, &other, b"ctx", profile, dsig_binfield::Destination::Offchain, &proof).is_err());
    let mut no_arx = proof.clone();
    no_arx.arx_proofs.clear();
    assert_eq!(verify_slab_circuit(&c, &pub_io, b"ctx", profile, dsig_binfield::Destination::Offchain, &no_arx), Err(SlabCircuitError::ProofShape));
}

#[test]
fn slab_arx_circuit_witness_check_names_the_instance() {
    let c = circuit();
    let mut w = witness(&c);
    w[27] ^= 1 << 5;
    let pub_io = w[24..32].to_vec();
    assert_eq!(c.check_witness(&pub_io, &w), Err(SlabCircuitError::ArxUnsatisfied(0, 0)));
    // The high half of a 32-bit word is not read.
    let mut w = witness(&c);
    w[27] |= 0xdead_beef << 32;
    w[3] |= 1 << 40;
    let pub_io = w[24..32].to_vec();
    assert_eq!(c.check_witness(&pub_io, &w), Ok(()));
}

/// A table whose output word is not the program's output (the witness and the public words agree
/// with each other but not with SHA-256) has no proof.
#[test]
fn slab_arx_circuit_output_word_is_bound_to_the_program() {
    let c = circuit();
    let honest = witness(&c);
    let mut w = honest.clone();
    w[24] ^= 1;
    let pub_io = w[24..32].to_vec();
    assert_wiring_binds_outputs(&c, &honest, &w, &pub_io);
}

#[test]
fn packed_arx_circuit_proves_one_sha256_compression() {
    let c = packed_circuit();
    assert_eq!(c.arx_block_count(), 1);
    assert_eq!(c.arx_output_words(), (12..16).collect::<Vec<_>>());
    let w = packed_witness(&c);
    assert_eq!(w[12..16], pack(&DIGEST));
    let pub_io = pack(&DIGEST);
    assert_eq!(c.check_witness(&pub_io, &w), Ok(()));
    // Sixteen 64-bit copies (12 input and 4 output words), against 32 copies of 32 bits unpacked.
    let copies = |c: &LoadedSlabCircuit, io: &[u64]| {
        let p = c.build_plan(io).unwrap();
        (p.wiring.word_copies.len(), p.wiring.subword_copies.len())
    };
    assert_eq!(copies(&c, &pub_io), (16, 0));
    assert_eq!(copies(&circuit(), &DIGEST), (0, 32));

    let profile = BinZkProfile::Everyday80;
    let proof = prove_slab_circuit(&c, &pub_io, &w, b"ctx", profile, dsig_binfield::Destination::Offchain, &mut XofRng::from_seed([7; 32])).unwrap();
    assert_eq!(verify_slab_circuit(&c, &pub_io, b"ctx", profile, dsig_binfield::Destination::Offchain, &proof), Ok(()));
    let mut other = pub_io.clone();
    other[1] ^= 1 << 32;
    assert!(verify_slab_circuit(&c, &other, b"ctx", profile, dsig_binfield::Destination::Offchain, &proof).is_err());
}

/// Every bit of a packed port word is a value bit: a flipped high half of an output word, or of an
/// input word, is a different instance (unlike `arx`, whose ports leave the high half free).
#[test]
fn packed_arx_circuit_pins_both_halves() {
    let c = packed_circuit();
    let honest = packed_witness(&c);
    let mut w = honest.clone();
    w[13] ^= 1 << 40;
    let pub_io = w[12..16].to_vec();
    assert_eq!(c.check_witness(&pub_io, &w), Err(SlabCircuitError::ArxUnsatisfied(0, 0)));
    assert_wiring_binds_outputs(&c, &honest, &w, &pub_io);
    let mut w = packed_witness(&c);
    w[5] ^= 1 << 33;
    let pub_io = w[12..16].to_vec();
    assert_eq!(c.check_witness(&pub_io, &w), Err(SlabCircuitError::ArxUnsatisfied(0, 0)));
}

/// The mixed-pair circuit, its witness for `SHA-256("abc")` in both blocks (`fill_arx` writes the
/// compressions) and its public words: block one's outputs, then block two's packed ones.
fn mixed_pair() -> (LoadedSlabCircuit, Vec<u64>, Vec<u64>) {
    let c = LoadedSlabCircuit::from_slcl_bytes(SLCL_MIXED).expect("sha256_mixed_pair.slcl loads");
    let mut w = vec![0u64; c.num_words()];
    w[..8].copy_from_slice(&IV);
    w[8..24].copy_from_slice(&ABC);
    w[32..36].copy_from_slice(&pack(&IV));
    w[36..44].copy_from_slice(&pack(&ABC));
    c.fill_arx(&mut w);
    let pub_io = w[24..32].iter().chain(&w[44..48]).copied().collect();
    (c, w, pub_io)
}

/// An `arx` block and an `arx2` block of the same program share one `ArxCo`: one arx proof, the
/// coprocessor holding both instances (block order: the `arx` instance, then the `arx2` one).
#[test]
fn blocks_of_one_program_share_one_arx_coprocessor() {
    let (c, w, pub_io) = mixed_pair();
    assert_eq!(c.arx_block_count(), 2);
    assert_eq!(c.arx_instances(), vec![1, 1]);
    assert_eq!(w[24..32], DIGEST);
    assert_eq!(w[44..48], pack(&DIGEST));
    assert_eq!(c.check_witness(&pub_io, &w), Ok(()));
    let plan = c.build_plan(&pub_io).unwrap();
    assert_eq!(plan.arx_cos.len(), 1);
    assert_eq!(plan.arx_cos[0].parts.iter().map(|p| p.instances).sum::<usize>(), 2);

    let profile = BinZkProfile::Everyday80;
    let proof = prove_slab_circuit(&c, &pub_io, &w, b"ctx", profile, dsig_binfield::Destination::Offchain, &mut XofRng::from_seed([11; 32])).unwrap();
    assert_eq!(proof.arx_proofs.len(), 1);
    assert_eq!(verify_slab_circuit(&c, &pub_io, b"ctx", profile, dsig_binfield::Destination::Offchain, &proof), Ok(()));
    let mut other = pub_io.clone();
    other[9] ^= 1 << 35;
    assert!(verify_slab_circuit(&c, &other, b"ctx", profile, dsig_binfield::Destination::Offchain, &proof).is_err());
    // The second block's output word is bound to the shared coprocessor's second instance.
    let mut w2 = w.clone();
    w2[45] ^= 1;
    let pub_io2: Vec<u64> = w2[24..32].iter().chain(&w2[44..48]).copied().collect();
    assert_eq!(c.check_witness(&pub_io2, &w2), Err(SlabCircuitError::ArxUnsatisfied(1, 0)));
    assert_wiring_binds_outputs(&c, &w, &w2, &pub_io2);
}

/// The transparent proof of public data (`prove_slab_circuit_transparent`, claims opened directly,
/// Everyday80 on the off-chain rows): the one-block and the mixed-pair circuits verify; a changed
/// public word, the other destination's rows and another context are not accepted.
#[test]
fn transparent_proof_of_the_arx_circuits() {
    let (target, dest) = (BinTarget::Everyday80, Destination::Offchain);
    let c = circuit();
    let w = witness(&c);
    let pub_io = DIGEST.to_vec();
    let proof = prove_slab_circuit_transparent(&c, &pub_io, &w, b"ctx", target, dest, &mut XofRng::from_seed([21; 32])).unwrap();
    assert_eq!(proof.arx_proofs.len(), 1);
    assert_eq!(verify_slab_circuit_transparent(&c, &pub_io, b"ctx", target, dest, &proof), Ok(()));
    let mut other = pub_io.clone();
    other[2] ^= 1;
    assert!(verify_slab_circuit_transparent(&c, &other, b"ctx", target, dest, &proof).is_err());
    assert!(verify_slab_circuit_transparent(&c, &pub_io, b"other", target, dest, &proof).is_err());
    assert!(verify_slab_circuit_transparent(&c, &pub_io, b"ctx", target, Destination::Chain, &proof).is_err());

    let (m, w, io) = mixed_pair();
    let proof = prove_slab_circuit_transparent(&m, &io, &w, b"ctx", target, dest, &mut XofRng::from_seed([22; 32])).unwrap();
    assert_eq!(proof.arx_proofs.len(), 1);
    assert_eq!(verify_slab_circuit_transparent(&m, &io, b"ctx", target, dest, &proof), Ok(()));
    let mut bad = w.clone();
    bad[45] ^= 1 << 40;
    let bad_io: Vec<u64> = bad[24..32].iter().chain(&bad[44..48]).copied().collect();
    assert_eq!(
        prove_slab_circuit_transparent(&m, &bad_io, &bad, b"ctx", target, dest, &mut XofRng::from_seed([23; 32])),
        Err(SlabCircuitError::ArxUnsatisfied(1, 0))
    );
}

/// The compiled Lean check (`LoadedSlabCircuit::lean_check`: `checkSlcl` on the circuit's bytes,
/// the witness followed by every arx instance's registers; Lean `checkSlcl_iff`) agrees with
/// `check_witness` on the three arx circuits' honest witnesses and on every witness with one word
/// changed (bit 0, bit 40, every bit). A changed register or output word handed to the check
/// directly is refused, as is a register list one word short.
#[test]
fn lean_check_agrees_with_check_witness_on_arx_circuits() {
    use dsig_slab::witness_proof::lean_check_slcl;
    let (mixed, mixed_w, mixed_pub) = mixed_pair();
    let one = circuit();
    let one_w = witness(&one);
    let packed = packed_circuit();
    let packed_w = packed_witness(&packed);
    let cases = [
        (one_w[24..32].to_vec(), one, one_w),
        (packed_w[12..16].to_vec(), packed, packed_w),
        (mixed_pub, mixed, mixed_w),
    ];
    for (pub_io, c, w) in &cases {
        assert_eq!(c.check_witness(pub_io, w), Ok(()));
        assert!(c.lean_check(pub_io, w));
        let mut refused = 0;
        for i in 0..w.len() {
            for flip in [1u64, 1 << 40, !0] {
                let mut v = w.clone();
                v[i] ^= flip;
                let rust = c.check_witness(pub_io, &v).is_ok();
                assert_eq!(c.lean_check(pub_io, &v), rust, "word {i} flip {flip:#x}");
                refused += usize::from(!rust);
            }
        }
        assert!(refused >= w.len(), "{refused}");
        let regs = c.arx_registers(w);
        let full = [w.as_slice(), &regs].concat();
        assert!(lean_check_slcl(c.source_bytes(), pub_io, &full));
        for k in [0, regs.len() / 2, regs.len() - 1] {
            let mut bad = full.clone();
            bad[w.len() + k] ^= 1;
            assert!(!lean_check_slcl(c.source_bytes(), pub_io, &bad), "register {k}");
        }
        assert!(!lean_check_slcl(c.source_bytes(), pub_io, &full[..full.len() - 1]));
        assert!(!lean_check_slcl(c.source_bytes(), pub_io, w));
    }
}

/// Stage A only (the Rust evaluator still present): Lean's locator names the constraint the Rust
/// check names, on every one-word change of the three arx circuits' witnesses.
#[test]
fn lean_locate_names_what_the_rust_check_names() {
    use dsig_slab::witness_proof::lean_locate;
    let (mixed, mixed_w, mixed_pub) = mixed_pair();
    let one = circuit();
    let one_w = witness(&one);
    let packed = packed_circuit();
    let packed_w = packed_witness(&packed);
    let cases = [(one_w[24..32].to_vec(), one, one_w), (packed_w[12..16].to_vec(), packed, packed_w), (mixed_pub, mixed, mixed_w)];
    let mut named = 0;
    for (pub_io, c, w) in &cases {
        for i in 0..w.len() {
            for flip in [1u64, 1 << 40, !0] {
                let mut v = w.clone();
                v[i] ^= flip;
                let io: Vec<u64> = c.pub_io_words().iter().map(|&k| v[k]).collect();
                let full = [v.as_slice(), &c.arx_registers(&v)].concat();
                let code = lean_locate(c.source_bytes(), true, &io, &full);
                let want = match c.check_witness(&io, &v) {
                    Ok(()) => 0,
                    Err(SlabCircuitError::AndRowUnsatisfied(r)) => (1 << 56) | r as u64,
                    Err(SlabCircuitError::MulRowUnsatisfied(r)) => (2 << 56) | r as u64,
                    Err(SlabCircuitError::ShoutReadUnsatisfied(r)) => (3 << 56) | r as u64,
                    Err(SlabCircuitError::ArxUnsatisfied(k, r)) => (4 << 56) | ((k as u64) << 32) | r as u64,
                    Err(SlabCircuitError::CallUnsatisfied(_, r)) => (5 << 56) | r as u64,
                    Err(e) => panic!("{e:?}"),
                };
                assert_eq!(code, want, "word {i} flip {flip:#x}");
                named += usize::from(want != 0);
            }
        }
    }
    assert!(named > 0);
}
