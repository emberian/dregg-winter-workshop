//! A Lean-emitted circuit with an `arx` call (`Dsig.Compiler.SlabArx.sha256OneBlock` as `SLCL`
//! bytes, written by `arx-emit`):
//! one SHA-256 compression as an arx block whose inputs are witness words `0 .. 23` and whose
//! outputs, words `24 .. 31`, are the public words. Lean `sha256OneBlock_sound` says a satisfying
//! witness has public words equal to `sha256Compress` of its inputs.

use dsig_binfield::{BinTranscript, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SLAB_CIRCUIT_TRANSCRIPT_TAG, SlabCircuitError, SlabCircuitProof, prove_slab_circuit,
    verify_slab_circuit,
};
use dsig_slab::{ZkSlabError, ZkSlabProver};

const SLCL: &[u8] = include_bytes!("../descriptors/sha256_one_block.slcl");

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
    let proof = prove_slab_circuit(&c, &pub_io, &w, b"ctx", profile, &mut XofRng::from_seed([7; 32])).unwrap();
    assert_eq!(proof.arx_proofs.len(), 1);
    assert_eq!(verify_slab_circuit(&c, &pub_io, b"ctx", profile, &proof), Ok(()));
    let wire = proof.to_wire_bytes();
    assert_eq!(SlabCircuitProof::from_wire_bytes(&wire), Ok(proof.clone()));

    let mut other = pub_io.clone();
    other[3] ^= 1;
    assert!(verify_slab_circuit(&c, &other, b"ctx", profile, &proof).is_err());
    let mut no_arx = proof.clone();
    no_arx.arx_proofs.clear();
    assert_eq!(verify_slab_circuit(&c, &pub_io, b"ctx", profile, &no_arx), Err(SlabCircuitError::ProofShape));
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

/// Prove with a table whose output word is not the program's output (the witness and the public
/// words agree with each other but not with SHA-256), skipping the prover's witness check: the
/// arx segment holds the honest run of the inputs, so the wiring between it and the output word
/// does not hold: the hiding prover refuses to send it, and any proof it did send is not accepted.
#[test]
fn slab_arx_circuit_output_word_is_bound_to_the_program() {
    let c = circuit();
    let mut w = witness(&c);
    w[24] ^= 1;
    let pub_io = w[24..32].to_vec();
    let profile = BinZkProfile::Everyday80;
    let plan = c.build_plan(&pub_io).unwrap();
    let shapes = plan.shapes();
    let statement = c.statement_bytes(&pub_io, b"ctx");
    let mut rng = XofRng::from_seed([9; 32]);
    let data = c.fill_table_words(&plan, &w, &statement, &mut rng);
    let proof = loop {
        let mut t = BinTranscript::new(SLAB_CIRCUIT_TRANSCRIPT_TAG);
        let mut prover =
            ZkSlabProver::commit_uniform(plan.layout.clone(), &data, &shapes, &statement, profile, &mut rng, &mut t)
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
    assert!(verify_slab_circuit(&c, &pub_io, b"ctx", profile, &proof).is_err());
}
