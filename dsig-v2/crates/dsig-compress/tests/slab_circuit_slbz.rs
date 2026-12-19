//! End-to-end integration, adversarial tamper, and one-time mask enforcement tests for universal
//! `SLBZ` v2 (`Ring243` Tier-0 + `Ring71` `LNP-Lite` + `OuterLab`) compression of arbitrary
//! `LoadedSlabCircuit` (`SLBC` v1 & v2) proofs.

use dsig_binfield::BinExt;
use dsig_compress::{
    SLAB_CIRCUIT_SLBZ_MAGIC, SlabOuterLabCommitState, SlabCircuitSlbzError, SlabCircuitSlbzProof,
    SlabLaBinius71CommitState, SlabLaBinius71ZkCommitState, prove_slab_circuit_slbz_v2,
    slab_circuit_slbz_params, verify_slab_circuit_slbz_v2,
};
use dsig_field::rng::XofRng;
use dsig_lattice_pcs::commit::OuterLab71MaskedProverState;
use dsig_lattice_pcs::ring71::{Ring71Coeff, SecurityTier};
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitError};

fn u32s(vals: &[u32]) -> Vec<u8> {
    vals.iter().flat_map(|v| v.to_le_bytes()).collect()
}

fn lin(constant: u64, terms: &[(u32, u8, u8)]) -> Vec<u8> {
    let mut out = constant.to_le_bytes().to_vec();
    out.extend_from_slice(&(terms.len() as u32).to_le_bytes());
    for &(idx, tag, amt) in terms {
        out.extend_from_slice(&idx.to_le_bytes());
        out.extend_from_slice(&[tag, amt]);
    }
    out
}

fn word(idx: u32) -> Vec<u8> {
    lin(0, &[(idx, 0, 0)])
}

fn read_bytes(table: u32, addr: Vec<u8>, vals: &[Vec<u8>]) -> Vec<u8> {
    [u32s(&[table, vals.len() as u32]), addr, vals.concat()].concat()
}

fn affine(off: u32, stride: u32) -> Vec<u8> {
    [vec![0], u32s(&[off, stride])].concat()
}

fn index_ref() -> Vec<u8> {
    vec![1]
}

fn block_bytes(count: u32, idx_base: u32, refs: &[Vec<u8>], ands: &[Vec<u8>], reads: &[Vec<u8>]) -> Vec<u8> {
    let lens = [count, idx_base, refs.len() as u32, ands.len() as u32, reads.len() as u32];
    [u32s(&lens), refs.concat(), ands.concat(), reads.concat()].concat()
}

const PUBLIC_TABLE: [[u64; 2]; 4] = [[10, 11], [20, 21], [30, 31], [40, 41]];

/// `SLBC` v1 circuit exercising all four coprocessors: `WordAndCo`, one 64-bit `IntMulCo` row,
/// one indexed `PointerLinkCo` per read table (both public and witness-slice tables), and `Wiring`.
fn slbc_v1_all_coprocessors() -> (LoadedSlabCircuit, Vec<u64>, Vec<u64>) {
    let mut b = b"SLBC".to_vec();
    for v in [1u32, 13, 2, 1, 1, 2, 2] {
        b.extend_from_slice(&v.to_le_bytes());
    }
    for idx in [2u32, 5] {
        b.extend_from_slice(&idx.to_le_bytes());
    }
    b.extend([word(0), word(1), word(12)].concat());
    b.extend([word(0), lin(1, &[(1, 0, 0)]), word(2), word(3)].concat());
    b.extend([2u32.to_le_bytes().as_slice(), &2u32.to_le_bytes(), &[0]].concat());
    for row in PUBLIC_TABLE {
        b.extend(row.iter().flat_map(|w| w.to_le_bytes()));
    }
    b.extend([2u32.to_le_bytes().as_slice(), &1u32.to_le_bytes(), &[1], &8u32.to_le_bytes()].concat());
    b.extend([0u32.to_le_bytes().to_vec(), 2u32.to_le_bytes().to_vec(), word(4), word(5), word(6)].concat());
    b.extend([1u32.to_le_bytes().to_vec(), 1u32.to_le_bytes().to_vec(), lin(1, &[(4, 0, 0)]), word(7)].concat());

    let c = LoadedSlabCircuit::from_slbc_bytes(&b).unwrap();
    let (x, y) = (0xDEAD_BEEF_0123_4567u64, 0xFEED_FACE_89AB_CDEEu64);
    let prod = u128::from(x) * u128::from(y ^ 1);
    let slice = [7u64, 8, 9, 10];
    let addr = 2u64;
    let mut w = vec![x, y, prod as u64, (prod >> 64) as u64, addr, 30, 31, slice[3]];
    w.extend_from_slice(&slice);
    w.push(x & y);
    (c, vec![prod as u64, 30], w)
}

/// `SLBC` v2 circuit with a compact `UniformRowBlock` (sublinear verifier weights) + witness-slice
/// indexed `PointerLinkCo` + flat AND row + public IO wiring.
fn slbc_v2_uniform_blocks() -> (LoadedSlabCircuit, Vec<u64>, Vec<u64>) {
    let refs = vec![affine(0, 2), affine(1, 2), index_ref(), affine(8, 1)];
    let tmpl_and = [word(0), lin(0, &[(2, 2, 1)]), word(1)].concat();
    let tmpl_read = read_bytes(0, word(3), &[lin(0, &[(0, 0, 0), (2, 5, 60)])]);
    let flat_and = [word(0), word(1), word(16)].concat();
    let flat_read = read_bytes(0, word(9), &[word(17)]);
    let blk = block_bytes(4, 4, &refs, &[tmpl_and], &[tmpl_read]);

    let mut b = b"SLBC".to_vec();
    b.extend(u32s(&[2, 18, 1, 1, 0, 1, 1, 1]));
    b.extend(u32s(&[16]));
    b.extend(flat_and);
    b.extend([u32s(&[2, 1]), vec![1], u32s(&[12])].concat());
    b.extend(flat_read);
    b.extend(blk);

    let c = LoadedSlabCircuit::from_slbc_bytes(&b).unwrap();
    assert_eq!(c.block_count(), 1);
    let mut w = vec![0u64; 18];
    for r in 0..4 {
        let x = 0x0123_4567_89AB_CDEFu64.rotate_left(8 * r as u32) ^ r as u64;
        w[2 * r] = x;
        w[2 * r + 1] = x & ((4 + r as u64) >> 1);
        w[8 + r] = r as u64;
        w[12 + r] = x ^ (4 + r as u64).rotate_right(60);
    }
    w[16] = w[0] & w[1];
    w[17] = w[13];
    (c, vec![w[16]], w)
}

#[test]
fn slbz_v2_proves_verifies_and_rejects_tamper_for_slbc_v1_all_coprocessors() {
    let (c, pub_io, witness) = slbc_v1_all_coprocessors();
    for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
        let params = slab_circuit_slbz_params(&c, &pub_io, tier).unwrap();
        let mut rng = XofRng::from_seed([0xA5 ^ tier as u8; 32]);
        let proof = prove_slab_circuit_slbz_v2(&c, &pub_io, &witness, b"slbc-v1-ctx", tier, &mut rng).unwrap();
        assert_eq!(proof.mul_proofs.len(), 1);
        assert_eq!(proof.shout_proofs.len(), 2);
        assert!(proof.opening.u_cop_commit.is_some());

        // Canonical SLZ2 wire codec roundtrip + strict truncation/trailing/magic/tier rejection.
        let wire = proof.to_bytes(&params);
        assert_eq!(&wire[..4], &SLAB_CIRCUIT_SLBZ_MAGIC);
        let decoded = SlabCircuitSlbzProof::from_bytes(&params, &wire).unwrap();
        assert_eq!(decoded, proof);
        assert!(SlabCircuitSlbzProof::from_bytes(&params, &wire[..wire.len() - 1]).is_none());
        let mut trailing = wire.clone();
        trailing.push(0);
        assert!(SlabCircuitSlbzProof::from_bytes(&params, &trailing).is_none());
        let mut bad_magic = wire.clone();
        bad_magic[0] ^= 1;
        assert!(SlabCircuitSlbzProof::from_bytes(&params, &bad_magic).is_none());

        verify_slab_circuit_slbz_v2(&c, &pub_io, b"slbc-v1-ctx", tier, &decoded).unwrap();

        // Statement, tier, shape, coprocessor, mask-query, and SLBZ v2 tamper checks.
        let other_tier = match tier {
            SecurityTier::Everyday80 => SecurityTier::Standard128,
            SecurityTier::Standard128 => SecurityTier::Everyday80,
        };
        assert_eq!(
            verify_slab_circuit_slbz_v2(&c, &pub_io, b"slbc-v1-ctx", other_tier, &proof),
            Err(SlabCircuitSlbzError::TierMismatch)
        );
        assert!(verify_slab_circuit_slbz_v2(&c, &[pub_io[0] ^ 1, pub_io[1]], b"slbc-v1-ctx", tier, &proof).is_err());
        assert!(verify_slab_circuit_slbz_v2(&c, &pub_io, b"wrong-ctx", tier, &proof).is_err());

        let mut no_mul = proof.clone();
        no_mul.mul_proofs.clear();
        assert_eq!(
            verify_slab_circuit_slbz_v2(&c, &pub_io, b"slbc-v1-ctx", tier, &no_mul),
            Err(SlabCircuitSlbzError::ProofShape)
        );

        let mut bad_and = proof.clone();
        bad_and.and_proof.tamper_for_test(|inner, _, _, _| inner.seg_val ^= BinExt::ONE);
        assert!(verify_slab_circuit_slbz_v2(&c, &pub_io, b"slbc-v1-ctx", tier, &bad_and).is_err());

        let mut bad_wiring = proof.clone();
        bad_wiring.wiring_proof.tamper_for_test(|inner, _, _, _| inner.parts[0].value ^= BinExt::ONE);
        assert!(verify_slab_circuit_slbz_v2(&c, &pub_io, b"slbc-v1-ctx", tier, &bad_wiring).is_err());

        let mut bad_cop = proof.clone();
        let cop = bad_cop.opening.u_cop_commit.as_mut().unwrap();
        cop.0[0] = cop.0[0].add(&Ring71Coeff::one());
        assert!(verify_slab_circuit_slbz_v2(&c, &pub_io, b"slbc-v1-ctx", tier, &bad_cop).is_err());

        let mut bad_root = proof.clone();
        bad_root.opening.root.0[0] = bad_root.opening.root.0[0].add(&Ring71Coeff::one());
        assert!(verify_slab_circuit_slbz_v2(&c, &pub_io, b"slbc-v1-ctx", tier, &bad_root).is_err());

        let mut bad_par = proof.clone();
        bad_par.opening.blinded_parity[0] += 1;
        assert!(verify_slab_circuit_slbz_v2(&c, &pub_io, b"slbc-v1-ctx", tier, &bad_par).is_err());

        let sizes = proof.bytes(&params);
        eprintln!(
            "SLBC v1 all-coprocessors [{tier:?}]: total={} B ({:.2} KiB) | wire={} B ({:.2} KiB) | {:?}",
            sizes.total(),
            sizes.total() as f64 / 1024.0,
            sizes.wire_total,
            sizes.wire_total as f64 / 1024.0,
            sizes
        );
    }

    // Unsatisfying witness is refused before proving.
    let mut bad_w = witness.clone();
    bad_w[12] ^= 1;
    let mut rng = XofRng::from_seed([0xBB; 32]);
    assert_eq!(
        prove_slab_circuit_slbz_v2(&c, &pub_io, &bad_w, b"slbc-v1-ctx", SecurityTier::Everyday80, &mut rng),
        Err(SlabCircuitSlbzError::Circuit(SlabCircuitError::Unsatisfied { at: Some(dsig_slab::slab_circuit::Location::AndRow(0)) }))
    );
}

#[test]
fn slbz_v2_proves_verifies_slbc_v2_uniform_blocks_and_randomizes_proofs() {
    let (c, pub_io, witness) = slbc_v2_uniform_blocks();
    let tier = SecurityTier::Everyday80;
    let params = slab_circuit_slbz_params(&c, &pub_io, tier).unwrap();

    let mut rng1 = XofRng::from_seed([0x31; 32]);
    let p1 = prove_slab_circuit_slbz_v2(&c, &pub_io, &witness, b"slbc-v2-ctx", tier, &mut rng1).unwrap();
    let mut rng2 = XofRng::from_seed([0x32; 32]);
    let p2 = prove_slab_circuit_slbz_v2(&c, &pub_io, &witness, b"slbc-v2-ctx", tier, &mut rng2).unwrap();

    verify_slab_circuit_slbz_v2(&c, &pub_io, b"slbc-v2-ctx", tier, &p1).unwrap();
    verify_slab_circuit_slbz_v2(&c, &pub_io, b"slbc-v2-ctx", tier, &p2).unwrap();
    let wire = p1.to_bytes(&params);
    assert_eq!(SlabCircuitSlbzProof::from_bytes(&params, &wire).unwrap(), p1);

    // Fresh randomness completely randomizes commitments, masked evaluations, and parity vector.
    assert_ne!(p1.opening.root, p2.opening.root);
    assert_ne!(p1.opening.u_cop_commit, p2.opening.u_cop_commit);
    assert_ne!(p1.opening.u_zk_commit, p2.opening.u_zk_commit);
    assert_ne!(p1.opening.blinded_parity, p2.opening.blinded_parity);
    assert_ne!(p1.and_proof.inner().seg_val, p2.and_proof.inner().seg_val);
    assert_ne!(p1.wiring_proof.inner().parts[0].value, p2.wiring_proof.inner().parts[0].value);
}

#[test]
fn one_time_commit_states_are_non_clone_and_opaque() {
    // Compile-time check via trait ambiguity that none of the one-time parity-mask CommitState
    // types implement `Clone` (if any ever gained `Clone`, `AssertNotClone::<T>::check()` fails
    // to compile with ambiguous associated item).
    struct AssertNotClone<T>(core::marker::PhantomData<T>);
    #[allow(dead_code)]
    trait NotClone {
        fn check() {}
    }
    impl<T: Clone> NotClone for AssertNotClone<T> {}
    trait Fallback {
        fn check() {}
    }
    impl<T> Fallback for AssertNotClone<T> {}
    fn _accept_once(
        _a: SlabLaBinius71CommitState,
        _b: SlabLaBinius71ZkCommitState,
        _c: SlabOuterLabCommitState,
        _d: OuterLab71MaskedProverState,
    ) {
    }
    AssertNotClone::<SlabLaBinius71CommitState>::check();
    AssertNotClone::<SlabLaBinius71ZkCommitState>::check();
    AssertNotClone::<SlabOuterLabCommitState>::check();
    AssertNotClone::<OuterLab71MaskedProverState>::check();
}
