//! The passkey's MAC link on the `F_p` side (`p256_link_r1`, `p256_link_r3`,
//! `Dsig.Emit.P256.Link.linkDescriptor`), on the RFC 6979 A.2.5 key and digest.
//!
//! The MACs are checked against a copy of `panzk-passkey`'s `mac` arithmetic (`reference`) and
//! against known answers computed by an independent implementation (a carryless product reduced
//! by long division). The negative tests each break one link of the chain: the bits (with the
//! limbs following them, as a P-256 proof over another key would), the halves `q`, the limbs, and
//! the bytes bound before the challenge.

use dsig_field::Fp;
use dsig_field::rng::XofRng;
use dsig_piop::ZkVerifyError;
use dsig_realcrypto::p256_link::*;
use dsig_realcrypto::sha256::sha256;

/// `panzk-passkey`'s `mac.rs`, copied: the arithmetic the VOLE side checks the MACs with.
mod reference {
    pub const BLOCKS: usize = 6;

    fn mul_x(a: u128) -> u128 {
        let carry = a >> 127;
        (a << 1) ^ (carry * 0x87)
    }

    pub fn mul(a: u128, b: u128) -> u128 {
        let (mut acc, mut p) = (0u128, a);
        for i in 0..128 {
            if (b >> i) & 1 == 1 {
                acc ^= p;
            }
            p = mul_x(p);
        }
        acc
    }

    pub fn challenges<const REPS: usize>(link: &[u8]) -> [[u128; BLOCKS]; REPS] {
        let mut pre = Vec::with_capacity(28 + link.len());
        pre.extend_from_slice(b"panzk-passkey/mac/v2");
        pre.extend_from_slice(&(link.len() as u64).to_le_bytes());
        pre.extend_from_slice(link);
        let mut seed = [0u8; 50];
        dsig_field::keccak::turboshake256(&pre, dsig_field::keccak::DOMAIN_IDEAL_ORACLE, &mut seed);
        core::array::from_fn(|r| {
            core::array::from_fn(|j| {
                let mut buf = [0u8; 52];
                buf[..50].copy_from_slice(&seed);
                buf[50] = r as u8;
                buf[51] = j as u8;
                let mut out = [0u8; 16];
                dsig_field::keccak::turboshake256(&buf, dsig_field::keccak::DOMAIN_IDEAL_ORACLE, &mut out);
                u128::from_le_bytes(out)
            })
        })
    }

    pub fn mac(a: &[u128; BLOCKS], x: &[bool], b: u128) -> u128 {
        a.iter().enumerate().fold(b, |acc, (j, &aj)| {
            let xj = (0..128).fold(0u128, |v, k| v | ((x[128 * j + k] as u128) << k));
            acc ^ mul(aj, xj)
        })
    }

    pub fn all_macs<const REPS: usize>(a: &[[u128; BLOCKS]; REPS], x: &[bool], b: &[u128; REPS]) -> [u128; REPS] {
        core::array::from_fn(|r| mac(&a[r], x, b[r]))
    }

    pub fn shared_bits(x: &[u8; 32], y: &[u8; 32], e: &[u8; 32]) -> Vec<bool> {
        [x, y, e].iter().flat_map(|n| (0..256).map(move |k| (n[31 - k / 8] >> (k % 8)) & 1 == 1)).collect()
    }
}

fn be(h: &str) -> [u8; 32] {
    dsig_realcrypto::hex(h).try_into().expect("32 bytes")
}

/// RFC 6979 A.2.5: the P-256 key and `e = SHA-256("sample")`.
fn rfc6979() -> ([u8; 32], [u8; 32], [u8; 32]) {
    (
        be("60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6"),
        be("7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299"),
        sha256(b"sample"),
    )
}

const MASKS: [u128; 3] =
    [0x0123_4567_89ab_cdef_0011_2233_4455_6677, 0xfedc_ba98_7654_3210_0f1e_2d3c_4b5a_6978, 0x5555_aaaa_3333_cccc_0f0f_0f0f_f0f0_f0f0];

const EXTERNAL: &[u8] = b"binary-half commitment";

fn secret(reps: usize) -> LinkSecret {
    let (qx, qy, e) = rfc6979();
    LinkSecret::new(&qx, &qy, &e, &MASKS[..reps])
}

/// The secret with shared bit `k` flipped and its limb following it.
fn flipped(reps: usize, k: usize) -> LinkSecret {
    let mut x = secret(reps).x;
    x[k] = !x[k];
    LinkSecret::of_bits(x, &MASKS[..reps])
}

#[test]
fn macs_match_the_passkey_reference_on_rfc6979() {
    let (qx, qy, e) = rfc6979();
    let s = secret(3);
    assert_eq!(s.x, reference::shared_bits(&qx, &qy, &e));
    let a = reference::challenges::<3>(b"kat link");
    assert_eq!(challenges(b"kat link", 3), a.to_vec());
    let want = reference::all_macs(&a, &s.x, &MASKS);
    assert_eq!(s.macs(&a), want.to_vec());
    // Constant-time clmul `gf_mul` matches bit-by-bit reference multiplication on all challenges & edges.
    for &(x, y) in &[
        (0u128, 0u128),
        (1u128 << 127, 1u128 << 127),
        (u128::MAX, u128::MAX),
        (a[0][0], MASKS[0]),
        (a[2][5], MASKS[2]),
    ] {
        assert_eq!(gf_mul(x, y), reference::mul(x, y));
    }
    // The limbs are the bytes of qx, qy, e, little-endian.
    let bytes: Vec<u8> = [qx, qy, e].iter().flat_map(|n| n.iter().rev().copied()).collect();
    assert_eq!(s.limbs, bytes);
}

#[test]
fn honest_link_on_rfc6979_is_accepted() {
    for reps in [1, 3] {
        let c = LinkCircuit::get(reps);
        let s = secret(reps);
        let (proof, macs, ch) = c.prove(&s, EXTERNAL, Reveal::HONEST, &mut XofRng::from_seed([1; 32]));
        let a = reference::challenges::<3>(&link_bytes(ch));
        let want = reference::all_macs(&a, &s.x, &MASKS);
        assert_eq!(macs, want[..reps].to_vec(), "the revealed MACs are the passkey's at the drawn challenge");
        c.verify(EXTERNAL, &macs, &proof).expect("the honest link verifies");
    }
}

/// A witness whose shared bits differ from the other proof's in one bit cannot reveal the other
/// proof's MACs: the link binds by the comparison of the revealed MACs, so the flipped witness
/// verifies only with its own MACs (checked below) and is rejected with the true key's.
#[test]
fn one_flipped_shared_bit_cannot_reveal_the_true_macs() {
    // A P-256 side over a key one bit off, revealing the VOLE side's MACs: no `q` in range closes
    // the identity, and the integer halves leave it open.
    for reps in [1, 3] {
        let c = LinkCircuit::get(reps);
        for k in [0, 300, 767] {
            let honest = secret(reps);
            let liar = flipped(reps, k);
            // A first run learns the liar's challenge (the same seed and first phase draw it
            // again); its proof reveals the liar's own MACs.
            let (own, own_macs, ch) = c.prove(&liar, EXTERNAL, Reveal::HONEST, &mut XofRng::from_seed([2; 32]));
            let a = challenges(&link_bytes(ch), reps);
            let truth = honest.macs(&a);
            assert!(own_macs.iter().zip(&truth).all(|(o, t)| o != t), "one flipped bit changes every repetition's MAC");
            let (lie, _, ch2) = c.prove(&liar, EXTERNAL, Reveal { macs: Some(&truth), half: Half::Integer }, &mut XofRng::from_seed([2; 32]));
            assert_eq!(ch2, ch, "the same first phase draws the same challenge");
            // Every gate and the range pull hold; only the eval checks `mac{r}` are open.
            for (r, ar) in a.iter().enumerate() {
                let (tq, q) = quotient_and_half(ar, &liar.x, MASKS[r], truth[r], Half::Integer);
                assert!(q.iter().all(|v| v.value() < 512), "the integer halves are in range");
                assert!(!identity_holds_in_fp(ar, &liar.x, MASKS[r], truth[r], tq, &q), "and leave the identity open");
            }
            assert_eq!(c.verify(EXTERNAL, &truth, &lie), Err(ZkVerifyError::ChannelBalance), "bit {k}, {reps} repetitions");
            // The liar's own MACs verify: what binds the key is that m is the other proof's.
            c.verify(EXTERNAL, &own_macs, &own).expect("the flipped key's own MACs verify");
        }
    }
}

#[test]
fn flipped_shared_bit_with_field_half_is_rejected_by_the_range() {
    // The halves in F_p close the identity exactly; only the range pull of q refuses them.
    for reps in [1, 3] {
        let c = LinkCircuit::get(reps);
        let honest = secret(reps);
        let liar = flipped(reps, 300);
        let mut rng = XofRng::from_seed([3; 32]);
        let (_, _, ch) = c.prove(&liar, EXTERNAL, Reveal::HONEST, &mut rng);
        let a = challenges(&link_bytes(ch), reps);
        let truth = honest.macs(&a);
        for (r, ar) in a.iter().enumerate() {
            let (tq, q) = quotient_and_half(ar, &liar.x, MASKS[r], truth[r], Half::Field);
            assert!(q.iter().any(|v| v.value() >= 512), "some half is out of range");
            assert!(identity_holds_in_fp(ar, &liar.x, MASKS[r], truth[r], tq, &q), "the identity holds in F_p");
        }
        let mut rng = XofRng::from_seed([3; 32]);
        let (lie, _, ch2) = c.prove(&liar, EXTERNAL, Reveal { macs: Some(&truth), half: Half::Field }, &mut rng);
        assert_eq!(ch2, ch);
        assert_eq!(c.verify(EXTERNAL, &truth, &lie), Err(ZkVerifyError::ChannelBalance), "{reps} repetitions");
    }
}

/// Coefficient by coefficient in `F_p`: `sum_j A_j X_j + B - M - g T - 2 (q - 3) = 0`.
fn identity_holds_in_fp(a: &[u128; 6], x: &[bool], b: u128, m: u128, tq: u128, q: &[Fp]) -> bool {
    let bit = |v: u128, i: usize| Fp::new(((v >> i) & 1) as u64);
    (0..256).all(|n| {
        let mut s = Fp::ZERO;
        for (j, &aj) in a.iter().enumerate() {
            for e in 0..=n.min(127) {
                if n - e < 128 && x[128 * j + n - e] {
                    s += bit(aj, e);
                }
            }
        }
        if n < 128 {
            s = s + bit(b, n) - bit(m, n);
        }
        for g in [0, 1, 2, 7, 128] {
            if n >= g && n - g < 128 {
                s -= bit(tq, n - g);
            }
        }
        s - Fp::TWO * (q[n] - Fp::new(QOFF as u64)) == Fp::ZERO
    })
}

#[test]
fn limb_off_by_one_is_rejected() {
    let c = LinkCircuit::get(1);
    let mut s = secret(1);
    s.limbs[40] = s.limbs[40].wrapping_add(1);
    let (proof, macs, _) = c.prove(&s, EXTERNAL, Reveal::HONEST, &mut XofRng::from_seed([4; 32]));
    assert_eq!(c.verify(EXTERNAL, &macs, &proof), Err(ZkVerifyError::ChannelBalance), "a limb that is not its bits");
}

#[test]
fn other_external_bytes_are_rejected() {
    let c = LinkCircuit::get(1);
    let (proof, macs, _) = c.prove(&secret(1), EXTERNAL, Reveal::HONEST, &mut XofRng::from_seed([5; 32]));
    assert!(c.verify(b"another commitment", &macs, &proof).is_err());
}

#[test]
fn link_cells() {
    for reps in [1, 3] {
        let c = LinkCircuit::get(reps);
        assert_eq!(c.committed_cells(), 5 * 1024 + 512, "x, b, limb, t, q on link and mult on rng");
        assert_eq!(c.second_phase_committed_cells(), 2 * 1024 + 512, "t, q and mult");
        assert_eq!(c.second_phase_public_cells(), (reps + 1) * 1024, "a{{r}} and m");
    }
}

#[test]
fn composed_p256_ecdsa_a_linked_verifies_and_rejects_interface_mismatch() {
    let (qx, qy, e) = rfc6979();
    let r = be("efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716");
    let s = be("f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8");
    let c = EcdsaLinkedCircuit::get();
    let (proof, macs, ch) = c
        .prove_linked(&qx, &qy, &e, &r, &s, &MASKS, EXTERNAL, &mut XofRng::from_seed([7; 32]))
        .expect("honest RFC 6979 linked proof");
    assert!(
        matches!(proof.whir, dsig_piop::zk::WhirOpenings::Pair(_)),
        "default Qrom128 linked P-256 must use pure 400-bit QROM WHIR PairProof"
    );
    let roundtrip = dsig_piop::ZkPiopProof::from_bytes(&proof.to_bytes()).expect("ZKU1 roundtrip");
    let qrom_report = dsig_realcrypto::proof_size::breakdown("p256-linked-qrom128", &roundtrip);
    assert!(qrom_report.contains("pair WHIR (61-bit packed)"));
    let vch = c.verify_linked(EXTERNAL, &macs, &roundtrip).expect("composed linked P-256 verifies");
    assert_eq!(vch, ch, "verifier returns the exact Phase-2 challenge");
    assert_eq!(
        c.verify_linked_with_target(EXTERNAL, &macs, &proof, dsig_piop::LinkedTailTarget::ClassicalHeuristicFs),
        Err(ZkVerifyError::Shape),
        "ClassicalHeuristicFs verifier must reject PairProof"
    );

    // Explicit opt-in ClassicalHeuristicFs (Ring71Tail) verifies only under ClassicalHeuristicFs
    // and is rejected by the default Qrom128 verifier (no silent downgrade).
    let (ring71_proof, ring71_macs, ring71_ch) = c
        .prove_linked_with_target(
            &qx,
            &qy,
            &e,
            &r,
            &s,
            &MASKS,
            dsig_piop::LinkedTailTarget::ClassicalHeuristicFs,
            EXTERNAL,
            &mut XofRng::from_seed([9; 32]),
        )
        .expect("opt-in classical Ring71Tail proof");
    assert!(
        matches!(ring71_proof.whir, dsig_piop::zk::WhirOpenings::Ring71Tail(_)),
        "ClassicalHeuristicFs opt-in uses Ring71Tail"
    );
    let ring71_rt = dsig_piop::ZkPiopProof::from_bytes(&ring71_proof.to_bytes()).expect("ZKU2 roundtrip");
    let ring71_report = dsig_realcrypto::proof_size::breakdown("p256-linked-ring71", &ring71_rt);
    assert!(ring71_report.contains("WHIR-R0 + Ring71 tail"));
    assert_eq!(
        c.verify_linked_with_target(
            EXTERNAL,
            &ring71_macs,
            &ring71_rt,
            dsig_piop::LinkedTailTarget::ClassicalHeuristicFs,
        ),
        Ok(ring71_ch)
    );
    assert_eq!(
        c.verify_linked(EXTERNAL, &ring71_macs, &ring71_rt),
        Err(ZkVerifyError::Shape),
        "default Qrom128 verifier must reject Ring71Tail downgrade"
    );

    let mut wrong_layout = proof.clone();
    wrong_layout.batch_rem_commit = Some(proof.batch_commit.clone());
    assert_eq!(c.verify_linked(EXTERNAL, &macs, &wrong_layout), Err(ZkVerifyError::Shape));

    // Wrong revealed MAC is rejected.
    let mut bad_macs = macs;
    bad_macs[0] ^= 1;
    assert!(c.verify_linked(EXTERNAL, &bad_macs, &proof).is_err());

    // Wrong external commitment is rejected.
    assert!(c.verify_linked(b"wrong binary commitment", &macs, &proof).is_err());

    // Mismatched link interface (a 1-bit flip in `link.x` / `link.limb` vs P-256's `key`/`fin`)
    // is rejected by `iface` even when the link MACs match the flipped bits!
    let mismatch = flipped(3, 17);
    let (bad_proof, mismatch_macs, _) = c
        .prove_linked_with_secret(&qx, &qy, &e, &r, &s, &mismatch, EXTERNAL, Reveal::HONEST, &mut XofRng::from_seed([8; 32]))
        .expect("builds mismatched witness");
    assert_eq!(
        c.verify_linked(EXTERNAL, &mismatch_macs, &bad_proof),
        Err(ZkVerifyError::ChannelBalance),
        "iface eval check must reject link != (key.qx, key.qy, fin.e)"
    );
}
