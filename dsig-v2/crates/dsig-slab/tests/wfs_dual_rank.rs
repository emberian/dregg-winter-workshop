//! End-to-end `ZkSlab` (`SLBC v2`) verification & anti-spoofing test for
//! `Dsig.Logic.WfsDualRank.emitWfsDualRankCircuit`.
//!
//! The `SLBC v2` circuit (`descriptors/wfs_dual_rank_demo.slbc`, 1 `UniformRowBlock` over 7 atoms
//! + 95 flat `Borrow64Eq` & closure rows, 0 `mulRows`) is emitted directly from Lean 4 for
//! `reasonsDemoProgram`:
//! * `0: delegated` (fact -> `T*`),
//! * `1: grant <- delegated, ~revoked` (`T*`),
//! * `2: revoked` (no rules -> `F*`),
//! * `3: adminA <- adminB`, `4: adminB <- adminA` (circular positive cycle -> `F*`),
//! * `5: conflictA <- ~conflictB`, `6: conflictB <- ~conflictA` (even negative cycle -> `U*`).

use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};

const DEMO_SLBC: &[u8] = include_bytes!("descriptors/wfs_dual_rank_demo.slbc");

/// Ground normal Datalog rules of `Dsig.Logic.WfsDualRank.reasonsDemoProgram`.
const NUM_ATOMS: usize = 7;
const RULES: &[(usize, &[usize], &[usize])] = &[
    (0, &[], &[]),     // delegated
    (1, &[0], &[2]),   // grant <- delegated, ~revoked
    (3, &[4], &[]),    // adminA <- adminB
    (4, &[3], &[]),    // adminB <- adminA
    (5, &[], &[6]),    // conflictA <- ~conflictB
    (6, &[], &[5]),    // conflictB <- ~conflictA
];

fn compute_borrow64(a: u64, b: u64) -> u64 {
    let mut c = 0u64;
    let mut bin = 0u64;
    for i in 0..64 {
        let ai = (a >> i) & 1;
        let bi = (b >> i) & 1;
        let bout = bin ^ ((ai ^ bi) & (bi ^ bin));
        c |= bout << i;
        bin = bout;
    }
    c
}

/// Pack a candidate `(t, f, sigma, ell_s)` assignment into the 126-word witness layout of
/// `emitWfsDualRankCircuit reasonsDemoProgram`, computing honest borrow words, masks, and
/// rule-summary arena entries for the candidate assignment.
fn pack_candidate_witness(
    t: [bool; NUM_ATOMS],
    f: [bool; NUM_ATOMS],
    sigma: [u64; NUM_ATOMS],
    ell_s: [u64; NUM_ATOMS],
) -> (Vec<u64>, Vec<u64>) {
    let arena_len = 8usize; // 2^3 >= 6 rules
    let mut valid_t = [false; 6];
    let mut valid_s = [false; 6];
    for (i, &(head, pos, neg)) in RULES.iter().enumerate() {
        valid_t[i] = pos.iter().all(|&b| t[b] && sigma[b] < sigma[head])
            && neg.iter().all(|&c| f[c] && sigma[c] < sigma[head]);
        valid_s[i] = neg.iter().all(|&c| !t[c]) && pos.iter().all(|&b| !f[b] && ell_s[b] < ell_s[head]);
    }
    let mut arena = vec![0u64; arena_len];
    for (i, &(head, _, _)) in RULES.iter().enumerate() {
        arena[i] = (head as u64) | ((valid_t[i] as u64) << 32) | ((valid_s[i] as u64) << 33);
    }

    let mut pub_io = Vec::with_capacity(2 * NUM_ATOMS);
    let mut w = Vec::with_capacity(126);
    for a in 0..NUM_ATOMS {
        let tw = u64::from(t[a]);
        let fw = u64::from(f[a]);
        pub_io.push(tw);
        pub_io.push(fw);
        let t_mask = if t[a] { u64::MAX } else { 0 };
        let f_mask = if f[a] { u64::MAX } else { 0 };
        let rt = RULES.iter().enumerate().find(|&(i, &(h, _, _))| h == a && valid_t[i]).map_or(0, |(i, _)| i);
        let rs = RULES.iter().enumerate().find(|&(i, &(h, _, _))| h == a && valid_s[i]).map_or(0, |(i, _)| i);
        w.extend_from_slice(&[tw, fw, sigma[a], ell_s[a], t_mask, f_mask, rt as u64, arena[rt], rs as u64, arena[rs]]);
    }
    w.extend_from_slice(&arena);

    for (i, &(head, pos, neg)) in RULES.iter().enumerate() {
        w.push(u64::from(valid_t[i]));
        w.push(u64::from(valid_s[i]));
        let mut blks = Vec::new();
        for &b in pos {
            let cb = compute_borrow64(sigma[b], sigma[head]);
            let db = compute_borrow64(ell_s[b], ell_s[head]);
            let eb = compute_borrow64(sigma[head], sigma[b]);
            let blk = u64::from(f[b]) & ((eb >> 63) ^ 1);
            w.extend_from_slice(&[cb, db, eb, blk]);
            blks.push(blk);
        }
        for &c in neg {
            let cc = compute_borrow64(sigma[c], sigma[head]);
            let blk = u64::from(t[c]) & (cc >> 63);
            w.extend_from_slice(&[cc, blk]);
            blks.push(blk);
        }
        let mut acc = u64::from(f[head]);
        for blk in blks {
            acc &= blk ^ 1;
            w.push(acc);
        }
        let mut body_t = 1u64;
        for &b in pos {
            body_t &= u64::from(t[b]);
            w.push(body_t);
        }
        for &c in neg {
            body_t &= u64::from(f[c]);
            w.push(body_t);
        }
        let mut body_s = 1u64;
        for &b in pos {
            body_s &= u64::from(f[b]) ^ 1;
            w.push(body_s);
        }
        for &c in neg {
            body_s &= u64::from(t[c]) ^ 1;
            w.push(body_s);
        }
    }
    (pub_io, w)
}

#[test]
fn wfs_dual_rank_honest_verifies_on_zkslab_and_spoofs_rejected() {
    let circuit = LoadedSlabCircuit::from_slbc_bytes(DEMO_SLBC).expect("load Lean-emitted SLBC v2");
    assert_eq!(circuit.block_count(), 1, "SLBC v2 single UniformRowBlock over all atoms");
    assert_eq!(circuit.num_words(), 126);
    assert_eq!(circuit.pub_io_len(), 14);

    // Canonical WFS(P):
    // 0 (delegated)=T, 1 (grant)=T, 2 (revoked)=F, 3 (adminA)=F, 4 (adminB)=F, 5 (conflictA)=U, 6 (conflictB)=U.
    let honest_t = [true, true, false, false, false, false, false];
    let honest_f = [false, false, true, true, true, false, false];
    let honest_sigma = [1, 2, 1, 1, 1, 0, 0];
    let honest_ell_s = [1, 2, 0, 0, 0, 1, 1];
    let (pub_io, witness) = pack_candidate_witness(honest_t, honest_f, honest_sigma, honest_ell_s);
    assert_eq!(pub_io, vec![1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0]);
    circuit.check_witness(&pub_io, &witness).expect("honest WFS(P) satisfies SLBC v2 circuit");

    // End-to-end hiding ZkSlab proof & verification on Uniform + SLP1 wire roundtrip.
    let mut rng = XofRng::from_seed([0xD7; 32]);
    {
        let proof = prove_slab_circuit(
            &circuit,
            &pub_io,
            &witness,
            b"reasons/wfs-dual-rank/v1",
            BinZkProfile::Everyday80,
            dsig_binfield::Destination::Offchain,
            &mut rng,
        )
        .expect("prove honest WFS(P) on ZkSlab");
        let proof_bytes = proof.to_bytes();
        let decoded = SlabCircuitProof::from_bytes(&proof_bytes).expect("decode SLP1 proof");
        verify_slab_circuit(
            &circuit,
            &pub_io,
            b"reasons/wfs-dual-rank/v1",
            BinZkProfile::Everyday80,
            dsig_binfield::Destination::Offchain,
            &decoded,
        )
        .expect("verify honest WFS(P) on ZkSlab");

        // Verifier rejects a forged pub_io claiming adminA=T or conflictA=T against the honest proof.
        let mut forged_pub_admin = pub_io.clone();
        forged_pub_admin[6] = 1;
        forged_pub_admin[7] = 0;
        assert!(verify_slab_circuit(
            &circuit,
            &forged_pub_admin,
            b"reasons/wfs-dual-rank/v1",
            BinZkProfile::Everyday80,
            dsig_binfield::Destination::Offchain,
            &decoded,
        )
        .is_err());

        let mut forged_pub_conflict = pub_io.clone();
        forged_pub_conflict[10] = 1;
        forged_pub_conflict[13] = 1;
        assert!(verify_slab_circuit(
            &circuit,
            &forged_pub_conflict,
            b"reasons/wfs-dual-rank/v1",
            BinZkProfile::Everyday80,
            dsig_binfield::Destination::Offchain,
            &decoded,
        )
        .is_err());
    }

    let ranks = [0u64, 1, 2, 3, u64::MAX - 1, u64::MAX];

    // Spoof 1: Circular Clark-completion spoof `adminA = T, adminB = T` rejected for all rank pairs.
    let mut spoof1_t = honest_t;
    let mut spoof1_f = honest_f;
    spoof1_t[3] = true;
    spoof1_t[4] = true;
    spoof1_f[3] = false;
    spoof1_f[4] = false;
    for &s3 in &ranks {
        for &s4 in &ranks {
            let mut sig = honest_sigma;
            let mut ell = honest_ell_s;
            sig[3] = s3;
            sig[4] = s4;
            ell[3] = s3;
            ell[4] = s4;
            let (p, w) = pack_candidate_witness(spoof1_t, spoof1_f, sig, ell);
            assert!(
                circuit.check_witness(&p, &w).is_err(),
                "Clark circular spoof adminA=T,adminB=T must be rejected for ranks ({s3}, {s4})"
            );
        }
    }

    // Spoof 2: Unfounded hiding-in-U spoof `adminA = U, adminB = U` rejected for all ell_S pairs.
    let mut spoof2_f = honest_f;
    spoof2_f[3] = false;
    spoof2_f[4] = false;
    for &e3 in &ranks {
        for &e4 in &ranks {
            let mut ell = honest_ell_s;
            ell[3] = e3;
            ell[4] = e4;
            let (p, w) = pack_candidate_witness(honest_t, spoof2_f, honest_sigma, ell);
            assert!(
                circuit.check_witness(&p, &w).is_err(),
                "Unfounded hiding spoof adminA=U,adminB=U must be rejected for ell_S ({e3}, {e4})"
            );
        }
    }

    // Spoof 3: 2-valued partial-fixpoint spoofs on `conflictA <- ~conflictB, conflictB <- ~conflictA`
    // (`conflictA = T, conflictB = F` and `conflictA = F, conflictB = T`) rejected for all sigma pairs!
    for (t5, f5, t6, f6, label) in [
        (true, false, false, true, "conflictA=T,conflictB=F"),
        (false, true, true, false, "conflictA=F,conflictB=T"),
    ] {
        let mut st = honest_t;
        let mut sf = honest_f;
        st[5] = t5;
        sf[5] = f5;
        st[6] = t6;
        sf[6] = f6;
        for &s5 in &ranks {
            for &s6 in &ranks {
                let mut sig = honest_sigma;
                sig[5] = s5;
                sig[6] = s6;
                let (p, w) = pack_candidate_witness(st, sf, sig, honest_ell_s);
                assert!(
                    circuit.check_witness(&p, &w).is_err(),
                    "2-valued spoof {label} must be rejected for sigma ({s5}, {s6})"
                );
            }
        }
    }
}

/// The compiled Lean check (`dsig_slab::witness_proof::lean_check`, `check_iff_sat`) on this
/// circuit, whose block reads the rule-summary arena (a witness-slice table): it accepts the honest
/// witness, refuses the circular spoof `adminA = adminB = T`, and on every witness with one word
/// changed (the public words following the witness) refuses exactly where Lean's locator names a
/// failing constraint.
#[test]
fn wfs_dual_rank_lean_check_and_locate() {
    use dsig_slab::witness_proof::{lean_check, lean_checkable, lean_locate};
    let circuit = LoadedSlabCircuit::from_slbc_bytes(DEMO_SLBC).expect("load Lean-emitted SLBC v2");
    assert!(lean_checkable(DEMO_SLBC));
    let honest_t = [true, true, false, false, false, false, false];
    let honest_f = [false, false, true, true, true, false, false];
    let (pub_io, witness) = pack_candidate_witness(honest_t, honest_f, [1, 2, 1, 1, 1, 0, 0], [1, 2, 0, 0, 0, 1, 1]);
    assert!(circuit.check_witness(&pub_io, &witness).is_ok());
    assert!(lean_check(DEMO_SLBC, &pub_io, &witness));
    let mut refused = 0;
    for i in 0..witness.len() {
        for flip in [1u64, 1 << 32, !0] {
            let mut w = witness.clone();
            w[i] ^= flip;
            let io: Vec<u64> = circuit.pub_io_words().iter().map(|&k| w[k]).collect();
            let none = lean_locate(DEMO_SLBC, false, &io, &w) == 0;
            assert_eq!(lean_check(DEMO_SLBC, &io, &w), none, "word {i} flip {flip:#x}");
            refused += usize::from(!none);
        }
    }
    assert!(refused > witness.len(), "{refused}");
    let mut spoof_t = honest_t;
    let mut spoof_f = honest_f;
    spoof_t[3] = true;
    spoof_t[4] = true;
    spoof_f[3] = false;
    spoof_f[4] = false;
    for sigma in [[1, 2, 1, 1, 2, 0, 0], [1, 2, 1, 2, 1, 0, 0]] {
        let (p, w) = pack_candidate_witness(spoof_t, spoof_f, sigma, [1, 2, 0, 0, 0, 1, 1]);
        assert!(circuit.check_witness(&p, &w).is_err());
        assert!(!lean_check(DEMO_SLBC, &p, &w));
    }
}
