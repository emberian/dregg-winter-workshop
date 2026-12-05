//! End-to-end discharge of `dsig-piop` Keccak obligations through `Keccak-GKR` + the ring-switch
//! seam, and wired + hiding Libra-masked tick folding of `leanSPHINCS`, XMSS, and QUASI committee
//! envelopes.

use dsig_agg::quasi::{self, QuasiCommittee, QuasiSigningKey};
use dsig_agg::sphincs;
use dsig_agg::symphony_tick::{
    DischargeError, KeccakDischargeProof, SeamOracle, TickError, TickMember, TickStatement, TickWitness,
    prove_keccak_discharge, prove_wired_tick, prove_zk_wired_tick, verify_keccak_discharge, verify_wired_tick,
    verify_zk_wired_tick,
};
use dsig_agg::xmss::XmssKey;
use dsig_binfield::BinExt;
use dsig_field::keccak::{RC, hash_leaf, keccak_p, round};
use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_piop::{PiopDescriptor, Witness, prove, verify};

const KECCAK_CBOR: &[u8] = include_bytes!("../../dsig-piop/descriptors/keccak_calls.dsig.cbor");
const KECCAK_PIN: &str = "1f7ad576ba8747391fef24080640ad498a43ac14cf8908739336df237016e7c3";
const PROTOCOL: &[u8] = b"dsig-agg/tests/discharge";

fn descriptor() -> PiopDescriptor {
    let pin: [u8; 32] = core::array::from_fn(|i| u8::from_str_radix(&KECCAK_PIN[2 * i..2 * i + 2], 16).unwrap());
    PiopDescriptor::from_canonical_dcbor(KECCAK_CBOR, &pin).unwrap()
}

fn bits(s: &[u64; 25]) -> Vec<u64> {
    (0..2048).map(|j| if j < 1600 { s[j / 64] >> (j % 64) & 1 } else { 0 }).collect()
}

/// Honest bit tables for `permute24` (with midpoint) and `permute12`, with `flip` = `(table, bit)`.
fn witness<'d>(desc: &'d PiopDescriptor, flip: Option<(&str, usize)>) -> Witness<'d> {
    let a: [u64; 25] = core::array::from_fn(|i| 0x0123_4567_89ab_cdefu64.rotate_left(i as u32) ^ i as u64);
    let mut mid = a;
    RC[..12].iter().for_each(|rc| round(&mut mid, *rc));
    let mut out = mid;
    RC[12..].iter().for_each(|rc| round(&mut out, *rc));
    let b: [u64; 25] = core::array::from_fn(|i| (i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let mut b12 = b;
    keccak_p(&mut b12, 12);
    let mut w = Witness::new(desc);
    for (t, s) in [("kin", a), ("kmid", mid), ("kout", out), ("tin", b), ("tout", b12)] {
        let mut v = bits(&s);
        if let Some((ft, at)) = flip
            && ft == t
        {
            v[at] ^= 1;
        }
        w.set(t, "bit", v.into_iter().map(Fp::new).collect()).unwrap();
    }
    w
}

/// PIOP prove with the seam oracle, PIOP verify, and the discharge prover.
fn run(w: &Witness) -> (dsig_piop::Claims, Result<KeccakDischargeProof, DischargeError>) {
    let desc = w.descriptor();
    let mut oracle = SeamOracle::new(desc, XofRng::from_seed([11; 32])).unwrap();
    let (proof, _) = prove(w, &mut oracle, &mut Transcript::new(PROTOCOL)).unwrap();
    let claims = verify(&w.public_inputs(), &proof, &mut Transcript::new(PROTOCOL)).expect("PIOP accepts");
    let discharge = prove_keccak_discharge(&mut oracle, &claims);
    (claims, discharge)
}

#[test]
fn piop_keccak_obligations_discharged_end_to_end() {
    let desc = descriptor();
    let (claims, discharge) = run(&witness(&desc, None));
    assert_eq!(claims.keccak.len(), 2);
    let dp = discharge.unwrap();
    assert_eq!(dp.calls.len(), 2);
    assert!(dp.calls[0].line.is_some() && dp.calls[1].line.is_none());
    assert_eq!(dp.calls[0].openings.len(), 3);
    let residual = verify_keccak_discharge(&desc, &claims, &dp).unwrap();
    assert!(residual.commitments.is_empty() && residual.evals.is_empty() && residual.keccak.is_empty());

    let mut bad = dp.clone();
    bad.calls[0].line.as_mut().unwrap()[3] ^= BinExt::ONE;
    assert!(verify_keccak_discharge(&desc, &claims, &bad).is_err());
    let mut bad = dp.clone();
    bad.calls[1].openings.swap(0, 1);
    assert!(matches!(verify_keccak_discharge(&desc, &claims, &bad), Err(DischargeError::RingSwitch { .. })));
    let mut bad = dp.clone();
    bad.calls.pop();
    assert_eq!(verify_keccak_discharge(&desc, &claims, &bad), Err(DischargeError::ProofShape));

    let mut moved = claims.clone();
    moved.evals[2].value += dsig_field::Ext5::ONE;
    assert!(verify_keccak_discharge(&desc, &moved, &dp).is_err());
}

#[test]
fn non_permutation_bits_are_caught_by_the_discharge() {
    let desc = descriptor();
    for flip in [("kout", 5), ("kmid", 1599), ("kin", 64), ("tout", 0), ("tin", 777)] {
        let (claims, discharge) = run(&witness(&desc, Some(flip)));
        match discharge {
            Err(e) => eprintln!("{flip:?}: prover refused: {e:?}"),
            Ok(dp) => {
                let r = verify_keccak_discharge(&desc, &claims, &dp);
                eprintln!("{flip:?}: verifier: {r:?}");
                assert!(r.is_err(), "{flip:?} accepted");
            }
        }
    }
}

#[test]
fn wired_and_hiding_tick_folds_sphincs_xmss_and_quasi_envelopes() {
    let seed = [42u8; 32];
    let pk = sphincs::key_gen(&seed);
    let msgs: Vec<[u8; 32]> = (0..2u8).map(|i| [i + 1; 32]).collect();
    let sigs: Vec<_> = msgs.iter().map(|m| sphincs::sign(&seed, m)).collect();

    let xkey = XmssKey::generate(&[5u8; 32], 9);
    let xpk = xkey.public_key();
    let xmsgs: Vec<[u8; 32]> = (0..3u8).map(|i| [0x40 + i; 32]).collect();
    let xsigs: Vec<_> = xmsgs.iter().enumerate().map(|(i, m)| xkey.sign(i as u32, m)).collect();

    let q_params = quasi::QuasiParams::randomized(1, 8, &[0x23; 32], 1).unwrap();
    let q_keys: Vec<_> = (0..q_params.n() as u32)
        .map(|i| {
            let mut sk = [0x88u8; 32];
            sk[..4].copy_from_slice(&i.to_le_bytes());
            QuasiSigningKey::generate(&q_params, i, &sk).unwrap()
        })
        .collect();
    let committee =
        QuasiCommittee::new(q_params.clone(), q_keys.iter().map(QuasiSigningKey::verification_key).collect()).unwrap();
    let q_stmt = [0x91u8; 32];
    let shares: Vec<_> = q_keys.into_iter().take(q_params.quorum()).map(|k| k.sign(&q_stmt)).collect();
    let att = quasi::combine(&committee, &q_stmt, shares).unwrap();

    let stmt = TickStatement {
        anchor: hash_leaf(b"tick-test"),
        members: vec![
            TickMember::Sphincs(msgs.iter().map(|m| (pk, *m)).collect()),
            TickMember::Xmss(xmsgs.iter().map(|m| (xpk, *m)).collect()),
            TickMember::Quasi { committee, statement: q_stmt },
        ],
    };
    let wit = [TickWitness::Sphincs(&sigs), TickWitness::Xmss(&xsigs), TickWitness::Quasi(&att)];

    // 1. Plain wired tick (XMSS + leanSPHINCS + QUASI).
    let proof = prove_wired_tick(&stmt, &wit).unwrap();
    verify_wired_tick(&stmt, &proof).unwrap();

    // Statement binding: a different message, anchor, or committee statement rejects.
    let mut other = stmt.clone();
    if let TickMember::Xmss(e) = &mut other.members[1] {
        e[2].1[0] ^= 1;
    }
    assert!(verify_wired_tick(&other, &proof).is_err());
    let mut other = stmt.clone();
    other.anchor[0] ^= 1;
    assert!(verify_wired_tick(&other, &proof).is_err());
    let mut bad = proof.clone();
    bad.batch.commitment.root[3] ^= 1;
    assert!(verify_wired_tick(&stmt, &bad).is_err());

    // Prover refuses an invalid signature or witness of the wrong kind.
    let mut xbad = xsigs.clone();
    xbad[1].wots[0][0] ^= 1;
    assert_eq!(
        prove_wired_tick(&stmt, &[TickWitness::Sphincs(&sigs), TickWitness::Xmss(&xbad), TickWitness::Quasi(&att)]),
        Err(TickError::InvalidSignature { member: 1, entry: 1 })
    );
    assert_eq!(
        prove_wired_tick(&stmt, &[TickWitness::Xmss(&xsigs), TickWitness::Xmss(&xsigs), TickWitness::Quasi(&att)]),
        Err(TickError::WitnessShape(0))
    );

    // 2. Hiding Libra-masked wired tick on a compact mixed slice (1 leanSPHINCS + 1 XMSS + QUASI).
    let zk_stmt = TickStatement {
        anchor: hash_leaf(b"zk-tick-test"),
        members: vec![
            TickMember::Sphincs(vec![(pk, msgs[0])]),
            TickMember::Xmss(vec![(xpk, xmsgs[0])]),
            stmt.members[2].clone(),
        ],
    };
    let zk_wit = [
        TickWitness::Sphincs(&sigs[..1]),
        TickWitness::Xmss(&xsigs[..1]),
        TickWitness::Quasi(&att),
    ];
    let zk_p1 = prove_zk_wired_tick(&zk_stmt, &zk_wit, &mut XofRng::from_seed([0xaa; 32])).unwrap();
    let zk_p2 = prove_zk_wired_tick(&zk_stmt, &zk_wit, &mut XofRng::from_seed([0xbb; 32])).unwrap();
    verify_zk_wired_tick(&zk_stmt, &zk_p1).unwrap();
    verify_zk_wired_tick(&zk_stmt, &zk_p2).unwrap();
    assert_ne!(zk_p1.batch.table_commitment, zk_p2.batch.table_commitment);
    assert_ne!(zk_p1.batch.mask_commitment, zk_p2.batch.mask_commitment);
    let mut bad_zk = zk_p1;
    bad_zk.wiring.table_eval_masked ^= BinExt::ONE;
    assert!(verify_zk_wired_tick(&zk_stmt, &bad_zk).is_err());
}
