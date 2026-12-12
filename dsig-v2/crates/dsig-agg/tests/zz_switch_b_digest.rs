// switch-b temporary byte control; never committed.
// switch-b temporary byte control; never committed.
// switch-b temporary byte control; never committed.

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
use dsig_agg::leanxmss::{AggregateStatement, PublicKey, SIG_SIZE, Signature, prove_aggregate};
use dsig_field::keccak::keccak256;
fn hx<T: core::fmt::Debug>(x: &T) -> String { keccak256(format!("{x:?}").as_bytes()).iter().map(|b| format!("{b:02x}")).collect() }

#[test]
fn zz_switch_b_digest() {
    let desc = descriptor();
    let (_, dp) = run(&witness(&desc, None));
    println!("SWB discharge {}", hx(&dp.unwrap()));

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
        .map(|i| { let mut sk = [0x88u8; 32]; sk[..4].copy_from_slice(&i.to_le_bytes()); QuasiSigningKey::generate(&q_params, i, &sk).unwrap() })
        .collect();
    let committee = QuasiCommittee::new(q_params.clone(), q_keys.iter().map(QuasiSigningKey::verification_key).collect()).unwrap();
    let q_stmt = [0x91u8; 32];
    let shares: Vec<_> = q_keys.into_iter().take(q_params.quorum()).map(|k| k.sign(&q_stmt)).collect();
    let att = quasi::combine(&committee, &q_stmt, shares).unwrap();
    let qp = quasi::prove_quasi_tick(&committee, &q_stmt, &att).unwrap();
    println!("SWB quasi {}", hx(&qp));
    let stmt = TickStatement {
        anchor: hash_leaf(b"tick-test"),
        members: vec![
            TickMember::Sphincs(msgs.iter().map(|m| (pk, *m)).collect()),
            TickMember::Xmss(xmsgs.iter().map(|m| (xpk, *m)).collect()),
            TickMember::Quasi { committee, statement: q_stmt },
        ],
    };
    let wit = [TickWitness::Sphincs(&sigs), TickWitness::Xmss(&xsigs), TickWitness::Quasi(&att)];
    println!("SWB wired {}", hx(&prove_wired_tick(&stmt, &wit).unwrap()));

    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/vectors/leanxmss");
    let bytes = std::fs::read(dir.join("aggregate/signers5.bin")).unwrap();
    let mut signers: Vec<_> = bytes.chunks_exact(64 + SIG_SIZE)
        .map(|r| (PublicKey::from_bytes(r[..32].try_into().unwrap()), <[u8; 32]>::try_from(&r[32..64]).unwrap(), Signature::from_bytes(&r[64..]).unwrap()))
        .collect();
    signers.sort_unstable_by_key(|(pk, m, _)| (pk.to_bytes(), *m));
    let st = AggregateStatement::new(hash_leaf(b"leanxmss-aggregate-test"), signers.iter().map(|(pk, m, _)| (*pk, *m)).collect());
    let sg: Vec<_> = signers.into_iter().map(|(.., s)| s).collect();
    println!("SWB leanxmss {}", hx(&prove_aggregate(&st, &sg).unwrap()));
}
