//! Release benchmark: wired and hiding Libra-masked tick folding of `leanSPHINCS`, XMSS, and
//! QUASI committee attestations into one committed `Keccak-GKR` + wiring + PCS proof (128-bit
//! QROM, 400-bit `TurboSHAKE256` roots), plus discharge of `dsig-piop` Keccak obligations through
//! the ring-switch seam.
//!
//! `cargo run --release -p dsig-agg --example bench_tick_aggregate [sphincs] [xmss] [small_sphincs] [small_xmss]`
//! (defaults `16 64 2 8`; `0 0` runs only the PIOP discharge).

use std::time::Instant;

use dsig_agg::quasi::{self, QuasiCommittee, QuasiSigningKey};
use dsig_agg::sphincs::{self, Message, Signature};
use dsig_agg::symphony_tick::{
    SeamOracle, TickCells, TickMember, TickStatement, TickWitness, prove_keccak_discharge, prove_wired_tick,
    prove_zk_wired_tick, verify_keccak_discharge, verify_wired_tick, verify_zk_wired_tick, wired_calls,
};
use dsig_agg::wiring::total_permutations;
use dsig_agg::xmss::{XMSS_LEAVES, XmssKey, XmssSignature};
use dsig_field::keccak::{RC, hash_leaf, keccak_p, round};
use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript, par};
use dsig_piop::{PiopDescriptor, Witness};

const KECCAK_CBOR: &[u8] = include_bytes!("../../dsig-piop/descriptors/keccak_calls.dsig.cbor");
const KECCAK_PIN: &str = "1f7ad576ba8747391fef24080640ad498a43ac14cf8908739336df237016e7c3";

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}

fn sphincs_fixture(count: usize) -> (TickMember, Vec<Signature>) {
    let seed = [42u8; 32];
    let pk = sphincs::key_gen(&seed);
    let unique = count.clamp(1, 44);
    let msgs: Vec<Message> = (0..unique).map(|i| core::array::from_fn(|b| (i * 31 + b) as u8)).collect();
    let sigs: Vec<Signature> = par::map_range(unique, 1, |i| sphincs::sign(&seed, &msgs[i]));
    let entries = (0..count).map(|i| (pk, msgs[i % unique])).collect();
    (TickMember::Sphincs(entries), (0..count).map(|i| sigs[i % unique].clone()).collect())
}

fn xmss_fixture(count: usize) -> (TickMember, Vec<XmssSignature>) {
    let keys: Vec<XmssKey> = par::map_range(count.div_ceil(XMSS_LEAVES), 1, |k| XmssKey::generate(&[0x5a; 32], k as u64));
    let per: Vec<_> = par::map_range(count, 8, |i| {
        let key = &keys[i / XMSS_LEAVES];
        let m: Message = core::array::from_fn(|b| (i as u64 >> (8 * (b % 8))) as u8 ^ b as u8);
        ((key.public_key(), m), key.sign((i % XMSS_LEAVES) as u32, &m))
    });
    let (entries, sigs) = per.into_iter().unzip();
    (TickMember::Xmss(entries), sigs)
}

fn bench_wired_tick(label: &str, stmt: &TickStatement, wit: &[TickWitness]) {
    let t = Instant::now();
    let proof = prove_wired_tick(stmt, wit).expect("wired prove");
    let prove_ms = ms(t);
    let verify_ms = median(
        (0..5)
            .map(|_| {
                let t = Instant::now();
                verify_wired_tick(stmt, &proof).expect("wired verify");
                ms(t)
            })
            .collect(),
    );
    let calls = wired_calls(stmt, &proof.hints).expect("calls");
    let cells = TickCells::for_active(total_permutations(&calls));
    println!(
        "[{label}] active_perms={} padded_perms=2^{} prove_ms={prove_ms:.1} (trace included) verify_ms={verify_ms:.2} proof_KiB={:.1} (wiring {:.1} KiB) cell_reduction={:.2}x",
        cells.active_permutations,
        cells.padded_permutations.trailing_zeros(),
        proof.byte_len() as f64 / 1024.0,
        proof.wiring.byte_len() as f64 / 1024.0,
        cells.per_round_trace_bits as f64 / cells.committed_bits as f64,
    );
}

fn bench_zk_wired_tick(label: &str, stmt: &TickStatement, wit: &[TickWitness]) {
    let mut rng = XofRng::from_seed([0x77; 32]);
    let t = Instant::now();
    let proof = prove_zk_wired_tick(stmt, wit, &mut rng).expect("zk wired prove");
    let prove_ms = ms(t);
    let verify_ms = median(
        (0..3)
            .map(|_| {
                let t = Instant::now();
                verify_zk_wired_tick(stmt, &proof).expect("zk wired verify");
                ms(t)
            })
            .collect(),
    );
    let calls = wired_calls(stmt, &proof.hints).expect("calls");
    let cells = TickCells::for_active(total_permutations(&calls));
    println!(
        "[{label}] active_perms={} padded_perms=2^{} prove_ms={prove_ms:.1} verify_ms={verify_ms:.2} proof_KiB={:.1} (gkr {:.1} KiB, wiring {:.1} KiB)",
        cells.active_permutations,
        cells.padded_permutations.trailing_zeros(),
        proof.byte_len() as f64 / 1024.0,
        proof.batch.gkr.byte_len() as f64 / 1024.0,
        proof.wiring.byte_len() as f64 / 1024.0,
    );
}

fn bench_quasi() {
    let (f, d) = (103, 3);
    let params = quasi::QuasiParams::randomized(f, d, &[0x71u8; 32], 1).expect("params");
    let q = params.quorum();
    let keys: Vec<QuasiSigningKey> = par::map_range(params.n(), 4, |i| {
        let mut sk = [0u8; 32];
        sk[..8].copy_from_slice(&(i as u64).to_le_bytes());
        QuasiSigningKey::generate(&params, i as u32, &sk).expect("keygen")
    });
    let committee = QuasiCommittee::new(params.clone(), keys.iter().map(QuasiSigningKey::verification_key).collect()).expect("committee");
    let statement: [u8; 32] = core::array::from_fn(|i| (i * 13 + 1) as u8);
    let shares: Vec<_> = keys.into_iter().take(q).map(|k| k.sign(&statement)).collect();
    let att = quasi::combine(&committee, &statement, shares).expect("combine");
    let calls = quasi::quorum_calls(&committee, &statement, &att.signers()).expect("calls");
    let perms = total_permutations(&calls);
    let standalone_ms = median(
        (0..7)
            .map(|_| {
                let t = Instant::now();
                quasi::verify_quasi_quorum(&committee, &statement, &att).expect("quorum");
                ms(t)
            })
            .collect(),
    );
    let t = Instant::now();
    let proof = quasi::prove_quasi_tick(&committee, &statement, &att).expect("quasi prove");
    let prove_ms = ms(t);
    let verify_ms = median(
        (0..7)
            .map(|_| {
                let t = Instant::now();
                quasi::verify_quasi_tick(&committee, &statement, &proof).expect("quasi verify");
                ms(t)
            })
            .collect(),
    );
    println!(
        "[QUASI n={} f={f} d={d}] quorum={q} perms={perms} ({:.1}/share) attestation_KiB={:.1} standalone_verify_ms={standalone_ms:.2} fold_prove_ms={prove_ms:.1} fold_verify_ms={verify_ms:.2} fold_proof_KiB={:.1}",
        params.n(),
        perms as f64 / q as f64,
        att.byte_len() as f64 / 1024.0,
        proof.byte_len() as f64 / 1024.0,
    );
}

fn bench_piop_discharge() {
    let pin: [u8; 32] = core::array::from_fn(|i| u8::from_str_radix(&KECCAK_PIN[2 * i..2 * i + 2], 16).unwrap());
    let desc = PiopDescriptor::from_canonical_dcbor(KECCAK_CBOR, &pin).unwrap();
    let bits = |s: &[u64; 25]| -> Vec<Fp> { (0..2048).map(|j| Fp::new(if j < 1600 { s[j / 64] >> (j % 64) & 1 } else { 0 })).collect() };
    let a: [u64; 25] = core::array::from_fn(|i| (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let mut mid = a;
    RC[..12].iter().for_each(|rc| round(&mut mid, *rc));
    let mut out = mid;
    RC[12..].iter().for_each(|rc| round(&mut out, *rc));
    let mut b12 = out;
    keccak_p(&mut b12, 12);
    let mut w = Witness::new(&desc);
    for (t, s) in [("kin", a), ("kmid", mid), ("kout", out), ("tin", out), ("tout", b12)] {
        w.set(t, "bit", bits(&s)).unwrap();
    }
    let mut prove_ms = Vec::new();
    let mut verify_ms = Vec::new();
    let mut size = 0;
    for _ in 0..5 {
        let t = Instant::now();
        let mut oracle = SeamOracle::new(&desc, XofRng::from_os().unwrap()).unwrap();
        let (proof, _) = dsig_piop::prove(&w, &mut oracle, &mut Transcript::new(b"bench")).unwrap();
        let claims = dsig_piop::verify(&w.public_inputs(), &proof, &mut Transcript::new(b"bench")).unwrap();
        let dp = prove_keccak_discharge(&mut oracle, &claims).unwrap();
        prove_ms.push(ms(t));
        size = proof.as_bytes().len() + dp.byte_len();
        let t = Instant::now();
        let claims = dsig_piop::verify(&w.public_inputs(), &proof, &mut Transcript::new(b"bench")).unwrap();
        let residual = verify_keccak_discharge(&desc, &claims, &dp).unwrap();
        assert!(residual.evals.is_empty());
        verify_ms.push(ms(t));
    }
    println!(
        "[piop-keccak-discharge] calls=2 (Keccak24 checkpointed with midpoint + TurboSHAKE12, 1 instance each, 5 ring-switch openings) prove_ms={:.1} verify_ms={:.1} proof_KiB={:.1}",
        median(prove_ms),
        median(verify_ms),
        size as f64 / 1024.0
    );
}

fn main() {
    let arg = |i: usize, d: usize| std::env::args().nth(i).and_then(|s| s.parse().ok()).unwrap_or(d);
    let (n_sphincs, n_xmss, small_s, small_x) = (arg(1, 16), arg(2, 64), arg(3, 2), arg(4, 8));
    println!("threads={}", par::threads());

    bench_piop_discharge();
    if n_sphincs == 0 && n_xmss == 0 {
        return;
    }

    let t = Instant::now();
    let (sph, sph_sigs) = sphincs_fixture(n_sphincs.max(small_s));
    let (xm, xm_sigs) = xmss_fixture(n_xmss.max(small_x));
    println!("fixture_sign_ms={:.0}", ms(t));
    let anchor = hash_leaf(b"bench-tick-aggregate");
    let (TickMember::Sphincs(se), TickMember::Xmss(xe)) = (&sph, &xm) else { unreachable!() };

    let small_xmss = TickStatement { anchor, members: vec![TickMember::Xmss(xe[..small_x].to_vec())] };
    bench_wired_tick("wired-XMSS", &small_xmss, &[TickWitness::Xmss(&xm_sigs[..small_x])]);
    bench_zk_wired_tick("zk-wired-XMSS", &small_xmss, &[TickWitness::Xmss(&xm_sigs[..small_x])]);

    let small_mixed = TickStatement {
        anchor,
        members: vec![TickMember::Sphincs(se[..small_s].to_vec()), TickMember::Xmss(xe[..small_x].to_vec())],
    };
    bench_wired_tick(
        "wired-leanSPHINCS+XMSS",
        &small_mixed,
        &[TickWitness::Sphincs(&sph_sigs[..small_s]), TickWitness::Xmss(&xm_sigs[..small_x])],
    );
    bench_quasi();

    let s_only = TickStatement { anchor, members: vec![TickMember::Sphincs(se[..n_sphincs].to_vec())] };
    bench_wired_tick("wired-leanSPHINCS", &s_only, &[TickWitness::Sphincs(&sph_sigs[..n_sphincs])]);

    let x_only = TickStatement { anchor, members: vec![TickMember::Xmss(xe[..n_xmss].to_vec())] };
    bench_wired_tick("wired-XMSS-batch", &x_only, &[TickWitness::Xmss(&xm_sigs[..n_xmss])]);
}
