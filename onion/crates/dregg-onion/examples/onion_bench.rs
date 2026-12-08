// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Relay setup-path cost microbenchmark (per-packet relay CPU for honest `DRGHOR03` + `DRGSTMP2`
//! setups, junk envelopes, forged and replayed `EpochPass` stamps, and the primitives they
//! decompose into), plus `DRGCODE1` coded striping across disjoint post-quantum circuits.
//!
//! Run: `cargo run --release -p dregg-onion --example onion_bench`

use std::hint::black_box;
use std::time::Instant;

use dregg_id::decaf448::{Decaf448Point, Decaf448Scalar};
use dregg_id::mlkem768;
use dregg_onion::coded::{
    CodeParams, CodedMultiCircuitConveyor, derive_stripe_key, open_coded_cells,
};
use dregg_onion::conveyor::CellClass;
use dregg_onion::hornet::{
    ClientCircuit, HOPS, RelayNode, SetupCapsule, TickDedupSet,
};
use dregg_onion::stamps::{
    EpochPass, PqStampMint, RelayStampVerifier, StampMsg, StampTier, TierMintKeys,
};
use rand::RngCore;
use rand::rngs::OsRng;

const EPOCH: u64 = 9;

fn per_op_us(iters: usize, warmup: usize, mut f: impl FnMut(usize)) -> f64 {
    for i in 0..warmup {
        f(iters + i);
    }
    let t = Instant::now();
    for i in 0..iters {
        f(i);
    }
    t.elapsed().as_secs_f64() * 1e6 / iters as f64
}

fn main() {
    let prim_iters = 500usize;
    let zk_iters = 10usize;
    let relays = [RelayNode::new(11), RelayNode::new(22), RelayNode::new(33)];
    let ids = [relays[0].id, relays[1].id, relays[2].id];
    let pks = [
        relays[0].onion_pk.clone(),
        relays[1].onion_pk.clone(),
        relays[2].onion_pk.clone(),
    ];
    let mint = PqStampMint::keygen_from_seed([7u8; 32]);
    let pk = mint.public_key().clone();
    let pass_keys = TierMintKeys::single(StampTier::ConveyorEpochPassShort, pk.clone());

    // Primitive costs.
    let s = Decaf448Scalar::random(&mut OsRng);
    let p = Decaf448Point::mul_base(&Decaf448Scalar::random(&mut OsRng));
    let mul_us = per_op_us(prim_iters, 16, |_| {
        black_box(black_box(&p).scalar_mul(black_box(&s)));
    });
    let kem_dk = dregg_id::mlkem768::MlKem768DecapsKey::generate();
    let (kem_ct, _) = mlkem768::encapsulate(kem_dk.encapsulation_key()).unwrap();
    let kem_us = per_op_us(prim_iters, 16, |_| {
        black_box(kem_dk.decapsulate(black_box(&kem_ct)).unwrap());
    });

    let t_issue = Instant::now();
    let pass_sample = mint
        .issue_epoch_pass(&StampMsg::random(
            EPOCH,
            ids[0],
            StampTier::ConveyorEpochPassShort,
        ))
        .unwrap();
    let issue_ms = t_issue.elapsed().as_secs_f64() * 1e3;
    let pass_wire_bytes = pass_sample.to_bytes().len();
    let zk_verify_us = per_op_us(zk_iters, 2, |_| {
        black_box(pk.verify_epoch_pass(black_box(&pass_sample)));
    });

    // Honest setups with valid DRGSTMP2 passes.
    let passes: Vec<[EpochPass; HOPS]> = (0..zk_iters + 2)
        .map(|_| {
            std::array::from_fn(|h| {
                mint.issue_epoch_pass(&StampMsg::random(
                    EPOCH,
                    ids[h],
                    StampTier::ConveyorEpochPassShort,
                ))
                .unwrap()
            })
        })
        .collect();
    let pendings: Vec<_> = passes
        .iter()
        .map(|ps| ClientCircuit::build_pq_setup(ids, &pks, 99, 5, 100, 164, Some(ps)).unwrap())
        .collect();
    let mut v0 = RelayStampVerifier::new(ids[0], EPOCH, pass_keys.clone(), 1 << 10, 1 << 14);
    let honest_us = per_op_us(zk_iters, 2, |i| {
        let pd = &pendings[i];
        black_box(
            relays[0]
                .process_pq_setup_with_pass(&pd.capsules[0], &pd.enc_metas[0], &mut v0)
                .unwrap(),
        );
    });

    // Junk envelope of valid length (AEAD rejects before ZK).
    let (junk_ct, _) = mlkem768::encapsulate(&pks[0].mlkem768_ek).unwrap();
    let junk_cap = SetupCapsule {
        mlkem_ct: junk_ct,
        ephem_dh: Decaf448Point::mul_base(&Decaf448Scalar::random(&mut OsRng))
            .compress()
            .0,
    };
    let mut junk_meta = pendings[0].enc_metas[0].clone();
    OsRng.fill_bytes(&mut junk_meta);
    let mut v1 = RelayStampVerifier::new(ids[0], EPOCH, pass_keys.clone(), 1 << 10, 1 << 14);
    let junk_us = per_op_us(prim_iters, 16, |_| {
        black_box(
            relays[0]
                .process_pq_setup_with_pass(&junk_cap, &junk_meta, &mut v1)
                .is_err(),
        );
    });

    // Truncated envelope (rejected before KEM/DH).
    let short_meta = vec![0u8; 20];
    let short_us = per_op_us(prim_iters, 16, |_| {
        black_box(
            relays[0]
                .process_pq_setup_with_pass(&junk_cap, &short_meta, &mut v1)
                .is_err(),
        );
    });

    // Forged ML-DSA-44 batch-root signature inside authentic envelope (rejected before ZK!).
    let mut forged = passes[0].clone();
    for p in &mut forged {
        p.envelope.stamp.root_sig[0] ^= 0x01;
    }
    let forged_pd =
        ClientCircuit::build_pq_setup(ids, &pks, 99, 5, 100, 164, Some(&forged)).unwrap();
    let forged_us = per_op_us(prim_iters, 16, |_| {
        black_box(
            relays[0]
                .process_pq_setup_with_pass(&forged_pd.capsules[0], &forged_pd.enc_metas[0], &mut v1)
                .is_err(),
        );
    });

    // Replay of an already-spent valid pass (rejected in O(1) nullifier lookup before ML-DSA/ZK!).
    let replay_pd = &pendings[0];
    let replay_us = per_op_us(prim_iters, 16, |_| {
        black_box(
            relays[0]
                .process_pq_setup_with_pass(&replay_pd.capsules[0], &replay_pd.enc_metas[0], &mut v0)
                .is_err(),
        );
    });

    println!("primitive  decaf448 variable-base scalar mul     : {mul_us:8.2} us");
    println!("primitive  FIPS 203 ML-KEM-768 decapsulate       : {kem_us:8.2} us");
    println!("primitive  DRGSTMP2 EpochPass wire size          : {pass_wire_bytes:8} B");
    println!("primitive  DRGSTMP2 issue (ML-DSA-44 + ZK prove) : {issue_ms:8.2} ms");
    println!("primitive  DRGSTMP2 verify (ML-DSA-44 + ZK)      : {zk_verify_us:8.2} us");
    println!("setup      honest (valid PQ EpochPass)           : {honest_us:8.2} us");
    println!("setup      junk envelope (AEAD fails)            : {junk_us:8.2} us");
    println!("setup      truncated envelope                    : {short_us:8.2} us");
    println!("setup      authentic envelope, forged root sig   : {forged_us:8.2} us");
    println!("setup      authentic envelope, replayed pass     : {replay_us:8.2} us");

    coded_section();
}

fn binom_cdf(n: usize, q: f64, t: usize) -> f64 {
    let mut total = 0.0;
    let mut c = 1.0f64;
    for i in 0..=n {
        if i > 0 {
            c = c * (n - i + 1) as f64 / i as f64;
        }
        if i <= t {
            total += c * q.powi(i as i32) * (1.0 - q).powi((n - i) as i32);
        }
    }
    total
}

fn coded_section() {
    let class = CellClass::Small4KiB;
    let worker_key = [0x5au8; 32];
    let stripe_key = derive_stripe_key(&worker_key);
    for (label, len, m) in [
        ("37,120 B StreamReinsPIRe query", 37_120usize, 3usize),
        ("64 KiB snapshot", 65_536, 3),
    ] {
        let k = CodedMultiCircuitConveyor::data_shards_for(class, len);
        let params = CodeParams::new(k, m).unwrap();
        let n = params.n();
        let relays: Vec<[RelayNode; HOPS]> = (0..n)
            .map(|c| {
                let b = 100 + 3 * c as u32;
                [RelayNode::new(b), RelayNode::new(b + 1), RelayNode::new(b + 2)]
            })
            .collect();
        let circuits = relays
            .iter()
            .enumerate()
            .map(|(c, r)| {
                ClientCircuit::setup_with_worker_key(r, 9, c as u32, 0, 1 << 20, worker_key)
                    .unwrap()
            })
            .collect();
        let conv = CodedMultiCircuitConveyor::from_circuits(circuits, params, class).unwrap();
        let mut payload = vec![0u8; len];
        OsRng.fill_bytes(&mut payload);

        let reps = 20usize;
        let (mut t_emit, mut t_route, mut t_open) = (0.0, 0.0, 0.0);
        for rep in 0..reps {
            let tick = 10 + rep as u64;
            let t = Instant::now();
            let pkts = conv.emit_tick(tick, &payload).unwrap();
            t_emit += t.elapsed().as_secs_f64();
            let t = Instant::now();
            let mut cells = Vec::with_capacity(n);
            for (i, mut p) in pkts.into_iter().enumerate() {
                for r in &relays[i] {
                    let mut seen = TickDedupSet::with_capacity(4);
                    r.process_forward_in_place(&mut p, &mut seen).unwrap();
                }
                if i >= m {
                    cells.push(p.payload);
                }
            }
            t_route += t.elapsed().as_secs_f64();
            let t = Instant::now();
            let opened = open_coded_cells(class, &stripe_key, tick, &cells).unwrap();
            t_open += t.elapsed().as_secs_f64();
            assert_eq!(opened.payload, payload);
        }
        let ms = |s: f64| s * 1e3 / reps as f64;
        println!(
            "coded      {label}: k={k} m={m} n={n} circuits ({} relays), wire {} B vs payload {} B ({:.2}x)",
            3 * n,
            n * class.forward_wire_bytes(),
            len,
            (n * class.forward_wire_bytes()) as f64 / len as f64
        );
        println!(
            "coded        client encode+onion {:.3} ms | 3-hop relay work (all circuits) {:.3} ms | worker decode w/ {m} erasures {:.3} ms",
            ms(t_emit),
            ms(t_route),
            ms(t_open)
        );
        for q in [0.01, 0.05] {
            let p_ok = binom_cdf(n, q, m);
            let p_single = 1.0 - q;
            println!(
                "coded        P[1-tick delivery | q={q:.0}%/circuit]: single={:.4}% -> coded(k={k},m={m})={:.6}%",
                p_single * 100.0,
                p_ok * 100.0
            );
        }
    }
}
