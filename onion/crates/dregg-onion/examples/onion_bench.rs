// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Relay setup-path cost microbenchmark (per-packet relay CPU for honest setups, junk envelopes,
//! forged and replayed `EpochPass` stamps, and the primitives they decompose into), plus the cost
//! and single-tick delivery probability of `DRGCODE1` coded striping across disjoint circuits.
//!
//! Run: `cargo run --release -p dregg-onion --example onion_bench`

use std::hint::black_box;
use std::time::Instant;

use dregg_id::decaf448::{Decaf448Point, Decaf448Scalar};
use dregg_onion::coded::{
    derive_stripe_key, open_coded_cells, CodeParams, CodedMultiCircuitConveyor,
};
use dregg_onion::conveyor::CellClass;
use dregg_onion::hornet::{ClientCircuit, RelayNode, TickDedupSet, HOPS};
use dregg_onion::stamps::{
    BlindRsaMint, EpochPass, RelayStampVerifier, StampEnvelope, StampMsg, StampTier, TierMintKeys, RSA_MOD_BYTES,
};
use rand::rngs::OsRng;
use rand::RngCore;

const EPOCH: u64 = 9;

fn per_op_us(iters: usize, mut f: impl FnMut(usize)) -> f64 {
    // Warm-up indices live past the timed range so one-shot inputs (spent passes) stay fresh.
    for i in 0..64 {
        f(iters + i);
    }
    let t = Instant::now();
    for i in 0..iters {
        f(i);
    }
    t.elapsed().as_secs_f64() * 1e6 / iters as f64
}

fn main() {
    let iters = 2_000usize;
    let relays = [RelayNode::new(11), RelayNode::new(22), RelayNode::new(33)];
    let ids = [relays[0].id, relays[1].id, relays[2].id];
    let pks = [relays[0].pk, relays[1].pk, relays[2].pk];
    let mint = BlindRsaMint::keygen_from_seed([7u8; 32]);
    let pk = mint.public_key().clone();
    let pass_keys = TierMintKeys::single(StampTier::ConveyorEpochPass, pk.clone());

    // Primitive costs.
    let s = Decaf448Scalar::random(&mut OsRng);
    let p = Decaf448Point::mul_base(&Decaf448Scalar::random(&mut OsRng));
    let mul_us = per_op_us(iters, |_| {
        black_box(black_box(&p).scalar_mul(black_box(&s)));
    });
    let env = mint
        .issue_blind_stamp(&StampMsg::random(
            EPOCH,
            ids[0],
            StampTier::ConveyorEpochPass,
        ))
        .unwrap();
    let rsa_us = per_op_us(iters, |_| {
        black_box(pk.verify_signature(black_box(&env.msg), black_box(&env.sig)));
    });

    // Honest setups with valid passes (each pass spent once).
    let passes: Vec<[EpochPass; HOPS]> = (0..iters + 64)
        .map(|_| {
            std::array::from_fn(|h| EpochPass {
                envelope: mint
                    .issue_blind_stamp(&StampMsg::random(
                        EPOCH,
                        ids[h],
                        StampTier::ConveyorEpochPass,
                    ))
                    .unwrap(),
                authorized_ticks: 64,
            })
        })
        .collect();
    let pendings: Vec<_> = passes
        .iter()
        .map(|ps| ClientCircuit::build_sphinx_setup(ids, &pks, 99, 5, 100, 164, Some(ps)).unwrap())
        .collect();
    let mut v0 = RelayStampVerifier::new(ids[0], EPOCH, pass_keys.clone(), 1 << 14, 1 << 16);
    let honest_us = per_op_us(iters, |i| {
        let pd = &pendings[i];
        black_box(
            relays[0]
                .process_sphinx_setup_with_pass(&pd.alpha_0, &pd.enc_metas[0], &mut v0)
                .unwrap(),
        );
    });

    // Junk: a valid Decaf448 alpha with a random (unauthenticated) envelope of the right length.
    let junk_alpha = Decaf448Point::mul_base(&Decaf448Scalar::random(&mut OsRng))
        .compress()
        .0;
    let mut junk_meta = pendings[0].enc_metas[0].clone();
    OsRng.fill_bytes(&mut junk_meta);
    let mut v1 = RelayStampVerifier::new(ids[0], EPOCH, pass_keys.clone(), 1 << 14, 1 << 16);
    let junk_us = per_op_us(iters, |_| {
        black_box(
            relays[0]
                .process_sphinx_setup_with_pass(&junk_alpha, &junk_meta, &mut v1)
                .is_err(),
        );
    });

    // Junk: a truncated envelope (length is checkable before any curve operation).
    let short_meta = vec![0u8; 20];
    let short_us = per_op_us(iters, |_| {
        black_box(
            relays[0]
                .process_sphinx_setup_with_pass(&junk_alpha, &short_meta, &mut v1)
                .is_err(),
        );
    });

    // Authenticated envelope carrying a forged pass: a flooder holding no mint signature.
    let forged: [EpochPass; HOPS] = std::array::from_fn(|h| {
        let mut sig = [0u8; RSA_MOD_BYTES];
        OsRng.fill_bytes(&mut sig);
        sig[0] = 0;
        EpochPass {
            envelope: StampEnvelope {
                msg: StampMsg::random(EPOCH, ids[h], StampTier::ConveyorEpochPass),
                sig,
            },
            authorized_ticks: 64,
        }
    });
    let forged_pd =
        ClientCircuit::build_sphinx_setup(ids, &pks, 99, 5, 100, 164, Some(&forged)).unwrap();
    let forged_us = per_op_us(iters, |_| {
        black_box(
            relays[0]
                .process_sphinx_setup_with_pass(
                    &forged_pd.alpha_0,
                    &forged_pd.enc_metas[0],
                    &mut v1,
                )
                .is_err(),
        );
    });

    // Replay of an already-spent valid pass.
    let replay_pd = &pendings[0];
    let replay_us = per_op_us(iters, |_| {
        black_box(
            relays[0]
                .process_sphinx_setup_with_pass(
                    &replay_pd.alpha_0,
                    &replay_pd.enc_metas[0],
                    &mut v0,
                )
                .is_err(),
        );
    });

    println!("primitive  decaf448 variable-base scalar mul     : {mul_us:8.2} us");
    println!("primitive  RSA-2048 e=65537 CIOS verify          : {rsa_us:8.2} us");
    println!("setup      honest (valid pass)                   : {honest_us:8.2} us");
    println!("setup      junk envelope (AEAD fails)            : {junk_us:8.2} us");
    println!("setup      truncated envelope                    : {short_us:8.2} us");
    println!("setup      authentic envelope, forged pass       : {forged_us:8.2} us");
    println!("setup      authentic envelope, replayed pass     : {replay_us:8.2} us");

    coded_section();
}

/// `P[X <= t]` for `X ~ Binomial(n, q)`.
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
                [
                    RelayNode::new(b),
                    RelayNode::new(b + 1),
                    RelayNode::new(b + 2),
                ]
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

        let reps = 50usize;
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
                // The first m circuits each contain one relay that drops everything.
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
        // A single circuit carries the whole payload in one big cell (the pre-coding baseline).
        let big = if len <= CellClass::Stream40KiB.max_message_bytes() {
            CellClass::Stream40KiB
        } else {
            CellClass::Large64KiB
        };
        println!(
            "coded        baseline: 1 circuit x 1 {:?} cell = {} B wire; any one of its 3 relays dropping stalls it",
            big,
            big.forward_wire_bytes()
        );
        println!(
            "coded        localized adversary: <= {m} relays dropping/corrupting 100% -> P[delivered in send tick] coded 1.0 vs single circuit 0.0 when one sits on its path"
        );
        for p in [0.01f64, 0.05, 0.10, 0.20] {
            let fail = 1.0 - (1.0 - p).powi(3);
            let m_needed = (0..=255 - k)
                .find(|&mm| binom_cdf(k + mm, fail, mm) >= 0.999)
                .unwrap();
            println!(
                "coded        uniform loss {:>4.0}% on every relay: single circuit {:.4} | coded m={m} {:.4} | m for >=0.999: {m_needed} ({} B wire, {:.2}x baseline)",
                p * 100.0,
                1.0 - fail,
                binom_cdf(n, fail, m),
                (k + m_needed) * class.forward_wire_bytes(),
                ((k + m_needed) * class.forward_wire_bytes()) as f64 / big.forward_wire_bytes() as f64
            );
        }
    }
}
