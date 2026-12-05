// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The whole protocol with three custodians in one process, and every deviation of the malicious-custodian
//! suite against the strict verifier and against the verifier with the matching check removed.

#![cfg(feature = "fault-injection")]

use dark_fhe_active::coheld::{next, prev, PartialDec};
use dark_fhe_active::decrypt::{client_open, client_split, Release};
use dark_fhe_active::gate::{Policy, Reject};
use dark_fhe_active::party::{ClientInput, Custodian};
use dark_fhe_active::zq;
use dark_pouw::bonsai_ternary_pouw::{mine_and_settle5, primes5, IntWeight, GROUP};
use dark_pouw::xof::{ds, Digest, Ts};

const K: usize = 256;
const N: usize = 256;
const T: usize = 2;
const FLOOD: u64 = 1 << 10;

fn h(label: &[u8], a: u64, b: u64) -> Digest {
    let mut t = Ts::new(ds::SEED);
    t.absorb(label).absorb_u64(a).absorb_u64(b);
    t.digest()
}

fn fresh_key_id() -> u64 {
    u64::from_le_bytes(dark_pouw::xof::from_os_rng()[..8].try_into().unwrap()) >> 4
}

fn custodians(policy: Policy, run: u64) -> [Custodian; 3] {
    std::array::from_fn(|me| {
        let seeds = std::array::from_fn(|c| h(b"pair", me.min(c) as u64, me.max(c) as u64 + 8 * run));
        Custodian::new(me, K, seeds, h(b"key-id", run, 0), policy)
    })
}

fn toy_weight(seed: u64) -> IntWeight {
    let mut s = seed;
    let mut nxt = || {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (s >> 33) as u32
    };
    let codes: Vec<i8> = (0..N * K).map(|_| (nxt() % 3) as i8 - 1).collect();
    let scales: Vec<f32> = (0..N * K / GROUP).map(|_| 0.01 * (0.85 + 0.3 * (nxt() % 1000) as f32 / 1000.0)).collect();
    IntWeight::from_ternary("toy", &codes, &scales, N, K, 6)
}

#[derive(Default)]
struct BatchDev {
    /// `(owner, entry, error)` added to a published body share.
    body: Option<(usize, usize, u64)>,
    /// `(owner, entry, error)` added to a published partial decryption.
    partial: Option<(usize, usize, u64)>,
    /// A partial decryption published instead of the owner's; `true` rewrites its header to the current one.
    replay: Option<(PartialDec, bool)>,
    /// `(entry, error)` added by the miner to its product, with the honest lift.
    product: Option<(usize, i64)>,
}

struct BatchOut {
    opened: Result<Vec<i64>, Reject>,
    partials: Vec<PartialDec>,
    rejects: Vec<(usize, Reject)>,
}

fn batch(cs: &mut [Custodian; 3], w: &IntWeight, batch: u64, x: &[i64], dev: &BatchDev) -> BatchOut {
    let mut rejects = Vec::new();
    let split = client_split(x, &h(b"client", batch, 0));
    for c in 0..3 {
        cs[c].begin_batch(batch, T, ClientInput::for_custodian(&split, c)).unwrap();
    }
    for o in 0..3 {
        let mut msg = cs[o].body().unwrap();
        if let Some((who, at, err)) = dev.body {
            if who == o {
                msg.body[at] = zq::add(msg.body[at], err);
                cs[o].deviate_own_body(msg.clone());
            }
        }
        let (a, b) = (next(o), prev(o));
        let (ha, hb) = (cs[a].body_half(&msg).unwrap(), cs[b].body_half(&msg).unwrap());
        for (c, mine, peer) in [(a, &ha, &hb), (b, &hb, &ha)] {
            if let Err(e) = cs[c].admit_body(msg.clone(), mine, peer) {
                rejects.push((c, e));
            }
        }
        if !rejects.is_empty() { break; }
    }
    if !rejects.is_empty() {
        return BatchOut { opened: Err(rejects[0].1), partials: Vec::new(), rejects };
    }
    let ct = cs[0].ciphertext().unwrap().clone();
    for c in 1..3 {
        assert_eq!(cs[c].ciphertext().unwrap().b_body, ct.b_body);
    }
    let planes = w.residue_planes(&primes5());
    let mined = mine_and_settle5(&ct, w, &planes, 1);
    let mut y5 = mined.settled.value().clone();
    if let Some((at, err)) = dev.product {
        y5[at] += err;
    }
    for c in 0..3 {
        if let Err(e) = cs[c].settle(&y5, &mined.z, &mined.header.root) {
            rejects.push((c, e));
        }
    }
    if !rejects.is_empty() {
        return BatchOut { opened: Err(rejects[0].1), partials: Vec::new(), rejects };
    }
    let mut partials = Vec::new();
    for o in 0..3 {
        let honest = cs[o].partial().unwrap();
        let mut msg = honest.clone();
        if let Some((who, at, err)) = dev.partial {
            if who == o {
                msg.d[at] = zq::add(msg.d[at], err);
            }
        }
        if let Some((old, rewrite)) = &dev.replay {
            if old.owner == o {
                msg = old.clone();
                if *rewrite {
                    msg.ctx = honest.ctx;
                }
            }
        }
        partials.push(honest);
        let (a, b) = (next(o), prev(o));
        let (ha, hb) = (cs[a].dec_half(&msg).unwrap(), cs[b].dec_half(&msg).unwrap());
        for (c, mine, peer) in [(a, &ha, &hb), (b, &hb, &ha)] {
            if let Err(e) = cs[c].admit_partial(msg.clone(), mine, peer) {
                rejects.push((c, e));
            }
        }
        if !rejects.is_empty() { break; }
    }
    if !rejects.is_empty() {
        return BatchOut { opened: Err(rejects[0].1), partials, rejects };
    }
    let mut releases: [Release; 3] = std::array::from_fn(|c| cs[c].release().unwrap());
    // A deviating owner announces the public value its peers computed from what it published.
    if let Some(o) = dev.partial.map(|d| d.0).or(dev.replay.as_ref().map(|r| r.0.owner)) {
        releases[o].v_pub = releases[next(o)].v_pub.clone();
    }
    let plan = cs[0].plan().unwrap();
    BatchOut { opened: client_open(&plan, N, &releases), partials, rejects }
}

fn message(seed: i64) -> Vec<i64> {
    (0..T * K).map(|i| ((i as i64 * 7919 + seed * 104729) % 61) - 30).collect()
}

fn product(x: &[i64], w: &IntWeight) -> Vec<i64> {
    let mut out = vec![0i64; T * N];
    for t in 0..T {
        for k in 0..K {
            for n in 0..N {
                out[t * N + n] += x[t * K + k] * w.w[k * N + n] as i64;
            }
        }
    }
    out
}

fn ready_with(policy: Policy, deviate_key: Option<usize>) -> ([Custodian; 3], IntWeight) {
    let run = fresh_key_id();
    let mut cs = custodians(policy, run);
    if let Some(o) = deviate_key {
        cs[o].deviate_key();
    }
    let w = toy_weight(7);
    for c in cs.iter_mut() {
        c.load_weight(toy_weight(7), T * N, FLOOD).unwrap();
    }
    (cs, w)
}

fn ready(policy: Policy) -> ([Custodian; 3], IntWeight) {
    ready_with(policy, None)
}

const NO_FINGERPRINT: Policy = Policy { fingerprint: false, ..Policy::STRICT };
const NO_FRESHNESS: Policy = Policy { freshness: false, ..Policy::STRICT };
const NO_SETTLE: Policy = Policy { settle: false, ..Policy::STRICT };

#[test]
fn honest_run_opens_the_exact_product_and_rejects_each_online_deviation() {
    let (mut cs, w) = ready(Policy::STRICT);
    let plan = cs[0].plan().unwrap();
    let x0 = message(1);
    assert!((x0.iter().map(|&v| (v * v) as f64).sum::<f64>() / T as f64).sqrt() <= plan.x_l2_max);
    let b0 = batch(&mut cs, &w, 0, &x0, &BatchDev::default());
    assert_eq!(b0.opened, Ok(product(&x0, &w)));

    // Wrong partial decryption: an error of one unit, and an error of exactly `Delta` (a clean plaintext
    // shift). Both peers reject, for two different plaintexts alike.
    for (j, err) in [1, plan.jr.delta()].into_iter().enumerate() {
        for seed in [2, 3] {
            let out = batch(&mut ready(Policy::STRICT).0, &w, 10 + 2 * j as u64 + seed as u64, &message(seed), &BatchDev { partial: Some((1, 17, err)), ..Default::default() });
            assert_eq!(out.rejects, vec![(2, Reject::PartialFingerprint), (0, Reject::PartialFingerprint)]);
        }
    }
    // Wrong body share.
    let out = batch(&mut ready(Policy::STRICT).0, &w, 40, &message(4), &BatchDev { body: Some((2, 9, 1)), ..Default::default() });
    assert_eq!(out.rejects, vec![(0, Reject::BodyFingerprint), (1, Reject::BodyFingerprint)]);
    // Wrong miner product: every custodian's settlement rejects it.
    let out = batch(&mut ready(Policy::STRICT).0, &w, 41, &message(4), &BatchDev { product: Some((5, 1)), ..Default::default() });
    assert_eq!(out.rejects, vec![(0, Reject::Settlement), (1, Reject::Settlement), (2, Reject::Settlement)]);
    // Replayed partial decryption of batch 0, with its own header and with the current header.
    let old = b0.partials[1].clone();
    let out = batch(&mut ready(Policy::STRICT).0, &w, 42, &message(5), &BatchDev { replay: Some((old.clone(), false)), ..Default::default() });
    assert_eq!(out.rejects, vec![(2, Reject::Stale), (0, Reject::Stale)]);
    let out = batch(&mut ready(Policy::STRICT).0, &w, 43, &message(5), &BatchDev { replay: Some((old, true)), ..Default::default() });
    assert_eq!(out.rejects, vec![(2, Reject::PartialFingerprint), (0, Reject::PartialFingerprint)]);
    // A fresh session still accepts valid inputs.
    let x1 = message(6);
    assert_eq!(batch(&mut ready(Policy::STRICT).0, &w, 44, &x1, &BatchDev::default()).opened, Ok(product(&x1, &w)));
}

/// A custodian that encrypts and decrypts under a key share of its own choosing (here: one coordinate off by one)
/// is caught by both co-holders at the first body share. Decryption would still be correct, since the hint
/// matches the key; what the check enforces is that the key is the pair-derived one.
#[test]
fn key_share_not_derived_from_the_pair_seeds_is_rejected_and_accepted_without_the_fingerprint() {
    let (mut cs, w) = ready_with(Policy::STRICT, Some(1));
    let out = batch(&mut cs, &w, 0, &message(1), &BatchDev::default());
    assert_eq!(out.rejects, vec![(2, Reject::BodyFingerprint), (0, Reject::BodyFingerprint)]);
    let (mut cs, w) = ready_with(NO_FINGERPRINT, Some(1));
    let x = message(1);
    assert_eq!(batch(&mut cs, &w, 0, &x, &BatchDev::default()).opened, Ok(product(&x, &w)));
}

#[test]
fn rejects_without_the_fingerprint_check_a_wrong_partial_decryption_is_opened() {
    let (mut cs, w) = ready(NO_FINGERPRINT);
    let delta = cs[0].plan().unwrap().jr.delta();
    let x = message(1);
    let out = batch(&mut cs, &w, 0, &x, &BatchDev { partial: Some((1, 17, 3 * delta)), ..Default::default() });
    assert_eq!(out.rejects, Vec::new());
    let mut want = product(&x, &w);
    want[17] += 3;
    assert_eq!(out.opened, Ok(want));
}

#[test]
fn rejects_without_the_freshness_check_a_replayed_partial_decryption_is_opened() {
    let (mut cs, w) = ready(NO_FRESHNESS);
    let x0 = message(1);
    let b0 = batch(&mut cs, &w, 0, &x0, &BatchDev::default());
    assert_eq!(b0.opened, Ok(product(&x0, &w)));
    let x1 = message(2);
    let out = batch(&mut cs, &w, 1, &x1, &BatchDev { replay: Some((b0.partials[1].clone(), false)), ..Default::default() });
    assert_eq!(out.rejects, Vec::new());
    assert_ne!(out.opened, Ok(product(&x1, &w)));
}

#[test]
fn rejects_without_the_settlement_a_wrong_miner_product_is_opened() {
    let (mut cs, w) = ready(NO_SETTLE);
    let delta = cs[0].plan().unwrap().jr.delta() as i64;
    let x = message(1);
    let out = batch(&mut cs, &w, 0, &x, &BatchDev { product: Some((5, 3 * delta)), ..Default::default() });
    assert_eq!(out.rejects, Vec::new());
    let mut want = product(&x, &w);
    want[5] += 3;
    assert_eq!(out.opened, Ok(want));
}

#[test]
fn repeated_and_older_batches_retire_the_key() {
    let split = client_split(&message(3), &h(b"client", 5, 0));
    for stale in [4, 5] {
        let mut cs = custodians(Policy::STRICT, fresh_key_id());
        let input = ClientInput::for_custodian(&split, 0);
        cs[0].begin_batch(5, T, input.clone()).unwrap();
        assert_eq!(cs[0].begin_batch(stale, T, input.clone()), Err(Reject::Stale));
        assert_eq!(cs[0].begin_batch(6, T, input), Err(Reject::Retired));
        assert_eq!(cs[0].body(), Err(Reject::Retired));
    }
}
