// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The whole protocol with three custodians in one process, and every deviation of the malicious-custodian
//! suite against the strict verifier and against the verifier with the matching check removed.

use dark_fhe_active::coheld::{next, prev, PartialDec};
use dark_fhe_active::decrypt::{client_open, client_split, Release};
use dark_fhe_active::gate::{Policy, Reject};
use dark_fhe_active::party::{a_key_seed, ClientInput, Custodian};
use dark_fhe_active::wf::{WfError, WfParams};
use dark_fhe_active::zq;
use dark_pouw::bonsai_ternary_pouw::{mine_and_settle5, primes5, IntWeight, GROUP};
use dark_pouw::xof::{ds, Digest, Ts};

const K: usize = 256;
const N: usize = 256;
const T: usize = 2;
const FLOOD: u64 = 1 << 10;
const MALFORMED_AT: usize = 3;
const MALFORMED_SPIKE: i64 = 2;

fn h(label: &[u8], a: u64, b: u64) -> Digest {
    let mut t = Ts::new(ds::SEED);
    t.absorb(label).absorb_u64(a).absorb_u64(b);
    t.digest()
}

fn custodians(policy: Policy) -> [Custodian; 3] {
    std::array::from_fn(|me| {
        let seeds = std::array::from_fn(|c| if c == me { h(b"own", me as u64, 0) } else { h(b"pair", me.min(c) as u64, me.max(c) as u64) });
        Custodian::new(me, K, seeds, policy)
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
struct KeygenDev {
    malformed: Option<usize>,
    bad_component: Option<usize>,
}

/// Runs key generation; returns every rejection as `(verifier, reason)`.
fn keygen(cs: &mut [Custodian; 3], params: &WfParams, dev: &KeygenDev) -> Vec<(usize, Reject)> {
    let mut rejects = Vec::new();
    let mut roots = Vec::new();
    let mut digests = [[[0u8; 32]; 2]; 3];
    for o in 0..3 {
        let (root, mut comp) = cs[o].keygen_commit(params);
        if dev.bad_component == Some(o) {
            comp.s[5] = zq::add(comp.s[5], 1);
        }
        if dev.malformed == Some(o) {
            // The cheater shares components of the error it will publish, so only the proof can object.
            comp.e[MALFORMED_AT] = zq::add(comp.e[MALFORMED_AT], MALFORMED_SPIKE as u64);
        }
        digests[o][0] = cs[next(o)].hold_component(o, None).unwrap();
        digests[o][1] = cs[prev(o)].hold_component(o, Some(comp)).unwrap();
        for c in [next(o), prev(o)] {
            cs[c].note_root(o, root.clone()).unwrap();
        }
        roots.push(root);
    }
    let a_seed = a_key_seed(&[roots[0].clone(), roots[1].clone(), roots[2].clone()], &digests);
    for o in 0..3 {
        let (ks, pf) = if dev.malformed == Some(o) { cs[o].keygen_publish_malformed(params, &a_seed, MALFORMED_AT, MALFORMED_SPIKE) } else { cs[o].keygen_publish(params, &a_seed) };
        let mut halves = [None, None];
        for (i, c) in [next(o), prev(o)].into_iter().enumerate() {
            match cs[c].check_key_share(params, &a_seed, ks.clone(), &pf) {
                Ok(d) => halves[i] = Some(d),
                Err(e) => rejects.push((c, e)),
            }
        }
        if let [Some(dn), Some(dp)] = halves {
            for (c, d) in [(next(o), dp), (prev(o), dn)] {
                if let Err(e) = cs[c].check_key_halves(o, &d) {
                    rejects.push((c, e));
                }
            }
        }
    }
    if rejects.is_empty() {
        let ids: Vec<Digest> = cs.iter_mut().map(|c| c.finish_keygen().unwrap()).collect();
        assert!(ids[0] == ids[1] && ids[1] == ids[2]);
    }
    rejects
}

#[derive(Default)]
struct BatchDev {
    /// `(owner, entry, error)` added to a published body share.
    body: Option<(usize, usize, u64)>,
    /// `(owner, entry, error)` added to a published partial decryption.
    partial: Option<(usize, usize, u64)>,
    /// A partial decryption published instead of the owner's; `true` rewrites its header to the current one.
    replay: Option<(PartialDec, bool)>,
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
            }
        }
        let (a, b) = (next(o), prev(o));
        let (ha, hb) = (cs[a].body_half(&msg).unwrap(), cs[b].body_half(&msg).unwrap());
        for (c, mine, peer) in [(a, &ha, &hb), (b, &hb, &ha)] {
            if let Err(e) = cs[c].admit_body(msg.clone(), mine, peer) {
                rejects.push((c, e));
            }
        }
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
    for c in cs.iter_mut() {
        c.settle(mined.settled.value(), &mined.z, &mined.header.root).unwrap();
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
        let halves = (cs[a].dec_half(&msg), cs[b].dec_half(&msg));
        let (Ok(ha), Ok(hb)) = halves else { panic!("half") };
        for (c, mine, peer) in [(a, &ha, &hb), (b, &hb, &ha)] {
            if let Err(e) = cs[c].admit_partial(msg.clone(), mine, peer) {
                rejects.push((c, e));
            }
        }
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

fn ready(policy: Policy) -> ([Custodian; 3], IntWeight) {
    let params = WfParams::setup(K, &[4u8; 32]).unwrap();
    let mut cs = custodians(policy);
    assert_eq!(keygen(&mut cs, &params, &KeygenDev::default()), Vec::new());
    let w = toy_weight(7);
    for c in cs.iter_mut() {
        c.load_weight(toy_weight(7), T * N, FLOOD).unwrap();
    }
    (cs, w)
}

const NO_FINGERPRINT: Policy = Policy { fingerprint: false, ..Policy::STRICT };
const NO_FRESHNESS: Policy = Policy { freshness: false, ..Policy::STRICT };
const NO_WF: Policy = Policy { wf: false, ..Policy::STRICT };
const NO_COHELD: Policy = Policy { coheld: false, ..Policy::STRICT };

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
    for err in [1, plan.jr.delta()] {
        for seed in [2, 3] {
            let out = batch(&mut cs, &w, 10 * err.min(7) + seed as u64, &message(seed), &BatchDev { partial: Some((1, 17, err)), ..Default::default() });
            assert_eq!(out.rejects, vec![(2, Reject::PartialFingerprint), (0, Reject::PartialFingerprint)]);
        }
    }
    // Wrong body share.
    let out = batch(&mut cs, &w, 40, &message(4), &BatchDev { body: Some((2, 9, 1)), ..Default::default() });
    assert_eq!(out.rejects, vec![(0, Reject::BodyFingerprint), (1, Reject::BodyFingerprint)]);
    // Replayed partial decryption of batch 0, with its own header and with the current header.
    let old = b0.partials[1].clone();
    let out = batch(&mut cs, &w, 41, &message(5), &BatchDev { replay: Some((old.clone(), false)), ..Default::default() });
    assert_eq!(out.rejects, vec![(2, Reject::Stale), (0, Reject::Stale)]);
    let out = batch(&mut cs, &w, 42, &message(5), &BatchDev { replay: Some((old, true)), ..Default::default() });
    assert_eq!(out.rejects, vec![(2, Reject::PartialFingerprint), (0, Reject::PartialFingerprint)]);
    // The honest protocol still runs after the aborted batches.
    let x1 = message(6);
    assert_eq!(batch(&mut cs, &w, 43, &x1, &BatchDev::default()).opened, Ok(product(&x1, &w)));
}

#[test]
fn tooth_without_the_fingerprint_check_a_wrong_partial_decryption_is_opened() {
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
fn tooth_without_the_freshness_check_a_replayed_partial_decryption_is_opened() {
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
fn malformed_key_share_is_rejected_and_accepted_without_the_proof() {
    let params = WfParams::setup(K, &[4u8; 32]).unwrap();
    let dev = KeygenDev { malformed: Some(1), ..Default::default() };
    let mut cs = custodians(Policy::STRICT);
    let r = Reject::KeyShareProof(WfError::ColumnSumcheck);
    assert_eq!(keygen(&mut cs, &params, &dev), vec![(2, r), (0, r)]);
    let mut cs = custodians(NO_WF);
    assert_eq!(keygen(&mut cs, &params, &dev), Vec::new());
}

#[test]
fn key_share_component_that_is_not_the_committed_share_is_rejected() {
    let params = WfParams::setup(K, &[4u8; 32]).unwrap();
    let dev = KeygenDev { bad_component: Some(1), ..Default::default() };
    let mut cs = custodians(Policy::STRICT);
    assert_eq!(keygen(&mut cs, &params, &dev), vec![(2, Reject::KeyShareComponents), (0, Reject::KeyShareComponents)]);
    let mut cs = custodians(NO_COHELD);
    assert_eq!(keygen(&mut cs, &params, &dev), Vec::new());
}
