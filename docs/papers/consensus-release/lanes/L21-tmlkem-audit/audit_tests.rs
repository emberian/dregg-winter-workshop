//! L21 cold-audit adversarial tests (scratch copy only).
use crate::{
    Params,
    active::{ByzantineFault, CheckConfig, GenOptions},
    beacon::BeaconValue,
    bft::{BftHarness, CommitCertificate, CommitVote, InvalidShareEvidence, SignedReleaseVote},
    ext::{EXT_DEG, Ext},
    field::{F, Q},
    pool::{KeyPool, ReshareFault},
    release::{ReleaseError, Share},
    sharing::{dot, interpolate, slots},
};
use pqtr_core::Slot;

fn rnd32() -> [u8; 32] {
    let mut v = [0u8; 32];
    getrandom::fill(&mut v).unwrap();
    v
}

/// Nonzero delta in F^12 with sum_c delta_c * v_c = 0 in GF(3329^11) (11 equations, 12 unknowns).
fn kernel12(v: &[Ext]) -> Vec<F> {
    let cols = 12;
    let mut m: Vec<Vec<F>> = (0..EXT_DEG).map(|l| (0..cols).map(|c| v[c].0[l]).collect()).collect();
    let mut piv_cols = Vec::new();
    let mut r = 0;
    for c in 0..cols {
        let Some(p) = (r..EXT_DEG).find(|&rr| m[rr][c] != F(0)) else { continue };
        m.swap(r, p);
        let inv = m[r][c].inv();
        for k in 0..cols {
            m[r][k] = m[r][k] * inv;
        }
        for rr in 0..EXT_DEG {
            if rr != r && m[rr][c] != F(0) {
                let fct = m[rr][c];
                for k in 0..cols {
                    let t = m[r][k] * fct;
                    m[rr][k] = m[rr][k] - t;
                }
            }
        }
        piv_cols.push(c);
        r += 1;
        if r == EXT_DEG {
            break;
        }
    }
    let free = (0..cols).find(|c| !piv_cols.contains(c)).unwrap();
    let mut d = vec![F(0); cols];
    d[free] = F(1);
    for (row, &pc) in piv_cols.iter().enumerate() {
        d[pc] = F(0) - m[row][free];
    }
    let mut acc = Ext::ZERO;
    for c in 0..cols {
        acc = acc + v[c].scale(d[c]);
    }
    assert!(acc.is_zero());
    d
}

fn forged_ek_faults(deltas: &[F]) -> Vec<ByzantineFault> {
    deltas
        .iter()
        .enumerate()
        .filter(|(_, d)| **d != F(0))
        .map(|(c, &delta)| ByzantineFault::KingCorruptEk { king: 3, key_idx: 0, coeff: c, delta })
        .collect()
}

/// P0-1: challenge for the unpacked ek check is SHAKE(tag, rho) -- known before the king announces.
#[test]
fn audit_predictable_challenge_unpacked_ek_forgery_passes_all_checks() {
    let p = Params::new(16, 1).unwrap();
    let rho = rnd32();
    let chal = Ext::sample_shake(b"pqtr/mpc/v1/unpacked-ek-chk", &[&rho], 768);
    let deltas = kernel12(&chal[..12]);
    let opts = GenOptions { checks: CheckConfig::ALL, faults: forged_ek_faults(&deltas), ..GenOptions::default() };
    let out = p.generate_batch_active(&[rho], &opts).expect("forged ek passes every check");
    let r = p.release(&out.keys[0].ek, &out.keys[0].shares);
    eprintln!("unpacked forged-ek release with ALL n honest shares: {:?}", r.as_ref().err());
    assert_eq!(r.err(), Some(ReleaseError::InvalidKey));
}

/// P0-1 (packed): Psi_t check coins are SHAKE(tag, rhos[0], rows).
#[test]
fn audit_predictable_challenge_packed_ek_forgery_passes_all_checks() {
    let p = Params::new(16, 3).unwrap();
    let rhos = [rnd32(), rnd32(), rnd32()];
    let etas = Ext::sample_shake(b"pqtr/mpc/v1/packed-ek-chk", &[&rhos[0], &(768u64).to_le_bytes()], 768);
    let deltas = kernel12(&etas[..12]);
    let opts = GenOptions { checks: CheckConfig::ALL, faults: forged_ek_faults(&deltas), ..GenOptions::default() };
    let out = p.generate_batch_active(&rhos, &opts).expect("forged packed ek passes every check");
    let r = p.release(&out.keys[0].ek, &out.keys[0].shares);
    eprintln!("packed forged-ek release: {:?}", r.as_ref().err());
    assert_eq!(r.err(), Some(ReleaseError::InvalidKey));
    assert!(p.release(&out.keys[1].ek, &out.keys[1].shares).is_ok());
}

/// P0-2: transpose pairs (R_in, R_out) are never checked; stored dk shares diverge from ek.
#[test]
fn audit_unchecked_transpose_pair_gives_ek_without_dk() {
    let p = Params::new(16, 3).unwrap();
    let rhos = [rnd32(), rnd32(), rnd32()];
    let opts = GenOptions {
        checks: CheckConfig::ALL,
        faults: vec![ByzantineFault::AuditBadTransposePair { dealer: 2, delta: F(19) }],
        ..GenOptions::default()
    };
    let out = p.generate_batch_active(&rhos, &opts).expect("bad transpose pair passes every check");
    let r = p.release(&out.keys[0].ek, &out.keys[0].shares);
    eprintln!("bad-transpose-pair release: {:?}", r.as_ref().err());
    assert_eq!(r.err(), Some(ReleaseError::InvalidKey));
}

/// P0-3: InvalidShareEvidence frames an honest validator via unbound padding slots (w does not divide 768).
#[test]
fn audit_invalid_share_evidence_frames_honest_validator_via_padding_slot() {
    let params = Params::new(31, 5).unwrap();
    let (n, f, d, w) = (params.n, params.f, params.d, params.w);
    assert_eq!((f, d), (10, 14));
    let mut h = BftHarness::new(1, 1, params, BeaconValue([7; 32]), &[1], 1, &GenOptions::default()).unwrap();
    let slot = Slot { chain_id: 1, epoch: 1, round: 1, outcome: 0 };
    let (entry, path, count) = h.pool.inclusion_proof(slot).unwrap();
    let shares: Vec<Share> = (0..n).map(|v| h.pool.validator_share(slot, v).unwrap()).collect();
    let bh = [0xab; 32];
    let quorum = CommitCertificate::quorum_size(n);
    let commits = (0..quorum).map(|v| CommitVote::sign(&mut h.signers[v], 0, slot, bh).unwrap()).collect();
    let cert = CommitCertificate { consensus_round: 0, decided_slot: slot, finalized_block_hash: bh, commits };

    // Q: degree <= D, zero at the 3 bound slots of the last s-block, zero at padding slot 4,
    // one at padding slot 3, zero at honest witnesses 10..19.
    let beta = slots(w);
    let mut xs = vec![beta[0], beta[1], beta[2], beta[3], beta[4]];
    let mut ys = vec![F(0), F(0), F(0), F(1), F(0)];
    for v in f..2 * f {
        xs.push(F((v + 1) as u16));
        ys.push(F(0));
    }
    assert_eq!(xs.len(), d + 1);
    let corrupt: Vec<usize> = (0..f).collect();
    let accused = 2 * f; // honest validator 20
    let mut targets: Vec<F> = corrupt.iter().map(|&v| F((v + 1) as u16)).collect();
    targets.push(F((accused + 1) as u16));
    let m = interpolate(&xs, &targets);
    let qv: Vec<F> = m.chunks_exact(d + 1).map(|c| dot(c, &ys)).collect();
    assert_ne!(qv[f], F(0));
    let last_s = params.outputs() - 1;
    assert!(params.outputs() * w > 768);

    let mut votes = Vec::new();
    for v in 0..=accused {
        let mut data = shares[v].fields().to_vec();
        if v < f {
            data[last_s] = data[last_s] + qv[v];
        }
        let sh = Share::from_raw(v, data);
        votes.push(SignedReleaseVote::sign_after_decision(&mut h.signers[v], &h.roster, n, &cert, &sh).unwrap());
    }
    let ev = InvalidShareEvidence {
        pool_entry: entry,
        entry_path: path,
        pool_count: count,
        accused_vote: votes[accused].clone(),
        witness_votes: votes[..2 * f].to_vec(),
    };
    let got = ev.verify(params, &h.pool.root(), &h.roster);
    eprintln!("evidence against HONEST validator {accused}: verify -> {got:?}");
    assert_eq!(got, Some(accused));
}

/// P1: unique RS decoding without z_tag, w = 3, n = 3f+1: f corrupt shares steer decoding to a
/// codeword with a different z and attribute 3 honest validators as bad.
#[test]
fn audit_release_unique_rs_hijack_changes_z_and_frames_honest() {
    let p = Params::new(13, 3).unwrap();
    let (n, f, d) = (p.n, p.f, p.d);
    assert_eq!((f, d, p.threshold()), (4, 6, 7));
    let out = p.generate_batch_active(&[rnd32()], &GenOptions::default()).unwrap();
    let key = &out.keys[0];
    let true_dk = p.release(&key.ek, &key.shares).unwrap();
    let z30 = true_dk[2368 + 30] as i32;
    let z31 = true_dk[2368 + 31] as i32;
    let beta = slots(3);
    let alpha = |v: usize| F((v + 1) as u16);
    let honest: Vec<usize> = (f..n).collect();
    let in_range = |z: i32, v: F| -> bool { ((z + v.0 as i32) % Q as i32) < 256 };
    // Blind success probability over unknown z (best root set R and scale).
    let pr = |v: F| -> f64 {
        let c = if v.0 > Q / 2 { v.0 as i32 - Q as i32 } else { v.0 as i32 };
        if c.abs() > 255 { 0.0 } else { (256 - c.abs()) as f64 / 256.0 }
    };
    let mut best_blind = 0.0f64;
    let mut chosen = None;
    let subsets: Vec<Vec<usize>> = (0u32..(1 << honest.len()))
        .filter(|m| m.count_ones() as usize == d)
        .map(|m| (0..honest.len()).filter(|i| m >> i & 1 == 1).map(|i| honest[i]).collect())
        .collect();
    for r in &subsets {
        let delta = |x: F| r.iter().fold(F(1), |a, &h| a * (x - alpha(h)));
        let (d0, d1) = (delta(beta[0]), delta(beta[1]));
        for c in 1..Q {
            let (a, b) = (d0 * F(c), d1 * F(c));
            best_blind = best_blind.max(pr(a) * pr(b));
            if chosen.is_none() && in_range(z30, a) && in_range(z31, b) {
                chosen = Some((r.clone(), F(c)));
            }
        }
    }
    eprintln!("best blind (z unknown) single-shot success probability: {best_blind:.4}");
    let (r, c) = chosen.expect("some root set works for this z");
    let delta = |x: F| r.iter().fold(c, |a, &h| a * (x - alpha(h)));
    let zblk = p.outputs() + p.z_blocks() - 1;
    let votes: Vec<Share> = (0..n)
        .map(|v| {
            let mut data = key.shares[v].fields().to_vec();
            if v < f {
                data[zblk] = data[zblk] + delta(alpha(v));
            }
            Share::from_raw(v, data)
        })
        .collect();
    let rep = p.release_attributed(&key.ek, None, &votes).expect("hijacked decode accepted");
    let framed: Vec<usize> = honest.iter().copied().filter(|h| !r.contains(h)).collect();
    eprintln!("attributed bad = {:?}; honest non-roots = {:?}; corrupt = 0..{f}", rep.bad_validators, framed);
    assert_eq!(rep.bad_validators, framed);
    assert_eq!(&rep.dk[..2368], &true_dk[..2368]);
    assert_ne!(&rep.dk[2368..], &true_dk[2368..]);
}

/// P1: cross-committee reshare never checks m_s1's degree; a bad S_2 dealer gets an honest
/// old validator slashed.
#[test]
fn audit_reshare_frames_honest_old_validator() {
    let p = Params::new(16, 3).unwrap();
    let slot = Slot { chain_id: 1, epoch: 1, round: 1, outcome: 0 };
    let pool = KeyPool::generate(p, BeaconValue([3; 32]), &[slot], &GenOptions::default()).unwrap();
    let (_, clean) = pool.reshare_to(p, true, &[]).unwrap();
    assert!(clean.slashed_old_validators.is_empty());
    let (_, rep) = pool
        .reshare_to(p, true, &[ReshareFault::AuditBadS1MaskShare { old_party: 15, delta: F(5) }])
        .unwrap();
    eprintln!("honest old validator 15 slashed: {:?}", rep.slashed_old_validators);
    assert_eq!(rep.slashed_old_validators, vec![15]);
}

/// P1: identification reads the fault list; the injected corruption is independent of `dealer`.
#[test]
fn audit_identification_is_read_from_fault_list() {
    let p = Params::new(16, 3).unwrap();
    for dealer in [4usize, 11] {
        let err = p
            .generate_batch_active(
                &[rnd32(), rnd32(), rnd32()],
                &GenOptions {
                    faults: vec![ByzantineFault::MalformedRandomDeal { dealer }],
                    ..GenOptions::default()
                },
            )
            .err()
            .unwrap();
        eprintln!("MalformedRandomDeal{{dealer:{dealer}}} -> culprits {:?}", err.culprits);
        assert_eq!(err.culprits, vec![dealer]);
    }
}

/// P0-2b: deal degrees of transpose outputs / single-key images are never checked; a corrupt dealer
/// makes an honest validator's stored share off-polynomial, and release then attributes it, with
/// InvalidShareEvidence that verifies.
#[test]
fn audit_unchecked_deal_degree_frames_honest_at_release() {
    let p = Params::new(16, 3).unwrap();
    let honest_victim = 15;
    for (k, fault) in [
        (3usize, ByzantineFault::AuditOffPolyTransposeShare { dealer: 2, party: honest_victim }),
        (1usize, ByzantineFault::AuditOffPolyImageShare { dealer: 2, party: honest_victim }),
    ] {
        let rhos: Vec<[u8; 32]> = (0..k).map(|_| rnd32()).collect();
        let out = p
            .generate_batch_active(&rhos, &GenOptions { faults: vec![fault.clone()], ..GenOptions::default() })
            .expect("off-polynomial deal passes every generation check");
        let rep = p.release_attributed(&out.keys[0].ek, None, &out.keys[0].shares).unwrap();
        eprintln!("{fault:?}: release bad_validators = {:?}", rep.bad_validators);
        assert_eq!(rep.bad_validators, vec![honest_victim]);
    }
}

/// P0-4: padding slots let f corrupt voters hijack unique RS decoding WITH z_tag present:
/// dk is unchanged (KeyValid and ZTag pass), n - f - r honest validators are attributed as bad,
/// and InvalidShareEvidence against each of them verifies. n = 139, w = 24 (last z block: 8 bound, 16 padding).
#[test]
fn audit_padding_hijack_frames_many_honest_with_ztag() {
    let params = Params::new(139, 24).unwrap();
    let (n, f, d, w) = (params.n, params.f, params.d, params.w);
    let k = d + 1;
    let radius = (n - k) / 2;
    let r_roots = (n - f) - radius;
    eprintln!("n={n} f={f} D={d} radius={radius} roots={r_roots}");
    let opts = GenOptions { with_z_tag: true, ..GenOptions::default() };
    let mut h = BftHarness::new(1, 1, params, BeaconValue([9; 32]), &[1], 1, &opts).unwrap();
    let slot = Slot { chain_id: 1, epoch: 1, round: 1, outcome: 0 };
    let (entry, path, count) = h.pool.inclusion_proof(slot).unwrap();
    assert!(entry.z_tag.is_some());
    let shares: Vec<Share> = (0..n).map(|v| h.pool.validator_share(slot, v).unwrap()).collect();
    let true_dk = params.release_attributed(&entry.ek, entry.z_tag.as_ref(), &shares).unwrap();
    assert!(true_dk.bad_validators.is_empty());

    let zblk = params.outputs() + params.z_blocks() - 1;
    let bound = 32 - (params.z_blocks() - 1) * w; // used slots in last z block
    let beta = slots(w);
    let roots: Vec<usize> = (f..f + r_roots).collect();
    let mut xs: Vec<F> = beta[..bound].to_vec();
    let mut ys = vec![F(0); bound];
    for &v in &roots {
        xs.push(F((v + 1) as u16));
        ys.push(F(0));
    }
    let mut j = bound;
    while xs.len() < k {
        xs.push(beta[j]);
        ys.push(if j == bound { F(1) } else { F(0) });
        j += 1;
    }
    assert!(j <= w, "needs only padding slots");
    let all_alpha: Vec<F> = (0..n).map(|v| F((v + 1) as u16)).collect();
    let m = interpolate(&xs, &all_alpha);
    let delta: Vec<F> = m.chunks_exact(k).map(|c| dot(c, &ys)).collect();

    let quorum = CommitCertificate::quorum_size(n);
    let bh = [0xcd; 32];
    let commits = (0..quorum).map(|v| CommitVote::sign(&mut h.signers[v], 0, slot, bh).unwrap()).collect();
    let cert = CommitCertificate { consensus_round: 0, decided_slot: slot, finalized_block_hash: bh, commits };
    let mut votes = Vec::new();
    let mut vote_shares = Vec::new();
    for v in 0..n {
        let mut data = shares[v].fields().to_vec();
        if v < f {
            data[zblk] = data[zblk] + delta[v];
        }
        let sh = Share::from_raw(v, data);
        votes.push(SignedReleaseVote::sign_after_decision(&mut h.signers[v], &h.roster, n, &cert, &sh).unwrap());
        vote_shares.push(sh);
    }
    let rep = params.release_attributed(&entry.ek, entry.z_tag.as_ref(), &vote_shares).unwrap();
    let framed: Vec<usize> = (f..n).filter(|v| !roots.contains(v)).collect();
    eprintln!("dk unchanged: {}; attributed bad ({}): all honest = {}", rep.dk[..] == true_dk.dk[..], rep.bad_validators.len(), rep.bad_validators == framed);
    assert_eq!(&rep.dk[..], &true_dk.dk[..]);
    assert_eq!(rep.bad_validators, framed);

    let mut witnesses: Vec<SignedReleaseVote> = votes[..f].to_vec();
    witnesses.extend(roots.iter().map(|&v| votes[v].clone()));
    let accused = framed[0];
    let ev = InvalidShareEvidence {
        pool_entry: entry,
        entry_path: path,
        pool_count: count,
        accused_vote: votes[accused].clone(),
        witness_votes: witnesses,
    };
    let got = ev.verify(params, &h.pool.root(), &h.roster);
    eprintln!("evidence against honest {accused}: {got:?}");
    assert_eq!(got, Some(accused));
}
