//! Cold-audit tests of the packed mode (not part of the repository).
use super::tests::*;
use super::tests_packed::*;
use super::*;
use crate::{
    field::{F, Q},
    packed::{self, FMASK, PackedCheck, SEED_LEN},
    ext::EXT_DEG,
    protocol::{AbortReason, CheckFailure, Outgoing, PostBody, Round},
    release::{ReleaseError, list_decode_columns, validate_short_s_and_e},
    sharing::{dot, interpolate, parties, random, slot_points},
};
use libcrux_ml_kem::mlkem768 as kem;
use std::collections::BTreeSet;

/// A stock ML-KEM-768 key, its `ŝ` shared in packed blocks for `p` by a trusted dealer.
fn synthetic_packed_key(p: Params) -> ([u8; 1184], Vec<Share>, Vec<F>) {
    let mut seed = [0u8; 64];
    getrandom::fill(&mut seed).unwrap();
    let kp = kem::generate_key_pair(seed);
    let ek: [u8; 1184] = *kp.pk();
    let mut s_hat = vec![F(0); 768];
    assert!(crate::ring::decode_canonical(&kp.sk()[..1152], &mut s_hat));
    let (n, f, w) = (p.n(), p.f(), p.stored_width());
    let mut def = slot_points(w);
    def.extend_from_slice(&parties(n)[..f]);
    let m = interpolate(&def, &parties(n));
    let mut data = vec![Vec::with_capacity(p.blocks()); n];
    for b in 0..p.blocks() {
        let mut vals = s_hat[b * w..(b + 1) * w].to_vec();
        vals.extend_from_slice(&random(f));
        for (j, row) in m.chunks_exact(def.len()).enumerate() {
            data[j].push(dot(row, &vals));
        }
    }
    let shares = data.into_iter().enumerate().map(|(j, d)| Share::from_raw(j, d)).collect();
    (ek, shares, s_hat)
}

/// P0 candidate. Default widths at n = 100 (f = 33, stored degree 40). All 67 honest validators
/// vote. Of the 33 corrupt ones, 6 are silent (or were excluded at generation and hold no share)
/// and 27 vote wrong. Unique decoding covers 26 errors among 94 votes; list decoding is asked for
/// agreement 94 - 33 = 61, which is below the list radius, although 67 votes agree.
#[test]
fn audit_release_blocked_by_silent_plus_wrong_within_f() {
    let p = Params::packed(100).unwrap();
    assert_eq!((p.f(), p.width(), p.stored_width(), p.degree()), (33, 12, 8, 40));
    let (ek, shares, s_hat) = synthetic_packed_key(p);
    let true_dk = p.release(&ek, &shares).expect("all shares release");
    let wrong = |v: usize, shares: &[Share]| -> Share {
        let mut d = shares[v].fields().to_vec();
        d.iter_mut().enumerate().for_each(|(r, x)| *x = *x + F(((r * 7 + v) % 3328 + 1) as u16));
        Share::from_raw(v, d)
    };
    // Control: all f wrong among all n votes decodes.
    let votes: Vec<Share> = (0..100).map(|v| if v < 33 { wrong(v, &shares) } else { shares[v].clone() }).collect();
    let rep = p.release_attributed(&ek, &votes).expect("f wrong among n");
    assert_eq!(&rep.dk[..], &true_dk[..]);
    assert_eq!(rep.bad_validators, (0..33).collect::<Vec<_>>());
    let mut blocked = Vec::new();
    for silent in 0..=12usize {
        // Corrupt 0..silent are silent, silent..33 vote wrong, 33..100 are honest and all vote.
        let votes: Vec<Share> = (silent..100).map(|v| if v < 33 { wrong(v, &shares) } else { shares[v].clone() }).collect();
        match p.release_attributed(&ek, &votes) {
            Ok(rep) => assert_eq!(&rep.dk[..], &true_dk[..]),
            Err(e) => {
                assert_eq!(e, ReleaseError::Uncorrectable);
                blocked.push(silent);
                // The same votes decode if the decoder asks for the agreement that is there.
                let xs: Vec<F> = votes.iter().map(|v| F((v.index() + 1) as u16)).collect();
                let cols: Vec<&[F]> = votes.iter().map(|v| v.fields()).collect();
                let key_valid = |s: &[F]| validate_short_s_and_e(&ek, &mut s.to_vec()).is_ok();
                let (s, bad) = list_decode_columns(&xs, p.degree(), &slot_points(8), &cols, 67, &key_valid).expect("decodable at the true agreement");
                assert_eq!(s, s_hat);
                assert_eq!(bad.len(), 33 - silent);
            }
        }
    }
    eprintln!("AUDIT release at n=100: blocked with all 67 honest voting when the silent corrupt number {blocked:?}");
    assert!(blocked.is_empty(), "release blocked by {blocked:?} silent + the rest wrong, all within f = 33, every honest vote present");
}

/// Free aborts. Each attempt, one corrupt party withholds its deal from one honest party it has
/// no dispute with yet. The replay finds a disputed pair and blames nobody.
#[test]
fn audit_free_aborts_by_disputed_pairs() {
    let p = fixed();
    let corrupt = [0usize, 1, 2];
    let plan: Vec<(Pid, Pid)> = corrupt.iter().flat_map(|&c| [3usize, 4, 5].map(|h| (c, h))).collect();
    let mut sessions: Vec<pqtr_core::Hash> = Vec::new();
    let mut adv = adversary(&corrupt, |ctx, me, mut out: Outgoing| {
        if !sessions.contains(&ctx.plan.session) {
            sessions.push(ctx.plan.session);
        }
        let attempt = sessions.iter().position(|s| *s == ctx.plan.session).unwrap();
        if ctx.round == Round::Deal
            && let Some(&(c, h)) = plan.get(attempt)
            && c == me
        {
            let at = out.p2p.iter().position(|(to, _)| *to == h).unwrap();
            let m = out.p2p.remove(at);
            out.withheld.push(m);
        }
        out
    });
    let out = p.generate_keys(&[random32(), random32()], &mut adv).unwrap();
    let set: BTreeSet<Pid> = corrupt.iter().copied().collect();
    assert_blame_sound(&out.report, &set);
    eprintln!("AUDIT free aborts at n=10, f=3: attempts {}, excluded {:?}, slashed {:?}, pairs {}", out.report.attempts.len(), out.report.excluded, out.report.slashed, out.report.pairs.len());
    assert_eq!(out.report.attempts.len(), 10, "f^2 = 9 aborted sessions, then one that completes");
    assert!(out.report.excluded.is_empty() && out.report.slashed.is_empty(), "nobody pays for nine aborted sessions");
}

/// Storage king 0 shifts slot 0 of the first reduced row of two of its tiles by +5 and -5 (each a
/// polynomial of degree < ell, so every degree holds). Only weights that differ per tile see it.
#[test]
fn audit_cross_tile_cancellation_is_caught() {
    let (out, _) = run(fixed(), 2, &[0], |ctx, me, mut out| {
        let pk = ctx.plan.packed();
        if first(ctx) && ctx.round == Round::TReturn && me == 0 {
            let per = pk.ell_s + pk.ell;
            add_to_slot(pk, &mut out.p2p, 0, 0, F(5));
            add_to_slot(pk, &mut out.p2p, per, 0, F(0) - F(5));
        }
        out
    });
    assert_caught(&out, PackedCheck::Storage, &[0]);
}

/// The same within one tile: rows 0 and 1 of tile 0, slot 0, by +5 and -5.
#[test]
fn audit_cross_row_cancellation_in_a_tile_is_caught() {
    let (out, _) = run(fixed(), 2, &[0], |ctx, me, mut out| {
        let pk = ctx.plan.packed();
        if first(ctx) && ctx.round == Round::TReturn && me == 0 {
            add_to_slot(pk, &mut out.p2p, 0, 0, F(5));
            add_to_slot(pk, &mut out.p2p, 1, 0, F(0) - F(5));
        }
        out
    });
    assert_caught(&out, PackedCheck::Storage, &[0]);
}

/// A party commits to shares of t̂ shifted by +1 on row 0 and -1 on row 1, posts its true
/// fingerprint, and opens what it committed to. Only fingerprint weights that differ per row
/// tell the opening from the true one; then the king drops it and the key is right.
#[test]
fn audit_cancelling_shift_of_committed_t_hat_is_dropped() {
    let mut wrong: Option<Vec<F>> = None;
    let (out, _) = run(fixed(), 2, &[0], |ctx, me, mut out| {
        if !first(ctx) {
            return out;
        }
        match ctx.round {
            Round::Commit => {
                let party = rerun(ctx, me, Round::Commit);
                let st = party.pk.as_deref().unwrap();
                let mut body = st.salt.clone();
                body.extend_from_slice(&st.fp_blind.0);
                body.extend_from_slice(&st.t_hat);
                body[SEED_LEN + EXT_DEG] = body[SEED_LEN + EXT_DEG] + F(1);
                body[SEED_LEN + EXT_DEG + 1] = body[SEED_LEN + EXT_DEG + 1] - F(1);
                let Some(PostBody::Commits(c)) = out.post.as_mut() else { panic!() };
                c[0] = packed::opening_commitment(&ctx.plan.session, me, &body);
                wrong = Some(body);
            }
            Round::OSend => out.p2p[0].1 = wrong.clone().unwrap(),
            Round::ChainOpen => out.post = Some(PostBody::Fields(wrong.clone().unwrap())),
            _ => {}
        }
        out
    });
    assert_eq!(out.report.attempts.len(), 1);
}

/// Collector 0 lies about the roots of slot 0 of two live rows so that the errors of `C^2 - x^2`
/// are +d and -d, with `U = 1 / C` on both (so the public-data check holds). Only square weights
/// that differ per row see it.
#[test]
fn audit_cancelling_square_errors_are_caught() {
    let (out, _) = run(fixed(), 2, &[0], |ctx, _me, mut out| {
        let pk = ctx.plan.packed();
        if first(ctx) && ctx.round == Round::Roots {
            let (ma, ua, ca) = live_row(pk, &out.p2p, 3);
            let (mb, ub, cb) = live_row(pk, &out.p2p, ma + 1);
            let root = |y: F| canonical_root_inv(y).map(F::inv);
            let (d, ra, rb) = (1..Q).find_map(|d| Some((d, root(ca[0] * ca[0] + F(d))?, root(cb[0] * cb[0] - F(d))?))).unwrap();
            assert!(d != 0);
            add_to_slot(pk, &mut out.p2p, 2 * ma + 1, 0, ra - ca[0]);
            add_to_slot(pk, &mut out.p2p, 2 * ma, 0, ra.inv() - ua[0]);
            add_to_slot(pk, &mut out.p2p, 2 * mb + 1, 0, rb - cb[0]);
            add_to_slot(pk, &mut out.p2p, 2 * mb, 0, rb.inv() - ub[0]);
        }
        out
    });
    assert_caught(&out, PackedCheck::Squares, &[0]);
}

/// The collector of the spare rows (member 9 here) posts a wrong square for one spare slot.
#[test]
fn audit_wrong_spare_square_is_caught() {
    let (out, _) = run(fixed(), 2, &[9], |ctx, me, mut out| {
        let pk = ctx.plan.packed();
        if first(ctx) && ctx.round == Round::Announce {
            assert!(pk.collectors.iter().any(|c| pk.mem[c.king] == me && !c.spare.is_empty()));
            let Some(PostBody::Fields(v)) = out.post.as_mut() else { panic!() };
            let last = v.len() - 1;
            // Another nonzero square.
            let y = v[last];
            v[last] = (1..Q).map(|c| F(c) * F(c)).find(|&s| s != y).unwrap();
        }
        out
    });
    assert_caught(&out, PackedCheck::Squares, &[9]);
}

/// The square masks are of full degree `2D - ell`: with fewer free coefficients a collector that
/// knows `Z` solves for the mask and reads `x^2` as a polynomial, which gives every sign of a row
/// up to one common sign.
#[test]
fn audit_square_masks_are_of_full_degree() {
    let plan = fixed().keygen_plan_packed(random32(), &[random32(), random32()], (0..10).collect(), 3, BTreeSet::new());
    let pk = plan.packed();
    let (parties, _chain) = drive(&plan, Round::Square);
    let c = &pk.collectors[0];
    let deg = 2 * pk.d - pk.ell;
    let xs: Vec<F> = c.basis.iter().map(|&j| pk.alpha[j]).collect();
    let r: Vec<F> = c.basis.iter().map(|&j| parties[j].pk.as_deref().unwrap().ext[FMASK][0][0]).collect();
    let on = |d: usize| {
        let rest = interpolate(&xs[..d + 1], &xs[d + 1..]);
        rest.chunks(d + 1).zip(&r[d + 1..]).all(|(row, &v)| dot(row, &r[..d + 1]) == v)
    };
    assert!(on(deg), "the mask is above its degree");
    assert!(!on(deg - 1), "the mask is not of full degree {deg}");
}

/// A check abort that only a complaint flag reports: a level king withholds its return from one
/// honest party. (What the complaint flag is for.)
#[test]
fn audit_withheld_king_return_aborts() {
    let (out, set) = run(fixed(), 2, &[0], |ctx, me, mut out| {
        if first(ctx) && ctx.round == Round::MulReturn(0) && me == 0 {
            let at = out.p2p.iter().position(|(to, _)| *to == 7).unwrap();
            let m = out.p2p.remove(at);
            out.withheld.push(m);
        }
        out
    });
    assert!(out.report.attempts.len() >= 2, "a withheld return must abort the attempt");
    assert!(matches!(out.report.attempts[0].reason, Some(AbortReason::Check(CheckFailure::Complaint(_) | CheckFailure::Packed(_)))));
    assert!(out.report.pairs.iter().all(|(a, b)| set.contains(a) || set.contains(b)));
}

/// Collector 0 scales `U` on slot 0 of two live rows by `1 + e` and `1 - e` (degree < ell, `C`
/// untouched, so the squares hold). `U C - 1` is then `+e` and `-e` on that slot: only weights
/// that differ per row see it.
#[test]
fn audit_cancelling_root_product_errors_are_caught() {
    let (out, _) = run(fixed(), 2, &[0], |ctx, _me, mut out| {
        let pk = ctx.plan.packed();
        if first(ctx) && ctx.round == Round::Roots {
            let (ma, ua, _) = live_row(pk, &out.p2p, 3);
            let (mb, ub, _) = live_row(pk, &out.p2p, ma + 1);
            add_to_slot(pk, &mut out.p2p, 2 * ma, 0, F(7) * ua[0]);
            add_to_slot(pk, &mut out.p2p, 2 * mb, 0, F(0) - F(7) * ub[0]);
        }
        out
    });
    assert_caught(&out, PackedCheck::RootProduct, &[0]);
}

/// Storage king 0 shifts stored slot 0 of the columns of keys 0 and 1 of one tile by +5 and -5.
#[test]
fn audit_cross_column_cancellation_is_caught() {
    let (out, _) = run(fixed(), 2, &[0], |ctx, me, mut out| {
        let pk = ctx.plan.packed();
        if first(ctx) && ctx.round == Round::TReturn && me == 0 {
            let ell_s = pk.ell_s;
            for (j, (_, body)) in out.p2p.iter_mut().enumerate() {
                body[ell_s] = body[ell_s] + F(5) * pk.e_s[j * ell_s];
                body[ell_s + 1] = body[ell_s + 1] - F(5) * pk.e_s[j * ell_s];
            }
        }
        out
    });
    assert_caught(&out, PackedCheck::Storage, &[0]);
}

/// Storage king 0 adds to one stored column a polynomial that is zero on the stored slots and of
/// degree `Ds + 2` (still fixed by the honest shares). The stored block is then not of degree `Ds`.
#[test]
fn audit_stored_column_above_its_degree_is_caught() {
    let (out, _) = run(fixed(), 2, &[0], |ctx, me, mut out| {
        let pk = ctx.plan.packed();
        if first(ctx) && ctx.round == Round::TReturn && me == 0 {
            assert_eq!((pk.ds, pk.m() - pk.t - 1, pk.ell_s), (4, 6, 2));
            for (j, (_, body)) in out.p2p.iter_mut().enumerate() {
                let a = pk.alpha[j];
                body[pk.ell_s] = body[pk.ell_s] + a * (a + F(1)) * a.pow(4);
            }
        }
        out
    });
    assert_caught(&out, PackedCheck::Storage, &[0]);
}

/// The re-randomisers of t̂ are of full degree `Dc - ell`.
#[test]
fn audit_re_randomisers_are_of_full_degree() {
    let plan = fixed().keygen_plan_packed(random32(), &[random32(), random32()], (0..10).collect(), 3, BTreeSet::new());
    let pk = plan.packed();
    let (parties, _chain) = drive(&plan, Round::Square);
    let deg = pk.dc - pk.ell;
    let r: Vec<F> = parties.iter().map(|p| p.pk.as_deref().unwrap().ext[packed::FTM][0][0]).collect();
    let on = |d: usize| {
        let rest = interpolate(&pk.alpha[..d + 1], &pk.alpha[d + 1..]);
        rest.chunks(d + 1).zip(&r[d + 1..]).all(|(row, &v)| dot(row, &r[..d + 1]) == v)
    };
    assert!(on(deg) && !on(deg - 1), "the re-randomiser is not of degree exactly {deg}");
}

/// The fallback reads only authentic openings: a party forces it (no coin reveal) and posts an
/// opening that is not the committed one.
#[test]
fn audit_fallback_ignores_an_opening_that_is_not_the_committed_one() {
    let (out, set) = run(fixed(), 2, &[0], |ctx, _me, mut out| {
        let claim_coin = Round::Coin(ctx.plan.packed().claim_coin());
        if ctx.round == claim_coin {
            out.post = None;
        }
        if ctx.round == Round::ChainOpen {
            let Some(PostBody::Fields(v)) = out.post.as_mut() else { panic!("the fallback runs") };
            v[SEED_LEN + EXT_DEG] = v[SEED_LEN + EXT_DEG] + F(1);
        }
        out
    });
    assert_eq!(out.report.attempts.len(), 1);
    assert_eq!(out.report.slashed, set);
}

/// A longer fuzz than the suite's: `f` faulty parties in all, of which up to one is an honest
/// party that finality reaches late; the rest deviate at random in every round and in the dispute.
#[test]
fn audit_fuzz_with_late_parties() {
    let mut rng = Rng::new();
    let (mut aborted, mut fallback_slashed) = (0usize, 0usize);
    for trial in 0..90 {
        let (n, p) = match trial % 3 {
            0 => (10, pk(10, 2, 2)),
            1 => (13, pk(13, 2, 1).with_seeded_dealing(false)),
            _ => (16, pk(16, 3, 2)),
        };
        let n_late = trial % 2;
        let mut corrupt = BTreeSet::new();
        while corrupt.len() < p.f() - n_late {
            corrupt.insert(rng.below(n));
        }
        let mut late = BTreeSet::new();
        while late.len() < n_late {
            let q = rng.below(n);
            if !corrupt.contains(&q) {
                late.insert(q);
            }
        }
        let corrupt_v: Vec<Pid> = corrupt.iter().copied().collect();
        let mut arng = Rng::new();
        let aggressiveness = 1 + trial as u64 % 3;
        let inner = adversary(&corrupt_v, |ctx, party, out| fuzz_tamper(&mut arng, aggressiveness, n, ctx, party, out));
        let mut adv = Delaying { inner, late: late.clone() };
        let out = p.generate_keys(&[random32()], &mut adv).unwrap_or_else(|e| panic!("trial {trial}: {e:?}"));
        let r = &out.report;
        assert!(r.excluded.is_subset(&corrupt), "trial {trial}: excluded {:?}, corrupt {corrupt:?}", r.excluded);
        let faulty: BTreeSet<Pid> = corrupt.union(&late).copied().collect();
        assert!(r.slashed.is_subset(&faulty), "trial {trial}: slashed {:?}, corrupt {corrupt:?}, late {late:?}", r.slashed);
        assert!(r.pairs.iter().all(|(a, b)| corrupt.contains(a) || corrupt.contains(b)), "trial {trial}");
        for k in &out.keys {
            assert_key_ok(p, &k.ek, &k.shares, &corrupt);
        }
        aborted += r.attempts.len() - 1;
        fallback_slashed += r.slashed.intersection(&late).count();
    }
    eprintln!("AUDIT fuzz: 90 sessions, aborted attempts {aborted}, honest late parties listed as slashed {fallback_slashed}");
}
