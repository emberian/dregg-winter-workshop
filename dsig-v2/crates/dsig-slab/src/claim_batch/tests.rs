use dsig_binfield::GF2_64;
use dsig_binfield::poly::{eq_at_index, eq_eval, fold, mle_eval_bits};

use super::*;
use crate::layout::{Axis, Layout, SegId};

/// `gamma` as a standalone batch draws it: the claims bound on entry
/// ([`BoundClaims::bind_external`]), then their count and values.
fn bind_claims<E: ChallengeField>(t: &mut BinTranscript, _n: usize, claims: &[BinClaim<E>]) -> E {
    let mut bound = BoundClaims::empty();
    bound.bind_external(claims, t);
    bind_claims_bound(&bound, t, claims)
}

/// One round as the receiver takes it: absorb `[c0, c2]`, draw the challenge.
fn send<E: ChallengeField>(t: &mut BinTranscript, msg: [E; 2]) -> E {
    t.absorb_ext(LABEL_ROUND, &msg);
    t.challenge_field()
}

/// `g(r)` for the round polynomial with `g(0) = c0`, leading coefficient `c2` and
/// `g(0) + g(1) = claim` (`ClaimBatchC.roundNext`).
fn round_eval(claim: BinExt, [c0, c2]: [BinExt; 2], r: BinExt) -> BinExt {
    c0 ^ (r * ((claim ^ c2) ^ (c2 * r)))
}

fn table(n: usize, seed: u64) -> Vec<u64> {
    let mut x = seed | 1;
    (0..1usize << (n - 6))
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        })
        .collect()
}

fn claims_on(words: &[u64], n: usize, count: usize) -> Vec<BinClaim> {
    let mut t = BinTranscript::new(b"claim-batch-test/points");
    (0..count)
        .map(|_| {
            let z = t.challenge_exts(n);
            let v = mle_eval_bits(words, &z);
            (z, v)
        })
        .collect()
}

/// Claims lifted from aligned sub-cubes: the top coordinates are bits, so `eq(hi, .)` vanishes
/// outside the sub-cube and the lane pass skips it.
fn lifted_claims_on(words: &[u64], n: usize, subs: &[(usize, usize)]) -> Vec<BinClaim> {
    let mut t = BinTranscript::new(b"claim-batch-test/lifted");
    subs.iter()
        .filter(|&&(vars, sel)| vars <= n && sel < 1 << (n - vars))
        .map(|&(vars, sel)| {
            let mut z = t.challenge_exts(vars);
            z.extend((0..n - vars).map(|i| BinExt::from_bit((sel >> i) & 1 == 1)));
            let v = mle_eval_bits(words, &z);
            (z, v)
        })
        .collect()
}

/// The protocol written out over the dense `2^n` tables of the committed table: the streamed
/// prover must send the same messages.
fn dense_reference<V: ClaimView, E: ChallengeField>(view: &V, words: &[u64], claims: &[BinClaim<E>], t: &mut BinTranscript) -> (ClaimBatchProof<E>, Vec<E>) {
    let n = claims[0].0.len();
    let nc = view.committed_vars();
    let gammas = powers(bind_claims(t, n, claims), claims.len());
    let mut w = vec![E::ZERO; 1 << nc];
    for ((z, _), g) in claims.iter().zip(&gammas) {
        for term in view.terms(z) {
            let lane = lane_table(&term.lane);
            for (x, slot) in w.iter_mut().enumerate() {
                *slot ^= *g * term.coef * lane[x & 63] * eq_at_index(&term.point, x >> 6);
            }
        }
    }
    let mut m: Vec<E> = (0..1usize << nc).map(|i| if (words[i >> 6] >> (i & 63)) & 1 == 1 { E::ONE } else { E::ZERO }).collect();
    let (mut rounds, mut point) = (Vec::new(), Vec::new());
    for _ in 0..nc {
        let msg = pair_products_c02(&w, &m);
        let r = send(t, msg);
        rounds.push(msg);
        point.push(r);
        w = fold(&w, r);
        m = fold(&m, r);
    }
    t.absorb_ext(LABEL_FINAL, &[m[0]]);
    (ClaimBatchProof { rounds, value: m[0] }, point)
}

fn check(claims: &[BinClaim], proof: &ClaimBatchProof) -> Result<BinClaim, ClaimBatchError> {
    verify_claim_batch(claims, proof, &mut BinTranscript::new(b"claim-batch-test"))
}

fn rand_ext(t: &mut BinTranscript) -> BinExt {
    t.challenge_ext()
}

#[test]
fn ten_thousand_small_terms_share_one_block_independent_of_support_metadata() {
    let words = table(LANE_VARS + STAGE_VARS, 0xfeed);
    let selectors: Vec<Vec<_>> = (0..words.len())
        .map(|i| (0..STAGE_VARS).map(|b| BinExt::from_bit((i >> b) & 1 != 0)).collect())
        .collect();
    let points: Vec<_> = selectors.iter().cycle().take(10_000).map(Vec::as_slice).collect();
    let (supports, banks) = term_banks(&words, &points, STAGE_VARS);
    assert!(banks.iter().all(|b| matches!(b, Banks::Packed(block) if std::ptr::eq(*block, words.as_slice()))));
    assert_eq!(supports.len(), points.len());
    assert!(supports.iter().all(|s| s.h0 == 0 && s.blocks == 1 && s.hi.is_none()));
}

#[test]
fn shared_block_banks_preserve_proof_bytes_and_order() {
    fn check_field<E: ChallengeField>() {
        let n = 12;
        let words = table(n, 0xbadc0de);
        let mut rng = BinTranscript::new(b"claim-batch-test/bank-points");
        // Interleave sub-blocks, equal supports with different high weights, an exact block,
        // and a wider support with the same base.
        let claims: Vec<BinClaim<E>> = [(0, 9), (4, 0), (0, 16), (2, 3), (3, 0), (4, 0), (5, 0), (0, 15)]
            .into_iter()
            .map(|(width, sel)| {
                let mut z = rng.challenge_fields::<E>(LANE_VARS + width);
                z.extend((0..n - LANE_VARS - width).map(|i| if (sel >> i) & 1 == 1 { E::ONE } else { E::ZERO }));
                let v = mle_eval_bits(&words, &z);
                (z, v)
            })
            .collect();
        let points: Vec<_> = claims.iter().map(|(z, _)| &z[LANE_VARS..]).collect();
        let (supports, banks) = term_banks(&words, &points, STAGE_VARS);
        for i in [0, 2, 3, 4, 7] {
            let h = supports[i].h0;
            assert!(matches!(banks[i], Banks::Packed(block) if std::ptr::eq(block, &words[h*8..h*8+8])));
        }
        assert_eq!(
            supports.iter().map(|s| (s.h0, s.blocks)).collect::<Vec<_>>(),
            [(1, 1), (0, 2), (2, 1), (1, 1), (0, 1), (0, 2), (0, 4), (1, 1)]
        );
        let mut tp = BinTranscript::new(b"claim-batch-test/banks");
        let mut tr = BinTranscript::new(b"claim-batch-test/banks");
        let (proof, point) = prove_claim_batch(&words, &claims, &mut tp).unwrap();
        let (reference, expected) = dense_reference(&Identity(n), &words, &claims, &mut tr);
        assert_eq!(proof.to_bytes(), reference.to_bytes());
        assert_eq!(point, expected);
        assert_eq!(tp.challenge_field::<E>(), tr.challenge_field::<E>());
    }
    check_field::<BinExt>();
    check_field::<dsig_binfield::BinExt192>();
}

#[test]
fn every_split_cut_matches_dense_rounds() {
    fn check<E: ChallengeField>() {
        let n = LANE_VARS + 7;
        let mut words = table(n, 0xbad5eed);
        words[0] = u64::MAX;
        words[127] = 1 << 63;
        words[32..64].fill(0);
        let mut coins = BinTranscript::new(b"mixed-supports");
        let mut claims: Vec<BinClaim<E>> = (0..=7).map(|width| {
            let mut z = coins.challenge_fields::<E>(LANE_VARS + width);
            z.resize(n, E::ONE);
            let v = mle_eval_bits(&words, &z);
            (z, v)
        }).collect();
        // Same lane and low weights, different high point, then a
        // repeated term. Only the prefix can coalesce these.
        let mut z = claims[7].0.clone();
        z[n - 1] ^= E::ONE;
        claims.push((z.clone(), mle_eval_bits(&words, &z)));
        claims.push(claims[7].clone());
        let mut reference = BinTranscript::new(b"packed-cuts");
        let (want, point) = dense_reference(&Identity(n), &words, &claims, &mut reference);
        let next = reference.challenge_field::<E>();
        for k in 0..=MAX_STAGE_VARS {
            let mut t = BinTranscript::new(b"packed-cuts");
            let gammas = powers(bind_claims(&mut t, n, &claims), claims.len());
            let (rounds, r, value, weight) = prove_claim_batch_at(
                &Identity(n), &words, claims.iter().map(|c| c.0.as_slice()), &gammas,
                &[], SentRounds(&mut Tx::plain(&mut t)), k,
            ).unwrap();
            assert_eq!(r, point, "cut {k}");
            assert_eq!(weight, claims.iter().zip(&gammas).fold(E::ZERO, |a, ((z, _), &g)| a ^ g * eq_eval(z, &r)));
            assert_eq!(ClaimBatchProof { rounds, value }.to_bytes(), want.to_bytes(), "cut {k}");
            t.absorb_ext(LABEL_FINAL, &[value]);
            assert_eq!(t.challenge_field::<E>(), next);
        }
    }
    check::<BinExt>();
    check::<dsig_binfield::BinExt192>();
}

#[test]
fn compact_folds_keep_allocations_and_match_disjoint_tables() {
    fn check_field<E: ChallengeField>() {
        let mut rng = BinTranscript::new(b"claim-batch-test/compact");
        let mut scratch = ([E::ZERO; 32], [E::ZERO; 32]);
        for len in [4 * PAR_ENTRIES, 4 * PAR_ENTRIES + 12, 2 * (3 * PAR_ENTRIES + 1), 130] {
            let mut k = rng.challenge_fields::<E>(len);
            let mut m = rng.challenge_fields::<E>(len);
            let buffers = (k.as_ptr(), m.as_ptr(), k.capacity(), m.capacity());
            while k.len().is_multiple_of(2) {
                let r = rng.challenge_field::<E>();
                let (dk, dm) = (fold(&k, r), fold(&m, r));
                let next = dk.len().is_multiple_of(2);
                let expected = if next { pair_products_c02(&dk, &dm) } else { [E::ZERO; 2] };
                assert_eq!(fold_in_place(&mut k, &mut m, r, &mut scratch, next), expected);
                assert_eq!((&k, &m), (&dk, &dm));
                assert_eq!((k.as_ptr(), m.as_ptr(), k.capacity(), m.capacity()), buffers);
            }
        }
    }
    check_field::<BinExt>();
    check_field::<dsig_binfield::BinExt192>();
}

/// The bound family leaves three blocks. Its last value is still needed for K_k, but
/// `pair_products_c02` may only run on the complete word tables from here on.
#[test]
fn three_terminal_family_blocks_match_the_same_single_bit_claim() {
    const WORD: usize = 3 * (1 << STAGE_VARS) - 1;
    const BIT: usize = 37;
    const INDEX: usize = 64 * WORD + BIT;
    struct SingleBit(Vec<BinExt>);
    impl LinearFamily for SingleBit {
        fn lanes(&self) -> &[BinExt] {
            &self.0
        }
        fn bind(&self, e: &[BinExt; 64]) -> Vec<(usize, Vec<BinExt>)> {
            let mut w = vec![BinExt::ZERO; WORD + 1];
            w[WORD] = e[BIT];
            vec![(0, w)]
        }
    }
    let n = LANE_VARS + STAGE_VARS + 2;
    let mut words = table(n, 0x4545);
    words[WORD] |= 1 << BIT;
    let mut family = SingleBit(vec![BinExt::ZERO; 64 * 64]);
    for u in 0..64 {
        family.0[64 * BIT + u] = BinExt::from_bit((words[WORD] >> u) & 1 != 0);
    }
    let weight = |r: &[BinExt]| Some(eq_at_index(r, INDEX));
    let z = (0..n).map(|i| BinExt::from_bit((INDEX >> i) & 1 != 0)).collect();
    let claims = [(z, BinExt::ONE)];
    let mut t = BinTranscript::new(b"three-terminal-blocks");
    let mut bound = BoundClaims::empty();
    bound.bind_external(&claims, &mut t);
    let (expected, expected_point) = prove_claim_batch_bound(&bound, &words, &claims, &mut t.clone()).unwrap();
    let (proof, point, weights) = prove_claim_batch_linear(&bound, &words, &[], &[(&family, &weight, BinExt::ONE)], &mut t.clone()).unwrap();
    assert_eq!(proof.to_bytes(), expected.to_bytes());
    assert_eq!(point, expected_point);
    let reduced = verify_claim_batch_linear(&bound, n, &[], &[(&weight, BinExt::ONE)], &proof, &weights, &mut t).unwrap();
    assert_eq!(reduced, (point, proof.value));
}

#[test]
fn streamed_prover_matches_the_dense_protocol_and_reduces_to_the_table() {
    for (n, count) in [(7usize, 1usize), (9, 3), (14, 4), (16, 2), (18, 2)] {
        let words = table(n, 0x9e37 + n as u64);
        let mut claims = claims_on(&words, n, count);
        claims.extend(lifted_claims_on(&words, n, &[(n - 2, 1), (8, 3), (n - 1, 0), (6, 2)]));
        let mut tp = BinTranscript::new(b"claim-batch-test");
        let (proof, point) = prove_claim_batch(&words, &claims, &mut tp).unwrap();
        let mut tr = BinTranscript::new(b"claim-batch-test");
        let (dense, dense_point) = dense_reference(&Identity(n), &words, &claims, &mut tr);
        assert_eq!((&proof, &point), (&dense, &dense_point), "n = {n}");
        assert_eq!(proof.value, mle_eval_bits(&words, &point));
        let mut tv = BinTranscript::new(b"claim-batch-test");
        let (r, v) = verify_claim_batch(&claims, &proof, &mut tv).unwrap();
        assert_eq!((r, v), (point, proof.value));
        let next = tp.challenge_ext();
        assert_eq!((tr.challenge_ext(), tv.challenge_ext()), (next, next), "transcripts end in the same state");
        assert_eq!(ClaimBatchProof::from_bytes(n, &proof.to_bytes()).unwrap(), proof);
        assert!(ClaimBatchProof::from_bytes(n + 1, &proof.to_bytes()).is_none());
    }
}

/// Claims on a tiled layout's logical table: the batch runs on the dense committed table, the
/// streamed prover matches the dense protocol, and the reduced claim is the dense table's.
#[test]
fn claims_on_a_tiled_view_reduce_to_the_committed_table() {
    let layout = Layout::tiled(&[
        ("region", &[Axis::zero(6, 52), Axis::repeat(4, 13)]),
        ("ptr", &[Axis::zero(2, 3), Axis::repeat(3, 5)]),
        ("arena", &[Axis::zero(7, 100)]),
        ("entry", &[Axis::whole(3)]),
    ])
    .unwrap();
    assert!(layout.committed_vars() < layout.bit_vars());
    // A conforming logical table: data in the live box, the padding instance repeated, zeros.
    let mut logical = vec![0u64; layout.words()];
    for s in 0..layout.segments().len() {
        let axes = layout.axes(SegId(s)).to_vec();
        let range = layout.word_range(SegId(s));
        for w in 0..range.len() {
            let (mut rest, mut src, mut shift, mut zero) = (w, 0usize, 0usize, false);
            for a in &axes {
                let mut e = rest & ((1 << a.vars) - 1);
                rest >>= a.vars;
                if e >= a.live {
                    match a.pad {
                        crate::layout::Pad::Zero => zero = true,
                        crate::layout::Pad::Repeat => e = a.live,
                        crate::layout::Pad::Only => zero = e != a.live,
                    }
                }
                src |= e << shift;
                shift += a.vars;
            }
            if !zero {
                logical[range.start + w] = (src as u64).wrapping_mul(0xd134_2543_de82_ef95) ^ ((s as u64) << 50);
            }
        }
    }
    let dense = layout.committed_table(&logical).unwrap().unwrap();
    let mut pts = BinTranscript::new(b"claim-batch-test/tiled");
    let mut claims: Vec<BinClaim> = Vec::new();
    for s in 0..layout.segments().len() {
        for _ in 0..2 {
            let z: Vec<BinExt> = (0..layout.segment(SegId(s)).vars).map(|_| rand_ext(&mut pts)).collect();
            let lz = layout.lift(SegId(s), &z);
            let v = mle_eval_bits(&logical, &lz);
            claims.push((lz, v));
        }
    }
    let lz: Vec<BinExt> = (0..layout.bit_vars()).map(|_| rand_ext(&mut pts)).collect();
    claims.push((lz.clone(), mle_eval_bits(&logical, &lz)));

    let mut tp = BinTranscript::new(b"claim-batch-test");
    let (proof, point) = prove_claim_batch_in(&layout, &dense, &claims, &mut tp).unwrap();
    let mut tr = BinTranscript::new(b"claim-batch-test");
    let (reference, ref_point) = dense_reference(&layout, &dense, &claims, &mut tr);
    assert_eq!((&proof, &point), (&reference, &ref_point));
    assert_eq!(point.len(), layout.committed_vars());
    assert_eq!(proof.value, mle_eval_bits(&dense, &point));
    let (r, v) = verify_claim_batch_in(&layout, &claims, &proof, &mut BinTranscript::new(b"claim-batch-test")).unwrap();
    assert_eq!((r, v), (point, proof.value));
    // A false logical claim is refused, and its forged proof reduces to a false committed claim.
    let mut bad = claims.clone();
    bad[1].1 ^= BinExt::ONE;
    assert_eq!(
        verify_claim_batch_in(&layout, &bad, &proof, &mut BinTranscript::new(b"claim-batch-test")),
        Err(ClaimBatchError::FinalCheck)
    );
    let (forged, fpoint) = prove_claim_batch_in(&layout, &dense, &bad, &mut BinTranscript::new(b"claim-batch-test")).unwrap();
    assert_eq!(forged.value, mle_eval_bits(&dense, &fpoint));
    assert_eq!(
        verify_claim_batch_in(&layout, &bad, &forged, &mut BinTranscript::new(b"claim-batch-test")),
        Err(ClaimBatchError::FinalCheck)
    );
    // The verifier weighs the claims by the view's words: with the layout's first two pieces read
    // at each other's selectors, the honest proof is refused.
    struct Moved<'a>(&'a Layout, Vec<u64>);
    impl ClaimView for Moved<'_> {
        fn claim_vars(&self) -> usize {
            self.0.bit_vars()
        }
        fn committed_vars(&self) -> usize {
            self.0.committed_vars()
        }
        fn terms<E: ChallengeField>(&self, z: &[E]) -> Vec<Term<E>> {
            self.0.terms(z)
        }
        fn shape_words(&self) -> Vec<u64> {
            self.1.clone()
        }
    }
    let mut moved = layout.shape_words();
    let first_piece = 6 + 4 * moved[3] as usize;
    assert!(moved[4] >= 2 && moved[first_piece] != moved[first_piece + 3], "two pieces at different selectors");
    moved.swap(first_piece, first_piece + 3);
    assert_eq!(
        verify_claim_batch_in(&Moved(&layout, moved), &claims, &proof, &mut BinTranscript::new(b"claim-batch-test")),
        Err(ClaimBatchError::FinalCheck)
    );
    // The wrong table size is a shape error.
    assert_eq!(
        prove_claim_batch_in(&layout, &logical, &claims, &mut BinTranscript::new(b"x")).unwrap_err(),
        ClaimBatchError::Shape
    );
}

/// Terms with lane pairs other than `eq`'s: `(1, X^(2^j))` weighs bit `u` of a word by `X^u`, so
/// the term is the word table's `GF(2^64)` values at a word point. The batch's prover handles such
/// claims unchanged; its verifier weighs a batch by a layout's words (`ClaimView::shape_words`),
/// which a word view is not.
#[test]
fn word_view_terms_batch_like_bit_claims() {
    struct WordView {
        vars: usize,
        x: GF2_64,
    }
    impl ClaimView for WordView {
        fn claim_vars(&self) -> usize {
            self.vars
        }
        fn committed_vars(&self) -> usize {
            self.vars
        }
        fn terms<E: ChallengeField>(&self, z: &[E]) -> Vec<Term<E>> {
            let mut pow = E::from_gf64(self.x);
            let lane = core::array::from_fn(|_| {
                let p = [E::ONE, pow];
                pow *= pow;
                p
            });
            vec![Term { coef: E::ONE, lane, point: z[LANE_VARS..].to_vec() }, Term::eq(z[0], z)]
        }
        fn shape_words(&self) -> Vec<u64> {
            unreachable!("a word view is proved here, not verified: its terms are not a layout's")
        }
    }
    let n = 12;
    let words = table(n, 41);
    let view = WordView { vars: n, x: GF2_64(0x1b) };
    // The word-view value: `sum_y eq(point, y) sum_u X^u bit_u(words[y])`, plus `z_0 m~(z)`.
    let mut pts = BinTranscript::new(b"claim-batch-test/words");
    let claims: Vec<BinClaim> = (0..3)
        .map(|_| {
            let z = pts.challenge_exts(n);
            let words_at = (0..words.len()).fold(BinExt::ZERO, |acc, y| {
                let mut word = BinExt::ZERO;
                let mut pw = BinExt::ONE;
                for u in 0..64 {
                    if (words[y] >> u) & 1 == 1 {
                        word ^= pw;
                    }
                    pw = pw.mul_gf64(view.x);
                }
                acc ^ (eq_at_index(&z[LANE_VARS..], y) * word)
            });
            (z.clone(), words_at ^ (z[0] * mle_eval_bits(&words, &z)))
        })
        .collect();
    for (z, v) in &claims {
        assert_eq!(view.terms(z).iter().fold(BinExt::ZERO, |acc, t| acc ^ t.eval(&words)), *v);
    }
    let mut tp = BinTranscript::new(b"claim-batch-test");
    let (proof, point) = prove_claim_batch_in(&view, &words, &claims, &mut tp).unwrap();
    let (reference, ref_point) = dense_reference(&view, &words, &claims, &mut BinTranscript::new(b"claim-batch-test"));
    assert_eq!((&proof, &point), (&reference, &ref_point));
    assert_eq!(proof.value, mle_eval_bits(&words, &point));
}

/// Each lie is told in the statement; the honest proof, and a proof made for the lie, are both
/// rejected or reduce to a false claim on the table.
#[test]
fn false_moved_and_dropped_claims_are_rejected() {
    let n = 12;
    let words = table(n, 77);
    let mut claims = claims_on(&words, n, 3);
    claims.extend(lifted_claims_on(&words, n, &[(9, 5)]));
    let (proof, _) = prove_claim_batch(&words, &claims, &mut BinTranscript::new(b"claim-batch-test")).unwrap();
    check(&claims, &proof).unwrap();

    // One false value: the honest proof fails the final check; a proof made for the false
    // statement passes the batch and reduces to a claim the table does not satisfy.
    for j in 0..claims.len() {
        let mut bad = claims.clone();
        bad[j].1 ^= BinExt::ONE;
        assert_eq!(check(&bad, &proof), Err(ClaimBatchError::FinalCheck));
        let (forged, point) = prove_claim_batch(&words, &bad, &mut BinTranscript::new(b"claim-batch-test")).unwrap();
        assert_eq!(forged.value, mle_eval_bits(&words, &point));
        assert_eq!(check(&bad, &forged), Err(ClaimBatchError::FinalCheck));
        // The forger's only way through the final check is a value that is not the table's.
        let mut lying = forged.clone();
        let coef = powers(bind_claims(&mut BinTranscript::new(b"claim-batch-test"), n, &bad), bad.len());
        let w_at = bad.iter().zip(&coef).fold(BinExt::ZERO, |acc, ((z, _), c)| acc ^ (*c * eq_eval(z, &point)));
        let mut running = bad.iter().zip(&coef).fold(BinExt::ZERO, |acc, ((_, v), c)| acc ^ (*c * *v));
        let mut tt = BinTranscript::new(b"claim-batch-test");
        bind_claims(&mut tt, n, &bad);
        for msg in &forged.rounds {
            let r = send(&mut tt, *msg);
            running = round_eval(running, *msg, r);
        }
        lying.value = running * w_at.inverse();
        let (_, v) = check(&bad, &lying).expect("the batch alone cannot see the lie");
        assert_ne!(v, mle_eval_bits(&words, &point), "the reduced claim carries the lie to the opening");
    }

    // A delta moved between two claims (sum unchanged under gamma = 1).
    let d = claims[2].1 ^ BinExt::ONE;
    let mut moved = claims.clone();
    moved[0].1 ^= d;
    moved[1].1 ^= d;
    assert_eq!(check(&moved, &proof), Err(ClaimBatchError::FinalCheck));
    let (forged, point) = prove_claim_batch(&words, &moved, &mut BinTranscript::new(b"claim-batch-test")).unwrap();
    assert_eq!(check(&moved, &forged), Err(ClaimBatchError::FinalCheck));
    assert_eq!(forged.value, mle_eval_bits(&words, &point));

    // A dropped claim: the proof for all claims does not verify for fewer, nor the reverse.
    let dropped = &claims[..claims.len() - 1];
    assert_eq!(check(dropped, &proof), Err(ClaimBatchError::FinalCheck));
    let (short, _) = prove_claim_batch(&words, dropped, &mut BinTranscript::new(b"claim-batch-test")).unwrap();
    assert_eq!(check(&claims, &short), Err(ClaimBatchError::FinalCheck));

    // Tampered rounds and final value.
    for rnd in [0, LANE_VARS - 1, LANE_VARS, n - 1] {
        for k in 0..2 {
            let mut bad = proof.clone();
            bad.rounds[rnd][k] ^= BinExt::ONE;
            assert_eq!(check(&claims, &bad), Err(ClaimBatchError::FinalCheck));
        }
    }
    let mut bad = proof.clone();
    bad.value ^= BinExt::ONE;
    assert_eq!(check(&claims, &bad), Err(ClaimBatchError::FinalCheck));
    // Shapes.
    let mut short = proof.clone();
    short.rounds.pop();
    assert_eq!(check(&claims, &short), Err(ClaimBatchError::Shape));
    assert_eq!(check(&[], &proof), Err(ClaimBatchError::Shape));
    let mut ragged = claims.clone();
    ragged[1].0.pop();
    assert_eq!(check(&ragged, &proof), Err(ClaimBatchError::Shape));
    assert_eq!(prove_claim_batch(&words[1..], &claims, &mut BinTranscript::new(b"x")).unwrap_err(), ClaimBatchError::Shape);
}

/// A prover that picks its values after seeing `gamma`: `v_0 + gamma d` and `v_1 + d` leave
/// `v_0 + gamma v_1` unchanged in characteristic 2, so a verifier that drew `gamma` before
/// absorbing the values would accept the honest proof for them. The values are bound, the
/// coefficients change, and the proof is rejected.
#[test]
fn values_that_cancel_under_an_unbound_gamma_are_rejected() {
    let n = 10;
    let words = table(n, 78);
    let claims = claims_on(&words, n, 3);
    let (proof, _) = prove_claim_batch(&words, &claims, &mut BinTranscript::new(b"claim-batch-test")).unwrap();
    let gamma = bind_claims(&mut BinTranscript::new(b"claim-batch-test"), n, &claims);
    let coef = powers(gamma, claims.len());
    let d = claims[2].1 ^ BinExt::ONE;
    assert_ne!(d, BinExt::ZERO);
    let mut bad = claims.clone();
    bad[0].1 ^= gamma * d;
    bad[1].1 ^= d;
    let sum = |cs: &[BinClaim]| cs.iter().zip(&coef).fold(BinExt::ZERO, |acc, ((_, v), c)| acc ^ (*c * *v));
    assert_eq!(sum(&bad), sum(&claims));
    assert!(bad[0].1 != claims[0].1 && bad[1].1 != claims[1].1);
    assert_ne!(bind_claims(&mut BinTranscript::new(b"claim-batch-test"), n, &bad), gamma);
    assert_eq!(check(&bad, &proof), Err(ClaimBatchError::FinalCheck));
}

#[test]
fn sparse_blocks_preserve_both_terminal_evaluations() {
    // Leave gaps, overlap the last block and include a two-block support.
    for n in [19, 20] {
        let words = table(n, 47);
        let claims = lifted_claims_on(&words, n, &[(18, 0), (17, (1 << (n - 17)) - 1), (6, words.len() - 1)]);
        let mut t = BinTranscript::new(b"sparse-terminal");
        for gamma in [t.challenge_exts(claims.len()), vec![BinExt::ZERO; claims.len()]] {
            let (_, r, value, weight) = prove_claim_batch_core(
                &Identity(n), &words, claims.iter().map(|c| c.0.as_slice()), &gamma, &[], SentRounds(&mut Tx::plain(&mut t)),
            ).unwrap();
            let expected = claims.iter().zip(&gamma).fold(BinExt::ZERO, |acc, ((z, _), g)| acc ^ *g * eq_eval(z, &r));
            assert_eq!(weight, expected);
            assert_eq!(value, mle_eval_bits(&words, &r));
        }
    }
}

/// The claim batch inside a GPU scope (the device builds `K'` from the terms' streams and `M`
/// from the words, and runs every word round) sends the CPU's proof: dense claims, lifted claims
/// on sub-cubes of several sizes, and both together.
#[cfg(feature = "vulkan")]
#[test]
#[ignore = "needs a Vulkan GPU"]
fn claim_batch_on_the_gpu_has_the_cpu_proof() {
    let Ok(service) = crate::gpu::GpuService::start() else {
        assert!(std::env::var_os("DSIG_VULKAN_ALLOW_SKIP").is_some(), "no Vulkan GPU (DSIG_VULKAN_ALLOW_SKIP=1 passes over it)");
        return;
    };
    let client = service.client();
    let n = 21;
    let words = table(n, 0x5eed_c1a1);
    let mut claims = claims_on(&words, n, 3);
    claims.extend(lifted_claims_on(&words, n, &[(12, 5), (17, 3), (9, 1000), (20, 1), (6, 77)]));
    for claims in [&claims[..3], &claims[3..], &claims[..]] {
        let mut t = BinTranscript::new(b"claim-batch-test/gpu");
        let cpu = prove_claim_batch(&words, claims, &mut t).unwrap();
        let mut t = BinTranscript::new(b"claim-batch-test/gpu");
        let (gpu, stats) = crate::gpu::try_with_gpu(&client, || prove_claim_batch(&words, claims, &mut t).unwrap()).unwrap();
        assert!(stats.dense_sessions_started > 0, "the word rounds ran on the device");
        assert_eq!(gpu, cpu);
    }

    // Lane folding requires both a resident table and a segment of at least 2^23 bits.
    // Mix two such terms with sub-blocks that still share their banks on the host.
    let n = 23;
    let words = table(n, 0x5eed_c1a2);
    let mut claims = claims_on(&words, n, 2);
    claims.extend(lifted_claims_on(&words, n, &[(6, 3), (8, 1), (17, 2)]));
    let mut t = BinTranscript::new(b"claim-batch-test/resident");
    let cpu = prove_claim_batch(&words, &claims, &mut t.clone()).unwrap();
    let (gpu, stats) = crate::gpu::try_with_gpu(&client, || {
        let _resident = crate::gpu::maybe_resident_table(&words, &[]).expect("resident claim table");
        prove_claim_batch(&words, &claims, &mut t).unwrap()
    }).unwrap();
    assert_eq!(stats.lane_folds, 2);
    assert!(stats.dense_sessions_started > 0);
    assert_eq!(gpu, cpu);
}

/// A large row dispatch between two small groups, with a second term
/// sharing its support. Compare each result with the same job by itself.
#[test]
fn large_and_small_banks_keep_the_input_order() {
    let k = 3;
    let width = k + 16;
    let words = table(width + LANE_VARS, 7101);
    let mut rng = BinTranscript::new(b"mixed-bank-work");
    let inputs: Vec<Vec<BinExt>> = [8, width, 2, 10, width].into_iter().map(|n| {
        let mut z = rng.challenge_exts(n);
        z.resize(width, BinExt::ONE);
        z
    }).collect();
    let points = inputs.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let (supports, banks) = term_banks(&words, &points, k);
    assert_eq!(supports[1].blocks, 1 << 16);
    assert_eq!(supports[4].blocks, 1 << 16);
    for (i, point) in points.iter().enumerate() {
        let (want, alone) = term_banks(&words, &[*point], k);
        assert_eq!((supports[i].h0, supports[i].blocks), (want[0].h0, want[0].blocks));
        match (&banks[i], &alone[0]) {
            (Banks::Weighted(a), Banks::Weighted(b)) => assert_eq!(a, b),
            (Banks::Packed(a), Banks::Packed(b)) => assert_eq!(a, b),
            _ => panic!("bank kind changed at position {i}"),
        }
    }
}
