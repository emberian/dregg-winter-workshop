//! The first stage of the opening's sum-check, read off per-block tensors instead of a weight table
//! the size of the commitment (the ring switch of Flock, arXiv 2607.27491, and of its reference code
//! `p3_sumcheck::ring_switch::bits::deferred`, carried over to the affine combiner).
//!
//! # What the dense prover computes
//!
//! The sum-check proves `<p, W> = sigma` over the `n = word_vars` coefficient variables, `p` the
//! committed `GF(2^64)` novel-basis coefficients and `W(c) = phi(sum_i eta^i z_i^c)`, `phi` the
//! `F_2`-linear ring-switching map ([`super::PhiLut`]). Writing `W` costs a 320-bit product and a
//! `320 x 320` bit map per coefficient, and each of the first stage's `k` rounds then reads and folds
//! both tables at full size.
//!
//! # What is computed here instead
//!
//! Split a coefficient index `c = (h, b)`, `b` its low `k` bits (the stage's variables, bound first)
//! and `h` the rest. The level-`j` tables (after `j` rounds) are local linear images of each block
//! `h`: `p_j(h, .) = F_j p(h, .) + [entry 0] delta_j(h)` and `W_j(h, .) = G_j W(h, .)`, with `F_j`,
//! `G_j` small matrices of challenges. Every message term is then
//!
//! ```text
//!     sum_h (a . p(h, .)) (c . W(h, .)) = a^T Gamma c,      Gamma[b][b'] = sum_h p(h, b) W(h, b')
//! ```
//!
//! and `Gamma` needs no table of `W`: with `s_{b,u} = sum_h bit_u(p(h, b)) z_hi^h` (the lane
//! values of block position `b`, one pass over the words, which also gives the lanes the transcript
//! absorbs), `Gamma[b][b'] = sum_i sum_u X^u phi(eta^i z_lo^b' s_{b,u})`: `p(h, b) phi(y)` is the
//! ring-switching contraction of `p(h, b) (x) y` and is additive in it.
//!
//! The affine combiner's `low(Y p_o)` reads across blocks only at a block's first pair (the
//! global pair `x = h 2^(k-j-1)`), where it is `tau_j(h) = A (L_j(h - 1) + L_j(h | (2^tz(h) - 1)))`,
//! `L_j(g)` block `g`'s last level-`j` entry (local: only entry 0 of a block ever takes a term from
//! another block, and `low(Y p_o)` reads odd entries only). Its message terms are
//! `sum_h tau_j(h) (c . W(h, .))`, read the same way from the lanes of `tau_j` over `z_hi`
//! (`2^(n-k)` rows); its term in the folded table accumulates in `delta_j = sum_{j'<j} beta_j' tau_j'`.
//!
//! After the stage the folded tables are written once at `2^(n-k)`: `p_k(h) = F_k p(h, .) +
//! delta_k(h)` and `W_k(h) = sum_i psi_i(z_hi^h)`, `psi_i = sum_b G_k[b] phi(eta^i z_lo^b .)` one more
//! `F_2`-linear map. The transcript, every message and the proof are those of the dense prover
//! (`super::first_round` and `super::fold_round`), which a test checks byte for byte.
//!
//! Only three kinds of pass read the committed words: the block lanes, a row of the stage's fold
//! matrix dotted with each block, and the folded table's dots. They are the [`StageCoeffs`] of
//! the prover state, so a state whose words live on a device runs them there and this module's
//! algebra, on tables of `2^(n-k)` entries, as it is.

use super::{
    BinExt, BinTranscript, GF2_64, OpeningCoins, PhiLut, RoundMessage, StreamingEq, block_message, dot, dot_gf64,
    fold_challenge, lane_evals_by, mul_add_slice, par, times_y_odd_ext, xor_messages,
};

/// The passes of the first stage over the committed coefficients `p` (`2^n` `GF(2^64)` words),
/// an index split `c = (h, b)` with `b` its low `k` bits. A prover state runs them where its
/// words are: the CPU on the slice, a GPU state in device memory.
pub trait StageCoeffs {
    /// `2^n`, the number of words.
    fn words(&self) -> usize;
    /// The block lanes `lanes[b][u] = sum_h bit_u(p(h, b)) hi(h)` for each `b < 2^k`, `hi` the
    /// weights of the `2^(n-k)` blocks.
    fn banks(&self, hi: &StreamingEq, k: usize) -> Vec<[BinExt; 64]>;
    /// `out[h] = sum_(from <= b < 2^k) row[b] p(h, b)` for each block `h` (`row.len() = 2^k`).
    fn block_dots(&self, row: &[BinExt], from: usize, k: usize) -> Vec<BinExt>;
}

impl StageCoeffs for [GF2_64] {
    fn words(&self) -> usize {
        self.len()
    }

    fn banks(&self, hi: &StreamingEq, k: usize) -> Vec<[BinExt; 64]> {
        lane_evals_by(self.len() >> k, 1 << k, |c| self[c].0, hi)
    }

    fn block_dots(&self, row: &[BinExt], from: usize, k: usize) -> Vec<BinExt> {
        let kk = 1usize << k;
        let h_len = self.len() >> k;
        dsig_field::traffic::stream(h_len * (kk - from) * core::mem::size_of::<GF2_64>(), h_len * core::mem::size_of::<BinExt>());
        par::fill_vec(h_len, BinExt::ZERO, 1 << 10, |off, part| {
            for (i, o) in part.iter_mut().enumerate() {
                let at = (off + i) * kk;
                *o = dot_gf64(&row[from..], &self[at + from..at + kk]);
            }
        })
    }
}

/// One claim's per-block lanes: `lanes[b][u] = sum_h bit_u(p(h, b)) z_hi^h`, the monomials
/// `lo[b] = z_lo^b` of the stage's variables and the streaming monomials of the rest.
pub struct ClaimBanks {
    lanes: Vec<[BinExt; 64]>,
    lo: Vec<BinExt>,
    hi: StreamingEq,
}

impl ClaimBanks {
    /// The banks of the claim at `z` (`z[..6]` the bit variables) on the coefficients `coeffs`, the
    /// stage binding `k` variables; one pass over the words.
    pub fn new<C: StageCoeffs + ?Sized>(coeffs: &C, z: &[BinExt], k: usize) -> Self {
        let hi = StreamingEq::new_monomial(&z[6 + k..]);
        let lanes = coeffs.banks(&hi, k);
        Self { lanes, lo: crate::poly::monomial_table(&z[6..6 + k]), hi }
    }

    /// The lanes the transcript absorbs: `s_u = sum_b z_lo^b lanes[b][u]`.
    pub fn lanes(&self) -> [BinExt; 64] {
        let mut s = [BinExt::ZERO; 64];
        for (l, &z) in self.lanes.iter().zip(&self.lo) {
            mul_add_slice(z, l, &mut s);
        }
        s
    }
}

/// `sum_u X^u phi(e lanes[u])`: the ring-switching contraction of `sum_u X^u (x) e lanes[u]`.
fn contract(lanes: &[BinExt; 64], e: BinExt, phi: &PhiLut) -> BinExt {
    let mut acc = BinExt::ZERO;
    for u in (0..64).rev() {
        acc = acc.mul_x() ^ phi.apply(e * lanes[u]);
    }
    acc
}

/// `a^T m c` for a `K x K` row-major `m`.
fn bilinear(a: &[BinExt], m: &[BinExt], c: &[BinExt]) -> BinExt {
    let kk = a.len();
    let mut acc = BinExt::ZERO;
    for (b, &ab) in a.iter().enumerate() {
        if ab != BinExt::ZERO {
            acc ^= ab * dot(&m[b * kk..(b + 1) * kk], c);
        }
    }
    acc
}

fn add(a: &[BinExt], b: &[BinExt]) -> Vec<BinExt> {
    a.iter().zip(b).map(|(&x, &y)| x ^ y).collect()
}

/// `a + s b`.
fn add_scaled(a: &[BinExt], s: BinExt, b: &[BinExt]) -> Vec<BinExt> {
    a.iter().zip(b).map(|(&x, &y)| x ^ s * y).collect()
}

/// The round after the stage, whose message is read off the folded tables.
pub enum After<'a> {
    Fold(&'a [GF2_64]),
    Tail,
    End,
}

/// What the stage leaves: the folded tables, the next round's message, the stage's coins and the
/// fold's running high coefficient.
pub struct Stage {
    pub p: Vec<BinExt>,
    pub w: Vec<BinExt>,
    pub msg: RoundMessage,
    pub coins: Vec<(BinExt, BinExt)>,
    pub high: BinExt,
}

/// Run the stage's `k = scales.len()` fold rounds (`scales[j]` the `times_y` scales of round `j`)
/// on the transcript, as the dense prover does, and fold the tables to `2^(n-k)` entries.
#[allow(clippy::too_many_arguments)]
pub fn run<C: StageCoeffs + ?Sized>(
    coeffs: &C,
    banks: &[ClaimBanks],
    eta_pows: &[BinExt],
    phi: &PhiLut,
    scales: &[Vec<GF2_64>],
    after: After<'_>,
    t: &mut BinTranscript,
    claim: &mut BinExt,
    sumcheck: &mut Vec<[BinExt; 2]>,
    fold_terms: &mut Vec<[BinExt; 2]>,
    coins: &mut OpeningCoins,
) -> Stage {
    let k = scales.len();
    let kk = 1usize << k;
    let h_len = coeffs.words() >> k;
    let n = coeffs.words().trailing_zeros() as usize;

    let mut trace = super::PhaseTrace::start();
    // Gamma[b][b'] = sum_h p(h, b) W(h, b').
    let gamma: Vec<BinExt> = par::map_range(kk * kk, 1, |bb| {
        let (b, b2) = (bb / kk, bb % kk);
        banks.iter().zip(eta_pows).fold(BinExt::ZERO, |acc, (cb, &ep)| acc ^ contract(&cb.lanes[b], ep * cb.lo[b2], phi))
    });

    let unit = |b: usize| -> Vec<BinExt> { (0..kk).map(|i| if i == b { BinExt::ONE } else { BinExt::ZERO }).collect() };
    let mut f: Vec<Vec<BinExt>> = (0..kk).map(unit).collect();
    let mut g: Vec<Vec<BinExt>> = (0..kk).map(unit).collect();
    let mut delta = vec![BinExt::ZERO; h_len];
    // sum_{j' < j} beta_j' Y_j', Y_j[b'] = sum_h tau_j(h) W(h, b').
    let mut y_cum = vec![BinExt::ZERO; kk];
    let mut high = BinExt::ZERO;
    let mut stage_coins = Vec::with_capacity(k);
    trace.lap(format_args!("first stage: Gamma of {} claims on {kk} positions", banks.len()));

    for (j, sc) in scales.iter().enumerate() {
        let m = kk >> j;
        let pairs = m / 2;
        // L_j(g): block g's last level-j entry, from the words its row reaches.
        let last = &f[m - 1];
        let from = last.iter().position(|&x| x != BinExt::ZERO).unwrap_or(kk);
        let l_tab = coeffs.block_dots(last, from, k);
        // tau_j(h): the block's first pair's low(Y p_o), from two other blocks' last entries.
        let lg_pairs = pairs.trailing_zeros() as usize;
        let tau = par::fill_vec(h_len, BinExt::ZERO, 1 << 10, |off, part| {
            for (i, o) in part.iter_mut().enumerate() {
                let h = off + i;
                if h == 0 {
                    continue;
                }
                let r = h.trailing_zeros() as usize;
                let s = l_tab[h - 1] ^ l_tab[h | ((1 << r) - 1)];
                let rr = lg_pairs + r;
                *o = if rr == 0 { s } else { s.mul_gf64(sc[rr]) };
            }
        });
        // Y_j[b'] from the lanes of tau's five limbs over z_hi.
        let tau_lanes: Vec<Vec<[BinExt; 64]>> =
            banks.iter().map(|cb| lane_evals_by(h_len, 5, |w| tau[w / 5].0[w % 5].0, &cb.hi)).collect();
        let y_j: Vec<BinExt> = par::map_range(kk, 1, |b2| {
            let mut acc = BinExt::ZERO;
            for ((cb, tl), &ep) in banks.iter().zip(&tau_lanes).zip(eta_pows) {
                let mut part = BinExt::ZERO;
                for l in (0..5).rev() {
                    part = part.mul_y() ^ contract(&tl[l], ep * cb.lo[b2], phi);
                }
                acc ^= part;
            }
            acc
        });

        // The message: local pairs through Gamma, each block's first pair through Y.
        let fe: Vec<&[BinExt]> = (0..pairs).map(|y| &f[2 * y][..]).collect();
        let fo: Vec<&[BinExt]> = (0..pairs).map(|y| &f[2 * y + 1][..]).collect();
        let ge: Vec<&[BinExt]> = (0..pairs).map(|y| &g[2 * y][..]).collect();
        let ws: Vec<Vec<BinExt>> = (0..pairs).map(|y| add(&g[2 * y], &g[2 * y + 1])).collect();
        let tloc: Vec<Vec<BinExt>> = (0..pairs)
            .map(|y| {
                if y == 0 {
                    return vec![BinExt::ZERO; kk];
                }
                let r = y.trailing_zeros() as usize;
                let s = add(&f[2 * (y - 1) + 1], &f[2 * (y | ((1 << r) - 1)) + 1]);
                if r == 0 { s } else { s.iter().map(|x| x.mul_gf64(sc[r])).collect() }
            })
            .collect();
        let parts: Vec<[BinExt; 4]> = par::map_range(pairs, 1, |y| {
            [
                bilinear(fe[y], &gamma, &ws[y]),
                bilinear(fo[y], &gamma, ge[y]),
                if y == 0 { BinExt::ZERO } else { bilinear(&tloc[y], &gamma, &ws[y]) },
                if y == 0 { BinExt::ZERO } else { bilinear(&tloc[y], &gamma, ge[y]) },
            ]
        });
        let mut terms = parts.iter().fold([BinExt::ZERO; 4], |a, p| [a[0] ^ p[0], a[1] ^ p[1], a[2] ^ p[2], a[3] ^ p[3]]);
        terms[0] ^= dot(&ws[0], &y_cum);
        terms[2] ^= dot(&ws[0], &y_j);
        terms[3] ^= dot(ge[0], &y_j);
        let (c, e) = ([terms[0], terms[1]], [terms[2], terms[3]]);

        sumcheck.push(c);
        fold_terms.push(e);
        let (alpha, beta) = fold_challenge(t, claim, c, e);
        stage_coins.push((alpha, beta));
        coins.folds.push((alpha, beta));
        high ^= beta * l_tab[h_len - 1].mul_gf64(sc[n - j - 1]);

        for (d, &tv) in delta.iter_mut().zip(&tau) {
            *d ^= beta * tv;
        }
        y_cum = add_scaled(&y_cum, beta, &y_j);
        f = (0..pairs).map(|y| add_scaled(&add_scaled(fe[y], alpha, fo[y]), beta, &tloc[y])).collect();
        g = (0..pairs).map(|y| add_scaled(&ws[y], alpha, ge[y])).collect();
        trace.lap(format_args!("first stage: round {j}"));
    }

    // The folded tables at 2^(n-k).
    let (fk, gk) = (&f[0], &g[0]);
    let mut p = coeffs.block_dots(fk, 0, k);
    for (x, &d) in p.iter_mut().zip(&delta) {
        *x ^= d;
    }
    dsig_field::traffic::stream(0, h_len * core::mem::size_of::<BinExt>());
    trace.lap(format_args!("first stage: folded coefficients"));
    let psis: Vec<PhiLut> = banks
        .iter()
        .zip(eta_pows)
        .map(|(cb, &ep)| {
            let images: [BinExt; 320] = core::array::from_fn(|v| {
                let mut basis = BinExt::ZERO;
                basis.0[v / 64] = GF2_64(1u64 << (v % 64));
                let img = gk.iter().zip(&cb.lo).fold(BinExt::ZERO, |acc, (&gb, &lo)| acc ^ gb * phi.apply(ep * lo * basis));
                img
            });
            PhiLut::new(&images)
        })
        .collect();
    let w = par::fill_vec(h_len, BinExt::ZERO, 1 << 10, |off, part| {
        let mut u = vec![BinExt::ZERO; part.len()];
        for (cb, psi) in banks.iter().zip(&psis) {
            for (i, x) in u.iter_mut().enumerate() {
                *x = cb.hi.eval_at(off + i);
            }
            psi.apply_xor_slice(&u, part);
        }
    });
    trace.lap(format_args!("first stage: folded weight"));
    let msg = match after {
        After::Fold(next) => table_message(&p, &w, Some(next)),
        After::Tail => table_message(&p, &w, None),
        After::End => ([BinExt::ZERO; 2], [BinExt::ZERO; 2]),
    };
    trace.lap(format_args!("first stage: next message"));
    Stage { p, w, msg, coins: stage_coins, high }
}

/// The message of a round on the tables `p`, `w`, with fold terms at `scales` when it folds.
fn table_message(p: &[BinExt], w: &[BinExt], scales: Option<&[GF2_64]>) -> RoundMessage {
    let len = (2 * super::FOLD_BLOCK).min(p.len());
    let zero: RoundMessage = ([BinExt::ZERO; 2], [BinExt::ZERO; 2]);
    par::fold_range(
        p.len() / len,
        1,
        || (zero, super::PairScratch::new(len / 2)),
        |(acc, mut s), blk| {
            let at = blk * len;
            let first_t = match scales {
                Some(sc) if at > 0 => times_y_odd_ext(p, at / 2, sc),
                _ => BinExt::ZERO,
            };
            let part = block_message(&p[at..at + len], &w[at..at + len], scales, first_t, &mut s);
            (xor_messages(acc, part), s)
        },
        |(a, s), (b, _)| (xor_messages(a, b), s),
    )
    .0
}

#[cfg(test)]
mod tests {
    use super::super::{NextRound, Subspaces, first_round, fold_round, powers_alpha, ring_sigma};
    use super::*;
    use dsig_field::rng::SplitMix64;

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
    }

    /// The stage run on block lanes against the dense prover's first round and fold rounds on the
    /// same transcript: every message, coin, folded table and the high coefficient agree, for
    /// stages over all, some and one of the variables, one to three claims, and words that are
    /// dense, sparse or zero.
    #[test]
    fn the_block_stage_is_the_dense_stage() {
        let mut rng = SplitMix64::new(0xF10C);
        // (word_vars, k, claims, after: 0 fold / 1 tail / 2 end, words: 0 dense / 1 sparse / 2 zero)
        let cases = [
            (5, 5, 1, 2, 0),
            (5, 5, 2, 1, 1),
            (8, 3, 2, 0, 0),
            (9, 4, 3, 0, 1),
            (10, 5, 2, 0, 0),
            (10, 5, 1, 1, 2),
            (11, 5, 2, 0, 1),
            (7, 1, 2, 0, 0),
            (12, 2, 1, 1, 0),
        ];
        for (case, &(n, k, n_claims, after, words)) in cases.iter().enumerate() {
            let coeffs: Vec<GF2_64> = (0..1usize << n)
                .map(|_| match words {
                    0 => GF2_64(rng.next_u64()),
                    1 if rng.next_u64() % 5 == 0 => GF2_64(rng.next_u64()),
                    _ => GF2_64::ZERO,
                })
                .collect();
            let zs: Vec<Vec<BinExt>> = (0..n_claims).map(|_| (0..6 + n).map(|_| rand_ext(&mut rng)).collect()).collect();
            let (eta, alpha) = (rand_ext(&mut rng), rand_ext(&mut rng));
            let pows = powers_alpha(alpha);
            let phi = PhiLut::new(&pows);
            let eta_pows: Vec<BinExt> = (0..n_claims).scan(BinExt::ONE, |e, _| {
                let out = *e;
                *e = *e * eta;
                Some(out)
            }).collect();
            let subs = Subspaces::on_coset(n + 1, n + 1, GF2_64(0x5A5A_0000_1234 + case as u64));
            let scales_at = |step: usize| subs.times_y_scales(step + 1, n - step - 1);

            let banks: Vec<ClaimBanks> = zs.iter().map(|z| ClaimBanks::new(&coeffs[..], z, k)).collect();
            let mut combined = [BinExt::ZERO; 64];
            for ((cb, z), &ep) in banks.iter().zip(&zs).zip(&eta_pows) {
                let dense = lane_evals_by(1 << n, 1, |c| coeffs[c].0, &StreamingEq::new_monomial(&z[6..]))[0];
                assert_eq!(cb.lanes(), dense, "case {case}: the block lanes sum to the lanes");
                for u in 0..64 {
                    combined[u] ^= ep * dense[u];
                }
            }
            let sigma = ring_sigma(&combined, &pows);
            let t0 = BinTranscript::new(b"first-stage-parity");
            let next_scales = if k < n { scales_at(k) } else { Vec::new() };

            // Dense.
            let (mut t1, mut claim1) = (t0.clone(), sigma);
            let monos: Vec<(StreamingEq, BinExt)> =
                zs.iter().zip(&eta_pows).map(|(z, &ep)| (StreamingEq::new_monomial(&z[6..]), ep)).collect();
            let (mut w1, mut msg1) = first_round(&coeffs, &monos, &phi, &scales_at(0), None);
            let (mut p1, mut high1): (Vec<BinExt>, BinExt) = (Vec::new(), BinExt::ZERO);
            let (mut sc1, mut ft1, mut coins1) = (Vec::new(), Vec::new(), Vec::new());
            for step in 0..k {
                let scales = scales_at(step);
                let (c, e) = msg1;
                sc1.push(c);
                ft1.push(e);
                let (a, b) = fold_challenge(&mut t1, &mut claim1, c, e);
                coins1.push((a, b));
                let top = if step == 0 { BinExt::from_gf64(coeffs[coeffs.len() - 1]) } else { p1[p1.len() - 1] };
                high1 ^= b * top.mul_gf64(scales[n - step - 1]);
                let ns = if step + 1 < k { scales_at(step + 1) } else { Vec::new() };
                let next = if step + 1 < k {
                    NextRound::Fold(&ns)
                } else {
                    match after {
                        0 => NextRound::Fold(&next_scales),
                        1 => NextRound::Tail,
                        _ => NextRound::End,
                    }
                };
                (p1, w1, msg1) = if step == 0 {
                    fold_round(&coeffs, &w1, a, Some((b, &scales)), next)
                } else {
                    fold_round(&p1, &w1, a, Some((b, &scales)), next)
                };
            }

            // Blocks.
            let (mut t2, mut claim2) = (t0.clone(), sigma);
            let stage_scales: Vec<Vec<GF2_64>> = (0..k).map(scales_at).collect();
            let after2 = match after {
                0 => After::Fold(&next_scales),
                1 => After::Tail,
                _ => After::End,
            };
            let (mut sc2, mut ft2) = (Vec::new(), Vec::new());
            let mut coins = OpeningCoins { eta, ring_alpha: alpha, folds: Vec::new(), queries: Vec::new() };
            let out = run(&coeffs[..], &banks, &eta_pows, &phi, &stage_scales, after2, &mut t2, &mut claim2, &mut sc2, &mut ft2, &mut coins);

            assert_eq!(sc1, sc2, "case {case}: sum-check messages");
            assert_eq!(ft1, ft2, "case {case}: fold terms");
            assert_eq!(coins1, coins.folds, "case {case}: coins");
            assert_eq!(coins1, out.coins, "case {case}: stage coins");
            assert_eq!(claim1, claim2, "case {case}: claim");
            assert_eq!(high1, out.high, "case {case}: high coefficient");
            assert_eq!(p1, out.p, "case {case}: folded coefficients");
            assert_eq!(w1, out.w, "case {case}: folded weight");
            assert_eq!(msg1, out.msg, "case {case}: next message");
        }
    }
}
