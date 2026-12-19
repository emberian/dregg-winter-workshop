//! Prototype, for measurement only: `64 x 64 -> 128` product rows argued the way Binary Jolt's
//! multi-level BitZ argues them (paper sections 2.4 and 6), inside this crate's fields. Not a
//! protocol of the crate: there is no receiver; the tests check that the honest prover's claims
//! are consistent and time each phase. The Lean model of the protocol is
//! `Dsig.Spine.IntMulBitzChain` (`chainV4_count'`).
//!
//! Two runs: [`run`] (2026-12-18) is the single level below with its partial sums SENT, at
//! `GF(2^320)`; [`run_levels`] (2026-12-19) is the multi-level protocol with the partial sums
//! committed (their 256-bit expansions as the next level's bits, the slots at and above the
//! field's bits with base `1`), at either field, its forests reduced by [`prove_batch`] or, slots
//! first, by `forest::prove_forests`. Measured on persvati's bench core, one thread, `2^16` rows:
//! [`run`] 11.5 us a row against the coprocessor's 13.1 then; [`run_levels`] with
//! [`prove_batch`] 4.96 (`GF(2^192)`, `k = 6`) and 8.64 (`GF(2^320)`, `k = 4`) against 5.83 and
//! 10.36, not counting the commitment of the partial sums, the parity claims or the linear stage.
//!
//! 1. **Products over `F_q`.** `q = 2^176 - 233` (prime). Every row's residual `a b - c` is below
//!    `2^128 < q` in magnitude, so a row holds over the integers exactly when it holds modulo `q`.
//!    A zero-check `sum_x eq(tau, x) (A_x B_x - C_x) = 0` over `F_q` (degree two per round after
//!    the `eq` factor, rounds sent as `h(0), h(2)`) ends at `rho` with the claims `A~(rho)`,
//!    `B~(rho)`, `C~(rho)`.
//! 2. **One linear claim on bits.** With fresh `lambda`, `lambda_A A~ + lambda_B B~ + lambda_C C~ =
//!    u` is `sum_(x, v, s) eq(rho, x) lambda_v 2^s bit(x, v, s) = u (mod q)` over the four words
//!    `v` of a row (`a`, `b`, `c_lo`, `c_hi` with `2^64` folded into its `lambda`).
//! 3. **Partial sums in the exponent, public bases only.** Rows `x = x_lo + 2^k j`: the weight of
//!    bit `(x_lo, v, s)` is `abar = lambda_v 2^s eq(rho_lo, x_lo) mod q` (canonical), the same for
//!    every column `j`. Column `j`'s partial sum `T_j = sum abar bit < 2^(8 + k) q < 2^320 - 1` is
//!    sent; the receiver would check `sum_j eq(rho_hi, j) T_j = u (mod q)`, and the product forest
//!    `prod_y sel(bit(y, j), g^(abar_y)) = g^(T_j)` (one tree per column, `256 2^k` leaves) is reduced
//!    from a random column point to its leaves with the crate's batched tree reduction.
//!
//! What it replaces in [`IntMulCo`]: the variable-base tree (hidden bases `g^(a 2^i)`), the
//! Frobenius step and the base trees. The forest here uses the same kernels as [`IntMulCo`]'s
//! linear tree ([`fixed_leaves`], [`build_tree`], [`prove_batch`]), so the measurement separates
//! the protocol's change from any kernel change.

use super::*;
use std::hint::black_box;
use std::time::Instant;

// ------------------------------------------------------------------------------------------------
// F_q, q = 2^176 - 233, Montgomery form with R = 2^192
// ------------------------------------------------------------------------------------------------

const Q: [u64; 3] = [0xffff_ffff_ffff_ff17, 0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff];
/// `-q^(-1) mod 2^64`.
const QINV: u64 = 0x63fb_9aeb_1fdc_d759;
/// `2^384 mod q`.
const R2: [u64; 3] = [0xd411_0000_0000, 0, 0];

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Fq([u64; 3]);

fn geq_q(t: &[u64; 3]) -> bool {
    for i in (0..3).rev() {
        if t[i] != Q[i] {
            return t[i] > Q[i];
        }
    }
    true
}

fn sub_q(t: &mut [u64; 3]) {
    let mut borrow = 0u64;
    for i in 0..3 {
        let (d, b1) = t[i].overflowing_sub(Q[i]);
        let (d, b2) = d.overflowing_sub(borrow);
        t[i] = d;
        borrow = u64::from(b1 || b2);
    }
}

impl Fq {
    const ZERO: Self = Self([0; 3]);

    #[inline(always)]
    fn mul(self, b: Self) -> Self {
        let (a, b) = (self.0, b.0);
        let mut t = [0u64; 5];
        for i in 0..3 {
            let mut c = 0u128;
            for j in 0..3 {
                let v = u128::from(t[j]) + u128::from(a[j]) * u128::from(b[i]) + c;
                t[j] = v as u64;
                c = v >> 64;
            }
            let v = u128::from(t[3]) + c;
            t[3] = v as u64;
            t[4] = (v >> 64) as u64;
            let m = t[0].wrapping_mul(QINV);
            let mut c = (u128::from(t[0]) + u128::from(m) * u128::from(Q[0])) >> 64;
            for j in 1..3 {
                let v = u128::from(t[j]) + u128::from(m) * u128::from(Q[j]) + c;
                t[j - 1] = v as u64;
                c = v >> 64;
            }
            let v = u128::from(t[3]) + c;
            t[2] = v as u64;
            t[3] = t[4] + (v >> 64) as u64;
            t[4] = 0;
        }
        let mut r = [t[0], t[1], t[2]];
        if t[3] != 0 || geq_q(&r) {
            sub_q(&mut r);
        }
        Self(r)
    }

    #[inline(always)]
    fn add(self, b: Self) -> Self {
        let mut r = [0u64; 3];
        let mut c = 0u64;
        for i in 0..3 {
            let (s, c1) = self.0[i].overflowing_add(b.0[i]);
            let (s, c2) = s.overflowing_add(c);
            r[i] = s;
            c = u64::from(c1 || c2);
        }
        if c != 0 || geq_q(&r) {
            sub_q(&mut r);
        }
        Self(r)
    }

    #[inline(always)]
    fn sub(self, b: Self) -> Self {
        let mut r = [0u64; 3];
        let mut borrow = 0u64;
        for i in 0..3 {
            let (d, b1) = self.0[i].overflowing_sub(b.0[i]);
            let (d, b2) = d.overflowing_sub(borrow);
            r[i] = d;
            borrow = u64::from(b1 || b2);
        }
        if borrow != 0 {
            let mut c = 0u64;
            for i in 0..3 {
                let (s, c1) = r[i].overflowing_add(Q[i]);
                let (s, c2) = s.overflowing_add(c);
                r[i] = s;
                c = u64::from(c1 || c2);
            }
        }
        Self(r)
    }

    /// The residue of the integer `v < 2^192`.
    fn from_canonical(v: [u64; 3]) -> Self {
        Self(v).mul(Self(R2))
    }

    fn from_u128(v: u128) -> Self {
        Self::from_canonical([v as u64, (v >> 64) as u64, 0])
    }

    fn one() -> Self {
        Self::from_u128(1)
    }

    /// The canonical integer in `[0, q)`.
    fn canonical(self) -> [u64; 3] {
        self.mul(Self([1, 0, 0])).0
    }

    fn pow(self, mut e: [u64; 3]) -> Self {
        let (mut acc, mut base) = (Self::one(), self);
        for _ in 0..192 {
            if e[0] & 1 == 1 {
                acc = acc.mul(base);
            }
            base = base.mul(base);
            e = [(e[0] >> 1) | (e[1] << 63), (e[1] >> 1) | (e[2] << 63), e[2] >> 1];
        }
        acc
    }

    fn inverse(self) -> Self {
        self.pow([Q[0] - 2, Q[1], Q[2]])
    }

    /// An element from a challenge of the transcript: its low 176 bits, reduced.
    fn from_challenge<E: ChallengeField>(c: E) -> Self {
        let w = c.words();
        let mut v = [w[0].0, w[1].0, w[2].0 & 0xffff_ffff_ffff];
        if geq_q(&v) {
            sub_q(&mut v);
        }
        Self::from_canonical(v)
    }

    /// As a field element of the transcript (the canonical integer's limbs).
    fn to_ext<E: ChallengeField>(self) -> E {
        let c = self.canonical();
        let mut w = vec![GF2_64(0); E::WORDS];
        for (o, v) in w.iter_mut().zip(c) {
            *o = GF2_64(v);
        }
        E::from_words(&w)
    }
}

/// `eq(point, i)` over `F_q` for every `i`, the low variable first.
fn fq_eq_table(point: &[Fq]) -> Vec<Fq> {
    let mut t = vec![Fq::ZERO; 1 << point.len()];
    t[0] = Fq::one();
    for (i, &r) in point.iter().enumerate() {
        let (lo, hi) = t[..2 << i].split_at_mut(1 << i);
        for (l, h) in lo.iter_mut().zip(hi.iter_mut()) {
            *h = l.mul(r);
            *l = l.sub(*h);
        }
    }
    t
}

// ------------------------------------------------------------------------------------------------
// The zero-check over F_q
// ------------------------------------------------------------------------------------------------

/// Rounds `[h(0), h(2)]` of `sum_x eq(tau, x) (A B - C)`, binding the low variable first; returns
/// the rounds, the point and `A~, B~, C~` at it.
fn zero_check<E: MulField>(mut a: Vec<Fq>, mut b: Vec<Fq>, mut c: Vec<Fq>, tau: &[Fq], tx: &mut Tx<'_, E>) -> (Vec<[Fq; 2]>, Vec<Fq>, [Fq; 3]) {
    let n = tau.len();
    let mut e = fq_eq_table(&tau[1..]);
    let mut rounds = Vec::with_capacity(n);
    let mut point = Vec::with_capacity(n);
    for j in 0..n {
        let pairs = a.len() / 2;
        let (mut h0, mut h2) = (Fq::ZERO, Fq::ZERO);
        for p in 0..pairs {
            let (a0, a1, b0, b1, c0, c1) = (a[2 * p], a[2 * p + 1], b[2 * p], b[2 * p + 1], c[2 * p], c[2 * p + 1]);
            let (a2, b2, c2) = (a1.add(a1).sub(a0), b1.add(b1).sub(b0), c1.add(c1).sub(c0));
            h0 = h0.add(e[p].mul(a0.mul(b0).sub(c0)));
            h2 = h2.add(e[p].mul(a2.mul(b2).sub(c2)));
        }
        tx.send(LABEL_TREES_ROUND, &[h0.to_ext(), h2.to_ext()]);
        let r = Fq::from_challenge(tx.draw_challenge());
        for v in [&mut a, &mut b, &mut c] {
            for p in 0..pairs {
                let (lo, hi) = (v[2 * p], v[2 * p + 1]);
                v[p] = lo.add(r.mul(hi.sub(lo)));
            }
            v.truncate(pairs);
        }
        if j + 1 < n {
            e = (0..pairs / 2).map(|p| e[2 * p].add(e[2 * p + 1])).collect();
        }
        rounds.push([h0, h2]);
        point.push(r);
    }
    (rounds, point, [a[0], b[0], c[0]])
}

/// The receiver's side of [`zero_check`]: the running claim from `0`, `h(1)` from the claim, `h`
/// at the challenge by Lagrange on `0, 1, 2`; the final claim must be `A B - C` at the point.
fn zero_check_holds(rounds: &[[Fq; 2]], tau: &[Fq], point: &[Fq], abc: [Fq; 3]) -> bool {
    let one = Fq::one();
    let two = one.add(one);
    let half = two.inverse();
    let mut claim = Fq::ZERO;
    for ((&[h0, h2], &t), &r) in rounds.iter().zip(tau).zip(point) {
        // claim = (1 - t) h0 + t h1.
        let h1 = claim.sub(one.sub(t).mul(h0)).mul(t.inverse());
        let (rm1, rm2) = (r.sub(one), r.sub(two));
        let l0 = rm1.mul(rm2).mul(half);
        let l1 = Fq::ZERO.sub(r.mul(rm2));
        let l2 = r.mul(rm1).mul(half);
        claim = h0.mul(l0).add(h1.mul(l1)).add(h2.mul(l2));
    }
    claim == abc[0].mul(abc[1]).sub(abc[2])
}

// ------------------------------------------------------------------------------------------------
// Bases and partial sums
// ------------------------------------------------------------------------------------------------

/// `g^e` for `e < 2^176` from the generator's byte tables.
fn g_pow<E: MulField>(tabs: &[[E; 256]], e: [u64; 3]) -> E {
    let mut acc = E::ONE;
    for (m, tab) in tabs.iter().enumerate() {
        let byte = (e[m / 8] >> (8 * (m % 8))) & 0xFF;
        if byte != 0 {
            acc *= tab[byte as usize];
        }
    }
    acc
}

/// `2 v mod q` for canonical `v`, and whether `q` was subtracted.
fn double_mod_q(v: [u64; 3]) -> ([u64; 3], bool) {
    let mut r = [v[0] << 1, (v[1] << 1) | (v[0] >> 63), (v[2] << 1) | (v[1] >> 63)];
    if geq_q(&r) {
        sub_q(&mut r);
        (r, true)
    } else {
        (r, false)
    }
}

/// The weights of one `(x_lo, v)` block: `abar_s = lambda e 2^s mod q` for `s < 64` (canonical)
/// and their bases `g^(abar_s)` by doubling: `g^(2 abar) = (g^abar)^2`, times `g^(-q)` when `q`
/// was subtracted.
fn block_bases<E: MulField>(tabs: &[[E; 256]], g_neg_q: E, w0: Fq) -> ([[u64; 3]; 64], [E; 64]) {
    let mut abar = [[0u64; 3]; 64];
    let mut base = [E::ONE; 64];
    abar[0] = w0.canonical();
    base[0] = g_pow(tabs, abar[0]);
    for s in 1..64 {
        let (v, wrapped) = double_mod_q(abar[s - 1]);
        abar[s] = v;
        let sq = base[s - 1].square();
        base[s] = if wrapped { sq * g_neg_q } else { sq };
    }
    (abar, base)
}

/// Adds the canonical `v` into the 256-bit `acc`.
#[inline(always)]
fn add_into(acc: &mut [u64; 4], v: &[u64; 3]) {
    let mut c = 0u64;
    for i in 0..3 {
        let (s, c1) = acc[i].overflowing_add(v[i]);
        let (s, c2) = s.overflowing_add(c);
        acc[i] = s;
        c = u64::from(c1 || c2);
    }
    acc[3] += c;
}

/// `g^T` for a 256-bit `T` (the receiver's computation of a column root).
fn g_pow_wide<E: MulField>(t: [u64; 4]) -> E {
    let g2 = E::g_pow2();
    let mut acc = E::ONE;
    for (s, &g) in g2.iter().enumerate().take(256) {
        if (t[s / 64] >> (s % 64)) & 1 == 1 {
            acc *= g;
        }
    }
    acc
}

// ------------------------------------------------------------------------------------------------
// The measurement
// ------------------------------------------------------------------------------------------------

struct Times {
    to_fq: f64,
    zero_check: f64,
    bases: f64,
    leaves_build: f64,
    forest_gkr: f64,
    column_evals: f64,
    partial_sums: f64,
    /// The forest's leaf layer, its first round: from the materialized leaves (what [`prove_batch`]
    /// does) and from masked sums of the `eq` weights under the bits (no leaf, no field product
    /// per pair).
    r0_materialized: f64,
    r0_masked: f64,
    /// The forest with no leaf stored ([`fixed_tree`]'s public trees): build and reduction.
    public_build: f64,
    public_gkr: f64,
}

/// The first round's `[sum w a0 b0, sum w a1 b1, sum w (a0 + a1)(b0 + b1)]` of the leaf layer of a
/// forest whose leaves are `1 + bit (B + 1)`, from the bits: slot `y` of block `y / 64` is bit
/// `y % 64` of `opnd[y / 64][x]` for row `x`, its base `bases[y]`; the halves pair slot `s` with
/// slot `s + slots / 2`; `point` is the layer's point (rows low, slots high), `w` its `eq` over all
/// but the first coordinate.
fn leaf_round0_masked(opnd: &[Vec<u64>], bases: &[BinExt], rows: usize, point: &[BinExt]) -> [BinExt; 3] {
    let rv = rows.trailing_zeros() as usize;
    let e_row = eq_table(&point[1..rv]);
    let e_slot = eq_table(&point[rv..]);
    let half = bases.len() / 2;
    let e_all = e_row.iter().fold(BinExt::ZERO, |acc, &e| acc ^ e);
    let mut out = [BinExt::ZERO; 3];
    for s in 0..half {
        let (sa, sb) = (s, s + half);
        let (wa, ba) = (&opnd[sa / 64], sa % 64);
        let (wb, bb) = (&opnd[sb / 64], sb % 64);
        let mut m = [BinExt::ZERO; 7];
        for (xp, &e) in e_row.iter().enumerate() {
            let a0 = (wa[2 * xp] >> ba) & 1;
            let a1 = (wa[2 * xp + 1] >> ba) & 1;
            let b0 = (wb[2 * xp] >> bb) & 1;
            let b1 = (wb[2 * xp + 1] >> bb) & 1;
            for (slot, bit) in m.iter_mut().zip([a0, b0, a0 & b0, a1, b1, a1 & b1, (a0 ^ a1) & (b0 ^ b1)]) {
                *slot ^= masked(0u64.wrapping_sub(bit), e);
            }
        }
        let (pa, pb) = (bases[sa] ^ BinExt::ONE, bases[sb] ^ BinExt::ONE);
        let pab = pa * pb;
        let t0 = e_all ^ (pa * m[0]) ^ (pb * m[1]) ^ (pab * m[2]);
        let t1 = e_all ^ (pa * m[3]) ^ (pb * m[4]) ^ (pab * m[5]);
        let t2 = pab * m[6];
        let es = e_slot[s];
        out[0] ^= es * t0;
        out[1] ^= es * t1;
        out[2] ^= es * t2;
    }
    out
}

/// One honest run over `2^n` random rows with `k` row bits in the forest's rows; returns the phase
/// times (ms) after checking every claim the receiver would check except the final bit claim's
/// opening.
fn run(n: usize, k: usize, seed: u8) -> Times {
    let rows = 1usize << n;
    let cols = 1usize << (n - k);
    let mut rng = XofRng::from_seed([seed; 32]);
    // Word `4 x + v`: a, b, c_lo, c_hi of row x.
    let mut words = vec![0u64; 4 * rows];
    for x in 0..rows {
        let (a, b) = (rng.next_u64(), rng.next_u64());
        let c = u128::from(a) * u128::from(b);
        words[4 * x..4 * x + 4].copy_from_slice(&[a, b, c as u64, (c >> 64) as u64]);
    }
    let mut t = BinTranscript::new(b"bitz-proto");
    let mut tx: Tx<'_, BinExt> = Tx::plain(&mut t);

    let t0 = Instant::now();
    let fa: Vec<Fq> = (0..rows).map(|x| Fq::from_u128(u128::from(words[4 * x]))).collect();
    let fb: Vec<Fq> = (0..rows).map(|x| Fq::from_u128(u128::from(words[4 * x + 1]))).collect();
    let fc: Vec<Fq> = (0..rows).map(|x| Fq::from_u128(u128::from(words[4 * x + 2]) | (u128::from(words[4 * x + 3]) << 64))).collect();
    let to_fq = t0.elapsed().as_secs_f64() * 1e3;

    // 1. Zero-check.
    let t0 = Instant::now();
    let tau: Vec<Fq> = (0..n).map(|_| Fq::from_challenge(tx.draw_challenge())).collect();
    let (rounds, rho, abc) = zero_check(fa, fb, fc, &tau, &mut tx);
    tx.send(LABEL_ROOT, &[abc[0].to_ext(), abc[1].to_ext(), abc[2].to_ext()]);
    let zero_check_ms = t0.elapsed().as_secs_f64() * 1e3;
    assert!(zero_check_holds(&rounds, &tau, &rho, abc), "the zero-check's rounds");

    // 2. The linear claim: lambda_A A~ + lambda_B B~ + lambda_C C~ = u.
    let lam: Vec<Fq> = (0..3).map(|_| Fq::from_challenge(tx.draw_challenge())).collect();
    let two64 = Fq::from_u128(1u128 << 64);
    let lam_v = [lam[0], lam[1], lam[2], lam[2].mul(two64)];
    let u = lam[0].mul(abc[0]).add(lam[1].mul(abc[1])).add(lam[2].mul(abc[2]));

    // 3. Weights and bases of the forest's rows `(x_lo, v, s)`, slot `s + 64 v + 256 x_lo`.
    let t0 = Instant::now();
    let tabs = byte_tables(<BinExt as ChallengeField>::GENERATOR, 176);
    let g_q = g_pow(&tabs, Q);
    let g_neg_q = g_q.inverse();
    let eq_lo = fq_eq_table(&rho[..k]);
    let blocks: Vec<([[u64; 3]; 64], [BinExt; 64])> =
        (0..(4usize << k)).map(|blk| block_bases(&tabs, g_neg_q, lam_v[blk % 4].mul(eq_lo[blk / 4]))).collect();
    let bases_ms = t0.elapsed().as_secs_f64() * 1e3;

    // The operands by block: `opnd[4 x_lo + v][j]` is word `4 (2^k j + x_lo) + v`.
    let opnd: Vec<Vec<u64>> = (0..(4usize << k)).map(|blk| (0..cols).map(|j| words[4 * ((j << k) + blk / 4) + blk % 4]).collect()).collect();

    // 4. Partial sums `T_j`, checked against `u`.
    let t0 = Instant::now();
    let partial: Vec<[u64; 4]> = (0..cols)
        .map(|j| {
            let mut acc = [0u64; 4];
            for (blk, (abar, _)) in blocks.iter().enumerate() {
                let mut w = opnd[blk][j];
                while w != 0 {
                    add_into(&mut acc, &abar[w.trailing_zeros() as usize]);
                    w &= w - 1;
                }
            }
            acc
        })
        .collect();
    let partial_ms = t0.elapsed().as_secs_f64() * 1e3;
    let eq_hi = fq_eq_table(&rho[k..]);
    let reduce = |t: &[u64; 4]| {
        // t mod q, t < 2^256: t = lo + 2^192 hi, 2^192 = 2^16 * 233 mod q.
        // `from_canonical` takes any value below `2^192`: its product with `R2` stays below `q 2^192`.
        let lo = Fq::from_canonical([t[0], t[1], t[2]]);
        lo.add(Fq::from_u128(u128::from(t[3])).mul(Fq::from_u128(233u128 << 16)))
    };
    let lhs = partial.iter().zip(&eq_hi).fold(Fq::ZERO, |acc, (t, &e)| acc.add(e.mul(reduce(t))));
    assert_eq!(lhs, u, "sum_j eq(rho_hi, j) T_j = u (mod q)");

    // 5. The forest: one tree per column over `256 2^k` slots.
    let t0 = Instant::now();
    let mut spare = Spare::default();
    let fixed: Vec<FixedCol<'_, BinExt>> = blocks
        .iter()
        .enumerate()
        .flat_map(|(blk, (_, base))| {
            let w = &opnd[blk];
            (0..64).map(move |s| FixedCol { word: w, bit: s, constant: base[s] })
        })
        .collect();
    let depth = 8 + k;
    let (mut levels, root) = build_tree(fixed_leaves(cols, &fixed, &mut spare), depth, cols, &mut spare);
    let leaves_build_ms = t0.elapsed().as_secs_f64() * 1e3;

    // The leaf layer's first round both ways, at a point of its length.
    let layer_point = tx.draw_challenges((n - k) + depth - 1);
    let all_bases: Vec<BinExt> = blocks.iter().flat_map(|(_, b)| b.iter().copied()).collect();
    let t0 = Instant::now();
    let half = levels[0].len() / 2;
    let w0 = eq_table(&layer_point[1..]);
    let r0_mat = round_terms(&w0, &levels[0][..half], &levels[0][half..], true);
    let r0_materialized = t0.elapsed().as_secs_f64() * 1e3;
    let t0 = Instant::now();
    let r0_msk = leaf_round0_masked(&opnd, &all_bases, cols, &layer_point);
    let r0_masked = t0.elapsed().as_secs_f64() * 1e3;
    assert_eq!(r0_mat, r0_msk, "the leaf layer's first round from masked sums");
    for (j, t) in partial.iter().enumerate().take(4) {
        assert_eq!(root[j], g_pow_wide::<BinExt>(*t), "column {j}'s root is g^(T_j)");
    }

    // The forest's reduction on a transcript of its own, so that the run with public leaves below
    // can be compared with it message by message.
    let t0 = Instant::now();
    let mut tf = BinTranscript::new(b"bitz-proto-forest");
    let mut ftx = Tx::plain(&mut tf);
    let kappa = ftx.draw_challenges(n - k);
    let y0 = dot(&eq_table(&kappa), &root);
    let sent = ftx.send(LABEL_ROOT, &[y0]);
    levels.push(root.clone());
    let mut trees = vec![levels];
    let (proof_stored, leaves) = prove_batch(&mut trees, &[None], kappa, &sent, LABEL_TREES_ROUND, LABEL_TREES_CHILDREN, &mut ftx);
    let forest_gkr_ms = t0.elapsed().as_secs_f64() * 1e3;
    drop(trees);

    // The same forest with no leaf stored: level 1 from four values a column, the leaf layer's
    // first round from masked sums, its first fold from four values a column.
    let t0 = Instant::now();
    let (mut plevels, proot, public) = fixed_tree(&fixed, depth, cols, &mut spare);
    let public_build = t0.elapsed().as_secs_f64() * 1e3;
    assert!(public && proot == root, "the public forest's roots");
    let t0 = Instant::now();
    let mut tf2 = BinTranscript::new(b"bitz-proto-forest");
    let mut ftx2 = Tx::plain(&mut tf2);
    let kappa2 = ftx2.draw_challenges(n - k);
    let sent2 = ftx2.send(LABEL_ROOT, &[y0]);
    plevels.push(proot);
    let mut ptrees = vec![plevels];
    let (proof_public, pleaves) =
        prove_batch(&mut ptrees, &[Some(fixed.as_slice())], kappa2, &sent2, LABEL_TREES_ROUND, LABEL_TREES_CHILDREN, &mut ftx2);
    let public_gkr = t0.elapsed().as_secs_f64() * 1e3;
    assert_eq!(proof_public, proof_stored, "the public forest's messages");
    assert!(pleaves[0].point == leaves[0].point && pleaves[0].columns == leaves[0].columns, "the public forest's leaf claim");

    // 6. The leaf columns are linear in the bits: `column(y) = 1 + (B_y + 1) bitEval(y)`.
    let t0 = Instant::now();
    let eq_k = eq_table(&leaves[0].point[..n - k]);
    let evals: Vec<Vec<BinExt>> = opnd.iter().map(|w| column_evals(std::slice::from_ref(w), &eq_k, cols)).collect();
    let column_evals_ms = t0.elapsed().as_secs_f64() * 1e3;
    for (blk, (_, base)) in blocks.iter().enumerate().step_by(97) {
        for s in [0usize, 31, 63] {
            let y = 64 * blk + s;
            assert_eq!(leaves[0].columns[y], BinExt::ONE ^ ((base[s] ^ BinExt::ONE) * evals[blk][s]), "leaf column {y}");
        }
    }
    Times {
        to_fq,
        zero_check: zero_check_ms,
        bases: bases_ms,
        leaves_build: leaves_build_ms,
        forest_gkr: forest_gkr_ms,
        column_evals: column_evals_ms,
        partial_sums: partial_ms,
        r0_materialized,
        r0_masked,
        public_build,
        public_gkr,
    }
}

// ------------------------------------------------------------------------------------------------
// Multi-level partial sums, committed (Binary Jolt 6.4; Lean `Dsig.Spine.IntMulBitzLevels`)
// ------------------------------------------------------------------------------------------------

/// Phase times (ms) of one multi-level run, and its shape.
#[derive(Default)]
struct LevelTimes {
    zero_check: f64,
    bases: f64,
    partial_sums: f64,
    forest_build: f64,
    forest_gkr: f64,
    column_evals: f64,
    /// Bits committed in the auxiliary table (every nonterminal level's expansions).
    aux_bits: usize,
    /// Columns per level, the terminal last.
    columns: Vec<usize>,
}

/// One level's two forests over `cols` columns, both public: the left forest (`fixed` leaves,
/// `left_depth` slot variables) and the right forest over the 256-bit expansions `limbs[m][j]` of
/// the partial sums, bases `g^(2^h)` (`1` at and above the field's bits, where the weights are
/// zero). Builds both, reduces them together from one column point, evaluates the leaf columns,
/// and checks that the roots agree column by column (`g^(A_j) = g^(B_j)`).
fn level_forests<E: MulField>(
    fixed: &[FixedCol<'_, E>],
    left_words: &[Vec<u64>],
    left_depth: usize,
    limbs: &[Vec<u64>],
    cols: usize,
    spare: &mut Spare<E>,
    tx: &mut Tx<'_, E>,
    t: &mut LevelTimes,
    slot_first: bool,
) {
    let g2 = E::g_pow2();
    let right: Vec<FixedCol<'_, E>> = (0..256)
        .map(|h| FixedCol { word: &limbs[h / 64], bit: h % 64, constant: if h < E::BITS { g2[h] } else { E::ONE } })
        .collect();
    let cv = cols.trailing_zeros() as usize;
    if slot_first {
        // The forest reduction that binds the slots first (`forest`).
        let lf = forest::Forest { words: left_words.iter().map(Vec::as_slice).collect(), bases: fixed.iter().map(|c| c.constant).collect() };
        let rf = forest::Forest { words: limbs.iter().map(Vec::as_slice).collect(), bases: right.iter().map(|c| c.constant).collect() };
        let t0 = Instant::now();
        let built = [forest::build_forest(&lf, cv), forest::build_forest(&rf, cv)];
        t.forest_build += t0.elapsed().as_secs_f64() * 1e3;
        assert_eq!(built[0].roots(), built[1].roots(), "every column's partial sum is its committed expansion");
        let t0 = Instant::now();
        let kappa = tx.draw_challenges(cv);
        let y = E::dot(&eq_table(&kappa), built[0].roots());
        let sent = tx.send(LABEL_ROOT, &[y, y]);
        let (_, leaves) = forest::prove_forests(&[lf, rf], &built, kappa, &sent, LABEL_TREES_ROUND, LABEL_TREES_CHILDREN, tx);
        t.forest_gkr += t0.elapsed().as_secs_f64() * 1e3;
        let t0 = Instant::now();
        black_box(column_evals(left_words, &eq_table(&leaves[0].0[left_depth..]), cols));
        black_box(column_evals(limbs, &eq_table(&leaves[1].0[8..]), cols));
        t.column_evals += t0.elapsed().as_secs_f64() * 1e3;
        return;
    }
    let t0 = Instant::now();
    let (mut ll, lroot, lpub) = fixed_tree(fixed, left_depth, cols, spare);
    let (mut rl, rroot, rpub) = fixed_tree(&right, 8, cols, spare);
    t.forest_build += t0.elapsed().as_secs_f64() * 1e3;
    assert_eq!(lroot, rroot, "every column's partial sum is its committed expansion");
    let t0 = Instant::now();
    let kappa = tx.draw_challenges(cols.trailing_zeros() as usize);
    let ek = eq_table(&kappa);
    let y = E::dot(&ek, &lroot);
    let sent = tx.send(LABEL_ROOT, &[y, y]);
    ll.push(lroot);
    rl.push(rroot);
    let mut trees = vec![ll, rl];
    let public = [lpub.then_some(fixed), rpub.then_some(right.as_slice())];
    let (_, leaves) = prove_batch(&mut trees, &public, kappa, &sent, LABEL_TREES_ROUND, LABEL_TREES_CHILDREN, tx);
    t.forest_gkr += t0.elapsed().as_secs_f64() * 1e3;
    drop(trees);
    // The leaf claims are linear in the bits: one evaluation of every operand word at the leaf
    // point's column part.
    let t0 = Instant::now();
    black_box(column_evals(left_words, &eq_table(&leaves[0].point[..cv]), cols));
    black_box(column_evals(limbs, &eq_table(&leaves[1].point[..cv]), cols));
    t.column_evals += t0.elapsed().as_secs_f64() * 1e3;
}

/// The residue of a 256-bit integer.
fn reduce256(t: &[u64; 4]) -> Fq {
    let lo = Fq::from_canonical([t[0], t[1], t[2]]);
    lo.add(Fq::from_u128(u128::from(t[3])).mul(Fq::from_u128(233u128 << 16)))
}

/// One honest run of multi-level BitZ on `2^n` random WORD rows at the field `E`: the zero-check
/// over `F_q`, level 0 with `k` row bits a column (`256 2^k` leaves a tree, `2^(n - k)` columns),
/// then levels whose rows are the committed 256-bit expansions of `2^s` consecutive columns
/// (`s <= 4`), down to at most 16 terminal columns, whose sums are checked against `u`. Every
/// level's weighted sum is checked against `u` and every column's two roots against each other.
fn run_levels<E: MulField>(n: usize, k: usize, seed: u8, slot_first: bool) -> LevelTimes {
    let rows = 1usize << n;
    let cols0 = 1usize << (n - k);
    let mut rng = XofRng::from_seed([seed; 32]);
    let mut words = vec![0u64; 4 * rows];
    for x in 0..rows {
        let (a, b) = (rng.next_u64(), rng.next_u64());
        let c = u128::from(a) * u128::from(b);
        words[4 * x..4 * x + 4].copy_from_slice(&[a, b, c as u64, (c >> 64) as u64]);
    }
    let mut t = BinTranscript::new(b"bitz-levels");
    let mut tx: Tx<'_, E> = Tx::plain(&mut t);
    let mut times = LevelTimes::default();

    let t0 = Instant::now();
    let fa: Vec<Fq> = (0..rows).map(|x| Fq::from_u128(u128::from(words[4 * x]))).collect();
    let fb: Vec<Fq> = (0..rows).map(|x| Fq::from_u128(u128::from(words[4 * x + 1]))).collect();
    let fc: Vec<Fq> = (0..rows).map(|x| Fq::from_u128(u128::from(words[4 * x + 2]) | (u128::from(words[4 * x + 3]) << 64))).collect();
    let tau: Vec<Fq> = (0..n).map(|_| Fq::from_challenge(tx.draw_challenge())).collect();
    let (rounds, rho, abc) = zero_check(fa, fb, fc, &tau, &mut tx);
    tx.send(LABEL_ROOT, &[abc[0].to_ext::<E>(), abc[1].to_ext::<E>(), abc[2].to_ext::<E>()]);
    assert!(zero_check_holds(&rounds, &tau, &rho, abc), "the zero-check's rounds");
    let lam: Vec<Fq> = (0..3).map(|_| Fq::from_challenge(tx.draw_challenge())).collect();
    let lam_v = [lam[0], lam[1], lam[2], lam[2].mul(Fq::from_u128(1u128 << 64))];
    let u = lam[0].mul(abc[0]).add(lam[1].mul(abc[1])).add(lam[2].mul(abc[2]));
    times.zero_check = t0.elapsed().as_secs_f64() * 1e3;

    // Level 0: slot `s + 64 (4 x_lo + v)`, column `x_hi`.
    let t0 = Instant::now();
    let tabs = byte_tables(E::GENERATOR, 176);
    let g_neg_q = g_pow(&tabs, Q).inverse();
    let eq_lo = fq_eq_table(&rho[..k]);
    let blocks: Vec<([[u64; 3]; 64], [E; 64])> =
        (0..(4usize << k)).map(|blk| block_bases(&tabs, g_neg_q, lam_v[blk % 4].mul(eq_lo[blk / 4]))).collect();
    times.bases += t0.elapsed().as_secs_f64() * 1e3;
    let opnd: Vec<Vec<u64>> = (0..(4usize << k)).map(|blk| (0..cols0).map(|j| words[4 * ((j << k) + blk / 4) + blk % 4]).collect()).collect();
    let t0 = Instant::now();
    let mut sums: Vec<[u64; 4]> = (0..cols0)
        .map(|j| {
            let mut acc = [0u64; 4];
            for (blk, (abar, _)) in blocks.iter().enumerate() {
                let mut w = opnd[blk][j];
                while w != 0 {
                    add_into(&mut acc, &abar[w.trailing_zeros() as usize]);
                    w &= w - 1;
                }
            }
            acc
        })
        .collect();
    times.partial_sums += t0.elapsed().as_secs_f64() * 1e3;
    let mut cpt: Vec<Fq> = rho[k..].to_vec();
    let check = |sums: &[[u64; 4]], cpt: &[Fq]| {
        let e = fq_eq_table(cpt);
        let lhs = sums.iter().zip(&e).fold(Fq::ZERO, |acc, (t, &c)| acc.add(c.mul(reduce256(t))));
        assert_eq!(lhs, u, "the level's weighted sum is u (mod q)");
    };
    check(&sums, &cpt);
    let mut spare = Spare::default();
    let fixed: Vec<FixedCol<'_, E>> = blocks
        .iter()
        .enumerate()
        .flat_map(|(blk, (_, base))| {
            let w = &opnd[blk];
            (0..64).map(move |s| FixedCol { word: w, bit: s, constant: base[s] })
        })
        .collect();
    let mut cols = cols0;
    times.columns.push(cols);
    let limbs = |sums: &[[u64; 4]]| -> Vec<Vec<u64>> { (0..4).map(|m| sums.iter().map(|t| t[m]).collect()).collect() };
    let lim0 = limbs(&sums);
    level_forests(&fixed, &opnd, 8 + k, &lim0, cols, &mut spare, &mut tx, &mut times, slot_first);
    drop(fixed);

    // Levels 1..: rows `h + 256 t` (bit `h` of the expansion of column `2^s j' + t`), columns `j'`.
    let mut prev_limbs = lim0;
    while cols > 16 {
        times.aux_bits += 256 * cols;
        let s = 4usize.min(cols.trailing_zeros() as usize);
        let next = cols >> s;
        let t0 = Instant::now();
        let eq_t = fq_eq_table(&cpt[..s]);
        let two64 = Fq::from_u128(1u128 << 64);
        // Block `4 t + m`: bits `64 m ..` of the expansion of column `2^s j' + t`, weight `2^h eq_t[t]`
        // (zero at and above the field's bits).
        let blocks: Vec<([[u64; 3]; 64], [E; 64])> = (0..(4usize << s))
            .map(|blk| {
                let (tt, m) = (blk / 4, blk % 4);
                if 64 * m >= E::BITS {
                    ([[0u64; 3]; 64], [E::ONE; 64])
                } else {
                    let mut w0 = eq_t[tt];
                    for _ in 0..m {
                        w0 = w0.mul(two64);
                    }
                    block_bases(&tabs, g_neg_q, w0)
                }
            })
            .collect();
        times.bases += t0.elapsed().as_secs_f64() * 1e3;
        let opnd: Vec<Vec<u64>> =
            (0..(4usize << s)).map(|blk| (0..next).map(|j| prev_limbs[blk % 4][(j << s) + blk / 4]).collect()).collect();
        let t0 = Instant::now();
        sums = (0..next)
            .map(|j| {
                let mut acc = [0u64; 4];
                for (blk, (abar, _)) in blocks.iter().enumerate() {
                    let mut w = opnd[blk][j];
                    while w != 0 {
                        add_into(&mut acc, &abar[w.trailing_zeros() as usize]);
                        w &= w - 1;
                    }
                }
                acc
            })
            .collect();
        times.partial_sums += t0.elapsed().as_secs_f64() * 1e3;
        cpt = cpt[s..].to_vec();
        check(&sums, &cpt);
        let fixed: Vec<FixedCol<'_, E>> = blocks
            .iter()
            .enumerate()
            .flat_map(|(blk, (_, base))| {
                let w = &opnd[blk];
                (0..64).map(move |b| FixedCol { word: w, bit: b, constant: base[b] })
            })
            .collect();
        cols = next;
        times.columns.push(cols);
        let lim = limbs(&sums);
        if cols > 1 {
            level_forests(&fixed, &opnd, 8 + s, &lim, cols, &mut spare, &mut tx, &mut times, slot_first);
        }
        drop(fixed);
        prev_limbs = lim;
    }
    times
}

#[test]
fn bitz_levels_claims_hold() {
    for slot_first in [false, true] {
        let t = run_levels::<BinExt192>(10, 2, 4, slot_first);
        assert!(t.columns.len() >= 2);
        let t = run_levels::<BinExt>(10, 4, 5, slot_first);
        assert!(t.columns.len() >= 2);
    }
}

/// `DSIG_THREADS=1 <lib test binary> bitz_levels_prices --ignored --nocapture`: per-row phase times
/// of multi-level BitZ at both fields, `2^16` rows, level-0 trees of `256 2^k` leaves.
#[test]
#[ignore = "measurement: run on the bench core with --ignored --nocapture"]
fn bitz_levels_prices() {
    let n = 16usize;
    let per = |ms: f64| ms * 1e3 / (1u64 << n) as f64;
    fn line<E: MulField>(n: usize, k: usize, slot_first: bool, per: &dyn Fn(f64) -> f64) {
        let _ = run_levels::<E>(n, k, 6, slot_first);
        let t = run_levels::<E>(n, k, 6, slot_first);
        let total = t.zero_check + t.bases + t.partial_sums + t.forest_build + t.forest_gkr + t.column_evals;
        println!(
            "bitz levels GF(2^{}) 2^{n} rows k={k} {}: us/row zero_check {:.3} bases {:.3} partial_sums {:.3} forest_build {:.3} forest_gkr {:.3} column_evals {:.3} total {:.3} | aux bits/row {:.2} | columns {:?} | threads {}",
            E::BITS,
            if slot_first { "slots first" } else { "columns first" },
            per(t.zero_check),
            per(t.bases),
            per(t.partial_sums),
            per(t.forest_build),
            per(t.forest_gkr),
            per(t.column_evals),
            per(total),
            t.aux_bits as f64 / (1u64 << n) as f64,
            t.columns,
            par::threads()
        );
    }
    for k in [2usize, 4, 6, 8] {
        line::<BinExt192>(n, k, false, &per);
        line::<BinExt192>(n, k, true, &per);
    }
    for k in [4usize, 6] {
        line::<BinExt>(n, k, false, &per);
        line::<BinExt>(n, k, true, &per);
    }
}

#[test]
fn bitz_prototype_claims_hold() {
    let _ = run(8, 2, 1);
}

/// `DSIG_THREADS=1 <lib test binary> bitz_prototype_prices --ignored --nocapture`: per-row phase
/// times of the prototype at `2^12`, `2^14` and `2^16` rows.
#[test]
#[ignore = "measurement: run on a quiet machine with --ignored --nocapture"]
fn bitz_prototype_prices() {
    for (n, k) in [(12usize, 4usize), (14, 6), (16, 8)] {
        let t = run(n, k, 2);
        let per = |ms: f64| ms * 1e3 / (1u64 << n) as f64;
        let total = t.to_fq + t.zero_check + t.bases + t.leaves_build + t.forest_gkr + t.column_evals + t.partial_sums;
        println!(
            "bitz prototype 2^{n} rows k={k} ({} columns): us/row to_fq {:.3} zero_check {:.3} bases {:.3} leaves+build {:.3} forest_gkr {:.3} column_evals {:.3} partial_sums {:.3} total {:.3} | leaf layer round 0: materialized {:.3} masked {:.3} | public leaves: build {:.3} gkr {:.3} | threads {}",
            1usize << (n - k),
            per(t.to_fq),
            per(t.zero_check),
            per(t.bases),
            per(t.leaves_build),
            per(t.forest_gkr),
            per(t.column_evals),
            per(t.partial_sums),
            per(total),
            per(t.r0_materialized),
            per(t.r0_masked),
            per(t.public_build),
            per(t.public_gkr),
            par::threads()
        );
    }
}
