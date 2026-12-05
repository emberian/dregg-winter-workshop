//! Semi-honest honest-majority three-party computation over the replicated shares of [`crate::rss`]: products and
//! inner products, and FSS gates (equality by a DPF, comparisons and interval tests by a DCF) whose keys are dealt
//! by the third custodian.
//!
//! ## Products
//! For replicated `x`, `y`, party `j` computes `x_a y_a + x_a y_b + x_b y_a` (its three of the nine cross terms
//! `X_i Y_k`, so the three parties cover all of them), a 3-out-of-3 additive share of `x y`, and the batch is
//! reshared to replicated form in one round ([`Round`]). An inner product `sum_k x_k y_k` costs one reshared word,
//! the same as one product. Any degree-2 polynomial of replicated values costs one round.
//!
//! ## FSS gates
//! A gate takes a replicated `x` and has a dealing custodian `D`, chosen per gate by a rotating counter
//! ([`Gates::dealer_of`]); the evaluators are `E0 = D + 1` and `E1 = D + 2`. With `D`'s pairwise PRF stream with
//! `E_b` (fresh tag per batch) both `D` and `E_b` draw `r_b` and the root seeds of `E_b`'s keys, so the mask is
//! `r = r_0 + r_1`, uniform in `Z_{2^64}`, and no party but `D` knows it. In one round:
//! - `D` generates the keys (it knows both halves) and sends the correction words to `E0` and `E1`;
//! - `E0` sends `E1` the word `X_{D+2} + r_0` and `E1` sends `E0` the word `X_{D+1} + r_1`; both add `X_D` (which
//!   they both hold) and learn `p = x + r`. Each message is masked by an `r_b` the receiver does not know, and `D`
//!   receives nothing, so `D`'s view is its own randomness and `E_b`'s view is its PRF half, `D`'s correction words
//!   and the uniform `p`.
//!
//! The evaluators evaluate their keys at public points derived from `p`; their outputs (plus `D`'s, for outputs that
//! subtract a function of `r`) are a 3-out-of-3 additive sharing and are reshared in the next [`Round`], so a gate
//! costs two rounds and the reshare round can carry other products.
//!
//! Parts of one gate (all on the same opened `p`):
//! - [`Part::Eq`] `{bits}`: `[x = 0 mod 2^bits]`, a DPF ([`crate::dpf`], payload `1`) with point `r mod 2^bits`
//!   evaluated at `p mod 2^bits`. For `x, y < 2^m`, `[x = y]` is `Eq{m}` on `x - y`.
//! - [`Part::Dcf`] `{bits, outs}`: a DCF ([`Dcf`]) `g(z) = [z < r mod 2^bits]` on `M = 2^bits` points. With
//!   `x' = x mod M = (p - r) mod M`, for public `0 <= c <= M`:
//!   `[x' < c] = g((p - c) mod M) - g(p mod M) + [p mod M < c]` (the window `(p - c, p]` of `r` either lies inside
//!   `[0, M)`, or, when `p mod M < c`, wraps past `0`; [`lt_public_formula`] states it and its unit test checks it
//!   on every `(r, p, c)` of a small ring). Outputs: [`Out::In`]`(lo, hi)` `= [lo <= x' < hi]`; [`Out::Shr`]
//!   `= floor(x / M)` (exact modulo `2^(64 - bits)`: `p >> bits - r >> bits - g(p mod M)`, `D` holds the middle
//!   term); [`Out::Mod`] `= x mod M` (`p mod M - r mod M + M g(p mod M)`).
//!   `[x < y]` for `x, y < 2^m` is `In(2^m, 2^(m+1))` on `x - y` with `bits = m + 1` (the sign bit of the
//!   difference in `m + 1` bits; [`Spec::lt`]).
//!
//! ## Security model
//! Semi-honest, one corrupt custodian out of three; the dealer of each gate is a custodian, so no external dealer is
//! needed. A malicious dealer can deal wrong keys (wrong gate outputs, undetected); a malicious evaluator can shift
//! its opened word or its output share (wrong outputs, undetected). Outputs are not authenticated. Pairwise PRF keys
//! stand for a key agreement run once at setup.

use crate::dpf::{self, DpfKey, LEAF_BITS};
use crate::rss::{bytes_to_words, words_to_bytes, PartyCtx, RssWord, STREAM_TAG_BASE};
use crate::scan::RamError;
use dark_nonlin::aes_ggm::{Aes128, AesGgm};
use dark_nonlin::dpf_dkg3::Chan3;

// ---------------------------------------------------------------------------------------------------------------
// Word arithmetic
// ---------------------------------------------------------------------------------------------------------------

impl std::ops::Add for RssWord {
    type Output = RssWord;
    #[inline(always)]
    fn add(self, o: RssWord) -> RssWord {
        RssWord { a: self.a.wrapping_add(o.a), b: self.b.wrapping_add(o.b) }
    }
}

impl std::ops::Sub for RssWord {
    type Output = RssWord;
    #[inline(always)]
    fn sub(self, o: RssWord) -> RssWord {
        RssWord { a: self.a.wrapping_sub(o.a), b: self.b.wrapping_sub(o.b) }
    }
}

impl std::ops::Neg for RssWord {
    type Output = RssWord;
    #[inline(always)]
    fn neg(self) -> RssWord {
        RssWord { a: self.a.wrapping_neg(), b: self.b.wrapping_neg() }
    }
}

impl std::ops::Mul<u64> for RssWord {
    type Output = RssWord;
    #[inline(always)]
    fn mul(self, c: u64) -> RssWord {
        RssWord { a: self.a.wrapping_mul(c), b: self.b.wrapping_mul(c) }
    }
}

/// Party `me`'s share of the public constant `c` (placed in component `X_0`).
#[inline(always)]
pub fn cst(me: usize, c: u64) -> RssWord {
    RssWord { a: if (me + 1) % 3 == 0 { c } else { 0 }, b: if (me + 2) % 3 == 0 { c } else { 0 } }
}

/// Party `me`'s 3-out-of-3 additive share of `x y` (its three cross terms).
#[inline(always)]
pub fn cross(x: RssWord, y: RssWord) -> u64 {
    x.a.wrapping_mul(y.a).wrapping_add(x.a.wrapping_mul(y.b)).wrapping_add(x.b.wrapping_mul(y.a))
}

// ---------------------------------------------------------------------------------------------------------------
// Counters
// ---------------------------------------------------------------------------------------------------------------

/// Work done by one party, by kind. Two accesses of an oblivious structure must leave identical deltas.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MpcStats {
    /// Reshare rounds and the words reshared in them (products, inner products, gate outputs).
    pub reshare_rounds: u64,
    pub reshare_words: u64,
    /// Gate batches (one opening round each), gates, and parts by kind.
    pub gate_batches: u64,
    pub gates: u64,
    pub eq_parts: u64,
    pub dcf_parts: u64,
    /// Key evaluations at one point, as an evaluator.
    pub dpf_evals: u64,
    pub dcf_evals: u64,
    /// Gates this party dealt.
    pub dealt: u64,
    /// Correction-word bytes this party sent as a dealer (input-independent preprocessing).
    pub deal_bytes: u64,
    /// Opening rounds and opened words.
    pub open_rounds: u64,
    pub open_words: u64,
}

impl MpcStats {
    pub fn minus(&self, o: &MpcStats) -> MpcStats {
        MpcStats {
            reshare_rounds: self.reshare_rounds - o.reshare_rounds,
            reshare_words: self.reshare_words - o.reshare_words,
            gate_batches: self.gate_batches - o.gate_batches,
            gates: self.gates - o.gates,
            eq_parts: self.eq_parts - o.eq_parts,
            dcf_parts: self.dcf_parts - o.dcf_parts,
            dpf_evals: self.dpf_evals - o.dpf_evals,
            dcf_evals: self.dcf_evals - o.dcf_evals,
            dealt: self.dealt - o.dealt,
            deal_bytes: self.deal_bytes - o.deal_bytes,
            open_rounds: self.open_rounds - o.open_rounds,
            open_words: self.open_words - o.open_words,
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------
// One reshare round
// ---------------------------------------------------------------------------------------------------------------

/// Additive shares collected for one reshare round: products, inner products and gate outputs.
#[derive(Default, Debug)]
pub struct Round {
    add: Vec<u64>,
}

impl Round {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn len(&self) -> usize {
        self.add.len()
    }
    pub fn is_empty(&self) -> bool {
        self.add.is_empty()
    }
    /// A 3-out-of-3 additive share (the caller guarantees the three parties' shares sum to the intended value).
    #[inline]
    pub fn additive(&mut self, v: u64) -> usize {
        self.add.push(v);
        self.add.len() - 1
    }
    #[inline]
    pub fn mul(&mut self, x: RssWord, y: RssWord) -> usize {
        self.additive(cross(x, y))
    }
    #[inline]
    pub fn ip<I: IntoIterator<Item = (RssWord, RssWord)>>(&mut self, terms: I) -> usize {
        let s = terms.into_iter().fold(0u64, |acc, (x, y)| acc.wrapping_add(cross(x, y)));
        self.additive(s)
    }
    /// Reshare everything collected (one round; nothing is sent for an empty round).
    pub fn run(self, ctx: &mut PartyCtx, chan: &mut impl Chan3, st: &mut MpcStats) -> Result<Vec<RssWord>, RamError> {
        if self.add.is_empty() {
            return Ok(Vec::new());
        }
        st.reshare_rounds += 1;
        st.reshare_words += self.add.len() as u64;
        let r = ctx.reshare(chan, &self.add)?;
        Ok(r.a.iter().zip(&r.b).map(|(&a, &b)| RssWord { a, b }).collect())
    }
}

/// Element-wise products (one round).
pub fn mul_vec(ctx: &mut PartyCtx, chan: &mut impl Chan3, st: &mut MpcStats, x: &[RssWord], y: &[RssWord]) -> Result<Vec<RssWord>, RamError> {
    assert_eq!(x.len(), y.len());
    let mut r = Round::new();
    for (a, b) in x.iter().zip(y) {
        r.mul(*a, *b);
    }
    r.run(ctx, chan, st)
}

/// Inclusive prefix products of every list, in place (Kogge-Stone: `ceil(log2 len)` rounds for all lists at once).
pub fn prefix_product(ctx: &mut PartyCtx, chan: &mut impl Chan3, st: &mut MpcStats, lists: &mut [Vec<RssWord>]) -> Result<(), RamError> {
    let maxlen = lists.iter().map(|l| l.len()).max().unwrap_or(0);
    let mut d = 1;
    while d < maxlen {
        let mut r = Round::new();
        for l in lists.iter() {
            for s in d..l.len() {
                r.mul(l[s], l[s - d]);
            }
        }
        let out = r.run(ctx, chan, st)?;
        let mut k = 0;
        for l in lists.iter_mut() {
            let n = l.len();
            for s in d..n {
                l[s] = out[k];
                k += 1;
            }
        }
        d *= 2;
    }
    Ok(())
}

/// Product of every list (balanced tree: `ceil(log2 len)` rounds for all lists at once). An empty list gives 1.
pub fn product_reduce(ctx: &mut PartyCtx, chan: &mut impl Chan3, st: &mut MpcStats, mut lists: Vec<Vec<RssWord>>) -> Result<Vec<RssWord>, RamError> {
    let me = ctx.me;
    for l in lists.iter_mut() {
        if l.is_empty() {
            l.push(cst(me, 1));
        }
    }
    while lists.iter().any(|l| l.len() > 1) {
        let mut r = Round::new();
        for l in &lists {
            for k in 0..l.len() / 2 {
                r.mul(l[2 * k], l[2 * k + 1]);
            }
        }
        let out = r.run(ctx, chan, st)?;
        let mut it = out.into_iter();
        for l in lists.iter_mut() {
            let mut nl: Vec<RssWord> = (0..l.len() / 2).map(|_| it.next().unwrap()).collect();
            if l.len() % 2 == 1 {
                nl.push(*l.last().unwrap());
            }
            *l = nl;
        }
    }
    Ok(lists.into_iter().map(|l| l[0]).collect())
}

/// Open replicated words to all three parties (one round).
pub fn open(ctx: &mut PartyCtx, chan: &mut impl Chan3, st: &mut MpcStats, x: &[RssWord]) -> Result<Vec<u64>, RamError> {
    if x.is_empty() {
        return Ok(Vec::new());
    }
    st.open_rounds += 1;
    st.open_words += x.len() as u64;
    let a: Vec<u64> = x.iter().map(|w| w.a).collect();
    ctx.open_masked(chan, &a)
}

/// A shared value uniform in `Z_{2^64}`, from the pairwise PRF streams (no communication): component `X_k` is drawn
/// by its two holders from their common stream.
pub fn random_shared(ctx: &PartyCtx, counter: &mut u64, nibble: u64, n: usize) -> Vec<RssWord> {
    assert!(*counter < 1 << 58, "stream counter exhausted");
    assert!((TAG_GATES..16).contains(&nibble));
    let tag = STREAM_TAG_BASE | (*counter << 4) | nibble;
    *counter += 1;
    // a = X_{me+1} is held by me and me + 2 = prev; b = X_{me+2} by me and me + 1 = next.
    let mut sa = ctx.pair_stream(ctx.prev(), tag);
    let mut sb = ctx.pair_stream(ctx.next(), tag);
    (0..n).map(|_| RssWord { a: sa.word(), b: sb.word() }).collect()
}

/// Stream tags of this module are `STREAM_TAG_BASE | ctr << 4 | nibble` with `ctr < 2^58` (bit 62 clear, unlike
/// [`crate::tensor`]'s) and nibbles `8 + 2 d` (gates) and `9 + 2 d` (random words) for domain `d < 4`, disjoint from
/// [`crate::dkg`]'s nibbles (`1..=5`).
const TAG_GATES: u64 = 8;
const TAG_RANDOM: u64 = 9;

// ---------------------------------------------------------------------------------------------------------------
// DCF over Z_{2^64} on the fixed-key AES GGM tree
// ---------------------------------------------------------------------------------------------------------------

#[inline(always)]
fn split_t(mut s: [u8; 16]) -> ([u8; 16], bool) {
    let t = (s[0] & 1) != 0;
    s[0] &= 0xfe;
    (s, t)
}

#[inline(always)]
fn xor16(a: &[u8; 16], b: &[u8; 16]) -> [u8; 16] {
    (u128::from_ne_bytes(*a) ^ u128::from_ne_bytes(*b)).to_ne_bytes()
}

/// One party's key of `beta * [x < alpha]` on `[0, 2^bits)` (Boyle et al., Eurocrypt 2021, Fig. 1, without early
/// termination). Node expansion: children and control bits from [`AesGgm`] (MMO under the public keys `K_L`, `K_R`),
/// the two value words from MMO under a third public key `K_val` (low and high 64 bits), and the final value from
/// MMO under `K_fin`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DcfKey {
    pub bits: usize,
    pub party: u8,
    pub root_seed: [u8; 16],
    pub s_cw: Vec<[u8; 16]>,
    pub v_cw: Vec<u64>,
    /// Bit 0: left control-bit correction, bit 1: right, per level.
    pub t_cw: Vec<u8>,
    pub fin_cw: u64,
}

impl DcfKey {
    /// Bytes of the correction words (everything but the root seed).
    pub fn cw_bytes(bits: usize) -> usize {
        24 * bits + bits.div_ceil(4) + 8
    }

    pub fn cw_to_bytes(&self, out: &mut Vec<u8>) {
        for c in &self.s_cw {
            out.extend_from_slice(c);
        }
        for v in &self.v_cw {
            out.extend_from_slice(&v.to_le_bytes());
        }
        for ch in self.t_cw.chunks(4) {
            let mut b = 0u8;
            for (i, t) in ch.iter().enumerate() {
                b |= (t & 3) << (2 * i);
            }
            out.push(b);
        }
        out.extend_from_slice(&self.fin_cw.to_le_bytes());
    }

    pub fn from_cw(bits: usize, party: u8, root_seed: [u8; 16], b: &[u8]) -> Self {
        assert_eq!(b.len(), Self::cw_bytes(bits), "DCF correction words");
        let mut o = 0;
        let s_cw = (0..bits)
            .map(|_| {
                let c: [u8; 16] = b[o..o + 16].try_into().unwrap();
                o += 16;
                c
            })
            .collect();
        let v_cw = (0..bits)
            .map(|_| {
                let v = u64::from_le_bytes(b[o..o + 8].try_into().unwrap());
                o += 8;
                v
            })
            .collect();
        let tb = &b[o..o + bits.div_ceil(4)];
        let t_cw = (0..bits).map(|l| (tb[l / 4] >> (2 * (l % 4))) & 3).collect();
        o += bits.div_ceil(4);
        let fin_cw = u64::from_le_bytes(b[o..o + 8].try_into().unwrap());
        Self { bits, party, root_seed: split_t(root_seed).0, s_cw, v_cw, t_cw, fin_cw }
    }
}

/// The DCF's public PRG keys.
#[derive(Clone, Debug)]
pub struct Dcf {
    pub g: AesGgm,
    val: Aes128,
    fin: Aes128,
}

impl Default for Dcf {
    fn default() -> Self {
        Self::new()
    }
}

impl Dcf {
    pub fn new() -> Self {
        Self { g: AesGgm::new(), val: Aes128::new(b"dark-ram/dcf/val"), fin: Aes128::new(b"dark-ram/dcf/fin") }
    }

    fn node(&self, s: &[u8; 16]) -> ([u8; 16], bool, [u8; 16], bool, u64, u64) {
        let (sl, tl, sr, tr) = self.g.children(s);
        let mut b = [*s];
        let mut tmp = Vec::with_capacity(1);
        self.val.mmo_blocks(&mut b, &mut tmp);
        let v = u128::from_le_bytes(b[0]);
        (sl, tl, sr, tr, v as u64, (v >> 64) as u64)
    }

    fn conv(&self, s: &[u8; 16]) -> u64 {
        let mut b = [*s];
        let mut tmp = Vec::with_capacity(1);
        self.fin.mmo_blocks(&mut b, &mut tmp);
        u128::from_le_bytes(b[0]) as u64
    }

    /// Keys of `beta * [x < alpha]` on `[0, 2^bits)`.
    pub fn gen(&self, bits: usize, alpha: u64, beta: u64, seed0: [u8; 16], seed1: [u8; 16]) -> (DcfKey, DcfKey) {
        assert!((1..=63).contains(&bits), "DCF domain bits {bits}");
        assert!(alpha >> bits == 0, "alpha outside the domain");
        let (r0, _) = split_t(seed0);
        let (r1, _) = split_t(seed1);
        let (mut s0, mut s1, mut t0, mut t1) = (r0, r1, false, true);
        let mut v = 0u64;
        let (mut s_cw, mut v_cw, mut t_cw) = (Vec::with_capacity(bits), Vec::with_capacity(bits), Vec::with_capacity(bits));
        for lvl in 0..bits {
            let a = (alpha >> (bits - 1 - lvl)) & 1 == 1;
            let (s0l, t0l, s0r, t0r, v0l, v0r) = self.node(&s0);
            let (s1l, t1l, s1r, t1r, v1l, v1r) = self.node(&s1);
            // Keep = the child on alpha's path, Lose = the other one.
            let (s0k, t0k, v0k, s0x, v0x) = if a { (s0r, t0r, v0r, s0l, v0l) } else { (s0l, t0l, v0l, s0r, v0r) };
            let (s1k, t1k, v1k, s1x, v1x) = if a { (s1r, t1r, v1r, s1l, v1l) } else { (s1l, t1l, v1l, s1r, v1r) };
            let sign = |x: u64| if t1 { x.wrapping_neg() } else { x };
            let cws = xor16(&s0x, &s1x);
            let mut vcw = sign(v1x.wrapping_sub(v0x).wrapping_sub(v));
            if a {
                // Lose = L: every x leaving the path to the left is below alpha.
                vcw = vcw.wrapping_add(sign(beta));
            }
            v = v.wrapping_sub(v1k).wrapping_add(v0k).wrapping_add(sign(vcw));
            let cwl = t0l ^ t1l ^ a ^ true;
            let cwr = t0r ^ t1r ^ a;
            let cwk = if a { cwr } else { cwl };
            let (mut n0s, mut n0t) = (s0k, t0k);
            if t0 {
                n0s = xor16(&n0s, &cws);
                n0t ^= cwk;
            }
            let (mut n1s, mut n1t) = (s1k, t1k);
            if t1 {
                n1s = xor16(&n1s, &cws);
                n1t ^= cwk;
            }
            s_cw.push(cws);
            v_cw.push(vcw);
            t_cw.push(cwl as u8 | ((cwr as u8) << 1));
            (s0, s1, t0, t1) = (n0s, n1s, n0t, n1t);
        }
        debug_assert!(t0 ^ t1);
        let fin = self.conv(&s1).wrapping_sub(self.conv(&s0)).wrapping_sub(v);
        let fin_cw = if t1 { fin.wrapping_neg() } else { fin };
        (
            DcfKey { bits, party: 0, root_seed: r0, s_cw: s_cw.clone(), v_cw: v_cw.clone(), t_cw: t_cw.clone(), fin_cw },
            DcfKey { bits, party: 1, root_seed: r1, s_cw, v_cw, t_cw, fin_cw },
        )
    }

    /// This key's shares at every point of `xs` (each below `2^bits`), level by level over all points at once.
    pub fn eval(&self, k: &DcfKey, xs: &[u64]) -> Vec<u64> {
        let n = xs.len();
        let bits = k.bits;
        let mut s = vec![k.root_seed; n];
        let mut t = vec![k.party == 1; n];
        let mut acc = vec![0u64; n];
        let (mut l, mut r, mut tmp) = (Vec::with_capacity(n), Vec::with_capacity(n), Vec::new());
        let mut vb: Vec<[u8; 16]> = Vec::with_capacity(n);
        for lvl in 0..bits {
            self.g.expand(&s, &mut l, &mut r, &mut tmp);
            vb.clear();
            vb.extend_from_slice(&s);
            self.val.mmo_blocks(&mut vb, &mut tmp);
            let (cwl, cwr) = (k.t_cw[lvl] & 1 == 1, k.t_cw[lvl] & 2 == 2);
            for i in 0..n {
                let bit = (xs[i] >> (bits - 1 - lvl)) & 1 == 1;
                let (mut cs, mut ct) = split_t(if bit { r[i] } else { l[i] });
                let v = u128::from_le_bytes(vb[i]);
                let mut add = if bit { (v >> 64) as u64 } else { v as u64 };
                if t[i] {
                    add = add.wrapping_add(k.v_cw[lvl]);
                    cs = xor16(&cs, &k.s_cw[lvl]);
                    ct ^= if bit { cwr } else { cwl };
                }
                acc[i] = acc[i].wrapping_add(add);
                s[i] = cs;
                t[i] = ct;
            }
        }
        vb.clear();
        vb.extend_from_slice(&s);
        self.fin.mmo_blocks(&mut vb, &mut tmp);
        for i in 0..n {
            let mut f = u128::from_le_bytes(vb[i]) as u64;
            if t[i] {
                f = f.wrapping_add(k.fin_cw);
            }
            acc[i] = acc[i].wrapping_add(f);
            if k.party == 1 {
                acc[i] = acc[i].wrapping_neg();
            }
        }
        acc
    }
}

/// `[x' < c]` from DCF values `g(z) = [z < r]` on `Z_M`, for `x' = (p - r) mod M` and `0 <= c <= M`:
/// `g((p - c) mod M) - g(p) + [p < c]`. Proof: `x' < c` iff `r` lies in the cyclic window `(p - c, p]`. If `p >= c`
/// the window is `[p - c + 1, p]` and its indicator is `[r <= p] - [r <= p - c] = g(p - c) - g(p)`. If `p < c` it
/// wraps: `[0, p] + [p - c + M + 1, M)`, indicator `[r <= p] + 1 - [r <= p - c + M] = g((p - c) mod M) - g(p) + 1`.
/// `g_at(z)` is the (shared) DCF value; the public term is added by evaluator `0` only.
#[inline]
pub fn lt_public_formula(m_bits: usize, p: u64, c: u64, g_at: impl Fn(u64) -> u64, add_public: bool) -> u64 {
    let mask = (1u64 << m_bits) - 1;
    let pm = p & mask;
    let mut v = g_at(pm.wrapping_sub(c) & mask).wrapping_sub(g_at(pm));
    if add_public && pm < c {
        v = v.wrapping_add(1);
    }
    v
}

// ---------------------------------------------------------------------------------------------------------------
// Gates
// ---------------------------------------------------------------------------------------------------------------

/// One output of a DCF part.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Out {
    /// `[lo <= x mod 2^bits < hi]`, `lo <= hi <= 2^bits`.
    In(u64, u64),
    /// `floor(x / 2^bits)`, exact modulo `2^(64 - bits)`.
    Shr,
    /// `x mod 2^bits`.
    Mod,
}

/// One key of a gate (all parts of a gate share the opened `p = x + r`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Part {
    /// `[x = 0 mod 2^bits]`.
    Eq { bits: usize },
    /// Interval, truncation and reduction outputs on `x mod 2^bits`.
    Dcf { bits: usize, outs: Vec<Out> },
}

/// What a gate computes (its outputs are the parts' outputs in order).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Spec {
    pub parts: Vec<Part>,
}

impl Spec {
    /// `[x = 0 mod 2^bits]` (for `[x = y]` on values below `2^bits`, feed `x - y`).
    pub fn eq(bits: usize) -> Spec {
        Spec { parts: vec![Part::Eq { bits }] }
    }
    /// `[x < y]` for `x, y < 2^m`, fed `x - y`: the sign bit of the difference in `m + 1` bits.
    pub fn lt(m: usize) -> Spec {
        Spec { parts: vec![Part::Dcf { bits: m + 1, outs: vec![Out::In(1 << m, 1 << (m + 1))] }] }
    }
    /// `[lo_k <= x mod 2^bits < hi_k]` for every interval.
    pub fn intervals(bits: usize, iv: &[(u64, u64)]) -> Spec {
        Spec { parts: vec![Part::Dcf { bits, outs: iv.iter().map(|&(l, h)| Out::In(l, h)).collect() }] }
    }
    /// `x mod 2^bits`.
    pub fn modulo(bits: usize) -> Spec {
        Spec { parts: vec![Part::Dcf { bits, outs: vec![Out::Mod] }] }
    }
    pub fn n_out(&self) -> usize {
        self.parts.iter().map(|p| match p { Part::Eq { .. } => 1, Part::Dcf { outs, .. } => outs.len() }).sum()
    }
    fn check(&self) {
        for p in &self.parts {
            match p {
                Part::Eq { bits } => assert!((1..=dpf::MAX_DOMAIN_BITS).contains(bits), "Eq bits {bits}"),
                Part::Dcf { bits, outs } => {
                    assert!((1..=63).contains(bits), "Dcf bits {bits}");
                    for o in outs {
                        if let Out::In(lo, hi) = o {
                            assert!(lo <= hi && *hi <= 1u64 << bits, "interval [{lo}, {hi}) outside 2^{bits}");
                        }
                    }
                }
            }
        }
    }
}

/// A deliberate fault for negative tests: the dealer generates every key of the next batch for the point or
/// threshold `alpha ^ xor_alpha` instead of the mask's (a key for a different mask). Compiled into tests only.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default)]
pub struct DealFault {
    pub xor_alpha: u64,
}

/// One party's gate state: counters that all three parties advance together, the PRG keys, statistics.
pub struct Gates {
    /// Gates issued so far (selects the dealer of the next gate).
    pub gate_ctr: u64,
    /// Batches issued so far (selects the PRF stream tag).
    pub batch_ctr: u64,
    /// Counter for [`random_shared`].
    pub rand_ctr: u64,
    pub dcf: Dcf,
    pub stats: MpcStats,
    /// Selects this instance's stream tags (two PRF consumers with the same pairwise keys must use distinct
    /// domains; see [`Gates::with_domain`]).
    domain: u64,
    #[cfg(test)]
    pub fault: Option<DealFault>,
}

impl Default for Gates {
    fn default() -> Self {
        Self::new()
    }
}

/// What the dealer draws from its stream with `E_b` per gate: `r_b`, then one root seed per part.
fn draw(st: &mut crate::rss::PrfStream, spec: &Spec) -> (u64, Vec<[u8; 16]>) {
    let r = st.word();
    (r, spec.parts.iter().map(|_| st.block()).collect())
}

impl Gates {
    pub fn new() -> Self {
        Self::with_domain(0)
    }

    /// Gates whose PRF stream tags are in domain `d < 4`: two `Gates` instances over the same pairwise keys (for
    /// example a RAM and an application computing on its outputs) must use different domains, or their masks would
    /// repeat. Each [`PartyCtx`] instance must have its own pairwise keys, as its zero-sharing counter starts at 0.
    pub fn with_domain(d: u64) -> Self {
        assert!(d < 4);
        Self {
            gate_ctr: 0,
            batch_ctr: 0,
            rand_ctr: 0,
            dcf: Dcf::new(),
            stats: MpcStats::default(),
            domain: d,
            #[cfg(test)]
            fault: None,
        }
    }

    /// Dealer of the `k`-th gate of the next batch.
    pub fn dealer_of(&self, k: usize) -> usize {
        ((self.gate_ctr + k as u64) % 3) as usize
    }

    /// Shared uniform words (no communication).
    pub fn random(&mut self, ctx: &PartyCtx, n: usize) -> Vec<RssWord> {
        random_shared(ctx, &mut self.rand_ctr, TAG_RANDOM + 2 * self.domain, n)
    }

    /// Run a batch of gates: one round (dealing and opening), then local evaluation. The outputs are pushed into
    /// `round` as additive shares; the returned vector gives, per gate, the handle of its first output (outputs of a
    /// gate are consecutive). The caller resharing `round` completes the gates.
    pub fn eval(&mut self, ctx: &mut PartyCtx, chan: &mut impl Chan3, items: &[(RssWord, &Spec)], round: &mut Round) -> Result<Vec<usize>, RamError> {
        if items.is_empty() {
            return Ok(Vec::new());
        }
        assert!(self.batch_ctr < 1 << 58, "stream counter exhausted");
        let me = ctx.me;
        let (next, prev) = (ctx.next(), ctx.prev());
        let tag = STREAM_TAG_BASE | (self.batch_ctr << 4) | (TAG_GATES + 2 * self.domain);
        self.batch_ctr += 1;
        let mut sn = ctx.pair_stream(next, tag);
        let mut sp = ctx.pair_stream(prev, tag);
        #[cfg(test)]
        let xa_fault = self.fault.take().map(|f| f.xor_alpha).unwrap_or(0);
        #[cfg(not(test))]
        let xa_fault = 0u64;
        let g = self.dcf.g.clone();

        #[derive(Clone, Copy, PartialEq, Eq)]
        enum Role {
            D,
            E0,
            E1,
        }
        let mut roles = Vec::with_capacity(items.len());
        let (mut to_next, mut to_prev) = (Vec::new(), Vec::new());
        // Per gate: (r_b, root seeds) for an evaluator; dealer outputs for the dealer.
        let mut my_half: Vec<(u64, Vec<[u8; 16]>)> = Vec::with_capacity(items.len());
        let mut dealer_out: Vec<Vec<u64>> = Vec::with_capacity(items.len());
        for (k, (x, spec)) in items.iter().enumerate() {
            spec.check();
            let d = self.dealer_of(k);
            let role = if d == me {
                Role::D
            } else if (d + 1) % 3 == me {
                Role::E0
            } else {
                Role::E1
            };
            roles.push(role);
            match role {
                Role::D => {
                    let (r0, seeds0) = draw(&mut sn, spec); // E0 = next
                    let (r1, seeds1) = draw(&mut sp, spec); // E1 = prev
                    let r = r0.wrapping_add(r1);
                    let xa = xa_fault;
                    let mut cw = Vec::new();
                    let mut outs = Vec::new();
                    for (pi, part) in spec.parts.iter().enumerate() {
                        match part {
                            Part::Eq { bits } => {
                                let db = (*bits).max(LEAF_BITS);
                                let alpha = (r ^ xa) & ((1u64 << bits) - 1);
                                let (k0, _) = dpf::gen(&g, db, alpha, &[1], seeds0[pi], seeds1[pi]);
                                for c in &k0.s_cw {
                                    cw.extend_from_slice(c);
                                }
                                cw.extend_from_slice(&k0.t_cw.to_le_bytes());
                                cw.extend_from_slice(&words_to_bytes(&k0.leaf_cw));
                                outs.push(0);
                            }
                            Part::Dcf { bits, outs: o } => {
                                let mask = (1u64 << bits) - 1;
                                let alpha = (r ^ xa) & mask;
                                let (k0, _) = self.dcf.gen(*bits, alpha, 1, seeds0[pi], seeds1[pi]);
                                k0.cw_to_bytes(&mut cw);
                                for out in o {
                                    outs.push(match out {
                                        Out::In(..) => 0,
                                        Out::Shr => (r >> bits).wrapping_neg(),
                                        Out::Mod => (r & mask).wrapping_neg(),
                                    });
                                }
                            }
                        }
                    }
                    self.stats.dealt += 1;
                    self.stats.deal_bytes += 2 * cw.len() as u64;
                    to_next.extend_from_slice(&cw);
                    to_prev.extend_from_slice(&cw);
                    dealer_out.push(outs);
                    my_half.push((0, Vec::new()));
                }
                Role::E0 => {
                    // Dealer = prev; my stream with it is sp. Send X_{D+2} + r_0 (my `a`) to E1 = next.
                    let h = draw(&mut sp, spec);
                    to_next.extend_from_slice(&x.a.wrapping_add(h.0).to_le_bytes());
                    my_half.push(h);
                    dealer_out.push(Vec::new());
                }
                Role::E1 => {
                    // Dealer = next; stream sn. Send X_{D+1} + r_1 (my `b`) to E0 = prev.
                    let h = draw(&mut sn, spec);
                    to_prev.extend_from_slice(&x.b.wrapping_add(h.0).to_le_bytes());
                    my_half.push(h);
                    dealer_out.push(Vec::new());
                }
            }
        }
        // One round: both peers at once.
        ctx.stats.rounds += 1;
        ctx.send_to(chan, next, to_next);
        ctx.send_to(chan, prev, to_prev);
        let from_next = chan.recv(next);
        let from_prev = chan.recv(prev);
        self.stats.gate_batches += 1;
        self.stats.gates += items.len() as u64;
        self.gate_ctr += items.len() as u64;

        // Parse in gate order. From prev: cw where prev dealt (I am E0) and m0 where prev is E0 (I am E1).
        // From next: cw where next dealt (I am E1) and m1 where next is E1 (I am E0).
        let (mut on, mut op) = (0usize, 0usize);
        let mut handles = Vec::with_capacity(items.len());
        for (k, (x, spec)) in items.iter().enumerate() {
            let first = round.len();
            handles.push(first);
            match roles[k] {
                Role::D => {
                    for v in &dealer_out[k] {
                        round.additive(*v);
                    }
                }
                Role::E0 | Role::E1 => {
                    let is_e0 = roles[k] == Role::E0;
                    // The dealer's correction words come from one peer, the other evaluator's opening word from the other.
                    let (cw_src, cw_off, m_src, m_off) = if is_e0 { (&from_prev, &mut op, &from_next, &mut on) } else { (&from_next, &mut on, &from_prev, &mut op) };
                    let seeds = &my_half[k].1;
                    let mut cws: Vec<&[u8]> = Vec::with_capacity(spec.parts.len());
                    for part in &spec.parts {
                        let len = match part {
                            Part::Eq { bits } => 16 * ((*bits).max(LEAF_BITS) - LEAF_BITS) + 8 + 8 * dpf::LEAF_SLOTS,
                            Part::Dcf { bits, .. } => DcfKey::cw_bytes(*bits),
                        };
                        let c = cw_src.get(*cw_off..*cw_off + len).ok_or(RamError::Malformed("short correction words from the dealer"))?;
                        cws.push(c);
                        *cw_off += len;
                    }
                    let m = m_src.get(*m_off..*m_off + 8).ok_or(RamError::Malformed("short opening message"))?;
                    let m_peer = u64::from_le_bytes(m.try_into().unwrap());
                    *m_off += 8;
                    let mine = if is_e0 { x.a.wrapping_add(my_half[k].0) } else { x.b.wrapping_add(my_half[k].0) };
                    // p = X_D + m0 + m1; X_D is E0's `b` and E1's `a`.
                    let xd = if is_e0 { x.b } else { x.a };
                    let p = xd.wrapping_add(mine).wrapping_add(m_peer);
                    let party = if is_e0 { 0u8 } else { 1u8 };
                    for (pi, part) in spec.parts.iter().enumerate() {
                        match part {
                            Part::Eq { bits } => {
                                let db = (*bits).max(LEAF_BITS);
                                let depth = db - LEAF_BITS;
                                let c = cws[pi];
                                let s_cw = (0..depth).map(|i| c[16 * i..16 * i + 16].try_into().unwrap()).collect();
                                let t_cw = u64::from_le_bytes(c[16 * depth..16 * depth + 8].try_into().unwrap());
                                let leaf_cw = bytes_to_words(&c[16 * depth + 8..])?;
                                let key = DpfKey { domain_bits: db, payload_len: 1, party, root_seed: split_t(seeds[pi]).0, s_cw, t_cw, leaf_cw };
                                let y = dpf::eval_point(&g, &key, p & ((1u64 << bits) - 1))[0];
                                self.stats.dpf_evals += 1;
                                self.stats.eq_parts += 1;
                                round.additive(y);
                            }
                            Part::Dcf { bits, outs } => {
                                let key = DcfKey::from_cw(*bits, party, seeds[pi], cws[pi]);
                                let mask = (1u64 << bits) - 1;
                                let pm = p & mask;
                                // Points: pm, then (pm - c) for every interval bound.
                                let mut pts = vec![pm];
                                for o in outs {
                                    if let Out::In(lo, hi) = o {
                                        pts.push(pm.wrapping_sub(*lo) & mask);
                                        pts.push(pm.wrapping_sub(*hi) & mask);
                                    }
                                }
                                let gv = self.dcf.eval(&key, &pts);
                                self.stats.dcf_evals += pts.len() as u64;
                                self.stats.dcf_parts += 1;
                                let g0 = gv[0];
                                let mut j = 1;
                                for o in outs {
                                    let v = match o {
                                        Out::In(lo, hi) => {
                                            let (glo, ghi) = (gv[j], gv[j + 1]);
                                            j += 2;
                                            // [x' < hi] - [x' < lo], each g(pm - c) - g(pm) + [pm < c].
                                            let mut v = ghi.wrapping_sub(glo);
                                            if is_e0 {
                                                v = v.wrapping_add((pm < *hi) as u64).wrapping_sub((pm < *lo) as u64);
                                            }
                                            v
                                        }
                                        Out::Shr => {
                                            let v = g0.wrapping_neg();
                                            if is_e0 {
                                                v.wrapping_add(p >> bits)
                                            } else {
                                                v
                                            }
                                        }
                                        Out::Mod => {
                                            let v = g0.wrapping_mul(1u64 << bits);
                                            if is_e0 {
                                                v.wrapping_add(pm)
                                            } else {
                                                v
                                            }
                                        }
                                    };
                                    round.additive(v);
                                }
                            }
                        }
                    }
                }
            }
            debug_assert_eq!(round.len() - first, spec.n_out());
        }
        if on != from_next.len() || op != from_prev.len() {
            return Err(RamError::Malformed("gate message has trailing bytes"));
        }
        Ok(handles)
    }

    /// Gates and their reshare in one call (two rounds); returns each gate's outputs.
    pub fn eval_now(&mut self, ctx: &mut PartyCtx, chan: &mut impl Chan3, items: &[(RssWord, &Spec)]) -> Result<Vec<Vec<RssWord>>, RamError> {
        let mut round = Round::new();
        let h = self.eval(ctx, chan, items, &mut round)?;
        let out = round.run(ctx, chan, &mut self.stats)?;
        Ok(items.iter().zip(h).map(|((_, s), f)| out[f..f + s.n_out()].to_vec()).collect())
    }
}

// ---------------------------------------------------------------------------------------------------------------
// A three-thread harness
// ---------------------------------------------------------------------------------------------------------------

/// One party of [`Mpc3`].
pub struct MpcParty {
    pub ctx: PartyCtx,
    pub gates: Gates,
}

/// Three parties on three threads with in-process channels; the harness plays the client (sharing inputs,
/// reconstructing outputs). Each party's code sees only its own shares, state and messages.
pub struct Mpc3 {
    pub parties: [MpcParty; 3],
    rng: rand_chacha::ChaCha20Rng,
}

impl Mpc3 {
    pub fn new(seed: u64) -> Self {
        let seeds = crate::rss::local_pair_seeds(seed ^ 0x6d70_6333);
        Self {
            parties: std::array::from_fn(|me| MpcParty { ctx: PartyCtx::new(me, seeds[me], crate::rss::local_own_seed(seed ^ 0x6d70_6333, me)), gates: Gates::with_domain(1) }),
            rng: rand::SeedableRng::seed_from_u64(seed ^ 0x2545_f491_4f6c_dd1d),
        }
    }

    /// The client's randomness (a CSPRNG the custodians cannot predict).
    pub fn rnd(&mut self) -> u64 {
        rand::RngCore::next_u64(&mut self.rng)
    }

    /// Client-side sharing of words.
    pub fn share(&mut self, v: &[u64]) -> [Vec<RssWord>; 3] {
        let s = crate::rss::share_plain(v, || self.rnd());
        std::array::from_fn(|j| (0..v.len()).map(|i| s[j].word(i)).collect())
    }

    /// Run `f` on all three parties concurrently with a fresh in-process mesh.
    pub fn run3<I: Send, R: Send>(&mut self, inputs: [I; 3], f: impl Fn(&mut MpcParty, &mut dark_nonlin::dpf_dkg3::MemChan, I) -> R + Sync) -> [R; 3] {
        let chans = dark_nonlin::dpf_dkg3::mem_mesh();
        let f = &f;
        std::thread::scope(|sc| {
            let hs: Vec<_> = self.parties.iter_mut().zip(chans).zip(inputs).map(|((p, mut ch), inp)| sc.spawn(move || f(p, &mut ch, inp))).collect();
            let mut it = hs.into_iter().map(|h| h.join().expect("party thread panicked"));
            [it.next().unwrap(), it.next().unwrap(), it.next().unwrap()]
        })
    }
}

/// A transport with a fixed one-way latency per message, for measuring protocols as they would run between machines:
/// every message carries its send time, and `recv` busy-waits until `latency` has passed since then (busy, not
/// `sleep`, so latencies below the timer slack are honoured). Messages sent in the same round overlap, so a round costs
/// one latency, as on a network. Byte counters of the protocol (in [`PartyCtx`]) see the payload only.
pub struct DelayChan<C: Chan3> {
    pub inner: C,
    pub epoch: std::time::Instant,
    pub latency: std::time::Duration,
}

impl<C: Chan3> Chan3 for DelayChan<C> {
    fn send(&mut self, to: usize, mut msg: Vec<u8>) {
        msg.extend_from_slice(&(self.epoch.elapsed().as_nanos() as u64).to_le_bytes());
        self.inner.send(to, msg);
    }
    fn recv(&mut self, from: usize) -> Vec<u8> {
        let mut m = self.inner.recv(from);
        let k = m.len().checked_sub(8).expect("delayed message without its send time");
        let sent = u64::from_le_bytes(m[k..].try_into().unwrap());
        m.truncate(k);
        let due = std::time::Duration::from_nanos(sent) + self.latency;
        while self.epoch.elapsed() < due {
            std::hint::spin_loop();
        }
        m
    }
}

/// Three in-process channels with a one-way `latency` (one shared epoch).
pub fn delay_mesh(latency: std::time::Duration) -> [DelayChan<dark_nonlin::dpf_dkg3::MemChan>; 3] {
    let epoch = std::time::Instant::now();
    dark_nonlin::dpf_dkg3::mem_mesh().map(|inner| DelayChan { inner, epoch, latency })
}

/// Reconstruct words from the three parties' shares, checking replicas.
pub fn reveal(s: &[Vec<RssWord>; 3]) -> Vec<u64> {
    let n = s[0].len();
    (0..n)
        .map(|i| {
            let (w0, w1, w2) = (s[0][i], s[1][i], s[2][i]);
            // X_0 = w1.b = w2.a; X_1 = w0.a = w2.b; X_2 = w0.b = w1.a.
            assert!(w1.b == w2.a && w0.a == w2.b && w0.b == w1.a, "replica mismatch at word {i}");
            w0.a.wrapping_add(w0.b).wrapping_add(w1.b)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mix(mut z: u64) -> u64 {
        z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    #[test]
    fn dcf_full_domain_matches_less_than() {
        let d = Dcf::new();
        for bits in [1usize, 2, 3, 5, 9] {
            let m = 1u64 << bits;
            for alpha in [0, 1, m / 2, m - 1, mix(bits as u64) % m] {
                let beta = mix(alpha ^ 77);
                let (k0, k1) = d.gen(bits, alpha, beta, [alpha as u8; 16], [bits as u8 ^ 0x5a; 16]);
                let xs: Vec<u64> = (0..m).collect();
                let (y0, y1) = (d.eval(&k0, &xs), d.eval(&k1, &xs));
                for x in 0..m as usize {
                    let want = if (x as u64) < alpha { beta } else { 0 };
                    assert_eq!(y0[x].wrapping_add(y1[x]), want, "bits {bits} alpha {alpha} x {x}");
                }
            }
        }
    }

    #[test]
    fn dcf_wide_domain_edges() {
        let d = Dcf::new();
        let bits = 35;
        let m = 1u64 << bits;
        for alpha in [0, 1, m - 1, 0x5_dead_beef & (m - 1)] {
            let (k0, k1) = d.gen(bits, alpha, 1, [9; 16], [10; 16]);
            let xs = [0, 1, alpha.saturating_sub(1), alpha, (alpha + 1) & (m - 1), m - 1, m / 2];
            let (y0, y1) = (d.eval(&k0, &xs), d.eval(&k1, &xs));
            for (i, &x) in xs.iter().enumerate() {
                assert_eq!(y0[i].wrapping_add(y1[i]), (x < alpha) as u64, "alpha {alpha} x {x}");
            }
        }
    }

    #[test]
    fn dcf_key_round_trips_correction_words() {
        let d = Dcf::new();
        let (k0, _) = d.gen(13, 1234, 99, [1; 16], [2; 16]);
        let mut b = Vec::new();
        k0.cw_to_bytes(&mut b);
        assert_eq!(b.len(), DcfKey::cw_bytes(13));
        assert_eq!(DcfKey::from_cw(13, 0, [1; 16], &b), k0);
    }

    /// The interval formula on every `(r, p, c)` of `Z_16`, with the DCF replaced by its cleartext function: both the
    /// wrapping case (`p < c`) and the non-wrapping case occur and agree with `[(p - r) mod M < c]`.
    #[test]
    fn interval_formula_covers_wrap_and_no_wrap() {
        let bits = 4;
        let m = 16u64;
        let (mut wraps, mut plain) = (0, 0);
        for r in 0..m {
            for p in 0..m {
                for c in 0..=m {
                    let got = lt_public_formula(bits, p, c, |z| (z < r) as u64, true);
                    let want = (((p.wrapping_sub(r)) & (m - 1)) < c) as u64;
                    assert_eq!(got, want, "r {r} p {p} c {c}");
                    if p < c {
                        wraps += 1;
                    } else {
                        plain += 1;
                    }
                }
            }
        }
        assert!(wraps > 0 && plain > 0);
    }

    fn run_gates(mpc: &mut Mpc3, xs: &[u64], spec: &Spec) -> Vec<Vec<u64>> {
        let sh = mpc.share(xs);
        let spec = spec.clone();
        let out = mpc.run3(sh, |p, ch, x| {
            let items: Vec<(RssWord, &Spec)> = x.iter().map(|w| (*w, &spec)).collect();
            p.gates.eval_now(&mut p.ctx, ch, &items).unwrap()
        });
        (0..xs.len())
            .map(|i| {
                let s: [Vec<RssWord>; 3] = std::array::from_fn(|j| out[j][i].clone());
                reveal(&s)
            })
            .collect()
    }

    #[test]
    fn eq_gate_on_edge_values() {
        let mut mpc = Mpc3::new(1);
        for m in [1usize, 3, 8, 20, 35] {
            let top = (1u64 << m) - 1;
            let pairs = [(0u64, 0u64), (top, top), (0, top), (top, 0), (5 & top, 5 & top), (top, top - (top > 0) as u64), (1 & top, 0)];
            let diffs: Vec<u64> = pairs.iter().map(|(x, y)| x.wrapping_sub(*y)).collect();
            let got = run_gates(&mut mpc, &diffs, &Spec::eq(m));
            for (k, (x, y)) in pairs.iter().enumerate() {
                assert_eq!(got[k], vec![(x == y) as u64], "m {m} x {x} y {y}");
            }
        }
    }

    #[test]
    fn lt_gate_on_edge_values() {
        let mut mpc = Mpc3::new(2);
        for m in [1usize, 4, 16, 33] {
            let top = (1u64 << m) - 1;
            let vals = [0u64, 1 & top, top, top - (top > 0) as u64, top / 2, top / 2 + 1];
            let mut pairs = Vec::new();
            for &x in &vals {
                for &y in &vals {
                    pairs.push((x, y));
                }
            }
            let diffs: Vec<u64> = pairs.iter().map(|(x, y)| x.wrapping_sub(*y)).collect();
            let got = run_gates(&mut mpc, &diffs, &Spec::lt(m));
            for (k, (x, y)) in pairs.iter().enumerate() {
                assert_eq!(got[k], vec![(x < y) as u64], "m {m} x {x} y {y}");
            }
        }
    }

    /// Exhaustive on a small ring: every `x` of `Z_32`, intervals that touch both ends.
    #[test]
    fn interval_gate_exhaustive_small_domain() {
        let mut mpc = Mpc3::new(3);
        let iv = [(0u64, 32u64), (0, 0), (0, 1), (31, 32), (5, 17), (16, 32), (7, 7)];
        let spec = Spec::intervals(5, &iv);
        // Inputs above 2^5 too: only x mod 32 matters.
        let xs: Vec<u64> = (0..32u64).chain([32 + 3, u64::MAX, 1 << 40]).collect();
        let got = run_gates(&mut mpc, &xs, &spec);
        for (k, &x) in xs.iter().enumerate() {
            let xm = x & 31;
            let want: Vec<u64> = iv.iter().map(|&(l, h)| (l <= xm && xm < h) as u64).collect();
            assert_eq!(got[k], want, "x {x}");
        }
    }

    #[test]
    fn truncation_and_reduction_outputs() {
        let mut mpc = Mpc3::new(4);
        let spec = Spec { parts: vec![Part::Dcf { bits: 7, outs: vec![Out::Shr, Out::Mod] }, Part::Eq { bits: 3 }] };
        let xs = [0u64, 127, 128, 1000, (1 << 30) + 77, u64::MAX];
        let got = run_gates(&mut mpc, &xs, &spec);
        for (k, &x) in xs.iter().enumerate() {
            // Shr is exact modulo 2^57.
            assert_eq!(got[k][0] & ((1 << 57) - 1), x >> 7, "shr x {x}");
            assert_eq!(got[k][1], x & 127, "mod x {x}");
            assert_eq!(got[k][2], (x & 7 == 0) as u64, "eq x {x}");
        }
    }

    #[test]
    fn products_inner_products_and_prefixes() {
        let mut mpc = Mpc3::new(5);
        let xs: Vec<u64> = (0..9).map(|i| mix(i) | 1).collect();
        let ys: Vec<u64> = (0..9).map(|i| mix(i + 100)).collect();
        let bits: Vec<u64> = vec![1, 1, 0, 1, 1, 1, 0, 0, 1];
        let sx = mpc.share(&xs);
        let sy = mpc.share(&ys);
        let sb = mpc.share(&bits);
        let inputs: [_; 3] = std::array::from_fn(|j| (sx[j].clone(), sy[j].clone(), sb[j].clone()));
        let out = mpc.run3(inputs, |p, ch, (x, y, b)| {
            let prod = mul_vec(&mut p.ctx, ch, &mut p.gates.stats, &x, &y).unwrap();
            let mut r = Round::new();
            r.ip(x.iter().copied().zip(y.iter().copied()));
            let ip = r.run(&mut p.ctx, ch, &mut p.gates.stats).unwrap();
            let mut lists = vec![b.clone(), b[..1].to_vec(), Vec::new()];
            prefix_product(&mut p.ctx, ch, &mut p.gates.stats, &mut lists).unwrap();
            let red = product_reduce(&mut p.ctx, ch, &mut p.gates.stats, vec![b.clone(), b[..5].to_vec(), x[..3].to_vec(), Vec::new()]).unwrap();
            (prod, ip, lists[0].clone(), red)
        });
        let prod = reveal(&std::array::from_fn(|j| out[j].0.clone()));
        let ip = reveal(&std::array::from_fn(|j| out[j].1.clone()));
        let pre = reveal(&std::array::from_fn(|j| out[j].2.clone()));
        let red = reveal(&std::array::from_fn(|j| out[j].3.clone()));
        for i in 0..9 {
            assert_eq!(prod[i], xs[i].wrapping_mul(ys[i]));
            assert_eq!(pre[i], bits[..=i].iter().product::<u64>());
        }
        assert_eq!(ip[0], (0..9).fold(0u64, |a, i| a.wrapping_add(xs[i].wrapping_mul(ys[i]))));
        let prod_of = |v: &[u64]| v.iter().fold(1u64, |a, x| a.wrapping_mul(*x));
        assert_eq!(red, vec![prod_of(&bits), prod_of(&bits[..5]), prod_of(&xs[..3]), 1]);
    }

    /// The dealer rotates over the three custodians, every custodian deals a third of a batch, and the dealer of a
    /// gate sends correction words but never receives the gate's opening.
    #[test]
    fn dealer_rotates_and_never_receives_openings() {
        let mut mpc = Mpc3::new(6);
        let xs: Vec<u64> = (0..30).collect();
        let _ = run_gates(&mut mpc, &xs, &Spec::eq(5));
        for p in &mpc.parties {
            assert_eq!(p.gates.stats.dealt, 10);
            assert_eq!(p.gates.stats.dpf_evals, 20);
        }
        // Bytes per party: as dealer 10 gates x 2 copies of the cw; as evaluator 20 opening words.
        let cw = 16 * 2 + 8 + 64;
        for p in &mpc.parties {
            assert_eq!(p.gates.stats.deal_bytes, 10 * 2 * cw);
            assert_eq!(p.ctx.stats.sent_bytes, 10 * 2 * cw + 20 * 8 + 30 * 8);
        }
    }

    /// A dealer that generates the key for a different mask (point `r ^ 4` instead of `r`) makes the equality gate
    /// wrong: equal inputs read 0.
    #[test]
    fn eq_gate_with_key_for_other_mask_returns_wrong_bit() {
        let mut mpc = Mpc3::new(7);
        for p in mpc.parties.iter_mut() {
            p.gates.fault = Some(DealFault { xor_alpha: 4 });
        }
        let xs = [0u64, 0, 0];
        let got = run_gates(&mut mpc, &xs, &Spec::eq(5));
        assert!(got.iter().all(|g| g == &vec![0]), "a key for another mask still found x = 0: {got:?}");
        // The fault is one batch only; the gate is right again afterwards.
        let got = run_gates(&mut mpc, &xs, &Spec::eq(5));
        assert!(got.iter().all(|g| g == &vec![1]));
    }

    /// A gate batch over channels with a 2 ms one-way latency takes at least the two rounds' latency, and still computes
    /// the right outputs (the send times are stripped before the protocol sees a message).
    #[test]
    fn delayed_transport_costs_one_latency_per_round() {
        let mut mpc = Mpc3::new(11);
        let xs = [3u64, 0, 7];
        let sh = mpc.share(&xs);
        let lat = std::time::Duration::from_millis(2);
        let chans = delay_mesh(lat);
        let spec = Spec::eq(4);
        let t0 = std::time::Instant::now();
        let out: Vec<Vec<Vec<RssWord>>> = std::thread::scope(|sc| {
            let hs: Vec<_> = mpc.parties.iter_mut().zip(chans).zip(sh).map(|((p, mut ch), x)| {
                let spec = &spec;
                sc.spawn(move || {
                    let items: Vec<(RssWord, &Spec)> = x.iter().map(|w| (*w, spec)).collect();
                    p.gates.eval_now(&mut p.ctx, &mut ch, &items).unwrap()
                })
            }).collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        assert!(t0.elapsed() >= 2 * lat, "two rounds took {:?}", t0.elapsed());
        for i in 0..3 {
            let s: [Vec<RssWord>; 3] = std::array::from_fn(|j| out[j][i].clone());
            assert_eq!(reveal(&s), vec![(xs[i] == 0) as u64]);
        }
    }

    /// The same mutation on a comparison gate flips results near the threshold.
    #[test]
    fn lt_gate_with_key_for_other_mask_returns_wrong_bit() {
        let m = 6;
        let pairs: Vec<(u64, u64)> = (0..64u64).map(|x| (x, 32)).collect();
        let diffs: Vec<u64> = pairs.iter().map(|(x, y)| x.wrapping_sub(*y)).collect();
        let mut mpc = Mpc3::new(8);
        for p in mpc.parties.iter_mut() {
            p.gates.fault = Some(DealFault { xor_alpha: 1 << 3 });
        }
        let got = run_gates(&mut mpc, &diffs, &Spec::lt(m));
        let wrong = pairs.iter().zip(&got).filter(|((x, y), g)| g[0] != (x < y) as u64).count();
        assert!(wrong > 0, "a comparison key for another mask gave every bit right");
        // The fault is one batch only: the same gates are right on every pair afterwards, so an implementation that
        // ignored its keys (constant, or flipped) could not pass both halves.
        let got = run_gates(&mut mpc, &diffs, &Spec::lt(m));
        for ((x, y), g) in pairs.iter().zip(&got) {
            assert_eq!(g[0], (x < y) as u64, "x {x} y {y}");
        }
    }
}
