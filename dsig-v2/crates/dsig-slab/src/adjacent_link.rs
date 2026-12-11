//! Adjacent link ([`AdjacentLinkCo`]): a port of a lane equals the record of the *next* lane of
//! the same segment, with nothing committed beside the table.
//!
//! A *host* ([`AdjacentHost`]) is a segment of `2^lane_vars` lanes of `2^(stride_vars - 6)` words
//! (`(lane << stride_vars) | (word << 6) | b`), with a *record*: `C` word indices of a lane. A port
//! ([`LinkPort`] with no address) has an `en` word and `C` value words. It is enabled when bit 0 of
//! its `en` word is 1, and then claims that its values are the record of the next lane: for lane
//! `u`, the words `record_c` of lane `u + 1`. The last lane has no next lane, so an enabled port
//! there is false (its values would have to be the empty record, the zero tuple, and the semantic
//! zkVM's call record has `en = !0`). Where a port is disabled the next lane is anything: it starts
//! another chain, or it is padding. This is the semantic zkVM's adjacent call: a self-call answered
//! by the next row of the same region, one chain of rows per loop.
//!
//! Protocol, after the commitment. Challenges `tau_b` (6 bit variables) and `gamma_c` compress a
//! tuple of words to `V = sum_c gamma_c x_c,tau` with `x_tau = sum_b eq(tau_b, b) x_b`; per host
//! a row point `tau` and per port a weight `mu_p`. Write `en_p(u)` for bit 0 of the port's `en`
//! word, `P_pc(u)` for its value words compressed, `A_c(u)` for the record compressed and
//! `N_c(u) = A_c(u + 1)` (`0` at the last lane).
//!
//! 1. *Shift check*, degree 3 over the lane variables:
//!    `sum_u eq(tau, u) sum_p mu_p en_p(u) sum_c gamma_c (P_pc(u) + N_c(u)) = 0`.
//!    It ends at `rho`; the prover sends `en_p(rho)`, `P_pc(rho)` and `N_c(rho)`.
//! 2. *Lane batch*, degree 2 over the lane variables. With `beta` and `g_i = beta^i` over those
//!    values in order, `N_c(rho) = sum_v S(rho, v) A_c(v)` with `S(rho, v) = eq(rho, v - 1)` the
//!    successor relation, so
//!    `sum_u [eq(rho, u) (sum_p g en_p(u) + sum_pc g P_pc(u)) + S(rho, u) sum_c g A_c(u)] = sum_i g_i v_i`.
//!    It ends at `rho2`; the prover sends every column at `rho2`, and the verifier checks the last
//!    round against `eq(rho, rho2) X + S~(rho, rho2) Y` ([`successor_eval`], `O(lane_vars)`).
//! 3. *Word batch*: the column claims at `rho2` share the lane point, so one degree-2 sum-check
//!    over the lane's bit and word variables reduces them to one claim on the host
//!    ([`PointerLinkCo::prove_batch`]).
//!
//! If the claim is true, every enabled port holds the next lane's record, up to the
//! Schwartz-Zippel errors: of the compression (`6 + C` over `tau_b, gamma`), of the row point and
//! port weights (`lane_vars + P`), and of the three sum-checks (`3 lane_vars`, `2 lane_vars`,
//! `2 (stride_vars)` over `|BinExt| = 2^320`), each per `|BinExt|`. The defect identity is the
//! pointer link's with the pointer `sigma(u) = u + 1` (Lean `PanZk.Zkvm.PortChecks`).

use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::poly::{eq_eval, eq_table};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{prove_multivariate_with, transcript_channel, verify_rounds};

use crate::layout::{Layout, SegId};
use crate::pointer_link::{BIT_VARS, ClaimBatchProof, LinkPort, PointerLinkCo, SegClaims, bits_point, fold_shared, scaled_lut};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use crate::wiring::codec::{Reader, Writer};

const LABEL: &[u8] = b"dsig-spine/adjacent-link/v1";
const LABEL_SHIFT: &[u8] = b"dsig-spine/adjacent-link/shift";
const LABEL_SHIFT_FINALS: &[u8] = b"dsig-spine/adjacent-link/shift-finals";
const LABEL_LANE: &[u8] = b"dsig-spine/adjacent-link/lane";
const LABEL_LANE_FINALS: &[u8] = b"dsig-spine/adjacent-link/lane-finals";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AdjacentLinkError {
    /// Bad parameters, or a segment of the wrong size.
    Segment,
    ProofShape,
    /// The shift check does not end at its summand of the sent values.
    ShiftFinal,
    /// The lane batch does not end at `eq(rho, rho2) X + S~(rho, rho2) Y`.
    LaneFinal,
    /// The word batch does not end at `W~(x) m~(x)`.
    BatchFinal,
}

/// A host segment, the record its next lane is read at, and its ports. A port's first value word
/// is its own `en` word, so an enabled port's tuple is never the zero tuple: that is what refuses an
/// enabled port at the last lane, whose next record is the zero tuple (Lean
/// `PanZk.Zkvm.PortChecks.tooth_last_zero_tuple` is the call this rules out).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdjacentHost {
    pub seg: SegId,
    pub lane_vars: usize,
    /// `6 + word_vars` of one lane.
    pub stride_vars: usize,
    /// The record's words (one per column).
    pub record: Vec<usize>,
    /// Ports: an `en` word and one value word per record column, no address.
    pub ports: Vec<LinkPort>,
}

impl AdjacentHost {
    fn cols(&self) -> usize {
        self.record.len()
    }

    /// Values per host the shift check ends with (and the lane batch weighs): `en` per port, the
    /// coordinates per port, then the next record.
    fn values(&self) -> usize {
        let (np, nc) = (self.ports.len(), self.cols());
        np + np * nc + nc
    }
}

/// Adjacent links of every host; see the module documentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdjacentLinkCo {
    pub hosts: Vec<AdjacentHost>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdjacentHostProof {
    pub shift_rounds: Vec<Vec<BinExt>>,
    /// At `rho`: `en` per port, the coordinates per port, the next record (see [`AdjacentHost`]).
    pub shift_vals: Vec<BinExt>,
    pub lane_rounds: Vec<Vec<BinExt>>,
    /// At `rho2`, in the same order: `en` per port, the coordinates per port, the record.
    pub lane_vals: Vec<BinExt>,
    pub batch: ClaimBatchProof,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdjacentLinkProof {
    pub hosts: Vec<AdjacentHostProof>,
}

impl AdjacentLinkProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::default();
        w.u32(self.hosts.len());
        for h in &self.hosts {
            w.rounds(&h.shift_rounds);
            w.u32(h.shift_vals.len());
            w.exts(&h.shift_vals);
            w.rounds(&h.lane_rounds);
            w.u32(h.lane_vals.len());
            w.exts(&h.lane_vals);
            w.rounds(&h.batch.rounds);
            w.ext(h.batch.value);
        }
        w.0
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let n = r.u32()?;
        let mut hosts = Vec::with_capacity(n.min(64));
        for _ in 0..n {
            let shift_rounds = r.rounds()?;
            let k = r.u32()?;
            let shift_vals = r.exts(k)?;
            let lane_rounds = r.rounds()?;
            let k = r.u32()?;
            let lane_vals = r.exts(k)?;
            let batch = ClaimBatchProof { rounds: r.rounds()?, value: r.ext()? };
            hosts.push(AdjacentHostProof { shift_rounds, shift_vals, lane_rounds, lane_vals, batch });
        }
        r.finish()?;
        Some(Self { hosts })
    }
}

/// `eq(a, b)` of one variable.
#[inline]
fn eq1(a: BinExt, b: BinExt) -> BinExt {
    (a * b) ^ ((BinExt::ONE ^ a) * (BinExt::ONE ^ b))
}

/// `S~(x, y)`, the multilinear extension of the successor relation `[y = x + 1]` on `n`-bit
/// integers (low bit first, no wrap at `2^n - 1`):
/// `sum_k prod_{i<k} x_i (1 + y_i) * (1 + x_k) y_k * prod_{i>k} eq(x_i, y_i)`, the term `k` being
/// the carry that stops at bit `k`. `O(n)`.
pub fn successor_eval(x: &[BinExt], y: &[BinExt]) -> BinExt {
    assert_eq!(x.len(), y.len());
    let n = x.len();
    let mut suffix = vec![BinExt::ONE; n + 1];
    for i in (0..n).rev() {
        suffix[i] = suffix[i + 1] * eq1(x[i], y[i]);
    }
    let (mut prefix, mut acc) = (BinExt::ONE, BinExt::ZERO);
    for k in 0..n {
        acc ^= prefix * (BinExt::ONE ^ x[k]) * y[k] * suffix[k + 1];
        prefix *= x[k] * (BinExt::ONE ^ y[k]);
    }
    acc
}

/// `S(x, v) = eq(x, v - 1)` over `v` (zero at `v = 0`): the successor relation at a fixed `x`.
pub fn successor_table(x: &[BinExt]) -> Vec<BinExt> {
    let e = eq_table(x);
    let mut s = vec![BinExt::ZERO; e.len()];
    s[1..].copy_from_slice(&e[..e.len() - 1]);
    s
}

struct Coins {
    tau_b: Vec<BinExt>,
    gamma: Vec<BinExt>,
    tau: Vec<Vec<BinExt>>,
    mu: Vec<Vec<BinExt>>,
}

impl AdjacentLinkCo {
    pub fn new(layout: &Layout, hosts: Vec<AdjacentHost>) -> Result<Self, AdjacentLinkError> {
        let co = Self { hosts };
        co.check(layout)?;
        Ok(co)
    }

    fn check(&self, layout: &Layout) -> Result<(), AdjacentLinkError> {
        let ok = !self.hosts.is_empty()
            && self.hosts.iter().all(|h| {
                let words = 1usize << h.stride_vars.saturating_sub(BIT_VARS);
                h.stride_vars >= BIT_VARS
                    && !h.record.is_empty()
                    && h.record.iter().all(|&w| w < words)
                    && !h.ports.is_empty()
                    && h.ports.iter().all(|p| {
                        p.addr_word.is_none()
                            && p.val_words.len() == h.record.len()
                            && p.val_words.first() == Some(&p.en_word)
                            && p.en_word < words
                            && p.val_words.iter().all(|&x| x < words)
                    })
                    && layout.segments().get(h.seg.0).is_some_and(|s| s.vars == h.lane_vars + h.stride_vars)
            });
        if ok { Ok(()) } else { Err(AdjacentLinkError::Segment) }
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<Coins, AdjacentLinkError> {
        self.check(layout)?;
        let mut desc: Vec<u64> = vec![self.hosts.len() as u64];
        for h in &self.hosts {
            desc.extend([h.seg.0 as u64, h.lane_vars as u64, h.stride_vars as u64, h.record.len() as u64, h.ports.len() as u64]);
            desc.extend(h.record.iter().map(|&w| w as u64));
            for p in &h.ports {
                desc.push(p.en_word as u64);
                desc.extend(p.val_words.iter().map(|&w| w as u64));
            }
        }
        let bytes: Vec<u8> = desc.iter().flat_map(|x| x.to_le_bytes()).collect();
        t.absorb(LABEL, &bytes);
        let tau_b = t.challenge_exts(BIT_VARS);
        let gamma = t.challenge_exts(self.hosts.iter().map(AdjacentHost::cols).max().unwrap_or(0));
        let mut coins = Coins { tau_b, gamma, tau: vec![], mu: vec![] };
        for h in &self.hosts {
            coins.tau.push(t.challenge_exts(h.lane_vars));
            coins.mu.push(t.challenge_exts(h.ports.len()));
        }
        Ok(coins)
    }

    /// The shift check's summand without `eq(tau, u)`, on the values in the order of
    /// [`AdjacentHost::values`].
    fn shift_summand(h: &AdjacentHost, coins: &Coins, k: usize, v: &[BinExt]) -> BinExt {
        let (np, nc) = (h.ports.len(), h.cols());
        let next = &v[np + np * nc..];
        (0..np).fold(BinExt::ZERO, |acc, p| {
            let coords = &v[np + p * nc..np + (p + 1) * nc];
            let defect = (0..nc).fold(BinExt::ZERO, |d, c| d ^ (coins.gamma[c] * (coords[c] ^ next[c])));
            acc ^ (coins.mu[k][p] * v[p] * defect)
        })
    }

    /// `[g_0, g_1, ..]` with `g_i = beta^i`.
    fn powers(beta: BinExt, n: usize) -> Vec<BinExt> {
        let mut g = Vec::with_capacity(n);
        let mut x = BinExt::ONE;
        for _ in 0..n {
            g.push(x);
            x *= beta;
        }
        g
    }

    /// `(X, Y)` of the lane batch at values `v` (in the order of [`AdjacentHost::values`]).
    fn lane_xy(h: &AdjacentHost, g: &[BinExt], v: &[BinExt]) -> (BinExt, BinExt) {
        let split = h.ports.len() * (1 + h.cols());
        let dot = |r: core::ops::Range<usize>| r.fold(BinExt::ZERO, |acc, i| acc ^ (g[i] * v[i]));
        (dot(0..split), dot(split..h.values()))
    }

    /// The word batch's claims at `rho2`: each column's point over the lane's bit and word
    /// variables, with its value.
    fn word_claims(h: &AdjacentHost, coins: &Coins, rho2: &[BinExt], vals: &[BinExt]) -> SegClaims {
        let wv = h.stride_vars - BIT_VARS;
        let at = |bits: Vec<BinExt>, word: usize| -> Vec<BinExt> { bits.into_iter().chain(bits_point(word, wv)).collect() };
        let zero_bits = vec![BinExt::ZERO; BIT_VARS];
        let mut words: Vec<(Vec<BinExt>, usize)> = h.ports.iter().map(|p| (zero_bits.clone(), p.en_word)).collect();
        for p in &h.ports {
            words.extend(p.val_words.iter().map(|&w| (coins.tau_b.clone(), w)));
        }
        words.extend(h.record.iter().map(|&w| (coins.tau_b.clone(), w)));
        let claims = words.into_iter().zip(vals).map(|((bits, w), &v)| (at(bits, w), v)).collect();
        SegClaims { seg: h.seg, vars: h.lane_vars + h.stride_vars, lo: h.stride_vars, shared: rho2.to_vec(), claims }
    }
}

impl CoProver for AdjacentLinkCo {
    type Proof = AdjacentLinkProof;
    type Error = AdjacentLinkError;

    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(AdjacentLinkProof, Vec<Claim>), AdjacentLinkError> {
        let coins = self.bind(table.layout, t)?;
        let eq_b = eq_table(&coins.tau_b);
        let lut_b = scaled_lut(&eq_b, BinExt::ONE);
        let mut hosts = Vec::with_capacity(self.hosts.len());
        let mut claims = Vec::with_capacity(self.hosts.len());
        for (k, h) in self.hosts.iter().enumerate() {
            let seg = table.segment(h.seg);
            let (lanes, lw) = (1usize << h.lane_vars, 1usize << (h.stride_vars - BIT_VARS));
            let (np, nc) = (h.ports.len(), h.cols());
            let lane = |u: usize| &seg[u * lw..(u + 1) * lw];

            // 1. The shift check.
            let mut tabs = vec![vec![BinExt::ZERO; lanes]; 1 + h.values()];
            tabs[0] = eq_table(&coins.tau[k]);
            for u in 0..lanes {
                let w = lane(u);
                for (p, port) in h.ports.iter().enumerate() {
                    tabs[1 + p][u] = BinExt::from_bit(w[port.en_word] & 1 == 1);
                    for (c, &x) in port.val_words.iter().enumerate() {
                        tabs[1 + np + p * nc + c][u] = lut_b.eval(w[x]);
                    }
                }
                if u + 1 < lanes {
                    let next = lane(u + 1);
                    for (c, &x) in h.record.iter().enumerate() {
                        tabs[1 + np + np * nc + c][u] = lut_b.eval(next[x]);
                    }
                }
            }
            let mut shift_rounds = Vec::with_capacity(h.lane_vars);
            let (rho, fin) = prove_multivariate_with(
                tabs,
                3,
                |v: &[BinExt]| v[0] * Self::shift_summand(h, &coins, k, &v[1..]),
                transcript_channel(t.inner_mut(), LABEL_SHIFT, &mut shift_rounds),
            );
            let shift_vals = fin[1..].to_vec();
            t.absorb_ext(LABEL_SHIFT_FINALS, &shift_vals);

            // 2. The lane batch: `X` from the words with one scaled byte table per column.
            let g = Self::powers(t.challenge_ext(), h.values());
            let bit0 = |gi: BinExt, word: u64| if word & 1 == 1 { gi } else { BinExt::ZERO };
            let coord_luts: Vec<_> = (0..np * nc).map(|i| scaled_lut(&eq_b, g[np + i])).collect();
            let rec_luts: Vec<_> = (0..nc).map(|c| scaled_lut(&eq_b, g[np + np * nc + c])).collect();
            let mut x_tab = vec![BinExt::ZERO; lanes];
            let mut y_tab = vec![BinExt::ZERO; lanes];
            for u in 0..lanes {
                let w = lane(u);
                let mut x = BinExt::ZERO;
                for (p, port) in h.ports.iter().enumerate() {
                    x ^= bit0(g[p], w[port.en_word]);
                    for (c, &wd) in port.val_words.iter().enumerate() {
                        x ^= coord_luts[p * nc + c].eval(w[wd]);
                    }
                }
                x_tab[u] = x;
                y_tab[u] = h.record.iter().zip(&rec_luts).fold(BinExt::ZERO, |acc, (&wd, l)| acc ^ l.eval(w[wd]));
            }
            let mut lane_rounds = Vec::with_capacity(h.lane_vars);
            let (rho2, _) = prove_multivariate_with(
                vec![eq_table(&rho), x_tab, successor_table(&rho), y_tab],
                2,
                |v: &[BinExt]| (v[0] * v[1]) ^ (v[2] * v[3]),
                transcript_channel(t.inner_mut(), LABEL_LANE, &mut lane_rounds),
            );
            // Every column at `rho2`, from the segment folded at `rho2`.
            let m = fold_shared(seg, h.lane_vars + h.stride_vars, h.stride_vars, &rho2);
            let word_val = |bits: &[BinExt], word: usize| -> BinExt {
                bits.iter().enumerate().fold(BinExt::ZERO, |acc, (b, &e)| acc ^ (e * m[(word << BIT_VARS) | b]))
            };
            let mut lane_vals: Vec<BinExt> = h.ports.iter().map(|p| m[p.en_word << BIT_VARS]).collect();
            for p in &h.ports {
                lane_vals.extend(p.val_words.iter().map(|&wd| word_val(&eq_b, wd)));
            }
            lane_vals.extend(h.record.iter().map(|&wd| word_val(&eq_b, wd)));
            t.absorb_ext(LABEL_LANE_FINALS, &lane_vals);

            // 3. The word batch.
            let g_claims = Self::word_claims(h, &coins, &rho2, &lane_vals);
            let (batch, claim) = PointerLinkCo::prove_batch(table, &g_claims, Some(m), t);
            claims.push(claim);
            hosts.push(AdjacentHostProof { shift_rounds, shift_vals, lane_rounds, lane_vals, batch });
        }
        Ok((AdjacentLinkProof { hosts }, claims))
    }
}

impl CoVerifier for AdjacentLinkCo {
    type Proof = AdjacentLinkProof;
    type Error = AdjacentLinkError;

    fn verify(&self, layout: &Layout, proof: &AdjacentLinkProof, t: &mut BinTranscript) -> Result<Vec<Claim>, AdjacentLinkError> {
        let coins = self.bind(layout, t)?;
        if proof.hosts.len() != self.hosts.len() {
            return Err(AdjacentLinkError::ProofShape);
        }
        let mut claims = Vec::with_capacity(self.hosts.len());
        for (k, (h, hp)) in self.hosts.iter().zip(&proof.hosts).enumerate() {
            if hp.shift_vals.len() != h.values() || hp.lane_vals.len() != h.values() {
                return Err(AdjacentLinkError::ProofShape);
            }
            let (rho, reduced) = verify_rounds(t.inner_mut(), LABEL_SHIFT, BinExt::ZERO, &hp.shift_rounds, h.lane_vars, 3)
                .ok_or(AdjacentLinkError::ProofShape)?;
            if reduced != eq_eval(&coins.tau[k], &rho) * Self::shift_summand(h, &coins, k, &hp.shift_vals) {
                return Err(AdjacentLinkError::ShiftFinal);
            }
            t.absorb_ext(LABEL_SHIFT_FINALS, &hp.shift_vals);
            let g = Self::powers(t.challenge_ext(), h.values());
            let claimed = g.iter().zip(&hp.shift_vals).fold(BinExt::ZERO, |acc, (&gi, &v)| acc ^ (gi * v));
            let (rho2, reduced) = verify_rounds(t.inner_mut(), LABEL_LANE, claimed, &hp.lane_rounds, h.lane_vars, 2)
                .ok_or(AdjacentLinkError::ProofShape)?;
            let (x, y) = Self::lane_xy(h, &g, &hp.lane_vals);
            if reduced != (eq_eval(&rho, &rho2) * x) ^ (successor_eval(&rho, &rho2) * y) {
                return Err(AdjacentLinkError::LaneFinal);
            }
            t.absorb_ext(LABEL_LANE_FINALS, &hp.lane_vals);
            let g_claims = Self::word_claims(h, &coins, &rho2, &hp.lane_vals);
            let claim = PointerLinkCo::verify_batch(layout, &g_claims, &hp.batch, t).map_err(|_| AdjacentLinkError::BatchFinal)?;
            claims.push(claim);
        }
        Ok(claims)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::BinTarget;
    use crate::slab::{SlabProver, SlabVerifier};

    #[test]
    fn successor_eval_is_the_extension_of_the_successor() {
        let n = 4;
        let pt = |v: usize| -> Vec<BinExt> { bits_point(v, n) };
        for x in 0..1usize << n {
            for y in 0..1usize << n {
                let want = BinExt::from_bit(y == x + 1);
                assert_eq!(successor_eval(&pt(x), &pt(y)), want, "{x} -> {y}");
            }
        }
        // At a random point it is the table's extension in the second argument.
        let mut rng = XofRng::from_seed([3; 32]);
        let mut t = BinTranscript::new(b"succ");
        t.absorb(b"seed", &rng.next_u64().to_le_bytes());
        let (x, y) = (t.challenge_exts(n), t.challenge_exts(n));
        let s = successor_table(&x);
        let ey = eq_table(&y);
        let direct = s.iter().zip(&ey).fold(BinExt::ZERO, |acc, (&a, &b)| acc ^ (a * b));
        assert_eq!(successor_eval(&x, &y), direct);
    }

    /// A host of `2^lv` lanes of 8 words: record `(en, a, b)` at words `0, 1, 2`; port `(en 3, 4,
    /// 5, 6)`. Chains of the given lengths; the rest padding (zero lanes).
    fn chains(lv: usize, lens: &[usize]) -> Vec<u64> {
        let mut words = vec![0u64; 8 << lv];
        let mut u = 0;
        for (ci, &len) in lens.iter().enumerate() {
            for i in 0..len {
                let w = &mut words[8 * u..8 * u + 8];
                w[0] = u64::MAX;
                w[1] = 100 * ci as u64 + i as u64;
                w[2] = 7 * i as u64 + 1;
                if i + 1 < len {
                    // The next lane's record.
                    w[3] = u64::MAX;
                    w[4] = u64::MAX;
                    w[5] = 100 * ci as u64 + i as u64 + 1;
                    w[6] = 7 * (i as u64 + 1) + 1;
                }
                u += 1;
            }
        }
        words
    }

    fn run(lv: usize, words: Vec<u64>, check: bool) -> Result<(), String> {
        let layout = Layout::new(&[("host", lv + 9)]).unwrap();
        let mut table = vec![0u64; layout.words()];
        table[layout.word_range(SegId(0))].copy_from_slice(&words);
        let port = LinkPort { en_word: 3, addr_word: None, val_words: vec![3, 5, 6] };
        let co = AdjacentLinkCo::new(&layout, vec![AdjacentHost { seg: SegId(0), lane_vars: lv, stride_vars: 9, record: vec![0, 1, 2], ports: vec![port] }]).unwrap();
        // One true claim of the table's first bit, so the opening has a claim with the link off.
        let anchor = (vec![BinExt::ZERO; layout.bit_vars()], BinExt::from_bit(table[0] & 1 == 1));
        let mut t = BinTranscript::new(b"adj");
        let mut sp = SlabProver::commit(layout.clone(), table, BinTarget::Classical128, b"", &mut t).map_err(|e| format!("{e:?}"))?;
        sp.push_claims([anchor.clone()]).unwrap();
        // `check = false` is the mutation: the adjacent link is run by neither side.
        let proof = if check { Some(sp.run(&co, &mut XofRng::from_seed([1; 32]), &mut t).map_err(|e| format!("{e:?}"))?) } else { None };
        let opening = sp.open(&mut t).map_err(|e| format!("{e:?}"))?;
        let proof = proof.map(|p| AdjacentLinkProof::from_bytes(&p.to_bytes()).unwrap());
        let mut t = BinTranscript::new(b"adj");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Classical128, b"", &mut t).map_err(|e| format!("{e:?}"))?;
        sv.push_claims([anchor]).unwrap();
        if let Some(proof) = &proof {
            sv.run(&co, proof, &mut t).map_err(|e| format!("{e:?}"))?;
        }
        sv.finish(&opening, &mut t).map_err(|e| format!("{e:?}"))
    }

    #[test]
    fn adjacent_link_accepts_chains_and_refuses_lies() {
        // Several chains, the last ending at the last live lane, then padding.
        run(4, chains(4, &[3, 5, 1, 4]), true).unwrap();
        // A full table whose last chain ends at the last lane.
        run(3, chains(3, &[3, 5]), true).unwrap();

        // A chain whose second row disagrees with the first row's port.
        let mut lie = chains(4, &[3, 5]);
        lie[8 + 2] ^= 1 << 9;
        let err = run(4, lie.clone(), true).unwrap_err();
        assert!(err.contains("ShiftFinal") || err.contains("LaneFinal") || err.contains("BatchFinal") || err.contains("Pcs"), "{err}");
        // Mutation check: without the adjacent check the forged table opens.
        run(4, lie, false).unwrap();

        // An enabled port at the last lane (its next row does not exist).
        let mut last = chains(3, &[3, 5]);
        let u = 7;
        last[8 * u + 3] = u64::MAX;
        last[8 * u + 4] = u64::MAX;
        assert!(run(3, last.clone(), true).is_err());
        run(3, last, false).unwrap();

        // A port pointing at a padding row: the record there is the zero tuple.
        let mut pad = chains(4, &[3]);
        pad[8 * 2 + 3] = u64::MAX;
        pad[8 * 2 + 4] = u64::MAX;
        assert!(run(4, pad, true).is_err());
    }
}
