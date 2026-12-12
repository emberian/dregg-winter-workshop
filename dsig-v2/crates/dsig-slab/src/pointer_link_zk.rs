//! Hiding pointer link ([`PointerLinkZkCo`]): the relation of [`crate::pointer_link::PointerLinkCo`]
//! (lookups from host ports into a committed target through committed one-hot pointers, Hotwire
//! ePrint 2026/3226 sections 4 and 5.2) as a zero-knowledge coprocessor of the
//! [`crate::zk::ZkSlabProver`] spine. It uses the same [`LinkTarget`], [`LinkHost`] and
//! [`LinkPort`] and the same pointer words ([`PointerLinkCo::encode_pointer`]).
//!
//! # Protocol
//!
//! Notation as in [`crate::pointer_link`]: `V_kp(u)` the compressed coordinates of port `p` of host
//! `k` at lane `u`, `M(j)` the compressed entry `j`, `ra_kpi(v, u)` bit `v` of chunk `i` of that
//! port's pointer word, `e_i~(x, u)` its extension at `x`. Every coin (`tau_b`, `gamma`, per host
//! `tau_k`, `mu_k`, `alpha_k`, the mirror point `s`, `lambda`, the blinding point `sigma`) is drawn
//! after the commitment and before the prover sends anything, and the prover sends no value
//! between the coins and the first sum-check: the transparent protocol's `rv`, `access~(r)` and
//! host shares never exist here, so no coin can be drawn too early to separate them.
//!
//! **One masked sum-check** over the variables `(j: w, u: L, b: 1)`, `L = max_k L_k`, of
//!
//! ```text
//!   F = sum_k E_k(u) (1 + b) [ sum_p mu_kp en_kp (prod_i ra_kpi(j_i, u) M(j) + eq(j, 0) V_kp)
//!                              + lambda eq(j, 0) sum_{p,i} alpha_kpi e_kpi~(s_i, u) e_kpi~(1 + s_i, u) ]
//! ```
//!
//! with `E_k(u) = eq(tau_k, u_lo) eq(u_hi, 0)` (host `k`'s `L_k` lane variables are the low ones,
//! the ragged embedding of the transparent row side). Its sum over the cube is the public
//! `H = lambda sum_{k,p,i} alpha_kpi pi_{w_i}(s_i)` exactly when every enabled port reads the entry
//! its pointer selects (the index side and the row side of the transparent protocol, which are the
//! two phases of this one sum-check: the first `w` rounds run on `access(j) M(j)`, the next `L` on
//! the host lanes) and every pointer, enabled or not, is one-hot (the mirror check of Lemma 4.1,
//! here at an independent point `s` so its sum is public before the sum-check starts). The
//! degrees are `2` (entry rounds), `max(d + 2, 3)` (lane rounds) and `d + 3` (the `b` round).
//!
//! **Blinding.** At `b = 1` the weight `(1 + b)` is zero, so the half adds nothing to the sum, and
//! there every committed factor holds a blinding value `B` at `u = 0` (or `j = 0` for the target's
//! columns). The sum-check ends at `(r, rho, rho_b)` and reveals, per target part and column
//! (`T_kc~(r_<w_k)`, which enter `M~(r)` weighted by the part selectors), and per port
//! (`en`, its coordinates, its chunks at `r`, `s` and `1 + s`), the value
//! `(1 + rho_b) data~ + rho_b c B`, with `c = eq(rho, 0)` (`eq(r, 0)` for a target column). Each
//! `B` is the extension at `sigma` (9 variables) of its own 512-bit chunk of the uniformly random
//! segment `blind_seg`, so it is uniform and independent of everything else revealed when
//! `eq(sigma, .)` spans `GF(2^320)` over `GF(2)` and `rho_b c != 0`; both are checked at run time.
//!
//! **One masked linear sum-check over the whole table** (`bit_vars + 1` variables, the blinding
//! half included, where the weight is zero) reduces `sum_i beta^i final_i`, a linear form in the
//! table, to one [`Blinding::Table`] claim at a uniform point, hidden by the table's sparse
//! blinding prefix like the claims of [`crate::channel::ChannelZkCo`] and
//! [`crate::wiring::WiringZk`]. The weight is streamed word by word
//! ([`crate::bit_stream::WordStreamOracle`]); nothing of the size of the table in field elements is
//! built before the six in-word rounds are bound.
//!
//! # What the verifier sees
//!
//! Two masked sum-check transcripts, the finals and the table claim. The first transcript depends
//! on the witness only through its claim (public) and final value (a polynomial in the finals);
//! the second through its claim (a combination of the finals) and final value (`W~(z)` times the
//! table claim). Each final is a linear form in the table with a fresh uniform term; the table
//! claim's fresh term comes from the sparse prefix, which no final reads. That is the shape
//! `Dsig.Crypto.ZkSpine` assumes of a coprocessor (masked transcripts plus linear claim values with
//! jointly spanning random bits), with one difference: the finals are linear forms that the spine
//! never sees as claims, so their joint span is this coprocessor's run-time check (disjoint chunks,
//! `eq(sigma, .)` spanning) rather than `check_regions`. The argument is HVZK in the interactive
//! model with fixed coins; nothing here is mechanised.
//!
//! # Layout
//!
//! * Target: its data words; nothing else of the segment is read. Hosts: the data half only
//!   (lanes at the low end; any higher variables, such as a hiding host's own blinding half, are
//!   read at `0`). Pointer segments: as in the transparent link, `(lane, port, bit)`, no blinding.
//! * `blind_seg`: [`PointerLinkZkCo::blind_seg_vars`] variables of uniform bits (fill with
//!   [`PointerLinkZkCo::fill_blind`]), 512 bits per revealed final.
//!
//! **Enables.** `en_kp` is bit 0 of the port's enable word, read at the host's bit `0` (as the
//! transparent link and `sem_vm`'s executor read it); the other 63 bits are not read. The link is
//! sound for that reading on any host. It agrees with a host system that gives the enable another
//! meaning only if that system makes every enable a mask (`0` or `!0`): `sem_vm`'s compiled regions
//! do (`PanZk.Zkvm.SemVmRegionsEmit.EnOk`, proved of every compiled region by `enOk_of`, and
//! checked on a table by `sem_vm`'s `every_enable_word_is_a_mask_the_region_system_pins`); a new
//! host family has to show the same before it relies on the link for anything but bit 0.
//!
//! Disabled ports and padding lanes enter the transcript exactly like enabled ones: its shape
//! depends only on the public hosts, lanes and ports, and every value that depends on `en` or on a
//! pointer is blinded, so an oblivious envelope's padding lanes are indistinguishable from used ones
//! in the proof. The prover's running time is not: building `access` skips disabled ports (unlike
//! [`crate::channel::ChannelZkCo`]'s constant-time oblivious mode).

use dsig_binfield::poly::{eq_at_index, eq_eval, eq_table, fold};
use dsig_binfield::zk_bitpcs::eq_spans_gf320;
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries, RoundOracle, ZkSumcheckProof};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::pair_products;
use dsig_field::{Field, par};

use crate::bit_stream::{PackedBits, WordStreamOracle, WordWeights, piece_range};
use crate::layout::{Layout, SegId};
use crate::pointer_link::{
    BIT_VARS, EntryWords, LinkHost, LinkTarget, PointerLinkCo, at_node2, bits_point, chunk_mask, column_values, compress,
    fill_link_pointers, fold_pairs_sparse, mirror_pi, scaled_lut, touched_pairs,
};
use crate::zk::{Blinding, ZkBits, ZkClaim, ZkCoProver, ZkCoVerifier, ZkProved};

const LABEL: &[u8] = b"dsig-spine/pointer-link-zk/v2";
const LABEL_LINK: &[u8] = b"dsig-spine/pointer-link-zk/link";
const LABEL_FINALS: &[u8] = b"dsig-spine/pointer-link-zk/finals";
const LABEL_LINEAR: &[u8] = b"dsig-spine/pointer-link-zk/linear";
const LABEL_VALUE: &[u8] = b"dsig-spine/pointer-link-zk/value";

/// Variables of one blinding chunk: 512 bits, enough for `eq(sigma, .)` to span `GF(2^320)`.
const BLIND_CHUNK_VARS: usize = 9;
/// Entries per piece of [`LinearWeights`].
const PIECE: usize = 1 << 12;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PointerLinkZkError {
    /// Bad parameters, or a segment of the wrong size.
    Segment,
    ProofShape,
    /// A blinding coefficient is zero or `eq(sigma, .)` does not span `GF(2^320)`.
    Blinding,
    /// The link sum-check does not end at `F` of the finals: a port reads a wrong entry, or a
    /// pointer is not one-hot.
    LinkFinal,
    /// The linear sum-check does not end at `W~(z)` times the table claim.
    LinearFinal,
}

/// Hiding proof of [`PointerLinkZkCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PointerLinkZkProof {
    pub link: ZkSumcheckProof,
    /// Blinded finals: per target part and column, then per host and port `en`, the coordinates (columns,
    /// then address), and the chunks at `r`, at `s` and at `1 + s`.
    pub finals: Vec<BinExt>,
    pub linear: ZkSumcheckProof,
    /// The table claim `m~(z)`.
    pub value: BinExt,
}

impl PointerLinkZkProof {
    pub fn byte_len(&self) -> usize {
        self.link.byte_len() + self.linear.byte_len() + BIN_EXT_BYTES * (self.finals.len() + 1)
    }
}

/// Hiding lookups from host ports into a target; see the module documentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PointerLinkZkCo {
    pub target: LinkTarget,
    pub hosts: Vec<LinkHost>,
    pub blind_seg: SegId,
    widths: Vec<usize>,
}

struct Coins {
    tau_b: Vec<BinExt>,
    gamma: Vec<BinExt>,
    tau: Vec<Vec<BinExt>>,
    mu: Vec<Vec<BinExt>>,
    alpha: Vec<Vec<BinExt>>,
    s: Vec<BinExt>,
    lambda: BinExt,
    sigma: Vec<BinExt>,
}

/// `f0 + (f0 + f1) x`: a multilinear pair at the node `x`.
#[inline(always)]
fn lerp(f0: BinExt, f1: BinExt, x: BinExt) -> BinExt {
    f0 ^ ((f0 ^ f1) * x)
}

fn nodes(degree: usize) -> Vec<BinExt> {
    (0..=degree as u64).map(BinExt::domain_node).collect()
}

/// A linear form `coeff * seg~(local)` of the table.
struct Form {
    seg: SegId,
    local: Vec<BinExt>,
    coeff: BinExt,
}

impl PointerLinkZkCo {
    /// Finals revealed by a link of `target` and `hosts` with `d` chunks.
    fn count_finals(target: &LinkTarget, hosts: &[LinkHost], d: usize) -> usize {
        target.parts.len() * target.columns() + hosts.iter().map(|h| h.ports.len() * (1 + target.coords() + 3 * d)).sum::<usize>()
    }

    /// Variables of the blinding segment of a link of `target` and `hosts`: 512 bits per final.
    pub fn blind_seg_vars(target: &LinkTarget, hosts: &[LinkHost]) -> Option<usize> {
        let d = PointerLinkCo::chunk_widths(target.entry_vars())?.len();
        let n = Self::count_finals(target, hosts, d).max(1);
        Some(BLIND_CHUNK_VARS + n.next_power_of_two().trailing_zeros() as usize)
    }

    pub fn new(layout: &Layout, target: LinkTarget, hosts: Vec<LinkHost>, blind_seg: SegId) -> Result<Self, PointerLinkZkError> {
        let widths = PointerLinkCo::chunk_widths(target.entry_vars()).ok_or(PointerLinkZkError::Segment)?;
        let co = Self { target, hosts, blind_seg, widths };
        co.check(layout)?;
        Ok(co)
    }

    pub fn widths(&self) -> &[usize] {
        &self.widths
    }

    fn d(&self) -> usize {
        self.widths.len()
    }

    /// Tables per port in the lane phase: `en`, the coordinates, and `3 d` chunk tables.
    fn per_port(&self) -> usize {
        1 + self.target.coords() + 3 * self.d()
    }

    fn lane_vars(&self) -> usize {
        self.hosts.iter().map(|h| h.lane_vars).max().unwrap_or(0)
    }

    fn lane_degree(&self) -> usize {
        (self.d() + 2).max(3)
    }

    fn link_degrees(&self) -> Vec<usize> {
        let mut v = vec![2; self.target.entry_vars()];
        v.extend(std::iter::repeat_n(self.lane_degree(), self.lane_vars()));
        v.push(self.d() + 3);
        v
    }

    fn chunk_offset(&self, i: usize) -> usize {
        self.widths[..i].iter().map(|&w| 1usize << w).sum()
    }

    fn chunk_shift(&self, i: usize) -> usize {
        self.widths[..i].iter().sum()
    }

    fn check(&self, layout: &Layout) -> Result<(), PointerLinkZkError> {
        let segs = layout.segments();
        let t = &self.target;
        let target_ok = t.fits(layout);
        let blind_ok = Self::blind_seg_vars(t, &self.hosts)
            .is_some_and(|v| segs.get(self.blind_seg.0).is_some_and(|seg| seg.vars == v))
            && !t.has_seg(self.blind_seg);
        let ok = target_ok
            && blind_ok
            && !self.hosts.is_empty()
            && self.hosts.iter().all(|h| {
                let words = 1usize << h.stride_vars.saturating_sub(BIT_VARS);
                h.stride_vars >= BIT_VARS
                    && !h.ports.is_empty()
                    && h.ports.iter().all(|p| {
                        p.val_words.len() == t.columns()
                            && p.addr_word.is_some() == t.indexed
                            && p.en_word < words
                            && p.coord_words().all(|x| x < words)
                    })
                    && segs.get(h.seg.0).is_some_and(|seg| seg.vars >= h.lane_vars + h.stride_vars)
                    && segs.get(h.ptr_seg.0).is_some_and(|seg| seg.vars == h.ptr_seg_vars())
                    && h.ptr_seg != h.seg
                    && !t.has_seg(h.ptr_seg)
                    && self.blind_seg != h.seg
                    && self.blind_seg != h.ptr_seg
            });
        if ok { Ok(()) } else { Err(PointerLinkZkError::Segment) }
    }

    /// Write every pointer word (as [`PointerLinkCo::fill_pointers`]).
    pub fn fill_pointers(&self, layout: &Layout, words: &mut [u64]) {
        fill_link_pointers(&self.target, &self.hosts, &self.widths, layout, words);
    }

    /// Fill `blind_seg` with uniform bits.
    pub fn fill_blind(&self, layout: &Layout, words: &mut [u64], rng: &mut XofRng) {
        for w in &mut words[layout.word_range(self.blind_seg)] {
            *w = rng.next_u64();
        }
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<Coins, PointerLinkZkError> {
        self.check(layout)?;
        let tg = &self.target;
        let mut desc = Vec::new();
        tg.describe(&mut desc);
        desc.push(self.blind_seg.0 as u64);
        desc.push(self.hosts.len() as u64);
        for h in &self.hosts {
            desc.extend([h.seg.0 as u64, h.lane_vars as u64, h.stride_vars as u64, h.ptr_seg.0 as u64, h.ports.len() as u64]);
            for p in &h.ports {
                desc.push(p.en_word as u64);
                desc.extend(p.coord_words().map(|x| x as u64));
            }
        }
        let bytes: Vec<u8> = desc.iter().flat_map(|x| x.to_le_bytes()).collect();
        t.absorb(LABEL, &bytes);
        let d = self.d();
        let tau_b = t.challenge_exts(BIT_VARS);
        let gamma = t.challenge_exts(tg.coords());
        let (mut tau, mut mu, mut alpha) = (vec![], vec![], vec![]);
        for h in &self.hosts {
            tau.push(t.challenge_exts(h.lane_vars));
            mu.push(t.challenge_exts(h.ports.len()));
            alpha.push(t.challenge_exts(h.ports.len() * d));
        }
        let s = t.challenge_exts(tg.entry_vars());
        let lambda = t.challenge_ext();
        let sigma = t.challenge_exts(BLIND_CHUNK_VARS);
        Ok(Coins { tau_b, gamma, tau, mu, alpha, s, lambda, sigma })
    }

    /// The claim of the link sum-check: `lambda sum_{k,p,i} alpha_kpi pi_{w_i}(s_i)`.
    fn link_claim(&self, coins: &Coins) -> BinExt {
        let d = self.d();
        let pis: Vec<BinExt> =
            (0..d).map(|i| mirror_pi(&coins.s[self.chunk_shift(i)..self.chunk_shift(i) + self.widths[i]])).collect();
        let mut acc = BinExt::ZERO;
        for (k, h) in self.hosts.iter().enumerate() {
            for p in 0..h.ports.len() {
                for (i, &pi) in pis.iter().enumerate() {
                    acc ^= coins.alpha[k][p * d + i] * pi;
                }
            }
        }
        coins.lambda * acc
    }

    /// Host `k`'s summand without the weight `E_k (1 + b)`, from its per-port table values (the
    /// layout of [`Self::per_port`]), the entry value `m` and `c0 = eq(r, 0)`.
    fn host_bracket(&self, coins: &Coins, k: usize, v: &[BinExt], m: BinExt, c0: BinExt) -> BinExt {
        let (nc, d, pp) = (self.target.coords(), self.d(), self.per_port());
        let mut acc = BinExt::ZERO;
        let mut oh = BinExt::ZERO;
        for p in 0..self.hosts[k].ports.len() {
            let t = &v[p * pp..(p + 1) * pp];
            let val = t[1..1 + nc].iter().zip(&coins.gamma).fold(BinExt::ZERO, |a, (&x, &g)| a ^ (g * x));
            let prod = t[1 + nc..1 + nc + d].iter().fold(BinExt::ONE, |a, &x| a * x);
            acc ^= coins.mu[k][p] * t[0] * ((prod * m) ^ (c0 * val));
            for i in 0..d {
                oh ^= coins.alpha[k][p * d + i] * t[1 + nc + d + i] * t[1 + nc + 2 * d + i];
            }
        }
        acc ^ (c0 * coins.lambda * oh)
    }

    /// The eq points of the three chunk families of chunk `i`: `r_i`, `s_i`, `1 + s_i`.
    fn chunk_points(&self, i: usize, r: &[BinExt], s: &[BinExt]) -> [Vec<BinExt>; 3] {
        let rng = self.chunk_shift(i)..self.chunk_shift(i) + self.widths[i];
        [r[rng.clone()].to_vec(), s[rng.clone()].to_vec(), s[rng].iter().map(|&x| BinExt::ONE ^ x).collect()]
    }

    /// `M~` without the target columns: `gamma_a idx~(r)` for an indexed target.
    fn idx_term(&self, coins: &Coins, eq_b: &[BinExt], r: &[BinExt]) -> BinExt {
        if !self.target.indexed {
            return BinExt::ZERO;
        }
        let idx = r.iter().enumerate().fold(BinExt::ZERO, |acc, (b, &x)| acc ^ (eq_b[b] * x));
        coins.gamma[self.target.columns()] * idx
    }

    /// The linear forms of the finals (data parts at the link's point, then the blinding chunks),
    /// each weighted by `beta^i`, and their combination `sum_i beta^i final_i`.
    #[allow(clippy::too_many_arguments)]
    fn forms(
        &self,
        layout: &Layout,
        coins: &Coins,
        point: &[BinExt],
        finals: &[BinExt],
        beta: BinExt,
    ) -> (Vec<Form>, BinExt) {
        let tg = &self.target;
        let (w, d, nc, lv) = (tg.entry_vars(), self.d(), tg.coords(), self.lane_vars());
        let r = &point[..w];
        let rho = &point[w..w + lv];
        let rho_b = point[w + lv];
        let data = BinExt::ONE ^ rho_b;
        let c_t = rho_b * eq_at_index(r, 0);
        let c_h = rho_b * eq_at_index(rho, 0);
        let bv = layout.segment(self.blind_seg).vars;
        let mut forms = Vec::new();
        let mut g = BinExt::ONE;
        let mut target = BinExt::ZERO;
        let mut idx = 0usize;
        let mut push = |forms: &mut Vec<Form>, seg: SegId, local: Vec<BinExt>, c_blind: BinExt, g: &mut BinExt, idx: &mut usize| {
            forms.push(Form { seg, local, coeff: *g * data });
            let blind_local: Vec<BinExt> =
                coins.sigma.iter().copied().chain(bits_point(*idx, bv - BLIND_CHUNK_VARS)).collect();
            forms.push(Form { seg: self.blind_seg, local: blind_local, coeff: *g * c_blind });
            target ^= *g * finals[*idx];
            *g *= beta;
            *idx += 1;
        };
        for part in &tg.parts {
            let tvars = layout.segment(part.seg).vars;
            for c in 0..part.columns.len() {
                let local = part.column_point(tvars, c, &coins.tau_b, &r[..part.entry_vars]);
                push(&mut forms, part.seg, local, c_t, &mut g, &mut idx);
            }
        }
        let zero_bits = vec![BinExt::ZERO; BIT_VARS];
        for h in &self.hosts {
            let hv = layout.segment(h.seg).vars;
            let wv = h.stride_vars - BIT_VARS;
            let rho_k = &rho[..h.lane_vars];
            let host_at = |bits: &[BinExt], word: usize| -> Vec<BinExt> {
                bits.iter()
                    .copied()
                    .chain(bits_point(word, wv))
                    .chain(rho_k.iter().copied())
                    .chain(std::iter::repeat_n(BinExt::ZERO, hv - h.lane_vars - h.stride_vars))
                    .collect()
            };
            let pv = h.port_vars();
            for (p, port) in h.ports.iter().enumerate() {
                push(&mut forms, h.seg, host_at(&zero_bits, port.en_word), c_h, &mut g, &mut idx);
                for word in port.coord_words() {
                    push(&mut forms, h.seg, host_at(&coins.tau_b, word), c_h, &mut g, &mut idx);
                }
                for fam in 0..3 {
                    for i in 0..d {
                        let (wi, off) = (self.widths[i], self.chunk_offset(i));
                        let x = self.chunk_points(i, r, &coins.s)[fam].clone();
                        let local: Vec<BinExt> = x
                            .into_iter()
                            .chain(bits_point(off >> wi, BIT_VARS - wi))
                            .chain(bits_point(p, pv))
                            .chain(rho_k.iter().copied())
                            .collect();
                        push(&mut forms, h.ptr_seg, local, c_h, &mut g, &mut idx);
                    }
                }
            }
        }
        debug_assert_eq!(idx, finals.len());
        debug_assert_eq!(nc, self.target.coords());
        (forms, target)
    }

    /// Reject a point whose blinding coefficients vanish or whose `eq(sigma, .)` does not span.
    fn check_blinding(&self, coins: &Coins, point: &[BinExt]) -> Result<(), PointerLinkZkError> {
        let (w, lv) = (self.target.entry_vars(), self.lane_vars());
        let rho_b = point[w + lv];
        if rho_b == BinExt::ZERO
            || eq_at_index(&point[..w], 0) == BinExt::ZERO
            || eq_at_index(&point[w..w + lv], 0) == BinExt::ZERO
            || !eq_spans_gf320(&coins.sigma)
        {
            return Err(PointerLinkZkError::Blinding);
        }
        Ok(())
    }

    fn mask_shapes(&self, layout: &Layout) -> Vec<Vec<usize>> {
        vec![self.link_degrees(), vec![2; layout.bit_vars() + 1]]
    }
}

/// The link sum-check's witness (module docs): the entry phase on `access` and `M`, the lane
/// phase on each host's tables (ragged), and the `b` round on the blinding values.
struct LinkOracle<'a> {
    co: &'a PointerLinkZkCo,
    coins: &'a Coins,
    /// The table's data words (each part's columns are read at `r_<w_k` for the finals).
    layout: &'a Layout,
    words: &'a [u64],
    round: usize,
    /// Entry phase: `access`, the pairs where it can be nonzero (round 0), and `M`: read from the
    /// words in round 0 and materialized folded at `r_0` ([`EntryWords::fold0`]).
    access: Vec<BinExt>,
    pairs: Vec<usize>,
    entries: EntryWords<'a>,
    m: Vec<BinExt>,
    /// After the entry phase: `T_kc~(r_<w_k)` (part-major) and the part selectors at `r`.
    t_r: Vec<BinExt>,
    sel: Vec<BinExt>,
    /// `K`, the sum over lanes of the `eq(j, 0)` part, and `eq(r_<t, 0)`.
    k_const: BinExt,
    c0: BinExt,
    /// Per host: `E_k`, then per port the tables of [`PointerLinkZkCo::per_port`].
    hosts: Vec<Vec<Vec<BinExt>>>,
    /// Per host and port: the pointer words of every lane (the `r` chunk tables are built from them
    /// once `r` is known).
    ptr_words: Vec<Vec<Vec<u64>>>,
    /// `eq(rho_<t, 0)` over the lane rounds so far.
    ez: BinExt,
    /// Blinding values `B_i`, in the order of the finals.
    blind: Vec<BinExt>,
    /// After the entry phase: `M~(r)` and `gamma_a idx~(r)`.
    m_r: BinExt,
    idx_r: BinExt,
    /// The entry challenges bound so far.
    point_r: Vec<BinExt>,
    finals: Vec<BinExt>,
}

impl LinkOracle<'_> {
    /// `sum_j access(j) M(j)` at the nodes `0, 1, x_2` from its pair products: in round 0 over the
    /// touched pairs and the words ([`EntryWords::round0`]), later in one SIMD pass.
    fn entry_round(&self) -> Vec<BinExt> {
        let x2 = BinExt::domain_node(2);
        let sums = if self.round == 0 { self.entries.round0(&self.access, &self.pairs) } else { pair_products(&self.access, &self.m) };
        let [s0, s1, _] = sums;
        let s2 = at_node2(sums);
        let kc = self.k_const * self.c0;
        vec![s0 ^ kc, s1, s2 ^ (kc * (BinExt::ONE ^ x2))]
    }

    fn lane_round(&self, t: usize, degree: usize) -> Vec<BinExt> {
        let xs = nodes(degree);
        let mut out = vec![BinExt::ZERO; degree + 1];
        for (k, tabs) in self.hosts.iter().enumerate() {
            let lanes = self.co.hosts[k].lane_vars;
            if t < lanes {
                let half = tabs[0].len() / 2;
                let part = par::fold_range(
                    half,
                    64,
                    || vec![BinExt::ZERO; degree + 1],
                    |mut acc, j| {
                        let mut vals = vec![BinExt::ZERO; tabs.len()];
                        for (xi, &x) in xs.iter().enumerate() {
                            for (q, tab) in tabs.iter().enumerate() {
                                vals[q] = lerp(tab[2 * j], tab[2 * j + 1], x);
                            }
                            acc[xi] ^= vals[0] * self.co.host_bracket(self.coins, k, &vals[1..], self.m_r, self.c0);
                        }
                        acc
                    },
                    |mut x, y| {
                        x.iter_mut().zip(y).for_each(|(a, b)| *a ^= b);
                        x
                    },
                );
                out.iter_mut().zip(part).for_each(|(a, b)| *a ^= b);
            } else {
                let vals: Vec<BinExt> = tabs.iter().map(|tab| tab[0]).collect();
                let sv = vals[0] * self.co.host_bracket(self.coins, k, &vals[1..], self.m_r, self.c0);
                for (o, &x) in out.iter_mut().zip(&xs) {
                    *o ^= sv * (BinExt::ONE ^ x);
                }
            }
        }
        out
    }

    /// Part `k` column `c`'s value at node `x` of the `b` round (`kc` part-major).
    fn target_at(&self, kc: usize, x: BinExt) -> BinExt {
        ((BinExt::ONE ^ x) * self.t_r[kc]) ^ (x * self.c0 * self.blind[kc])
    }

    /// `M(X)` and host `k`'s table values at node `x` of the `b` round.
    fn b_values(&self, x: BinExt) -> (BinExt, Vec<Vec<BinExt>>) {
        let ncol = self.co.target.columns();
        let one_x = BinExt::ONE ^ x;
        let mut m = self.idx_r;
        for (k, &sk) in self.sel.iter().enumerate() {
            let part = (0..ncol).fold(BinExt::ZERO, |acc, c| acc ^ (self.coins.gamma[c] * self.target_at(k * ncol + c, x)));
            m ^= sk * part;
        }
        let mut idx = self.t_r.len();
        let vals = self
            .hosts
            .iter()
            .map(|tabs| {
                let mut v = Vec::with_capacity(tabs.len());
                v.push(one_x * tabs[0][0]);
                for tab in &tabs[1..] {
                    v.push((one_x * tab[0]) ^ (x * self.ez * self.blind[idx]));
                    idx += 1;
                }
                v
            })
            .collect();
        (m, vals)
    }

    fn b_round(&self, degree: usize) -> Vec<BinExt> {
        nodes(degree)
            .into_iter()
            .map(|x| {
                let (m, vals) = self.b_values(x);
                vals.iter()
                    .enumerate()
                    .fold(BinExt::ZERO, |acc, (k, v)| acc ^ (v[0] * self.co.host_bracket(self.coins, k, &v[1..], m, self.c0)))
            })
            .collect()
    }

    /// Build the `r` chunk tables once the entry phase is bound.
    fn start_lanes(&mut self, r: &[BinExt]) {
        let co = self.co;
        let (nc, d, pp) = (co.target.coords(), co.d(), co.per_port());
        let er: Vec<Vec<BinExt>> = (0..d).map(|i| eq_table(&co.chunk_points(i, r, &self.coins.s)[0])).collect();
        for (k, tabs) in self.hosts.iter_mut().enumerate() {
            for (p, words) in self.ptr_words[k].iter().enumerate() {
                for i in 0..d {
                    let (off, wi) = (co.chunk_offset(i), co.widths[i]);
                    tabs[1 + p * pp + 1 + nc + i] = words.iter().map(|&pw| compress(&er[i], (pw >> off) & chunk_mask(wi))).collect();
                }
            }
        }
        self.m_r = self.m[0];
        let ncol = co.target.columns();
        self.sel = co.target.part_selectors(r);
        self.t_r = co
            .target
            .parts
            .iter()
            .flat_map(|p| column_values(self.layout, self.words, p, r, &self.entries.eq_b))
            .collect();
        let mut cols_r = BinExt::ZERO;
        for (k, &sk) in self.sel.iter().enumerate() {
            cols_r ^= sk * (0..ncol).fold(BinExt::ZERO, |acc, c| acc ^ (self.coins.gamma[c] * self.t_r[k * ncol + c]));
        }
        self.idx_r = self.m_r ^ cols_r;
    }
}

impl RoundOracle for LinkOracle<'_> {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        let (w, lv) = (self.co.target.entry_vars(), self.co.lane_vars());
        if self.round < w {
            self.entry_round()
        } else if self.round < w + lv {
            self.lane_round(self.round - w, degree)
        } else {
            self.b_round(degree)
        }
    }

    fn bind(&mut self, x: BinExt) {
        let (w, lv) = (self.co.target.entry_vars(), self.co.lane_vars());
        if self.round < w {
            if self.round == 0 {
                self.access = fold_pairs_sparse(&self.access, &self.pairs, x);
                self.m = self.entries.fold0(x);
            } else {
                self.access = fold(&self.access, x);
                self.m = fold(&self.m, x);
            }
            self.c0 *= BinExt::ONE ^ x;
            self.point_r.push(x);
            self.round += 1;
            if self.round == w {
                let r = core::mem::take(&mut self.point_r);
                self.start_lanes(&r);
                self.point_r = r;
            }
            return;
        }
        if self.round < w + lv {
            let t = self.round - w;
            for (k, tabs) in self.hosts.iter_mut().enumerate() {
                if t < self.co.hosts[k].lane_vars {
                    for tab in tabs.iter_mut() {
                        *tab = fold(tab, x);
                    }
                } else {
                    tabs[0][0] *= BinExt::ONE ^ x;
                }
            }
            self.ez *= BinExt::ONE ^ x;
            self.round += 1;
            return;
        }
        let (_, vals) = self.b_values(x);
        self.finals = (0..self.t_r.len())
            .map(|kc| self.target_at(kc, x))
            .chain(vals.into_iter().flat_map(|v| v.into_iter().skip(1)))
            .collect();
        self.round += 1;
    }
}

/// The linear sum-check's weight as explicit word entries over a few 64-bit profiles.
struct LinearWeights {
    profiles: Vec<[BinExt; 64]>,
    entries: Vec<(usize, usize, BinExt)>,
}

impl LinearWeights {
    fn new(layout: &Layout, forms: &[Form]) -> Self {
        let mut profiles: Vec<[BinExt; 64]> = Vec::new();
        let mut entries = Vec::new();
        for f in forms {
            let prof: [BinExt; 64] = eq_table(&f.local[..BIT_VARS]).try_into().expect("six bit variables");
            let pid = profiles.iter().position(|p| p == &prof).unwrap_or_else(|| {
                profiles.push(prof);
                profiles.len() - 1
            });
            let word_part = &f.local[BIT_VARS..];
            let mut fixed = 0usize;
            let mut free = Vec::new();
            let mut free_vals = Vec::new();
            for (t, &x) in word_part.iter().enumerate() {
                if x == BinExt::ONE {
                    fixed |= 1 << t;
                } else if x != BinExt::ZERO {
                    free.push(t);
                    free_vals.push(x);
                }
            }
            let off = layout.segment(f.seg).offset >> BIT_VARS;
            for (q, e) in eq_table(&free_vals).into_iter().enumerate() {
                let word = free.iter().enumerate().fold(fixed, |acc, (bi, &t)| acc | (((q >> bi) & 1) << t));
                entries.push((off + word, pid, f.coeff * e));
            }
        }
        Self { profiles, entries }
    }
}

impl WordWeights for LinearWeights {
    fn profiles(&self) -> &[[BinExt; 64]] {
        &self.profiles
    }

    fn pieces(&self) -> usize {
        self.entries.len().div_ceil(PIECE)
    }

    fn visit(&self, piece: usize, mut f: impl FnMut(usize, usize, BinExt)) {
        for &(w, p, c) in &self.entries[piece_range(piece, PIECE, self.entries.len())] {
            f(w, p, c);
        }
    }
}

/// `W~(z)` of the linear sum-check: the forms at the data half of the table point `z`.
fn weight_at(layout: &Layout, forms: &[Form], z: &[BinExt]) -> BinExt {
    let n = z.len();
    let data = forms.iter().fold(BinExt::ZERO, |acc, f| acc ^ (f.coeff * eq_eval(&layout.lift(f.seg, &f.local), &z[..n - 1])));
    data * (BinExt::ONE ^ z[n - 1])
}

impl PointerLinkZkCo {
    /// The expected final value of the link sum-check from the finals.
    fn link_final(&self, coins: &Coins, point: &[BinExt], finals: &[BinExt]) -> BinExt {
        let (w, lv, pp) = (self.target.entry_vars(), self.lane_vars(), self.per_port());
        let r = &point[..w];
        let rho = &point[w..w + lv];
        let rho_b = point[w + lv];
        let ncol = self.target.columns();
        let c0 = eq_at_index(r, 0);
        let eq_b = eq_table(&coins.tau_b);
        let mut m = self.idx_term(coins, &eq_b, r);
        for (k, &sk) in self.target.part_selectors(r).iter().enumerate() {
            m ^= sk * (0..ncol).fold(BinExt::ZERO, |acc, c| acc ^ (coins.gamma[c] * finals[k * ncol + c]));
        }
        let mut off = self.target.parts.len() * ncol;
        let mut acc = BinExt::ZERO;
        for (k, h) in self.hosts.iter().enumerate() {
            let len = h.ports.len() * pp;
            let e = eq_eval(&coins.tau[k], &rho[..h.lane_vars]) * eq_at_index(&rho[h.lane_vars..], 0) * (BinExt::ONE ^ rho_b);
            acc ^= e * self.host_bracket(coins, k, &finals[off..off + len], m, c0);
            off += len;
        }
        acc
    }
}

impl ZkCoProver for PointerLinkZkCo {
    type Proof = PointerLinkZkProof;
    type Error = PointerLinkZkError;

    fn mask_degrees(&self, layout: &Layout) -> Vec<Vec<usize>> {
        self.mask_shapes(layout)
    }

    fn prove_zk(
        &self,
        table: &ZkBits<'_>,
        masks: &[Char2Mask],
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<ZkProved<PointerLinkZkProof>, PointerLinkZkError> {
        let [link_mask, lin_mask] = masks else { return Err(PointerLinkZkError::ProofShape) };
        let layout = table.layout;
        let coins = self.bind(layout, t)?;
        let tg = &self.target;
        let (w, d, nc, pp) = (tg.entry_vars(), self.d(), tg.coords(), self.per_port());
        let words = table.data_words;
        let eq_b = eq_table(&coins.tau_b);
        let lut_b = scaled_lut(&eq_b, BinExt::ONE);
        let es: Vec<[Vec<BinExt>; 2]> = (0..d)
            .map(|i| {
                let [_, s, s1] = self.chunk_points(i, &vec![BinExt::ZERO; w], &coins.s);
                [eq_table(&s), eq_table(&s1)]
            })
            .collect();

        // Host tables, `access` and `K`; no branch on `en` or on a pointer changes what is sent.
        let mut access = vec![BinExt::ZERO; 1 << w];
        let mut touched = Vec::new();
        let mut k_const = BinExt::ZERO;
        let mut hosts = Vec::with_capacity(self.hosts.len());
        let mut ptr_words = Vec::with_capacity(self.hosts.len());
        for (k, h) in self.hosts.iter().enumerate() {
            let lanes = 1usize << h.lane_vars;
            let host = &words[layout.word_range(h.seg)];
            let ptrs = &words[layout.word_range(h.ptr_seg)];
            let (lane_words, ptr_lane_words) = (1usize << (h.stride_vars - BIT_VARS), 1usize << h.port_vars());
            let e = eq_table(&coins.tau[k]);
            let mut tabs = vec![vec![BinExt::ZERO; lanes]; 1 + h.ports.len() * pp];
            let mut pws = vec![vec![0u64; lanes]; h.ports.len()];
            for lane in 0..lanes {
                let lw = &host[lane * lane_words..(lane + 1) * lane_words];
                for (p, port) in h.ports.iter().enumerate() {
                    let b = 1 + p * pp;
                    // Bit 0 only: see the module's **Enables**.
                    let en = lw[port.en_word] & 1 == 1;
                    tabs[b][lane] = BinExt::from_bit(en);
                    let mut val = BinExt::ZERO;
                    for (c, x) in port.coord_words().enumerate() {
                        let v = lut_b.eval(lw[x]);
                        tabs[b + 1 + c][lane] = v;
                        val ^= coins.gamma[c] * v;
                    }
                    let pw = ptrs[lane * ptr_lane_words + p];
                    pws[p][lane] = pw;
                    let mut oh = BinExt::ZERO;
                    for (i, [e_s, e_s1]) in es.iter().enumerate() {
                        let chunk = (pw >> self.chunk_offset(i)) & chunk_mask(self.widths[i]);
                        let (a, a1) = (compress(e_s, chunk), compress(e_s1, chunk));
                        tabs[b + 1 + nc + d + i][lane] = a;
                        tabs[b + 1 + nc + 2 * d + i][lane] = a1;
                        oh ^= coins.alpha[k][p * d + i] * a * a1;
                    }
                    k_const ^= e[lane] * coins.lambda * oh;
                    if en {
                        let weight = e[lane] * coins.mu[k][p];
                        k_const ^= weight * val;
                        let mut sigmas = vec![0usize];
                        for i in 0..d {
                            let (wi, shift) = (self.widths[i], self.chunk_shift(i));
                            let chunk = (pw >> self.chunk_offset(i)) & chunk_mask(wi);
                            let set: Vec<usize> = (0..1usize << wi).filter(|&v| (chunk >> v) & 1 == 1).collect();
                            sigmas = sigmas.iter().flat_map(|&s| set.iter().map(move |&v| s | (v << shift))).collect();
                        }
                        for s in sigmas {
                            access[s] ^= weight;
                            touched.push(s);
                        }
                    }
                }
            }
            tabs[0] = e;
            hosts.push(tabs);
            ptr_words.push(pws);
        }

        // Entry tables.
        let entries = EntryWords::new(tg, layout, words, &coins.gamma, &eq_b);

        // Blinding values: chunk `i` of `blind_seg` at `sigma`.
        let n_finals = Self::count_finals(tg, &self.hosts, d);
        let blind_words = &words[layout.word_range(self.blind_seg)];
        let (eq_lo, eq_hi) = (eq_table(&coins.sigma[..BIT_VARS]), eq_table(&coins.sigma[BIT_VARS..]));
        let chunk_words = 1usize << (BLIND_CHUNK_VARS - BIT_VARS);
        let blind: Vec<BinExt> = (0..n_finals)
            .map(|i| {
                (0..chunk_words).fold(BinExt::ZERO, |acc, wd| acc ^ (eq_hi[wd] * compress(&eq_lo, blind_words[i * chunk_words + wd])))
            })
            .collect();

        let mut oracle = LinkOracle {
            co: self,
            coins: &coins,
            layout,
            words,
            round: 0,
            access,
            pairs: touched_pairs(touched),
            entries,
            m: Vec::new(),
            t_r: Vec::new(),
            sel: Vec::new(),
            k_const,
            c0: BinExt::ONE,
            hosts,
            ptr_words,
            ez: BinExt::ONE,
            blind,
            m_r: BinExt::ZERO,
            idx_r: BinExt::ZERO,
            point_r: Vec::with_capacity(w),
            finals: Vec::new(),
        };
        let (link, point) = zk_sumcheck::prove(self.link_claim(&coins), &mut oracle, &self.link_degrees(), link_mask, LABEL_LINK, t);
        let finals = core::mem::take(&mut oracle.finals);
        drop(oracle);
        t.absorb_ext(LABEL_FINALS, &finals);
        self.check_blinding(&coins, &point)?;

        let beta = t.challenge_ext();
        let (forms, lin_claim) = self.forms(layout, &coins, &point, &finals, beta);
        let bits = PackedBits::with_tail(words, words.len(), table.blind_prefix, 2 * words.len());
        let mut lin_oracle = WordStreamOracle::new(bits, LinearWeights::new(layout, &forms));
        let n = layout.bit_vars() + 1;
        let (linear, z) = zk_sumcheck::prove(lin_claim, &mut lin_oracle, &vec![2; n], lin_mask, LABEL_LINEAR, t);
        let value = lin_oracle.final_m();
        t.absorb_ext(LABEL_VALUE, &[value]);

        let queries = vec![
            MaskQueries { point, evals: link.mask_evals.clone() },
            MaskQueries { point: z.clone(), evals: linear.mask_evals.clone() },
        ];
        let claim = ZkClaim { point: z, value, blind: Blinding::Table };
        Ok((PointerLinkZkProof { link, finals, linear, value }, vec![claim], queries))
    }
}

impl ZkCoVerifier for PointerLinkZkCo {
    type Proof = PointerLinkZkProof;
    type Error = PointerLinkZkError;

    fn mask_degrees(&self, layout: &Layout) -> Vec<Vec<usize>> {
        self.mask_shapes(layout)
    }

    fn verify_zk(
        &self,
        layout: &Layout,
        proof: &PointerLinkZkProof,
        t: &mut BinTranscript,
    ) -> Result<(Vec<ZkClaim>, Vec<MaskQueries>), PointerLinkZkError> {
        let coins = self.bind(layout, t)?;
        if proof.finals.len() != Self::count_finals(&self.target, &self.hosts, self.d()) {
            return Err(PointerLinkZkError::ProofShape);
        }
        let (point, reduced, q_link) =
            zk_sumcheck::verify(self.link_claim(&coins), &proof.link, &self.link_degrees(), LABEL_LINK, t)
                .ok_or(PointerLinkZkError::ProofShape)?;
        t.absorb_ext(LABEL_FINALS, &proof.finals);
        self.check_blinding(&coins, &point)?;
        if reduced != self.link_final(&coins, &point, &proof.finals) {
            return Err(PointerLinkZkError::LinkFinal);
        }

        let beta = t.challenge_ext();
        let (forms, lin_claim) = self.forms(layout, &coins, &point, &proof.finals, beta);
        let n = layout.bit_vars() + 1;
        let (z, reduced, q_lin) =
            zk_sumcheck::verify(lin_claim, &proof.linear, &vec![2; n], LABEL_LINEAR, t).ok_or(PointerLinkZkError::ProofShape)?;
        t.absorb_ext(LABEL_VALUE, &[proof.value]);
        if reduced != weight_at(layout, &forms, &z) * proof.value {
            return Err(PointerLinkZkError::LinearFinal);
        }
        Ok((vec![ZkClaim { point: z, value: proof.value, blind: Blinding::Table }], vec![q_link, q_lin]))
    }
}

#[cfg(test)]
mod tests;
