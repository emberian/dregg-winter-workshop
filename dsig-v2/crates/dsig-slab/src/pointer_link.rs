//! Pointer link ([`PointerLinkCo`]): lookups from the rows of host segments into a committed
//! target through committed one-hot pointers, with no bus, no bridge segment and no query table.
//!
//! This is the lookup link of Hotwire (Dao, Thaler, Wambsgans, ePrint 2026/3226, sections 4 and
//! 5.2) on the slab.
//!
//! A *target* ([`LinkTarget`]) is a segment of `2^w` record slots of `2^s` bits: entry `j`'s
//! column `c` is the 64-bit word at bit `base_c + (j << s)`. The write-once arena is `s = 6` with
//! one column; the one-block Keccak sponge is `s = 11` with the 8 input words of an instance's
//! `Input` state and the 4 digest words of its `Output` (the upper half of the segment) as
//! columns. An *indexed* target also has the public address column `idx(j) = j`.
//!
//! A *host* ([`LinkHost`]) is a segment of `2^lane_vars` lanes of `2^(stride_vars - 6)` words
//! (`(lane << stride_vars) | (word << 6) | b`), such as a region of the semantic zkVM, with
//! *ports* ([`LinkPort`]): an `en` word, one value word per column, and for an indexed target an
//! `addr` word. A port is enabled when bit 0 of its `en` word is 1, and then claims that some
//! entry `j` (`= addr` for an indexed target) has those column values. A lookup has no coverage
//! condition: an entry may be read by any number of ports, or by none.
//!
//! Each host has a pointer segment beside it, `(lane << (6 + port_vars)) | (port << 6) | b`: one
//! word per lane and port holding the pointer `sigma` packed as `d` one-hot chunks. Chunk `i`
//! covers bits `s_i .. s_i + w_i` of `sigma` (low chunk first) and occupies bits
//! `o_i .. o_i + 2^w_i` of the word, with widths non-increasing so each `o_i` is a multiple of
//! `2^w_i` ([`PointerLinkCo::chunk_widths`]); bits past the last chunk are not part of the
//! pointer and nothing reads them. With `e_i~(x, u)` the extension of chunk `i` of
//! row `u`, `prod_i e_i~(r_i, u) = eq(r, sigma(u))` whenever every chunk is one-hot.
//!
//! Protocol, after the commitment. Challenges: `tau_b` (6 bit variables), and `gamma_c` per
//! column and `gamma_a` for the address, which compress a port's coordinates to
//! `V(u) = sum_c gamma_c val_c,tau(u) + gamma_a addr_tau(u)` with `x_tau = sum_b eq(tau_b, b) x_b`,
//! and entry `j` to `M(j) = sum_c gamma_c T_c,tau(j) + gamma_a idx_tau(j)` (no `gamma_a` terms
//! for a target that is not indexed); per host a row point `tau_k` and per port a weight `mu`;
//! per chunk a mirror weight `alpha`. Then:
//!
//! 1. The prover sends `rv = sum_{k,u,p} eq(tau_k, u) mu_p en_p(u) V_p(u)`.
//! 2. *Index side*, degree 2 over the `w` entry variables:
//!    `sum_j access(j) M(j) = rv`, `access(j) = sum_{k,u,p} eq(tau_k, u) mu_p en_p(u) [sigma_p(u) = j]`.
//!    It ends at `r`; the prover sends every `T_c,tau~(r)` (claims on the target) and
//!    `access~(r)`; the verifier computes `idx_tau~(r) = sum_{b < w} eq(tau_b, b) r_b`.
//! 3. *Row side*, per host, degree `max(d + 2, 3)` over its lane variables. The prover sends every
//!    host's shares `access_k` and `rv_k` (they must add up to `access~(r)` and `rv`); only then
//!    are `lambda` and `lambda2` drawn (drawn earlier they let the prover shift `access` and `rv`
//!    against each other and forge any lookup), and for each host
//!
//!        sum_u eq(tau_k, u) [ sum_p mu_p en_p (prod_i e_pi~(r_i) + lambda2 V_p)
//!                             + lambda sum_{p,i} alpha_pi e_pi~(r_i) e_pi~(1 + r_i) ]
//!          = access_k + lambda2 rv_k + lambda sum_{p,i} alpha_pi pi_{w_i}(r_i)
//!
//!    with `pi_w(x) = prod_h x_h (1 + x_h)`. The `lambda` part is the batched mirror one-hot check
//!    (Lemma 4.1 of the paper, characteristic 2): `e~(X) e~(1 + X) = pi_w(X)` holds as polynomials
//!    iff `e` is one-hot, so it can be checked at the index point `r`, which is drawn after the
//!    pointers are committed and the `alpha` fixed. It asks every lane's pointers, enabled or
//!    not, to be one-hot.
//! 4. Each segment's claims share the values of one block of variables (the entry point `r` on
//!    the target, the lane point `rho` on a host or pointer segment) and differ in the others.
//!    They are batched by one degree-2 sum-check over the others into one claim per segment
//!    ([`fold_shared`]).
//!
//! If every claim is true, every enabled port's coordinates are the columns (and the address) of
//! the entry its pointer selects, up to the Schwartz-Zippel errors of the compressions, the row
//! weights and the sum-checks, each a small degree over `|BinExt| = 2^320`. The soundness argument
//! is the paper's Theorem 5.5 and Lemma 4.2 restricted to lookups (no state link).

use std::collections::HashMap;

use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::par;
use dsig_field::poly::{eq_eval, eq_table};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{prove_multivariate_with, transcript_channel, verify_rounds};

use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use crate::wiring::codec::{Reader, Writer};

pub(crate) const BIT_VARS: usize = 6;
const LABEL: &[u8] = b"dsig-spine/pointer-link/v2";
const LABEL_RV: &[u8] = b"dsig-spine/pointer-link/rv";
const LABEL_INDEX: &[u8] = b"dsig-spine/pointer-link/index";
const LABEL_INDEX_FINALS: &[u8] = b"dsig-spine/pointer-link/index-finals";
const LABEL_SHARES: &[u8] = b"dsig-spine/pointer-link/shares";
const LABEL_ROW: &[u8] = b"dsig-spine/pointer-link/row";
const LABEL_ROW_FINALS: &[u8] = b"dsig-spine/pointer-link/row-finals";
const LABEL_BATCH: &[u8] = b"dsig-spine/pointer-link/batch";
const LABEL_BATCH_FINAL: &[u8] = b"dsig-spine/pointer-link/batch-final";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PointerLinkError {
    /// Bad parameters, or a segment of the wrong size.
    Segment,
    ProofShape,
    /// The index sum-check does not end at `access~(r) M~(r)`.
    IndexFinal,
    /// The hosts' shares do not add up to the index side's values.
    Shares,
    /// A row sum-check does not end at its summand of the sent values.
    RowFinal,
    /// A claim batch does not end at `W~(x) m~(x)`.
    BatchFinal,
}

/// A committed table of `2^entry_vars` records of `2^slot_vars` bits; see the module docs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkTarget {
    pub seg: SegId,
    /// `w`: entries, and bits of a pointer.
    pub entry_vars: usize,
    /// `s`: bits of a record slot (`>= 6`).
    pub slot_vars: usize,
    /// Bit offset of each column's word for entry 0 (64-aligned, inside a slot, with no bit in
    /// the entry variables).
    pub columns: Vec<usize>,
    /// Ports also carry an address coordinate, matched against `idx(j) = j`.
    pub indexed: bool,
}

impl LinkTarget {
    /// `2^entry_vars` 64-bit words, addressed by their index: the write-once arena.
    pub fn words(seg: SegId, entry_vars: usize) -> Self {
        Self { seg, entry_vars, slot_vars: BIT_VARS, columns: vec![0], indexed: true }
    }

    pub(crate) fn coords(&self) -> usize {
        self.columns.len() + usize::from(self.indexed)
    }

    /// Word index of column `c` of entry `j` inside the segment.
    pub(crate) fn word_of(&self, c: usize, j: usize) -> usize {
        (self.columns[c] >> BIT_VARS) + (j << (self.slot_vars - BIT_VARS))
    }
}

/// One port of a host lane: word indices of the lane.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkPort {
    pub en_word: usize,
    /// Present exactly when the target is indexed.
    pub addr_word: Option<usize>,
    /// One per column of the target.
    pub val_words: Vec<usize>,
}

impl LinkPort {
    /// A port of an indexed one-column target (the arena): `(en, addr, val)`.
    pub fn indexed(en_word: usize, addr_word: usize, val_word: usize) -> Self {
        Self { en_word, addr_word: Some(addr_word), val_words: vec![val_word] }
    }

    /// The coordinate words in the order of the row tables: the columns, then the address.
    pub(crate) fn coord_words(&self) -> impl Iterator<Item = usize> + '_ {
        self.val_words.iter().copied().chain(self.addr_word)
    }
}

/// A host segment, its pointer segment and its ports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkHost {
    pub seg: SegId,
    pub lane_vars: usize,
    /// `6 + word_vars` of one lane.
    pub stride_vars: usize,
    pub ptr_seg: SegId,
    pub ports: Vec<LinkPort>,
}

impl LinkHost {
    /// Word variables of one lane of the pointer segment.
    pub fn port_vars(&self) -> usize {
        self.ports.len().max(1).next_power_of_two().trailing_zeros() as usize
    }

    /// Variables of the pointer segment.
    pub fn ptr_seg_vars(&self) -> usize {
        self.lane_vars + BIT_VARS + self.port_vars()
    }

    pub(crate) fn ptr_stride(&self) -> usize {
        BIT_VARS + self.port_vars()
    }
}

/// Lookups from host ports into a target; see the module documentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PointerLinkCo {
    pub target: LinkTarget,
    pub hosts: Vec<LinkHost>,
    widths: Vec<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimBatchProof {
    pub rounds: Vec<Vec<BinExt>>,
    /// The segment's extension at the batch's point.
    pub value: BinExt,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostLinkProof {
    pub access: BinExt,
    pub rv: BinExt,
    pub row_rounds: Vec<Vec<BinExt>>,
    /// Per port: `en` at `rho`.
    pub en: Vec<BinExt>,
    /// Per port and coordinate (port-major, columns then address): the compressed word at `rho`.
    pub coords: Vec<BinExt>,
    /// Per port and chunk (port-major): `e~(r_i, rho)` and `e~(1 + r_i, rho)`.
    pub chunk: Vec<BinExt>,
    pub mirror: Vec<BinExt>,
    pub host_batch: ClaimBatchProof,
    pub ptr_batch: ClaimBatchProof,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PointerLinkProof {
    pub rv: BinExt,
    pub index_rounds: Vec<Vec<BinExt>>,
    /// `T_c,tau~(r)` per column.
    pub t_vals: Vec<BinExt>,
    pub access: BinExt,
    pub target_batch: ClaimBatchProof,
    pub hosts: Vec<HostLinkProof>,
}

fn write_batch(w: &mut Writer, b: &ClaimBatchProof) {
    w.rounds(&b.rounds);
    w.ext(b.value);
}

fn read_batch(r: &mut Reader<'_>) -> Option<ClaimBatchProof> {
    Some(ClaimBatchProof { rounds: r.rounds()?, value: r.ext()? })
}

impl PointerLinkProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::default();
        w.ext(self.rv);
        w.rounds(&self.index_rounds);
        w.u32(self.t_vals.len());
        w.exts(&self.t_vals);
        w.ext(self.access);
        write_batch(&mut w, &self.target_batch);
        w.u32(self.hosts.len());
        for h in &self.hosts {
            w.exts(&[h.access, h.rv]);
            w.rounds(&h.row_rounds);
            for v in [&h.en, &h.coords, &h.chunk, &h.mirror] {
                w.u32(v.len());
                w.exts(v);
            }
            write_batch(&mut w, &h.host_batch);
            write_batch(&mut w, &h.ptr_batch);
        }
        w.0
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let rv = r.ext()?;
        let index_rounds = r.rounds()?;
        let c = r.u32()?;
        let t_vals = r.exts(c)?;
        let access = r.ext()?;
        let target_batch = read_batch(&mut r)?;
        let n = r.u32()?;
        let mut hosts = Vec::with_capacity(n.min(64));
        for _ in 0..n {
            let (access, rv) = (r.ext()?, r.ext()?);
            let row_rounds = r.rounds()?;
            let mut vecs = Vec::with_capacity(4);
            for _ in 0..4 {
                let len = r.u32()?;
                vecs.push(r.exts(len)?);
            }
            let [en, coords, chunk, mirror]: [Vec<BinExt>; 4] = vecs.try_into().ok()?;
            let (host_batch, ptr_batch) = (read_batch(&mut r)?, read_batch(&mut r)?);
            hosts.push(HostLinkProof { access, rv, row_rounds, en, coords, chunk, mirror, host_batch, ptr_batch });
        }
        r.finish()?;
        Some(Self { rv, index_rounds, t_vals, access, target_batch, hosts })
    }
}

/// `sum_b eq(tau_b, b) x_b` over the set bits of `x`.
#[inline]
pub(crate) fn compress(eq_b: &[BinExt], mut x: u64) -> BinExt {
    let mut acc = BinExt::ZERO;
    while x != 0 {
        acc ^= eq_b[x.trailing_zeros() as usize];
        x &= x - 1;
    }
    acc
}

pub(crate) fn bits_point(value: usize, vars: usize) -> Vec<BinExt> {
    (0..vars).map(|i| BinExt::from_bit((value >> i) & 1 == 1)).collect()
}

/// The `2^w` low bits of a word.
#[inline]
pub(crate) fn chunk_mask(w: usize) -> u64 {
    if w >= 6 { u64::MAX } else { (1u64 << (1 << w)) - 1 }
}

/// `pi_w(x) = prod_h x_h (1 + x_h)`.
pub(crate) fn mirror_pi(x: &[BinExt]) -> BinExt {
    x.iter().fold(BinExt::ONE, |acc, &v| acc * v * (BinExt::ONE ^ v))
}

/// Coefficients drawn before the index side.
struct Coins {
    tau_b: Vec<BinExt>,
    /// One per coordinate: the columns, then the address if the target is indexed.
    gamma: Vec<BinExt>,
    /// Per host: row point, port weights, chunk mirror weights (port-major).
    tau: Vec<Vec<BinExt>>,
    mu: Vec<Vec<BinExt>>,
    alpha: Vec<Vec<BinExt>>,
    lambda: BinExt,
    lambda2: BinExt,
}

/// The claims on one segment of `vars` variables that share the values `shared` of the block of
/// variables `lo .. lo + shared.len()`. Each claim gives the other variables (the `lo` below the
/// block, then those above it) and a value.
struct SegClaims {
    seg: SegId,
    vars: usize,
    lo: usize,
    shared: Vec<BinExt>,
    claims: Vec<(Vec<BinExt>, BinExt)>,
}

impl SegClaims {
    fn free_vars(&self) -> usize {
        self.vars - self.shared.len()
    }

    /// The segment point of a point over the free variables.
    fn point(&self, free: &[BinExt]) -> Vec<BinExt> {
        free[..self.lo].iter().chain(&self.shared).chain(&free[self.lo..]).copied().collect()
    }

    fn weights(&self, beta: BinExt) -> Vec<BinExt> {
        let mut w = vec![BinExt::ZERO; 1 << self.free_vars()];
        let mut g = BinExt::ONE;
        for (pt, _) in &self.claims {
            for (x, e) in eq_table(pt).into_iter().enumerate() {
                w[x] ^= g * e;
            }
            g *= beta;
        }
        w
    }

    fn weight_eval(&self, beta: BinExt, x: &[BinExt]) -> BinExt {
        let mut g = BinExt::ONE;
        self.claims.iter().fold(BinExt::ZERO, |acc, (pt, _)| {
            let term = g * eq_eval(pt, x);
            g *= beta;
            acc ^ term
        })
    }

    fn target(&self, beta: BinExt) -> BinExt {
        self.claims.iter().rev().fold(BinExt::ZERO, |acc, (_, v)| (acc * beta) ^ *v)
    }
}

/// `m(x) = sum_j eq(shared, j) bit(x_low | j << lo | x_high << (lo + k))` over the free variables
/// `x = x_low | x_high << lo` of a segment: one pass over its bits.
fn fold_shared(seg: &[u64], g: &SegClaims) -> Vec<BinExt> {
    let (lo, k) = (g.lo, g.shared.len());
    let eq_s = eq_table(&g.shared);
    let bit = |pos: usize| (seg[pos >> 6] >> (pos & 63)) & 1 == 1;
    let mut m = vec![BinExt::ZERO; 1 << g.free_vars()];
    par::for_each_chunk_mut(&mut m, 1 << 10, |off, part| {
        for (i, out) in part.iter_mut().enumerate() {
            let x = off + i;
            let base = (x & ((1 << lo) - 1)) | ((x >> lo) << (lo + k));
            let mut acc = BinExt::ZERO;
            for (j, &e) in eq_s.iter().enumerate() {
                if bit(base | (j << lo)) {
                    acc ^= e;
                }
            }
            *out = acc;
        }
    });
    m
}

/// Write every pointer word of `hosts` from the host and target words already in `words` (see
/// [`PointerLinkCo::fill_pointers`]); the hiding [`crate::pointer_link_zk::PointerLinkZkCo`] shares it.
pub(crate) fn fill_link_pointers(t: &LinkTarget, hosts: &[LinkHost], widths: &[usize], layout: &Layout, words: &mut [u64]) {
    let target = &words[layout.word_range(t.seg)];
    let mut by_record: HashMap<Vec<u64>, usize> = HashMap::new();
    if !t.indexed {
        for j in (0..1usize << t.entry_vars).rev() {
            by_record.insert((0..t.columns.len()).map(|c| target[t.word_of(c, j)]).collect(), j);
        }
    }
    for h in hosts {
        let host_off = layout.word_range(h.seg).start;
        let ptr_off = layout.word_range(h.ptr_seg).start;
        let lane_words = 1usize << (h.stride_vars - BIT_VARS);
        let ptr_lane_words = 1usize << h.port_vars();
        for lane in 0..1usize << h.lane_vars {
            for (p, port) in h.ports.iter().enumerate() {
                let base = host_off + lane * lane_words;
                let sigma = if words[base + port.en_word] & 1 == 0 {
                    0
                } else if let Some(a) = port.addr_word {
                    words[base + a] as usize & ((1 << t.entry_vars) - 1)
                } else {
                    let rec: Vec<u64> = port.val_words.iter().map(|&v| words[base + v]).collect();
                    by_record.get(&rec).copied().unwrap_or(0)
                };
                words[ptr_off + lane * ptr_lane_words + p] = PointerLinkCo::encode_pointer(widths, sigma);
            }
        }
    }
}

impl PointerLinkCo {
    /// Chunk widths of a `w`-bit pointer packed in 64 bits: the fewest chunks with
    /// `sum 2^w_i <= 64`, as even as possible, widest first. `w` in `1..=32`.
    pub fn chunk_widths(w: usize) -> Option<Vec<usize>> {
        if w == 0 || w > 32 {
            return None;
        }
        (1..=w).find_map(|d| {
            let (q, rem) = (w / d, w % d);
            let widths: Vec<usize> = (0..d).map(|i| q + usize::from(i < rem)).collect();
            (widths.iter().map(|&x| 1usize << x).sum::<usize>() <= 64).then_some(widths)
        })
    }

    /// The 64-bit word holding pointer `sigma` (`< 2^w`) in the chunk layout of `widths`.
    pub fn encode_pointer(widths: &[usize], sigma: usize) -> u64 {
        let (mut word, mut shift, mut off) = (0u64, 0usize, 0usize);
        for &w in widths {
            word |= 1u64 << (off + ((sigma >> shift) & ((1 << w) - 1)));
            shift += w;
            off += 1 << w;
        }
        word
    }

    pub fn new(layout: &Layout, target: LinkTarget, hosts: Vec<LinkHost>) -> Result<Self, PointerLinkError> {
        let widths = Self::chunk_widths(target.entry_vars).ok_or(PointerLinkError::Segment)?;
        let co = Self { target, hosts, widths };
        co.check(layout)?;
        Ok(co)
    }

    pub fn widths(&self) -> &[usize] {
        &self.widths
    }

    fn check(&self, layout: &Layout) -> Result<(), PointerLinkError> {
        let segs = layout.segments();
        let seg_ok = |id: SegId, vars: usize| segs.get(id.0).is_some_and(|s| s.vars == vars);
        let t = &self.target;
        let (s, w) = (t.slot_vars, t.entry_vars);
        let target_ok = t.slot_vars >= BIT_VARS
            && !t.columns.is_empty()
            && segs.get(t.seg.0).is_some_and(|seg| {
                seg.vars >= s + w
                    && t.columns.iter().all(|&base| {
                        base.is_multiple_of(64)
                            && base < 1 << seg.vars
                            && (base & ((1 << s) - 1)) + 64 <= 1 << s
                            && (base >> s) & ((1 << w) - 1) == 0
                    })
            });
        let ok = target_ok
            && !self.hosts.is_empty()
            && self.hosts.iter().all(|h| {
                let words = 1usize << (h.stride_vars.saturating_sub(BIT_VARS));
                h.stride_vars >= BIT_VARS
                    && !h.ports.is_empty()
                    && h.ports.iter().all(|p| {
                        p.val_words.len() == t.columns.len()
                            && p.addr_word.is_some() == t.indexed
                            && p.en_word < words
                            && p.coord_words().all(|x| x < words)
                    })
                    && seg_ok(h.seg, h.lane_vars + h.stride_vars)
                    && seg_ok(h.ptr_seg, h.ptr_seg_vars())
                    && h.ptr_seg != h.seg
                    && h.ptr_seg != t.seg
            });
        if ok { Ok(()) } else { Err(PointerLinkError::Segment) }
    }

    /// Bit offset of chunk `i` in the pointer word.
    fn chunk_offset(&self, i: usize) -> usize {
        self.widths[..i].iter().map(|&w| 1usize << w).sum()
    }

    /// Bits of `sigma` covered by chunk `i`.
    fn chunk_shift(&self, i: usize) -> usize {
        self.widths[..i].iter().sum()
    }

    /// Write every pointer word from the host and target words already in `words`. An enabled
    /// port points at its address (indexed target) or at the first entry whose columns hold its
    /// values; a disabled port, or one no entry matches, gets pointer `0`.
    pub fn fill_pointers(&self, layout: &Layout, words: &mut [u64]) {
        fill_link_pointers(&self.target, &self.hosts, &self.widths, layout, words);
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<Coins, PointerLinkError> {
        self.check(layout)?;
        let tg = &self.target;
        let mut desc = vec![tg.seg.0 as u64, tg.entry_vars as u64, tg.slot_vars as u64, u64::from(tg.indexed), tg.columns.len() as u64];
        desc.extend(tg.columns.iter().map(|&c| c as u64));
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
        let tau_b = t.challenge_exts(BIT_VARS);
        let gamma = t.challenge_exts(tg.coords());
        let d = self.widths.len();
        let mut coins = Coins { tau_b, gamma, tau: vec![], mu: vec![], alpha: vec![], lambda: BinExt::ZERO, lambda2: BinExt::ZERO };
        for h in &self.hosts {
            coins.tau.push(t.challenge_exts(h.lane_vars));
            coins.mu.push(t.challenge_exts(h.ports.len()));
            coins.alpha.push(t.challenge_exts(h.ports.len() * d));
        }
        Ok(coins)
    }

    /// `lambda` and `lambda2`, drawn after every host's shares `(access_k, rv_k)` are absorbed.
    /// Drawn earlier, they let a prover forge any lookup: `access~(r)` is bound only through the
    /// row identity `access_k + lambda2 rv_k = A_k(r) + lambda2 R_k`, so knowing `lambda2` it can
    /// send `rv'` of its choice and run the index side on `access + lambda2 (R - rv')`. Lean:
    /// `Dsig.Piop.PointerLinkSound.rust_order_attack` (the attack on that order) and
    /// `lambda_separation` (soundness of this one).
    fn draw_row_coins(coins: &mut Coins, t: &mut BinTranscript) {
        coins.lambda = t.challenge_ext();
        coins.lambda2 = t.challenge_ext();
    }

    /// `M~(r)` from the sent column values and, for an indexed target,
    /// `idx_tau~(r) = sum_{b < w} eq(tau_b, b) r_b`.
    fn entry_eval(&self, coins: &Coins, eq_b: &[BinExt], t_vals: &[BinExt], r: &[BinExt]) -> BinExt {
        let mut m = t_vals.iter().zip(&coins.gamma).fold(BinExt::ZERO, |acc, (&t, &g)| acc ^ (g * t));
        if self.target.indexed {
            let idx = r.iter().enumerate().fold(BinExt::ZERO, |acc, (b, &x)| acc ^ (eq_b[b] * x));
            m ^= coins.gamma[self.target.columns.len()] * idx;
        }
        m
    }

    fn row_degree(&self) -> usize {
        (self.widths.len() + 2).max(3)
    }

    /// The row summand without `eq(tau_k, u)`, from the per-row values in the order of the row
    /// tables: `en` per port, the coordinates per port, then chunk and mirror forms per port and
    /// chunk.
    fn row_summand(&self, coins: &Coins, k: usize, v: &[BinExt]) -> BinExt {
        let (np, d, nc) = (self.hosts[k].ports.len(), self.widths.len(), self.target.coords());
        let en = &v[..np];
        let coords = &v[np..np + np * nc];
        let chunk = &v[np + np * nc..np + np * nc + np * d];
        let mirror = &v[np + np * nc + np * d..];
        let mut access = BinExt::ZERO;
        let mut oh = BinExt::ZERO;
        for p in 0..np {
            let c = &chunk[p * d..(p + 1) * d];
            let prod = c.iter().copied().fold(BinExt::ONE, |acc, x| acc * x);
            let val = coords[p * nc..(p + 1) * nc].iter().zip(&coins.gamma).fold(BinExt::ZERO, |acc, (&x, &g)| acc ^ (g * x));
            access ^= coins.mu[k][p] * en[p] * (prod ^ (coins.lambda2 * val));
            for i in 0..d {
                oh ^= coins.alpha[k][p * d + i] * c[i] * mirror[p * d + i];
            }
        }
        access ^ (coins.lambda * oh)
    }

    fn row_target(&self, coins: &Coins, k: usize, access: BinExt, rv: BinExt, r: &[BinExt]) -> BinExt {
        let d = self.widths.len();
        let pis: Vec<BinExt> = (0..d).map(|i| mirror_pi(&r[self.chunk_shift(i)..self.chunk_shift(i) + self.widths[i]])).collect();
        let mut oh = BinExt::ZERO;
        for p in 0..self.hosts[k].ports.len() {
            for i in 0..d {
                oh ^= coins.alpha[k][p * d + i] * pis[i];
            }
        }
        access ^ (coins.lambda2 * rv) ^ (coins.lambda * oh)
    }

    /// The claims on the target at the entry point `r`: one per column.
    fn target_claims(&self, layout: &Layout, coins: &Coins, r: &[BinExt], t_vals: &[BinExt]) -> SegClaims {
        let t = &self.target;
        let (s, w) = (t.slot_vars, t.entry_vars);
        let vars = layout.segment(t.seg).vars;
        let claims = t
            .columns
            .iter()
            .zip(t_vals)
            .map(|(&base, &v)| {
                let low: Vec<BinExt> =
                    coins.tau_b.iter().copied().chain(bits_point((base & ((1 << s) - 1)) >> BIT_VARS, s - BIT_VARS)).collect();
                let high = bits_point(base >> (s + w), vars - s - w);
                (low.into_iter().chain(high).collect(), v)
            })
            .collect();
        SegClaims { seg: t.seg, vars, lo: s, shared: r.to_vec(), claims }
    }

    /// The claims the row side of host `k` leaves at `rho`, on the host and its pointer segment.
    fn row_claims(&self, coins: &Coins, k: usize, r: &[BinExt], rho: &[BinExt], hp: &HostLinkProof) -> [SegClaims; 2] {
        let h = &self.hosts[k];
        let wv = h.stride_vars - BIT_VARS;
        let nc = self.target.coords();
        let zero_bits = vec![BinExt::ZERO; BIT_VARS];
        let at = |bits: &[BinExt], word: usize| -> Vec<BinExt> { bits.iter().copied().chain(bits_point(word, wv)).collect() };
        let mut host = Vec::with_capacity((1 + nc) * h.ports.len());
        for (p, port) in h.ports.iter().enumerate() {
            host.push((at(&zero_bits, port.en_word), hp.en[p]));
            for (c, word) in port.coord_words().enumerate() {
                host.push((at(&coins.tau_b, word), hp.coords[p * nc + c]));
            }
        }
        let d = self.widths.len();
        let pv = h.port_vars();
        let mut ptr = Vec::with_capacity(2 * h.ports.len() * d);
        for p in 0..h.ports.len() {
            for i in 0..d {
                let (wi, off) = (self.widths[i], self.chunk_offset(i));
                let ri = &r[self.chunk_shift(i)..self.chunk_shift(i) + wi];
                let tail: Vec<BinExt> = bits_point(off >> wi, BIT_VARS - wi).into_iter().chain(bits_point(p, pv)).collect();
                let pt = |x: Vec<BinExt>| -> Vec<BinExt> { x.into_iter().chain(tail.iter().copied()).collect() };
                ptr.push((pt(ri.to_vec()), hp.chunk[p * d + i]));
                ptr.push((pt(ri.iter().map(|&x| BinExt::ONE ^ x).collect()), hp.mirror[p * d + i]));
            }
        }
        [
            SegClaims { seg: h.seg, vars: h.lane_vars + h.stride_vars, lo: h.stride_vars, shared: rho.to_vec(), claims: host },
            SegClaims { seg: h.ptr_seg, vars: h.ptr_seg_vars(), lo: h.ptr_stride(), shared: rho.to_vec(), claims: ptr },
        ]
    }

    fn prove_batch(table: &Bits<'_>, g: &SegClaims, t: &mut BinTranscript) -> (ClaimBatchProof, Claim) {
        let beta = t.challenge_ext();
        let m = fold_shared(table.segment(g.seg), g);
        let mut rounds = Vec::with_capacity(g.free_vars());
        let (x, fin) = prove_multivariate_with(
            vec![g.weights(beta), m],
            2,
            |v: &[BinExt]| v[0] * v[1],
            transcript_channel(t.inner_mut(), LABEL_BATCH, &mut rounds),
        );
        t.absorb_ext(LABEL_BATCH_FINAL, &[fin[1]]);
        let claim = (table.layout.lift(g.seg, &g.point(&x)), fin[1]);
        (ClaimBatchProof { rounds, value: fin[1] }, claim)
    }

    fn verify_batch(layout: &Layout, g: &SegClaims, b: &ClaimBatchProof, t: &mut BinTranscript) -> Result<Claim, PointerLinkError> {
        let beta = t.challenge_ext();
        let (x, reduced) =
            verify_rounds(t.inner_mut(), LABEL_BATCH, g.target(beta), &b.rounds, g.free_vars(), 2).ok_or(PointerLinkError::ProofShape)?;
        t.absorb_ext(LABEL_BATCH_FINAL, &[b.value]);
        if reduced != g.weight_eval(beta, &x) * b.value {
            return Err(PointerLinkError::BatchFinal);
        }
        Ok((layout.lift(g.seg, &g.point(&x)), b.value))
    }
}

impl CoProver for PointerLinkCo {
    type Proof = PointerLinkProof;
    type Error = PointerLinkError;

    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(PointerLinkProof, Vec<Claim>), PointerLinkError> {
        let layout = table.layout;
        let mut coins = self.bind(layout, t)?;
        let tg = &self.target;
        let (w, d, nc, ncol) = (tg.entry_vars, self.widths.len(), tg.coords(), tg.columns.len());
        let eq_b = eq_table(&coins.tau_b);
        let target = table.segment(tg.seg);

        // The coordinates of a port, compressed, and the entries its pointer selects.
        let port_value = |lw: &[u64], port: &LinkPort| {
            port.coord_words().zip(&coins.gamma).fold(BinExt::ZERO, |acc, (x, &g)| acc ^ (g * compress(&eq_b, lw[x])))
        };
        let mut rv = BinExt::ZERO;
        let mut access = vec![BinExt::ZERO; 1 << w];
        for (k, h) in self.hosts.iter().enumerate() {
            let host = table.segment(h.seg);
            let ptrs = table.segment(h.ptr_seg);
            let (lane_words, ptr_lane_words) = (1usize << (h.stride_vars - BIT_VARS), 1usize << h.port_vars());
            for (lane, &e) in eq_table(&coins.tau[k]).iter().enumerate() {
                let lw = &host[lane * lane_words..(lane + 1) * lane_words];
                for (p, port) in h.ports.iter().enumerate() {
                    if lw[port.en_word] & 1 == 0 {
                        continue;
                    }
                    let weight = e * coins.mu[k][p];
                    rv ^= weight * port_value(lw, port);
                    let pw = ptrs[lane * ptr_lane_words + p];
                    let mut sigmas = vec![0usize];
                    for i in 0..d {
                        let (wi, off, shift) = (self.widths[i], self.chunk_offset(i), self.chunk_shift(i));
                        let chunk = (pw >> off) & chunk_mask(wi);
                        let set: Vec<usize> = (0..1usize << wi).filter(|&v| (chunk >> v) & 1 == 1).collect();
                        sigmas = sigmas.iter().flat_map(|&s| set.iter().map(move |&v| s | (v << shift))).collect();
                    }
                    for s in sigmas {
                        access[s] ^= weight;
                    }
                }
            }
        }
        t.absorb_ext(LABEL_RV, &[rv]);

        // Index side: `access`, `M`, and each column's `T_c,tau` (carried for its final value).
        let mut tables = vec![access];
        let cols: Vec<Vec<BinExt>> =
            (0..ncol).map(|c| (0..1usize << w).map(|j| compress(&eq_b, target[tg.word_of(c, j)])).collect()).collect();
        let m: Vec<BinExt> = (0..1usize << w)
            .map(|j| {
                let mut v = (0..ncol).fold(BinExt::ZERO, |acc, c| acc ^ (coins.gamma[c] * cols[c][j]));
                if tg.indexed {
                    v ^= coins.gamma[ncol] * compress(&eq_b, j as u64);
                }
                v
            })
            .collect();
        tables.push(m);
        tables.extend(cols);
        let mut index_rounds = Vec::with_capacity(w);
        let (r, fin) = prove_multivariate_with(
            tables,
            2,
            |v: &[BinExt]| v[0] * v[1],
            transcript_channel(t.inner_mut(), LABEL_INDEX, &mut index_rounds),
        );
        let (access_r, t_vals) = (fin[0], fin[2..].to_vec());
        t.absorb_ext(LABEL_INDEX_FINALS, &t_vals);
        t.absorb_ext(LABEL_INDEX_FINALS, &[access_r]);
        let (target_batch, target_claim) = Self::prove_batch(table, &self.target_claims(layout, &coins, &r, &t_vals), t);
        let mut claims = vec![target_claim];

        let chunk_eqs: Vec<(Vec<BinExt>, Vec<BinExt>)> = (0..d)
            .map(|i| {
                let ri = &r[self.chunk_shift(i)..self.chunk_shift(i) + self.widths[i]];
                (eq_table(ri), eq_table(&ri.iter().map(|&x| BinExt::ONE ^ x).collect::<Vec<_>>()))
            })
            .collect();
        // Every host's row tables and shares first: the shares are sent, and absorbed, before
        // `lambda` and `lambda2` are drawn (see `draw_row_coins`).
        let mut row_tables = Vec::with_capacity(self.hosts.len());
        for (k, h) in self.hosts.iter().enumerate() {
            let host = table.segment(h.seg);
            let ptrs = table.segment(h.ptr_seg);
            let (lane_words, ptr_lane_words) = (1usize << (h.stride_vars - BIT_VARS), 1usize << h.port_vars());
            let (lanes, np) = (1usize << h.lane_vars, h.ports.len());
            let (o_coord, o_chunk, o_mirror) = (1 + np, 1 + np + np * nc, 1 + np + np * nc + np * d);
            let mut tabs = vec![vec![BinExt::ZERO; lanes]; o_mirror + np * d];
            tabs[0] = eq_table(&coins.tau[k]);
            for lane in 0..lanes {
                let lw = &host[lane * lane_words..(lane + 1) * lane_words];
                for (p, port) in h.ports.iter().enumerate() {
                    tabs[1 + p][lane] = BinExt::from_bit(lw[port.en_word] & 1 == 1);
                    for (c, x) in port.coord_words().enumerate() {
                        tabs[o_coord + p * nc + c][lane] = compress(&eq_b, lw[x]);
                    }
                    let pw = ptrs[lane * ptr_lane_words + p];
                    for (i, (e_r, e_1r)) in chunk_eqs.iter().enumerate() {
                        let chunk = (pw >> self.chunk_offset(i)) & chunk_mask(self.widths[i]);
                        tabs[o_chunk + p * d + i][lane] = compress(e_r, chunk);
                        tabs[o_mirror + p * d + i][lane] = compress(e_1r, chunk);
                    }
                }
            }
            // The host's shares of `access~(r)` and `rv`.
            let (mut share_access, mut share_rv) = (BinExt::ZERO, BinExt::ZERO);
            for lane in 0..lanes {
                for p in 0..np {
                    if tabs[1 + p][lane] == BinExt::ZERO {
                        continue;
                    }
                    let wgt = tabs[0][lane] * coins.mu[k][p];
                    share_access ^= wgt * (0..d).fold(BinExt::ONE, |acc, i| acc * tabs[o_chunk + p * d + i][lane]);
                    share_rv ^= wgt
                        * (0..nc).fold(BinExt::ZERO, |acc, c| acc ^ (coins.gamma[c] * tabs[o_coord + p * nc + c][lane]));
                }
            }
            t.absorb_ext(LABEL_SHARES, &[share_access, share_rv]);
            row_tables.push((tabs, share_access, share_rv));
        }
        Self::draw_row_coins(&mut coins, t);
        let mut hosts = Vec::with_capacity(self.hosts.len());
        for (k, (h, (tabs, share_access, share_rv))) in self.hosts.iter().zip(row_tables).enumerate() {
            let (np, nc) = (h.ports.len(), self.target.coords());
            let mut row_rounds = Vec::with_capacity(h.lane_vars);
            let (rho, fin) = prove_multivariate_with(
                tabs,
                self.row_degree(),
                |v: &[BinExt]| v[0] * self.row_summand(&coins, k, &v[1..]),
                transcript_channel(t.inner_mut(), LABEL_ROW, &mut row_rounds),
            );
            let vals = &fin[1..];
            t.absorb_ext(LABEL_ROW_FINALS, vals);
            let mut hp = HostLinkProof {
                access: share_access,
                rv: share_rv,
                row_rounds,
                en: vals[..np].to_vec(),
                coords: vals[np..np + np * nc].to_vec(),
                chunk: vals[np + np * nc..np + np * nc + np * d].to_vec(),
                mirror: vals[np + np * nc + np * d..].to_vec(),
                host_batch: ClaimBatchProof { rounds: vec![], value: BinExt::ZERO },
                ptr_batch: ClaimBatchProof { rounds: vec![], value: BinExt::ZERO },
            };
            let [host_g, ptr_g] = self.row_claims(&coins, k, &r, &rho, &hp);
            let (hb, hc) = Self::prove_batch(table, &host_g, t);
            let (pb, pc) = Self::prove_batch(table, &ptr_g, t);
            claims.extend([hc, pc]);
            (hp.host_batch, hp.ptr_batch) = (hb, pb);
            hosts.push(hp);
        }
        Ok((PointerLinkProof { rv, index_rounds, t_vals, access: access_r, target_batch, hosts }, claims))
    }
}

impl CoVerifier for PointerLinkCo {
    type Proof = PointerLinkProof;
    type Error = PointerLinkError;

    fn verify(&self, layout: &Layout, proof: &PointerLinkProof, t: &mut BinTranscript) -> Result<Vec<Claim>, PointerLinkError> {
        let mut coins = self.bind(layout, t)?;
        let (w, d, nc) = (self.target.entry_vars, self.widths.len(), self.target.coords());
        if proof.hosts.len() != self.hosts.len() || proof.t_vals.len() != self.target.columns.len() {
            return Err(PointerLinkError::ProofShape);
        }
        let eq_b = eq_table(&coins.tau_b);
        t.absorb_ext(LABEL_RV, &[proof.rv]);
        let (r, reduced) =
            verify_rounds(t.inner_mut(), LABEL_INDEX, proof.rv, &proof.index_rounds, w, 2).ok_or(PointerLinkError::ProofShape)?;
        if reduced != proof.access * self.entry_eval(&coins, &eq_b, &proof.t_vals, &r) {
            return Err(PointerLinkError::IndexFinal);
        }
        t.absorb_ext(LABEL_INDEX_FINALS, &proof.t_vals);
        t.absorb_ext(LABEL_INDEX_FINALS, &[proof.access]);
        if proof.hosts.iter().fold(BinExt::ZERO, |acc, h| acc ^ h.access) != proof.access
            || proof.hosts.iter().fold(BinExt::ZERO, |acc, h| acc ^ h.rv) != proof.rv
        {
            return Err(PointerLinkError::Shares);
        }
        let mut claims =
            vec![Self::verify_batch(layout, &self.target_claims(layout, &coins, &r, &proof.t_vals), &proof.target_batch, t)?];

        for (h, hp) in self.hosts.iter().zip(&proof.hosts) {
            let np = h.ports.len();
            if hp.en.len() != np || hp.coords.len() != np * nc || hp.chunk.len() != np * d || hp.mirror.len() != np * d {
                return Err(PointerLinkError::ProofShape);
            }
            t.absorb_ext(LABEL_SHARES, &[hp.access, hp.rv]);
        }
        Self::draw_row_coins(&mut coins, t);
        for (k, (h, hp)) in self.hosts.iter().zip(&proof.hosts).enumerate() {
            let target = self.row_target(&coins, k, hp.access, hp.rv, &r);
            let (rho, reduced) = verify_rounds(t.inner_mut(), LABEL_ROW, target, &hp.row_rounds, h.lane_vars, self.row_degree())
                .ok_or(PointerLinkError::ProofShape)?;
            let vals: Vec<BinExt> = [&hp.en, &hp.coords, &hp.chunk, &hp.mirror].into_iter().flatten().copied().collect();
            if reduced != eq_eval(&coins.tau[k], &rho) * self.row_summand(&coins, k, &vals) {
                return Err(PointerLinkError::RowFinal);
            }
            t.absorb_ext(LABEL_ROW_FINALS, &vals);
            let [host_g, ptr_g] = self.row_claims(&coins, k, &r, &rho, hp);
            claims.push(Self::verify_batch(layout, &host_g, &hp.host_batch, t)?);
            claims.push(Self::verify_batch(layout, &ptr_g, &hp.ptr_batch, t)?);
        }
        Ok(claims)
    }
}

#[cfg(test)]
mod tests;
