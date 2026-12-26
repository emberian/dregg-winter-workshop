//! Pointer link ([`PointerLinkCo`]): lookups from the rows of host segments into a committed
//! target through committed one-hot pointers, with no bus, no bridge segment and no query table.
//!
//! This is the lookup link of Hotwire (Dao, Thaler, Wambsgans, ePrint 2026/3226, sections 4 and
//! 5.2) on the slab.
//!
//! A *target* ([`LinkTarget`]) is `2^w` entries made of *parts* ([`TargetPart`]). A part is a
//! segment of `2^w_k` record slots of `2^s_k` bits: its entry `j` has column `c` at the 64-bit
//! word at bit `base_kc + (j << s_k)`. The parts sit at aligned offsets `first_k` of the entry
//! space, largest first ([`LinkTarget::placement`]); an entry of no part is the all-zero record.
//! Every part has the same number of columns. The write-once arena is one part with `s = 6` and
//! one column; the one-block Keccak sponge is one part with `s = 11`, the 8 input words of an
//! instance's `Input` state and the 4 digest words of its `Output` (the upper half of the segment)
//! as columns; the semantic zkVM's activations are one part per region (its lanes). An *indexed*
//! target also has the public address column `idx(j) = j`.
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
//! Protocol, after the commitment. Challenges: `tau_b` (6 bit variables), and one `g` whose powers
//! are `gamma_c = g^c` per column and then `gamma_a` for the address, which compress a port's
//! coordinates to
//! `V(u) = sum_c gamma_c val_c,tau(u) + gamma_a addr_tau(u)` with `x_tau = sum_b eq(tau_b, b) x_b`,
//! and entry `j` to `M(j) = sum_c gamma_c T_c,tau(j) + gamma_a idx_tau(j)` (no `gamma_a` terms
//! for a target that is not indexed).
//!
//! A *row* of a host is one port of one lane: row `x = port | lane << port_vars`, the order of
//! the pointer segment, so a host of `P` ports and `2^m` lanes has `2^(port_vars + m)` rows. A
//! row of no port (`port >= P`) is disabled and holds no pointer: its pointer word is zero. Per
//! host there is a row point `tau_k` over the port and lane variables, a weight `mu_k`, and per
//! chunk a mirror weight `alpha`. Then:
//!
//! 1. The prover sends `rv = sum_{k,x} eq(tau_k, x) mu_k en(x) V(x)`.
//! 2. *Index side*, degree 2 over the `w` entry variables:
//!    `sum_j access(j) M(j) = rv`, `access(j) = sum_{k,x} eq(tau_k, x) mu_k en(x) [sigma(x) = j]`.
//!    It ends at `r`; the prover sends `T_k = sum_c gamma_c T_kc,tau~(r_<w_k)` for every part `k` (one
//!    claim on the part, whose weight is that combination of the columns') and `access~(r)`; the
//!    verifier computes `M~(r) = sum_k eq(r_>=w_k, first_k >> w_k) T_k + gamma_a idx_tau~(r)` with
//!    `idx_tau~(r) = sum_{b < w} eq(tau_b, b) r_b`.
//! 3. *Row side*, per host, degree `max(d + 2, 3)` over its rows. The prover sends every
//!    host's shares `access_k` and `rv_k` (they must add up to `access~(r)` and `rv`); only then
//!    are `lambda` and `lambda2` drawn (drawn earlier they let the prover shift `access` and `rv`
//!    against each other and forge any lookup), and for each host
//!
//!    ```text
//!    sum_x eq(tau_k, x) [ mu_k en (prod_i e_i~(r_i) + lambda2 V)
//!                         + lambda sum_i alpha_i e_i~(r_i) e_i~(1 + r_i) ]
//!      = access_k + lambda2 rv_k + lambda live_k sum_i alpha_i pi_{w_i}(r_i)
//!    ```
//!
//!    with `pi_w(x) = prod_h x_h (1 + x_h)` and `live_k = sum_{p < P} eq(tau_k[..port_vars], p)`,
//!    the weight of the rows that are ports. The `lambda` part is the batched mirror one-hot check
//!    (Lemma 4.1 of the paper, characteristic 2): `e~(X) e~(1 + X) = pi_w(X)` holds as polynomials
//!    iff `e` is one-hot, and `e~(X) e~(1 + X) = 0` iff `e` is zero, so it can be checked at the
//!    index point `r`, which is drawn after the pointers are committed and the `alpha` fixed. It
//!    asks every port's pointer, enabled or not, to be one-hot, and every row of no port to hold
//!    the zero word. The sum-check ends at `(pi, rho)`, and the prover sends the rows' values there:
//!    `en`, the compressed coordinates `V`, and each chunk's two forms.
//! 4. Each segment's claims share the values of one block of variables (the entry point `r` on
//!    the target, the lane point `rho` on a host, the row point `(pi, rho)` on a pointer segment)
//!    and differ in the others. The pointer segment is indexed by rows, so its claims are points.
//!    A host's two are *gathers* ([`Gather`]): `en` at `(pi, rho)` is
//!    `sum_{p < P} eq(pi, p) Host~(en_p, rho)` and `V` there is
//!    `sum_{p < P, c} eq(pi, p) gamma_c Host~(word_pc, rho)`, claims on the host whose weights are the
//!    public port list. So is a part's one claim, over its columns. Each segment's claims are batched
//!    by one degree-2 sum-check over the other variables into one claim ([`fold_shared`]).
//!
//! *Shared rounds* ([`PointerLinkCo::shared_batches`], which every link of the semantic zkVM
//! runs). Steps 3 and 4 above run a sum-check a host and one a segment. With shared rounds:
//!
//! 3'. No shares are sent. After `access~(r)`, `lambda` and `lambda2` are drawn, and one row
//!    sum-check runs for all hosts, over `N = max_k row_vars_k` variables, from
//!    `access~(r) + lambda2 rv + lambda sum_k live_k sum_i alpha_ki pi_{w_i}(r_i)`. Host `k`'s
//!    summand keeps its own low variables: its `eq(tau_k, .)` stands on the zero suffix of the
//!    variables it does not have and its rows repeat along them, so the summand sums to the host's
//!    own row sum and has the degree it had. The sum-check ends at one point; host `k`'s row point
//!    `(pi, rho)` is the first `row_vars_k` coordinates of it, the prover sends each host's rows'
//!    values there, and the verifier checks that the reduced claim is
//!    `sum_k summand_k eq(tau_k, point_<n_k) prod_{j >= n_k} (1 + point_j)`. The index side's
//!    `access~(r)` and `rv` are bound by this one identity as each host's shares were by its own:
//!    `lambda, lambda2` are drawn after them.
//! 4'. The claims of every segment (the parts, the host segments, the pointer segments) are
//!    reduced by one degree-2 sum-check ([`shared`]): a coefficient challenge a segment, a mixing
//!    challenge a segment drawn at the round where as many variables are left as the segment has
//!    free, and one value a segment at the end.
//!
//! The proof then has the rounds of the host with most rows and of the segment with most free
//! variables, where it had every host's and every segment's.
//!
//! If every claim is true, every enabled port's coordinates are the columns (and the address) of
//! the entry its pointer selects, up to the Schwartz-Zippel errors of the compressions, the row
//! weights and the sum-checks, each a small degree over the challenge field `E`
//! (`2^320` or `2^192` elements). The soundness argument
//! is the paper's Theorem 5.5 and Lemma 4.2 restricted to lookups (no state link); the rows are
//! Lean `Dsig.Piop.PointerLinkRows` (`mle_portRows`, `rows_lookup_rejects`, `rows_onehot_rejects`).

mod records;
mod shared;

use std::collections::HashMap;

use dsig_binfield::ext::{dot, fold_slice, pair_products_c02, scale_slice, weighted_pair_products_01inf};
use dsig_binfield::pcs::lane_evals_strided;
use dsig_binfield::poly::{StreamingEq, WordBitMap, eq_at_index};
use dsig_binfield::ext::ChallengeField;
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::{par, tile};
use dsig_field::poly::{eq_at_index as eq_index, eq_eval, eq_table, fold, interpolate_at};
use dsig_field::rng::XofRng;

use crate::hidden::{self, Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx, Val};
use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use dsig_binfield::wire::{Reader, Writer};

pub(crate) const BIT_VARS: usize = 6;
const LABEL: &[u8] = b"dsig-spine/pointer-link/v4";
/// The word a link with shared batches absorbs before its draws, Lean
/// `PanZk.Zkvm.SemVmLabels.pointerLinkSharedWord`.
pub const SHARED_BATCH_WORD: u64 = u64::from_le_bytes(*b"PLSGB001");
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

/// One segment of a target: `2^entry_vars` records of `2^slot_vars` bits; see the module docs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TargetPart {
    pub seg: SegId,
    /// `w_k`: entries of the part.
    pub entry_vars: usize,
    /// `s_k`: bits of a record slot (`>= 6`).
    pub slot_vars: usize,
    /// Bit offset of each column's word for entry 0 (64-aligned, inside a slot, with no bit in
    /// the entry variables).
    pub columns: Vec<usize>,
}

impl TargetPart {
    /// Word index of column `c` of entry `j` inside the segment.
    pub(crate) fn word_of(&self, c: usize, j: usize) -> usize {
        (self.columns[c] >> BIT_VARS) + (j << (self.slot_vars - BIT_VARS))
    }

    /// Column `c`'s word among those of the part's variables other than the entry's: the word in the
    /// slot, then the column's high bits.
    pub(crate) fn free_word(&self, c: usize) -> usize {
        let (s, w, base) = (self.slot_vars, self.entry_vars, self.columns[c]);
        ((base & ((1 << s) - 1)) >> BIT_VARS) | ((base >> (s + w)) << (s - BIT_VARS))
    }

    /// The segment's variables for column `c`, given the bit variables (`tau_b` or a point) and
    /// the part's entry point: `bits | word in slot | entry | the column's high bits`.
    pub(crate) fn column_point<E: ChallengeField>(&self, seg_vars: usize, c: usize, bits: &[E], entry: &[E]) -> Vec<E> {
        let (s, w, base) = (self.slot_vars, self.entry_vars, self.columns[c]);
        bits.iter()
            .copied()
            .chain(bits_point((base & ((1 << s) - 1)) >> BIT_VARS, s - BIT_VARS))
            .chain(entry.iter().copied())
            .chain(bits_point(base >> (s + w), seg_vars - s - w))
            .collect()
    }

    fn fits(&self, layout: &Layout) -> bool {
        let (s, w) = (self.slot_vars, self.entry_vars);
        s >= BIT_VARS
            && !self.columns.is_empty()
            && layout.segments().get(self.seg.0).is_some_and(|seg| {
                seg.vars >= s + w
                    && self.columns.iter().all(|&base| {
                        base.is_multiple_of(64)
                            && base < 1 << seg.vars
                            && (base & ((1 << s) - 1)) + 64 <= 1 << s
                            && (base >> s) & ((1 << w) - 1) == 0
                    })
            })
    }
}

/// A committed target of one or more parts; see the module docs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkTarget {
    pub parts: Vec<TargetPart>,
    /// Ports also carry an address coordinate, matched against `idx(j) = j`.
    pub indexed: bool,
}

impl LinkTarget {
    /// `2^entry_vars` 64-bit words, addressed by their index: the write-once arena.
    pub fn words(seg: SegId, entry_vars: usize) -> Self {
        Self { parts: vec![TargetPart { seg, entry_vars, slot_vars: BIT_VARS, columns: vec![0] }], indexed: true }
    }

    /// Records found by their values (no address).
    pub fn records(parts: Vec<TargetPart>) -> Self {
        Self { parts, indexed: false }
    }

    /// Columns of every part.
    pub fn columns(&self) -> usize {
        self.parts.first().map_or(0, |p| p.columns.len())
    }

    pub(crate) fn coords(&self) -> usize {
        self.columns() + usize::from(self.indexed)
    }

    /// Fallible checked placement: rejects any part with `entry_vars >= 64` or total entry count
    /// overflowing `usize`, avoiding shift/add overflow panics before validation (`M-02`).
    pub fn try_placement(&self) -> Option<(usize, Vec<usize>)> {
        let mut order: Vec<usize> = (0..self.parts.len()).collect();
        order.sort_by_key(|&k| core::cmp::Reverse(self.parts[k].entry_vars));
        let mut first = vec![0usize; self.parts.len()];
        let mut next = 0usize;
        for k in order {
            let ev = self.parts[k].entry_vars;
            if ev >= usize::BITS as usize {
                return None;
            }
            let len = 1usize.checked_shl(ev as u32)?;
            first[k] = next;
            next = next.checked_add(len)?;
        }
        let padded = next.checked_next_power_of_two()?;
        Some((padded.trailing_zeros().max(1) as usize, first))
    }

    /// `(w, first_k)`: the entry variables (at least 1) and the first entry of each part. Parts
    /// are placed largest first (ties in order), so each `first_k` is a multiple of `2^w_k`.
    pub fn placement(&self) -> (usize, Vec<usize>) {
        self.try_placement().expect("LinkTarget entry_vars < 64 and total entries fit usize")
    }

    /// `w`: entries of the target, and bits of a pointer.
    pub fn entry_vars(&self) -> usize {
        self.placement().0
    }

    /// `eq(r_>=w_k, first_k >> w_k)` per part: the weight of part `k`'s extension in `T~(r)`.
    pub(crate) fn part_selectors<E: ChallengeField>(&self, r: &[E]) -> Vec<E> {
        let (_, first) = self.placement();
        self.parts.iter().zip(first).map(|(p, f)| eq_at_index(&r[p.entry_vars..], f >> p.entry_vars)).collect()
    }

    pub(crate) fn fits(&self, layout: &Layout) -> bool {
        let nc = self.columns();
        !self.parts.is_empty()
            && self.parts.iter().all(|p| p.columns.len() == nc && p.fits(layout))
            && self.try_placement().is_some_and(|(w, _)| w <= 32)
    }

    pub(crate) fn describe(&self, desc: &mut Vec<u64>) {
        desc.extend([u64::from(self.indexed), self.parts.len() as u64, self.columns() as u64]);
        for p in &self.parts {
            desc.extend([p.seg.0 as u64, p.entry_vars as u64, p.slot_vars as u64]);
            desc.extend(p.columns.iter().map(|&c| c as u64));
        }
    }

    pub(crate) fn has_seg(&self, seg: SegId) -> bool {
        self.parts.iter().any(|p| p.seg == seg)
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

    /// Variables of a row: the port, then the lane.
    pub fn row_vars(&self) -> usize {
        self.port_vars() + self.lane_vars
    }
}

/// Lookups from host ports into a target; see the module documentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PointerLinkCo<E: ChallengeField = BinExt> {
    pub target: LinkTarget,
    pub hosts: Vec<LinkHost>,
    widths: Vec<usize>,
    /// Whether `bind` absorbs the description of the target, hosts and ports.
    described: bool,
    shared_batches: bool,
    /// The challenge field the proof runs over ([`Self::over`]).
    field: core::marker::PhantomData<E>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimBatchProof<E: ChallengeField = BinExt> {
    pub rounds: Vec<Vec<E>>,
    /// The segment's extension at the batch's point.
    pub value: E,
}

/// A host's part of a link's proof. With shared rounds ([`PointerLinkCo::shared_batches`]) the host
/// sends no shares and runs no rounds of its own: `access` and `rv` are zero, `row_rounds` and both
/// batches' rounds are empty, and each batch has its segment's value alone.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostLinkProof<E: ChallengeField = BinExt> {
    pub access: E,
    pub rv: E,
    pub row_rounds: Vec<Vec<E>>,
    /// The row columns at the row point `(pi, rho)`: `en`.
    pub en: E,
    /// The port's coordinates (columns, then address) compressed: `V = sum_c gamma_c x_c,tau`.
    pub val: E,
    /// Per chunk: `e~(r_i, .)` and `e~(1 + r_i, .)`.
    pub chunk: Vec<E>,
    pub mirror: Vec<E>,
    pub host_batch: ClaimBatchProof<E>,
    pub ptr_batch: ClaimBatchProof<E>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PointerLinkProof<E: ChallengeField = BinExt> {
    pub rv: E,
    pub index_rounds: Vec<Vec<E>>,
    /// Per part: its columns at the entry point, compressed: `sum_c gamma_c T_kc,tau~(r_<w_k)`.
    pub t_vals: Vec<E>,
    pub access: E,
    /// One claim batch per part; with shared rounds, a part's value and no rounds.
    pub target_batches: Vec<ClaimBatchProof<E>>,
    pub hosts: Vec<HostLinkProof<E>>,
    /// The rounds a link's hosts and segments share ([`PointerLinkCo::shared_batches`]).
    pub shared: Option<SharedRounds<E>>,
}

/// The rounds of a link with shared rounds: one row sum-check for all hosts, and one claim batch for
/// all segments (the parts, then each host's host segment and pointer segment).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SharedRounds<E: ChallengeField = BinExt> {
    pub row: Vec<Vec<E>>,
    pub batch: Vec<Vec<E>>,
}

fn write_batch<E: ChallengeField>(w: &mut Writer, b: &ClaimBatchProof<E>) {
    w.rounds(&b.rounds);
    w.ext(b.value);
}

fn read_batch<E: ChallengeField>(r: &mut Reader<'_>) -> Option<ClaimBatchProof<E>> {
    Some(ClaimBatchProof { rounds: r.field_rounds()?, value: r.field()? })
}

impl<E: ChallengeField> PointerLinkProof<E> {
    /// The values the prover sends, in the order it sends them: what a hiding run pads, and the
    /// field values a transparent verifier absorbs, in stream order (`PanZk.Zkvm.TransparentLinks.verify`'s
    /// `recv`s), which an in-circuit replay of the verifier writes into its input cells.
    pub fn sent_in_order(&self) -> Vec<E> {
        let mut log = Vec::new();
        log.push(self.rv);
        log.extend(self.index_rounds.iter().flatten().copied());
        log.extend(&self.t_vals);
        log.push(self.access);
        let finals = |log: &mut Vec<E>, h: &HostLinkProof<E>| {
            log.extend([h.en, h.val]);
            log.extend(&h.chunk);
            log.extend(&h.mirror);
        };
        match &self.shared {
            None => {
                for b in &self.target_batches {
                    log.extend(b.rounds.iter().flatten().copied());
                    log.push(b.value);
                }
                for h in &self.hosts {
                    log.push(h.access);
                    log.push(h.rv);
                }
                for h in &self.hosts {
                    log.extend(h.row_rounds.iter().flatten().copied());
                    finals(&mut log, h);
                    log.extend(h.host_batch.rounds.iter().flatten().copied());
                    log.push(h.host_batch.value);
                    log.extend(h.ptr_batch.rounds.iter().flatten().copied());
                    log.push(h.ptr_batch.value);
                }
            }
            Some(shared) => {
                log.extend(shared.row.iter().flatten().copied());
                for h in &self.hosts {
                    finals(&mut log, h);
                }
                log.extend(shared.batch.iter().flatten().copied());
                log.extend(self.target_batches.iter().map(|b| b.value));
                for h in &self.hosts {
                    log.extend([h.host_batch.value, h.ptr_batch.value]);
                }
            }
        }
        log
    }

    /// Bytes of all field elements this proof sends.
    pub fn byte_len(&self) -> usize {
        E::BYTES * self.sent_in_order().len()
    }

    /// A link without shared rounds: its values in the order of [`Self::decode`]. A link with
    /// shared rounds: [`Self::decode_shared`]'s, which has no shares and one list of rounds a stage.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.ext(self.rv);
        w.rounds(&self.index_rounds);
        w.count(self.t_vals.len());
        w.exts(&self.t_vals);
        w.ext(self.access);
        let finals = |w: &mut Writer, h: &HostLinkProof<E>| {
            w.exts(&[h.en, h.val]);
            for v in [&h.chunk, &h.mirror] {
                w.count(v.len());
                w.exts(v);
            }
        };
        match &self.shared {
            None => {
                w.count(self.target_batches.len());
                for b in &self.target_batches {
                    write_batch(&mut w, b);
                }
                w.count(self.hosts.len());
                for h in &self.hosts {
                    w.exts(&[h.access, h.rv]);
                    w.rounds(&h.row_rounds);
                    finals(&mut w, h);
                    write_batch(&mut w, &h.host_batch);
                    write_batch(&mut w, &h.ptr_batch);
                }
            }
            Some(shared) => {
                w.rounds(&shared.row);
                w.count(self.hosts.len());
                for h in &self.hosts {
                    finals(&mut w, h);
                }
                w.rounds(&shared.batch);
                w.count(self.target_batches.len());
                for b in &self.target_batches {
                    w.ext(b.value);
                }
                for h in &self.hosts {
                    w.exts(&[h.host_batch.value, h.ptr_batch.value]);
                }
            }
        }
        w.finish()
    }

    /// The inverse of [`Self::to_bytes`] over `E` for a link without shared rounds;
    /// [`PointerLinkProof::from_bytes`] is its form at `GF(2^320)`, which callers name without a field.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let rv = r.field()?;
        let index_rounds = r.field_rounds()?;
        let c = r.count()?;
        let t_vals = r.fields(c)?;
        let access = r.field()?;
        let nb = r.count()?;
        let mut target_batches = Vec::with_capacity(nb.min(64));
        for _ in 0..nb {
            target_batches.push(read_batch(&mut r)?);
        }
        let n = r.count()?;
        let mut hosts = Vec::with_capacity(n.min(64));
        for _ in 0..n {
            let (access, rv) = (r.field()?, r.field()?);
            let row_rounds = r.field_rounds()?;
            let (en, val) = (r.field()?, r.field()?);
            let mut list = || {
                let len = r.count()?;
                r.fields(len)
            };
            let (chunk, mirror) = (list()?, list()?);
            let (host_batch, ptr_batch) = (read_batch(&mut r)?, read_batch(&mut r)?);
            hosts.push(HostLinkProof { access, rv, row_rounds, en, val, chunk, mirror, host_batch, ptr_batch });
        }
        r.finish()?;
        Some(Self { rv, index_rounds, t_vals, access, target_batches, hosts, shared: None })
    }

    /// The inverse of [`Self::to_bytes`] over `E` for a link with shared rounds
    /// ([`PointerLinkCo::shared_batches`]).
    pub fn decode_shared(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let rv = r.field()?;
        let index_rounds = r.field_rounds()?;
        let c = r.count()?;
        let t_vals = r.fields(c)?;
        let access = r.field()?;
        let row = r.field_rounds()?;
        let n = r.count()?;
        let value = |value: E| ClaimBatchProof { rounds: Vec::new(), value };
        let mut hosts = Vec::with_capacity(n.min(64));
        for _ in 0..n {
            let (en, val) = (r.field()?, r.field()?);
            let mut list = || {
                let len = r.count()?;
                r.fields(len)
            };
            let (chunk, mirror) = (list()?, list()?);
            hosts.push(HostLinkProof {
                access: E::ZERO,
                rv: E::ZERO,
                row_rounds: Vec::new(),
                en,
                val,
                chunk,
                mirror,
                host_batch: value(E::ZERO),
                ptr_batch: value(E::ZERO),
            });
        }
        let batch = r.field_rounds()?;
        let nb = r.count()?;
        let target_batches = r.fields(nb)?.into_iter().map(value).collect();
        for h in &mut hosts {
            (h.host_batch.value, h.ptr_batch.value) = (r.field()?, r.field()?);
        }
        r.finish()?;
        Some(Self { rv, index_rounds, t_vals, access, target_batches, hosts, shared: Some(SharedRounds { row, batch }) })
    }
}

impl PointerLinkProof {
    /// [`PointerLinkProof::decode`] at `GF(2^320)`.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        Self::decode(bytes)
    }

    /// [`PointerLinkProof::decode_shared`] at `GF(2^320)`.
    pub fn from_bytes_shared(bytes: &[u8]) -> Option<Self> {
        Self::decode_shared(bytes)
    }
}

/// `sum_b eq(tau_b, b) x_b` over the set bits of `x`.
#[inline]
pub(crate) fn compress<E: ChallengeField>(eq_b: &[E], mut x: u64) -> E {
    let mut acc = E::ZERO;
    while x != 0 {
        acc ^= eq_b[x.trailing_zeros() as usize];
        x &= x - 1;
    }
    acc
}

pub(crate) fn bits_point<E: ChallengeField>(value: usize, vars: usize) -> Vec<E> {
    (0..vars).map(|i| from_bit((value >> i) & 1 == 1)).collect()
}

/// `1` or `0` in `E` (`BinExt::from_bit` at `GF(2^320)`).
#[inline]
fn from_bit<E: ChallengeField>(bit: bool) -> E {
    if bit { E::ONE } else { E::ZERO }
}

/// The `2^w` low bits of a word.
#[inline]
pub(crate) fn chunk_mask(w: usize) -> u64 {
    if w >= 6 { u64::MAX } else { (1u64 << (1 << w)) - 1 }
}

#[derive(Clone, Copy)]
struct PointerChunk {
    offset: usize,
    mask: u64,
    shift: usize,
}

impl PointerChunk {
    fn bits(self, word: u64) -> u64 {
        (word >> self.offset) & self.mask
    }
}

// Walk set bits, not all possible indices. Honest pointers take one straight pass with
// no temporary allocations. Keep the full Cartesian sum for non-one-hot witnesses
// since the mirror check is a separate part of the relation.
fn pointer_hits(word: u64, mut chunks: &[PointerChunk], mut index: usize, emit: &mut impl FnMut(usize)) {
    while let Some((head, rest)) = chunks.split_first() {
        let mut bits = head.bits(word);
        if bits == 0 {
            return;
        }
        chunks = rest;
        while !bits.is_power_of_two() {
            pointer_hits(word, rest, index | ((bits.trailing_zeros() as usize) << head.shift), emit);
            bits &= bits - 1;
        }
        index |= (bits.trailing_zeros() as usize) << head.shift;
    }
    emit(index);
}

#[cfg(test)]
#[test]
fn packed_pointer_hits_match_cartesian_product() {
    let chunks = [
        PointerChunk { offset: 0, mask: chunk_mask(2), shift: 0 },
        PointerChunk { offset: 4, mask: chunk_mask(1), shift: 2 },
    ];
    for word in 0u64..128 {
        let mut actual = Vec::new();
        pointer_hits(word, &chunks, 0, &mut |s| actual.push(s));
        let mut expected = Vec::new();
        for lo in 0..4 {
            for hi in 0..2 {
                if word & (1 << lo) != 0 && word & (1 << (4 + hi)) != 0 {
                    expected.push(lo | (hi << 2));
                }
            }
        }
        assert_eq!(actual, expected);
    }
}

/// `pi_w(x) = prod_h x_h (1 + x_h)`.
pub(crate) fn mirror_pi<E: ChallengeField>(x: &[E]) -> E {
    x.iter().fold(E::ONE, |acc, &v| acc * v * (E::ONE ^ v))
}

/// Coefficients drawn before the index side.
struct Coins<E: ChallengeField> {
    tau_b: Vec<E>,
    /// One per coordinate, the powers of one draw: the columns, then the address if the target is
    /// indexed (Lean `Dsig.Piop.PointerLink.pows`).
    gamma: Vec<E>,
    /// Per host: the row point (port variables, then lane variables), the host's weight, the
    /// chunk mirror weights.
    tau: Vec<Vec<E>>,
    mu: Vec<E>,
    alpha: Vec<Vec<E>>,
    lambda: E,
    lambda2: E,
}

/// The weight `L` of one claim `sum_x L(x) m(x) = value` over the free variables `x` of a
/// segment, `m` the segment at the claims' shared block ([`SegClaims`]).
pub(crate) trait Weight<E: ChallengeField = BinExt> {
    /// Add `scale L` to the table of the free variables.
    fn add_to(&self, scale: E, w: &mut [E]);
    /// `L~(x)`. `high` keeps `eq_table(x[k..])` by `k` for the gathers of one batch.
    fn eval(&self, x: &[E], high: &mut HashMap<usize, Vec<E>>) -> E;
}

/// A point `pt` over the free variables: `L = eq(pt, .)`, the claim `m~(pt) = value`. The point
/// ends in Boolean coordinates (a port's word, a pointer's bit offset), and `eq` is zero off the
/// block they select: the claim costs its point's other coordinates' table, not the segment's.
impl<E: ChallengeField> Weight<E> for Vec<E> {
    fn add_to(&self, scale: E, w: &mut [E]) {
        let k = self.iter().rposition(|&x| x != E::ZERO && x != E::ONE).map_or(0, |i| i + 1);
        let off = self[k..].iter().enumerate().fold(0usize, |o, (i, &x)| if x == E::ONE { o | 1 << (k + i) } else { o });
        for (x, e) in eq_table(&self[..k]).into_iter().enumerate() {
            w[off + x] ^= scale * e;
        }
    }

    fn eval(&self, x: &[E], _: &mut HashMap<usize, Vec<E>>) -> E {
        eq_eval(self, x)
    }
}

/// A gather: `L(x) = eq(low, x_<k) sum_t coef_t [x_>=k = at_t]` with `k = low.len()`. A row
/// column of a host at `(pi, rho)` is the gather of its ports' words at `rho` with
/// `coef_p = eq(pi, p)`: `low` the point of the bits of a word, `at_p` the word of port `p`
/// (Lean `Dsig.Piop.PointerLinkRows.mle_portRows`, `mle_gather`). A combination of columns at one
/// `low` is one gather, over the words of all of them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Gather<E: ChallengeField = BinExt> {
    pub(crate) low: Vec<E>,
    pub(crate) terms: Vec<(E, usize)>,
}

impl<E: ChallengeField> Weight<E> for Gather<E> {
    fn add_to(&self, scale: E, w: &mut [E]) {
        let k = self.low.len();
        let eq_low: Vec<(usize, E)> = eq_table(&self.low).into_iter().enumerate().filter(|&(_, e)| e != E::ZERO).collect();
        for &(coef, at) in &self.terms {
            let c = scale * coef;
            for &(x, e) in &eq_low {
                w[(at << k) | x] ^= c * e;
            }
        }
    }

    /// One entry of the `eq` table of `x_>=k` per term, or the term's `eq` product when the
    /// terms are too few to pay for the table.
    fn eval(&self, x: &[E], high: &mut HashMap<usize, Vec<E>>) -> E {
        let k = self.low.len();
        let hv = x.len() - k;
        let sum = if self.terms.len() * hv <= 1 << hv {
            self.terms.iter().fold(E::ZERO, |acc, &(c, at)| acc ^ (c * eq_index(&x[k..], at)))
        } else {
            let tab = high.entry(k).or_insert_with(|| eq_table(&x[k..]));
            self.terms.iter().fold(E::ZERO, |acc, &(c, at)| acc ^ (c * tab[at]))
        };
        eq_eval(&self.low, &x[..k]) * sum
    }
}

/// The claims on one segment of `vars` variables that share the values `shared` of the block of
/// variables `lo .. lo + shared.len()`. Each claim gives its weight over the other variables (the
/// `lo` below the block, then those above it), a point or a [`Gather`], and a value.
pub(crate) struct SegClaims<V = BinExt, L = Vec<BinExt>, E: ChallengeField = BinExt> {
    pub(crate) seg: SegId,
    pub(crate) vars: usize,
    pub(crate) lo: usize,
    pub(crate) shared: Vec<E>,
    /// The values are the verifier's ([`crate::hidden::Algebra::V`]): field elements in the
    /// transparent mode.
    pub(crate) claims: Vec<(L, V)>,
}

impl<E: ChallengeField, V: Val<E>, L: Weight<E>> SegClaims<V, L, E> {
    fn free_vars(&self) -> usize {
        self.vars - self.shared.len()
    }

    /// The segment point of a point over the free variables.
    fn point(&self, free: &[E]) -> Vec<E> {
        free[..self.lo].iter().chain(&self.shared).chain(&free[self.lo..]).copied().collect()
    }

    /// `Σ_i beta^i L_i`.
    fn weights(&self, beta: E) -> Vec<E> {
        let mut w = vec![E::ZERO; 1 << self.free_vars()];
        let mut g = E::ONE;
        for (l, _) in &self.claims {
            l.add_to(g, &mut w);
            g *= beta;
        }
        w
    }

    fn weight_eval(&self, beta: E, x: &[E]) -> E {
        let mut g = E::ONE;
        let mut high = HashMap::new();
        self.claims.iter().fold(E::ZERO, |acc, (l, _)| {
            let term = g * l.eval(x, &mut high);
            g *= beta;
            acc ^ term
        })
    }

    fn target(&self, beta: E) -> V {
        self.claims.iter().rev().fold(V::from(E::ZERO), |acc, (_, v)| acc * beta + v.clone())
    }
}

/// `m(x) = sum_j eq(shared, j) bit(x_low | j << lo | x_high << (lo + k))` over the free variables
/// `x = x_low | x_high << lo` of a segment of `vars` variables whose block `lo .. lo + k` is bound
/// to `shared`: for each `x_high` and each word `q` of `x_low`, the 64 lane values of the words
/// `q | j << (lo - 6) | x_high << (lo - 6 + k)` at `shared` ([`lane_evals_strided`], one pass over
/// the segment's words, `2^(lo - 6)` interleaved word columns at a time).
pub(crate) fn fold_shared<E: ChallengeField>(seg: &[u64], vars: usize, lo: usize, shared: &[E]) -> Vec<E> {
    let k = shared.len();
    debug_assert!(lo >= BIT_VARS && vars >= lo + k && seg.len() == 1 << (vars - BIT_VARS));
    let stride = 1usize << (lo - BIT_VARS);
    let mut m = vec![E::ZERO; 1 << (vars - k)];
    for h in 0..1usize << (vars - lo - k) {
        let base = h << (lo - BIT_VARS + k);
        #[cfg(feature = "vulkan")]
        if let Some(folded) = crate::gpu::maybe_lane_fold(&seg[base..base + (stride << k)], stride, || eq_table(shared)) {
            m[h << lo..][..folded.len()].copy_from_slice(&folded);
            continue;
        }
        let lanes = lane_evals_strided(1 << k, stride, |i| seg[base + i], shared);
        for (q, s) in lanes.iter().enumerate() {
            m[(h << lo) | (q << BIT_VARS)..][..64].copy_from_slice(s);
        }
    }
    m
}

/// `h(x_2)` of a degree-2 round from its pair products `[h(0), h(1), c2]`, with
/// `c2 = sum (a0 + a1)(m0 + m1)` the leading coefficient: `h(0) + x_2 (h(0) + h(1) + c2) + x_2^2 c2`.
pub(crate) fn at_node2<E: ChallengeField>([h0, h1, c2]: [E; 3]) -> E {
    h0 ^ (h0 ^ h1 ^ c2).mul_node(2) ^ c2.mul_node(4)
}

/// `h(x_2)` from `(claim, h(0), c2)` where `claim = h(0) + h(1)` (`0` clmuls).
#[inline(always)]
fn at_node2_claim<E: ChallengeField>(claim: E, h0: E, c2: E) -> E {
    h0 ^ (claim ^ c2).mul_node(2) ^ c2.mul_node(4)
}

/// The index sum-check `sum_j access(j) M(j)`: the messages of `prove_multivariate_with` on
/// `[access, M]` with `f = v0 v1` and degree 2, `[h(0), h(x_2)]` at the domain node `x_2`.
/// Round 0 reads only the pairs `pairs` where `access` can be nonzero and their entries' words
/// ([`EntryWords::round0`]), and builds `M` folded at `r_0` from the words
/// ([`EntryWords::fold0`]): `M` itself is never materialized. The later rounds run one 2-mul SIMD
/// `pair_products_c02` pass each (`-33%` clmuls vs 3-mul `pair_products`). Returns the point and
/// `[access~(r), M~(r)]`.
fn prove_index<E: ChallengeField>(
    access: Vec<E>,
    pairs: &[usize],
    entries: &EntryWords<'_, E>,
    coord_luts: &[WordBitMap<E>],
    mut send: impl FnMut(&[E]) -> E,
) -> (Vec<E>, [E; 2]) {
    let sums = entries.round0(&access, pairs, coord_luts);
    let mut claim = sums[0] ^ sums[1];
    let r0 = send(&[sums[0], at_node2(sums)]);
    claim = sums[0] ^ (r0 * ((claim ^ sums[2]) ^ (r0 * sums[2])));
    let mut point = vec![r0];
    let mut a = fold_pairs_sparse(&access, pairs, r0);
    drop(access);
    let mut m = entries.fold0(r0);
    #[cfg(feature = "vulkan")]
    if a.len() > 1
        && let Some((mut session, auto)) = crate::gpu::maybe_start_pointer_link_batch_gpu(&a, &m)
    {
        let rem_rounds = a.len().trailing_zeros() as usize;
        let mut bound = Vec::with_capacity(rem_rounds);
        let mut fallback_from: Option<usize> = None;
        for i in 0..rem_rounds {
            let [h0, _, c2]: [E; 3] = match session.round_pair_products() {
                Ok(c) => c,
                Err(_) if auto => {
                    crate::gpu::record_cpu_fallback();
                    fallback_from = Some(i);
                    break;
                }
                Err(e) => panic!("Vulkan PointerLinkCo index sumcheck round failed inside try_with_gpu scope: {e}"),
            };
            let r = send(&[h0, at_node2_claim(claim, h0, c2)]);
            claim = h0 ^ (r * ((claim ^ c2) ^ (r * c2)));
            point.push(r);
            bound.push(r);
            if let Err(e) = session.bind_checked(r) {
                if auto {
                    crate::gpu::record_cpu_fallback();
                    fallback_from = Some(i + 1);
                    break;
                }
                panic!("Vulkan PointerLinkCo index sumcheck bind failed inside try_with_gpu scope: {e}");
            }
        }
        crate::gpu::record_dense_session_stats(session.stats());
        if let Some(start_i) = fallback_from {
            for b in bound {
                a = fold(&a, b);
                m = fold(&m, b);
            }
            for _ in start_i..rem_rounds {
                let [h0, c2] = pair_products_c02(&a, &m);
                let r = send(&[h0, at_node2_claim(claim, h0, c2)]);
                claim = h0 ^ (r * ((claim ^ c2) ^ (r * c2)));
                a = fold(&a, r);
                m = fold(&m, r);
                point.push(r);
            }
            return (point, [a[0], m[0]]);
        }
        let (a_fin, m_fin): (E, E) = session.final_wm().expect("all index variables bound");
        return (point, [a_fin, m_fin]);
    }
    while a.len() > 1 {
        let [h0, c2] = pair_products_c02(&a, &m);
        let r = send(&[h0, at_node2_claim(claim, h0, c2)]);
        claim = h0 ^ (r * ((claim ^ c2) ^ (r * c2)));
        a = fold(&a, r);
        m = fold(&m, r);
        point.push(r);
    }
    (point, [a[0], m[0]])
}

/// Fill `w_buf` with `eq(tau_rest, base..base + w_buf.len())` from a `StreamingEq`.
#[inline]
fn fill_streaming_eq<E: ChallengeField>(eq: &StreamingEq<E>, base: usize, w_buf: &mut [E]) {
    let lo_len = eq.lo_len();
    let mut done = 0usize;
    while done < w_buf.len() {
        let pos = base + done;
        let off = pos % lo_len;
        let take = (lo_len - off).min(w_buf.len() - done);
        let scale = eq.block_scale(pos / lo_len);
        if scale == E::ZERO {
            w_buf[done..done + take].fill(E::ZERO);
        } else {
            scale_slice(scale, &eq.lo_table()[off..off + take], &mut w_buf[done..done + take]);
        }
        done += take;
    }
}

/// `log2` of the rows a row sum-check starts with tables of, those of all the hosts that share its rounds
/// (a table entry a row for each of `en`, `v` and the two halves of every chunk: `1.25 GiB` for three
/// chunks at `GF(2^320)`). The unit tests' hosts take both ways.
const ROW_TABLE_VARS: usize = if cfg!(test) { 3 } else { 22 };
/// Rounds hosts of more rows run without them at most: a round makes every row again.
const ROW_ROUNDS_WITHOUT_TABLES: usize = 4;

/// A run of a host's rows, by columns.
struct RowCols<E> {
    en: Vec<E>,
    v: Vec<E>,
    chunks: Vec<Vec<E>>,
    mirrors: Vec<Vec<E>>,
}

impl<E: ChallengeField> RowCols<E> {
    fn new(d: usize, rows: usize) -> Self {
        let col = || vec![E::ZERO; rows];
        Self { en: col(), v: col(), chunks: (0..d).map(|_| col()).collect(), mirrors: (0..d).map(|_| col()).collect() }
    }

    fn columns(&mut self) -> impl Iterator<Item = &mut Vec<E>> {
        [&mut self.en, &mut self.v].into_iter().chain(&mut self.chunks).chain(&mut self.mirrors)
    }

    fn resize(&mut self, rows: usize) {
        self.columns().for_each(|c| c.resize(rows, E::ZERO));
    }

    /// Fold every column at `r`, through `spare`'s buffers.
    fn fold(&mut self, r: E, spare: &mut Self) {
        for (c, s) in self.columns().zip(spare.columns()) {
            s.resize(c.len() / 2, E::ZERO);
            fold_slice(c, r, s);
            core::mem::swap(c, s);
        }
    }
}

/// One host's row sum-check over `eq(tau, row) * (mu * en * (prod chunk_i + lambda2 * V)
/// + lambda * sum alpha_i * chunk_i * mirror_i)`, a round at a time: [`Self::message`] makes a round's
/// message and [`Self::bind`] takes its challenge, so that a link's hosts can share their rounds
/// ([`prove_rows_shared`]). A parallel vectorized Gruen prover:
/// * factors `eq(tau, .)` out via Gruen (0 `eq_table` materialization, degree `d + 1` inner evals),
/// * pre-scales `V <- lambda2 * V` once before round 0 (`0` `lambda2` muls inside sumcheck),
/// * evaluates degree-2 mirror checks via SIMD [`weighted_pair_products`] + odd dot (pulling
///   `alpha_i` outside the pair loop),
/// * uses `0-clmul` `mul_node(u)` for interpolation nodes `u = 2..=d+1` and recovers `Q(1)` from
///   the running claim on rounds `1..`, emitting bit-for-bit identical `LABEL_ROW` messages.
///
/// The rows come from `fill(first, cols)`, which writes the rows from `first` on into `cols`. Where the
/// hosts that share the rounds have more than `2^ROW_TABLE_VARS` rows together, the first rounds run
/// without tables: a block of a round's entries is made from its rows and folded by the challenges so
/// far, in cache, each round again.
struct RowProver<'a, E: ChallengeField> {
    tau: &'a [E],
    mu: E,
    lambda: E,
    lambda2: E,
    alpha: &'a [E],
    // Constant `en == 1` across all rows is preserved under every multilinear fold (`1 + r*(1+1) = 1`),
    // letting us skip `en` folds/multiplies and collapse degree `d <= 2` row checks to pure SIMD.
    en_all_one: bool,
    fill: &'a (dyn Fn(usize, &mut RowCols<E>) + Sync),
    /// Rounds before the tables are written.
    without_tables: usize,
    en: Vec<E>,
    v_scaled: Vec<E>,
    chunks: Vec<Vec<E>>,
    mirrors: Vec<Vec<E>>,
    point: Vec<E>,
    k_pref: E,
    u_claim: E,
    /// The round polynomial without its `eq` factor, at the nodes, of the message last made.
    q_evals: Vec<E>,
    #[cfg(feature = "vulkan")]
    gpu_row: Option<(crate::gpu::RowSession<E>, bool)>,
    #[cfg(feature = "vulkan")]
    round_was_gpu: bool,
}

/// The entries `first ..` of a host's row tables that the challenges `bound` leave, into `cols`.
fn row_entries<E: ChallengeField>(
    fill: &(dyn Fn(usize, &mut RowCols<E>) + Sync),
    lambda2: E,
    first: usize,
    bound: &[E],
    cols: &mut RowCols<E>,
    spare: &mut RowCols<E>,
) {
    fill(first << bound.len(), cols);
    let v = core::mem::take(&mut cols.v);
    spare.v.resize(v.len(), E::ZERO);
    scale_slice(lambda2, &v, &mut spare.v);
    (cols.v, spare.v) = (core::mem::take(&mut spare.v), v);
    for &r in bound {
        cols.fold(r, spare);
    }
}

impl<'a, E: ChallengeField> RowProver<'a, E> {
    /// `rows_together`: the rows of all the hosts whose tables are in memory beside this one's, its own among them.
    #[allow(clippy::too_many_arguments)]
    fn new(
        rows_together: usize,
        tau: &'a [E],
        mu: E,
        lambda: E,
        lambda2: E,
        alpha: &'a [E],
        en_all_one: bool,
        fill: &'a (dyn Fn(usize, &mut RowCols<E>) + Sync),
    ) -> Self {
        let (vars, d) = (tau.len(), alpha.len());
        #[cfg(feature = "vulkan")]
        let gpu_plan = crate::gpu::preflight_pointer_link_row_gpu::<E>(vars, d, en_all_one);
        #[cfg(feature = "vulkan")]
        let on_device = gpu_plan.is_some();
        #[cfg(not(feature = "vulkan"))]
        let on_device = false;
        let over = (rows_together.next_power_of_two().trailing_zeros() as usize).saturating_sub(ROW_TABLE_VARS);
        let without_tables = if on_device { 0 } else { over.min(ROW_ROUNDS_WITHOUT_TABLES).min(vars) };
        let mut p = Self {
            tau,
            mu,
            lambda,
            lambda2,
            alpha,
            en_all_one,
            fill,
            without_tables,
            en: Vec::new(),
            v_scaled: Vec::new(),
            chunks: vec![Vec::new(); d],
            mirrors: vec![Vec::new(); d],
            point: Vec::with_capacity(vars),
            k_pref: E::ONE,
            u_claim: E::ZERO,
            q_evals: Vec::new(),
            #[cfg(feature = "vulkan")]
            gpu_row: None,
            #[cfg(feature = "vulkan")]
            round_was_gpu: false,
        };
        if without_tables == 0 {
            p.write_tables();
        }
        #[cfg(feature = "vulkan")]
        if let Some(plan) = gpu_plan {
            p.gpu_row = crate::gpu::start_pointer_link_row_gpu(
                plan,
                &p.v_scaled,
                &p.chunks,
                &p.mirrors,
                if en_all_one { None } else { Some(&p.en[..]) },
                &tau[1..],
            );
            if p.gpu_row.is_some() {
                // Tables now reside in VRAM; drop the host copy immediately instead of holding
                // gigabytes of dense tables in RAM alongside the device buffers.
                p.clear_host_tables();
            }
        }
        p
    }

    #[cfg(feature = "vulkan")]
    fn clear_host_tables(&mut self) {
        self.en = Vec::new();
        self.v_scaled = Vec::new();
        for c in &mut self.chunks {
            *c = Vec::new();
        }
        for m in &mut self.mirrors {
            *m = Vec::new();
        }
    }

    fn vars(&self) -> usize {
        self.tau.len()
    }

    /// The tables that the challenges so far leave.
    fn write_tables(&mut self) {
        let (vars, d) = (self.tau.len(), self.alpha.len());
        let (fill, lambda2, bound, en_all_one) = (self.fill, self.lambda2, &self.point[..], self.en_all_one);
        let len = 1usize << (vars - bound.len());
        let num_cols = (if en_all_one { 1 } else { 2 }) + 2 * d;
        let mut cols: Vec<Vec<E>> = (0..num_cols).map(|_| par::fill_vec(len, E::ZERO, 1 << 12, |_, _| {})).collect();
        let outs: Vec<tile::Out<'_, E>> = cols.iter_mut().map(|c| tile::Out::new(c)).collect();
        let run = (1usize << 12).min(len);
        dsig_field::traffic::stream(0, outs.len() * len * E::BYTES);
        par::fold_range(
            len / run,
            1,
            || (RowCols::new(d, run << bound.len()), RowCols::new(d, 0)),
            |(mut cols, mut spare), i| {
                cols.resize(run << bound.len());
                row_entries(fill, lambda2, i * run, bound, &mut cols, &mut spare);
                let mut col_idx = 0usize;
                if !en_all_one {
                    // SAFETY: run `i` alone writes its entries of every column.
                    unsafe { outs[col_idx].range(i * run, run) }.copy_from_slice(&cols.en);
                    col_idx += 1;
                }
                // SAFETY: run `i` alone writes its entries of every column.
                unsafe { outs[col_idx].range(i * run, run) }.copy_from_slice(&cols.v);
                col_idx += 1;
                for col in cols.chunks.iter().chain(&cols.mirrors) {
                    // SAFETY: run `i` alone writes its entries of every column.
                    unsafe { outs[col_idx].range(i * run, run) }.copy_from_slice(col);
                    col_idx += 1;
                }
                (cols, spare)
            },
            |a, _| a,
        );
        drop(outs);
        let base = if en_all_one { 1 } else { 2 };
        self.mirrors = cols.split_off(base + d);
        self.chunks = cols.split_off(base);
        self.v_scaled = cols.pop().expect("the v column");
        self.en = if en_all_one { Vec::new() } else { cols.pop().expect("the en column") };
    }

    /// The sums of the round after `self.point`: the summand without `eq` at the nodes, and each
    /// chunk's mirror products.
    fn round_sums(&self, need_u1: bool) -> (Vec<E>, Vec<[E; 3]>) {
        let (vars, d) = (self.tau.len(), self.alpha.len());
        let q_deg = d + 1;
        let round = self.point.len();
        let (fill, lambda2, en_all_one, without_tables) = (self.fill, self.lambda2, self.en_all_one, self.without_tables);
        let (point, en, v_scaled, chunks, mirrors) = (&self.point[..], &self.en, &self.v_scaled, &self.chunks, &self.mirrors);
        let threads = par::threads().max(1);
        let pairs = 1usize << (vars - round - 1);
        let eq = StreamingEq::new(&self.tau[round + 1..]);
        let blk_pairs = (pairs / (threads * 2)).clamp(64, 512).min(pairs).max(1);
        let blocks = pairs.div_ceil(blk_pairs);
        par::fold_range(
            blocks,
            1,
            || {
                (
                    vec![E::ZERO; q_deg + 1],
                    vec![[E::ZERO; 3]; d],
                    vec![E::ZERO; blk_pairs],
                    vec![E::ZERO; d],
                    vec![E::ZERO; d],
                    vec![E::ZERO; if d == 1 && !en_all_one { 2 * blk_pairs } else { 0 }],
                    (RowCols::new(d, 0), RowCols::new(d, 0)),
                )
            },
            |(mut e_sum, mut m_sum, mut w_buf, mut c0s, mut dcs, mut cv_buf, mut made), blk| {
                let start = blk * blk_pairs;
                let n = (pairs - start).min(blk_pairs);
                fill_streaming_eq(&eq, start, &mut w_buf[..n]);
                // The block's entries, off the tables or made here; `lo .. hi` are its own.
                let (cols, spare) = &mut made;
                let (lo, hi) = if round < without_tables {
                    cols.resize(2 * n << round);
                    row_entries(fill, lambda2, 2 * start, point, cols, spare);
                    (0, 2 * n)
                } else {
                    (2 * start, 2 * (start + n))
                };
                let (en, v_scaled, chunks, mirrors) =
                    if round < without_tables { (&cols.en, &cols.v, &cols.chunks, &cols.mirrors) } else { (en, v_scaled, chunks, mirrors) };

                for i in 0..d {
                    let [p0, p1, pinf] = weighted_pair_products_01inf(&w_buf[..n], &chunks[i][lo..hi], &mirrors[i][lo..hi]);
                    m_sum[i][0] ^= p0;
                    m_sum[i][1] ^= p1;
                    m_sum[i][2] ^= pinf;
                }

                if en_all_one && d == 2 {
                    let [p0, p1, pinf] = weighted_pair_products_01inf(&w_buf[..n], &chunks[0][lo..hi], &chunks[1][lo..hi]);
                    let (mut v0_sum, mut v1_sum) = (E::ZERO, E::ZERO);
                    for j in 0..n {
                        let wj = w_buf[j];
                        v0_sum ^= wj * v_scaled[lo + 2 * j];
                        v1_sum ^= wj * v_scaled[lo + 2 * j + 1];
                    }
                    let dp = p0 ^ p1;
                    let dv = v0_sum ^ v1_sum;
                    e_sum[0] ^= p0 ^ v0_sum;
                    e_sum[1] ^= p1 ^ v1_sum;
                    for u in 2..=q_deg {
                        let nu = u as u64;
                        let xu = E::domain_node(nu);
                        let pu = p0 ^ dp.mul_node(nu) ^ ((xu * (E::ONE ^ xu)) * pinf);
                        let vu = v0_sum ^ dv.mul_node(nu);
                        e_sum[u] ^= pu ^ vu;
                    }
                } else if en_all_one && d == 1 {
                    let (mut s0, mut s1) = (E::ZERO, E::ZERO);
                    for j in 0..n {
                        let wj = w_buf[j];
                        s0 ^= wj * (chunks[0][lo + 2 * j] ^ v_scaled[lo + 2 * j]);
                        s1 ^= wj * (chunks[0][lo + 2 * j + 1] ^ v_scaled[lo + 2 * j + 1]);
                    }
                    let ds = s0 ^ s1;
                    e_sum[0] ^= s0;
                    e_sum[1] ^= s1;
                    for u in 2..=q_deg {
                        e_sum[u] ^= s0 ^ ds.mul_node(u as u64);
                    }
                } else if !en_all_one && d == 1 {
                    for k in 0..2 * n {
                        cv_buf[k] = chunks[0][lo + k] ^ v_scaled[lo + k];
                    }
                    let [p0, p1, pinf] = weighted_pair_products_01inf(&w_buf[..n], &en[lo..hi], &cv_buf[..2 * n]);
                    let dp = p0 ^ p1;
                    e_sum[0] ^= p0;
                    e_sum[1] ^= p1;
                    for u in 2..=q_deg {
                        let nu = u as u64;
                        let xu = E::domain_node(nu);
                        e_sum[u] ^= p0 ^ dp.mul_node(nu) ^ ((xu * (E::ONE ^ xu)) * pinf);
                    }
                } else {
                    for j in 0..n {
                        let wj = w_buf[j];
                        if wj == E::ZERO {
                            continue;
                        }
                        let idx = lo + 2 * j;
                        let (en0, en1) = if en_all_one {
                            (E::ONE, E::ONE)
                        } else {
                            (en[idx], en[idx + 1])
                        };
                        if en0 == E::ZERO && en1 == E::ZERO {
                            continue;
                        }
                        let (v0, v1) = (v_scaled[idx], v_scaled[idx + 1]);
                        let (den, dv) = (en0 ^ en1, v0 ^ v1);
                        let mut prod0 = E::ONE;
                        let mut prod1 = E::ONE;
                        for i in 0..d {
                            let c0 = chunks[i][idx];
                            let c1 = chunks[i][idx + 1];
                            c0s[i] = c0;
                            dcs[i] = c0 ^ c1;
                            prod0 *= c0;
                            if need_u1 {
                                prod1 *= c1;
                            }
                        }
                        if en0 == E::ONE && den == E::ZERO {
                            e_sum[0] ^= wj * (prod0 ^ v0);
                            if need_u1 {
                                e_sum[1] ^= wj * (prod1 ^ v1);
                            }
                            for u in 2..=q_deg {
                                let nu = u as u64;
                                let v_u = v0 ^ dv.mul_node(nu);
                                let mut prod_u = c0s[0] ^ dcs[0].mul_node(nu);
                                for i in 1..d {
                                    prod_u *= c0s[i] ^ dcs[i].mul_node(nu);
                                }
                                e_sum[u] ^= wj * (prod_u ^ v_u);
                            }
                        } else {
                            if en0 != E::ZERO {
                                e_sum[0] ^= wj * (if en0 == E::ONE { prod0 ^ v0 } else { en0 * (prod0 ^ v0) });
                            }
                            if need_u1 && en1 != E::ZERO {
                                e_sum[1] ^= wj * (if en1 == E::ONE { prod1 ^ v1 } else { en1 * (prod1 ^ v1) });
                            }
                            for u in 2..=q_deg {
                                let nu = u as u64;
                                let en_u = en0 ^ den.mul_node(nu);
                                let v_u = v0 ^ dv.mul_node(nu);
                                let mut prod_u = c0s[0] ^ dcs[0].mul_node(nu);
                                for i in 1..d {
                                    prod_u *= c0s[i] ^ dcs[i].mul_node(nu);
                                }
                                e_sum[u] ^= wj * (en_u * (prod_u ^ v_u));
                            }
                        }
                    }
                }
                (e_sum, m_sum, w_buf, c0s, dcs, cv_buf, made)
            },
            |(mut ea, mut ma, w_buf, c0s, dcs, cv_buf, made), (eb, mb, ..)| {
                for (x, y) in ea.iter_mut().zip(&eb) {
                    *x ^= *y;
                }
                for (x, y) in ma.iter_mut().zip(&mb) {
                    x[0] ^= y[0];
                    x[1] ^= y[1];
                    x[2] ^= y[2];
                }
                (ea, ma, w_buf, c0s, dcs, cv_buf, made)
            },
        )
        .pipe_row()
    }

    /// The message of the round after the challenges bound so far: the round polynomial at the
    /// nodes `0, 2, .., row_deg`.
    fn message(&mut self) -> Vec<E> {
        let d = self.alpha.len();
        let (q_deg, row_deg) = (d + 1, (d + 2).max(3));
        debug_assert_eq!(row_deg, q_deg + 1);
        let round = self.point.len();
        let tau_t = self.tau[round];
        let need_u1 = round == 0 || tau_t == E::ZERO;

        #[cfg(feature = "vulkan")]
        let pre: Option<(Vec<E>, Vec<[E; 3]>)> = self.gpu_row.as_mut().map(|(sess, _)| sess.take_round_eval());
        #[cfg(feature = "vulkan")]
        {
            self.round_was_gpu = pre.is_some();
        }
        #[cfg(not(feature = "vulkan"))]
        let pre: Option<(Vec<E>, Vec<[E; 3]>)> = None;
        let (e_acc, m_acc) = match pre {
            Some(ev) => ev,
            None => self.round_sums(need_u1),
        };

        // Combine degree-2 mirror polynomial across chunks (pulling `alpha[i]` outside pair sum).
        let (mut m0, mut m1, mut minf) = (E::ZERO, E::ZERO, E::ZERO);
        for i in 0..d {
            let ai = self.alpha[i];
            m0 ^= ai * m_acc[i][0];
            m1 ^= ai * m_acc[i][1];
            minf ^= ai * m_acc[i][2];
        }
        let dm = m0 ^ m1;

        let (mu, lambda) = (self.mu, self.lambda);
        let mut q_evals = vec![E::ZERO; q_deg + 1];
        q_evals[0] = (mu * e_acc[0]) ^ (lambda * m0);
        q_evals[1] = if need_u1 {
            (mu * e_acc[1]) ^ (lambda * m1)
        } else {
            (self.u_claim ^ ((E::ONE ^ tau_t) * q_evals[0])) * tau_t.inverse()
        };
        for u in 2..=q_deg {
            let xu = E::domain_node(u as u64);
            let mu_val = m0 ^ (xu * dm) ^ ((xu * (E::ONE ^ xu)) * minf);
            q_evals[u] = (mu * e_acc[u]) ^ (lambda * mu_val);
        }
        let q_top = interpolate_at(&q_evals, E::domain_node(row_deg as u64));

        let (k_pref, one_tau) = (self.k_pref, E::ONE ^ tau_t);
        let mut msg = Vec::with_capacity(row_deg);
        msg.push(k_pref * one_tau * q_evals[0]);
        for u in 2..=q_deg {
            msg.push(k_pref * (one_tau ^ E::domain_node(u as u64)) * q_evals[u]);
        }
        msg.push(k_pref * (one_tau ^ E::domain_node(row_deg as u64)) * q_top);
        self.q_evals = q_evals;
        msg
    }

    /// Take the challenge of the round whose message was just made.
    fn bind(&mut self, r: E) {
        let vars = self.tau.len();
        let round = self.point.len();
        let one_tau = E::ONE ^ self.tau[round];
        self.point.push(r);
        self.u_claim = interpolate_at(&self.q_evals, r);
        self.k_pref *= one_tau ^ r;

        #[cfg(feature = "vulkan")]
        if self.round_was_gpu {
            let tau = self.tau;
            let next_tau_rest = if round + 2 <= vars { &tau[round + 2..] } else { &[] };
            let next_need_u1 = round + 1 < vars && tau[round + 1] == E::ZERO;
            let (mut sess, auto) = self.gpu_row.take().expect("gpu_row live");
            match sess.bind_and_advance(r, next_tau_rest, next_need_u1) {
                Ok(None) => {
                    self.gpu_row = Some((sess, auto));
                }
                Ok(Some(tail)) => {
                    crate::gpu::record_pointer_link_row_stats(sess.stats());
                    self.v_scaled = tail.v_scaled;
                    self.chunks = tail.chunks;
                    self.mirrors = tail.mirrors;
                    if let Some(en_tail) = tail.en {
                        self.en = en_tail;
                    }
                }
                Err(e) if auto => {
                    if crate::slab::trace_enabled() {
                        eprintln!("[slab] pointer_link row GPU bind fallback at round {round}: {e}");
                    }
                    crate::gpu::record_cpu_fallback();
                    crate::gpu::record_pointer_link_row_stats(sess.stats());
                    self.write_tables();
                }
                Err(e) => panic!(
                    "Vulkan PointerLinkCo row sumcheck bind failed inside try_with_gpu scope: {e}"
                ),
            }
            return;
        }
        let _ = vars;

        if round + 1 < self.without_tables {
            return;
        }
        if round + 1 == self.without_tables {
            self.write_tables();
            return;
        }
        if !self.en_all_one {
            self.en = fold(&self.en, r);
        }
        self.v_scaled = fold(&self.v_scaled, r);
        for c in &mut self.chunks {
            *c = fold(c, r);
        }
        for m in &mut self.mirrors {
            *m = fold(m, r);
        }
    }

    /// The rows' values at the row point, after the last round: `en`, the compressed coordinates
    /// `V`, each chunk and each mirror.
    fn finals(&self) -> (E, E, Vec<E>, Vec<E>) {
        let en_val = if self.en_all_one { E::ONE } else { self.en[0] };
        let v_val = if self.lambda2 != E::ZERO { self.v_scaled[0] * self.lambda2.inverse() } else { E::ZERO };
        (en_val, v_val, self.chunks.iter().map(|c| c[0]).collect(), self.mirrors.iter().map(|m| m[0]).collect())
    }

    /// What the sum-check ends at, after the last round: `eq(tau, point)` times the summand of the
    /// rows' values.
    fn end(&self) -> E {
        let en_val = if self.en_all_one { E::ONE } else { self.en[0] };
        let prod = self.chunks.iter().fold(E::ONE, |acc, c| acc * c[0]);
        let oh = self.alpha.iter().zip(&self.chunks).zip(&self.mirrors).fold(E::ZERO, |acc, ((&a, c), m)| acc ^ (a * c[0] * m[0]));
        self.k_pref * ((self.mu * en_val * (prod ^ self.v_scaled[0])) ^ (self.lambda * oh))
    }
}

/// A host's row sum-check on its own target: its rounds, its row point and its rows' values there.
fn prove_rows_own<E: ChallengeField>(mut p: RowProver<'_, E>, tx: &mut Tx<'_, E>) -> (Vec<Vec<E>>, Vec<E>, (E, E, Vec<E>, Vec<E>)) {
    let mut rounds = Vec::with_capacity(p.vars());
    for _ in 0..p.vars() {
        let sent = tx.send(LABEL_ROW, &p.message());
        let r = tx.draw_challenge();
        rounds.push(sent);
        p.bind(r);
    }
    let finals = p.finals();
    (rounds, core::mem::take(&mut p.point), finals)
}

/// The row sum-checks of a link's hosts as one, over as many variables as the host with most rows
/// has (Lean `PanZk.Zkvm.HiddenPointer.PLink.rowTAll`). A host of fewer variables keeps its own low
/// ones: its `eq(tau_k, .)` stands on the zero suffix of the others and its rows repeat along them,
/// so over the cube its summand sums to its own row sum, its row point is the first `row_vars` of
/// the one point, and after its own rounds its round polynomial is its end value times
/// `prod_j (1 + r_j) (1 + X)` over the rounds since. No host has a coin of its own and none enters
/// late. Returns the rounds, the point and each host's rows' values at its prefix of the point.
///
/// Every host's row tables are in memory at once: [`RowProver::new`] is told the rows of all of them.
fn prove_rows_shared<E: ChallengeField>(
    mut hosts: Vec<RowProver<'_, E>>,
    row_deg: usize,
    tx: &mut Tx<'_, E>,
) -> (Vec<Vec<E>>, Vec<E>, Vec<(E, E, Vec<E>, Vec<E>)>) {
    let n = hosts.iter().map(RowProver::vars).max().unwrap_or(0);
    // A host past its own rounds: its end value times the selector of the rounds since.
    let mut done: Vec<Option<E>> = hosts.iter().map(|p| (p.vars() == 0).then(|| p.end())).collect();
    let (mut rounds, mut point) = (Vec::with_capacity(n), Vec::with_capacity(n));
    for _ in 0..n {
        let mut msg = vec![E::ZERO; row_deg];
        for (p, tail) in hosts.iter_mut().zip(&done) {
            match tail {
                Some(c) => {
                    msg[0] ^= *c;
                    for u in 2..=row_deg {
                        msg[u - 1] ^= *c * (E::ONE ^ E::domain_node(u as u64));
                    }
                }
                None => {
                    for (m, x) in msg.iter_mut().zip(p.message()) {
                        *m ^= x;
                    }
                }
            }
        }
        let sent = tx.send(LABEL_ROW, &msg);
        let r = tx.draw_challenge();
        rounds.push(sent);
        point.push(r);
        for (p, tail) in hosts.iter_mut().zip(&mut done) {
            match tail {
                Some(c) => *c *= E::ONE ^ r,
                None => {
                    p.bind(r);
                    if p.point.len() == p.vars() {
                        *tail = Some(p.end());
                    }
                }
            }
        }
    }
    let finals = hosts.iter().map(RowProver::finals).collect();
    (rounds, point, finals)
}

trait RowFoldOut<A, B> {
    fn pipe_row(self) -> (A, B);
}
impl<A, B, C, D, E, F, G> RowFoldOut<A, B> for (A, B, C, D, E, F, G) {
    #[inline(always)]
    fn pipe_row(self) -> (A, B) {
        (self.0, self.1)
    }
}

/// `access` folded at `r0` where only the pairs `pairs` can be nonzero.
pub(crate) fn fold_pairs_sparse<E: ChallengeField>(access: &[E], pairs: &[usize], r0: E) -> Vec<E> {
    let mut out = vec![E::ZERO; access.len() / 2];
    for &y in pairs {
        let (a0, a1) = (access[2 * y], access[2 * y + 1]);
        out[y] = a0 ^ (r0 * (a0 ^ a1));
    }
    out
}

/// The distinct pairs `j >> 1` of the touched entries `touched`.
pub(crate) fn touched_pairs(mut touched: Vec<usize>) -> Vec<usize> {
    for j in &mut touched {
        *j >>= 1;
    }
    touched.sort_unstable();
    touched.dedup();
    touched
}

/// Write every pointer word of `hosts` from the host and target words already in `words` (see
/// [`PointerLinkCo::fill_pointers`]). No pointer segment is another's, a host's or the target's
/// (`PointerLinkCo::check`), so they are written where they lie while the others are read.
fn fill_link_pointers(t: &LinkTarget, hosts: &[LinkHost], widths: &[usize], layout: &Layout, words: &mut [u64]) {
    let w = t.entry_vars();
    let mut order: Vec<usize> = (0..hosts.len()).collect();
    order.sort_by_key(|&k| layout.word_range(hosts[k].ptr_seg).start);
    // The words before, between and after the pointer segments, each run with where it starts.
    let mut kept: Vec<(usize, &[u64])> = Vec::with_capacity(hosts.len() + 1);
    let mut pointers: Vec<(&LinkHost, &mut [u64])> = Vec::with_capacity(hosts.len());
    let (mut rest, mut at) = (words, 0);
    for k in order {
        let own = layout.word_range(hosts[k].ptr_seg);
        let (before, after) = rest.split_at_mut(own.start - at);
        let (mine, after) = after.split_at_mut(own.len());
        kept.push((at, before));
        pointers.push((&hosts[k], mine));
        (rest, at) = (after, own.end);
    }
    kept.push((at, rest));
    let read = |seg: SegId| {
        let r = layout.word_range(seg);
        let (from, run) = kept[kept.partition_point(|(from, _)| *from <= r.start) - 1];
        &run[r.start - from..r.end - from]
    };
    let records = (!t.indexed).then(|| records::Records::new(t, read));
    for (h, pointers) in pointers {
        let table = read(h.seg);
        let lane_words = 1usize << (h.stride_vars - BIT_VARS);
        let slots = 1usize << h.port_vars();
        par::for_each_aligned_chunk_mut(pointers, slots, 256usize.div_ceil(h.ports.len()), |from, part| {
            for (i, out) in part.chunks_exact_mut(slots).enumerate() {
                let lane = &table[(from / slots + i) * lane_words..][..lane_words];
                for (port, out) in h.ports.iter().zip(out) {
                    let sigma = if lane[port.en_word] & 1 == 0 {
                        0
                    } else if let Some(a) = port.addr_word {
                        lane[a] as usize & ((1 << w) - 1)
                    } else {
                        let values = port.val_words.iter().map(|&v| lane[v]);
                        records.as_ref().and_then(|r| r.find(values)).unwrap_or(0)
                    };
                    *out = PointerLinkCo::<BinExt>::encode_pointer(widths, sigma);
                }
            }
        });
    }
}

/// `sum_b weights[b] bit_b(word)` for `weights = scale * eq_b` (byte tables, [`WordBitMap`]).
pub(crate) fn scaled_lut<E: ChallengeField>(eq_b: &[E], scale: E) -> WordBitMap<E> {
    WordBitMap::new(&core::array::from_fn(|b| scale * eq_b[b]))
}

/// The entry table `M(j) = sum_c gamma_c T_c,tau(j) (+ gamma_a idx_tau(j))` over the `2^w`
/// entries (the parts at their offsets, zero records elsewhere), read from the target's words:
/// each coordinate of an entry is one byte-table read of its word ([`scaled_lut`] of
/// `scale gamma_c eq(tau_b, .)`). No column and no `M` is materialized.
pub(crate) struct EntryWords<'a, E: ChallengeField = BinExt> {
    t: &'a LinkTarget,
    layout: &'a Layout,
    words: &'a [u64],
    first: Vec<usize>,
    gamma: Vec<E>,
    pub(crate) eq_b: Vec<E>,
}

impl<'a, E: ChallengeField> EntryWords<'a, E> {
    pub(crate) fn new(t: &'a LinkTarget, layout: &'a Layout, words: &'a [u64], gamma: &[E], eq_b: &[E]) -> Self {
        Self { t, layout, words, first: t.placement().1, gamma: gamma.to_vec(), eq_b: eq_b.to_vec() }
    }

    /// One byte table per coordinate for the weights `scale gamma_c eq(tau_b, .)`.
    fn luts(&self, scale: E) -> Vec<WordBitMap<E>> {
        self.gamma.iter().map(|&g| scaled_lut(&self.eq_b, g * scale)).collect()
    }

    /// `M(j)` under the coordinate tables `luts` (scaled `M`).
    fn value(&self, luts: &[WordBitMap<E>], j: usize) -> E {
        let ncol = self.t.columns();
        let mut v = if self.t.indexed { luts[ncol].eval(j as u64) } else { E::ZERO };
        for (p, &f) in self.t.parts.iter().zip(&self.first) {
            if (f..f + (1 << p.entry_vars)).contains(&j) {
                let seg = &self.words[self.layout.word_range(p.seg)];
                v = (0..ncol).fold(v, |acc, c| acc ^ luts[c].eval(seg[p.word_of(c, j - f)]));
                break;
            }
        }
        v
    }

    /// `[sum a0 m0, sum a1 m1, sum (a0 + a1)(m0 + m1)]` over the pairs `(2y, 2y + 1)` of `pairs`:
    /// the first round's pair products when `access` vanishes on every other pair.
    fn round0(&self, access: &[E], pairs: &[usize], luts: &[WordBitMap<E>]) -> [E; 3] {
        par::fold_range(
            pairs.len(),
            1 << 8,
            || [E::ZERO; 3],
            |[h0, h1, c2], i| {
                let y = pairs[i];
                let (a0, a1) = (access[2 * y], access[2 * y + 1]);
                let (m0, m1) = (self.value(luts, 2 * y), self.value(luts, 2 * y + 1));
                [h0 ^ (a0 * m0), h1 ^ (a1 * m1), c2 ^ ((a0 ^ a1) * (m0 ^ m1))]
            },
            |x, y| [x[0] ^ y[0], x[1] ^ y[1], x[2] ^ y[2]],
        )
    }

    /// `M` folded at `r0`, `(1 + r0) M(2y) + r0 M(2y + 1)`, from the words: two scaled tables per
    /// coordinate evaluated 8 words at a time via [`WordBitMap::eval8`], no field multiplication per entry.
    pub(crate) fn fold0(&self, r0: E) -> Vec<E> {
        let (l0, l1) = (self.luts(E::ONE ^ r0), self.luts(r0));
        let ncol = self.t.columns();
        let mut m = vec![E::ZERO; 1 << (self.t.entry_vars() - 1)];
        for (p, &f) in self.t.parts.iter().zip(&self.first) {
            let seg = &self.words[self.layout.word_range(p.seg)];
            let entry = |luts: &[WordBitMap<E>], j: usize| (0..ncol).fold(E::ZERO, |acc, c| acc ^ luts[c].eval(seg[p.word_of(c, j)]));
            if p.entry_vars == 0 {
                m[f >> 1] ^= entry(if f & 1 == 0 { &l0 } else { &l1 }, 0);
                continue;
            }
            par::for_each_chunk_mut(&mut m[f >> 1..(f >> 1) + (1 << (p.entry_vars - 1))], 1 << 11, |off, out| {
                let mut chunks = out.chunks_exact_mut(8);
                let mut i = 0usize;
                for chunk in &mut chunks {
                    for c in 0..ncol {
                        let w0: [u64; 8] = core::array::from_fn(|u| seg[p.word_of(c, 2 * (off + i + u))]);
                        let w1: [u64; 8] = core::array::from_fn(|u| seg[p.word_of(c, 2 * (off + i + u) + 1)]);
                        if w0.iter().any(|&v| v != 0) {
                            let ev = l0[c].eval8(&w0);
                            for u in 0..8 {
                                chunk[u] ^= ev[u];
                            }
                        }
                        if w1.iter().any(|&v| v != 0) {
                            let ev = l1[c].eval8(&w1);
                            for u in 0..8 {
                                chunk[u] ^= ev[u];
                            }
                        }
                    }
                    i += 8;
                }
                for o in chunks.into_remainder() {
                    let j = 2 * (off + i);
                    *o ^= entry(&l0, j) ^ entry(&l1, j + 1);
                    i += 1;
                }
            });
        }
        if self.t.indexed {
            par::for_each_chunk_mut(&mut m, 1 << 12, |off, out| {
                let mut chunks = out.chunks_exact_mut(8);
                let mut i = 0usize;
                for chunk in &mut chunks {
                    let w0: [u64; 8] = core::array::from_fn(|u| (2 * (off + i + u)) as u64);
                    let w1: [u64; 8] = core::array::from_fn(|u| (2 * (off + i + u) + 1) as u64);
                    let e0 = l0[ncol].eval8(&w0);
                    let e1 = l1[ncol].eval8(&w1);
                    for u in 0..8 {
                        chunk[u] ^= e0[u] ^ e1[u];
                    }
                    i += 8;
                }
                for o in chunks.into_remainder() {
                    let j = 2 * (off + i);
                    *o ^= l0[ncol].eval(j as u64) ^ l1[ncol].eval(j as u64 + 1);
                    i += 1;
                }
            });
        }
        m
    }
}

/// Part `p`'s [`fold_shared`] at its entry point `r_<w_p`: its segment's lane values over the
/// slot and high variables.
pub(crate) fn part_lanes<E: ChallengeField>(layout: &Layout, words: &[u64], p: &TargetPart, r: &[E]) -> Vec<E> {
    fold_shared(&words[layout.word_range(p.seg)], layout.segment(p.seg).vars, p.slot_vars, &r[..p.entry_vars])
}

/// `sum_c gamma_c T_pc,tau~(r_<w_p)` of part `p` from its [`part_lanes`]: column `c`'s 64 lane
/// values weighted by `eq(tau_b, .)`.
fn part_value<E: ChallengeField>(p: &TargetPart, lanes: &[E], eq_b: &[E], gamma: &[E]) -> E {
    (0..p.columns.len()).zip(gamma).fold(E::ZERO, |acc, (c, &g)| {
        let at = p.free_word(c) << BIT_VARS;
        acc ^ (g * dot(eq_b, &lanes[at..at + 64]))
    })
}

/// [`PointerLinkCo::prove_batch_in`] for the gathers of a host of one lane (no shared block, the
/// free variables a word's 6 bits then the word): the same messages, read from the host's words
/// with no table of its bits. Claim `i` weighs bit `b` of word `q` by `beta^i eq(low_i, b) W_i(q)`,
/// `W_i(q)` the sum of its terms' coefficients at `q`. In the six bit rounds, with `r` the bound
/// bits, round `j`'s `h(0)` is `sum_i beta^i eq(low_i<j, r) (1 + low_ij) A_i(0)` and its leading
/// coefficient `sum_i beta^i eq(low_i<j, r) (A_i(0) + A_i(1))` (`eq(l, 0) + eq(l, 1) = 1`), where
/// `A_i(X) = sum_q W_i(q) sum_{z, b'} eq(r, z) eq(low_i>j, b') bit_(z, X, b')(q)`: per word a claim
/// reads, one byte-table read ([`WordBitMap`]) per `X`. The weights and the segment are then
/// tables over the words (`2^-6` of the bits), `W(q) = sum_i beta^i eq(low_i, r) W_i(q)` and
/// `m(q) = sum_b eq(r, b) bit_b(q)`, and the rounds go on as [`pair_products_c02`] passes.
pub(crate) fn prove_lane_gathers_in<E: ChallengeField>(
    table: &Bits<'_>,
    g: &SegClaims<E, Gather<E>, E>,
    tx: &mut Tx<'_, E>,
) -> (ClaimBatchProof<E>, Claim<E>) {
    debug_assert!(g.shared.is_empty() && g.lo == g.vars && g.vars >= BIT_VARS);
    let words = table.segment(g.seg);
    let beta = tx.draw_challenge();
    let free = g.free_vars();
    let mut claim = g.target(beta);
    let mut rounds = Vec::with_capacity(free);
    let mut x: Vec<E> = Vec::with_capacity(free);
    // Per claim: `beta^i`, its bit point and the words it reads with their summed coefficients.
    let mut scale = E::ONE;
    let mut reads: Vec<(E, &[E], Vec<(usize, E)>)> = Vec::with_capacity(g.claims.len());
    for (l, _) in &g.claims {
        debug_assert_eq!(l.low.len(), BIT_VARS);
        let mut at: Vec<(usize, E)> = l.terms.iter().map(|&(c, q)| (q, c)).collect();
        at.sort_unstable_by_key(|&(q, _)| q);
        at.dedup_by(|later, kept| {
            let same = later.0 == kept.0;
            if same {
                kept.1 ^= later.1;
            }
            same
        });
        reads.push((scale, &l.low, at));
        scale *= beta;
    }
    for j in 0..BIT_VARS {
        let eq_r = eq_table(&x[..j]);
        let (mut h0, mut c2) = (E::ZERO, E::ZERO);
        for (s, low, at) in &reads {
            let eq_hi = eq_table(&low[j + 1..]);
            let (mut u0, mut u1) = ([E::ZERO; 64], [E::ZERO; 64]);
            for (hi, &eh) in eq_hi.iter().enumerate() {
                for (z, &ez) in eq_r.iter().enumerate() {
                    let at_bit = z | (hi << (j + 1));
                    u0[at_bit] = ez * eh;
                    u1[at_bit | (1 << j)] = ez * eh;
                }
            }
            let (l0, l1) = (WordBitMap::new(&u0), WordBitMap::new(&u1));
            let (mut a0, mut a1) = (E::ZERO, E::ZERO);
            for &(q, c) in at {
                a0 ^= c * l0.eval(words[q]);
                a1 ^= c * l1.eval(words[q]);
            }
            let pre = *s * eq_eval(&low[..j], &x[..j]);
            h0 ^= pre * (E::ONE ^ low[j]) * a0;
            c2 ^= pre * (a0 ^ a1);
        }
        let sent = tx.send(LABEL_BATCH, &[h0, at_node2_claim(claim, h0, c2)]);
        let r = tx.draw_challenge();
        rounds.push(sent);
        x.push(r);
        claim = h0 ^ (r * ((claim ^ c2) ^ (r * c2)));
    }
    let n = 1usize << (free - BIT_VARS);
    let mut w = vec![E::ZERO; n];
    for (s, low, at) in &reads {
        let f = *s * eq_eval(low, &x);
        for &(q, c) in at {
            w[q] ^= f * c;
        }
    }
    let eq_bits = eq_table(&x);
    let lut = WordBitMap::new(&core::array::from_fn(|b| eq_bits[b]));
    let mut m: Vec<E> = Vec::with_capacity(n);
    let mut eights = words[..n].chunks_exact(8);
    for c in &mut eights {
        m.extend(lut.eval8(c.try_into().expect("eight words")));
    }
    m.extend(eights.remainder().iter().map(|&q| lut.eval(q)));
    for _ in BIT_VARS..free {
        let [h0, c2] = pair_products_c02(&w, &m);
        let sent = tx.send(LABEL_BATCH, &[h0, at_node2_claim(claim, h0, c2)]);
        let r = tx.draw_challenge();
        rounds.push(sent);
        x.push(r);
        claim = h0 ^ (r * ((claim ^ c2) ^ (r * c2)));
        w = fold(&w, r);
        m = fold(&m, r);
    }
    let value = tx.send(LABEL_BATCH_FINAL, &[m[0]])[0];
    let claim_out = (table.layout.lift(g.seg, &g.point(&x)), m[0]);
    (ClaimBatchProof { rounds, value }, claim_out)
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
        if target.parts.iter().any(|p| p.entry_vars >= 64) {
            return Err(PointerLinkError::Segment);
        }
        let (entry_vars, _) = target.try_placement().ok_or(PointerLinkError::Segment)?;
        let widths = Self::chunk_widths(entry_vars).ok_or(PointerLinkError::Segment)?;
        let co = Self { target, hosts, widths, described: true, shared_batches: false, field: core::marker::PhantomData };
        co.check(layout)?;
        Ok(co)
    }

}

impl<E: ChallengeField> PointerLinkCo<E> {
    /// This link over the challenge field `F`: the same target, hosts and ports.
    pub fn over<F: ChallengeField>(self) -> PointerLinkCo<F> {
        let Self { target, hosts, widths, described, shared_batches, field: _ } = self;
        PointerLinkCo { target, hosts, widths, described, shared_batches, field: core::marker::PhantomData }
    }

    /// Shared rounds: one row sum-check for all hosts in place of one a host ([`prove_rows_shared`]),
    /// on the index side's `access` and `rv` themselves, so the hosts send no shares; and one ragged
    /// sum-check for the claims of every segment (the parts, the host segments, the pointer
    /// segments) in place of a claim batch a segment ([`shared`]). Both parties select it in
    /// advance; it changes the challenge schedule and the masking budget. Lean
    /// `PanZk.Zkvm.HiddenPointer.pointerProg` is this verifier and `pointer_bound` its bound;
    /// `Dsig.Crypto.HiddenRun.Bound.shared` bounds the batch by `(K_s - 1 + E + 2n) / |S|` (`E`
    /// segments, `K_s` claims in the false segment, `n` variables). SemVM runs every link so.
    pub fn shared_batches(mut self) -> Self {
        self.shared_batches = true;
        self
    }

    /// A proof of this link's shape with every value zero (separate batches): what a verifier
    /// circuit is laid out against before it has a child's proof.
    pub fn zero_proof(&self, layout: &Layout) -> PointerLinkProof<E> {
        let z = E::ZERO;
        let batch = |free: usize| ClaimBatchProof { rounds: vec![vec![z; 2]; free], value: z };
        let tg = &self.target;
        let d = self.widths.len();
        PointerLinkProof {
            rv: z,
            index_rounds: vec![vec![z; 2]; tg.entry_vars()],
            t_vals: vec![z; tg.parts.len()],
            access: z,
            target_batches: tg.parts.iter().map(|p| batch(layout.segment(p.seg).vars - p.entry_vars)).collect(),
            hosts: self
                .hosts
                .iter()
                .map(|h| HostLinkProof {
                    access: z,
                    rv: z,
                    row_rounds: vec![vec![z; self.row_degree()]; h.row_vars()],
                    en: z,
                    val: z,
                    chunk: vec![z; d],
                    mirror: vec![z; d],
                    host_batch: batch(h.stride_vars),
                    ptr_batch: batch(BIT_VARS),
                })
                .collect(),
            shared: None,
        }
    }

    pub fn target(&self) -> &LinkTarget {
        &self.target
    }

    pub fn hosts(&self) -> &[LinkHost] {
        &self.hosts
    }

    pub fn widths(&self) -> &[usize] {
        &self.widths
    }

    /// The shape a transparent verifier of this link reads, as the natural numbers
    /// `PanZk.Zkvm.TransparentLinks.parse` takes; `None` for a link whose `bind` absorbs its
    /// description (not [`Self::bound`]). A segment is `vars sel`, with `sel = offset >> vars`
    /// the bits [`Layout::lift`] appends:
    ///
    /// ```text
    /// bit_vars shared indexed parts columns
    ///   per part: seg entry_vars slot_vars column..
    /// chunks width..
    /// hosts
    ///   per host: seg lane_vars stride_vars ptr_seg ports
    ///     per port: en_word val_word.. [addr_word when indexed]
    /// ```
    pub fn transparent_shape(&self, layout: &Layout) -> Option<Vec<u64>> {
        if self.described {
            return None;
        }
        let seg = |id: SegId| {
            let s = &layout.segments()[id.0];
            [s.vars as u64, (s.offset >> s.vars) as u64]
        };
        let t = &self.target;
        let mut out = vec![layout.bit_vars() as u64, u64::from(self.shared_batches), u64::from(t.indexed)];
        out.extend([t.parts.len() as u64, t.columns() as u64]);
        for p in &t.parts {
            out.extend(seg(p.seg));
            out.extend([p.entry_vars as u64, p.slot_vars as u64]);
            out.extend(p.columns.iter().map(|&c| c as u64));
        }
        out.push(self.widths.len() as u64);
        out.extend(self.widths.iter().map(|&w| w as u64));
        out.push(self.hosts.len() as u64);
        for h in &self.hosts {
            out.extend(seg(h.seg));
            out.extend([h.lane_vars as u64, h.stride_vars as u64]);
            out.extend(seg(h.ptr_seg));
            out.push(h.ports.len() as u64);
            for p in &h.ports {
                out.push(p.en_word as u64);
                out.extend(p.coord_words().map(|x| x as u64));
            }
        }
        Some(out)
    }

    fn check(&self, layout: &Layout) -> Result<(), PointerLinkError> {
        let segs = layout.segments();
        let seg_ok = |id: SegId, vars: usize| segs.get(id.0).is_some_and(|s| s.vars == vars);
        let t = &self.target;
        // Every pointer segment is written independently by fill_link_pointers.
        // Neither another writer nor any host input may alias that destination.
        let mut written = vec![false; segs.len()];
        for host in &self.hosts {
            let dst = written.get_mut(host.ptr_seg.0).ok_or(PointerLinkError::Segment)?;
            if core::mem::replace(dst, true) {
                return Err(PointerLinkError::Segment);
            }
        }
        let ok = t.fits(layout)
            && !self.hosts.is_empty()
            && self.hosts.iter().all(|h| {
                let words = 1usize << (h.stride_vars.saturating_sub(BIT_VARS));
                h.stride_vars >= BIT_VARS
                    && !h.ports.is_empty()
                    && h.ports.iter().all(|p| {
                        p.val_words.len() == t.columns()
                            && p.addr_word.is_some() == t.indexed
                            && p.en_word < words
                            && p.coord_words().all(|x| x < words)
                    })
                    && seg_ok(h.seg, h.lane_vars + h.stride_vars)
                    && seg_ok(h.ptr_seg, h.ptr_seg_vars())
                    && !written[h.seg.0]
                    && !t.has_seg(h.ptr_seg)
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

    /// For hosts and ports the caller's transcript has already bound (a statement that names the
    /// whole program by one digest and carries the trace's shape): `bind` absorbs its label and
    /// no description.
    pub fn bound(mut self) -> Self {
        self.described = false;
        self
    }

    fn bind(&self, layout: &Layout, t: &mut PublicHeader<'_>) -> Result<Coins<E>, PointerLinkError> {
        self.check(layout)?;
        let tg = &self.target;
        let mut desc = Vec::new();
        if self.described {
            tg.describe(&mut desc);
            desc.push(self.hosts.len() as u64);
            for h in &self.hosts {
                desc.extend([h.seg.0 as u64, h.lane_vars as u64, h.stride_vars as u64, h.ptr_seg.0 as u64, h.ports.len() as u64]);
                for p in &h.ports {
                    desc.push(p.en_word as u64);
                    desc.extend(p.coord_words().map(|x| x as u64));
                }
            }
        }
        // BinTranscript labels are diagnostic only. Inject a real word
        // even when the layout description is already bound by the caller.
        if self.shared_batches {
            t.absorb_word(LABEL, SHARED_BATCH_WORD);
        }
        t.absorb_words(LABEL, &desc);
        let tau_b = t.draw_fields(BIT_VARS);
        let g = t.draw_field();
        let gamma = core::iter::successors(Some(E::ONE), |&p| Some(p * g)).take(tg.coords()).collect();
        let d = self.widths.len();
        let mut coins = Coins { tau_b, gamma, tau: vec![], mu: vec![], alpha: vec![], lambda: E::ZERO, lambda2: E::ZERO };
        for h in &self.hosts {
            coins.tau.push(t.draw_fields(h.row_vars()));
            coins.mu.push(t.draw_field());
            coins.alpha.push(t.draw_fields(d));
        }
        Ok(coins)
    }

    /// `lambda` and `lambda2`, drawn after every host's shares `(access_k, rv_k)` are absorbed.
    /// Drawn earlier, they let a prover forge any lookup: `access~(r)` is bound only through the
    /// row identity `access_k + lambda2 rv_k = A_k(r) + lambda2 R_k`, so knowing `lambda2` it can
    /// send `rv'` of its choice and run the index side on `access + lambda2 (R - rv')`. Lean:
    /// `Dsig.Piop.PointerLinkSound.rust_order_attack` (the attack on that order) and
    /// `lambda_separation` (soundness of this one).
    fn draw_row_coins(coins: &mut Coins<E>, t: &mut BinTranscript) {
        coins.lambda = t.challenge_field();
        coins.lambda2 = t.challenge_field();
    }

    /// `M~(r)`: the selector-weighted sum of the parts' sent values and, for an indexed target,
    /// `gamma_a idx_tau~(r)` with `idx_tau~(r) = sum_{b < w} eq(tau_b, b) r_b` (Lean `entryEvalRs`).
    fn entry_eval<V: Val<E>>(&self, coins: &Coins<E>, eq_b: &[E], t_vals: &[V], r: &[E]) -> V {
        let sel = self.target.part_selectors(r);
        let mut m = t_vals.iter().zip(sel).fold(V::from(E::ZERO), |acc, (t, s)| acc + t.clone() * s);
        if self.target.indexed {
            let idx = r.iter().enumerate().fold(E::ZERO, |acc, (b, &x)| acc ^ (eq_b[b] * x));
            m = m + V::from(coins.gamma[self.target.columns()] * idx);
        }
        m
    }

    fn row_degree(&self) -> usize {
        (self.widths.len() + 2).max(3)
    }

    /// The row summand without `eq(tau_k, x)`, from the values of one row in the order the prover
    /// sends them: `en`, the compressed coordinates, the chunk forms, the mirror forms (Lean
    /// `rowSummandRs`).
    fn row_summand<A: Algebra<E>>(&self, a: &mut A, coins: &Coins<E>, k: usize, v: &[A::V]) -> A::V {
        let d = self.widths.len();
        let (val, chunk, mirror) = (&v[1], &v[2..2 + d], &v[2 + d..]);
        let mut prod = chunk[0].clone();
        for c in &chunk[1..] {
            prod = a.mul(prod, c.clone());
        }
        let oh = (0..d).fold(A::V::from(E::ZERO), |acc, i| {
            acc + a.mul(chunk[i].clone(), mirror[i].clone()) * coins.alpha[k][i]
        });
        a.mul(v[0].clone(), prod + val.clone() * coins.lambda2) * coins.mu[k] + oh * coins.lambda
    }

    /// Host `k`'s `lambda live sum_i alpha_i pi(r_i)`, `live` the weight of the rows that are ports:
    /// the sum of the first `P` entries of the `eq` table of the row point's port variables (Lean
    /// `Dsig.Piop.PointerLinkRows.live_weight`, `PanZk.Zkvm.HiddenPointer.PLink.livePi`).
    fn row_mirror_target(&self, coins: &Coins<E>, k: usize, r: &[E]) -> E {
        let h = &self.hosts[k];
        let live = eq_table(&coins.tau[k][..h.port_vars()])[..h.ports.len()].iter().fold(E::ZERO, |acc, &e| acc ^ e);
        let oh = (0..self.widths.len()).fold(E::ZERO, |acc, i| {
            acc ^ (coins.alpha[k][i] * mirror_pi(&r[self.chunk_shift(i)..self.chunk_shift(i) + self.widths[i]]))
        });
        coins.lambda * live * oh
    }

    /// `access ^ lambda2 rv ^ lambda live sum_i alpha_i pi(r_i)` for the hosts `ks`: one host's
    /// target on its shares (Lean `rowTargetRs`), or every host's on the index side's `access` and
    /// `rv` (Lean `PLink.targetAll`).
    fn row_target<V: Val<E>>(&self, coins: &Coins<E>, ks: core::ops::Range<usize>, access: V, rv: V, r: &[E]) -> V {
        let mirrors = ks.fold(E::ZERO, |acc, k| acc ^ self.row_mirror_target(coins, k, r));
        access + rv * coins.lambda2 + V::from(mirrors)
    }

    /// Variables of the one row sum-check of a link with shared rounds: the most a host has.
    fn shared_row_vars(&self) -> usize {
        self.hosts.iter().map(LinkHost::row_vars).max().unwrap_or(0)
    }

    /// What multiplies host `k`'s row summand at the end of the one row sum-check at `point`:
    /// `eq(tau_k, point_<n_k)` and the selector `prod_{j >= n_k} (1 + point_j)` of the zero suffix
    /// (Lean `PanZk.Zkvm.HiddenPointer.hostScale`).
    fn shared_row_scale(&self, coins: &Coins<E>, k: usize, point: &[E]) -> E {
        let (own, past) = point.split_at(self.hosts[k].row_vars());
        past.iter().fold(eq_eval(&coins.tau[k], own), |acc, &x| acc * (E::ONE ^ x))
    }

    /// The claim on each part at its entry point `r_<w_k`: the gather of its columns' words with
    /// the weights `gamma_c`, which is `sum_c gamma_c eq(column_point_c, .)`.
    fn target_claims<V: Val<E>>(&self, layout: &Layout, coins: &Coins<E>, r: &[E], t_vals: &[V]) -> Vec<SegClaims<V, Gather<E>, E>> {
        self.target
            .parts
            .iter()
            .zip(t_vals)
            .map(|(part, v)| {
                let terms = (0..part.columns.len()).zip(&coins.gamma).map(|(c, &g)| (g, part.free_word(c))).collect();
                SegClaims {
                    seg: part.seg,
                    vars: layout.segment(part.seg).vars,
                    lo: part.slot_vars,
                    shared: r[..part.entry_vars].to_vec(),
                    claims: vec![(Gather { low: coins.tau_b.clone(), terms }, v.clone())],
                }
            })
            .collect()
    }

    /// The claims the row side of host `k` leaves at its row point `(pi, rho)`, from the row
    /// values in the order `[en, val, chunk..., mirror...]`. On the host, at `rho`: the gather of
    /// `en` over the ports with the weights `eq(pi, port)`, and that of all coordinate words with
    /// the weights `eq(pi, port) gamma_c`. On the pointer segment, at `(pi, rho)`: each chunk's two
    /// forms.
    fn row_claims<V: Val<E>>(&self, coins: &Coins<E>, k: usize, r: &[E], point: &[E], vals: &[V]) -> (SegClaims<V, Gather<E>, E>, SegClaims<V, Vec<E>, E>) {
        let h = &self.hosts[k];
        let (pi, rho) = point.split_at(h.port_vars());
        let eq_pi = eq_table(pi);
        let d = self.widths.len();
        let ports = || eq_pi.iter().zip(&h.ports);
        let en = ports().map(|(&e, port)| (e, port.en_word)).collect();
        let val = ports().flat_map(|(&e, port)| port.coord_words().zip(&coins.gamma).map(move |(x, &g)| (e * g, x))).collect();
        let host = vec![
            (Gather { low: vec![E::ZERO; BIT_VARS], terms: en }, vals[0].clone()),
            (Gather { low: coins.tau_b.clone(), terms: val }, vals[1].clone()),
        ];
        let (chunk, mirror) = (&vals[2..2 + d], &vals[2 + d..]);
        let mut ptr = Vec::with_capacity(2 * d);
        for i in 0..d {
            let (wi, off) = (self.widths[i], self.chunk_offset(i));
            let ri = &r[self.chunk_shift(i)..self.chunk_shift(i) + wi];
            let tail = bits_point(off >> wi, BIT_VARS - wi);
            let pt = |x: Vec<E>| -> Vec<E> { x.into_iter().chain(tail.iter().copied()).collect() };
            ptr.push((pt(ri.to_vec()), chunk[i].clone()));
            ptr.push((pt(ri.iter().map(|&x| E::ONE ^ x).collect()), mirror[i].clone()));
        }
        (
            SegClaims { seg: h.seg, vars: h.lane_vars + h.stride_vars, lo: h.stride_vars, shared: rho.to_vec(), claims: host },
            SegClaims { seg: h.ptr_seg, vars: h.ptr_seg_vars(), lo: BIT_VARS, shared: point.to_vec(), claims: ptr },
        )
    }

    /// `m`: the segment's [`fold_shared`] at the claims' shared block, when the caller has it.
    #[cfg(test)]
    pub(crate) fn prove_batch<L: Weight<E>>(
        table: &Bits<'_>,
        g: &SegClaims<E, L, E>,
        m: Option<Vec<E>>,
        t: &mut BinTranscript,
    ) -> (ClaimBatchProof<E>, Claim<E>) {
        Self::prove_batch_in(table, g, m, &mut Tx::plain(t))
    }

    /// Batch-prove segment claims on a channel ([`crate::hidden`]): runs vectorized SIMD
    /// [`pair_products_c02`] (sending the exact `[h(0), h(x_2)]` rounds through `tx`). The claim's
    /// value is the true one.
    pub(crate) fn prove_batch_in<L: Weight<E>>(
        table: &Bits<'_>,
        g: &SegClaims<E, L, E>,
        m: Option<Vec<E>>,
        tx: &mut Tx<'_, E>,
    ) -> (ClaimBatchProof<E>, Claim<E>) {
        let beta = tx.draw_challenge();
        let mut m = m.unwrap_or_else(|| fold_shared(table.segment(g.seg), g.vars, g.lo, &g.shared));
        let mut w = g.weights(beta);
        let free = g.free_vars();
        let mut rounds = Vec::with_capacity(free);
        let mut x = Vec::with_capacity(free);
        let mut claim = g.target(beta);
        #[cfg(feature = "vulkan")]
        if free >= 2
            && let Some((mut session, auto)) = crate::gpu::maybe_start_pointer_link_batch_gpu(&w, &m)
        {
            let mut bound = Vec::with_capacity(free);
            let mut fallback_from: Option<usize> = None;
            for i in 0..free {
                let [h0, _, c2]: [E; 3] = match session.round_pair_products() {
                    Ok(c) => c,
                    Err(_) if auto => {
                        crate::gpu::record_cpu_fallback();
                        fallback_from = Some(i);
                        break;
                    }
                    Err(e) => panic!(
                        "Vulkan PointerLinkCo claim-batch round failed inside try_with_gpu scope: {e}"
                    ),
                };
                let sent = tx.send(LABEL_BATCH, &[h0, at_node2_claim(claim, h0, c2)]);
                let r = tx.draw_challenge();
                rounds.push(sent);
                x.push(r);
                bound.push(r);
                claim = h0 ^ (r * ((claim ^ c2) ^ (r * c2)));
                if let Err(e) = session.bind_checked(r) {
                    if auto {
                        crate::gpu::record_cpu_fallback();
                        fallback_from = Some(i + 1);
                        break;
                    }
                    panic!(
                        "Vulkan PointerLinkCo claim-batch bind failed inside try_with_gpu scope: {e}"
                    );
                }
            }
            crate::gpu::record_dense_session_stats(session.stats());
            let m_fin = match fallback_from {
                None => session.final_m().expect("all batch free variables bound"),
                Some(start_i) => {
                    for b in bound {
                        w = fold(&w, b);
                        m = fold(&m, b);
                    }
                    for _ in start_i..free {
                        let [h0, c2] = pair_products_c02(&w, &m);
                        let sent = tx.send(LABEL_BATCH, &[h0, at_node2_claim(claim, h0, c2)]);
                        let r = tx.draw_challenge();
                        rounds.push(sent);
                        x.push(r);
                        claim = h0 ^ (r * ((claim ^ c2) ^ (r * c2)));
                        w = fold(&w, r);
                        m = fold(&m, r);
                    }
                    m[0]
                }
            };
            let value = tx.send(LABEL_BATCH_FINAL, &[m_fin])[0];
            let claim_out = (table.layout.lift(g.seg, &g.point(&x)), m_fin);
            return (ClaimBatchProof { rounds, value }, claim_out);
        }
        for _ in 0..free {
            let [h0, c2] = pair_products_c02(&w, &m);
            let sent = tx.send(LABEL_BATCH, &[h0, at_node2_claim(claim, h0, c2)]);
            let r = tx.draw_challenge();
            rounds.push(sent);
            x.push(r);
            claim = h0 ^ (r * ((claim ^ c2) ^ (r * c2)));
            w = fold(&w, r);
            m = fold(&m, r);
        }
        let value = tx.send(LABEL_BATCH_FINAL, &[m[0]])[0];
        let claim_out = (table.layout.lift(g.seg, &g.point(&x)), m[0]);
        (ClaimBatchProof { rounds, value }, claim_out)
    }

    #[cfg(test)]
    pub(crate) fn verify_batch<L: Weight<E>>(
        layout: &Layout,
        g: &SegClaims<E, L, E>,
        b: &ClaimBatchProof<E>,
        t: &mut BinTranscript,
    ) -> Result<Claim<E>, PointerLinkError> {
        Self::verify_batch_in(&mut Plain, layout, g, b, t)
    }

    /// Batch-verify segment claims in the mode of `a` ([`crate::hidden`]).
    pub(crate) fn verify_batch_in<A: Algebra<E>, L: Weight<E>>(
        a: &mut A,
        layout: &Layout,
        g: &SegClaims<A::V, L, E>,
        b: &ClaimBatchProof<E>,
        t: &mut BinTranscript,
    ) -> Result<(Vec<E>, A::V), PointerLinkError> {
        let beta = t.challenge_field();
        let (x, reduced) = hidden::verify_rounds(a, t, LABEL_BATCH, g.target(beta), &b.rounds, g.free_vars(), 2)
            .ok_or(PointerLinkError::ProofShape)?;
        let value = a.recv(t, LABEL_BATCH_FINAL, &[b.value]).remove(0);
        if !a.zero(reduced + value.clone() * g.weight_eval(beta, &x)) {
            return Err(PointerLinkError::BatchFinal);
        }
        Ok((layout.lift(g.seg, &g.point(&x)), value))
    }
}

impl<E: ChallengeField> CoProver<E> for PointerLinkCo<E> {
    type Proof = PointerLinkProof<E>;
    type Error = PointerLinkError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(PointerLinkProof<E>, Vec<Claim<E>>), PointerLinkError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
    }
}

impl<E: ChallengeField> CoVerifier<E> for PointerLinkCo<E> {
    type Proof = PointerLinkProof<E>;
    type Error = PointerLinkError;

    fn verify(&self, layout: &Layout, proof: &PointerLinkProof<E>, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, PointerLinkError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

/// One implementation for the transparent and the hiding mode ([`crate::hidden`]): the prover
/// sends every round message, share, final and claim-batch value through `Tx`, and the verifier's
/// checks are stated on `A::V`. Because ports are rows (`notes/pointer-link.md`), neither the
/// padded values nor the products (`1` for the index final plus `2 d` per host) grow with the
/// number of ports.
impl<E: ChallengeField> Coprocessor<E> for PointerLinkCo<E> {
    type Proof = PointerLinkProof<E>;
    type Error = PointerLinkError;

    fn hidden_shape(&self, layout: &Layout) -> HiddenShape {
        let tg = &self.target;
        let (w, d) = (tg.entry_vars(), self.widths.len());
        let batch = |free_vars: usize| 2 * free_vars + 1;
        let part_free = |part: &TargetPart| layout.segments().get(part.seg.0).map_or(0, |s| s.vars.saturating_sub(part.entry_vars));
        let row_deg = self.row_degree();
        // `rv`, `index_rounds`, a value per part, `access`.
        let mut sends = 1 + 2 * w + tg.parts.len() + 1;
        if self.shared_batches {
            // The one row sum-check; `[en, val, chunk, mirror]` a host; the one claim batch; a value a segment.
            let batch_vars = tg.parts.iter().map(part_free).chain(self.hosts.iter().map(|h| h.stride_vars.max(BIT_VARS))).max().unwrap_or(0);
            sends += self.shared_row_vars() * row_deg + self.hosts.len() * (2 + 2 * d);
            sends += 2 * batch_vars + tg.parts.len() + 2 * self.hosts.len();
        } else {
            // One claim batch per part; per host `[share_access, share_rv]`, `row_rounds`,
            // `[en, val, chunk, mirror]`, host batch, ptr batch.
            sends += tg.parts.iter().map(|part| batch(part_free(part))).sum::<usize>();
            for h in &self.hosts {
                sends += 2 + h.row_vars() * row_deg + (2 + 2 * d) + batch(h.stride_vars) + batch(BIT_VARS);
            }
        }
        // 1 index final (`access * M~(r)`) + per host: `(d - 1)` chunk product chain + `1` (`en * ...`) + `d` mirrors.
        let products = 1 + 2 * d * self.hosts.len();
        HiddenShape { sends, products }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_, E>) -> Result<(PointerLinkProof<E>, Vec<Claim<E>>), PointerLinkError> {
        let layout = table.layout;
        let mut coins = tx.bind_public_header(|h| self.bind(layout, h))?;
        let tg = &self.target;
        let (w, d) = (tg.entry_vars(), self.widths.len());
        let eq_b = eq_table(&coins.tau_b);
        // `DSIG_SLAB_TRACE=1`: the wall time of each prover phase, by name `link/<phase>`.
        let mut phase = crate::slab::Span::now();
        let mut lap = |what: &str| {
            if crate::slab::trace_enabled() {
                crate::slab::trace(what, phase, format_args!("w={w} parts={} hosts={}", tg.parts.len(), self.hosts.len()));
            }
            phase = crate::slab::Span::now();
        };

        // The coordinates of a port, compressed, and the entries its pointer selects.
        let coord_luts: Vec<WordBitMap<E>> = coins.gamma.iter().map(|&g| scaled_lut(&eq_b, g)).collect();
        let port_value =
            |lw: &[u64], port: &LinkPort| port.coord_words().zip(&coord_luts).fold(E::ZERO, |acc, (x, l)| acc ^ l.eval(lw[x]));
        let specs: Vec<_> = (0..d)
            .map(|i| PointerChunk { offset: self.chunk_offset(i), mask: chunk_mask(self.widths[i]), shift: self.chunk_shift(i) })
            .collect();
        let mut rv = E::ZERO;
        let mut host_rvs = Vec::with_capacity(self.hosts.len());
        let mut access = vec![E::ZERO; 1 << w];
        let mut touched = Vec::new();
        for (k, h) in self.hosts.iter().enumerate() {
            let host = table.segment(h.seg);
            let ptrs = table.segment(h.ptr_seg);
            let (lane_words, pv) = (1usize << (h.stride_vars - BIT_VARS), h.port_vars());
            let eq_tau = eq_table(&coins.tau[k]);
            // Per run of lanes, in parallel: its part of `rv` and its `(entry, weight)` accesses,
            // in lane order. Both are sums in characteristic 2, so the split changes nothing.
            let (part_rv, hits) = par::fold_range(
                1 << h.lane_vars,
                256,
                || (E::ZERO, Vec::new()),
                |(mut acc, mut hits): (E, Vec<(usize, E)>), lane| {
                    let lw = &host[lane * lane_words..(lane + 1) * lane_words];
                    for (p, port) in h.ports.iter().enumerate() {
                        if lw[port.en_word] & 1 == 0 {
                            continue;
                        }
                        let row = (lane << pv) | p;
                        let weight = eq_tau[row] * coins.mu[k];
                        acc ^= weight * port_value(lw, port);
                        pointer_hits(ptrs[row], &specs, 0, &mut |s| hits.push((s, weight)));
                    }
                    (acc, hits)
                },
                |(a, mut x), (b, y)| {
                    x.extend(y);
                    (a ^ b, x)
                },
            );
            rv ^= part_rv;
            // This is exactly the host's later RV share. Only access depends on the new index coins.
            host_rvs.push(part_rv);
            for (s, weight) in hits {
                access[s] ^= weight;
                touched.push(s);
            }
        }
        let sent_rv = tx.send(LABEL_RV, &[rv])[0];
        lap("link/access");

        // Index side: `access` and `M` (read from the words); each part's lane values at `r`.
        let entries = EntryWords::new(tg, layout, table.words, &coins.gamma, &eq_b);
        let pairs = touched_pairs(touched);
        lap("link/entry-table");
        let mut index_rounds = Vec::with_capacity(w);
        let (r, fin) = prove_index(access, &pairs, &entries, &coord_luts, tx.rounds(LABEL_INDEX, &mut index_rounds));
        let access_r = fin[0];
        lap("link/index-sumcheck");
        // Each part's lane values at `r`: its columns' compressed value, and the `m` of its claim batch.
        let lanes: Vec<Vec<E>> = tg.parts.iter().map(|p| part_lanes(layout, table.words, p, &r)).collect();
        let t_vals: Vec<E> = tg.parts.iter().zip(&lanes).map(|(p, l)| part_value(p, l, &eq_b, &coins.gamma)).collect();
        debug_assert_eq!(fin[1], self.entry_eval(&coins, &eq_b, &t_vals, &r));
        let sent_t_vals = tx.send(LABEL_INDEX_FINALS, &t_vals);
        let sent_access = tx.send(LABEL_INDEX_FINALS, &[access_r])[0];
        lap("link/part-evals");
        let mut claims = Vec::new();
        let part_claims = self.target_claims(layout, &coins, &r, &t_vals);
        let mut target_batches = Vec::with_capacity(tg.parts.len());
        // The parts' lane values: the `m` of their claims, in their own batches here or in the one shared batch.
        let mut part_folds = Vec::new();
        if self.shared_batches {
            part_folds = lanes;
        } else {
            for (g, m) in part_claims.iter().zip(lanes) {
                let (b, c) = Self::prove_batch_in(table, g, Some(m), tx);
                target_batches.push(b);
                claims.push(c);
            }
        }
        lap("link/target-batches");

        let chunk_eqs: Vec<(Vec<E>, Vec<E>)> = (0..d)
            .map(|i| {
                let ri = &r[self.chunk_shift(i)..self.chunk_shift(i) + self.widths[i]];
                let eq = eq_table(ri);
                // Complementing every coordinate reverses the Boolean index.
                let mirror = eq.iter().rev().copied().collect();
                (eq, mirror)
            })
            .collect();
        // Every host's shares, absorbed before `lambda` and `lambda2` are drawn (see
        // `draw_row_coins`). The access share is `sum_row eq(tau_k, row) mu_k en prod_i chunk_i`, read
        // off the enabled pointers. With shared rounds the hosts send none: the one row sum-check
        // starts from `access` and `rv` themselves, which the transcript has.
        let mut shares = Vec::with_capacity(self.hosts.len());
        if !self.shared_batches {
            for (k, h) in self.hosts.iter().enumerate() {
                let host = table.segment(h.seg);
                let ptrs = table.segment(h.ptr_seg);
                let (lane_words, pv) = (1usize << (h.stride_vars - BIT_VARS), h.port_vars());
                let eq_tau_k = StreamingEq::new(&coins.tau[k]);
                let sum = par::fold_range(
                    1 << h.lane_vars,
                    256,
                    || E::ZERO,
                    |mut sum, lane| {
                        let lw = &host[lane * lane_words..(lane + 1) * lane_words];
                        for (p, port) in h.ports.iter().enumerate() {
                            if lw[port.en_word] & 1 == 1 {
                                let row = (lane << pv) | p;
                                let chunks = specs.iter().zip(&chunk_eqs);
                                sum ^= chunks.fold(eq_tau_k.eval_at(row), |acc, (spec, (e_r, _))| acc * compress(e_r, spec.bits(ptrs[row])));
                            }
                        }
                        sum
                    },
                    |a, b| a ^ b,
                );
                let sent = tx.send(LABEL_SHARES, &[coins.mu[k] * sum, host_rvs[k]]);
                shares.push((sent[0], sent[1]));
            }
        }
        coins.lambda = tx.draw_challenge();
        coins.lambda2 = tx.draw_challenge();
        lap("link/shares");
        // A host's compact rows (`en`, pre-combined `v`, `chunk[0..d]`, `mirror[0..d]`), never
        // `eq(tau_k, .)` or `nc` separate coordinate tables: made where the row sum-check reads them,
        // so that a large host's are never whole before its first rounds have folded them.
        let fill_rows = |h: &LinkHost, first: usize, cols: &mut RowCols<E>| {
            let host = table.segment(h.seg);
            let ptrs = table.segment(h.ptr_seg);
            let (lane_words, pv) = (1usize << (h.stride_vars - BIT_VARS), h.port_vars());
            for i in 0..cols.en.len() {
                let row = first + i;
                (cols.en[i], cols.v[i]) = match h.ports.get(row & ((1 << pv) - 1)) {
                    Some(port) => {
                        let lw = &host[(row >> pv) * lane_words..((row >> pv) + 1) * lane_words];
                        (from_bit(lw[port.en_word] & 1 == 1), port_value(lw, port))
                    }
                    None => (E::ZERO, E::ZERO),
                };
                for (q, (e_r, e_1r)) in chunk_eqs.iter().enumerate() {
                    let chunk = specs[q].bits(ptrs[row]);
                    cols.chunks[q][i] = compress(e_r, chunk);
                    cols.mirrors[q][i] = compress(e_1r, chunk);
                }
            }
        };
        let fills: Vec<_> = self.hosts.iter().map(|h| move |first: usize, cols: &mut RowCols<E>| fill_rows(h, first, cols)).collect();
        let row_prover = |k: usize, rows_together: usize| {
            let h = &self.hosts[k];
            let (host_words, lane_words) = (table.segment(h.seg), 1usize << (h.stride_vars - BIT_VARS));
            let en_all_one = h.ports.len() == 1 << h.port_vars()
                && host_words.chunks_exact(lane_words).all(|lw| h.ports.iter().all(|port| lw[port.en_word] & 1 == 1));
            RowProver::new(rows_together, &coins.tau[k], coins.mu[k], coins.lambda, coins.lambda2, &coins.alpha[k], en_all_one, &fills[k])
        };
        let host_proof = |row_rounds: Vec<Vec<E>>, shares: (E, E), sent_vals: &[E], host_batch: ClaimBatchProof<E>, ptr_batch: ClaimBatchProof<E>| HostLinkProof {
            access: shares.0,
            rv: shares.1,
            row_rounds,
            en: sent_vals[0],
            val: sent_vals[1],
            chunk: sent_vals[2..2 + d].to_vec(),
            mirror: sent_vals[2 + d..].to_vec(),
            host_batch,
            ptr_batch,
        };
        let mut hosts = Vec::with_capacity(self.hosts.len());
        if self.shared_batches {
            let rows = self.hosts.iter().map(|h| 1usize << h.row_vars()).sum();
            let (row, point, finals) = prove_rows_shared((0..self.hosts.len()).map(|k| row_prover(k, rows)).collect(), self.row_degree(), tx);
            lap("link/row-sumcheck");
            let mut pending = Vec::with_capacity(self.hosts.len());
            let mut folds = Vec::with_capacity(self.hosts.len());
            let mut sent = Vec::with_capacity(self.hosts.len());
            for (k, (h, (en_val, v_val, chunk_vals, mirror_vals))) in self.hosts.iter().zip(finals).enumerate() {
                let own = &point[..h.row_vars()];
                let vals: Vec<E> = [en_val, v_val].into_iter().chain(chunk_vals).chain(mirror_vals).collect();
                let sent_vals = tx.send(LABEL_ROW_FINALS, &vals);
                folds.push(fold_shared(table.segment(h.seg), h.lane_vars + h.stride_vars, h.stride_vars, &own[h.port_vars()..]));
                pending.push(self.row_claims(&coins, k, &r, own, &vals));
                sent.push(sent_vals);
            }
            let (batch, values) = shared::prove(table, &part_claims, part_folds, &pending, folds, tx, &mut claims);
            lap("link/row-batches");
            let value = |value: E| ClaimBatchProof { rounds: Vec::new(), value };
            let (part_values, host_values) = values.split_at(tg.parts.len());
            target_batches.extend(part_values.iter().map(|&v| value(v)));
            for (sent_vals, v) in sent.iter().zip(host_values.chunks_exact(2)) {
                hosts.push(host_proof(Vec::new(), (E::ZERO, E::ZERO), sent_vals, value(v[0]), value(v[1])));
            }
            let shared = Some(SharedRounds { row, batch });
            return Ok((PointerLinkProof { rv: sent_rv, index_rounds, t_vals: sent_t_vals, access: sent_access, target_batches, hosts, shared }, claims));
        }
        for (k, (h, shares)) in self.hosts.iter().zip(shares).enumerate() {
            let (row_rounds, point, (en_val, v_val, chunk_vals, mirror_vals)) = prove_rows_own(row_prover(k, 1 << h.row_vars()), tx);
            // `m` of the host's claim batch. A host of one lane has none: its claim batch reads the
            // words ([`prove_lane_gathers_in`]).
            let rho = &point[h.port_vars()..];
            let one_lane = h.lane_vars == 0;
            let m_host = if one_lane { Vec::new() } else { fold_shared(table.segment(h.seg), h.lane_vars + h.stride_vars, h.stride_vars, rho) };
            let vals: Vec<E> = [en_val, v_val].into_iter().chain(chunk_vals).chain(mirror_vals).collect();
            let sent_vals = tx.send(LABEL_ROW_FINALS, &vals);
            lap("link/row-sumcheck");
            let (host_g, ptr_g) = self.row_claims(&coins, k, &r, &point, &vals);
            let (host_batch, hc) = if one_lane {
                prove_lane_gathers_in(table, &host_g, tx)
            } else {
                Self::prove_batch_in(table, &host_g, Some(m_host), tx)
            };
            let (ptr_batch, pc) = Self::prove_batch_in(table, &ptr_g, None, tx);
            claims.extend([hc, pc]);
            hosts.push(host_proof(row_rounds, shares, &sent_vals, host_batch, ptr_batch));
            lap("link/row-batches");
        }
        Ok((PointerLinkProof { rv: sent_rv, index_rounds, t_vals: sent_t_vals, access: sent_access, target_batches, hosts, shared: None }, claims))
    }

    fn verify_in<A: Algebra<E>>(
        &self,
        layout: &Layout,
        proof: &PointerLinkProof<E>,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<E>, A::V)>, PointerLinkError> {
        let mut coins = self.bind(layout, &mut PublicHeader::new(t))?;
        let (w, d) = (self.target.entry_vars(), self.widths.len());
        let n_parts = self.target.parts.len();
        if proof.hosts.len() != self.hosts.len()
            || proof.t_vals.len() != n_parts
            || proof.target_batches.len() != n_parts
            || proof.hosts.iter().any(|hp| hp.chunk.len() != d || hp.mirror.len() != d)
            || proof.shared.is_some() != self.shared_batches
        {
            return Err(PointerLinkError::ProofShape);
        }
        let eq_b = eq_table(&coins.tau_b);
        let rv = a.recv(t, LABEL_RV, &[proof.rv]).remove(0);
        let (r, reduced) = hidden::verify_rounds(a, t, LABEL_INDEX, rv.clone(), &proof.index_rounds, w, 2)
            .ok_or(PointerLinkError::ProofShape)?;
        let t_vals = a.recv(t, LABEL_INDEX_FINALS, &proof.t_vals);
        let access = a.recv(t, LABEL_INDEX_FINALS, &[proof.access]).remove(0);
        let m_r = self.entry_eval(&coins, &eq_b, &t_vals, &r);
        let prod = a.mul(access.clone(), m_r);
        if !a.zero(reduced + prod) {
            return Err(PointerLinkError::IndexFinal);
        }
        let mut claims = Vec::with_capacity(n_parts + 2 * self.hosts.len());
        let part_claims = self.target_claims(layout, &coins, &r, &t_vals);
        let row_vals = |hp: &HostLinkProof<E>| -> Vec<E> { [&hp.en, &hp.val].into_iter().chain(&hp.chunk).chain(&hp.mirror).copied().collect() };
        if let Some(shared) = &proof.shared {
            // A host has no share and no round of its own, and a segment's batch is its value.
            let bare = |b: &ClaimBatchProof<E>| b.rounds.is_empty();
            if proof.target_batches.iter().any(|b| !bare(b))
                || proof.hosts.iter().any(|hp| {
                    hp.access != E::ZERO || hp.rv != E::ZERO || !hp.row_rounds.is_empty() || !bare(&hp.host_batch) || !bare(&hp.ptr_batch)
                })
            {
                return Err(PointerLinkError::ProofShape);
            }
            Self::draw_row_coins(&mut coins, t);
            let target = self.row_target(&coins, 0..self.hosts.len(), access, rv, &r);
            let (point, reduced) = hidden::verify_rounds(a, t, LABEL_ROW, target, &shared.row, self.shared_row_vars(), self.row_degree())
                .ok_or(PointerLinkError::ProofShape)?;
            let mut end = reduced;
            let mut pending = Vec::with_capacity(self.hosts.len());
            for (k, (h, hp)) in self.hosts.iter().zip(&proof.hosts).enumerate() {
                let vals = a.recv(t, LABEL_ROW_FINALS, &row_vals(hp));
                let summand = self.row_summand(a, &coins, k, &vals);
                end = end + summand * self.shared_row_scale(&coins, k, &point);
                pending.push(self.row_claims(&coins, k, &r, &point[..h.row_vars()], &vals));
            }
            if !a.zero(end) {
                return Err(PointerLinkError::RowFinal);
            }
            let values: Vec<E> = proof
                .target_batches
                .iter()
                .map(|b| b.value)
                .chain(proof.hosts.iter().flat_map(|hp| [hp.host_batch.value, hp.ptr_batch.value]))
                .collect();
            shared::verify(layout, &part_claims, &pending, &shared.batch, &values, a, t, &mut claims)?;
            return Ok(claims);
        }
        for (g, b) in part_claims.iter().zip(&proof.target_batches) {
            claims.push(Self::verify_batch_in(a, layout, g, b, t)?);
        }

        let mut shares = Vec::with_capacity(self.hosts.len());
        let (mut sum_access, mut sum_rv) = (A::V::from(E::ZERO), A::V::from(E::ZERO));
        for hp in &proof.hosts {
            let sh = a.recv(t, LABEL_SHARES, &[hp.access, hp.rv]);
            sum_access = sum_access + sh[0].clone();
            sum_rv = sum_rv + sh[1].clone();
            shares.push((sh[0].clone(), sh[1].clone()));
        }
        let ok_a = a.zero(sum_access + access);
        let ok_rv = a.zero(sum_rv + rv);
        if !(ok_a & ok_rv) {
            return Err(PointerLinkError::Shares);
        }
        Self::draw_row_coins(&mut coins, t);
        for (k, ((h, hp), (sh_access, sh_rv))) in self.hosts.iter().zip(&proof.hosts).zip(shares).enumerate() {
            let target = self.row_target(&coins, k..k + 1, sh_access, sh_rv, &r);
            let (point, reduced) = hidden::verify_rounds(a, t, LABEL_ROW, target, &hp.row_rounds, h.row_vars(), self.row_degree())
                .ok_or(PointerLinkError::ProofShape)?;
            let vals = a.recv(t, LABEL_ROW_FINALS, &row_vals(hp));
            let summand = self.row_summand(a, &coins, k, &vals);
            if !a.zero(reduced + summand * eq_eval(&coins.tau[k], &point)) {
                return Err(PointerLinkError::RowFinal);
            }
            let (host_g, ptr_g) = self.row_claims(&coins, k, &r, &point, &vals);
            claims.push(Self::verify_batch_in(a, layout, &host_g, &hp.host_batch, t)?);
            claims.push(Self::verify_batch_in(a, layout, &ptr_g, &hp.ptr_batch, t)?);
        }
        Ok(claims)
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod entry_vars_guard_tests {
    use super::*;

    #[test]
    fn pointer_destinations_cannot_overlap_writers_or_host_inputs() {
        let layout = Layout::new(&[("t", 10), ("h", 10), ("a", 10), ("b", 10)]).unwrap();
        let target = LinkTarget::records(vec![TargetPart {
            seg: SegId(0), entry_vars: 4, slot_vars: 6, columns: vec![0],
        }]);
        let host = |seg, ptr| LinkHost {
            seg: SegId(seg), lane_vars: 4, stride_vars: 6, ptr_seg: SegId(ptr),
            ports: vec![LinkPort { en_word: 0, addr_word: None, val_words: vec![0] }],
        };
        let check = |h| PointerLinkCo::new(&layout, target.clone(), vec![host(1, 2), h]);
        assert!(check(host(1, 3)).is_ok());
        assert_eq!(check(host(3, 2)), Err(PointerLinkError::Segment));
        assert_eq!(check(host(2, 3)), Err(PointerLinkError::Segment));
        assert_eq!(check(host(3, 1)), Err(PointerLinkError::Segment));
    }

    #[test]
    fn pointer_link_rejects_entry_vars_ge_64_without_shift_overflow_panic() {
        let layout = Layout::new(&[("target", 12), ("host", 12), ("ptrs", 12)]).unwrap();
        let bad_target = LinkTarget::records(vec![TargetPart {
            seg: SegId(0),
            entry_vars: 64,
            slot_vars: 6,
            columns: vec![0],
        }]);
        assert!(bad_target.try_placement().is_none());
        let host = LinkHost {
            seg: SegId(1),
            lane_vars: 2,
            stride_vars: 10,
            ptr_seg: SegId(2),
            ports: vec![LinkPort { en_word: 0, addr_word: None, val_words: vec![0] }],
        };
        assert_eq!(
            PointerLinkCo::new(&layout, bad_target, vec![host]),
            Err(PointerLinkError::Segment)
        );
    }
}
