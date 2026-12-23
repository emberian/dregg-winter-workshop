//! The Keccak-p permutation proved on the words where they already are ([`KeccakInPlaceCo`]): one
//! Keccak-GKR for every permutation port of every host, with no companion table.
//!
//! A *host* ([`PermHost`]) is a segment of `2^lane_vars` lanes of `2^(stride_vars - 6)` words; each
//! of its ports ([`PermPort`]) names 25 input and 25 output words of a lane and claims, in *every*
//! lane (padding included), `out = Keccak-p(in)`. Port `p` of host `h` is a *block* of `2^lane_vars`
//! instances of one GKR: blocks are placed by decreasing size at offsets that are multiples of their
//! size, so instance `off + u` is lane `u` of the block, and the instances past the last block (up to
//! a power of two) permute the zero state.
//!
//! [`KeccakInPlaceCo::checkpointed`] uses a single 12-layer GKR for both halves of
//! full permutations and any additional TurboSHAKE ports. It stacks two sets of
//! instances. Low halves use RC 0..12 and high halves use RC 12..24. Each full
//! permutation's low output and high input name the same committed midpoint.
//! TurboSHAKE occupies only the high half, with zero-input padding below it.
//! By default all four boundary tables are gathered separately. For a single
//! lane of a single host, [`KeccakInPlaceCo::with_shared_gather`] combines
//! them into one sum-check over the same committed words.
//!
//! [`KeccakInPlaceCo::quarter`] instead groups rounds into four six-round
//! segments. A full permutation occupies all four, TurboSHAKE only the last
//! two. Eight boundary claims share a single sum-check over the host.
//!
//! [`crate::keccak::KeccakCo`] keeps its instances in a segment of its own, so with a port in a
//! region every state is committed twice (the region's words and the segment) and a link
//! ([`crate::aligned_link::AlignedLinkCo`]) says they agree. Here the GKR's boundary tables are
//! *defined* as the hosts' words, and its claims are reduced to claims on the hosts via **ports as
//! rows / bilinear gather**:
//!
//! * the GKR ends in `In~(r_b, r_w, r_i) = v` (and the same for `Out`), `r_b` the 6 bit variables,
//!   `r_w` the 5 word variables of a state, `r_i` the instance variables;
//! * the instance table is the blocks side by side, so its extension is
//!   `sum_h Val_h + (1 - sum_blocks eq(..)) Z~(r_b, r_w)` (`Z = Keccak-p(0)` for `Out`, `0` for `In`),
//!   where each host's contribution folds all of its ports `p` and all 25 state words `j` at once:
//!   `Val_h = sum_{p < P_h} w_{h, p} sum_{j < 25} eq(r_w, j) Host_h~(r_b, word(p, j), r_i[..lv_h])`,
//!   with `w_{h, p} = eq(r_i[lv_h..], off_{h, p} / 2^lv_h)`;
//! * per boundary claim the prover sends **one** field element `Val_h` per host (constant in the
//!   number of ports `P_h`, instead of `25 * P_h` words per host), the verifier checks
//!   `sum_h Val_h + pad_term = v`, and each host's single gathered claim (`BilinearGather`) is
//!   reduced by one degree-2 sum-check over the lane's bit and word variables
//!   ([`PointerLinkCo::prove_batch`]).
//!
//! The reduction is an identity (Lean `PanZk.Zkvm.PortChecks.mle_blocks` +
//! `Dsig.Piop.PointerLink.mle_gather`): if every claim on the hosts is true, the GKR's boundary
//! claims are claims about the hosts' words, so the GKR's soundness is about them. The batches add
//! their sum-check errors.

use std::collections::HashMap;

use dsig_binfield::{BinExt, BinTranscript, ChallengeField};
use dsig_field::keccak::{RC, keccak_p, round};
use dsig_field::poly::{eq_at_index, eq_table};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::{
    Boundary, COMPACT_TAG, QUARTER_TAG, GkrAlgebra, GkrChannel, GkrError, GkrField, GkrProof, ROW_VARS, State, Variant,
    bind_and_draw_compact_r0, bind_and_draw_quarter_r0, bind_and_draw_r0,
    compact_gkr_element_count, gkr_element_count, quarter_gkr_element_count,
    prove_paired_compact_with_r0, prove_paired_with_r0, prove_quarter_with_r0, prove_with_r0,
    verify_compact_with_r0, verify_quarter_with_r0, verify_with_r0,
};

use crate::adjacent_link::BilinearGather;
use crate::hidden::{Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx, Val};
use crate::layout::{Layout, SegId};
use crate::pointer_link::{BIT_VARS, ClaimBatchProof, PointerLinkCo, SegClaims, fold_shared};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use dsig_binfield::wire::{Reader, Writer};

const LABEL: &[u8] = b"dsig-spine/keccak-in-place/v2";
const SHARED_LABEL: &[u8] = b"dsig-spine/keccak-in-place/shared/v1";
/// The GKR statement, Lean `PanZk.Zkvm.SemVmLabels.keccakInPlaceStatement`.
pub const STATEMENT: &[u8] = b"dsig-spine/keccak-in-place";
const LABEL_VALUES: &[u8] = b"dsig-spine/keccak-in-place/values";

/// Words of a Keccak state.
pub const STATE_WORDS: usize = 25;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KeccakInPlaceError {
    /// Bad parameters, or a segment of the wrong size.
    Segment,
    ProofShape,
    Gkr(GkrError),
    /// A boundary claim of the GKR is not the hosts' values combined.
    Boundary,
    /// A batch does not end at `W~(x) m~(x)`.
    BatchFinal,
}

/// A permutation of a lane: 25 input words and 25 output words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PermPort {
    pub in_words: Vec<usize>,
    pub out_words: Vec<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckpointPort {
    pub port: PermPort,
    /// Some for Keccak-f[1600], None for Keccak-p[1600,12].
    pub midpoint: Option<[usize; STATE_WORDS]>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuarterPort {
    pub port: PermPort,
    /// In chronological order, the states after rounds 6, 12, 18 of a full
    /// permutation, or after the first six rounds of a 12-round permutation.
    pub checkpoints: Vec<[usize; STATE_WORDS]>,
}

type PortCheckpoints = Vec<[usize; STATE_WORDS]>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PermHost<P = PermPort> {
    pub seg: SegId,
    pub lane_vars: usize,
    /// `6 + word_vars` of one lane.
    pub stride_vars: usize,
    pub ports: Vec<P>,
}

/// One Keccak-GKR over every permutation port of every host; see the module documentation. The constructors make it at `GF(2^320)`; [`Self::over`]
/// is the same at another challenge field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeccakInPlaceCo<E: ChallengeField = BinExt> {
    pub variant: Variant,
    pub hosts: Vec<PermHost>,
    /// Indexed by host, then port. Only present in checkpointed mode.
    checkpoints: Option<Vec<Vec<PortCheckpoints>>>,
    /// Whether `bind` absorbs the description of the hosts and ports.
    described: bool,
    mode: BatchMode,
    field: core::marker::PhantomData<E>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BatchMode {
    Separate,
    Shared,
    Compact,
    Quarter,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeccakInPlaceProof<E: ChallengeField = BinExt> {
    pub gkr: GkrProof<E>,
    /// One value per boundary per host. Empty if the boundary values are used directly.
    pub vals: Vec<Vec<E>>,
    /// One per boundary per host, or one shared batch.
    pub batches: Vec<ClaimBatchProof<E>>,
}

impl<E: ChallengeField> KeccakInPlaceProof<E> {
    /// Bytes of the serialized proof (GKR + gathered boundary values + host word batches).
    pub fn byte_len(&self) -> usize {
        self.to_bytes().len()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        let gkr = self.gkr.to_bytes();
        w.count(gkr.len());
        w.part(&gkr);
        w.count(self.vals.len());
        for v in &self.vals {
            w.count(v.len());
            w.exts(v);
        }
        w.count(self.batches.len());
        for b in &self.batches {
            w.rounds(&b.rounds);
            w.ext(b.value);
        }
        w.finish()
    }

    /// The inverse of [`Self::to_bytes`] over `E`; [`KeccakInPlaceProof::from_bytes`] is its form at `GF(2^320)`.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let len = r.count()?;
        let gkr = GkrProof::decode(r.part(len)?)?;
        let n = r.count()?;
        let mut vals = Vec::with_capacity(n.min(8));
        for _ in 0..n {
            let k = r.count()?;
            vals.push(r.fields(k)?);
        }
        let n = r.count()?;
        let mut batches = Vec::with_capacity(n.min(64));
        for _ in 0..n {
            batches.push(ClaimBatchProof { rounds: r.field_rounds()?, value: r.field()? });
        }
        r.finish()?;
        Some(Self { gkr, vals, batches })
    }
}

impl KeccakInPlaceProof {
    /// [`KeccakInPlaceProof::decode`] at `GF(2^320)`.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        Self::decode(bytes)
    }
}

/// A block of instances: host, port, offset.
#[derive(Clone, Copy, Debug)]
struct Block {
    host: usize,
    port: usize,
    off: usize,
}

/// A boundary of one segment in the GKR stack, numbered chronologically.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Gather {
    Output(usize),
    Input(usize),
}

impl Gather {
    fn segment(self) -> usize {
        match self {
            Self::Output(i) | Self::Input(i) => i,
        }
    }

    fn table(self, segments: usize) -> Boundary {
        match self {
            Self::Output(i) if i + 1 == segments => Boundary::Output,
            Self::Input(0) => Boundary::Input,
            _ => Boundary::Midpoint,
        }
    }
}

impl KeccakInPlaceCo {
    pub fn new(layout: &Layout, variant: Variant, hosts: Vec<PermHost>) -> Result<Self, KeccakInPlaceError> {
        let co = Self { variant, hosts, checkpoints: None, described: true, mode: BatchMode::Separate, field: core::marker::PhantomData };
        co.check(layout)?;
        Ok(co)
    }

    /// Prove full Keccak and TurboSHAKE permutations with one checkpointed GKR.
    /// Supply the state after the first 12 rounds of every full permutation.
    /// A missing midpoint selects TurboSHAKE, which uses only the last 12 rounds.
    pub fn checkpointed(layout: &Layout, hosts: Vec<PermHost<CheckpointPort>>) -> Result<Self, KeccakInPlaceError> {
        Self::grouped(layout, hosts, BatchMode::Separate, |p| (p.port, p.midpoint.into_iter().collect()))
    }

    /// Six GKR layers over four groups of rounds on a single host with no
    /// lane variables. All eight claims share a batch. Eager verification only.
    pub fn quarter(layout: &Layout, hosts: Vec<PermHost<QuarterPort>>) -> Result<Self, KeccakInPlaceError> {
        Self::grouped(layout, hosts, BatchMode::Quarter, |p| (p.port, p.checkpoints))
    }

    fn grouped<P>(
        layout: &Layout,
        hosts: Vec<PermHost<P>>,
        mode: BatchMode,
        split: impl Fn(P) -> (PermPort, PortCheckpoints),
    ) -> Result<Self, KeccakInPlaceError> {
        let (hosts, checkpoints) = hosts
            .into_iter()
            .map(|h| {
                let (ports, mids) = h.ports.into_iter().map(&split).unzip();
                (PermHost { seg: h.seg, lane_vars: h.lane_vars, stride_vars: h.stride_vars, ports }, mids)
            })
            .unzip();
        let co = Self {
            variant: Variant::Keccak24Checkpointed, hosts, checkpoints: Some(checkpoints),
            described: true, mode, field: core::marker::PhantomData,
        };
        co.check(layout)?;
        Ok(co)
    }

    /// For small batches on one host with no lane variables, use one instance
    /// per GKR pack and combine the four boundary claims into a single batch.
    /// This profile supports eager verification only.
    pub fn checkpointed_compact(layout: &Layout, hosts: Vec<PermHost<CheckpointPort>>) -> Result<Self, KeccakInPlaceError> {
        let mut co = Self::checkpointed(layout, hosts)?.with_shared_gather()?;
        co.mode = BatchMode::Compact;
        Ok(co)
    }

}

impl<E: ChallengeField> KeccakInPlaceCo<E> {
    /// These permutations over the challenge field `F`: the same hosts and ports.
    pub fn over<F: ChallengeField>(self) -> KeccakInPlaceCo<F> {
        let Self { variant, hosts, checkpoints, described, mode, .. } = self;
        KeccakInPlaceCo { variant, hosts, checkpoints, described, mode, field: core::marker::PhantomData }
    }

    /// Combine all checkpointed boundary claims in one sum-check. The
    /// single host makes each target equal to its GKR value plus public padding.
    /// With no lane variables, the table is identical across the claims.
    pub fn with_shared_gather(mut self) -> Result<Self, KeccakInPlaceError> {
        if !self.can_share() {
            return Err(KeccakInPlaceError::Segment);
        }
        if self.mode == BatchMode::Separate {
            self.mode = BatchMode::Shared;
        }
        Ok(self)
    }

    fn can_share(&self) -> bool {
        self.variant.mixed() && self.hosts.len() == 1 && self.hosts[0].lane_vars == 0
    }

    fn segment_vars(&self) -> usize {
        if self.mode == BatchMode::Quarter { 2 } else { usize::from(self.variant.mixed()) }
    }

    fn rounds(&self) -> usize {
        if self.mode == BatchMode::Quarter { 6 } else { self.variant.gkr_rounds() }
    }

    fn gathers(&self) -> &'static [Gather] {
        use Gather::*;
        // GKR returns outputs in descending segment order, then inputs in the same order.
        match self.segment_vars() {
            2 => &[Output(3), Output(2), Output(1), Output(0), Input(3), Input(2), Input(1), Input(0)],
            1 => &[Output(1), Output(0), Input(1), Input(0)],
            _ => &[Output(0), Input(0)],
        }
    }

    fn check(&self, layout: &Layout) -> Result<(), KeccakInPlaceError> {
        let segs = layout.segments();
        let ok = self.variant.mixed() == self.checkpoints.is_some()
            && (self.mode == BatchMode::Separate || self.can_share())
            && self.checkpoints.as_ref().is_none_or(|m| m.len() == self.hosts.len())
            && !self.hosts.is_empty()
            && self.hosts.iter().enumerate().all(|(hi, h)| {
                if h.stride_vars < BIT_VARS || h.ports.is_empty()
                    || !segs.get(h.seg.0).is_some_and(|s| Some(s.vars) == h.lane_vars.checked_add(h.stride_vars))
                {
                    return false;
                }
                let Some(words) = 1usize.checked_shl((h.stride_vars - BIT_VARS) as u32) else { return false };
                self.checkpoints.as_ref().is_none_or(|m| {
                    m[hi].len() == h.ports.len()
                        && m[hi].iter().all(|mid| {
                            let valid = if self.mode == BatchMode::Quarter {
                                matches!(mid.len(), 1 | 3)
                            } else {
                                mid.len() <= 1
                            };
                            valid && mid.iter().flatten().all(|&w| w < words)
                        })
                }) && h.ports.iter().all(|p| {
                    p.in_words.len() == STATE_WORDS
                        && p.out_words.len() == STATE_WORDS
                        && p.in_words.iter().chain(&p.out_words).all(|&w| w < words)
                })
            });
        if ok { Ok(()) } else { Err(KeccakInPlaceError::Segment) }
    }

    /// The blocks in offset order, and the instance variables.
    fn blocks(&self) -> (Vec<Block>, usize) {
        let mut bs: Vec<(usize, usize)> = self.hosts.iter().enumerate().flat_map(|(h, host)| (0..host.ports.len()).map(move |p| (h, p))).collect();
        bs.sort_by_key(|&(h, _)| core::cmp::Reverse(self.hosts[h].lane_vars));
        let mut off = 0usize;
        let blocks = bs
            .into_iter()
            .map(|(host, port)| {
                let b = Block { host, port, off };
                off += 1usize << self.hosts[host].lane_vars;
                b
            })
            .collect();
        (blocks, off.next_power_of_two().trailing_zeros() as usize)
    }

    /// For hosts and ports the caller's transcript has already bound (a statement that names the
    /// whole program by one digest and carries the trace's shape): `bind` absorbs its label and
    /// no description.
    pub fn bound(mut self) -> Self {
        self.described = false;
        self
    }

    /// The shape a transparent verifier of these permutations reads, as the natural numbers
    /// `PanZk.Zkvm.TransparentHash.parsePerm` takes; `None` unless the link is [`Self::bound`],
    /// of one 12- or 24-round variant without midpoints, with a batch per boundary and host
    /// ([`Self::new`]). A segment is `vars sel`, with `sel = offset >> vars` the bits
    /// [`Layout::lift`] appends:
    ///
    /// ```text
    /// bit_vars variant_tag hosts
    ///   per host: seg lane_vars stride_vars ports
    ///     per port: in_word x 25, out_word x 25
    /// ```
    pub fn transparent_shape(&self, layout: &Layout) -> Option<Vec<u64>> {
        if self.described || self.mode != BatchMode::Separate || self.checkpoints.is_some() {
            return None;
        }
        let mut out = vec![layout.bit_vars() as u64, u64::from(self.variant.tag()), self.hosts.len() as u64];
        for h in &self.hosts {
            let s = &layout.segments()[h.seg.0];
            out.extend([s.vars as u64, (s.offset >> s.vars) as u64, h.lane_vars as u64, h.stride_vars as u64]);
            out.push(h.ports.len() as u64);
            for p in &h.ports {
                out.extend(p.in_words.iter().chain(&p.out_words).map(|&w| w as u64));
            }
        }
        Some(out)
    }

    fn bind_header(&self, layout: &Layout, t: &mut PublicHeader<'_>) -> Result<(), KeccakInPlaceError> {
        self.check(layout)?;
        let mut desc: Vec<u64> = if self.described { vec![u64::from(self.variant.tag()), self.hosts.len() as u64] } else { Vec::new() };
        for (hi, h) in self.hosts.iter().enumerate().filter(|_| self.described) {
            desc.extend([h.seg.0 as u64, h.lane_vars as u64, h.stride_vars as u64, h.ports.len() as u64]);
            for (pi, p) in h.ports.iter().enumerate() {
                desc.extend(p.in_words.iter().chain(&p.out_words).map(|&w| w as u64));
                if let Some(mids) = &self.checkpoints {
                    let mid = &mids[hi][pi];
                    // Counts zero and one preserve the original half-batch header.
                    desc.push(mid.len() as u64);
                    desc.extend(mid.iter().flatten().map(|&w| w as u64));
                }
            }
        }
        t.absorb_words(if self.mode == BatchMode::Separate { LABEL } else { SHARED_LABEL }, &desc);
        Ok(())
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(), KeccakInPlaceError> {
        self.bind_header(layout, &mut PublicHeader::new(t))
    }

    /// Short permutations occupy a suffix of the stack. Both the prover's
    /// trace and the verifier's two weights per segment use this same offset.
    fn start_segment(&self, hi: usize, pi: usize) -> usize {
        self.checkpoints.as_ref().map_or(0, |m| (1usize << self.segment_vars()) - 1 - m[hi][pi].len())
    }

    /// Adjacent segments share exactly the same checkpoint indices. Inactive
    /// segments use zero gather weight, so the input indices are placeholders.
    fn words(&self, hi: usize, pi: usize, table: Gather) -> &[usize] {
        let p = &self.hosts[hi].ports[pi];
        let start = self.start_segment(hi, pi);
        let position = table.segment() + usize::from(matches!(table, Gather::Output(_)));
        if position <= start {
            &p.in_words
        } else if position == 1 << self.segment_vars() {
            &p.out_words
        } else {
            &self.checkpoints.as_ref().expect("checkpointed")[hi][pi][position - start - 1]
        }
    }

    /// Per-host port block selector weights `w_{h, p} = eq(r_i[lv_h..], off_{h, p} >> lv_h)` and
    /// their sum `total_weight = sum_b w_b`.
    fn block_weights(&self, table: Gather, blocks: &[Block], n: usize, r_i: &[E]) -> (Vec<Vec<E>>, E) {
        let mut by_lv_count: HashMap<usize, usize> = HashMap::new();
        for b in blocks {
            *by_lv_count.entry(self.hosts[b.host].lane_vars).or_insert(0) += 1;
        }
        let mut eq_hi_tables: HashMap<usize, Vec<E>> = HashMap::new();
        for (&lv, &cnt) in &by_lv_count {
            let hi = n - lv;
            if cnt * hi > (1usize << hi) {
                eq_hi_tables.insert(lv, eq_table(&r_i[lv..]));
            }
        }
        let mut host_weights: Vec<Vec<E>> = self.hosts.iter().map(|h| vec![E::ZERO; h.ports.len()]).collect();
        let mut total_weight = E::ZERO;
        for b in blocks {
            if table.segment() < self.start_segment(b.host, b.port) {
                continue;
            }
            let lv = self.hosts[b.host].lane_vars;
            let idx = b.off >> lv;
            let w = match eq_hi_tables.get(&lv) {
                Some(tab) => tab[idx],
                None => eq_at_index(&r_i[lv..], idx),
            };
            host_weights[b.host][b.port] = w;
            total_weight ^= w;
        }
        (host_weights, total_weight)
    }

    /// Padding term `(1 - total_weight) * Z~(r_b, r_w)` (`Z = Keccak-p(0)` for `Output`, `0` for `Input`).
    fn pad_term(&self, table: Gather, r_b: &[E], eq_w: &[E], total_weight: E) -> E {
        if matches!(table, Gather::Input(_)) || total_weight == E::ONE {
            return E::ZERO;
        }
        let mut z: State = [0; STATE_WORDS];
        if self.variant.mixed() {
            // Each group is padded independently, with the image of zero
            // under only that group's round constants.
            let rounds = self.rounds();
            let start = table.segment() * rounds;
            for &rc in &RC[start..start + rounds] {
                round(&mut z, rc);
            }
        } else {
            keccak_p(&mut z, self.rounds());
        }
        let eq_b = eq_table(r_b);
        let zv = z.iter().zip(eq_w).fold(E::ZERO, |s, (&x, &e)| {
            s ^ (e * (0..64).fold(E::ZERO, |a, i| if x >> i & 1 == 1 { a ^ eq_b[i] } else { a }))
        });
        (E::ONE ^ total_weight) * zv
    }

    /// Combine all ports of one host and their 25 state words.
    fn host_gather(
        &self,
        hi: usize,
        table: Gather,
        r_b: &[E],
        eq_w: &[E],
        port_weights: &[E],
    ) -> BilinearGather<E> {
        let h = &self.hosts[hi];
        let mut words = Vec::with_capacity(h.ports.len() * STATE_WORDS);
        for pi in 0..h.ports.len() {
            words.extend_from_slice(self.words(hi, pi, table));
        }
        BilinearGather {
            low: r_b.to_vec(),
            row_w: port_weights.to_vec(),
            col_w: eq_w[..STATE_WORDS].to_vec(),
            words,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn host_claims<V: Val<E>>(
        &self,
        hi: usize,
        table: Gather,
        r_b: &[E],
        eq_w: &[E],
        port_weights: &[E],
        lane: &[E],
        val: V,
    ) -> SegClaims<V, BilinearGather<E>, E> {
        let h = &self.hosts[hi];
        let gather = self.host_gather(hi, table, r_b, eq_w, port_weights);
        SegClaims {
            seg: h.seg,
            vars: h.lane_vars + h.stride_vars,
            lo: h.stride_vars,
            shared: lane.to_vec(),
            claims: vec![(gather, val)],
        }
    }

    /// The batch draws beta after all GKR claims are fixed and uses successive
    /// powers in GKR order. For k claims the additional error is at most (k-1)/|E|.
    fn shared_claims<V: Val<E>>(
        &self,
        blocks: &[Block],
        n: usize,
        boundary: &[dsig_keccak_gkr::BoundaryClaim<V, E>],
    ) -> SegClaims<V, BilinearGather<E>, E> {
        let h = &self.hosts[0];
        let mut claims = Vec::with_capacity(boundary.len());
        for (c, &gather) in boundary.iter().zip(self.gathers()) {
            let r_b = &c.point[..BIT_VARS];
            let eq_w = eq_table(&c.point[BIT_VARS..ROW_VARS]);
            let (weights, total) = self.block_weights(gather, blocks, n, &c.point[ROW_VARS..]);
            let pad = self.pad_term(gather, r_b, &eq_w, total);
            let w = self.host_gather(0, gather, r_b, &eq_w, &weights[0]);
            claims.push((w, c.value.clone() + V::from(pad)));
        }
        SegClaims { seg: h.seg, vars: h.stride_vars, lo: h.stride_vars, shared: vec![], claims }
    }
}

pub(crate) struct TxGkrChannel<'a, 'b, E: ChallengeField = BinExt>(pub(crate) &'a mut Tx<'b, E>);

impl<E: ChallengeField> GkrChannel<E> for TxGkrChannel<'_, '_, E> {
    #[inline]
    fn send(&mut self, label: &[u8], vals: &[E]) -> Vec<E> {
        self.0.send(label, vals)
    }

    #[inline]
    fn draw(&mut self) -> E {
        self.0.draw_challenge()
    }
}

pub(crate) struct AlgGkrWrap<'a, A>(pub(crate) &'a mut A);

impl<E: ChallengeField, A: Algebra<E>> GkrAlgebra<E> for AlgGkrWrap<'_, A> {
    type V = A::V;

    #[inline]
    fn recv(&mut self, t: &mut BinTranscript, label: &[u8], sent: &[E]) -> Vec<Self::V> {
        self.0.recv(t, label, sent)
    }

    #[inline]
    fn mul(&mut self, a: Self::V, b: Self::V) -> Self::V {
        self.0.mul(a, b)
    }

    #[inline]
    fn zero(&mut self, x: Self::V) -> bool {
        self.0.zero(x)
    }
}

impl<E: GkrField> CoProver<E> for KeccakInPlaceCo<E> {
    type Proof = KeccakInPlaceProof<E>;
    type Error = KeccakInPlaceError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(KeccakInPlaceProof<E>, Vec<Claim<E>>), KeccakInPlaceError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
    }
}

impl<E: GkrField> Coprocessor<E> for KeccakInPlaceCo<E> {
    type Proof = KeccakInPlaceProof<E>;
    type Error = KeccakInPlaceError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        let (_, n) = self.blocks();
        let gkr_sends = match self.mode {
            BatchMode::Quarter => quarter_gkr_element_count(self.variant, n),
            BatchMode::Compact => compact_gkr_element_count(self.variant, n),
            _ => gkr_element_count(self.variant, n),
        };
        let batch_sends: usize = self.hosts.iter().map(|h| 2 * h.stride_vars + 1).sum();
        let sends = gkr_sends + if self.mode != BatchMode::Separate {
            batch_sends
        } else {
            self.gathers().len() * (self.hosts.len() + batch_sends)
        };
        HiddenShape {
            sends,
            products: self.rounds(),
        }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_, E>) -> Result<(KeccakInPlaceProof<E>, Vec<Claim<E>>), KeccakInPlaceError> {
        let layout = table.layout;
        let (blocks, n, r0) = tx.bind_public_header(|h| {
            self.bind_header(layout, h)?;
            let (blocks, n) = self.blocks();
            let tag = match self.mode {
                BatchMode::Quarter => QUARTER_TAG,
                BatchMode::Compact => COMPACT_TAG,
                _ => self.variant.tag(),
            };
            h.absorb_small(b"keccak-bin-gkr/params", &[tag, n as u8]);
            h.absorb_header(b"keccak-bin-gkr/statement-boundary", STATEMENT);
            let r0: Vec<E> = h.draw_fields(ROW_VARS + n + self.segment_vars());
            Ok((blocks, n, r0))
        })?;
        let mut phase = crate::slab::PhaseTimer::start();
        let count = 1usize << n;
        let segments = 1 << self.segment_vars();
        let mut inputs = vec![[0; STATE_WORDS]; count * segments];
        for b in &blocks {
            let h = &self.hosts[b.host];
            let seg = table.segment(h.seg);
            let lw = 1usize << (h.stride_vars - BIT_VARS);
            for segment in self.start_segment(b.host, b.port)..segments {
                let idx = self.words(b.host, b.port, Gather::Input(segment));
                for u in 0..1usize << h.lane_vars {
                    inputs[segment * count + b.off + u] = core::array::from_fn(|j| seg[u * lw + idx[j]]);
                }
            }
        }
        phase.lap("keccak in place: inputs gathered");
        let (boundary, gkr) = if self.mode == BatchMode::Quarter {
            prove_quarter_with_r0(&inputs, &r0, &mut TxGkrChannel(tx))
        } else if self.mode == BatchMode::Compact {
            prove_paired_compact_with_r0(&inputs, &r0, &mut TxGkrChannel(tx))
        } else if self.variant.mixed() {
            prove_paired_with_r0(&inputs, &r0, &mut TxGkrChannel(tx))
        } else {
            let (states, proof) = prove_with_r0(self.variant, &inputs, &r0, &mut TxGkrChannel(tx));
            (states.claims, proof)
        };
        phase.lap("keccak in place: GKR");
        if self.mode != BatchMode::Separate {
            let g = self.shared_claims(&blocks, n, &boundary);
            let (batch, claim) = PointerLinkCo::<E>::prove_batch_in(table, &g, None, tx);
            phase.lap("keccak in place: shared host batch");
            return Ok((KeccakInPlaceProof { gkr, vals: vec![], batches: vec![batch] }, vec![claim]));
        }
        let mut all_vals = Vec::with_capacity(boundary.len());
        let mut batches = Vec::with_capacity(boundary.len() * self.hosts.len());
        let mut claims = Vec::with_capacity(boundary.len() * self.hosts.len());
        for (c, &gather) in boundary.iter().zip(self.gathers()) {
            let (r_b, r_w, r_i) = (&c.point[..BIT_VARS], &c.point[BIT_VARS..ROW_VARS], &c.point[ROW_VARS..]);
            let eq_b = eq_table(r_b);
            let eq_w = eq_table(r_w);
            let (host_weights, _) = self.block_weights(gather, &blocks, n, r_i);
            let mut folded = Vec::with_capacity(self.hosts.len());
            let mut true_vals = Vec::with_capacity(self.hosts.len());
            for (hi, h) in self.hosts.iter().enumerate() {
                let lane = &r_i[..h.lane_vars];
                let m = fold_shared(table.segment(h.seg), h.lane_vars + h.stride_vars, h.stride_vars, lane);
                let host_val = host_weights[hi].iter().enumerate().fold(E::ZERO, |acc, (pi, &wp)| {
                    if wp == E::ZERO {
                        return acc;
                    }
                    let port_val = self.words(hi, pi, gather).iter().zip(&eq_w[..STATE_WORDS]).fold(E::ZERO, |s, (&wd, &ew)| {
                        let wv = eq_b.iter().enumerate().fold(E::ZERO, |a, (b, &eb)| a ^ (eb * m[(wd << BIT_VARS) | b]));
                        s ^ (ew * wv)
                    });
                    acc ^ (wp * port_val)
                });
                true_vals.push(host_val);
                folded.push(m);
            }
            let sent_vals = tx.send(LABEL_VALUES, &true_vals);
            for (((hi, h), &val), m) in self.hosts.iter().enumerate().zip(&true_vals).zip(folded) {
                let g = self.host_claims(hi, gather, r_b, &eq_w, &host_weights[hi], &r_i[..h.lane_vars], val);
                let (batch, claim) = PointerLinkCo::<E>::prove_batch_in(table, &g, Some(m), tx);
                batches.push(batch);
                claims.push(claim);
            }
            all_vals.push(sent_vals);
        }
        phase.lap("keccak in place: boundary gathers, host folds and batches");
        Ok((KeccakInPlaceProof { gkr, vals: all_vals, batches }, claims))
    }

    fn verify_in<A: Algebra<E>>(
        &self,
        layout: &Layout,
        proof: &KeccakInPlaceProof<E>,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<E>, A::V)>, KeccakInPlaceError> {
        self.bind(layout, t)?;
        let (blocks, n) = self.blocks();
        let draw = match self.mode {
            BatchMode::Quarter => bind_and_draw_quarter_r0::<E>,
            BatchMode::Compact => bind_and_draw_compact_r0,
            _ => bind_and_draw_r0,
        };
        let verify = match self.mode {
            BatchMode::Quarter => verify_quarter_with_r0,
            BatchMode::Compact => verify_compact_with_r0,
            _ => verify_with_r0,
        };
        let r0 = draw(self.variant, 1 << n, STATEMENT, t).map_err(KeccakInPlaceError::Gkr)?;
        let boundary = verify(self.variant, 1 << n, &r0, &proof.gkr, &mut AlgGkrWrap(a), t)
            .map_err(KeccakInPlaceError::Gkr)?;
        self.verify_boundaries_in(layout, &blocks, n, &boundary, proof, a, t)
    }
}

impl KeccakInPlaceCo {
    /// Compute prover-side GKR linear/iota advice for deferred verification of `proof`.
    pub fn collect_deferred_advice(
        &self,
        layout: &Layout,
        proof: &KeccakInPlaceProof,
        t: &mut BinTranscript,
    ) -> Result<(Vec<Claim>, dsig_keccak_gkr::KeccakDeferredAdvice), KeccakInPlaceError> {
        if matches!(self.mode, BatchMode::Compact | BatchMode::Quarter) {
            return Err(KeccakInPlaceError::ProofShape);
        }
        self.bind(layout, t)?;
        let (blocks, n) = self.blocks();
        let (boundary, advice) = dsig_keccak_gkr::collect_deferred_advice(self.variant, 1 << n, STATEMENT, &proof.gkr, t)
            .map_err(KeccakInPlaceError::Gkr)?;
        let claims = self.verify_boundaries(layout, &blocks, n, &boundary, proof, t)?;
        Ok((claims, advice))
    }

    /// Deferred/holographic verifier for [`KeccakInPlaceCo`]: verifies the inner Keccak-GKR in
    /// deferred mode (deferring all `theta + rho + pi` linear contractions and `iota` inner
    /// products into `acc`), then checks the gathered host boundary values and host word batches.
    pub fn verify_deferred(
        &self,
        layout: &Layout,
        proof: &KeccakInPlaceProof,
        advice: &dsig_keccak_gkr::KeccakDeferredAdvice,
        acc: &mut dyn crate::carried_public::DeferredPublicEval,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>, KeccakInPlaceError> {
        if matches!(self.mode, BatchMode::Compact | BatchMode::Quarter) {
            return Err(KeccakInPlaceError::ProofShape);
        }
        self.bind(layout, t)?;
        let (blocks, n) = self.blocks();
        let (boundary, obligations) =
            dsig_keccak_gkr::verify_deferred(self.variant, 1 << n, STATEMENT, &proof.gkr, advice, t)
                .map_err(KeccakInPlaceError::Gkr)?;
        crate::carried_public::defer_keccak_obligations(&obligations, acc);
        self.verify_boundaries(layout, &blocks, n, &boundary, proof, t)
    }

    fn verify_boundaries(
        &self,
        layout: &Layout,
        blocks: &[Block],
        n: usize,
        boundary: &[dsig_keccak_gkr::BoundaryClaim],
        proof: &KeccakInPlaceProof,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>, KeccakInPlaceError> {
        self.verify_boundaries_in(layout, blocks, n, boundary, proof, &mut Plain, t)
    }
}

impl<E: ChallengeField> KeccakInPlaceCo<E> {
    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    fn verify_boundaries_in<A: Algebra<E>>(
        &self,
        layout: &Layout,
        blocks: &[Block],
        n: usize,
        boundary: &[dsig_keccak_gkr::BoundaryClaim<A::V, E>],
        proof: &KeccakInPlaceProof<E>,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<E>, A::V)>, KeccakInPlaceError> {
        if boundary.len() != self.gathers().len()
            || boundary.iter().zip(self.gathers()).any(|(c, &g)| c.table != g.table(1 << self.segment_vars()) || c.point.len() != ROW_VARS + n)
        {
            return Err(KeccakInPlaceError::ProofShape);
        }
        if self.mode != BatchMode::Separate {
            if !proof.vals.is_empty() || proof.batches.len() != 1 {
                return Err(KeccakInPlaceError::ProofShape);
            }
            let g = self.shared_claims(blocks, n, boundary);
            let claim = PointerLinkCo::<E>::verify_batch_in(a, layout, &g, &proof.batches[0], t)
                .map_err(|_| KeccakInPlaceError::BatchFinal)?;
            return Ok(vec![claim]);
        }
        if boundary.len() != proof.vals.len()
            || proof.batches.len() != boundary.len() * self.hosts.len()
            || proof.vals.iter().any(|v| v.len() != self.hosts.len())
        {
            return Err(KeccakInPlaceError::ProofShape);
        }
        let mut claims = Vec::with_capacity(boundary.len() * self.hosts.len());
        let mut batches = proof.batches.iter();
        for ((c, vals), &gather) in boundary.iter().zip(&proof.vals).zip(self.gathers()) {
            let (r_b, r_w, r_i) = (&c.point[..BIT_VARS], &c.point[BIT_VARS..ROW_VARS], &c.point[ROW_VARS..]);
            let eq_w = eq_table(r_w);
            let (host_weights, total_weight) = self.block_weights(gather, blocks, n, r_i);
            let pad = self.pad_term(gather, r_b, &eq_w, total_weight);
            let hv = a.recv(t, LABEL_VALUES, vals);
            let combined = hv.iter().fold(A::V::from(pad), |acc, v| acc + v.clone());
            if !a.zero(combined + c.value.clone()) {
                return Err(KeccakInPlaceError::Boundary);
            }
            for ((hi, h), val) in self.hosts.iter().enumerate().zip(hv) {
                let g = self.host_claims(hi, gather, r_b, &eq_w, &host_weights[hi], &r_i[..h.lane_vars], val);
                let b = batches.next().ok_or(KeccakInPlaceError::ProofShape)?;
                claims.push(PointerLinkCo::<E>::verify_batch_in(a, layout, &g, b, t).map_err(|_| KeccakInPlaceError::BatchFinal)?);
            }
        }
        Ok(claims)
    }
}

impl<E: GkrField> CoVerifier<E> for KeccakInPlaceCo<E> {
    type Proof = KeccakInPlaceProof<E>;
    type Error = KeccakInPlaceError;

    fn verify(&self, layout: &Layout, proof: &KeccakInPlaceProof<E>, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, KeccakInPlaceError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::slab::{SlabProver, SlabVerifier};
    use dsig_binfield::BinTarget;

    /// Two hosts: `a` with `2^3` lanes and one port (words `0..25` in, `32..57` out), `b` with
    /// `2^2` lanes and two ports (`0..25 -> 32..57`, `64..89 -> 96..121`): 16 blocks' worth of
    /// instances of which 4 are padding.
    fn setup(forge: impl Fn(&mut [u64], &Layout)) -> (Layout, Vec<u64>, KeccakInPlaceCo) {
        let layout = Layout::new(&[("a", 3 + 12), ("b", 2 + 13)]).unwrap();
        let mut words = vec![0u64; layout.words()];
        let mut fill = |seg: SegId, lanes: usize, lw: usize, base_in: usize, base_out: usize, salt: u64| {
            let start = layout.word_range(seg).start;
            for u in 0..lanes {
                let mut s: State = core::array::from_fn(|j| (u as u64 + salt).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ j as u64);
                words[start + u * lw + base_in..start + u * lw + base_in + 25].copy_from_slice(&s);
                keccak_p(&mut s, 12);
                words[start + u * lw + base_out..start + u * lw + base_out + 25].copy_from_slice(&s);
            }
        };
        fill(SegId(0), 8, 64, 0, 32, 1);
        fill(SegId(1), 4, 128, 0, 32, 100);
        fill(SegId(1), 4, 128, 64, 96, 200);
        forge(&mut words, &layout);
        let port = |i: usize, o: usize| PermPort { in_words: (i..i + 25).collect(), out_words: (o..o + 25).collect() };
        let hosts = vec![
            PermHost { seg: SegId(0), lane_vars: 3, stride_vars: 12, ports: vec![port(0, 32)] },
            PermHost { seg: SegId(1), lane_vars: 2, stride_vars: 13, ports: vec![port(0, 32), port(64, 96)] },
        ];
        let co = KeccakInPlaceCo::new(&layout, Variant::TurboShake12, hosts).unwrap();
        (layout, words, co)
    }

    fn run(forge: impl Fn(&mut [u64], &Layout), check: bool) -> Result<(), String> {
        let (layout, words, co) = setup(forge);
        // One true claim of the table's first bit, so the opening has a claim with the co off.
        let anchor = (vec![BinExt::ZERO; layout.bit_vars()], BinExt::from_bit(words[0] & 1 == 1));
        let mut t = BinTranscript::new(b"in-place");
        let mut sp = SlabProver::commit(layout.clone(), words, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).map_err(|e| format!("{e:?}"))?;
        sp.push_claims([anchor.clone()], &mut t).unwrap();
        let mut rng = XofRng::from_seed([3; 32]);
        // `check = false` is the mutation: the coprocessor is run by neither side.
        let proof = if check { Some(sp.run(&co, &mut rng, &mut t).map_err(|e| format!("{e:?}"))?) } else { None };
        let opening = sp.open(&mut t).map_err(|e| format!("{e:?}"))?;
        let proof = proof.map(|p| KeccakInPlaceProof::from_bytes(&p.to_bytes()).unwrap());
        let mut t = BinTranscript::new(b"in-place");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).map_err(|e| format!("{e:?}"))?;
        sv.push_claims([anchor], &mut t).unwrap();
        if let Some(p) = &proof {
            sv.run(&co, p, &mut t).map_err(|e| format!("{e:?}"))?;
        }
        sv.finish(&opening, &mut t).map_err(|e| format!("{e:?}"))
    }

    #[test]
    fn keccak_in_place_accepts_and_refuses_a_wrong_output() {
        run(|_, _| {}, true).unwrap();
        // One output word of the second port of host `b`, lane 3, flipped.
        let forge = |w: &mut [u64], l: &Layout| w[l.word_range(SegId(1)).start + 3 * 128 + 96 + 7] ^= 1 << 40;
        let err = run(forge, true).unwrap_err();
        assert!(err.contains("Boundary") || err.contains("Pcs") || err.contains("Batch"), "{err}");
        // Mutation check: without the coprocessor the forged table proves.
        run(forge, false).unwrap();
        // An input word changed with its output left as it was.
        let forge_in = |w: &mut [u64], l: &Layout| w[l.word_range(SegId(0)).start + 5 * 64 + 24] ^= 1;
        assert!(run(forge_in, true).is_err());
    }

    /// The same hosts at `GF(2^192)`, padding included: an honest table proves and a wrong output does not.
    #[test]
    fn keccak_in_place_at_192() {
        use dsig_binfield::BinExt192;
        let at = |forge: &dyn Fn(&mut [u64], &Layout)| {
            let (layout, words, co) = setup(forge);
            let co = co.over::<BinExt192>();
            let bits = Bits { layout: &layout, words: &words };
            let mut t = BinTranscript::new(b"in-place-192");
            let (p, claims) = CoProver::prove(&co, &bits, &mut XofRng::from_seed([5; 32]), &mut t).unwrap();
            let back = KeccakInPlaceProof::<BinExt192>::decode(&p.to_bytes()).unwrap();
            assert_eq!(back, p);
            let mut t = BinTranscript::new(b"in-place-192");
            CoVerifier::verify(&co, &layout, &back, &mut t).map(|c| c == claims)
        };
        assert_eq!(at(&|_, _| {}), Ok(true));
        for bit in [0, 40, 63] {
            assert!(at(&|w, l| w[l.word_range(SegId(1)).start + 3 * 128 + 96 + 7] ^= 1 << bit).is_err());
        }
    }

    #[test]
    fn keccak_in_place_padding_is_the_permutation_of_zero() {
        // A co whose instance table has padding (12 of 16): the honest run above covers it; here
        // the same with a single host of one lane (one instance, no padding).
        let layout = Layout::new(&[("a", 12)]).unwrap();
        let mut words = vec![0u64; layout.words()];
        let mut s: State = core::array::from_fn(|j| j as u64 * 3 + 1);
        words[..25].copy_from_slice(&s);
        keccak_p(&mut s, 12);
        words[32..57].copy_from_slice(&s);
        let hosts = vec![PermHost { seg: SegId(0), lane_vars: 0, stride_vars: 12, ports: vec![PermPort { in_words: (0..25).collect(), out_words: (32..57).collect() }] }];
        let co = KeccakInPlaceCo::new(&layout, Variant::TurboShake12, hosts).unwrap();
        let mut t = BinTranscript::new(b"one");
        let mut sp = SlabProver::commit(layout.clone(), words, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        let p = sp.run(&co, &mut XofRng::from_seed([4; 32]), &mut t).unwrap();
        let opening = sp.open(&mut t).unwrap();
        let mut t = BinTranscript::new(b"one");
        let mut sv = SlabVerifier::new(layout, &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        sv.run(&co, &p, &mut t).unwrap();
        sv.finish(&opening, &mut t).unwrap();
    }

    /// 24 permutation ports in a single host (with padding up to 32 instances): boundary `vals`
    /// stays at 1 field element per boundary (80 B total vs 48,000 B before gather folding), and
    /// forging one bit in port 23 is rejected.
    #[test]
    fn keccak_in_place_24_ports_uses_single_gather_claim() {
        let np = 24usize;
        // `24 * 50 = 1200` words fits inside `2^11 = 2048` words (`stride_vars = 6 + 11 = 17`).
        let (lv, stride, lw) = (1usize, 17usize, 2048usize);
        let layout = Layout::new(&[("host", lv + stride)]).unwrap();
        let mut words = vec![0u64; layout.words()];
        let mut ports = Vec::with_capacity(np);
        for p in 0..np {
            let in_base = p * 50;
            let out_base = in_base + 25;
            ports.push(PermPort {
                in_words: (in_base..in_base + 25).collect(),
                out_words: (out_base..out_base + 25).collect(),
            });
            for u in 0..1usize << lv {
                let mut s: State = core::array::from_fn(|j| ((p * 100 + u) as u64 + 1).wrapping_mul(0x517cc1b727220a95) ^ j as u64);
                words[u * lw + in_base..u * lw + in_base + 25].copy_from_slice(&s);
                keccak_p(&mut s, 12);
                words[u * lw + out_base..u * lw + out_base + 25].copy_from_slice(&s);
            }
        }
        let co = KeccakInPlaceCo::new(&layout, Variant::TurboShake12, vec![PermHost { seg: SegId(0), lane_vars: lv, stride_vars: stride, ports }]).unwrap();
        let mut t = BinTranscript::new(b"k24");
        let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        let proof = sp.run(&co, &mut XofRng::from_seed([11; 32]), &mut t).unwrap();
        let opening = sp.open(&mut t).unwrap();
        // Constant 1 gathered value per boundary (2 total) and 1 batch per boundary (2 total)!
        assert_eq!(proof.vals.len(), 2);
        assert_eq!(proof.vals[0].len(), 1);
        assert_eq!(proof.vals[1].len(), 1);
        assert_eq!(proof.batches.len(), 2);
        let mut tv = BinTranscript::new(b"k24");
        let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut tv).unwrap();
        sv.run(&co, &proof, &mut tv).unwrap();
        sv.finish(&opening, &mut tv).unwrap();

        // Tampering with the single gathered boundary value fails `Boundary`.
        let mut bad_pf = proof.clone();
        bad_pf.vals[0][0] ^= BinExt::ONE;
        let mut tv_bad = BinTranscript::new(b"k24");
        let mut sv_bad = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut tv_bad).unwrap();
        assert!(matches!(sv_bad.run(&co, &bad_pf, &mut tv_bad), Err(crate::slab::SlabError::Coprocessor(KeccakInPlaceError::Boundary))));

        // Forging one bit of port 23's output in lane 1 is caught end-to-end.
        let mut forged = words;
        forged[lw + 23 * 50 + 25 + 12] ^= 1 << 7;
        let mut tf = BinTranscript::new(b"k24-forged");
        let mut spf = SlabProver::commit(layout.clone(), forged, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut tf).unwrap();
        let pff = spf.run(&co, &mut XofRng::from_seed([12; 32]), &mut tf).unwrap();
        let openf = spf.open(&mut tf).unwrap();
        let mut tvf = BinTranscript::new(b"k24-forged");
        let mut svf = SlabVerifier::new(layout, &openf.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"", &mut tvf).unwrap();
        let res = svf.run(&co, &pff, &mut tvf).and_then(|()| svf.finish(&openf, &mut tvf).map_err(crate::slab::SlabError::from));
        assert!(res.is_err(), "forged port 23 output must be rejected");
    }

    #[test]
    fn keccak_in_place_hiding_mode_accepts_simulates_and_refuses_lie() {
        use crate::hidden::harness::{Variant, false_table_rejected, one_view_two_witnesses, run as run_hid, run_changed};

        let (layout, wa, co) = setup(|_, _| {});
        let (_, wb, _) = setup(|w, l| {
            let start = l.word_range(SegId(0)).start;
            let mut s: State = core::array::from_fn(|j| (j as u64 + 777).wrapping_mul(0x517c_c1b7_2722_0a95));
            w[start..start + 25].copy_from_slice(&s);
            keccak_p(&mut s, 12);
            w[start + 32..start + 57].copy_from_slice(&s);
        });
        run_hid(&layout, &wa, &co, Variant::default()).unwrap();
        one_view_two_witnesses(&layout, &co, &wa, &wb, &|pf| {
            let mut out = Vec::new();
            out.extend_from_slice(pf.gkr.top());
            for l in pf.gkr.layers() {
                out.extend_from_slice(&l.product);
                out.extend_from_slice(&l.packs);
                out.extend_from_slice(&l.positions);
                out.extend_from_slice(&l.values);
            }
            out.extend_from_slice(pf.gkr.bottom());
            out.extend_from_slice(pf.gkr.below());
            for (vals, bs) in pf.vals.iter().zip(pf.batches.chunks_exact(co.hosts.len())) {
                out.extend_from_slice(vals);
                for b in bs {
                    for r in &b.rounds {
                        out.extend_from_slice(r);
                    }
                    out.push(b.value);
                }
            }
            out
        });

        let (_, forged, _) = setup(|w, l| w[l.word_range(SegId(1)).start + 3 * 128 + 96 + 7] ^= 1 << 40);
        assert_eq!(run_hid(&layout, &forged, &co, Variant::default()).unwrap_err(), "prove: Masks");
        false_table_rejected(&layout, &forged, &co).unwrap();
        assert!(
            run_changed(&layout, &wa, &co, Variant::default(), &|pf| {
                pf.tamper_for_test(|inner, _, _, _| inner.vals[0][0] ^= BinExt::ONE);
            })
            .is_err()
        );
    }

    fn mixed_host() -> (Layout, Vec<u64>, PermHost<CheckpointPort>) {
        // Two full permutations and one TurboSHAKE. At size four, low has
        // two pads and high has one. All four boundary claims are different.
        let layout = Layout::new(&[("mixed", 14)]).unwrap();
        let mut words = vec![0; layout.words()];
        let mut ports = Vec::new();
        for (start, full) in [(0, true), (75, false), (125, true)] {
            let mut a: State = core::array::from_fn(|i| (start + i + 1) as u64 * 3163);
            words[start..start + 25].copy_from_slice(&a);
            let midpoint = full.then(|| {
                for &rc in &RC[..12] {
                    round(&mut a, rc);
                }
                words[start + 25..start + 50].copy_from_slice(&a);
                core::array::from_fn(|i| start + 25 + i)
            });
            let out = start + if full { 50 } else { 25 };
            keccak_p(&mut a, 12);
            words[out..out + 25].copy_from_slice(&a);
            ports.push(CheckpointPort {
                port: PermPort { in_words: (start..start + 25).collect(), out_words: (out..out + 25).collect() },
                midpoint,
            });
        }
        (layout, words, PermHost { seg: SegId(0), lane_vars: 0, stride_vars: 14, ports })
    }

    #[test]
    fn shared_gather_uses_one_batch_and_binds_both_halves() {
        use crate::hidden::harness::{Variant, false_table_rejected, run as run_hid, run_changed};

        let (layout, words, host) = mixed_host();
        let normal = KeccakInPlaceCo::checkpointed(&layout, vec![host.clone()]).unwrap();
        let co = normal.clone().with_shared_gather().unwrap();
        let table = Bits { layout: &layout, words: &words };
        let transcript = || BinTranscript::new(b"shared");
        let (pf, claims) = co.prove(&table, &mut XofRng::from_seed([8; 32]), &mut transcript()).unwrap();
        assert_eq!(claims.len(), 1);
        assert_eq!(co.verify(&layout, &pf, &mut transcript()).unwrap(), claims);
        assert_eq!(co.collect_deferred_advice(&layout, &pf, &mut transcript()).unwrap().0, claims);
        assert!(normal.verify(&layout, &pf, &mut transcript()).is_err());
        assert_eq!(normal.hidden_shape(&layout).sends - co.hidden_shape(&layout).sends, 4 + 3 * (2 * 14 + 1));
        let extra = KeccakInPlaceCo::checkpointed(&layout, vec![host.clone(), host.clone()]).unwrap();
        assert_eq!(extra.with_shared_gather(), Err(KeccakInPlaceError::Segment));
        let mut lanes = host;
        lanes.lane_vars = 1;
        let multi = KeccakInPlaceCo::checkpointed(&Layout::new(&[("mixed", 15)]).unwrap(), vec![lanes]).unwrap();
        assert_eq!(multi.with_shared_gather(), Err(KeccakInPlaceError::Segment));

        let proof = run_hid(&layout, &words, &co, Variant::default()).unwrap();
        assert!(proof.inner().vals.is_empty());
        assert_eq!(proof.inner().batches.len(), 1);
        assert_eq!(KeccakInPlaceProof::from_bytes(&proof.inner().to_bytes()).as_ref(), Some(proof.inner()));
        assert!(run_changed(&layout, &words, &co, Variant::default(), &|pf| {
            pf.tamper_for_test(|inner, _, _, _| inner.batches[0].value ^= BinExt::ONE);
        }).is_err());
        let mut forged = words.clone();
        forged[25] ^= 1;
        let mut a: State = forged[25..50].try_into().unwrap();
        keccak_p(&mut a, 12);
        forged[50..75].copy_from_slice(&a);
        assert_eq!(run_hid(&layout, &forged, &co, Variant::default()).unwrap_err(), "prove: Masks");
        false_table_rejected(&layout, &forged, &co).unwrap();
        let mut changed = words.clone();
        changed[75] ^= 1;
        assert_eq!(run_hid(&layout, &changed, &co, Variant::default()).unwrap_err(), "prove: Masks");
    }

    #[test]
    fn compact_checkpointed_has_one_hidden_gather_and_its_own_wire_tag() {
        use crate::hidden::harness::{Variant, run as run_hid};

        // The d16 workload has 42 full permutations and six 12-round ones.
        // Reuse the fixture's words to exercise all 64 padded instance slots.
        let (_, mut words, mut host) = mixed_host();
        host.ports = (0..48).map(|i| host.ports[usize::from(i >= 42)].clone()).collect();
        host.stride_vars = 18;
        let layout = Layout::new(&[("mixed", 18)]).unwrap();
        words.resize(layout.words(), 0);
        let regular = KeccakInPlaceCo::checkpointed(&layout, vec![host.clone()]).unwrap().with_shared_gather().unwrap();
        let co = KeccakInPlaceCo::checkpointed_compact(&layout, vec![host]).unwrap();
        assert_eq!(co.hidden_shape(&layout), HiddenShape { sends: 626 + 37, products: 12 });
        let table = Bits { layout: &layout, words: &words };
        let transcript = || BinTranscript::new(b"compact");
        let (pf, claims) = co.prove(&table, &mut XofRng::from_seed([5; 32]), &mut transcript()).unwrap();
        assert_eq!(co.verify(&layout, &pf, &mut transcript()).unwrap(), claims);
        assert!(regular.verify(&layout, &pf, &mut transcript()).is_err());
        let (other, _) = regular.prove(&table, &mut XofRng::from_seed([6; 32]), &mut transcript()).unwrap();
        assert!(co.verify(&layout, &other, &mut transcript()).is_err());
        let proof = run_hid(&layout, &words, &co, Variant::default()).unwrap();
        assert_eq!(proof.inner().gkr.element_count(), 626);
        assert_eq!(KeccakInPlaceProof::from_bytes(&proof.inner().to_bytes()).as_ref(), Some(proof.inner()));
        words[75] ^= 1;
        assert_eq!(run_hid(&layout, &words, &co, Variant::default()).unwrap_err(), "prove: Masks");
    }

    #[test]
    fn quarter_binds_eight_boundaries_on_a_tiled_host() {
        use crate::hidden::harness::{Variant, false_table_rejected, run as run_hid};
        use crate::layout::Axis;

        let layout = Layout::tiled(&[("mixed", &[Axis::zero(13, 6176)])]).unwrap();
        let mut words = vec![0; layout.words()];
        let mut ports = Vec::new();
        // Place the final output at the edge of the last live tile.
        let mut at = 6176 - 42 * 125 - 6 * 75;
        for i in 0..48 {
            let start = at;
            let mut state: State = core::array::from_fn(|j| (start + j + 1) as u64 * 3163);
            let mut expected = state;
            let rounds = if i < 42 { 24 } else { 12 };
            keccak_p(&mut expected, rounds);
            words[at..at + 25].copy_from_slice(&state);
            let mut checkpoints = Vec::new();
            for block in RC[24 - rounds..].chunks_exact(6) {
                for &rc in block {
                    round(&mut state, rc);
                }
                at += 25;
                words[at..at + 25].copy_from_slice(&state);
                if at != start + 25 * (rounds / 6) {
                    checkpoints.push(core::array::from_fn(|j| at + j));
                }
            }
            assert_eq!(state, expected);
            let port = PermPort { in_words: (start..start + 25).collect(), out_words: (at..at + 25).collect() };
            ports.push(QuarterPort { port, checkpoints });
            at += 25;
        }
        assert_eq!(at, 6176);
        let mut host = PermHost { seg: SegId(0), lane_vars: 0, stride_vars: 19, ports };
        let co = KeccakInPlaceCo::quarter(&layout, vec![host.clone()]).unwrap();
        assert_eq!(co.hidden_shape(&layout), HiddenShape { sends: 342 + 39, products: 6 });
        assert_eq!(co.hidden_shape(&layout).slots(), 399);
        let proof = run_hid(&layout, &words, &co, Variant::default()).unwrap();
        assert_eq!(proof.inner().gkr.element_count(), 342);
        assert_eq!(proof.inner().gkr.boundary_count(), 8);
        assert!(proof.inner().vals.is_empty());
        assert_eq!(proof.inner().batches.len(), 1);
        let mut wire = Writer::new();
        proof.write_with(&mut wire, &proof.inner().to_bytes());
        let bytes = wire.finish();
        assert_eq!(bytes.len(), 16_032);
        let mut reader = Reader::new(&bytes);
        let decoded = crate::hidden::HiddenProof::read_with(&mut reader, KeccakInPlaceProof::from_bytes).unwrap();
        reader.finish().unwrap();
        assert_eq!(&decoded, &proof);

        // Changing the first active checkpoint while recomputing everything
        // after it must fail even though every subsequent segment is valid.
        for pi in [0, 47] {
            let mut forged = words.clone();
            let mut index = host.ports[pi].checkpoints[0][0];
            forged[index] ^= 1;
            let mut state = forged[index..index + 25].try_into().unwrap();
            let start = if pi == 0 { 6 } else { 18 };
            for block in RC[start..].chunks_exact(6) {
                for &rc in block {
                    round(&mut state, rc);
                }
                index += 25;
                forged[index..index + 25].copy_from_slice(&state);
            }
            assert_eq!(run_hid(&layout, &forged, &co, Variant::default()).unwrap_err(), "prove: Masks");
            false_table_rejected(&layout, &forged, &co).unwrap();
        }
        host.ports[0].checkpoints.pop();
        assert_eq!(KeccakInPlaceCo::quarter(&layout, vec![host]), Err(KeccakInPlaceError::Segment));
    }

    #[test]
    fn checkpointed_shares_midpoints_and_pads_only_unused_halves() {
        use crate::hidden::harness::{Variant, false_table_rejected, run as run_hid, run_changed};

        let (layout, words, mut host) = mixed_host();
        let co = KeccakInPlaceCo::checkpointed(&layout, vec![host.clone()]).unwrap();
        assert_eq!(co.hidden_shape(&layout).products, 12);
        // The public program includes which ports use both halves and exactly
        // which words carry the midpoint. Replaying under another layout must fail.
        let table = Bits { layout: &layout, words: &words };
        let transcript = || BinTranscript::new(b"checkpoint");
        let (plain, claims) = co.prove(&table, &mut XofRng::from_seed([8; 32]), &mut transcript()).unwrap();
        assert_eq!(co.verify(&layout, &plain, &mut transcript()).unwrap(), claims);
        assert_eq!(co.collect_deferred_advice(&layout, &plain, &mut transcript()).unwrap().0, claims);
        let mut other = host.clone();
        other.ports[0].midpoint.as_mut().unwrap().swap(0, 1);
        let changed = KeccakInPlaceCo::checkpointed(&layout, vec![other]).unwrap();
        assert!(changed.verify(&layout, &plain, &mut transcript()).is_err());
        let proof = run_hid(&layout, &words, &co, Variant::default()).unwrap();
        assert_eq!(proof.inner().vals.len(), 4);
        assert_eq!(proof.inner().batches.len(), 4);
        assert_eq!(KeccakInPlaceProof::from_bytes(&proof.inner().to_bytes()).as_ref(), Some(proof.inner()));

        // The forged high half alone is now valid. The low output must
        // nevertheless be tied to exactly these same midpoint words.
        let mut forged = words.clone();
        forged[25] ^= 1;
        let mut a: State = forged[25..50].try_into().unwrap();
        keccak_p(&mut a, 12);
        forged[50..75].copy_from_slice(&a);
        assert_eq!(run_hid(&layout, &forged, &co, Variant::default()).unwrap_err(), "prove: Masks");
        false_table_rejected(&layout, &forged, &co).unwrap();

        // TurboSHAKE must read its own input, not the low zero pad.
        let mut changed = words.clone();
        changed[75] ^= 1;
        assert_eq!(run_hid(&layout, &changed, &co, Variant::default()).unwrap_err(), "prove: Masks");
        assert!(run_changed(&layout, &words, &co, Variant::default(), &|pf| {
            pf.tamper_for_test(|inner, _, _, _| inner.vals[2].clear());
        }).is_err());

        host.ports[0].midpoint.as_mut().unwrap()[0] = 256;
        assert_eq!(KeccakInPlaceCo::checkpointed(&layout, vec![host]), Err(KeccakInPlaceError::Segment));
    }
}
