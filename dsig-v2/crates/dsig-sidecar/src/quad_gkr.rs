//! Zero-Knowledge Layered Quad-GKR over `Scalar` (`Fp256` for `Everyday80`, `Fp256Ext2`
//! for `Standard128`), with Libra univariate-separable sumcheck masks and randomized internal layer
//! extensions committed directly inside the single `CircleBaseFold` vector `V_D`.
//!
//! Each layer `j` defines `V_j[g] = sum_{(g, u, v, c) in entries} c * V_{j+1}[u] * V_{j+1}[v]`.
//! Layer `0` is the output layer whose entries must all vanish (`V_0 == 0`). Layer `D` is the
//! committed input layer `V_D` (`2^log_deg` `Fp256` entries), whose low `PAD_SLOTS` entries
//! are uniform MDS pads, slot `ONE_WIRE` is pinned to `1`, followed by witness entries and
//! finally the GKR mask entries checked via linear weights in the single `CircleBaseFold` opening.

use core::mem::MaybeUninit;

use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::Transcript;

use crate::basefold::PAD_SLOTS;
use crate::domain::{PAR_MIN_PAIRS, eq_table, eq_table_scaled, fill_chunks, fold_scalar_in_place, fold_scalar_swap, pair_sums};
use crate::field::{PrimeField, Scalar};
use crate::accel::{DeviceGkr, GkrJob, GkrWiring, SidecarAccelerator};
use crate::linear_form::{LinearForm, push_slot_weight};
use crate::slices;

/// Input-layer index holding the pinned constant `1` (just above the MDS pad slots).
pub const ONE_WIRE: usize = PAD_SLOTS;

/// One sparse quadratic term `V_out[out] += coeff * V_in[left] * V_in[right]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuadEntry<B: PrimeField> {
    pub out: u32,
    pub left: u32,
    pub right: u32,
    pub coeff: B,
}

/// One layer of a layered quadratic circuit (`V_out` of size `2^log_out`, `V_in` of size `2^log_in`).
#[derive(Clone, Debug)]
pub struct QuadLayer<B: PrimeField> {
    pub log_out: usize,
    pub log_in: usize,
    pub entries: Vec<QuadEntry<B>>,
}

impl<B: PrimeField> QuadLayer<B> {
    #[inline]
    pub fn out_len(&self) -> usize {
        1usize << self.log_out
    }

    #[inline]
    pub fn in_len(&self) -> usize {
        1usize << self.log_in
    }

    /// Evaluate `V_out` from `V_in` over the base field.
    pub fn eval_base(&self, v_in: &[B]) -> Vec<B> {
        debug_assert_eq!(v_in.len(), self.in_len());
        let mut out = vec![B::ZERO; self.out_len()];
        for e in &self.entries {
            let prod = v_in[e.left as usize] * v_in[e.right as usize];
            if e.coeff == B::ONE {
                out[e.out as usize] += prod;
            } else if e.coeff == B::NEG_ONE {
                out[e.out as usize] -= prod;
            } else {
                out[e.out as usize] += e.coeff * prod;
            }
        }
        out
    }
}

/// Internal abstraction allowing precompiled static/parametric circuits to drive Quad-GKR
/// without materializing `Vec<QuadEntry>` on every prove/verify.
pub(crate) trait QuadLayerOps<B: PrimeField>: Sync {
    fn log_out(&self) -> usize;
    fn log_in(&self) -> usize;
    /// Copies of one wiring the layer runs, copy `c` on block `c` of its output and input; the
    /// layer has no entries in the blocks past them, and its input's blocks there are all equal.
    fn copies(&self) -> usize {
        1
    }
    /// Bits of the block index.
    fn log_copies(&self) -> usize {
        0
    }
    /// A bound on the wires of one input block that are read or not zero.
    fn wires_in(&self) -> usize {
        1usize << (self.log_in() - self.log_copies())
    }
    /// One copy's `A[u] += Σ w_g[g] c V[v]` over its entries `(g, u, v, c)`, on its blocks.
    fn phase1_block<S: Scalar<Base = B>>(&self, w_g: &[S], v_next_base: &[B], a_tbl: &mut [S]);
    /// One copy's `H[v] += Σ w_g[g] c eq_u[u]`.
    fn phase2_block<S: Scalar<Base = B>>(&self, w_g: &[S], eq_u: &[S], h_tbl: &mut [S]);
    /// The wiring's multilinear extension `Σ c (alpha eq(p, g) + beta eq(q, g)) eq(u, l) eq(v, r)`
    /// at the verifier's points (`q` absent at the output layer).
    fn eval_wiring<S: Scalar<Base = B>>(&self, pt: &WiringPoint<'_, S>) -> S;
    /// `V_out` from `V_in` over the base field.
    fn eval_layer(&self, v_in: &[B]) -> Vec<B>;
    /// The wiring as a device reads it ([`crate::accel::GkrWiring`]).
    fn device_wiring(&self) -> Result<OwnedWiring, GkrError> {
        Err(GkrError::Accelerator("this layer form has no device wiring".into()))
    }
}

/// One layer's wiring arrays as a device reads them ([`GkrWiring`]): fixed by its template, so
/// made once and shared by every proof.
pub(crate) struct StaticWiring {
    pub p1_start: Vec<u32>,
    pub p1_groups: Vec<u32>,
    pub p1_terms: Vec<u32>,
    pub p2_start: Vec<u32>,
    pub p2_groups: Vec<u32>,
    pub p2_terms: Vec<u32>,
    pub fw_start: Vec<u32>,
    pub fw_groups: Vec<u32>,
    pub fw_terms: Vec<u32>,
    pub coeffs: Vec<u64>,
}

/// One layer's [`GkrWiring`]: its template's arrays, the copies it runs and the proof's `z`
/// powers.
pub(crate) struct OwnedWiring {
    pub copies: usize,
    pub log_copies: usize,
    pub log_out: usize,
    pub log_in: usize,
    pub o1: u32,
    pub o2: u32,
    pub wiring: std::sync::Arc<StaticWiring>,
    pub z1: Vec<u64>,
    pub z2: Vec<u64>,
}

impl OwnedWiring {
    pub(crate) fn view(&self) -> GkrWiring<'_> {
        let w = &*self.wiring;
        GkrWiring {
            log_out: self.log_out,
            log_in: self.log_in,
            o1: self.o1,
            o2: self.o2,
            p1_start: &w.p1_start,
            p1_groups: &w.p1_groups,
            p1_terms: &w.p1_terms,
            p2_start: &w.p2_start,
            p2_groups: &w.p2_groups,
            p2_terms: &w.p2_terms,
            fw_start: &w.fw_start,
            fw_groups: &w.fw_groups,
            fw_terms: &w.fw_terms,
            coeffs: &w.coeffs,
            z1: &self.z1,
            z2: &self.z2,
        }
    }

    /// The compressed form of `(key, src, term)` tuples over `2^key_bits` keys: per key its
    /// groups `(src, term start, term count)`, the terms' words in order (see [`GkrWiring`]).
    pub(crate) fn compress<const W: usize>(mut tuples: Vec<(u32, u32, [u32; W])>, key_bits: usize) -> (Vec<u32>, Vec<u32>, Vec<u32>) {
        tuples.sort_unstable();
        let mut start = Vec::with_capacity((1usize << key_bits) + 1);
        let mut groups = Vec::new();
        let mut terms = Vec::with_capacity(W * tuples.len());
        let mut i = 0;
        for key in 0..1u32 << key_bits {
            start.push((groups.len() / 3) as u32);
            while i < tuples.len() && tuples[i].0 == key {
                let src = tuples[i].1;
                let t0 = terms.len() / W;
                while i < tuples.len() && tuples[i].0 == key && tuples[i].1 == src {
                    terms.extend(tuples[i].2);
                    i += 1;
                }
                groups.extend([src, t0 as u32, (terms.len() / W - t0) as u32]);
            }
        }
        start.push((groups.len() / 3) as u32);
        debug_assert_eq!(i, tuples.len(), "a key beyond the layer");
        (start, groups, terms)
    }
}

/// The tables one layer's two sumcheck phases run over: `f` (`A_j`, then `H_j`) and `v`
/// (`V_{j+1}`), on the host or on the attached device; the sums and folds are the same field
/// values either way.
pub(crate) trait LayerTables<S: Scalar> {
    /// Layer `j`'s output weights `alpha eq(p, ·) + beta eq(q, ·)`.
    fn weights(&mut self, j: usize, p: &[S], alpha: S, q: Option<(&[S], S)>) -> Result<(), GkrError>;
    /// `f = A_j[u] = Σ_{(g, u, v, c)} W[g] c V_{j+1}[v]`, `v = V_{j+1}`.
    fn phase1(&mut self, j: usize) -> Result<(), GkrError>;
    /// `f = H_j[v] = Σ_{(g, u, v, c)} W[g] c eq(u*, u)`, `v = V_{j+1}`.
    fn phase2(&mut self, j: usize, u_star: &[S]) -> Result<(), GkrError>;
    /// `(Σ f0 v0, Σ f1 v1, Σ (2 f1 - f0)(2 v1 - v0))` over the tables' pairs.
    fn sums(&mut self) -> Result<[S; 3], GkrError>;
    /// Fold both tables by `r`.
    fn fold(&mut self, r: S) -> Result<(), GkrError>;
    /// `(f0, f1, v0, v1)` of tables of two entries.
    fn pair(&mut self) -> Result<[S; 4], GkrError>;
}

/// Slot rounds after which a phase's tables, kept to the wires a layer has, are spread to
/// power-of-two blocks: the wire count is rounded up to a multiple of `2^COMPACT`.
const COMPACT: usize = 5;

/// `eq` at an output or input point as `slots ⊗ copies`: the table over the bits of one copy's
/// block, and the one over the copy bits, which carries the scale.
struct EqPoint<S> {
    slots: Vec<S>,
    copies: Vec<S>,
}

impl<S: Scalar> EqPoint<S> {
    fn new(point: &[S], block_bits: usize, scale: S) -> Self {
        Self { slots: eq_table(&point[..block_bits]), copies: eq_table_scaled(&point[block_bits..], scale) }
    }

    /// The weight that is zero everywhere.
    fn zero(bits: usize, block_bits: usize) -> Self {
        Self { slots: vec![S::ZERO; 1 << block_bits], copies: vec![S::ZERO; 1 << (bits - block_bits)] }
    }
}

/// Where a phase's rounds stand.
enum Stage<S> {
    /// The tables of every copy, `width` entries a copy, `round` rounds done.
    PerCopy { round: usize, width: usize },
    /// Phase 2's slot rounds on one copy's block. The copies share their wiring, so
    /// `H[c, v] = s0[c] H0[v] + s1[c] H1[v]` with `H0`, `H1` one copy's tables at the two output
    /// points' slot parts and `u*`'s, and `s` the points' copy factors times `u*`'s; then
    /// `Σ_c H[c, v] V[c, v] = Σ_i Hi[v] Mi[v]` with `Mi[v] = Σ_c si[c] V[c, v]`, and the rounds that
    /// bind slot bits need only `Hi`, `Mi`. `r` is the challenges so far.
    Shared { h: [Vec<S>; 2], m: [Vec<S>; 2], s: Vec<[S; 2]>, r: Vec<S> },
    /// One entry a copy, all `2^log_copies` of them.
    Copies,
}

/// [`LayerTables`] in host memory.
///
/// A layer of `n` copies in `2^log_copies` blocks has no wiring in the blocks from `n` on, so `f` is
/// zero there and only the copies' blocks enter the slot rounds; `v` past them is one block repeated
/// (the input's padding block, zero at every other layer), whose fold is carried once. Within a
/// block only the wires the layer has are kept.
struct HostTables<'a, S: Scalar, L> {
    layers: &'a [L],
    vals: &'a [Vec<S::Base>],
    /// The output weights `eq(p, ·)` scaled by `alpha` and `eq(q, ·)` by `beta`.
    w: [EqPoint<S>; 2],
    f: Vec<S>,
    v: Vec<S>,
    /// The buffers the folds alternate with `f` and `v` ([`fold_scalar_swap`]), reused by the
    /// next phase's tables: the rounds of a proof touch no fresh pages after its first layers.
    f_spare: Vec<S>,
    v_spare: Vec<S>,
    j: usize,
    stage: Stage<S>,
}

impl<'a, S: Scalar, L: QuadLayerOps<S::Base>> HostTables<'a, S, L> {
    fn new(layers: &'a [L], vals: &'a [Vec<S::Base>]) -> Self {
        let most = layers.iter().map(|l| l.copies() * Self::width(l)).max().unwrap_or(0);
        let room = |n: usize| {
            let v: Vec<S> = Vec::with_capacity(n);
            par::advise_huge(v.as_ptr().cast_mut(), n);
            v
        };
        let blocks = most + layers.iter().map(Self::width).max().unwrap_or(0);
        Self {
            layers,
            vals,
            w: [EqPoint::zero(0, 0), EqPoint::zero(0, 0)],
            f: room(most),
            v: room(blocks.div_ceil(2)),
            f_spare: room(most.div_ceil(2)),
            v_spare: room(blocks.div_ceil(4)),
            j: 0,
            stage: Stage::Copies,
        }
    }

    /// Bits of one copy's input block.
    fn block_bits(layer: &L) -> usize {
        layer.log_in() - layer.log_copies()
    }

    /// Entries kept of one copy's input block.
    fn width(layer: &L) -> usize {
        layer.wires_in().next_multiple_of(1 << COMPACT.min(Self::block_bits(layer)))
    }

    /// The input values of block `c` of layer `j`, its first `width` entries; `None` past the
    /// blocks the layer's values hold, which are zero.
    fn block(&self, c: usize, width: usize) -> Option<&'a [S::Base]> {
        let b = Self::block_bits(&self.layers[self.j]);
        self.vals[self.j + 1].get(c << b..(c << b) + width)
    }

    /// Swap each table with its spare when the spare is the larger.
    fn larger_first(&mut self) {
        if self.f.capacity() < self.f_spare.capacity() {
            core::mem::swap(&mut self.f, &mut self.f_spare);
        }
        if self.v.capacity() < self.v_spare.capacity() {
            core::mem::swap(&mut self.v, &mut self.v_spare);
        }
    }

    /// Start the rounds over every copy's block: `f` by `block(w_g, c, f)` for each copy `c`, with
    /// `w_g` the output weights on `c`'s block.
    fn per_copy(&mut self, j: usize, block: impl Fn(&[S], usize, &mut [S]) + Sync) {
        self.j = j;
        self.larger_first();
        let layer = &self.layers[j];
        let (width, w) = (Self::width(layer), &self.w);
        // SAFETY: every block is zeroed whole before `block` adds to it.
        unsafe {
            fill_chunks(&mut self.f, layer.copies() * width, width, width, |off, part| {
                let mut w_g: Vec<S> = Vec::with_capacity(w[0].slots.len());
                for (i, blk) in part.chunks_exact_mut(width).enumerate() {
                    let c = off / width + i;
                    w_g.clear();
                    slices::lin2(&w[0].slots, w[0].copies[c], &w[1].slots, w[1].copies[c], &mut w_g.spare_capacity_mut()[..w[0].slots.len()]);
                    // SAFETY: `lin2` wrote every entry.
                    w_g.set_len(w[0].slots.len());
                    for x in blk.iter_mut() {
                        x.write(S::ZERO);
                    }
                    block(&w_g, c, &mut *(blk as *mut [MaybeUninit<S>] as *mut [S]));
                }
            });
        }
        self.v.clear();
        self.stage = Stage::PerCopy { round: 0, width };
        if Self::block_bits(layer) == 0 || layer.log_in() == 1 {
            // No slot round folds the values into scalars, or the only round reads them as such.
            let (blocks, this) = (self.blocks(), &*self);
            let v: Vec<S> = (0..blocks)
                .flat_map(|c| (0..width).map(move |i| this.block(c, width).map_or(S::ZERO, |b| S::from_base(b[i]))))
                .collect();
            self.v = v;
            self.advance();
        }
    }

    /// The copies, and the block that repeats past them if one does.
    fn blocks(&self) -> usize {
        let layer = &self.layers[self.j];
        layer.copies() + usize::from(layer.copies() < 1 << layer.log_copies())
    }

    /// Spread the tables to power-of-two blocks once the compact rounds are done, and to one entry
    /// for each of the `2^log_copies` blocks once the slot rounds are.
    fn advance(&mut self) {
        let layer = &self.layers[self.j];
        let b = Self::block_bits(layer);
        let Stage::PerCopy { round, width } = &mut self.stage else { return };
        if *round == COMPACT.min(b) {
            let full = 1usize << (b - *round);
            if *width < full {
                let spread = |t: &Vec<S>, w: usize| {
                    let mut out = vec![S::ZERO; t.len() / w * full];
                    for (dst, src) in out.chunks_exact_mut(full).zip(t.chunks_exact(w)) {
                        dst[..w].copy_from_slice(src);
                    }
                    out
                };
                self.f = spread(&self.f, *width);
                self.v = spread(&self.v, *width);
                *width = full;
            }
        }
        if *round == b {
            let n = 1usize << layer.log_copies();
            let tail = self.v.get(layer.copies()).copied().unwrap_or(S::ZERO);
            self.f.resize(n, S::ZERO);
            self.v.resize(n, tail);
            self.stage = Stage::Copies;
        }
    }
}

impl<S: Scalar, L: QuadLayerOps<S::Base>> LayerTables<S> for HostTables<'_, S, L> {
    fn weights(&mut self, j: usize, p: &[S], alpha: S, q: Option<(&[S], S)>) -> Result<(), GkrError> {
        let a = self.layers[j].log_out() - self.layers[j].log_copies();
        self.w = [EqPoint::new(p, a, alpha), q.map_or_else(|| EqPoint::zero(p.len(), a), |(q, beta)| EqPoint::new(q, a, beta))];
        Ok(())
    }

    fn phase1(&mut self, j: usize) -> Result<(), GkrError> {
        let (layer, vals) = (&self.layers[j], &self.vals[j + 1]);
        let b = Self::block_bits(layer);
        self.per_copy(j, |w_g, c, blk| layer.phase1_block(w_g, &vals[c << b..(c + 1) << b], blk));
        Ok(())
    }

    fn phase2(&mut self, j: usize, u_star: &[S]) -> Result<(), GkrError> {
        let layer = &self.layers[j];
        let b = Self::block_bits(layer);
        if layer.log_copies() == 0 {
            let eq_u = eq_table(u_star);
            self.per_copy(j, |w_g, _, blk| layer.phase2_block(w_g, &eq_u, blk));
            return Ok(());
        }
        self.j = j;
        let (u, width, n) = (EqPoint::new(u_star, b, S::ONE), Self::width(layer), layer.copies());
        let table = |w: &EqPoint<S>| {
            let mut h = vec![S::ZERO; 1 << b];
            layer.phase2_block(&w.slots, &u.slots, &mut h);
            h
        };
        let (h0, h1) = par::join(|| table(&self.w[0]), || table(&self.w[1]));
        let s: Vec<[S; 2]> = (0..n).map(|c| [self.w[0].copies[c] * u.copies[c], self.w[1].copies[c] * u.copies[c]]).collect();
        // `Mi[v] = Σ_c si[c] V[c, v]`, groups of copies summed by the pool.
        const GROUP: usize = 32;
        let vals = &self.vals[j + 1];
        let sums = par::fold_range(
            n.div_ceil(GROUP),
            1,
            Vec::new,
            |mut acc: Vec<[S; 2]>, g| {
                acc.resize(width, [S::ZERO; 2]);
                slices::combine(&vals[(g * GROUP) << b..], 1 << b, &s[g * GROUP..n.min((g + 1) * GROUP)], &mut acc);
                acc
            },
            |mut x, y| {
                for (a, b) in x.iter_mut().zip(y) {
                    *a = [a[0] + b[0], a[1] + b[1]];
                }
                x
            },
        );
        let m = [0, 1].map(|i| {
            let mut m: Vec<S> = sums.iter().map(|x| x[i]).collect();
            m.resize(1 << b, S::ZERO);
            m
        });
        self.stage = Stage::Shared { h: [h0, h1], m, s, r: Vec::with_capacity(b) };
        Ok(())
    }

    fn sums(&mut self) -> Result<[S; 3], GkrError> {
        Ok(match &self.stage {
            Stage::PerCopy { round: 0, width } if self.v.is_empty() => {
                // The values are still in the base field.
                let width = *width;
                par::fold_range(
                    self.f.len() / width,
                    PAR_MIN_PAIRS.div_ceil(width),
                    || [S::ZERO; 3],
                    |acc, c| match self.block(c, width) {
                        Some(v) => slices::add3(acc, slices::sums_base(&self.f[c * width..(c + 1) * width], v)),
                        None => acc,
                    },
                    slices::add3,
                )
            }
            // `f` is zero past the copies.
            Stage::PerCopy { .. } | Stage::Copies => pair_sums(&self.f, &self.v[..self.f.len()]),
            Stage::Shared { h, m, .. } => slices::add3(pair_sums(&h[0], &m[0]), pair_sums(&h[1], &m[1])),
        })
    }

    fn fold(&mut self, r: S) -> Result<(), GkrError> {
        let blocks = self.blocks();
        let b = Self::block_bits(&self.layers[self.j]);
        match &mut self.stage {
            Stage::PerCopy { round, width } => {
                let w = *width;
                *round += 1;
                *width /= 2;
                let base = *round == 1 && self.v.is_empty();
                fold_scalar_swap(&mut self.f, r, &mut self.f_spare);
                if base {
                    let mut v = core::mem::take(&mut self.v);
                    let this = &*self;
                    // SAFETY: each block of `w / 2` entries is written whole.
                    unsafe {
                        fill_chunks(&mut v, blocks * (w / 2), w / 2, PAR_MIN_PAIRS, |off, part| {
                            for (i, part) in part.chunks_exact_mut(w / 2).enumerate() {
                                match this.block(off / (w / 2) + i, w) {
                                    Some(v) => slices::fold_base(v, r, part),
                                    None => part.iter_mut().for_each(|x| {
                                        x.write(S::ZERO);
                                    }),
                                }
                            }
                        });
                    }
                    self.v = v;
                } else {
                    fold_scalar_swap(&mut self.v, r, &mut self.v_spare);
                }
                self.advance();
            }
            Stage::Shared { h, m, s, r: rs } => {
                for t in h.iter_mut().chain(m) {
                    slices::fold_in_place(t, r);
                }
                rs.push(r);
                if rs.len() == b {
                    // The slot bits are bound: `H` and `V` at `v*`'s slot part, one entry a copy.
                    let (h, eq_v, s) = ([h[0][0], h[1][0]], eq_table(rs), core::mem::take(s));
                    let width = Self::width(&self.layers[self.j]);
                    let this = &*self;
                    let v = par::map_range(blocks, 8, |c| this.block(c, width).map_or(S::ZERO, |v| slices::dot_base(&eq_v[..width], v)));
                    self.f.clear();
                    self.f.extend(s.iter().map(|s| s[0] * h[0] + s[1] * h[1]));
                    self.v.clear();
                    self.v.extend(v);
                    self.stage = Stage::PerCopy { round: b, width: 1 };
                    self.advance();
                }
            }
            Stage::Copies => {
                fold_scalar_swap(&mut self.f, r, &mut self.f_spare);
                fold_scalar_swap(&mut self.v, r, &mut self.v_spare);
            }
        }
        Ok(())
    }

    fn pair(&mut self) -> Result<[S; 4], GkrError> {
        match (&self.f[..], &self.v[..], &self.stage) {
            (&[f0, f1], &[v0, v1], Stage::PerCopy { .. } | Stage::Copies) => Ok([f0, f1, v0, v1]),
            _ => Err(GkrError::Shape),
        }
    }
}

/// Tables of at most this many entries finish their phase on the host: one download replaces
/// a device job a round, each a round trip that costs more than the host's sums and folds.
const DEVICE_TAIL: usize = 1 << 12;

/// [`LayerTables`] on the attached device ([`crate::accel::DeviceGkr`]); scalars that are the base
/// field (`S::BASE_SLOTS == 1`). A phase's tables move to the host once they hold at most
/// [`DEVICE_TAIL`] entries.
struct DeviceTables<S: Scalar> {
    dev: Box<dyn DeviceGkr>,
    /// `V_0`, which the device computed from the input.
    outputs: Vec<S::Base>,
    /// The sums of the tables a fold produced, returned by the next [`LayerTables::sums`].
    pending: Option<[S; 3]>,
    /// Each layer's input size, `log_in + log_copies`.
    log_ins: Vec<usize>,
    /// Entries in each of the current tables.
    len: usize,
    /// The current `f` and `v`, once downloaded.
    host: Option<(Vec<S>, Vec<S>)>,
}

fn device_error(e: String) -> GkrError {
    GkrError::Accelerator(e)
}

impl<S: Scalar> DeviceTables<S> {
    /// A device session whose layers' values the device computes from the input `v_in`.
    fn new<L: QuadLayerOps<S::Base>>(accel: &dyn SidecarAccelerator, layers: &[L], v_in: &[S::Base]) -> Result<Self, GkrError> {
        let field = <S::Base as PrimeField>::device_field()
            .filter(|_| S::BASE_SLOTS == 1)
            .ok_or_else(|| GkrError::Accelerator("no device GKR for this scalar field".into()))?;
        let wiring: Vec<OwnedWiring> = layers.iter().map(|l| l.device_wiring()).collect::<Result<_, _>>()?;
        let (copies, log_copies) = wiring.first().map_or((1, 0), |w| (w.copies, w.log_copies));
        if std::env::var_os("SIDECAR_TRACE").is_some() {
            // Each wiring form's keys, groups and terms, and its largest key's groups and terms.
            let shape = |start: &[u32], groups: &[u32]| {
                let (mut max_g, mut max_t) = (0u32, 0u32);
                for k in 0..start.len() - 1 {
                    let (g0, g1) = (start[k] as usize, start[k + 1] as usize);
                    max_g = max_g.max((g1 - g0) as u32);
                    max_t = max_t.max((g0..g1).map(|g| groups[3 * g + 2]).sum());
                }
                format!("{} keys {} groups {} terms max {}/{}", start.len() - 1, groups.len() / 3, groups.chunks(3).map(|g| g[2]).sum::<u32>(), max_g, max_t)
            };
            for (j, w) in wiring.iter().enumerate() {
                eprintln!(
                    "gkr layer {j}: log_out {} log_in {}; phase 1 {}; phase 2 {}; forward {}",
                    w.log_out,
                    w.log_in,
                    shape(&w.wiring.p1_start, &w.wiring.p1_groups),
                    shape(&w.wiring.p2_start, &w.wiring.p2_groups),
                    shape(&w.wiring.fw_start, &w.wiring.fw_groups)
                );
            }
        }
        let input = <S::Base as PrimeField>::device_words(v_in).ok_or_else(|| GkrError::Accelerator("layer values without device words".into()))?;
        let job = GkrJob { field, copies, log_copies, layers: wiring.iter().map(OwnedWiring::view).collect(), input };
        let mut dev = accel.gkr(&job).map_err(device_error)?;
        let outputs = <S::Base as PrimeField>::from_device_words(&dev.outputs().map_err(device_error)?)
            .ok_or_else(|| GkrError::Accelerator("the device returned an element not below the modulus".into()))?;
        let log_ins = wiring.iter().map(|w| w.log_in + w.log_copies).collect();
        Ok(Self { dev, outputs, pending: None, log_ins, len: 0, host: None })
    }

    /// A new phase's tables of layer `j`, on the device.
    fn start(&mut self, j: usize) -> Result<(), GkrError> {
        self.pending = None;
        self.host = None;
        self.len = 1usize << *self.log_ins.get(j).ok_or(GkrError::Shape)?;
        Ok(())
    }

    /// The tables on the host, downloaded if they are still on the device.
    fn host_tables(&mut self) -> Result<&mut (Vec<S>, Vec<S>), GkrError> {
        if self.host.is_none() {
            let (f, v) = self.dev.tables().map_err(device_error)?;
            let (f, v) = (Self::scalars(&f)?, Self::scalars(&v)?);
            if f.len() != self.len || v.len() != self.len {
                return Err(GkrError::Accelerator("the device returned tables of another length".into()));
            }
            self.host = Some((f, v));
        }
        Ok(self.host.as_mut().expect("set above"))
    }

    fn words(vals: &[S]) -> Vec<u64> {
        let base: Vec<S::Base> = vals.iter().map(|v| {
            let mut b = [<S::Base as PrimeField>::ZERO];
            v.write_base_slots(&mut b);
            b[0]
        }).collect();
        <S::Base as PrimeField>::device_words(&base).expect("checked at creation").to_vec()
    }

    fn scalars(words: &[u64]) -> Result<Vec<S>, GkrError> {
        let base = <S::Base as PrimeField>::from_device_words(words)
            .ok_or_else(|| GkrError::Accelerator("the device returned an element not below the modulus".into()))?;
        Ok(base.iter().map(|b| S::from_base_slots(std::slice::from_ref(b))).collect())
    }

    /// `eq(point, ·)` (times `scale`) as one `lo ⊗ hi` term.
    fn eq_term(point: &[S], scale: S) -> (usize, Vec<u64>, Vec<u64>) {
        let lo_bits = point.len() / 2;
        (lo_bits, Self::words(&eq_table_scaled(&point[..lo_bits], scale)), Self::words(&eq_table(&point[lo_bits..])))
    }

    fn three(words: Vec<u64>) -> Result<[S; 3], GkrError> {
        let s = Self::scalars(&words)?;
        s.try_into().map_err(|_| GkrError::Accelerator("the device returned other than three sums".into()))
    }
}

impl<S: Scalar> LayerTables<S> for DeviceTables<S> {
    fn weights(&mut self, j: usize, p: &[S], alpha: S, q: Option<(&[S], S)>) -> Result<(), GkrError> {
        let (lo_bits, lo, hi) = Self::eq_term(p, alpha);
        let second = q.map(|(q, beta)| Self::eq_term(q, beta));
        let mut terms: Vec<(&[u64], &[u64])> = vec![(&lo, &hi)];
        if let Some((bits, lo2, hi2)) = &second {
            if *bits != lo_bits {
                return Err(GkrError::Shape);
            }
            terms.push((lo2, hi2));
        }
        self.dev.weights(j, lo_bits, &terms).map_err(device_error)
    }

    fn phase1(&mut self, j: usize) -> Result<(), GkrError> {
        self.start(j)?;
        self.dev.phase1(j).map_err(device_error)
    }

    fn phase2(&mut self, j: usize, u_star: &[S]) -> Result<(), GkrError> {
        self.start(j)?;
        let (lo_bits, lo, hi) = Self::eq_term(u_star, S::ONE);
        self.dev.phase2(j, lo_bits, &[(&lo, &hi)]).map_err(device_error)
    }

    fn sums(&mut self) -> Result<[S; 3], GkrError> {
        if let Some(s) = self.pending.take() {
            return Ok(s);
        }
        if self.host.is_some() || self.len <= DEVICE_TAIL {
            let (f, v) = self.host_tables()?;
            return Ok(pair_sums(f, v));
        }
        Self::three(self.dev.sums().map_err(device_error)?)
    }

    fn fold(&mut self, r: S) -> Result<(), GkrError> {
        self.pending = None;
        if self.host.is_some() || self.len <= DEVICE_TAIL {
            let (f, v) = self.host_tables()?;
            fold_scalar_in_place(f, r);
            fold_scalar_in_place(v, r);
        } else {
            let next = self.dev.fold_sums(&Self::words(&[r])).map_err(device_error)?;
            self.pending = if next.is_empty() { None } else { Some(Self::three(next)?) };
        }
        self.len /= 2;
        Ok(())
    }

    fn pair(&mut self) -> Result<[S; 4], GkrError> {
        if self.len != 2 {
            return Err(GkrError::Shape);
        }
        let (f, v) = self.host_tables()?;
        Ok([f[0], f[1], v[0], v[1]])
    }
}

/// The points at which a verifier evaluates one layer's wiring.
pub(crate) struct WiringPoint<'a, S: Scalar> {
    pub p: &'a [S],
    pub alpha: S,
    pub q: Option<&'a [S]>,
    pub beta: S,
    pub u: &'a [S],
    pub v: &'a [S],
}

impl<S: Scalar> WiringPoint<'_, S> {
    /// `alpha eq(p, ·) + beta eq(q, ·)` on the low `bits` output bits, each point's high part
    /// scaled by `factor(high part)`.
    pub(crate) fn output_table(&self, bits: usize, factor: impl Fn(&[S]) -> S) -> Vec<S> {
        let mut w = eq_table_scaled(&self.p[..bits], self.alpha * factor(&self.p[bits..]));
        if let Some(q) = self.q {
            for (dst, e) in w.iter_mut().zip(eq_table_scaled(&q[..bits], self.beta * factor(&q[bits..]))) {
                *dst += e;
            }
        }
        w
    }
}

impl<B: PrimeField> QuadLayerOps<B> for QuadLayer<B> {
    #[inline]
    fn log_out(&self) -> usize {
        self.log_out
    }
    #[inline]
    fn log_in(&self) -> usize {
        self.log_in
    }

    fn phase1_block<S: Scalar<Base = B>>(&self, w_g: &[S], v_next_base: &[B], a_tbl: &mut [S]) {
        let entries = &self.entries;
        let mut i = 0;
        while i < entries.len() {
            let out = entries[i].out;
            let wg = w_g[out as usize];
            while i < entries.len() && entries[i].out == out {
                let left = entries[i].left;
                let mut v_sum = B::ZERO;
                while i < entries.len() && entries[i].out == out && entries[i].left == left {
                    let e = &entries[i];
                    let vr = v_next_base[e.right as usize];
                    if !vr.is_zero() {
                        if e.coeff == B::ONE {
                            v_sum += vr;
                        } else if e.coeff == B::NEG_ONE {
                            v_sum -= vr;
                        } else {
                            v_sum += e.coeff * vr;
                        }
                    }
                    i += 1;
                }
                if !v_sum.is_zero() {
                    if v_sum == B::ONE {
                        a_tbl[left as usize] += wg;
                    } else if v_sum == B::NEG_ONE {
                        a_tbl[left as usize] -= wg;
                    } else {
                        a_tbl[left as usize] += wg.mul_base(v_sum);
                    }
                }
            }
        }
    }

    fn phase2_block<S: Scalar<Base = B>>(&self, w_g: &[S], eq_u: &[S], h_tbl: &mut [S]) {
        let entries = &self.entries;
        let mut i = 0;
        while i < entries.len() {
            let out = entries[i].out;
            let wg = w_g[out as usize];
            while i < entries.len() && entries[i].out == out {
                let left = entries[i].left;
                let w_ol = wg * eq_u[left as usize];
                while i < entries.len() && entries[i].out == out && entries[i].left == left {
                    let e = &entries[i];
                    if e.coeff == B::ONE {
                        h_tbl[e.right as usize] += w_ol;
                    } else if e.coeff == B::NEG_ONE {
                        h_tbl[e.right as usize] -= w_ol;
                    } else {
                        h_tbl[e.right as usize] += w_ol.mul_base(e.coeff);
                    }
                    i += 1;
                }
            }
        }
    }

    fn eval_layer(&self, v_in: &[B]) -> Vec<B> {
        self.eval_base(v_in)
    }

    fn eval_wiring<S: Scalar<Base = B>>(&self, pt: &WiringPoint<'_, S>) -> S {
        let w_g = pt.output_table(self.log_out, |_| S::ONE);
        let eq_u = eq_table(pt.u);
        let eq_v = eq_table(pt.v);
        let entries = &self.entries;
        let mut total = S::wide_zero();
        let mut i = 0;
        while i < entries.len() {
            let out = entries[i].out;
            let mut out_acc = S::wide_zero();
            while i < entries.len() && entries[i].out == out {
                let left = entries[i].left;
                let mut r_acc = S::ZERO;
                while i < entries.len() && entries[i].out == out && entries[i].left == left {
                    let e = &entries[i];
                    let ev = eq_v[e.right as usize];
                    if e.coeff == B::ONE {
                        r_acc += ev;
                    } else if e.coeff == B::NEG_ONE {
                        r_acc -= ev;
                    } else {
                        r_acc += ev.mul_base(e.coeff);
                    }
                    i += 1;
                }
                S::wide_add_prod(&mut out_acc, eq_u[left as usize], r_acc);
            }
            S::wide_add_prod(&mut total, w_g[out as usize], S::wide_reduce(out_acc));
        }
        S::wide_reduce(total)
    }
}

/// A depth-`D` layered quadratic program (`layers[0]` produces the zero-checked output layer `V_0`;
/// `layers[D - 1]` reads the committed input layer `V_D`, with `one_wire` pinned to `1`).
#[derive(Clone, Debug)]
pub struct QuadProgram<B: PrimeField> {
    pub one_wire: usize,
    pub layers: Vec<QuadLayer<B>>,
}

impl<B: PrimeField> QuadProgram<B> {
    pub fn depth(&self) -> usize {
        self.layers.len()
    }

    pub fn log_input(&self) -> usize {
        self.layers.last().expect("non-empty layers").log_in
    }

    /// Evaluate all layers from bottom (`V_D = input`) up to top (`V_0`), returning
    /// `[V_0, V_1, ..., V_D]`.
    pub fn eval_all(&self, input: Vec<B>) -> Vec<Vec<B>> {
        eval_layers(&self.layers, input)
    }

    /// Total number of `S` mask scalars required across all layers.
    pub fn mask_scalar_count(&self) -> usize {
        let d = self.layers.len();
        let mut total = 0usize;
        for (j, layer) in self.layers.iter().enumerate() {
            let has_rand = j + 1 < d;
            if has_rand {
                total += 2;
            }
            let per_phase = 1 + 2 * layer.log_in + usize::from(has_rand);
            total += 2 * per_phase;
        }
        total
    }
}

/// Layout of all GKR mask scalars inside the committed input vector `V_D` (starting at `base_slot`).
#[derive(Clone, Debug)]
pub struct MaskLayout {
    pub base_slot: usize,
    pub total_base_slots: usize,
    /// Per layer `j`: `(rand_ab_slot, phase1_slot, phase2_slot)` in `Fp256` slot indices.
    pub layers: Vec<(Option<usize>, usize, usize)>,
}

impl MaskLayout {
    pub fn compute<S: Scalar>(prog: &QuadProgram<S::Base>, base_slot: usize) -> Self {
        let log_ins: Vec<usize> = prog.layers.iter().map(|l| l.log_in).collect();
        Self::compute_from_log_ins::<S>(&log_ins, base_slot)
    }

    pub(crate) fn compute_from_log_ins<S: Scalar>(log_ins: &[usize], base_slot: usize) -> Self {
        let d = log_ins.len();
        let stride = S::BASE_SLOTS;
        let mut cur = base_slot;
        let mut layers = Vec::with_capacity(d);
        for (j, &log_in) in log_ins.iter().enumerate() {
            let has_rand = j + 1 < d;
            let rand_slot = if has_rand {
                let s = cur;
                cur += 2 * stride;
                Some(s)
            } else {
                None
            };
            let per_phase = 1 + 2 * log_in + usize::from(has_rand);
            let p1 = cur;
            cur += per_phase * stride;
            let p2 = cur;
            cur += per_phase * stride;
            layers.push((rand_slot, p1, p2));
        }
        Self { base_slot, total_base_slots: cur - base_slot, layers }
    }
}

/// One univariate-separable Libra mask `M(x) = m0 + sum_k (c1[k] x_k + c2[k] x_k^2) + c3_last x_{n-1}^3`.
#[derive(Clone, Debug)]
struct LibraMask<S: Scalar> {
    m0: S,
    c1: Vec<S>,
    c2: Vec<S>,
    c3_last: Option<S>,
}

impl<S: Scalar> LibraMask<S> {
    fn sample(n: usize, cubic_last: bool, rng: &mut XofRng) -> Self {
        let m0 = S::sample_rng(rng);
        let c1 = (0..n).map(|_| S::sample_rng(rng)).collect();
        let c2 = (0..n).map(|_| S::sample_rng(rng)).collect();
        let c3_last = cubic_last.then(|| S::sample_rng(rng));
        Self { m0, c1, c2, c3_last }
    }

    fn write_into(&self, base_slot: usize, input: &mut [S::Base]) {
        let stride = S::BASE_SLOTS;
        let mut pos = base_slot;
        self.m0.write_base_slots(&mut input[pos..pos + stride]);
        pos += stride;
        for &v in &self.c1 {
            v.write_base_slots(&mut input[pos..pos + stride]);
            pos += stride;
        }
        for &v in &self.c2 {
            v.write_base_slots(&mut input[pos..pos + stride]);
            pos += stride;
        }
        if let Some(c3) = self.c3_last {
            c3.write_base_slots(&mut input[pos..pos + stride]);
        }
    }

    /// Hypercube sum `sum_{x in {0,1}^n} M(x)`.
    fn hypercube_sum(&self) -> S {
        let n = self.c1.len();
        let pow_n = pow2_scalar::<S>(n);
        let pow_nm1 = pow2_scalar::<S>(n - 1);
        let mut coeff_sum = S::ZERO;
        for (&a, &b) in self.c1.iter().zip(self.c2.iter()) {
            coeff_sum += a + b;
        }
        if let Some(c3) = self.c3_last {
            coeff_sum += c3;
        }
        pow_n * self.m0 + pow_nm1 * coeff_sum
    }

    /// Evaluate `M(point)` directly.
    fn eval(&self, point: &[S]) -> S {
        let n = self.c1.len();
        debug_assert_eq!(point.len(), n);
        let mut acc = self.m0;
        for k in 0..n {
            let x = point[k];
            let x2 = x.square();
            acc += self.c1[k] * x + self.c2[k] * x2;
        }
        if let Some(c3) = self.c3_last {
            let xl = point[n - 1];
            acc += c3 * xl.square() * xl;
        }
        acc
    }

    /// Add linear weights for `scale * (sum_{x in {0,1}^n} M(x))` to `weights`.
    fn add_sum_weights(n: usize, cubic_last: bool, base_slot: usize, scale: S, weights: &mut Vec<(usize, S)>) {
        let stride = S::BASE_SLOTS;
        let pow_n = scale * pow2_scalar::<S>(n);
        let pow_nm1 = scale * pow2_scalar::<S>(n - 1);
        let mut pos = base_slot;
        push_slot_weight(weights, pow_n, pos);
        pos += stride;
        for _ in 0..n {
            push_slot_weight(weights, pow_nm1, pos);
            pos += stride;
        }
        for _ in 0..n {
            push_slot_weight(weights, pow_nm1, pos);
            pos += stride;
        }
        if cubic_last {
            push_slot_weight(weights, pow_nm1, pos);
        }
    }

    /// Add linear weights for `scale * M(point)` to `weights`.
    fn add_eval_weights(
        point: &[S],
        cubic_last: bool,
        base_slot: usize,
        scale: S,
        weights: &mut Vec<(usize, S)>,
    ) {
        let n = point.len();
        let stride = S::BASE_SLOTS;
        let mut pos = base_slot;
        push_slot_weight(weights, scale, pos);
        pos += stride;
        for &x in point {
            push_slot_weight(weights, scale * x, pos);
            pos += stride;
        }
        for &x in point {
            push_slot_weight(weights, scale * x.square(), pos);
            pos += stride;
        }
        if cubic_last {
            let xl = point[n - 1];
            push_slot_weight(weights, scale * xl.square() * xl, pos);
        }
    }
}

#[inline]
fn pow2_scalar<S: Scalar>(exp: usize) -> S {
    let mut acc = <S::Base as PrimeField>::ONE;
    for _ in 0..exp {
        acc = PrimeField::double(acc);
    }
    S::from_base(acc)
}

/// Evaluate degree-2 polynomial given `p(0), p(1), p(2)` at `r`.
#[inline]
fn eval_deg2<S: Scalar>(p0: S, p1: S, p2: S, r: S) -> S {
    let one = S::ONE;
    let two = one + one;
    let inv2 = S::from_base(<S::Base as PrimeField>::INV2);
    p0 * (one - r) * (two - r) * inv2 + p1 * r * (two - r) + p2 * r * (r - one) * inv2
}

/// Evaluate degree-3 polynomial given `p(0), p(1), p(2), p(3)` at `r`.
#[inline]
fn eval_deg3<S: Scalar>(p0: S, p1: S, p2: S, p3: S, r: S) -> S {
    let one = S::ONE;
    let two = one + one;
    let three = two + one;
    let inv2 = S::from_base(<S::Base as PrimeField>::INV2);
    let inv6 = S::from_base(<S::Base as PrimeField>::INV6);
    let rm1 = r - one;
    let rm2 = r - two;
    let rm3 = r - three;
    let l0 = -(rm1 * rm2 * rm3) * inv6;
    let l1 = r * rm2 * rm3 * inv2;
    let l2 = -(r * rm1 * rm3) * inv2;
    let l3 = r * rm1 * rm2 * inv6;
    p0 * l0 + p1 * l1 + p2 * l2 + p3 * l3
}

/// All sampled masks for one proof (written into `V_D` BEFORE `CircleBaseFold::commit`!).
pub struct QuadGkrMasks<S: Scalar> {
    pub layout: MaskLayout,
    rand_ab: Vec<Option<[S; 2]>>,
    phase1: Vec<LibraMask<S>>,
    phase2: Vec<LibraMask<S>>,
}

impl<S: Scalar> QuadGkrMasks<S> {
    /// Sample all masks for `prog` and write their base-field limbs into `input[base_slot..]`.
    pub fn sample_and_write(
        prog: &QuadProgram<S::Base>,
        base_slot: usize,
        input: &mut [S::Base],
        rng: &mut XofRng,
    ) -> Result<Self, GkrError> {
        let log_ins: Vec<usize> = prog.layers.iter().map(|l| l.log_in).collect();
        Self::sample_and_write_log_ins(&log_ins, base_slot, input, rng)
    }

    pub(crate) fn sample_and_write_log_ins(
        log_ins: &[usize],
        base_slot: usize,
        input: &mut [S::Base],
        rng: &mut XofRng,
    ) -> Result<Self, GkrError> {
        let layout = MaskLayout::compute_from_log_ins::<S>(log_ins, base_slot);
        if base_slot + layout.total_base_slots > input.len() {
            return Err(GkrError::MaskBudget);
        }
        let d = log_ins.len();
        let stride = S::BASE_SLOTS;
        let mut rand_ab = Vec::with_capacity(d);
        let mut phase1 = Vec::with_capacity(d);
        let mut phase2 = Vec::with_capacity(d);
        for (j, &log_in) in log_ins.iter().enumerate() {
            let has_rand = j + 1 < d;
            let (r_slot, p1_slot, p2_slot) = layout.layers[j];
            if let Some(rs) = r_slot {
                let a = S::sample_rng(rng);
                let b = S::sample_rng(rng);
                a.write_base_slots(&mut input[rs..rs + stride]);
                b.write_base_slots(&mut input[rs + stride..rs + 2 * stride]);
                rand_ab.push(Some([a, b]));
            } else {
                rand_ab.push(None);
            }
            let m1 = LibraMask::sample(log_in, has_rand, rng);
            let m2 = LibraMask::sample(log_in, has_rand, rng);
            m1.write_into(p1_slot, input);
            m2.write_into(p2_slot, input);
            phase1.push(m1);
            phase2.push(m2);
        }
        Ok(Self { layout, rand_ab, phase1, phase2 })
    }
}

/// Proof for one sumcheck phase (rounds `0..n-1` degree 2 `[p0, p2]`; last round `n-1` either
/// degree 2 or degree 3 `[p0, p2, p3]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PhaseSumcheckProof<S: Scalar> {
    pub deg2_rounds: Vec<[S; 2]>,
    pub last_cubic: Option<S>,
}

/// Proof for one GKR layer transition `j`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuadLayerProof<S: Scalar> {
    pub s1: S,
    pub phase1: PhaseSumcheckProof<S>,
    pub y_u: S,
    pub s2: S,
    pub phase2: PhaseSumcheckProof<S>,
    pub y_v: S,
}

/// Full Zero-Knowledge Quad-GKR proof across all `D` layers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuadGkrProof<S: Scalar> {
    pub layers: Vec<QuadLayerProof<S>>,
}

impl<S: Scalar> QuadGkrProof<S> {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&(self.layers.len() as u16).to_le_bytes());
        for lp in &self.layers {
            lp.s1.append_bytes(&mut out);
            Self::write_phase(&lp.phase1, &mut out);
            lp.y_u.append_bytes(&mut out);
            lp.s2.append_bytes(&mut out);
            Self::write_phase(&lp.phase2, &mut out);
            lp.y_v.append_bytes(&mut out);
        }
        out
    }

    fn write_phase(p: &PhaseSumcheckProof<S>, out: &mut Vec<u8>) {
        out.push(p.deg2_rounds.len() as u8);
        out.push(u8::from(p.last_cubic.is_some()));
        for r in &p.deg2_rounds {
            r[0].append_bytes(out);
            r[1].append_bytes(out);
        }
        if let Some(p3) = p.last_cubic {
            p3.append_bytes(out);
        }
    }

    pub fn read_bytes(input: &mut &[u8], prog: &QuadProgram<S::Base>) -> Option<Self> {
        let log_ins: Vec<usize> = prog.layers.iter().map(|l| l.log_in).collect();
        Self::read_bytes_log_ins(input, &log_ins)
    }

    pub(crate) fn read_bytes_log_ins(input: &mut &[u8], log_ins: &[usize]) -> Option<Self> {
        if input.len() < 2 {
            return None;
        }
        let d = u16::from_le_bytes(input[..2].try_into().ok()?) as usize;
        *input = &input[2..];
        if d != log_ins.len() {
            return None;
        }
        let mut layers = Vec::with_capacity(d);
        for (j, &log_in) in log_ins.iter().enumerate() {
            let has_rand = j + 1 < d;
            let s1 = S::read_bytes(input)?;
            let phase1 = Self::read_phase(input, log_in, has_rand)?;
            let y_u = S::read_bytes(input)?;
            let s2 = S::read_bytes(input)?;
            let phase2 = Self::read_phase(input, log_in, has_rand)?;
            let y_v = S::read_bytes(input)?;
            layers.push(QuadLayerProof { s1, phase1, y_u, s2, phase2, y_v });
        }
        Some(Self { layers })
    }

    fn read_phase(input: &mut &[u8], n: usize, expect_cubic: bool) -> Option<PhaseSumcheckProof<S>> {
        if input.len() < 2 {
            return None;
        }
        let rounds_len = input[0] as usize;
        let has_cubic = input[1] != 0;
        *input = &input[2..];
        if rounds_len != n || has_cubic != expect_cubic {
            return None;
        }
        let mut deg2_rounds = Vec::with_capacity(n);
        for _ in 0..n {
            let p0 = S::read_bytes(input)?;
            let p2 = S::read_bytes(input)?;
            deg2_rounds.push([p0, p2]);
        }
        let last_cubic = if has_cubic { Some(S::read_bytes(input)?) } else { None };
        Some(PhaseSumcheckProof { deg2_rounds, last_cubic })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GkrError {
    MaskBudget,
    NonZeroOutput,
    Shape,
    Sumcheck,
    /// The attached device failed or does not serve this field ([`crate::accel`]).
    Accelerator(String),
}

/// Output of `prove` / `verify`: the single combined linear query `<V_D, form> = claim`
/// to discharge via `CircleBaseFold`.
pub struct FinalLinearClaim<S: Scalar> {
    pub form: LinearForm<S>,
    pub claim: S,
}

/// How the GKR's input layer sits in the committed vector `V_D`, and what the committed vector
/// pins besides the GKR's claims.
pub(crate) trait InputMap<S: Scalar> {
    /// `log2 |V_D|`.
    fn log_len(&self) -> usize;
    /// Add the linear weights on `V_D` whose value is `scale * V_in~(point)`, `V_in` the GKR's
    /// input layer, less the returned part, which the verifier knows without `V_D` (input
    /// blocks that are not committed).
    fn add_eval(&self, point: &[S], scale: S, form: &mut LinearForm<S>) -> S;
    /// Add the pinned slots (the constant ones, public values) to the batch.
    fn add_pins(&self, batch: &mut LinearBatch<S>, t: &mut Transcript);
}

/// The GKR's input layer is `V_D` itself, with the one at `one_wire`.
pub(crate) struct DirectInput {
    pub log_len: usize,
    pub one_wire: usize,
}

impl<S: Scalar> InputMap<S> for DirectInput {
    fn log_len(&self) -> usize {
        self.log_len
    }
    fn add_eval(&self, point: &[S], scale: S, form: &mut LinearForm<S>) -> S {
        form.add_eq(scale, point);
        S::ZERO
    }
    fn add_pins(&self, batch: &mut LinearBatch<S>, _t: &mut Transcript) {
        let sc = batch.next_scale();
        batch.form.add_points(vec![(self.one_wire, sc)]);
        batch.claim += sc;
    }
}

/// Run one masked sumcheck phase for `sum_x F(x) * V'(x) + M(x) = total_claim`, taking
/// base-field `v_base: &[Fp256]` directly so Round 0 uses `wide_add_prod_base` with zero initial
/// `Vec<S>` conversion/cloning, and Rounds 1+ fold in-place with lazy `WideAcc`.
fn prove_phase<S: Scalar>(
    tables: &mut dyn LayerTables<S>,
    rand_ab: Option<[S; 2]>,
    mask: &LibraMask<S>,
    scale: S,
    mut claim: S,
    label: &[u8],
    t: &mut Transcript,
) -> Result<(PhaseSumcheckProof<S>, Vec<S>, S, S, S), GkrError> {
    let n = mask.c1.len();
    debug_assert!(n >= 1 && n <= 24);

    let mut deg2_rounds = Vec::with_capacity(n);
    let mut challenges = Vec::with_capacity(n);
    let mut prefix_m = mask.m0;

    let mut suffix_sums = [S::ZERO; 24];
    for k in (0..n).rev() {
        if k == n - 1 {
            suffix_sums[k] = S::ZERO;
        } else {
            let mut s = mask.c1[k + 1] + mask.c2[k + 1];
            if k + 1 == n - 1 {
                if let Some(c3) = mask.c3_last {
                    s += c3;
                }
            }
            suffix_sums[k] = suffix_sums[k + 1] + s;
        }
    }

    let mut last_cubic = None;
    let mut final_v_eval = S::ZERO;
    let mut final_f_eval = S::ZERO;

    for k in 0..n {
        let rem = n - 1 - k;
        let pow = pow2_scalar::<S>(rem);
        let m_const = pow * prefix_m + if rem > 0 { pow2_scalar::<S>(rem - 1) * suffix_sums[k] } else { S::ZERO };
        let c1k = pow * mask.c1[k];
        let c2k = pow * mask.c2[k];
        let c3k = if k == n - 1 { mask.c3_last.map(|c| pow * c) } else { None };

        let m_at = |x: S| -> S {
            let x2 = x.square();
            let mut v = m_const + c1k * x + c2k * x2;
            if let Some(c3) = c3k {
                v += c3 * x2 * x;
            }
            v
        };

        let one = S::ONE;
        let two = one + one;
        let three = two + one;

        let mut p0 = m_at(S::ZERO);
        let mut p1 = m_at(one);
        let mut p2 = m_at(two);
        let mut p3 = if k == n - 1 && rand_ab.is_some() { m_at(three) } else { S::ZERO };

        if k < n - 1 || rand_ab.is_none() {
            let [s0, s1, s2] = tables.sums()?;
            p0 += scale * s0;
            p1 += scale * s1;
            p2 += scale * s2;
            if p0 + p1 != claim {
                return Err(GkrError::Sumcheck);
            }
            S::absorb_slice(t, label, &[p0, p2]);
            let r = S::sample_transcript(t);
            deg2_rounds.push([p0, p2]);
            challenges.push(r);
            claim = eval_deg2(p0, p1, p2, r);
            prefix_m += mask.c1[k] * r + mask.c2[k] * r.square();
            if k == n - 1 {
                let [f0, f1, v0, v1] = tables.pair()?;
                final_v_eval = v0 + r * (v1 - v0);
                final_f_eval = f0 + r * (f1 - f0);
            } else {
                tables.fold(r)?;
            }
        } else {
            // Final round with randomized layer `V'(X) = v0 + X*(v1 - v0) + X*(1 - X)*R_const`.
            let [a, b] = rand_ab.unwrap();
            let r0_val = if n > 1 { challenges[0] } else { S::ZERO };
            let r_const = a + b * r0_val;
            let [f0u, f1u, v0, v1] = tables.pair()?;
            let (f0, f1) = (scale * f0u, scale * f1u);
            let df = f1 - f0;
            let dv = v1 - v0;
            let eval_fv = |x: S| -> S {
                let fx = f0 + x * df;
                let vx = v0 + x * dv + x * (one - x) * r_const;
                fx * vx
            };
            p0 += eval_fv(S::ZERO);
            p1 += eval_fv(one);
            p2 += eval_fv(two);
            p3 += eval_fv(three);
            if p0 + p1 != claim {
                return Err(GkrError::Sumcheck);
            }
            S::absorb_slice(t, label, &[p0, p2, p3]);
            let r = S::sample_transcript(t);
            deg2_rounds.push([p0, p2]);
            last_cubic = Some(p3);
            challenges.push(r);
            claim = eval_deg3(p0, p1, p2, p3, r);
            final_v_eval = v0 + r * dv + r * (one - r) * r_const;
            final_f_eval = f0u + r * (f1u - f0u);
        }
    }

    Ok((PhaseSumcheckProof { deg2_rounds, last_cubic }, challenges, claim, final_v_eval, final_f_eval))
}

/// Verify one masked sumcheck phase, returning `(challenges, final_claim)`.
fn verify_phase<S: Scalar>(
    proof: &PhaseSumcheckProof<S>,
    n: usize,
    expect_cubic: bool,
    mut claim: S,
    label: &[u8],
    t: &mut Transcript,
) -> Result<(Vec<S>, S), GkrError> {
    if proof.deg2_rounds.len() != n || proof.last_cubic.is_some() != expect_cubic {
        return Err(GkrError::Shape);
    }
    let _purpose = crate::op_count::enter(crate::op_count::Purpose::GkrRound);
    let mut challenges = Vec::with_capacity(n);
    for (k, &[p0, p2]) in proof.deg2_rounds.iter().enumerate() {
        let p1 = claim - p0;
        use crate::arith_trace::{Tag, record};
        record(Tag::P0, p0);
        record(Tag::P2, p2);
        if k == n - 1 && expect_cubic {
            let p3 = proof.last_cubic.unwrap();
            record(Tag::P3, p3);
            S::absorb_slice(t, label, &[p0, p2, p3]);
            let r = S::sample_transcript(t);
            challenges.push(r);
            claim = eval_deg3(p0, p1, p2, p3, r);
            record(Tag::R, r);
        } else {
            S::absorb_slice(t, label, &[p0, p2]);
            let r = S::sample_transcript(t);
            challenges.push(r);
            claim = eval_deg2(p0, p1, p2, r);
            record(Tag::R, r);
        }
        record(Tag::Out, claim);
    }
    Ok((challenges, claim))
}

/// Accumulator that batches linear checks `<V_D, w_i> = target_i` with powers of `eta`.
pub(crate) struct LinearBatch<S: Scalar> {
    pub form: LinearForm<S>,
    pub claim: S,
    eta: S,
    eta_pow: S,
}

impl<S: Scalar> LinearBatch<S> {
    fn new(log_len: usize, eta: S) -> Self {
        Self { form: LinearForm::new(log_len), claim: S::ZERO, eta, eta_pow: S::ONE }
    }

    #[inline]
    pub fn next_scale(&mut self) -> S {
        let s = self.eta_pow;
        self.eta_pow *= self.eta;
        s
    }

    fn finish(self) -> FinalLinearClaim<S> {
        FinalLinearClaim { form: self.form, claim: self.claim }
    }
}

/// Recorded mask linear relation to fold into the single final `CircleBaseFold` query.
enum MaskRelation<S: Scalar> {
    Phase1Sum {
        layer_idx: usize,
        s1: S,
        prev_rand_slot: Option<usize>,
        prev_rand_coeff_a: S,
        prev_rand_coeff_b: S,
    },
    Phase2Sum { layer_idx: usize, u_star: Vec<S>, s2: S },
    Phase2Eval { layer_idx: usize, v_star: Vec<S>, rhs: S },
}

/// Prove all layers of `prog` in zero knowledge, returning `(QuadGkrProof, FinalLinearClaim)`.
pub fn prove<S: Scalar>(
    prog: &QuadProgram<S::Base>,
    layer_vals: &[Vec<S::Base>],
    masks: &QuadGkrMasks<S>,
    t: &mut Transcript,
) -> Result<(QuadGkrProof<S>, FinalLinearClaim<S>), GkrError> {
    let input = DirectInput { log_len: prog.log_input(), one_wire: prog.one_wire };
    let v_in = layer_vals.last().ok_or(GkrError::Shape)?.clone();
    prove_layers(&input, &prog.layers, v_in, masks, t)
}

/// Every layer's values from the input `V_D` (`vals[j]` is `V_j`, up to its last copy's block).
pub(crate) fn eval_layers<B: PrimeField, L: QuadLayerOps<B>>(layers: &[L], input: Vec<B>) -> Vec<Vec<B>> {
    let d = layers.len();
    let mut vals = vec![Vec::new(); d + 1];
    vals[d] = input;
    for j in (0..d).rev() {
        vals[j] = layers[j].eval_layer(&vals[j + 1]);
    }
    vals
}

pub(crate) fn prove_layers<S: Scalar, L: QuadLayerOps<S::Base>, I: InputMap<S>>(
    input: &I,
    layers: &[L],
    v_in: Vec<S::Base>,
    masks: &QuadGkrMasks<S>,
    t: &mut Transcript,
) -> Result<(QuadGkrProof<S>, FinalLinearClaim<S>), GkrError> {
    let d = layers.len();
    if d == 0 || v_in.len() != 1usize << layers[d - 1].log_in() {
        return Err(GkrError::Shape);
    }
    // Every layer's values from the input: on the device inside an accelerator scope (they stay
    // there), on the host otherwise. The circuit holds iff the output layer vanishes.
    let mut phase = crate::sidecar::Phases::new();
    let (mut host, mut device, layer_vals);
    let tables: &mut dyn LayerTables<S> = match crate::accel::active() {
        Some(accel) => {
            device = DeviceTables::<S>::new(&*accel, layers, &v_in)?;
            if device.outputs.iter().any(|x| !PrimeField::is_zero(*x)) {
                return Err(GkrError::NonZeroOutput);
            }
            &mut device
        }
        None => {
            let vals = eval_layers(layers, v_in);
            if vals[0].iter().any(|x| !PrimeField::is_zero(*x)) {
                return Err(GkrError::NonZeroOutput);
            }
            layer_vals = vals;
            host = HostTables::new(layers, &layer_vals);
            &mut host
        }
    };
    phase.mark("tables");

    let r0: Vec<S> = (0..layers[0].log_out()).map(|_| S::sample_transcript(t)).collect();
    let mut cur_p = r0;
    let mut cur_q: Option<Vec<S>> = None;
    let mut cur_alpha = S::ONE;
    let mut cur_beta = S::ZERO;
    let mut cur_claim = S::ZERO;

    let mut layer_proofs = Vec::with_capacity(d);
    let mut relations = Vec::with_capacity(3 * d);

    for (j, layer) in layers.iter().enumerate() {
        tables.weights(j, &cur_p, cur_alpha, cur_q.as_deref().map(|q| (q, cur_beta)))?;

        let (prev_rand_slot, prev_ca, prev_cb, r_j_val) = if j > 0 {
            let prev_slot = masks.layout.layers[j - 1].0;
            let [a_j, b_j] = masks.rand_ab[j - 1].unwrap();
            let n_out = layer.log_out();
            let zp = cur_p[n_out - 1] * (S::ONE - cur_p[n_out - 1]);
            let p0 = if n_out > 1 { cur_p[0] } else { S::ZERO };
            let mut ca = cur_alpha * zp;
            let mut cb = cur_alpha * zp * p0;
            if let Some(ref q) = cur_q {
                let zq = q[n_out - 1] * (S::ONE - q[n_out - 1]);
                let q0 = if n_out > 1 { q[0] } else { S::ZERO };
                ca += cur_beta * zq;
                cb += cur_beta * zq * q0;
            }
            (prev_slot, ca, cb, ca * a_j + cb * b_j)
        } else {
            (None, S::ZERO, S::ZERO, S::ZERO)
        };

        // Phase 1: `A_j[u] = sum_{(g, u, v, c)} w_g[g] * c * V_{j+1}[v]`.
        tables.phase1(j)?;

        let s1 = masks.phase1[j].hypercube_sum() - r_j_val;
        S::absorb_slice(t, b"gkr/s1", &[s1]);
        relations.push(MaskRelation::Phase1Sum {
            layer_idx: j,
            s1,
            prev_rand_slot,
            prev_rand_coeff_a: prev_ca,
            prev_rand_coeff_b: prev_cb,
        });

        let (phase1, u_star, v1, y_u, _) = prove_phase(
            &mut *tables,
            masks.rand_ab[j],
            &masks.phase1[j],
            S::ONE,
            cur_claim + s1,
            b"gkr/p1",
            t,
        )?;
        S::absorb_slice(t, b"gkr/yu", &[y_u]);

        // Phase 2: `B_j[v] = y_u * H_j[v]`, `H_j[v] = sum_{(g, u, v, c)} w_g[g] * c * eq(u*, u)`,
        // run as sums over `H_j` scaled by `y_u`.
        tables.phase2(j, &u_star)?;

        let m1_u = masks.phase1[j].eval(&u_star);
        let s2 = masks.phase2[j].hypercube_sum() - m1_u;
        S::absorb_slice(t, b"gkr/s2", &[s2]);
        relations.push(MaskRelation::Phase2Sum { layer_idx: j, u_star: u_star.clone(), s2 });

        // `c_uv = H_j(v*)`: the phase's table folded by every challenge.
        let (phase2, v_star, v2, y_v, c_uv) = prove_phase(
            &mut *tables,
            masks.rand_ab[j],
            &masks.phase2[j],
            y_u,
            v1 + s2,
            b"gkr/p2",
            t,
        )?;
        S::absorb_slice(t, b"gkr/yv", &[y_v]);

        let m2_rhs = v2 - y_u * c_uv * y_v;
        debug_assert_eq!(masks.phase2[j].eval(&v_star), m2_rhs, "phase 2 mask eval mismatch at layer {j}");
        relations.push(MaskRelation::Phase2Eval { layer_idx: j, v_star: v_star.clone(), rhs: m2_rhs });

        layer_proofs.push(QuadLayerProof { s1, phase1, y_u, s2, phase2, y_v });

        let next_alpha = S::sample_transcript(t);
        let next_beta = S::sample_transcript(t);
        cur_p = u_star;
        cur_q = Some(v_star);
        cur_alpha = next_alpha;
        cur_beta = next_beta;
        cur_claim = next_alpha * y_u + next_beta * y_v;
    }

    phase.mark("layers");
    let log_ins: Vec<usize> = layers.iter().map(|l| l.log_in()).collect();
    let final_claim = build_final_linear_claim(
        input,
        &log_ins,
        &masks.layout,
        &cur_p,
        cur_q.as_ref().unwrap(),
        cur_alpha,
        cur_beta,
        cur_claim,
        &relations,
        t,
    );
    phase.mark("claim");
    phase.print_as(|| format!("gkr d={d}"));
    Ok((QuadGkrProof { layers: layer_proofs }, final_claim))
}

/// Verify all layers of `prog`, returning the single `FinalLinearClaim`.
pub fn verify<S: Scalar>(
    prog: &QuadProgram<S::Base>,
    mask_base_slot: usize,
    proof: &QuadGkrProof<S>,
    t: &mut Transcript,
) -> Result<FinalLinearClaim<S>, GkrError> {
    let input = DirectInput { log_len: prog.log_input(), one_wire: prog.one_wire };
    verify_layers(&input, &prog.layers, mask_base_slot, proof, t)
}

/// Verify every layer. The verifier's work per layer is its sum-checks and one evaluation of the
/// layer's wiring at the challenge points ([`QuadLayerOps::eval_wiring`]); no table of the
/// layer's size is built.
pub(crate) fn verify_layers<S: Scalar, L: QuadLayerOps<S::Base>, I: InputMap<S>>(
    input: &I,
    layers: &[L],
    mask_base_slot: usize,
    proof: &QuadGkrProof<S>,
    t: &mut Transcript,
) -> Result<FinalLinearClaim<S>, GkrError> {
    let d = layers.len();
    if proof.layers.len() != d {
        return Err(GkrError::Shape);
    }
    let log_ins: Vec<usize> = layers.iter().map(|l| l.log_in()).collect();
    let layout = MaskLayout::compute_from_log_ins::<S>(&log_ins, mask_base_slot);
    if mask_base_slot + layout.total_base_slots > 1usize << input.log_len() {
        return Err(GkrError::MaskBudget);
    }

    let r0: Vec<S> = (0..layers[0].log_out()).map(|_| S::sample_transcript(t)).collect();
    let mut cur_p = r0;
    let mut cur_q: Option<Vec<S>> = None;
    let mut cur_alpha = S::ONE;
    let mut cur_beta = S::ZERO;
    let mut cur_claim = S::ZERO;

    let mut relations = Vec::with_capacity(3 * d);

    for (j, (layer, lp)) in layers.iter().zip(proof.layers.iter()).enumerate() {
        let _purpose = crate::op_count::enter(crate::op_count::Purpose::GkrLayer);
        let has_rand_next = j + 1 < d;
        let (prev_rand_slot, prev_ca, prev_cb) = if j > 0 {
            let prev_slot = layout.layers[j - 1].0;
            let n_out = layer.log_out();
            let zp = cur_p[n_out - 1] * (S::ONE - cur_p[n_out - 1]);
            let p0 = if n_out > 1 { cur_p[0] } else { S::ZERO };
            let mut ca = cur_alpha * zp;
            let mut cb = cur_alpha * zp * p0;
            if let Some(ref q) = cur_q {
                let zq = q[n_out - 1] * (S::ONE - q[n_out - 1]);
                let q0 = if n_out > 1 { q[0] } else { S::ZERO };
                ca += cur_beta * zq;
                cb += cur_beta * zq * q0;
            }
            (prev_slot, ca, cb)
        } else {
            (None, S::ZERO, S::ZERO)
        };

        crate::arith_trace::record(crate::arith_trace::Tag::S1, lp.s1);
        S::absorb_slice(t, b"gkr/s1", &[lp.s1]);
        relations.push(MaskRelation::Phase1Sum {
            layer_idx: j,
            s1: lp.s1,
            prev_rand_slot,
            prev_rand_coeff_a: prev_ca,
            prev_rand_coeff_b: prev_cb,
        });

        let (u_star, v1) = verify_phase(&lp.phase1, layer.log_in(), has_rand_next, cur_claim + lp.s1, b"gkr/p1", t)?;
        S::absorb_slice(t, b"gkr/yu", &[lp.y_u]);
        crate::arith_trace::record(crate::arith_trace::Tag::Yu, lp.y_u);
        crate::arith_trace::record(crate::arith_trace::Tag::S2, lp.s2);

        S::absorb_slice(t, b"gkr/s2", &[lp.s2]);
        relations.push(MaskRelation::Phase2Sum { layer_idx: j, u_star: u_star.clone(), s2: lp.s2 });

        let (v_star, v2) = verify_phase(&lp.phase2, layer.log_in(), has_rand_next, v1 + lp.s2, b"gkr/p2", t)?;
        S::absorb_slice(t, b"gkr/yv", &[lp.y_v]);
        crate::arith_trace::record(crate::arith_trace::Tag::Yv, lp.y_v);

        let c_uv = {
            let _purpose = crate::op_count::enter(crate::op_count::Purpose::GkrWiring);
            layer.eval_wiring(&WiringPoint {
                p: &cur_p,
                alpha: cur_alpha,
                q: cur_q.as_deref(),
                beta: cur_beta,
                u: &u_star,
                v: &v_star,
            })
        };
        crate::arith_trace::record(crate::arith_trace::Tag::Wiring, c_uv);
        let m2_rhs = v2 - lp.y_u * c_uv * lp.y_v;
        relations.push(MaskRelation::Phase2Eval { layer_idx: j, v_star: v_star.clone(), rhs: m2_rhs });

        let next_alpha = S::sample_transcript(t);
        let next_beta = S::sample_transcript(t);
        crate::arith_trace::record(crate::arith_trace::Tag::Alpha, next_alpha);
        crate::arith_trace::record(crate::arith_trace::Tag::Beta, next_beta);
        cur_p = u_star;
        cur_q = Some(v_star);
        cur_alpha = next_alpha;
        cur_beta = next_beta;
        cur_claim = next_alpha * lp.y_u + next_beta * lp.y_v;
    }

    Ok(build_final_linear_claim(
        input,
        &log_ins,
        &layout,
        &cur_p,
        cur_q.as_ref().unwrap(),
        cur_alpha,
        cur_beta,
        cur_claim,
        &relations,
        t,
    ))
}

#[allow(clippy::too_many_arguments)]
fn build_final_linear_claim<S: Scalar, I: InputMap<S>>(
    input: &I,
    log_ins: &[usize],
    layout: &MaskLayout,
    p_in: &[S],
    q_in: &[S],
    alpha_in: S,
    beta_in: S,
    claim_in: S,
    relations: &[MaskRelation<S>],
    t: &mut Transcript,
) -> FinalLinearClaim<S> {
    let d = log_ins.len();
    use crate::arith_trace::{Tag, record};
    let eta = S::sample_transcript(t);
    record(Tag::Eta, eta);
    let mut batch = LinearBatch::new(input.log_len(), eta);

    // 1. The input layer's evaluation claim: `alpha V_in~(p_in) + beta V_in~(q_in) == claim_in`.
    {
        let _purpose = crate::op_count::enter(crate::op_count::Purpose::InputEval);
        let sc = batch.next_scale();
        let known_p = input.add_eval(p_in, sc * alpha_in, &mut batch.form);
        let known_q = input.add_eval(q_in, sc * beta_in, &mut batch.form);
        batch.claim += sc * claim_in;
        if !(known_p.is_zero() && known_q.is_zero()) {
            batch.claim -= known_p + known_q;
        }
        record(Tag::Kw, known_p + known_q);
    }

    // 2. The pinned slots.
    {
        let _purpose = crate::op_count::enter(crate::op_count::Purpose::Pins);
        let before = batch.claim;
        input.add_pins(&mut batch, t);
        record(Tag::Pw, batch.claim - before);
    }

    // 3. All `3 * D` mask linear relations, on the mask slots.
    let _purpose = crate::op_count::enter(crate::op_count::Purpose::MaskWeights);
    let stride = S::BASE_SLOTS;
    let mut points = Vec::new();
    for (i, rel) in relations.iter().enumerate() {
        let sc = batch.next_scale();
        if i == 0 {
            record(Tag::E0, sc);
        }
        match rel {
            MaskRelation::Phase1Sum {
                layer_idx,
                s1,
                prev_rand_slot,
                prev_rand_coeff_a,
                prev_rand_coeff_b,
            } => {
                let n = log_ins[*layer_idx];
                let has_rand = *layer_idx + 1 < d;
                let p1_slot = layout.layers[*layer_idx].1;
                LibraMask::add_sum_weights(n, has_rand, p1_slot, sc, &mut points);
                if let Some(rs) = *prev_rand_slot {
                    push_slot_weight(&mut points, -(sc * *prev_rand_coeff_a), rs);
                    push_slot_weight(&mut points, -(sc * *prev_rand_coeff_b), rs + stride);
                }
                batch.claim += sc * *s1;
            }
            MaskRelation::Phase2Sum { layer_idx, u_star, s2 } => {
                let n = log_ins[*layer_idx];
                let has_rand = *layer_idx + 1 < d;
                let p1_slot = layout.layers[*layer_idx].1;
                let p2_slot = layout.layers[*layer_idx].2;
                LibraMask::add_sum_weights(n, has_rand, p2_slot, sc, &mut points);
                LibraMask::add_eval_weights(u_star, has_rand, p1_slot, -sc, &mut points);
                batch.claim += sc * *s2;
            }
            MaskRelation::Phase2Eval { layer_idx, v_star, rhs } => {
                let has_rand = *layer_idx + 1 < d;
                let p2_slot = layout.layers[*layer_idx].2;
                LibraMask::add_eval_weights(v_star, has_rand, p2_slot, sc, &mut points);
                batch.claim += sc * *rhs;
            }
        }
    }
    batch.form.add_points(points);

    batch.finish()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::basefold::{self, CircleBaseFoldParams, CircleP256Profile};
    use crate::fp256::{Fp256, Fp256Ext2};

    fn sample_program() -> QuadProgram<Fp256> {
        let l1 = QuadLayer {
            log_out: 2,
            log_in: 11,
            entries: vec![
                QuadEntry { out: 0, left: ONE_WIRE as u32, right: ONE_WIRE as u32, coeff: Fp256::ONE },
                QuadEntry { out: 1, left: (ONE_WIRE + 1) as u32, right: (ONE_WIRE + 2) as u32, coeff: Fp256::ONE },
                QuadEntry { out: 2, left: ONE_WIRE as u32, right: (ONE_WIRE + 2) as u32, coeff: Fp256::ONE },
                QuadEntry { out: 3, left: ONE_WIRE as u32, right: (ONE_WIRE + 3) as u32, coeff: Fp256::ONE },
            ],
        };
        let l0 = QuadLayer {
            log_out: 1,
            log_in: 2,
            entries: vec![
                QuadEntry { out: 0, left: 1, right: 2, coeff: Fp256::ONE },
                QuadEntry { out: 0, left: 0, right: 3, coeff: -Fp256::ONE },
            ],
        };
        QuadProgram { one_wire: ONE_WIRE, layers: vec![l0, l1] }
    }

    fn run_gkr_test<S: Scalar<Base = Fp256>>(profile: CircleP256Profile) {
        let prog = sample_program();
        let mut params = CircleBaseFoldParams::for_profile(profile, 11);
        params.grind_bits = 8;
        let mut rng = XofRng::from_seed([0x55; 32]);

        let mut input = vec![Fp256::ZERO; 1 << 11];
        for slot in &mut input[..PAD_SLOTS] {
            *slot = Fp256::sample_rng(&mut rng);
        }
        let x = Fp256::from_u64(13);
        let y = Fp256::from_u64(29);
        let z = x * y * y;
        input[ONE_WIRE] = Fp256::ONE;
        input[ONE_WIRE + 1] = x;
        input[ONE_WIRE + 2] = y;
        input[ONE_WIRE + 3] = z;

        let mask_base = ONE_WIRE + 8;
        let masks = QuadGkrMasks::<S>::sample_and_write(&prog, mask_base, &mut input, &mut rng).unwrap();
        let (com, state) = basefold::commit::<S>(&params, input.clone(), &mut rng).unwrap();

        let vals = prog.eval_all(input);
        let mut tp = Transcript::new(b"test-gkr");
        tp.absorb(b"root", &com.root);
        let (gkr_proof, lin_p) = prove(&prog, &vals, &masks, &mut tp).unwrap();
        let pcs_proof = basefold::open(&state, &lin_p.form.materialize(), lin_p.claim, &mut tp).unwrap();

        let gkr_bytes = gkr_proof.to_bytes();
        let mut slice = gkr_bytes.as_slice();
        let gkr_dec = QuadGkrProof::<S>::read_bytes(&mut slice, &prog).expect("gkr wire roundtrip");
        assert!(slice.is_empty());
        assert_eq!(gkr_dec, gkr_proof);

        let mut tv = Transcript::new(b"test-gkr");
        tv.absorb(b"root", &com.root);
        let lin_v = verify(&prog, mask_base, &gkr_dec, &mut tv).unwrap();
        assert_eq!(lin_v.claim, lin_p.claim);
        assert_eq!(lin_v.form, lin_p.form);
        basefold::verify(&params, &com, &lin_v.form, lin_v.claim, &pcs_proof, &mut tv).unwrap();

        let mut bad_gkr = gkr_dec.clone();
        bad_gkr.layers[0].y_u += S::ONE;
        let mut tv_bad = Transcript::new(b"test-gkr");
        tv_bad.absorb(b"root", &com.root);
        let lin_bad = verify(&prog, mask_base, &bad_gkr, &mut tv_bad).unwrap();
        assert!(basefold::verify(&params, &com, &lin_bad.form, lin_bad.claim, &pcs_proof, &mut tv_bad).is_err());
    }

    #[test]
    fn zk_quad_gkr_everyday80_and_standard128_roundtrip_and_tamper_rejected() {
        run_gkr_test::<Fp256>(CircleP256Profile::Everyday80);
        run_gkr_test::<Fp256Ext2>(CircleP256Profile::Standard128);
    }
}
