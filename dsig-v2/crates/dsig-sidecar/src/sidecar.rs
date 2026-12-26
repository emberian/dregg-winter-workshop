//! Proving a Lean-emitted circuit ([`crate::qcir`]) over its own prime field: `n` copies in one
//! committed input, one GKR, one BaseFold opening, with a verifier whose work does not grow with
//! `n` beyond reading the public bits.
//!
//! **The GKR's input layer** is the Lean `stack` of the copies' inputs: copy `c`'s slot `s` is
//! virtual index `s + 2^B c`, `B = clog2(inSize)`, for `c < 2^k`, `k = clog2(n)`. The template is
//! one copy's ([`crate::template::Template::stacked`]), so the verifier evaluates one copy's wiring
//! times a copy factor. The blocks `c ≥ n` hold the constant padding block (slot 0 one, the chain's
//! slots its end values, everything else zero; Lean `Succinct.padBlock`).
//!
//! **The committed vector `V_D`** (`2^log_deg` base-field slots, [`InputLayout`]) holds only the
//! `n` copies, `inSize · n` slots: `[0, pad_slots)` uniform pads (they hide the opened fibers,
//! [`CircleBaseFoldParams::pad_slots`]), then the GKR masks, then, at the top, one aligned region
//! per binary digit `2^e` of `inSize` times binary digit `2^m` of `n`: slots `lo .. lo + 2^e` of
//! copies `c0 .. c0 + 2^m`, copy `c`'s at `base + (s - lo) + 2^e (c - c0)`, larger regions first
//! (Lean `Succinct.regions`, `regions_ok`, `regions_cover`). A claim on the committed input is one
//! term per region whose copy bits at and above `m` are one fixed factor
//! (`Succinct.regionVal`, `dense_sum`). The input claim adds the padding blocks' part, which the
//! verifier knows (`Succinct.input_claim`).
//!
//! **Pins**, in the same linear claim, under an `eq` over the copy bits at a point `rho` drawn after
//! the GKR: slot 0 of every copy is one (the `hones` hypothesis of `stack_holds`;
//! `Succinct.pin_one`), and in standalone mode every copy's `pubBits` equal the public bits the
//! verifier supplies, packed 128 bits to a chunk and the chunks weighted by powers of `sigma`: the
//! verifier's public-input work is a few multiplications per copy, not one addition per bit.
//!
//! **Chained copies** ([`ChainPin`], Lean `Dsig.Sidecar.Succinct`, "Chained copies"): copy `c`
//! takes a running value from copy `c - 1`. For each chained slot pair `(ins_j, outs_j)` the same
//! claim carries `Σ_{c<n} σ^c V[c, ins_j] − σ Σ_{c<n} σ^c V[c, outs_j] = init_j − σ^n fin_j`
//! over the `n` committed copies (`σ^c` is a product table over the copy bits, `prodAt_geoPairs`;
//! `Succinct.chain_claim_dense`), which telescopes (`chain_telescope`) to copy 0's ins being
//! `init`, each copy's ins being the previous copy's outs, and copy `n − 1`'s outs being `fin`; a
//! single-copy pin sets copy `n − 1`'s outs to `fin` (`Succinct.last_pin`).
//!
//! **A table** ([`TablePin`], Lean `Dsig.Sidecar.Bls.TableLinked`): copy `c`'s slots `slots_j`
//! hold entry `(c, j)` of a table committed as its own small BaseFold vector, so a later proof over
//! the same rows opens the same table: an epoch's decoded keys, read by each certificate.
//!
//! The transcript binds the circuit's bytes, `n`, the profile, the public bits, the chain's
//! slots, start and end values and the table's slots before the commitment root, then the table's
//! commitment, and the zero-check weights `z1, z2` are drawn after them.

use dsig_field::Transcript;
use dsig_field::keccak::keccak256;
use dsig_field::par;
use dsig_field::rng::XofRng;

use crate::basefold::{
    self, BaseFoldError, BatchRate, CircleBaseFoldParams, CircleBaseFoldProof, CircleCommitment,
    CircleP256Profile, CircleProverState,
};
use crate::domain::eq_table;
use crate::field::{PrimeField, Scalar};
use crate::linear_form::{LinearForm, Term, eq_at, eq_pairs, index_pairs};
use crate::qcir::QCircuit;
use crate::quad_gkr::{
    self, FinalLinearClaim, GkrError, InputMap, LinearBatch, MaskLayout, QuadGkrMasks, QuadGkrProof, QuadLayerOps,
};
use crate::accel::{GkrJob, SidecarAccelerator};
use crate::template::{Template, build_z_powers, make_layer_views};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SidecarError {
    Witness(&'static str),
    PublicInput(&'static str),
    Gkr(GkrError),
    BaseFold(BaseFoldError),
    MacLink(crate::mac_link::MacLinkError),
    Layout,
}

impl From<GkrError> for SidecarError {
    fn from(e: GkrError) -> Self {
        Self::Gkr(e)
    }
}
impl From<BaseFoldError> for SidecarError {
    fn from(e: BaseFoldError) -> Self {
        Self::BaseFold(e)
    }
}

/// Public bits per packed chunk: below `2^128`, under every prime this crate proves over.
const PACK_BITS: usize = 128;

/// The slots `lo .. lo + 2^log_size` of copies `c0 .. c0 + 2^log_group`, copy `c`'s slot `s` at
/// `base + (s - lo) + 2^log_size (c - c0)` (Lean `Succinct.Region`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Region {
    pub lo: usize,
    pub log_size: usize,
    pub base: usize,
    pub c0: usize,
    pub log_group: usize,
}

/// Where the copies' inputs sit in the committed vector.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InputLayout {
    pub log_len: usize,
    /// `B`: bits of a copy's block in the GKR's input layer.
    pub log_block: usize,
    /// `k`: bits of the copy index.
    pub log_copies: usize,
    pub in_size: usize,
    /// One per binary digit of `in_size` times binary digit of `copies`, largest first, stacked
    /// down from the top of `V_D`.
    pub regions: Vec<Region>,
    /// The copies committed, of `2^log_copies` blocks; the blocks past them are known to the
    /// verifier (slot 0 one, chain slots the end value, everything else zero).
    pub copies: usize,
}

impl InputLayout {
    /// The layout of `copies` of `2^log_copies` blocks in `2^log_len` slots, if they fit (Lean
    /// `Succinct.regions inSize lb copies lc L`): one region per binary digit `2^e` of `in_size` and
    /// `2^m` of `copies`, holding slots `lo .. lo + 2^e` of copies `c0 .. c0 + 2^m` (`lo`, `c0` the
    /// sums of the larger digits), stably sorted larger first and stacked down from the top, so each
    /// base is a multiple of its region's size. `in_size · copies` committed slots.
    pub fn new(in_size: usize, log_block: usize, log_copies: usize, copies: usize, log_len: usize) -> Option<Self> {
        if in_size == 0 || in_size > 1usize << log_block || copies == 0 || copies > 1usize << log_copies
            || in_size * copies > 1usize << log_len
        {
            return None;
        }
        let mut cells = Vec::new();
        for e in (0..=log_block).rev().filter(|&e| in_size >> e & 1 == 1) {
            for m in (0..=log_copies).rev().filter(|&m| copies >> m & 1 == 1) {
                cells.push((in_size >> (e + 1) << (e + 1), e, Self::group_start(copies, m), m));
            }
        }
        cells.sort_by_key(|&(_, e, _, m)| core::cmp::Reverse(e + m));
        let mut top = 1usize << log_len;
        let regions = cells
            .into_iter()
            .map(|(lo, e, c0, m)| {
                top -= 1usize << (e + m);
                Region { lo, log_size: e, base: top, c0, log_group: m }
            })
            .collect();
        Some(Self { log_len, log_block, log_copies, in_size, regions, copies })
    }

    /// The first copy of digit `2^m` of `copies`: the copies of the larger digits.
    fn group_start(copies: usize, m: usize) -> usize {
        copies >> (m + 1) << (m + 1)
    }

    /// The first slot of the regions: everything below is free for pads and masks.
    pub fn lowest(&self) -> usize {
        self.regions.last().map_or(1usize << self.log_len, |r| r.base)
    }

    /// The regions holding slot `s` (one per copy group).
    fn regions_of(&self, s: usize) -> impl Iterator<Item = &Region> {
        self.regions.iter().filter(move |r| s >= r.lo && s < r.lo + (1usize << r.log_size))
    }

    /// The committed slot of copy `c`'s slot `s` (`c` a committed copy).
    #[inline]
    pub fn slot(&self, c: usize, s: usize) -> usize {
        let r = self
            .regions
            .iter()
            .find(|r| s >= r.lo && s < r.lo + (1usize << r.log_size) && c >= r.c0 && c < r.c0 + (1usize << r.log_group))
            .expect("a committed slot");
        r.base + (s - r.lo) + ((c - r.c0) << r.log_size)
    }

    /// `Σ_{c < copies} eq(x, c)` for the pairs of an `eq` table: one group factor per binary digit
    /// `2^m` of `copies` (a group's low bits sum to one; Lean `Succinct.groups_sum`).
    fn groups_sum<S: Scalar>(&self, copy_pairs: &[[S; 2]]) -> S {
        let mut acc = S::ZERO;
        for m in (0..=self.log_copies).filter(|&m| self.copies >> m & 1 == 1) {
            acc += Self::group_factor(Self::group_start(self.copies, m), m, copy_pairs);
        }
        acc
    }

    /// `Π_{t ≥ m} pairs[t](bit t of c0)`: the copy bits a group of `2^m` copies from `c0` fixes.
    fn group_factor<S: Scalar>(c0: usize, m: usize, copy_pairs: &[[S; 2]]) -> S {
        let mut f = S::ONE;
        for (t, pr) in copy_pairs.iter().enumerate().skip(m) {
            f *= pr[(c0 >> t) & 1];
        }
        f
    }

    /// The pairs above a region's low `log_size` bits: the copy pairs below its `log_group` (the
    /// bits above are [`Self::group_factor`]), then the region's index on the bits above them.
    fn region_high<S: Scalar>(&self, r: &Region, copy_pairs: &[[S; 2]]) -> Vec<[S; 2]> {
        let above = r.log_size + r.log_group;
        let mut high = copy_pairs[..r.log_group].to_vec();
        high.extend(index_pairs::<S>(r.base >> above, self.log_len - above));
        high
    }

    /// A term on region `r`: `sparse` on its low bits (offsets from `r.lo`), scaled by the group's
    /// factor, `copy_pairs` below `log_group` on its copies (Lean `Succinct.pin_term`); `None` when
    /// the copies it holds weigh zero.
    fn region_term<S: Scalar>(&self, r: &Region, mut sparse: Vec<(usize, S)>, copy_pairs: &[[S; 2]]) -> Option<Term<S>> {
        let f = Self::group_factor(r.c0, r.log_group, copy_pairs);
        if f.is_zero() {
            return None;
        }
        for w in &mut sparse {
            w.1 *= f;
        }
        Some(Term { low_bits: r.log_size, sparse, high: self.region_high(r, copy_pairs) })
    }
}

/// A running value carried from each copy to the next: copy 0's `ins` are `init`, copy `c`'s
/// `ins` are copy `c − 1`'s `outs`, and copy `n − 1`'s `outs` are the public end values `fin`
/// given to [`Sidecar::prove_chained`] and [`Sidecar::verify_chained`]. Slots are in the
/// circuit's input numbering (slot 0 is the one), all distinct and none a public-bit slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainPin<B: PrimeField> {
    pub ins: Vec<usize>,
    pub outs: Vec<usize>,
    pub init: Vec<B>,
}

/// A table the copies hold: slot `slots[j]` of copy `c` is entry `(c, j)` of a table committed as its
/// own BaseFold vector ([`TableLayout`]) of `2^k` rows, the rows past the `n` copies zero.
///
/// After the GKR the verifier draws `rho` over the copy bits and `gamma`; the prover sends
/// `u = Σ_{c<2^k} eq(rho, c) Σ_j γ^j T[c, j]`, and `u` is claimed twice: of the committed input,
/// `Σ_{c<n} eq(rho, c) Σ_j γ^j V[slot(c, slots_j)]` (one term per region of a table slot,
/// `Succinct.pin_term`, `dense_sum`), batched into the input's opening under a fresh `lambda`; and
/// of the table, in the table's own opening, batched under a fresh `mu` with `T~(zeta) = value`. A
/// table whose rows `c < n` differ from the copies' slots, or whose rows past `n` are not zero,
/// gives different `u` except with probability `(k + 1) / |S|` over `rho, gamma`.
///
/// One proof commits the table ([`Sidecar::prove_committing_table`], an epoch's key batch), draws
/// `zeta` after the table's root and fixes `value`; later proofs open it
/// ([`Sidecar::prove_on_table`], a certificate). Every opening of the table opens `zeta` too, so the
/// openings in different proofs, each sound only up to the list of codewords near the committed
/// word, agree on one table. The table's fibers are revealed in every proof that opens it: a table
/// is public data (decoded public keys), and its pads hide nothing across proofs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TablePin {
    pub slots: Vec<usize>,
}

/// Where a table sits in its committed vector: pads below, entry `(c, j)` at
/// `base + (c << log_cols) + j` at the top, `2^log_copies` rows of `2^log_cols` columns, opened by
/// the batch schedule at the smallest size that holds the pads and the rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TableLayout {
    pub params: CircleBaseFoldParams,
    pub cols: usize,
    pub log_cols: usize,
    pub log_copies: usize,
    pub base: usize,
}

impl TableLayout {
    pub fn new<B: PrimeField>(
        cols: usize,
        log_copies: usize,
        profile: CircleP256Profile,
        rate: BatchRate,
    ) -> Result<Self, SidecarError> {
        let log_cols = cols.next_power_of_two().trailing_zeros() as usize;
        let rows = 1usize << (log_copies + log_cols);
        for log_deg in 12..=26 {
            let params = CircleBaseFoldParams::batch_at(profile, log_deg, rate);
            if params.pad_slots() + rows <= 1usize << log_deg {
                params.validate()?;
                if B::fold_depth(params.log_domain()) < log_deg {
                    return Err(SidecarError::Layout);
                }
                return Ok(Self { params, cols, log_cols, log_copies, base: (1usize << log_deg) - rows });
            }
        }
        Err(SidecarError::Layout)
    }

    /// The committed slot of entry `(c, j)`.
    pub fn slot(&self, c: usize, j: usize) -> usize {
        self.base + (c << self.log_cols) + j
    }

    /// `Σ_c eq(rho, c) Σ_j gpow_j T[c, j]` as one term: the columns' weights on the low bits, `eq`
    /// on the copy bits, the region's index above.
    fn add_rows<S: Scalar>(&self, form: &mut LinearForm<S>, rho: &[S], gpow: &[S]) {
        let above = self.log_cols + self.log_copies;
        let mut high: Vec<[S; 2]> = eq_pairs(rho).collect();
        high.extend(index_pairs::<S>(self.base >> above, self.params.log_deg - above));
        form.add_term(Term { low_bits: self.log_cols, sparse: gpow.iter().copied().enumerate().collect(), high });
    }
}

/// What a receiver keeps of a committed table: its root, the point `zeta` drawn after the root by
/// the committing proof, `value = T~(zeta)`, and the committed shape `(rows, cols)` (`n` copies
/// and `pin.slots.len()` columns, so an opening at another copy count inside the same `2^k`
/// block cannot read zero-padded rows as table entries).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TableCommitment<S: Scalar> {
    pub root: CircleCommitment,
    pub zeta: Vec<S>,
    pub value: S,
    pub rows: usize,
    pub cols: usize,
}

/// A committed table, which its prover keeps to open it in later proofs.
pub struct TableState<S: Scalar> {
    pub commitment: TableCommitment<S>,
    state: CircleProverState<S>,
}

/// The table pin's part of a proof: in the committing proof the table's root and `T~(zeta)`; `u`;
/// the table's opening.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TableOpening<S: Scalar> {
    pub committed: Option<(CircleCommitment, S)>,
    pub u: S,
    pub opening: CircleBaseFoldProof<S>,
}

/// Whether a proof commits its table or opens one committed before.
enum TableMode<'a, S: Scalar> {
    Off,
    Commit,
    Open(&'a TableState<S>),
}

/// The verifier's side of [`TableMode`].
enum TableCheck<'a, S: Scalar> {
    Off,
    Commit,
    Open(&'a TableCommitment<S>),
}

/// The input map of one proof: the layout, the public bits pinned in standalone mode, and the
/// chain with its end values.
pub(crate) struct SidecarInput<'a, B: PrimeField> {
    layout: &'a InputLayout,
    copies: usize,
    pub_slots: &'a [usize],
    pub_bits: Option<&'a [bool]>,
    chain: Option<(&'a ChainPin<B>, &'a [B])>,
}

impl<B: PrimeField, S: Scalar<Base = B>> InputMap<S> for SidecarInput<'_, B> {
    fn log_len(&self) -> usize {
        self.layout.log_len
    }

    /// `V_in~(u)` as one product term per region (Lean `Succinct.input_term`): the region's low
    /// bits under `eq(u_lo below e)`, the copy bits below its `log_group` under `eq(u_hi)`, the
    /// region's index above, scaled by `eq(u_lo above e, lo / 2^e)` and the group's factor
    /// `eq(u_hi above log_group, c0)`. The blocks past the committed copies are not in `V_D`: their
    /// part of `scale V_in~(point)` (slot 0 one, the chain's slots its end values) is returned, for
    /// the claim to leave out (`Succinct.input_claim`).
    fn add_eval(&self, point: &[S], scale: S, form: &mut LinearForm<S>) -> S {
        let l = self.layout;
        let b = l.log_block;
        let copy_pairs: Vec<[S; 2]> = eq_pairs(&point[b..]).collect();
        for r in &l.regions {
            let e = r.log_size;
            let sc = scale * eq_at(&point[e..b], r.lo >> e) * InputLayout::group_factor(r.c0, r.log_group, &copy_pairs);
            let mut pairs: Vec<[S; 2]> = eq_pairs(&point[..e]).collect();
            pairs.extend(l.region_high(r, &copy_pairs));
            form.add_product(sc, pairs);
        }
        // `Σ_{c ≥ copies} eq(u_copy, c) = 1 - Σ_{c < copies} eq(u_copy, c)` (`stack_eval_split`),
        // times one padding block's input at `u_slot` (`padBlock_eval`).
        let pad = S::ONE - l.groups_sum(&copy_pairs);
        let mut block = eq_at(&point[..b], 0);
        if let Some((chain, fin)) = self.chain {
            for ((&si, &so), &v) in chain.ins.iter().zip(&chain.outs).zip(fin) {
                block += (eq_at(&point[..b], si) + eq_at(&point[..b], so)).mul_base(v);
            }
        }
        scale * pad * block
    }

    fn add_pins(&self, batch: &mut LinearBatch<S>, t: &mut Transcript) {
        let l = self.layout;
        let rho: Vec<S> = (0..l.log_copies).map(|_| S::sample_transcript(t)).collect();
        let copy_pairs: Vec<[S; 2]> = eq_pairs(&rho).collect();

        // Slot 0 of every copy is one: `Σ_{c < n} eq(rho, c) V[slot(c, 0)] = Σ_{c < n} eq(rho, c)`
        // (`Succinct.pin_one`, `groups_sum`).
        let sc = batch.next_scale();
        for r0 in l.regions_of(0) {
            if let Some(term) = l.region_term(r0, vec![(0, sc)], &copy_pairs) {
                batch.form.add_term(term);
            }
        }
        batch.claim += sc * l.groups_sum(&copy_pairs);

        // The public bits, packed: chunk `i` of 128 consecutive public slots is pinned to the integer
        // its bits spell, `Σ_c eq(rho, c) Σ_i tau_i Σ_t 2^t V[slot(c, pub_(128 i + t))] =
        // Σ_{c < n} eq(rho, c) Σ_i tau_i chunk_(c, i)`, `tau_i = sc sigma^i`. The circuit makes the
        // public slots bits (`Ed25519.pubBits_bits`, `Secp256k1.pubBits_bits`), and a chunk below
        // `2^128 < p` pinned in the field is pinned as an integer (`Bits.bitsVal_of_packField`).
        if let Some(bits) = self.pub_bits.filter(|_| !self.pub_slots.is_empty()) {
            let sigma = S::sample_transcript(t);
            let sc = batch.next_scale();
            let np = self.pub_slots.len();
            let chunks = np.div_ceil(PACK_BITS);
            let mut tau = Vec::with_capacity(chunks);
            let mut g = sc;
            for _ in 0..chunks {
                tau.push(g);
                g *= sigma;
            }
            let mut pow2 = Vec::with_capacity(PACK_BITS);
            let mut p = S::ONE;
            for _ in 0..PACK_BITS {
                pow2.push(p);
                p = p.double();
            }
            for r in &l.regions {
                let sparse: Vec<(usize, S)> = self
                    .pub_slots
                    .iter()
                    .enumerate()
                    .filter(|&(_, &s)| s >= r.lo && s < r.lo + (1usize << r.log_size))
                    .map(|(j, &s)| (s - r.lo, tau[j / PACK_BITS] * pow2[j % PACK_BITS]))
                    .collect();
                if !sparse.is_empty() {
                    if let Some(term) = l.region_term(r, sparse, &copy_pairs) {
                        batch.form.add_term(term);
                    }
                }
            }
            let eq_rho = eq_table(&rho);
            let t32 = <S::Base as PrimeField>::from_u64(1 << 32);
            let two64 = S::from_base(t32 * t32);
            let mut claim = S::ZERO;
            for (c, copy_bits) in bits.chunks_exact(np).enumerate().take(self.copies) {
                let mut bc = S::ZERO;
                for (chunk, &ti) in copy_bits.chunks(PACK_BITS).zip(&tau) {
                    let (mut lo, mut hi) = (0u64, 0u64);
                    for (t, &b) in chunk.iter().enumerate() {
                        if t < 64 {
                            lo |= (b as u64) << t;
                        } else {
                            hi |= (b as u64) << (t - 64);
                        }
                    }
                    let v = S::from_base(<S::Base as PrimeField>::from_u64(lo)) + two64.mul_base(<S::Base as PrimeField>::from_u64(hi));
                    bc += ti * v;
                }
                claim += eq_rho[c] * bc;
            }
            batch.claim += claim;
        }

        // The chain: per slot pair `j`, `Σ_{c<n} σ^c V[slot(c, ins_j)] − σ Σ_{c<n} σ^c V[slot(c, outs_j)]
        // = init_j − σ^n fin_j` over the committed copies (`Succinct.chain_claim_dense`), each slot's
        // term under `geoPairs σ k` on the copy bits (`prodAt_geoPairs`), and
        // `V[slot(n − 1, outs_j)] = fin_j` under the index pairs of `n − 1` (`last_pin`).
        if let Some((chain, fin)) = self.chain {
            let sigma = S::sample_transcript(t);
            let mut geo = Vec::with_capacity(l.log_copies);
            let mut sq = sigma;
            for _ in 0..l.log_copies {
                geo.push([S::ONE, sq]);
                sq *= sq;
            }
            let (mut sigma_n, mut sq) = (S::ONE, sigma);
            let mut n = self.copies;
            while n > 0 {
                if n & 1 == 1 {
                    sigma_n *= sq;
                }
                sq *= sq;
                n >>= 1;
            }
            let last: Vec<[S; 2]> = index_pairs(self.copies - 1, l.log_copies).collect();
            for ((&si, &so), (&init, &end)) in chain.ins.iter().zip(&chain.outs).zip(chain.init.iter().zip(fin)) {
                let sc = batch.next_scale();
                let (ri_lo, ro_lo) = (l.regions_of(si).next().expect("slot").lo, l.regions_of(so).next().expect("slot").lo);
                for (ri, ro) in l.regions_of(si).zip(l.regions_of(so)) {
                    let (wi, wo) = ((si - ri_lo, sc), (so - ro_lo, -(sc * sigma)));
                    let terms = if ri == ro {
                        vec![l.region_term(ri, vec![wi, wo], &geo)]
                    } else {
                        vec![l.region_term(ri, vec![wi], &geo), l.region_term(ro, vec![wo], &geo)]
                    };
                    for term in terms.into_iter().flatten() {
                        batch.form.add_term(term);
                    }
                }
                let end = S::from_base(end);
                batch.claim += sc * (S::from_base(init) - sigma_n * end);
                let sc = batch.next_scale();
                for ro in l.regions_of(so) {
                    if let Some(term) = l.region_term(ro, vec![(so - ro.lo, sc)], &last) {
                        batch.form.add_term(term);
                    }
                }
                batch.claim += sc * end;
            }
        }
    }
}

/// The prover's and the verifier's phase times, printed to stderr when `SIDECAR_TRACE` is set.
pub(crate) struct Phases {
    last: Option<std::time::Instant>,
    times: Vec<(&'static str, f64)>,
}

impl Phases {
    pub(crate) fn new() -> Self {
        let trace = !cfg!(all(target_arch = "wasm32", target_os = "unknown")) && std::env::var_os("SIDECAR_TRACE").is_some();
        Self { last: trace.then(std::time::Instant::now), times: Vec::new() }
    }
    pub(crate) fn mark(&mut self, name: &'static str) {
        if let Some(last) = self.last.as_mut() {
            let now = std::time::Instant::now();
            self.times.push((name, (now - *last).as_secs_f64() * 1e3));
            *last = now;
        }
    }
    fn print(&self, n: usize, log_deg: usize) {
        self.print_as(|| format!("sidecar prove n={n} log_deg={log_deg}"));
    }
    pub(crate) fn print_as(&self, head: impl FnOnce() -> String) {
        if self.last.is_some() {
            let parts: Vec<String> = self.times.iter().map(|(k, v)| format!("{k} {v:.1} ms")).collect();
            eprintln!("{}: {}", head(), parts.join(" | "));
        }
    }
}

/// Which opening schedule a layout is built for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Opening {
    /// The multi-round batch schedules ([`CircleBaseFoldParams::batch_at`]) at a rate, at any
    /// size: a proof's destination's ([`BatchRate::for_destination`]), or a rate to measure.
    Batch(BatchRate),
    /// The one-round schedules of a single P-256 signature over the circle domain
    /// ([`CircleBaseFoldParams::for_profile`], `log_deg` 12 or 13: the sizes
    /// `Dsig.Crypto.CircleP256` pins).
    OneRound,
}

/// A circuit batch ready to prove: `n` copies under one profile.
pub struct Sidecar<B: PrimeField> {
    pub circuit: QCircuit<B>,
    pub n: usize,
    pub params: CircleBaseFoldParams,
    pub template: Template<B>,
    pub layout: InputLayout,
    pub gkr_mask_base: usize,
    /// The public-bit slots pinned to the verifier's bits: every `pubBits` slot, less the linked
    /// range in linked mode.
    pub pins: Vec<usize>,
    pub(crate) digest: [u8; 32],
    /// Base-field slots per challenge scalar (`S::BASE_SLOTS`) this layout's mask region was
    /// sized for.
    pub(crate) scalar_slots: usize,
    chain: Option<ChainPin<B>>,
    table: Option<(TablePin, TableLayout)>,
    pub(crate) linked: Option<crate::linked::LinkedSlots>,
}

/// A standalone proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SidecarProof<S: Scalar> {
    pub commitment: CircleCommitment,
    pub gkr: QuadGkrProof<S>,
    pub basefold: CircleBaseFoldProof<S>,
    pub table: Option<TableOpening<S>>,
}

impl<S: Scalar> SidecarProof<S> {
    /// The wire form of a proof of `sc`: the root, the GKR proof ([`QuadGkrProof::to_bytes`]), the
    /// opening ([`CircleBaseFoldProof::to_bytes`] at `sc`'s parameters), and under a table pin the
    /// table's root and `T~(zeta)` when the proof commits the table, `u` and the table's opening.
    /// Every length is `sc`'s or written inside a part, so the parts carry no length words.
    pub fn to_bytes<B: PrimeField>(&self, sc: &Sidecar<B>) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len(sc));
        out.extend_from_slice(&self.commitment.root);
        out.extend_from_slice(&self.gkr.to_bytes());
        out.extend_from_slice(&self.basefold.to_bytes(&sc.params));
        if let (Some(t), Some((_, tl))) = (&self.table, &sc.table) {
            if let Some((root, value)) = &t.committed {
                out.extend_from_slice(&root.root);
                value.append_bytes(&mut out);
            }
            t.u.append_bytes(&mut out);
            out.extend_from_slice(&t.opening.to_bytes(&tl.params));
        }
        out
    }

    /// The inverse of [`Self::to_bytes`] for a proof of `sc` that commits its table
    /// ([`Sidecar::verify_committing_table`]) when `commits_table`, or opens one committed before
    /// ([`Sidecar::verify_on_table`]) otherwise; `None` unless `bytes` is exactly one such proof.
    pub fn from_bytes<B: PrimeField>(bytes: &[u8], sc: &Sidecar<B>, commits_table: bool) -> Option<Self>
    where
        S: Scalar<Base = B>,
    {
        let mut rest = bytes;
        let proof = Self::read(&mut rest, sc, commits_table)?;
        rest.is_empty().then_some(proof)
    }

    /// [`Self::from_bytes`] from the front of `input`, which is advanced past the proof.
    pub fn read<B: PrimeField>(input: &mut &[u8], sc: &Sidecar<B>, commits_table: bool) -> Option<Self>
    where
        S: Scalar<Base = B>,
    {
        sc.check_scalar::<S>().ok()?;
        let take = |input: &mut &[u8], n: usize| -> Option<Vec<u8>> {
            let (head, tail) = input.split_at_checked(n)?;
            *input = tail;
            Some(head.to_vec())
        };
        let commitment = CircleCommitment { root: take(input, sc.params.digest_bytes)? };
        let gkr = QuadGkrProof::read_bytes_log_ins(input, sc.template.log_ins())?;
        let basefold = CircleBaseFoldProof::read(input, &sc.params)?;
        let table = match &sc.table {
            None if commits_table => return None,
            None => None,
            Some((_, tl)) => {
                let committed = match commits_table {
                    true => Some((CircleCommitment { root: take(input, tl.params.digest_bytes)? }, S::read_bytes(input)?)),
                    false => None,
                };
                let u = S::read_bytes(input)?;
                Some(TableOpening { committed, u, opening: CircleBaseFoldProof::read(input, &tl.params)? })
            }
        };
        Some(Self { commitment, gkr, basefold, table })
    }

    /// Bytes on the wire for a proof of `sc`: the length of [`Self::to_bytes`].
    pub fn byte_len<B: PrimeField>(&self, sc: &Sidecar<B>) -> usize {
        let table = match (&self.table, &sc.table) {
            (Some(t), Some((_, tl))) => {
                t.committed.as_ref().map_or(0, |(r, _)| r.root.len() + S::BYTES)
                    + S::BYTES
                    + t.opening.to_bytes(&tl.params).len()
            }
            _ => 0,
        };
        self.commitment.root.len() + self.gkr.to_bytes().len() + self.basefold.to_bytes(&sc.params).len() + table
    }
}

impl<B: PrimeField> Sidecar<B> {
    /// Lay out `n` copies of `circuit` (from its `QCR1` bytes) at `profile`, choosing the smallest
    /// `log_deg` whose pads and the GKR masks of scalar field `S` fit below the copies' regions. The
    /// opening is the multi-round batch schedule at `rate`: the proof's [`crate::Destination`]
    /// ([`CircleBaseFoldParams::batch`], checked in Lean by `Dsig.Crypto.EcfftSchedules` for every
    /// admitted size) or, to measure, a [`BatchRate`].
    pub fn new<S: Scalar<Base = B>>(
        qcr1: &[u8],
        n: usize,
        profile: CircleP256Profile,
        rate: impl Into<BatchRate>,
    ) -> Result<Self, SidecarError> {
        Self::build::<S>(qcr1, n, profile, false, Opening::Batch(rate.into()))
    }

    /// One copy of `circuit` over the circle domain with the one-round opening
    /// ([`Opening::OneRound`]): the layout of a single P-256 signature.
    pub fn one_round<S: Scalar<Base = B>>(qcr1: &[u8], profile: CircleP256Profile) -> Result<Self, SidecarError> {
        Self::build::<S>(qcr1, 1, profile, false, Opening::OneRound)
    }

    /// [`Self::new`], with room below the copies' regions for the MAC link's mask bits and masks
    /// when `linked`.
    pub(crate) fn build<S: Scalar<Base = B>>(
        qcr1: &[u8],
        n: usize,
        profile: CircleP256Profile,
        linked: bool,
        opening: Opening,
    ) -> Result<Self, SidecarError> {
        if n == 0 {
            return Err(SidecarError::Layout);
        }
        // The profile and the challenge field are separate arguments, and Lean checks each profile's
        // schedules for one pairing: `Standard128` with challenges in the quadratic extension
        // (`Dsig.Crypto.CircleP256.standard128Standalone`, `extDeg := 2`, which
        // `EcfftSchedules.batch128` inherits). `Standard128` over the base field would be a proof no
        // checked schedule describes, so no layout is built for it.
        profile.check_scalar::<S>().map_err(|_| SidecarError::Layout)?;
        let circuit = QCircuit::<B>::from_bytes(qcr1).map_err(|_| SidecarError::Layout)?;
        if !circuit.pub_bits_are_constrained_bool() {
            return Err(SidecarError::Layout);
        }
        let digest = keccak256(qcr1);
        let template = circuit.compile().stacked(n);
        let (log_block, log_copies) = (circuit.log_block(), template.log_copies());
        let sizes = match opening {
            Opening::Batch(_) => 12..=26,
            Opening::OneRound => 12..=13,
        };
        for log_deg in sizes {
            let Some(layout) = InputLayout::new(circuit.in_size, log_block, log_copies, n, log_deg) else { continue };
            let params = match opening {
                Opening::Batch(rate) => CircleBaseFoldParams::batch_at(profile, log_deg, rate),
                Opening::OneRound => CircleBaseFoldParams::for_profile(profile, log_deg),
            };
            let gkr_mask_base = params.pad_slots();
            let masks = MaskLayout::compute_from_log_ins::<S>(template.log_ins(), gkr_mask_base);
            let below = gkr_mask_base + masks.total_base_slots;
            let link = (circuit.link_start, circuit.link_count);
            let linked = match linked {
                true => Some(crate::linked::LinkedSlots::new::<S>(below, n, log_block, log_copies, link, opening, profile)?),
                false => None,
            };
            if linked.as_ref().map_or(below, |l| l.end(below)) <= layout.lowest() {
                params.validate_for_scalar::<S>()?;
                if B::fold_depth(params.log_domain()) < log_deg {
                    return Err(SidecarError::Layout);
                }
                let pins = match &linked {
                    Some(_) => {
                        let range = circuit.link_start..circuit.link_start + circuit.link_count;
                        circuit.pub_bits.iter().copied().filter(|s| !range.contains(s)).collect()
                    }
                    None => circuit.pub_bits.clone(),
                };
                return Ok(Self {
                    circuit,
                    n,
                    params,
                    template,
                    layout,
                    gkr_mask_base,
                    pins,
                    digest,
                    scalar_slots: S::BASE_SLOTS,
                    chain: None,
                    table: None,
                    linked,
                });
            }
        }
        Err(SidecarError::Layout)
    }

    /// Carry `chain` from each copy to the next. Its slots must be distinct, in `1 .. inSize`, and
    /// not public-bit slots; `ins`, `outs` and `init` the same nonzero length.
    pub fn with_chain(mut self, chain: ChainPin<B>) -> Result<Self, SidecarError> {
        let m = chain.ins.len();
        let mut slots: Vec<usize> = chain.ins.iter().chain(&chain.outs).copied().collect();
        slots.sort_unstable();
        slots.dedup();
        if m == 0
            || chain.outs.len() != m
            || chain.init.len() != m
            || slots.len() != 2 * m
            || slots.iter().any(|&s| s == 0 || s >= self.circuit.in_size || self.circuit.pub_bits.contains(&s))
        {
            return Err(SidecarError::Layout);
        }
        self.chain = Some(chain);
        Ok(self)
    }

    pub fn chain(&self) -> Option<&ChainPin<B>> {
        self.chain.as_ref()
    }

    /// Hold a table at `pin.slots` ([`TablePin`]): distinct slots in `1 .. inSize`, under a batch
    /// opening. The table is opened at this proof's profile and rate.
    pub fn with_table(mut self, pin: TablePin) -> Result<Self, SidecarError> {
        let mut slots = pin.slots.clone();
        slots.sort_unstable();
        slots.dedup();
        let rate = BatchRate::from_inverse(1usize << self.params.log_inv_rate);
        if slots.is_empty() || slots.len() != pin.slots.len() || slots.iter().any(|&s| s == 0 || s >= self.circuit.in_size) {
            return Err(SidecarError::Layout);
        }
        let (Some(rate), false) = (rate, self.linked.is_some()) else { return Err(SidecarError::Layout) };
        let tl = TableLayout::new::<B>(pin.slots.len(), self.layout.log_copies, self.params.profile, rate)?;
        self.table = Some((pin, tl));
        Ok(self)
    }

    pub fn table_layout(&self) -> Option<&TableLayout> {
        self.table.as_ref().map(|(_, tl)| tl)
    }

    /// Enforce that `S` satisfies the profile's extension-degree requirement and matches the
    /// scalar slot width this layout's mask region was sized for.
    pub(crate) fn check_scalar<S: Scalar<Base = B>>(&self) -> Result<(), SidecarError> {
        self.params.profile.check_scalar::<S>()?;
        if S::BASE_SLOTS != self.scalar_slots {
            return Err(SidecarError::Layout);
        }
        Ok(())
    }

    /// The chain's end values must match its slot count (none without a chain).
    fn check_fin(&self, fin: &[B]) -> Result<(), SidecarError> {
        if fin.len() != self.chain.as_ref().map_or(0, |ch| ch.outs.len()) {
            return Err(SidecarError::PublicInput("chain end value count"));
        }
        Ok(())
    }

    pub(crate) fn transcript(&self, pub_bits: &[bool], fin: &[B]) -> Transcript {
        let mut t = Transcript::with_domain(b"dsig-sidecar/qcir/v2", self.params.profile.name().as_bytes());
        t.absorb(b"circuit", &self.digest);
        t.absorb(b"copies", &(self.n as u64).to_le_bytes());
        t.absorb(b"linked", &[self.linked.is_some() as u8]);
        let mut packed = vec![0u8; pub_bits.len().div_ceil(8)];
        for (i, &b) in pub_bits.iter().enumerate() {
            packed[i / 8] |= (b as u8) << (i % 8);
        }
        t.absorb(b"public", &packed);
        if let Some(chain) = &self.chain {
            let slots: Vec<u8> = chain.ins.iter().chain(&chain.outs).flat_map(|&s| (s as u32).to_le_bytes()).collect();
            t.absorb(b"chain slots", &slots);
            let field_bytes = |vs: &[B]| {
                let mut out = vec![0u8; vs.len() * B::BYTES];
                for (v, chunk) in vs.iter().zip(out.chunks_exact_mut(B::BYTES)) {
                    v.write_le(chunk);
                }
                out
            };
            t.absorb(b"chain init", &field_bytes(&chain.init));
            t.absorb(b"chain fin", &field_bytes(fin));
        }
        if let Some((pin, _)) = &self.table {
            let slots: Vec<u8> = pin.slots.iter().flat_map(|&s| (s as u32).to_le_bytes()).collect();
            t.absorb(b"table slots", &slots);
        }
        t
    }

    pub(crate) fn input_map<'a>(&'a self, pub_bits: &'a [bool], fin: &'a [B]) -> SidecarInput<'a, B> {
        SidecarInput {
            layout: &self.layout,
            copies: self.n,
            pub_slots: &self.pins,
            pub_bits: Some(pub_bits),
            chain: self.chain.as_ref().map(|ch| (ch, fin)),
        }
    }

    /// The committed vector `V_D` (pads from `rng`, masks not yet written) and the GKR's input
    /// layer, for `copies` (each the copy's slots `1 .. inSize`) and the chain's end values `fin`
    /// (empty without a chain). With a chain, the copies must link (copy 0's ins are `init`, each
    /// copy's ins the previous copy's outs, copy `n − 1`'s outs `fin`). The GKR's input also holds
    /// the blocks past `n`, each the padding block (slot 0 one, the chain's slots `fin`), which `V_D`
    /// does not hold (`Succinct.input_claim`).
    pub fn input(&self, copies: &[Vec<B>], fin: &[B], rng: &mut XofRng) -> Result<(Vec<B>, Vec<B>), SidecarError> {
        let c = &self.circuit;
        if copies.len() != self.n || copies.iter().any(|v| v.len() + 1 != c.in_size) {
            return Err(SidecarError::Witness("copy count or slot count"));
        }
        for slots in copies {
            for &s in &self.pins {
                let v = slots[s - 1];
                if v != B::ZERO && v != B::ONE {
                    return Err(SidecarError::Witness("a public slot is not a bit"));
                }
            }
        }
        self.check_fin(fin)?;
        if let Some(chain) = &self.chain {
            let at = |copy: usize, s: usize| copies[copy][s - 1];
            for (j, (&si, &so)) in chain.ins.iter().zip(&chain.outs).enumerate() {
                if at(0, si) != chain.init[j] {
                    return Err(SidecarError::Witness("chain start differs from init"));
                }
                if (1..self.n).any(|i| at(i, si) != at(i - 1, so)) {
                    return Err(SidecarError::Witness("chain link broken"));
                }
                if at(self.n - 1, so) != fin[j] {
                    return Err(SidecarError::Witness("chain end differs from fin"));
                }
            }
        }
        let l = &self.layout;
        let mut v_d = par::fill_vec(1usize << l.log_len, B::ZERO, 1 << 14, |_, _| {});
        for pad in &mut v_d[..self.params.pad_slots()] {
            *pad = B::sample_rng(rng);
        }
        // The GKR's input: every block, the padding blocks' slot 0 one and chain slots `fin`.
        let block = 1usize << l.log_block;
        let v_in = par::fill_vec_aligned(block << l.log_copies, B::ZERO, block, 1, |off, part| {
            for (i, blk) in part.chunks_exact_mut(block).enumerate() {
                blk[0] = B::ONE;
                if let Some(slots) = copies.get(off / block + i) {
                    blk[1..1 + slots.len()].copy_from_slice(slots);
                } else if let Some(chain) = &self.chain {
                    for (&s, &v) in chain.ins.iter().chain(&chain.outs).zip(fin.iter().chain(fin)) {
                        blk[s] = v;
                    }
                }
            }
        });
        // `V_D`: each region's slots of the copies it holds.
        for r in &l.regions {
            let w = (1usize << r.log_size).min(c.in_size - r.lo);
            let size = 1usize << r.log_size;
            par::for_each_aligned_chunk_mut(&mut v_d[r.base..r.base + (size << r.log_group)], size, (1usize << 12).div_ceil(size), |off, part| {
                for (i, dst) in part.chunks_exact_mut(size).enumerate() {
                    let src = ((r.c0 + off / size + i) << l.log_block) + r.lo;
                    dst[..w].copy_from_slice(&v_in[src..src + w]);
                }
            });
        }
        Ok((v_d, v_in))
    }

    /// The public bits of every copy, in the order the verifier pins them ([`Self::pins`]).
    pub fn public_bits(&self, copies: &[Vec<B>]) -> Vec<bool> {
        let mut out = Vec::with_capacity(self.n * self.pins.len());
        for slots in copies {
            for &s in &self.pins {
                out.push(slots[s - 1] == B::ONE);
            }
        }
        out
    }

    /// [`Self::prove_chained`] for a batch without a chain.
    pub fn prove<S: Scalar<Base = B>>(
        &self,
        copies: &[Vec<B>],
        rng: &mut XofRng,
    ) -> Result<(Vec<bool>, SidecarProof<S>), SidecarError> {
        self.prove_chained(copies, &[], rng)
    }

    /// Prove `copies`, with the chain's end values `fin` (empty without a chain); returns the
    /// public bits the verifier needs.
    pub fn prove_chained<S: Scalar<Base = B>>(
        &self,
        copies: &[Vec<B>],
        fin: &[B],
        rng: &mut XofRng,
    ) -> Result<(Vec<bool>, SidecarProof<S>), SidecarError> {
        let (pub_bits, proof, _) = self.prove_inner(copies, fin, TableMode::Off, rng)?;
        Ok((pub_bits, proof))
    }

    /// Prove `copies` and commit the table they hold ([`TablePin`]); returns the public bits, the
    /// proof and the committed table, which later proofs open ([`Self::prove_on_table`]).
    pub fn prove_committing_table<S: Scalar<Base = B>>(
        &self,
        copies: &[Vec<B>],
        fin: &[B],
        rng: &mut XofRng,
    ) -> Result<(Vec<bool>, SidecarProof<S>, TableState<S>), SidecarError> {
        let (pub_bits, proof, table) = self.prove_inner(copies, fin, TableMode::Commit, rng)?;
        Ok((pub_bits, proof, table.ok_or(SidecarError::Layout)?))
    }

    /// Prove `copies` holding the rows of the table `table` committed by an earlier proof.
    pub fn prove_on_table<S: Scalar<Base = B>>(
        &self,
        copies: &[Vec<B>],
        fin: &[B],
        table: &TableState<S>,
        rng: &mut XofRng,
    ) -> Result<(Vec<bool>, SidecarProof<S>), SidecarError> {
        let (pub_bits, proof, _) = self.prove_inner(copies, fin, TableMode::Open(table), rng)?;
        Ok((pub_bits, proof))
    }

    /// The table pin's challenges after the GKR: `rho` over the copy bits and the powers of `gamma`.
    fn table_challenges<S: Scalar<Base = B>>(&self, t: &mut Transcript) -> (Vec<S>, Vec<S>) {
        let (pin, tl) = self.table.as_ref().expect("a table");
        let rho: Vec<S> = (0..tl.log_copies).map(|_| S::sample_transcript(t)).collect();
        let gamma = S::sample_transcript(t);
        let mut gpow = Vec::with_capacity(pin.slots.len());
        let mut g = S::ONE;
        for _ in &pin.slots {
            gpow.push(g);
            g *= gamma;
        }
        (rho, gpow)
    }

    /// `lambda Σ_c eq(rho, c) Σ_j γ^j V[slot(c, slots_j)] = lambda u`, added to the input's claim.
    fn add_table_rows<S: Scalar<Base = B>>(&self, lin: &mut FinalLinearClaim<S>, rho: &[S], gpow: &[S], u: S, lambda: S) {
        let (pin, _) = self.table.as_ref().expect("a table");
        let l = &self.layout;
        let copy_pairs: Vec<[S; 2]> = eq_pairs(rho).collect();
        for (&s, &g) in pin.slots.iter().zip(gpow) {
            for r in l.regions_of(s) {
                if let Some(term) = l.region_term(r, vec![(s - r.lo, lambda * g)], &copy_pairs) {
                    lin.form.add_term(term);
                }
            }
        }
        lin.claim += lambda * u;
    }

    /// The table's claim: `Σ_c eq(rho, c) Σ_j γ^j T[c, j] + mu T~(zeta) = u + mu value`.
    fn table_form<S: Scalar<Base = B>>(&self, rho: &[S], gpow: &[S], zeta: &[S], mu: S) -> LinearForm<S> {
        let (_, tl) = self.table.as_ref().expect("a table");
        let mut form = LinearForm::new(tl.params.log_deg);
        tl.add_rows(&mut form, rho, gpow);
        form.add_eq(mu, zeta);
        form
    }

    fn prove_inner<S: Scalar<Base = B>>(
        &self,
        copies: &[Vec<B>],
        fin: &[B],
        mode: TableMode<'_, S>,
        rng: &mut XofRng,
    ) -> Result<(Vec<bool>, SidecarProof<S>, Option<TableState<S>>), SidecarError> {
        self.check_scalar::<S>()?;
        if self.linked.is_some() || self.table.is_some() == matches!(mode, TableMode::Off) {
            return Err(SidecarError::Layout);
        }
        let mut phase = Phases::new();
        let (mut v_d, v_in) = self.input(copies, fin, rng)?;
        let pub_bits = self.public_bits(copies);
        let masks =
            QuadGkrMasks::<S>::sample_and_write_log_ins(self.template.log_ins(), self.gkr_mask_base, &mut v_d, rng)?;
        phase.mark("input");
        let _reservation = match crate::accel::active() {
            Some(accel) => Some(self.reserve_device::<S>(&*accel, &mode)?),
            None => None,
        };
        let (commitment, state) = basefold::commit::<S>(&self.params, v_d, rng)?;
        phase.mark("commit");
        let mut t = self.transcript(&pub_bits, fin);
        t.absorb(b"root", &commitment.root);
        // The table: committed here, or the one an earlier proof committed.
        let mut committed = None;
        let table: Option<(TableCommitment<S>, &CircleProverState<S>)> = match &mode {
            TableMode::Off => None,
            TableMode::Commit => {
                let (pin, tl) = self.table.as_ref().expect("a table");
                let mut t_vec = vec![B::ZERO; 1usize << tl.params.log_deg];
                for pad in &mut t_vec[..tl.params.pad_slots()] {
                    *pad = B::sample_rng(rng);
                }
                // Rows past the committed copies are zero: the input's side of the claim sums over
                // `c < n` only.
                for c in 0..self.n {
                    for (j, &s) in pin.slots.iter().enumerate() {
                        t_vec[tl.slot(c, j)] = v_in[(c << self.layout.log_block) + s];
                    }
                }
                let (root, st) = basefold::commit::<S>(&tl.params, t_vec, rng)?;
                t.absorb(b"table root", &root.root);
                let zeta: Vec<S> = (0..tl.params.log_deg).map(|_| S::sample_transcript(&mut t)).collect();
                let eq = eq_table(&zeta);
                let mut acc = S::wide_zero();
                for (&w, &v) in eq.iter().zip(&st.coeffs) {
                    S::wide_add_prod_base(&mut acc, w, v);
                }
                let value = S::wide_reduce(acc);
                S::absorb_slice(&mut t, b"table value", &[value]);
                committed = Some(TableState {
                    commitment: TableCommitment { root, zeta, value, rows: self.n, cols: pin.slots.len() },
                    state: st,
                });
                None
            }
            TableMode::Open(ts) => {
                let (pin, tl) = self.table.as_ref().expect("a table");
                if ts.commitment.rows != self.n
                    || ts.commitment.cols != pin.slots.len()
                    || ts.commitment.zeta.len() != tl.params.log_deg
                    || ts.commitment.root.root.len() != tl.params.digest_bytes
                {
                    return Err(SidecarError::PublicInput("table commitment"));
                }
                Self::absorb_table(&mut t, &ts.commitment);
                Some((ts.commitment.clone(), &ts.state))
            }
        };
        let table = table.or_else(|| committed.as_ref().map(|ts| (ts.commitment.clone(), &ts.state)));
        let z1 = B::sample_transcript(&mut t);
        let z2 = B::sample_transcript(&mut t);
        let (z1p, z2p) = build_z_powers(self.template.num_checks(), z1, z2);
        let layers = make_layer_views(&self.template, &z1p, &z2p);
        let (gkr, mut lin) = match quad_gkr::prove_layers(&self.input_map(&pub_bits, fin), &layers, v_in, &masks, &mut t) {
            Err(GkrError::NonZeroOutput) => return Err(SidecarError::Witness("the circuit does not hold on this witness")),
            r => r?,
        };
        phase.mark("gkr");
        let mut table_parts = None;
        if let Some((tc, tst)) = &table {
            let (rho, gpow) = self.table_challenges::<S>(&mut t);
            let eq_rho = eq_table(&rho);
            let (_, tl) = self.table.as_ref().expect("a table");
            let mut acc = S::wide_zero();
            for (c, &e) in eq_rho.iter().enumerate() {
                for (j, &g) in gpow.iter().enumerate() {
                    S::wide_add_prod_base(&mut acc, e * g, tst.coeffs[tl.slot(c, j)]);
                }
            }
            let u = S::wide_reduce(acc);
            S::absorb_slice(&mut t, b"table u", &[u]);
            let lambda = S::sample_transcript(&mut t);
            self.add_table_rows(&mut lin, &rho, &gpow, u, lambda);
            table_parts = Some((tc.clone(), *tst, rho, gpow, u));
        }
        phase.mark("table claim");
        let bf = basefold::open_form(&state, &lin.form, lin.claim, &mut t)?;
        phase.mark("open");
        let table_opening = match table_parts {
            None => None,
            Some((tc, tst, rho, gpow, u)) => {
                let mu = S::sample_transcript(&mut t);
                let form = self.table_form(&rho, &gpow, &tc.zeta, mu);
                let opening = basefold::open_form(tst, &form, u + mu * tc.value, &mut t)?;
                phase.mark("table");
                let committed = matches!(mode, TableMode::Commit).then(|| (tc.root.clone(), tc.value));
                Some(TableOpening { committed, u, opening })
            }
        };
        phase.print(self.n, self.params.log_deg);
        Ok((pub_bits, SidecarProof { commitment, gkr, basefold: bf, table: table_opening }, committed))
    }

    /// Reserve on `accel` the device memory of one proof ([`Self::prove_inner`]) before its device
    /// work starts. The proof holds its batch's codeword (and a table's it commits) to its end;
    /// beside them it runs, one after another, the table's commitment, the GKR's session, the
    /// batch's opening and the table's opening. Its domains are shared with every other proof.
    fn reserve_device<S: Scalar<Base = B>>(&self, accel: &dyn SidecarAccelerator, mode: &TableMode<'_, S>) -> Result<Box<dyn std::any::Any>, SidecarError> {
        let err = |e: String| SidecarError::BaseFold(BaseFoldError::Accelerator(e));
        let field = B::device_field().ok_or_else(|| err("a field without device kernels".into()))?;
        let (batch, open_batch) = basefold::device_bytes::<S>(accel, &self.params)?;
        let table = match (mode, &self.table) {
            (TableMode::Off, _) | (_, None) => None,
            (_, Some((_, tl))) => Some((tl, basefold::device_bytes::<S>(accel, &tl.params)?)),
        };
        let (table_peak, table_resident, open_table) = match (mode, &table) {
            (TableMode::Commit, Some((_, (c, open)))) => (c.peak, c.resident, *open),
            (TableMode::Open(_), Some((_, (_, open)))) => (0, 0, *open),
            _ => (0, 0, 0),
        };
        let zeros = vec![B::ZERO; self.template.num_checks()];
        let layers = make_layer_views(&self.template, &zeros, &zeros);
        let wiring: Vec<quad_gkr::OwnedWiring> = layers.iter().map(|l| l.device_wiring()).collect::<Result<_, _>>()?;
        let job = GkrJob {
            field,
            copies: self.template.copies(),
            log_copies: self.template.log_copies(),
            layers: wiring.iter().map(quad_gkr::OwnedWiring::view).collect(),
            input: &[],
        };
        let gkr = accel.gkr_bytes(&job).map_err(err)?;
        let own = batch.peak.max(batch.resident + table_peak).max(batch.resident + table_resident + gkr.max(open_batch).max(open_table));
        let mut domains = vec![basefold::device_domain::<B>(&self.params)?];
        if let Some((tl, _)) = table {
            domains.push(basefold::device_domain::<B>(&tl.params)?);
        }
        let phase = match (mode, field.name) {
            (TableMode::Commit, _) => "sidecar proof committing a table",
            (TableMode::Open(_), _) => "sidecar proof on a table",
            (TableMode::Off, "2^255-19") => "sidecar proof over 2^255-19",
            (TableMode::Off, "bls12-381") => "sidecar proof over bls12-381",
            (TableMode::Off, _) => "sidecar proof",
        };
        accel.reserve(phase, &field, own, &domains.iter().collect::<Vec<_>>()).map_err(err)
    }

    /// A table committed by an earlier proof, as a later proof's transcript binds it.
    fn absorb_table<S: Scalar>(t: &mut Transcript, tc: &TableCommitment<S>) {
        t.absorb(b"table root", &tc.root.root);
        S::absorb_slice(t, b"table zeta", &tc.zeta);
        S::absorb_slice(t, b"table value", &[tc.value]);
    }

    /// [`Self::verify_chained`] for a batch without a chain.
    pub fn verify<S: Scalar<Base = B>>(&self, pub_bits: &[bool], proof: &SidecarProof<S>) -> Result<(), SidecarError> {
        self.verify_chained(pub_bits, &[], proof)
    }

    /// Verify a proof against the public bits and the chain's end values `fin` (empty without a
    /// chain).
    pub fn verify_chained<S: Scalar<Base = B>>(
        &self,
        pub_bits: &[bool],
        fin: &[B],
        proof: &SidecarProof<S>,
    ) -> Result<(), SidecarError> {
        self.verify_inner(pub_bits, fin, TableCheck::Off, proof).map(|_| ())
    }

    /// Verify a proof that commits its table; returns the table's commitment, which later proofs
    /// are verified against ([`Self::verify_on_table`]).
    pub fn verify_committing_table<S: Scalar<Base = B>>(
        &self,
        pub_bits: &[bool],
        fin: &[B],
        proof: &SidecarProof<S>,
    ) -> Result<TableCommitment<S>, SidecarError> {
        self.verify_inner(pub_bits, fin, TableCheck::Commit, proof)?.ok_or(SidecarError::Layout)
    }

    /// Verify a proof whose copies hold the rows of the committed table `table`.
    pub fn verify_on_table<S: Scalar<Base = B>>(
        &self,
        pub_bits: &[bool],
        fin: &[B],
        table: &TableCommitment<S>,
        proof: &SidecarProof<S>,
    ) -> Result<(), SidecarError> {
        self.verify_inner(pub_bits, fin, TableCheck::Open(table), proof).map(|_| ())
    }

    fn verify_inner<S: Scalar<Base = B>>(
        &self,
        pub_bits: &[bool],
        fin: &[B],
        check: TableCheck<'_, S>,
        proof: &SidecarProof<S>,
    ) -> Result<Option<TableCommitment<S>>, SidecarError> {
        self.check_scalar::<S>()?;
        if pub_bits.len() != self.n * self.pins.len() {
            return Err(SidecarError::PublicInput("public bit count"));
        }
        if self.linked.is_some() || self.table.is_some() == matches!(check, TableCheck::Off) {
            return Err(SidecarError::Layout);
        }
        let mut phase = Phases::new();
        self.check_fin(fin)?;
        let mut t = self.transcript(pub_bits, fin);
        t.absorb(b"root", &proof.commitment.root);
        let table = match (&check, &proof.table) {
            (TableCheck::Off, None) => None,
            (TableCheck::Commit, Some(TableOpening { committed: Some((root, value)), .. })) => {
                let (pin, tl) = self.table.as_ref().expect("a table");
                if root.root.len() != tl.params.digest_bytes {
                    return Err(SidecarError::PublicInput("table root"));
                }
                t.absorb(b"table root", &root.root);
                let zeta: Vec<S> = (0..tl.params.log_deg).map(|_| S::sample_transcript(&mut t)).collect();
                S::absorb_slice(&mut t, b"table value", &[*value]);
                Some(TableCommitment { root: root.clone(), zeta, value: *value, rows: self.n, cols: pin.slots.len() })
            }
            (TableCheck::Open(tc), Some(TableOpening { committed: None, .. })) => {
                let (pin, tl) = self.table.as_ref().expect("a table");
                if tc.rows != self.n
                    || tc.cols != pin.slots.len()
                    || tc.zeta.len() != tl.params.log_deg
                    || tc.root.root.len() != tl.params.digest_bytes
                {
                    return Err(SidecarError::PublicInput("table commitment"));
                }
                Self::absorb_table(&mut t, tc);
                Some((*tc).clone())
            }
            _ => return Err(SidecarError::PublicInput("table opening")),
        };
        let z1 = B::sample_transcript(&mut t);
        let z2 = B::sample_transcript(&mut t);
        let (z1p, z2p) = build_z_powers(self.template.num_checks(), z1, z2);
        let layers = make_layer_views(&self.template, &z1p, &z2p);
        phase.mark("statement and layers");
        let mut lin =
            quad_gkr::verify_layers(&self.input_map(pub_bits, fin), &layers, self.gkr_mask_base, &proof.gkr, &mut t)?;
        phase.mark("gkr");
        let mut table_parts = None;
        if let (Some(tc), Some(to)) = (&table, &proof.table) {
            let (rho, gpow) = self.table_challenges::<S>(&mut t);
            S::absorb_slice(&mut t, b"table u", &[to.u]);
            let lambda = S::sample_transcript(&mut t);
            self.add_table_rows(&mut lin, &rho, &gpow, to.u, lambda);
            table_parts = Some((tc, to, rho, gpow));
        }
        phase.mark("table rows");
        basefold::verify(&self.params, &proof.commitment, &lin.form, lin.claim, &proof.basefold, &mut t)?;
        phase.mark("open");
        if let Some((tc, to, rho, gpow)) = table_parts {
            let (_, tl) = self.table.as_ref().expect("a table");
            let mu = S::sample_transcript(&mut t);
            let form = self.table_form(&rho, &gpow, &tc.zeta, mu);
            phase.mark("table form");
            basefold::verify(&tl.params, &tc.root, &form, to.u + mu * tc.value, &to.opening, &mut t)?;
            phase.mark("table open");
        }
        phase.print_as(|| format!("sidecar verify n={} log_deg={}", self.n, self.params.log_deg));
        Ok(match check {
            TableCheck::Commit => table,
            _ => None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Destination;
    use crate::fields::{Fp25519, Fp25519Ext2};
    use crate::qcir::tests::{flat_toy_bytes, toy_bytes};

    /// Every committed copy's slot lands on its own committed slot above the pads and masks, each
    /// region aligned to its size (`Succinct.regions_ok`), and the form of `V_in~(u)` on `V_D` plus
    /// the part `add_eval` returns for the padding blocks is the extension of the whole input layer,
    /// whose blocks past the copies are the padding block (`Succinct.input_claim`).
    #[test]
    fn input_layout_places_every_copy_slot_once_and_its_form_reads_the_virtual_input() {
        let (in_size, b, k, l) = (13usize, 4usize, 3usize, 8usize);
        let fin = Fp25519::from_u64(77);
        let chain = ChainPin { ins: vec![1], outs: vec![3], init: vec![Fp25519::from_u64(5)] };
        for copies in [8usize, 5, 3, 1] {
            let layout = InputLayout::new(in_size, b, k, copies, l).unwrap();
            assert_eq!(layout.regions.len(), 3 * copies.count_ones() as usize);
            for r in &layout.regions {
                assert_eq!(r.base % (1 << (r.log_size + r.log_group)), 0);
            }
            let mut seen = vec![false; 1 << l];
            for c in 0..copies {
                for s in 0..in_size {
                    let j = layout.slot(c, s);
                    assert!(j >= layout.lowest() && !seen[j]);
                    seen[j] = true;
                }
            }
            assert_eq!(layout.lowest(), (1 << l) - in_size * copies);
            let mut rng = XofRng::from_seed([0x4d; 32]);
            let v_d: Vec<Fp25519> = (0..1 << l).map(|_| <Fp25519 as PrimeField>::sample_rng(&mut rng)).collect();
            let mut v_in = vec![Fp25519::ZERO; 1 << (b + k)];
            for c in 0..1 << k {
                if c < copies {
                    for s in 0..in_size {
                        v_in[(c << b) + s] = v_d[layout.slot(c, s)];
                    }
                } else {
                    v_in[c << b] = Fp25519::ONE;
                    v_in[(c << b) + 1] = fin;
                    v_in[(c << b) + 3] = fin;
                }
            }
            let u: Vec<Fp25519Ext2> = (0..b + k).map(|_| Fp25519Ext2::sample_rng(&mut rng)).collect();
            let fins = [fin];
            let map = SidecarInput::<Fp25519> {
                layout: &layout,
                copies,
                pub_slots: &[],
                pub_bits: None,
                chain: Some((&chain, &fins)),
            };
            let mut form = LinearForm::new(l);
            let known = map.add_eval(&u, Fp25519Ext2::ONE, &mut form);
            let mut want = Fp25519Ext2::ZERO;
            for (i, &v) in v_in.iter().enumerate() {
                want += eq_at(&u, i).mul_base(v);
            }
            assert_eq!(form.eval_dense(&v_d) + known, want, "copies {copies}");
        }
    }

    /// The toy (depth 2) and the depth-1 toy, each with copies `x = 2, y = 3` (and `w = 6`).
    fn roundtrip<S: Scalar<Base = Fp25519>>(profile: CircleP256Profile) {
        for (bytes, slots) in [(toy_bytes(), vec![2, 3]), (flat_toy_bytes(), vec![2, 3, 6])] {
            roundtrip_one::<S>(&bytes, &slots, profile);
        }
    }

    fn roundtrip_one<S: Scalar<Base = Fp25519>>(bytes: &[u8], slots: &[u64], profile: CircleP256Profile) {
        for (n, dest) in [(1, Destination::Chain), (5, Destination::Offchain), (8, Destination::Chain), (8, Destination::Offchain)] {
            let sc = Sidecar::<Fp25519>::new::<S>(bytes, n, profile, dest).unwrap();
            let copies: Vec<Vec<Fp25519>> = (0..n).map(|_| slots.iter().map(|&v| Fp25519::from_u64(v)).collect()).collect();
            let mut rng = XofRng::from_seed([0x5c; 32]);
            let (pubs, proof) = sc.prove::<S>(&copies, &mut rng).unwrap();
            sc.verify(&pubs, &proof).unwrap();
            // The wire form is `byte_len` long, decodes to the proof and back to the same bytes;
            // one byte more or less, or a table opening asked of a layout with none, is refused.
            let wire = proof.to_bytes(&sc);
            assert_eq!(wire.len(), proof.byte_len(&sc));
            let back = SidecarProof::<S>::from_bytes(&wire, &sc, false).unwrap();
            assert_eq!((&back, back.to_bytes(&sc)), (&proof, wire.clone()));
            assert!(SidecarProof::<S>::from_bytes(&[&wire[..], &[0]].concat(), &sc, false).is_none());
            assert!(SidecarProof::<S>::from_bytes(&wire[..wire.len() - 1], &sc, false).is_none());
            assert!(SidecarProof::<S>::from_bytes(&wire, &sc, true).is_none());
            let mut bad = copies.clone();
            bad[n - 1][1] = Fp25519::from_u64(4);
            assert!(matches!(sc.prove::<S>(&bad, &mut rng), Err(SidecarError::Witness(_))));
        }
    }

    #[test]
    fn qcr1_sidecar_roundtrip_over_ecfft_25519() {
        roundtrip::<Fp25519>(CircleP256Profile::Everyday80);
        roundtrip::<Fp25519Ext2>(CircleP256Profile::Standard128);
    }

    /// `Standard128` lays out only with challenges in the quadratic extension, the pairing its
    /// schedules are checked for; with the base field as the challenge field there is no layout,
    /// whatever the opening.
    #[test]
    fn standard128_has_no_layout_over_base_field_challenges() {
        let bytes = toy_bytes();
        let profile = CircleP256Profile::Standard128;
        assert!(matches!(Sidecar::<Fp25519>::new::<Fp25519>(&bytes, 1, profile, Destination::Offchain), Err(SidecarError::Layout)));
        assert!(matches!(Sidecar::<Fp25519>::new::<Fp25519>(&bytes, 5, profile, Destination::Chain), Err(SidecarError::Layout)));
        assert!(matches!(Sidecar::<Fp25519>::one_round::<Fp25519>(&bytes, profile), Err(SidecarError::Layout)));
        let sc128 = Sidecar::<Fp25519>::new::<Fp25519Ext2>(&bytes, 1, profile, Destination::Offchain).unwrap();
        let sc80 = Sidecar::<Fp25519>::new::<Fp25519>(&bytes, 1, CircleP256Profile::Everyday80, Destination::Offchain).unwrap();
        // Cross-call mismatch on an erased `Sidecar<B>` is also refused: a `Standard128` layout
        // built for `Fp25519Ext2` refuses `prove::<Fp25519>` and `verify::<Fp25519>`, and an
        // `Everyday80` layout built for `Fp25519` refuses `prove::<Fp25519Ext2>`.
        let copies = vec![vec![Fp25519::from_u64(2), Fp25519::from_u64(3)]];
        let mut rng = XofRng::from_seed([0x91; 32]);
        assert!(matches!(sc128.prove::<Fp25519>(&copies, &mut rng), Err(SidecarError::BaseFold(BaseFoldError::Params) | SidecarError::Layout)));
        assert!(matches!(sc80.prove::<Fp25519Ext2>(&copies, &mut rng), Err(SidecarError::Layout)));
        let (pubs80, proof80) = sc80.prove::<Fp25519>(&copies, &mut rng).unwrap();
        assert!(matches!(sc128.verify::<Fp25519>(&pubs80, &proof80), Err(SidecarError::BaseFold(BaseFoldError::Params) | SidecarError::Layout)));
        let (pubs128, proof128) = sc128.prove::<Fp25519Ext2>(&copies, &mut rng).unwrap();
        assert!(matches!(sc80.verify::<Fp25519Ext2>(&pubs128, &proof128), Err(SidecarError::Layout)));
    }

    /// A `QCR1` circuit over `2^255 - 19` with `inSize = 3` (slots 1, 2) and configurable
    /// `pub_bits` and boolean checks `V[s]^2 - V[s] * V[0] = 0`.
    fn pub_bit_circuit_bytes(pub_bits: &[u32], bool_slots: &[u32]) -> Vec<u8> {
        let le = |x: u32| x.to_le_bytes();
        let coeff = |v: Fp25519| {
            let mut b = vec![0u8; 32];
            v.write_le(&mut b);
            b
        };
        let term = |out: &mut Vec<u8>, l: u32, r: u32, c: Fp25519| {
            out.extend(le(l));
            out.extend(le(r));
            out.extend(coeff(c));
        };
        let mut out = b"QCR1".to_vec();
        out.extend(le(32));
        out.push(0xed);
        out.extend([0xff; 30]);
        out.push(0x7f);
        for w in [1u32, 3, 1, 1] {
            out.extend(le(w)); // depth=1, inSize=3, layer 0 wires=1, layer 0 entries=1
        }
        out.extend(le(0));
        term(&mut out, 0, 0, Fp25519::ONE);
        out.extend(le(bool_slots.len() as u32));
        for &s in bool_slots {
            out.extend(le(2));
            term(&mut out, s, s, Fp25519::ONE);
            term(&mut out, 0, s, -Fp25519::ONE);
        }
        out.extend(le(0)); // linkStart
        out.extend(le(0)); // linkCount
        out.extend(le(pub_bits.len() as u32));
        for &s in pub_bits {
            out.extend(le(s));
        }
        out
    }

    /// Packed public-bit pinning requires every declared `pub_bits` slot to be distinct, non-zero,
    /// and explicitly constrained to `{0, 1}` in the circuit's input layer (`V[s]^2 - V[s] = 0`),
    /// and `Sidecar::input` refuses non-boolean witness elements on public slots.
    #[test]
    fn sidecar_enforces_public_bit_boolean_constraints_and_refuses_non_boolean_slots() {
        // Unconstrained public slot 1 (where `(2, 0)` and `(0, 1)` would collide under `2^t` packing!).
        let unconstrained = pub_bit_circuit_bytes(&[1, 2], &[2]);
        assert!(matches!(
            Sidecar::<Fp25519>::new::<Fp25519>(&unconstrained, 1, CircleP256Profile::Everyday80, Destination::Offchain),
            Err(SidecarError::Layout)
        ));
        // Duplicate public slot `[1, 1]`.
        let duplicate = pub_bit_circuit_bytes(&[1, 1], &[1, 2]);
        assert!(matches!(
            Sidecar::<Fp25519>::new::<Fp25519>(&duplicate, 1, CircleP256Profile::Everyday80, Destination::Offchain),
            Err(SidecarError::Layout)
        ));
        // Trailing bytes after `QCR1` `pub_bits`.
        let mut trailing = pub_bit_circuit_bytes(&[1, 2], &[1, 2]);
        trailing.push(0);
        assert!(QCircuit::<Fp25519>::from_bytes(&trailing).is_err());
        assert!(matches!(
            Sidecar::<Fp25519>::new::<Fp25519>(&trailing, 1, CircleP256Profile::Everyday80, Destination::Offchain),
            Err(SidecarError::Layout)
        ));
        // Properly boolean-constrained `[1, 2]` lays out, proves on `{0, 1}`, and refuses `v = 2`.
        let valid = pub_bit_circuit_bytes(&[1, 2], &[1, 2]);
        let sc = Sidecar::<Fp25519>::new::<Fp25519>(&valid, 1, CircleP256Profile::Everyday80, Destination::Offchain).unwrap();
        let mut rng = XofRng::from_seed([0x92; 32]);
        let (pubs, proof) = sc.prove::<Fp25519>(&[vec![Fp25519::ONE, Fp25519::ZERO]], &mut rng).unwrap();
        assert_eq!(pubs, vec![true, false]);
        sc.verify(&pubs, &proof).unwrap();
        assert!(matches!(
            sc.prove::<Fp25519>(&[vec![Fp25519::from_u64(2), Fp25519::ZERO]], &mut rng),
            Err(SidecarError::Witness("a public slot is not a bit"))
        ));
    }

    /// A `TableCommitment` binds its exact committed `(rows, cols)` shape, refusing any attempt to
    /// open a 5-row table from a 6-copy batch even though both share `log_copies = 3` (`2^3 = 8`
    /// padded rows, where rows `5..8` are zero-padded).
    #[test]
    fn table_commitment_refuses_mismatched_row_count_within_same_power_of_two() {
        let bytes = flat_toy_bytes();
        let pin = TablePin { slots: vec![1, 2] };
        let sc5 = Sidecar::<Fp25519>::new::<Fp25519>(&bytes, 5, CircleP256Profile::Everyday80, Destination::Offchain)
            .unwrap()
            .with_table(pin.clone())
            .unwrap();
        let sc6 = Sidecar::<Fp25519>::new::<Fp25519>(&bytes, 6, CircleP256Profile::Everyday80, Destination::Offchain)
            .unwrap()
            .with_table(pin)
            .unwrap();
        assert_eq!(sc5.layout.log_copies, sc6.layout.log_copies);
        let row = vec![Fp25519::from_u64(2), Fp25519::from_u64(3), Fp25519::from_u64(6)];
        let copies5 = vec![row.clone(); 5];
        let copies6 = vec![row; 6];
        let mut rng = XofRng::from_seed([0x93; 32]);
        let (pubs5, cproof5, tstate5) = sc5.prove_committing_table::<Fp25519>(&copies5, &[], &mut rng).unwrap();
        let tc5 = sc5.verify_committing_table::<Fp25519>(&pubs5, &[], &cproof5).unwrap();
        assert_eq!((tc5.rows, tc5.cols), (5, 2));
        // Opening on the matching 5-row layout succeeds.
        let (opubs5, oproof5) = sc5.prove_on_table::<Fp25519>(&copies5, &[], &tstate5, &mut rng).unwrap();
        sc5.verify_on_table::<Fp25519>(&opubs5, &[], &tc5, &oproof5).unwrap();
        // Opening on the 6-row layout (same `log_copies = 3` and `tl.params.log_deg`) is refused.
        assert!(matches!(
            sc6.prove_on_table::<Fp25519>(&copies6, &[], &tstate5, &mut rng),
            Err(SidecarError::PublicInput("table commitment"))
        ));
        assert!(matches!(
            sc6.verify_on_table::<Fp25519>(&opubs5, &[], &tc5, &oproof5),
            Err(SidecarError::PublicInput("table commitment"))
        ));
    }

    /// One step over 2^255 − 19, in `QCR1`: input slots 1 = `in`, 2 = `x`, 3 = `out`; height 1
    /// wire 1 is `out − in − x`, checked zero over the input and again at the output.
    fn step_bytes() -> Vec<u8> {
        let le = |x: u32| x.to_le_bytes();
        let coeff = |v: Fp25519| {
            let mut b = vec![0u8; 32];
            v.write_le(&mut b);
            b
        };
        let term = |out: &mut Vec<u8>, l: u32, r: u32, c: Fp25519| {
            out.extend(le(l));
            out.extend(le(r));
            out.extend(coeff(c));
        };
        let (one, neg) = (Fp25519::ONE, -Fp25519::ONE);
        let mut out = b"QCR1".to_vec();
        out.extend(le(32));
        out.push(0xed);
        out.extend([0xff; 30]);
        out.push(0x7f);
        for w in [2, 4, 1, 2] {
            out.extend(le(w)); // depth, inSize, layer 0 wires, layer 1 wires
        }
        // Layer 0: the one; check `wire1 * one`.
        out.extend(le(1));
        out.extend(le(0));
        term(&mut out, 0, 0, one);
        out.extend(le(1));
        out.extend(le(1));
        term(&mut out, 1, 0, one);
        // Layer 1: the one and wire 1 = out − in − x; check the same over the input.
        let diff = [(3, one), (1, neg), (2, neg)];
        out.extend(le(4));
        out.extend(le(0));
        term(&mut out, 0, 0, one);
        for (s, c) in diff {
            out.extend(le(1));
            term(&mut out, s, 0, c);
        }
        out.extend(le(1));
        out.extend(le(3));
        for (s, c) in diff {
            term(&mut out, s, 0, c);
        }
        for w in [1, 3, 0] {
            out.extend(le(w)); // linkStart, linkCount, no public bits
        }
        out
    }

    /// Copies chained by `in_c = out_(c−1)`, from `in_0 = 5`, with `x_c = c + 1`.
    fn step_copies(n: usize) -> (Vec<Vec<Fp25519>>, Fp25519) {
        let mut acc = Fp25519::from_u64(5);
        let copies = (0..n)
            .map(|c| {
                let x = Fp25519::from_u64(c as u64 + 1);
                let slots = vec![acc, x, acc + x];
                acc += x;
                slots
            })
            .collect();
        (copies, acc)
    }

    /// The chain pin links consecutive copies (`chain_claim`): a chained batch over a power of two
    /// and over padding proves and verifies; a broken link stops the prover; another end value
    /// fails verification.
    #[test]
    fn qcr1_sidecar_chain_pin_links_consecutive_copies() {
        let chain = ChainPin { ins: vec![1], outs: vec![3], init: vec![Fp25519::from_u64(5)] };
        for n in [1, 3, 4] {
            let sc = Sidecar::<Fp25519>::new::<Fp25519>(&step_bytes(), n, CircleP256Profile::Everyday80, Destination::Offchain)
                .unwrap()
                .with_chain(chain.clone())
                .unwrap();
            let (copies, fin) = step_copies(n);
            assert_eq!(fin, Fp25519::from_u64(5 + (n * (n + 1) / 2) as u64));
            let mut rng = XofRng::from_seed([0x6e; 32]);
            let (pubs, proof) = sc.prove_chained::<Fp25519>(&copies, &[fin], &mut rng).unwrap();
            sc.verify_chained(&pubs, &[fin], &proof).unwrap();
            assert!(sc.verify_chained(&pubs, &[fin + Fp25519::ONE], &proof).is_err());
            assert!(matches!(sc.verify(&pubs, &proof), Err(SidecarError::PublicInput(_))));
            if n > 1 {
                // Copy 1 still holds `out = in + x`, but its `in` is not copy 0's `out`.
                let mut bad = copies.clone();
                bad[1][0] += Fp25519::ONE;
                bad[1][2] += Fp25519::ONE;
                assert!(matches!(sc.prove_chained::<Fp25519>(&bad, &[fin], &mut rng), Err(SidecarError::Witness(_))));
            }
        }
        let sc = Sidecar::<Fp25519>::new::<Fp25519>(&step_bytes(), 2, CircleP256Profile::Everyday80, Destination::Offchain).unwrap();
        assert!(sc.with_chain(ChainPin { ins: vec![1], outs: vec![1], init: vec![Fp25519::ZERO] }).is_err());
    }
}
