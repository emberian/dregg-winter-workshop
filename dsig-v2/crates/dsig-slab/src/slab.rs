//! The batched opening: commit once, run coprocessors, open every claim together.
//!
//! The coprocessors read and claim on the layout's logical table; the commitment is of the
//! layout's committed table, the dense table of its pieces when the layout is tiled
//! ([`crate::layout`]). With two claims or more, or any claim on a tiled layout, the opening first
//! reduces them to one claim on the committed table by the claim batch ([`crate::claim_batch`]), so
//! the `BinPcs` opening always proves a single plain claim.

use dsig_binfield::pcs::{self, BinCommitment, BinPcsError, BinPcsParams, BinPcsProof, BinProverState, BoundStatement};
use dsig_binfield::wire::{COUNT_BYTES, Reader, Writer};
use dsig_binfield::merkle::DigestWidth;
use dsig_binfield::{BinExt, BinTarget, BinTranscript, ChallengeField, Destination};
use dsig_field::rng::XofRng;

use crate::intmul::MulField;
use crate::claim_batch::{BoundClaims, ClaimBatchError, ClaimBatchProof, LinearFamily, WeightAt, prove_claim_batch_bound_in, verify_claim_batch_bound_in};
use crate::layout::{Layout, PaddingError, SegId};

/// `P~(z) = v` on the whole logical table (`z.len() == layout.bit_vars()`), over the challenge
/// field `E`.
pub type Claim<E = BinExt> = (Vec<E>, E);

const LABEL_LAYOUT: &[u8] = b"dsig-spine/layout";
const LABEL_STATEMENT: &[u8] = b"dsig-spine/statement";
const LABEL_ROOT: &[u8] = b"dsig-spine/root";
const LABEL_RUN: &[u8] = b"dsig-spine/coprocessor";

/// `DSIG_SLAB_TRACE=1` prints the wall time and claim count of every commit, coprocessor run and
/// opening of a [`SlabProver`] or [`crate::zk::ZkSlabProver`] to stderr, so a system built on the slab can see where its proving
/// time goes without instrumenting each caller. Callers that print their own trace lines ask it.
pub fn trace_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("DSIG_SLAB_TRACE").is_some_and(|v| v != "0"))
}

/// When a traced phase began: the time and the bytes streamed so far ([`dsig_field::traffic`]).
#[derive(Clone, Copy)]
pub(crate) struct Span(Option<(std::time::Instant, dsig_field::traffic::Traffic)>);

impl Span {
    pub(crate) fn now() -> Self {
        #[cfg(not(all(target_arch = "wasm32", target_os = "unknown")))]
        {
            Self(trace_enabled().then(|| (std::time::Instant::now(), dsig_field::traffic::snapshot())))
        }
        #[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
        {
            Self(None)
        }
    }
}

pub(crate) fn trace(what: &str, start: Span, detail: core::fmt::Arguments<'_>) {
    use std::io::Write as _;
    if let Some((t0, snap)) = start.0 {
        let traffic = dsig_field::traffic::snapshot().since(snap);
        let _ = writeln!(std::io::stderr().lock(), "[slab] {:>9.3} ms  {what}  {detail}  ({traffic})", t0.elapsed().as_secs_f64() * 1e3);
    }
}

// Retained arena bytes are free buffers, distinct from both the live
// tables in the trace and pages still resident in the system heap.
fn release_idle_pages() {
    let start = Span::now();
    let before = trace_enabled().then(|| (dsig_field::arena::retained_bytes(), dsig_field::traffic::resident()[0]));
    dsig_field::arena::release_unused();
    if let Some((held, rss)) = before {
        trace("release idle pages", start, format_args!("retained {held} -> {} bytes, RSS was {rss} bytes", dsig_field::arena::retained_bytes()));
    }
}

/// The phases inside one coprocessor run, for coprocessors of other crates: under
/// `DSIG_SLAB_TRACE=1` each [`PhaseTimer::lap`] prints the wall time and the bytes streamed since
/// the last one, in the format of the slab's own lines.
pub struct PhaseTimer(Span);

impl PhaseTimer {
    pub fn start() -> Self {
        Self(Span::now())
    }

    /// Print the phase that ends here as `what` and start the next.
    pub fn lap(&mut self, what: &str) {
        if trace_enabled() {
            trace(what, self.0, format_args!(""));
        }
        self.0 = Span::now();
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlabError<E> {
    /// The table does not have `layout.words()` words.
    TableSize,
    /// The logical table is not the tiled view of a committed table: set zero padding, or a
    /// padding instance that is not a copy.
    Padding(PaddingError),
    /// A coprocessor returned a claim whose point is not a table point.
    ClaimShape,
    Pcs(BinPcsError),
    /// The claim batch before the opening failed.
    Batch(ClaimBatchError),
    /// The opening names another commitment than the one bound.
    Commitment,
    Coprocessor(E),
}

/// Why [`SlabVerifier::finish`] rejected an opening.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OpeningError {
    /// The opening's commitment is not the one the verifier bound.
    Commitment,
    /// A batch proof is missing (two claims or more), present (fewer), or fails.
    Batch(ClaimBatchError),
    Pcs(BinPcsError),
}

impl From<BinPcsError> for OpeningError {
    fn from(e: BinPcsError) -> Self {
        Self::Pcs(e)
    }
}

impl<E> From<OpeningError> for SlabError<E> {
    fn from(e: OpeningError) -> Self {
        match e {
            OpeningError::Commitment => Self::Commitment,
            OpeningError::Batch(b) => Self::Batch(b),
            OpeningError::Pcs(p) => Self::Pcs(p),
        }
    }
}

/// The prover's view of the logical table.
pub struct Bits<'a> {
    pub layout: &'a Layout,
    pub words: &'a [u64],
}

impl Bits<'_> {
    /// The packed bits of segment `id`.
    pub fn segment(&self, id: SegId) -> &[u64] {
        &self.words[self.layout.word_range(id)]
    }

    pub fn bit(&self, position: usize) -> bool {
        (self.words[position / 64] >> (position % 64)) & 1 == 1
    }
}

/// The proving half of a coprocessor, over the challenge field `E`.
pub trait CoProver<E: ChallengeField = BinExt> {
    type Proof;
    type Error;
    /// Run on `t`, which has absorbed the table's root, and return the proof together with the
    /// claims on the table that it reduces to. Must absorb everything [`CoVerifier::verify`] does.
    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(Self::Proof, Vec<Claim<E>>), Self::Error>;
}

/// The verifying half of a coprocessor, over the challenge field `E`.
pub trait CoVerifier<E: ChallengeField = BinExt> {
    type Proof;
    type Error;
    /// Replay the prover's transcript. If every returned claim is true of the committed table,
    /// the coprocessor's relation holds on its segments up to its own soundness error.
    fn verify(&self, layout: &Layout, proof: &Self::Proof, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, Self::Error>;
}

/// A coprocessor's linear claim `sum_x W(x) m(x) = value` on the (untiled) table, prover side:
/// the weight as the claim batch reads it ([`LinearFamily`]) and its extension `W~`, from which
/// the batch's weight at its end point is taken.
pub struct LinClaim<E: ChallengeField = BinExt> {
    pub family: Box<dyn LinearFamily<E>>,
    pub weight: Box<dyn Fn(&[E]) -> Option<E> + Send + Sync>,
    pub value: E,
}

/// A linear claim, verifier side: its value and the verifier's own evaluator of `W~`.
pub struct LinCheck<E: ChallengeField = BinExt> {
    pub weight: Box<dyn Fn(&[E]) -> Option<E> + Send + Sync>,
    pub value: E,
}

/// The proving half of a coprocessor that ends in linear claims ([`SlabProver::run_linear`]).
pub trait LinCoProver<E: ChallengeField = BinExt> {
    type Proof;
    type Error;
    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(Self::Proof, Vec<LinClaim<E>>), Self::Error>;
}

/// The verifying half of a coprocessor that ends in linear claims ([`SlabVerifier::run_linear`]).
pub trait LinCoVerifier<E: ChallengeField = BinExt> {
    type Proof;
    type Error;
    fn verify(&self, layout: &Layout, proof: &Self::Proof, t: &mut BinTranscript) -> Result<Vec<LinCheck<E>>, Self::Error>;
}

/// An opening whose claim batch carried linear claims ([`SlabProver::open_linear`]): the opening
/// and every claim's weight at the batch's end point (point claims first). The verifier checks
/// each weight against its own evaluation ([`crate::claim_batch::verify_claim_batch_linear`]);
/// they are carried beside the proof until a receiver evaluates the families in its own arena.
pub struct LinearOpening<E: ChallengeField = BinExt> {
    pub opening: SlabOpening<E>,
    pub weights: Vec<E>,
}

impl<E: ChallengeField> LinearOpening<E> {
    pub fn byte_len(&self) -> usize {
        self.opening.byte_len() + COUNT_BYTES + self.weights.len() * E::BYTES
    }
}

/// The root, the claim batch (with two claims or more) and the one `BinPcs` opening, over the
/// challenge field `E`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlabOpening<E: ChallengeField = BinExt> {
    pub commitment: BinCommitment,
    pub batch: Option<ClaimBatchProof<E>>,
    pub pcs: BinPcsProof<E>,
}

/// A proved table without its opening ([`SlabProver::defer`]).
pub struct Deferred<E: ChallengeField = BinExt> {
    /// The claim batch, with two claims or more.
    pub batch: Option<ClaimBatchProof<E>>,
    /// The claims left for the opening.
    pub claims: Vec<Claim<E>>,
    /// The committed table, for whoever opens it.
    pub state: BinProverState,
    /// The proof's header binding, for an opening of this table alone ([`Deferred::open`]).
    bound: BoundStatement,
}

impl<E: ChallengeField> Deferred<E> {
    /// Open this table alone, on the transcript where [`SlabProver::defer`] left it: the opening
    /// [`SlabProver::open`] makes, which is this after [`SlabProver::defer`].
    pub fn open(self, t: &mut BinTranscript) -> Result<SlabOpening<E>, BinPcsError> {
        #[cfg(feature = "vulkan")]
        let _gpu_reservation = crate::gpu::reserve_proof("slab deferred open");
        let start = Span::now();
        let pcs = pcs::open_bound(&self.bound, &self.state, &self.claims, t)?;
        if trace_enabled() {
            trace("open", start, format_args!("{} claims", self.claims.len()));
        }
        Ok(SlabOpening { commitment: self.state.commitment().clone(), batch: self.batch, pcs })
    }
}

impl<E: ChallengeField> SlabOpening<E> {
    /// The wire tag names the digest width: `SPO2` at 48 bytes, `SP32` and `SP40` at 32 and 40.
    const fn wire_tag(width: DigestWidth) -> &'static [u8; 4] {
        match width {
            DigestWidth::W48 => b"SPO2",
            DigestWidth::W32 => b"SP32",
            DigestWidth::W40 => b"SP40",
        }
    }

    pub fn byte_len(&self) -> usize {
        COUNT_BYTES
            + self.pcs.digest_width.bytes()
            + COUNT_BYTES
            + self.batch.as_ref().map_or(0, ClaimBatchProof::<E>::byte_len)
            + self.pcs.to_bytes().len()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::with_capacity(self.byte_len());
        w.tag(Self::wire_tag(self.pcs.digest_width));
        w.digest_at(self.pcs.digest_width, &self.commitment.root);
        w.count(self.batch.as_ref().map_or(0, |b| b.rounds.len()));
        if let Some(b) = &self.batch {
            b.write_to(&mut w);
        }
        w.part(&self.pcs.to_bytes());
        w.finish()
    }

    /// The inverse of [`Self::to_bytes`].
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let width = DigestWidth::ALL.into_iter().find(|&w| r.optional_tag(Self::wire_tag(w)))?;
        let commitment = BinCommitment { root: r.digest_at(width)? };
        let rounds = r.count()?;
        let batch = match rounds {
            0 => None,
            // A table has at most 40 variables (`Layout`).
            1..=40 => Some(ClaimBatchProof::decode_from(&mut r, rounds)?),
            _ => return None,
        };
        let pcs = BinPcsProof::from_bytes(r.rest(), width)?;
        Some(Self { commitment, batch, pcs })
    }
}

impl SlabOpening {
    /// [`SlabOpening::decode`] at `GF(2^320)`.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        Self::decode(bytes)
    }
}

/// Whether the claims go through the claim batch: two or more, or any on a tiled layout (whose
/// claims are linear claims on the committed table).
fn batched<E: ChallengeField>(layout: &Layout, claims: &[Claim<E>]) -> bool {
    claims.len() >= 2 || (layout.is_tiled() && !claims.is_empty())
}

/// Batch the claims into one when [`batched`]; the claims the `BinPcs` opening proves.
fn consolidate<E: ChallengeField>(
    layout: &Layout,
    committed: &[u64],
    claims: &[Claim<E>],
    bound_claims: &BoundClaims,
    t: &mut BinTranscript,
) -> Result<(Option<ClaimBatchProof<E>>, Vec<Claim<E>>), BinPcsError> {
    if !batched(layout, claims) {
        return Ok((None, claims.to_vec()));
    }
    let start = Span::now();
    // The claims' shapes were checked as they were collected; a batch can only refuse a shape.
    let (batch, point) = prove_claim_batch_bound_in(bound_claims, layout, committed, claims, t).map_err(|_| BinPcsError::Claims)?;
    if trace_enabled() {
        trace("claim batch", start, format_args!("{} claims -> 1", claims.len()));
    }
    let value = batch.value;
    Ok((Some(batch), vec![(point, value)]))
}

fn consolidated<E: MulField>(
    layout: &Layout,
    claims: &[Claim<E>],
    bound_claims: &BoundClaims,
    batch: Option<&ClaimBatchProof<E>>,
    t: &mut BinTranscript,
) -> Result<Vec<Claim<E>>, OpeningError> {
    match (batched(layout, claims), batch) {
        (false, None) => Ok(claims.to_vec()),
        (true, Some(b)) => Ok(vec![verify_claim_batch_bound_in(bound_claims, layout, claims, b, t).map_err(OpeningError::Batch)?]),
        _ => Err(OpeningError::Batch(ClaimBatchError::Shape)),
    }
}

/// Bind the proof's header (`wire.md` §2.3: opening descriptor words, layout words, statement byte
/// string, commitment root); the opening inside it continues from what this returns.
fn bind(layout: &Layout, pcs_params: &BinPcsParams, statement: &[u8], commitment: &BinCommitment, t: &mut BinTranscript) -> BoundStatement {
    BoundStatement::bind_with(
        pcs_params,
        commitment,
        t,
        b"dsig-spine/pcs-params",
        LABEL_ROOT,
        |_| {},
        |t| {
            t.absorb_words(LABEL_LAYOUT, &layout.descriptor_words());
            t.absorb_header(LABEL_STATEMENT, statement);
        },
    )
}

fn params<E>(layout: &Layout, target: BinTarget, dest: Destination) -> Result<BinPcsParams, SlabError<E>> {
    BinPcsParams::for_destination(layout.committed_vars(), target, dest).map_err(SlabError::Pcs)
}

fn check_claims<F: ChallengeField, X>(layout: &Layout, claims: &[Claim<F>]) -> Result<(), SlabError<X>> {
    if claims.iter().all(|(z, _)| z.len() == layout.bit_vars()) { Ok(()) } else { Err(SlabError::ClaimShape) }
}

/// The prover of one committed table over the challenge field `E`: the constructors commit over
/// `GF(2^320)` and [`SlabProver::over`] changes the field before the first run.
pub struct SlabProver<E: ChallengeField = BinExt> {
    layout: Layout,
    params: BinPcsParams,
    bound: BoundStatement,
    /// The logical table.
    words: Vec<u64>,
    /// A tiled layout's committed words. Large path commitments consume this
    /// scratch and repack from the immutable logical table on first use.
    dense: std::sync::OnceLock<Vec<u64>>,
    state: BinProverState,
    claims: Vec<Claim<E>>,
    /// The linear claims ([`Self::run_linear`]); they leave only through [`SlabProver::open_linear`].
    lin: Vec<LinClaim<E>>,
    bound_claims: BoundClaims,
    runs: u64,
    /// The table's device copy inside a GPU scope, freed with the prover.
    #[cfg(feature = "vulkan")]
    _resident: Option<crate::gpu::ResidentGuard>,
    #[cfg(feature = "vulkan")]
    _gpu_reservation: Option<crate::gpu::ProofReservation>,
}

impl SlabProver {
    /// Commit the logical table `words` (`layout.words()` words; under a tiled layout its committed
    /// table) and bind the layout, the public `statement` and the root into `t`. The opening takes
    /// `target`'s row for a proof that goes to `dest` (`BinPcsParams::for_destination`); the
    /// verifier names the same pair.
    pub fn commit(
        layout: Layout,
        words: Vec<u64>,
        target: BinTarget,
        dest: Destination,
        statement: &[u8],
        t: &mut BinTranscript,
    ) -> Result<Self, SlabError<core::convert::Infallible>> {
        let pcs_params = params(&layout, target, dest)?;
        Self::commit_with_params(layout, words, pcs_params, statement, t)
    }

    /// Commit `words` under explicit canonical [`BinPcsParams`] (for example with pre-query PoW
    /// grinding or a custom folding schedule) matching `layout.committed_vars()`.
    pub fn commit_with_params(
        layout: Layout,
        words: Vec<u64>,
        pcs_params: BinPcsParams,
        statement: &[u8],
        t: &mut BinTranscript,
    ) -> Result<Self, SlabError<core::convert::Infallible>> {
        Self::commit_in(
            layout,
            words,
            pcs_params,
            statement,
            t,
            #[cfg(feature = "vulkan")]
            None,
        )
    }

    /// [`Self::commit_with_params`] of a table already resident on the device of the scope
    /// (`resident`, made from `words` and written there since): committed from VRAM.
    #[cfg(feature = "vulkan")]
    pub(crate) fn commit_resident(
        layout: Layout,
        words: Vec<u64>,
        pcs_params: BinPcsParams,
        statement: &[u8],
        t: &mut BinTranscript,
        resident: crate::gpu::ResidentGuard,
    ) -> Result<Self, SlabError<core::convert::Infallible>> {
        Self::commit_in(layout, words, pcs_params, statement, t, Some(resident))
    }
}

impl<E: ChallengeField> SlabProver<E> {
    /// Open every collected claim together.
    pub fn open(self, t: &mut BinTranscript) -> Result<SlabOpening<E>, BinPcsError> {
        self.defer(t)?.open(t)
    }

    // The coprocessors have finished reading the logical table. Batch from the
    // packed words alone. Leave the coefficients set aside until the batch's
    // dense sumcheck tables have gone away.
    fn batch_for_opening(&mut self, t: &mut BinTranscript) -> Result<(Option<ClaimBatchProof<E>>, Vec<Claim<E>>), BinPcsError> {
        if !self.lin.is_empty() {
            return Err(BinPcsError::Claims);
        }
        if self.state.is_aside() {
            // Reuse the coprocessors' arena pages. The bit and early word
            // rounds read u64s from this same buffer before restore runs
            // the in-place Möbius transform on it.
            let packed = self.packed_for_opening();
            self.words = Vec::new();
            let words = dsig_binfield::gf64::as_words(&packed);
            let batch = consolidate(&self.layout, words, &self.claims, &self.bound_claims, t)?;
            self.state.restore(packed);
            Ok(batch)
        } else if let Some(dense) = self.dense.take() {
            self.words = Vec::new();
            consolidate(&self.layout, &dense, &self.claims, &self.bound_claims, t)
        } else {
            consolidate(&self.layout, &self.words, &self.claims, &self.bound_claims, t)
        }
    }

    /// Batch the collected claims and hand the table over unopened: the claim batch, the claims
    /// an opening must prove and the committed table. `t` is left aligned, where [`Self::open`]
    /// starts its opening. Nothing a coprocessor accepted is established until an opening of
    /// this root, alone or with other tables ([`pcs::forest`]), accepts exactly these claims.
    pub fn defer(mut self, t: &mut BinTranscript) -> Result<Deferred<E>, BinPcsError> {
        let (batch, claims) = self.batch_for_opening(t)?;
        t.align();
        Ok(Deferred { batch, claims, state: self.state, bound: self.bound })
    }

    /// Batch the point claims and the linear claims into one claim and open it
    /// ([`crate::claim_batch::prove_claim_batch_linear`]); an untiled layout with at least one linear
    /// claim, else [`BinPcsError::Claims`]. Checked by [`SlabVerifier::finish_linear`].
    pub fn open_linear(self, t: &mut BinTranscript) -> Result<LinearOpening<E>, BinPcsError> {
        if self.lin.is_empty() || self.layout.is_tiled() {
            return Err(BinPcsError::Claims);
        }
        let start = Span::now();
        let linear: Vec<(&dyn LinearFamily<E>, WeightAt<'_, E>, E)> = self.lin.iter().map(|l| (l.family.as_ref(), &*l.weight as WeightAt<'_, E>, l.value)).collect();
        let (batch, point, weights) =
            crate::claim_batch::prove_claim_batch_linear(&self.bound_claims, &self.words, &self.claims, &linear, t).map_err(|_| BinPcsError::Claims)?;
        if trace_enabled() {
            trace("claim batch", start, format_args!("{} claims + {} linear -> 1", self.claims.len(), self.lin.len()));
        }
        drop(linear);
        t.align();
        let start = Span::now();
        let pcs = pcs::open_bound(&self.bound, &self.state, &[(point, batch.value)], t)?;
        if trace_enabled() {
            trace("open", start, format_args!("1 claim"));
        }
        Ok(LinearOpening { opening: SlabOpening { commitment: self.state.commitment().clone(), batch: Some(batch), pcs }, weights })
    }

    /// Open every collected claim together and also return each stage's `2^min(canopy_depth, height)`
    /// depth-`canopy_depth` Merkle canopy digests.
    pub fn open_with_canopy(
        mut self,
        canopy_depth: usize,
        t: &mut BinTranscript,
    ) -> Result<(SlabOpening<E>, Vec<Vec<dsig_binfield::BinDigest>>), BinPcsError> {
        let (batch, claims) = self.batch_for_opening(t)?;
        let (pcs, canopies) = pcs::open_bound_with_canopy(&self.bound, &self.state, &claims, canopy_depth, t)?;
        Ok((SlabOpening { commitment: self.state.commitment().clone(), batch, pcs }, canopies))
    }

    /// Open every collected claim together using an external consensus PoW payload.
    pub fn open_with_external_pow(mut self, external_pow: &[u8], t: &mut BinTranscript) -> Result<SlabOpening<E>, BinPcsError> {
        let (batch, claims) = self.batch_for_opening(t)?;
        let pcs = pcs::open_bound_with_external_pow(&self.bound, &self.state, &claims, external_pow, t)?;
        Ok(SlabOpening { commitment: self.state.commitment().clone(), batch, pcs })
    }

    /// This prover over the challenge field `F`, before any coprocessor has run: the commitment
    /// and the bound statement are the field's alone.
    pub fn over<F: ChallengeField>(self) -> SlabProver<F> {
        assert!(self.claims.is_empty() && self.lin.is_empty() && self.runs == 0, "a slab prover's field is chosen before its first run");
        SlabProver {
            layout: self.layout,
            params: self.params,
            bound: self.bound,
            words: self.words,
            dense: self.dense,
            state: self.state,
            claims: Vec::new(),
            lin: Vec::new(),
            bound_claims: self.bound_claims,
            runs: 0,
            #[cfg(feature = "vulkan")]
            _resident: self._resident,
            #[cfg(feature = "vulkan")]
            _gpu_reservation: self._gpu_reservation,
        }
    }

    fn commit_in(
        layout: Layout,
        words: Vec<u64>,
        pcs_params: BinPcsParams,
        statement: &[u8],
        t: &mut BinTranscript,
        #[cfg(feature = "vulkan")] resident: Option<crate::gpu::ResidentGuard>,
    ) -> Result<Self, SlabError<core::convert::Infallible>> {
        if words.len() != layout.words() {
            return Err(SlabError::TableSize);
        }
        let canonical = pcs_params.canonical().map_err(SlabError::Pcs)?;
        if pcs_params != canonical || pcs_params.bit_vars != layout.committed_vars() {
            return Err(SlabError::Pcs(BinPcsError::Shape));
        }
        let start = Span::now();
        // Large tiled CPU commitments need the logical table, its packed
        // copy and transform workspace together. Leave the previous job's
        // idle heap pages behind before allocating the copy.
        if layout.is_tiled() && !pcs::keeps_code(&pcs_params) {
            release_idle_pages();
        }
        let mut dense = layout.committed_table(&words).map_err(SlabError::Padding)?;
        if let Some(d) = &dense {
            dsig_field::traffic::stream(core::mem::size_of_val(words.as_slice()), core::mem::size_of_val(d.as_slice()));
        }
        if trace_enabled() && dense.is_some() {
            trace("tile", start, format_args!("2^{} -> 2^{} bits, {} pieces", layout.bit_vars(), layout.committed_vars(), layout.pieces()));
        }
        let start = Span::now();
        #[cfg(feature = "vulkan")]
        let gpu_reservation = match &resident {
            Some(_) => crate::gpu::reserve_proof("slab proof"),
            None => crate::gpu::reserve_commit("slab proof", &pcs_params),
        };
        // Inside a GPU scope an untiled table goes to the device once, for its commitment and for
        // every coprocessor that reads a range of it ([`crate::gpu::maybe_resident_table`]).
        #[cfg(feature = "vulkan")]
        let resident = match resident {
            Some(guard) => {
                assert!(dense.is_none(), "a resident table is committed as it is: an untiled layout");
                Some(guard)
            }
            None if dense.is_none() => crate::gpu::maybe_resident_table(&words, &[]),
            None => None,
        };
        let mut commit = || match dense.as_deref_mut() {
            Some(scratch) => pcs::commit_repackable(&pcs_params, scratch),
            None => pcs::commit(&pcs_params, &words),
        };
        #[cfg(feature = "vulkan")]
        let (commitment, state) = match &resident {
            Some(guard) => crate::gpu::commit_resident(guard, &pcs_params, crate::gpu::TableOrder::Code),
            None => commit(),
        };
        #[cfg(not(feature = "vulkan"))]
        let (commitment, state) = commit();
        let dense = match dense {
            Some(d) if !state.is_aside() => std::sync::OnceLock::from(d),
            Some(scratch) => {
                // A streamed commitment has consumed the copy. Dropping it
                // alone leaves both it and the transform in the arena.
                drop(scratch);
                release_idle_pages();
                std::sync::OnceLock::new()
            }
            None => std::sync::OnceLock::new(),
        };
        if trace_enabled() {
            trace("commit", start, format_args!("2^{} bits", layout.committed_vars()));
        }
        let bound = bind(&layout, &pcs_params, statement, &commitment, t);
        Ok(Self {
            layout,
            params: pcs_params,
            bound,
            words,
            dense,
            state,
            claims: Vec::new(),
            lin: Vec::new(),
            bound_claims: BoundClaims::empty(),
            runs: 0,
            #[cfg(feature = "vulkan")]
            _resident: resident,
            #[cfg(feature = "vulkan")]
            _gpu_reservation: gpu_reservation,
        })
    }

    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    pub fn params(&self) -> &BinPcsParams {
        &self.params
    }

    pub fn commitment(&self) -> &BinCommitment {
        self.state.commitment()
    }

    /// Number of claims collected so far.
    pub fn claims(&self) -> usize {
        self.claims.len()
    }

    /// Run a coprocessor and keep its claims for the opening.
    pub fn run<C: CoProver<E>>(&mut self, c: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, SlabError<C::Error>> {
        t.absorb_word(LABEL_RUN, self.runs);
        self.runs += 1;
        let table = Bits { layout: &self.layout, words: &self.words };
        let start = Span::now();
        let (proof, claims) = c.prove(&table, rng, t).map_err(SlabError::Coprocessor)?;
        // Retain small scratch for the next coprocessor. When a streamed
        // proof has left half a packed table or more idle, give it back
        // before the next phase builds its own lookup tables.
        if self.state.is_aside() && dsig_field::arena::retained_bytes() >= self.layout.committed_words() * (size_of::<u64>() / 2) {
            release_idle_pages();
        }
        if trace_enabled() {
            trace(core::any::type_name::<C>(), start, format_args!("+{} claims", claims.len()));
        }
        check_claims(&self.layout, &claims)?;
        self.claims.extend(claims);
        Ok(proof)
    }

    /// Run a coprocessor that ends in linear claims; they enter the claim batch with the point
    /// claims ([`SlabProver::open_linear`]). An untiled layout only ([`SlabError::ClaimShape`]).
    pub fn run_linear<C: LinCoProver<E>>(&mut self, c: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, SlabError<C::Error>> {
        if self.layout.is_tiled() {
            return Err(SlabError::ClaimShape);
        }
        t.absorb_word(LABEL_RUN, self.runs);
        self.runs += 1;
        let table = Bits { layout: &self.layout, words: &self.words };
        let start = Span::now();
        let (proof, lin) = c.prove(&table, rng, t).map_err(SlabError::Coprocessor)?;
        if trace_enabled() {
            trace(core::any::type_name::<C>(), start, format_args!("+{} linear claims", lin.len()));
        }
        self.lin.extend(lin);
        Ok(proof)
    }

    /// The committed table: the dense table of the pieces when the layout is tiled, else the
    /// logical table.
    pub fn committed_words(&self) -> &[u64] {
        if self.layout.is_tiled() { self.dense.get_or_init(|| self.repack()) } else { &self.words }
    }

    fn packed_for_opening(&mut self) -> dsig_field::arena::Buf<dsig_binfield::GF2_64> {
        use dsig_binfield::{GF2_64, gf64::as_words_mut};
        debug_assert!(self.layout.is_tiled());
        if let Some(dense) = self.dense.take() {
            self.words = Vec::new();
            return dsig_field::arena::map(dense.len(), 1 << 14, |i| GF2_64(dense[i]));
        }
        if cfg!(target_os = "linux") && self.state.is_aside() {
            // Fault in the opening table as its logical source is released,
            // just as for a reserved layout. Only the packed words are read
            // after this point.
            // SAFETY: GF2_64 is a transparent u64 and all-zero bytes are zero.
            let mut packed = unsafe {
                dsig_field::arena::zeroed_in_place_of(self.layout.committed_words(), core::mem::size_of_val(self.words.as_slice()))
            };
            self.layout.move_tiled_into(&mut self.words, as_words_mut(&mut packed));
            return packed;
        }
        dsig_field::arena::fill(self.layout.committed_words(), GF2_64::ZERO, 1 << 12, |off, part| {
            self.layout.fill_tiled_chunk(&self.words, off, as_words_mut(part));
        })
    }

    fn repack(&self) -> Vec<u64> {
        self.layout.committed_table(&self.words).expect("padding checked at commitment").expect("a tiled layout")
    }

    /// Open the collected claims without the claim batch: the `BinPcs` opening takes them as they
    /// are (its ring-switching step batches up to [`pcs::MAX_CLAIMS`] claims by powers of one
    /// challenge), so the table is summed over once, by the opening, and not a second time by the
    /// batch. For a proof whose table is one coprocessor's (a batch of hashes proved alone): the
    /// proof carries 64 field elements more per claim, and the verifier evaluates the opening's
    /// weight at each claim's point. Not for a tiled layout, whose claims are linear claims on
    /// the committed table ([`BinPcsError::Claims`]). Checked by [`SlabVerifier::finish_direct`].
    pub fn open_direct(self, t: &mut BinTranscript) -> Result<SlabOpening<E>, BinPcsError> {
        self.open_direct_retaining_table(t).map(|(opening, _)| opening)
    }

    /// [`Self::open_direct`], returning the committed table words and [`BinProverState`] alongside
    /// the opening so secondary word-opening proofs (such as partial-execution conservation and
    /// RPC account openings) can open subsets of the same [`BinCommitment`] without recommitting.
    pub fn open_direct_retaining_table(
        self,
        t: &mut BinTranscript,
    ) -> Result<(SlabOpening<E>, RetainedSlabTable), BinPcsError> {
        if self.layout.is_tiled() || self.claims.is_empty() || self.claims.len() > pcs::MAX_CLAIMS || !self.lin.is_empty() {
            return Err(BinPcsError::Claims);
        }
        t.align();
        let start = Span::now();
        let pcs = pcs::open_bound(&self.bound, &self.state, &self.claims, t)?;
        if trace_enabled() {
            trace("open", start, format_args!("{} claims, no claim batch", self.claims.len()));
        }
        let opening = SlabOpening { commitment: self.state.commitment().clone(), batch: None, pcs };
        let retained = RetainedSlabTable {
            params: self.params,
            words: self.words,
            state: self.state,
            #[cfg(feature = "vulkan")]
            _resident: self._resident,
        };
        Ok((opening, retained))
    }

    /// The claims the runs so far have left on the committed table, in run order.
    pub fn collected_claims(&self) -> &[Claim<E>] {
        &self.claims
    }

    /// Append externally produced table claims (for example from a batch reduction), absorbing
    /// their count, points and values into `t` before returning (`wire.md` §2.3, §9.5).
    pub fn push_claims(
        &mut self,
        claims: impl IntoIterator<Item = Claim<E>>,
        t: &mut BinTranscript,
    ) -> Result<(), SlabError<core::convert::Infallible>> {
        let added: Vec<Claim<E>> = claims.into_iter().collect();
        check_claims(&self.layout, &added)?;
        self.bound_claims.bind_external(&added, t);
        self.claims.extend(added);
        Ok(())
    }

    /// Take all collected claims (for batching into one reduced claim before opening).
    pub fn take_claims(&mut self) -> Vec<Claim<E>> {
        core::mem::take(&mut self.claims)
    }

    /// Read-only access to the logical table's words.
    pub fn words(&self) -> &[u64] {
        &self.words
    }
}

/// The committed untiled table retained from [`SlabProver::open_direct_retaining_table`].
pub struct RetainedSlabTable {
    params: BinPcsParams,
    words: Vec<u64>,
    state: BinProverState,
    #[cfg(feature = "vulkan")]
    _resident: Option<crate::gpu::ResidentGuard>,
}

impl RetainedSlabTable {
    pub fn params(&self) -> &BinPcsParams {
        &self.params
    }

    pub fn words(&self) -> &[u64] {
        &self.words
    }

    pub fn state(&self) -> &BinProverState {
        &self.state
    }

    pub fn commitment(&self) -> &BinCommitment {
        self.state.commitment()
    }
}

/// The verifier of one committed table over the challenge field `E` (constructed over
/// `GF(2^320)`; [`SlabVerifier::over`] changes the field before the first run).
pub struct SlabVerifier<E: ChallengeField = BinExt> {
    layout: Layout,
    params: BinPcsParams,
    bound: BoundStatement,
    commitment: BinCommitment,
    claims: Vec<Claim<E>>,
    /// The linear claims ([`Self::run_linear`]); only [`SlabVerifier::finish_linear`] discharges them.
    lin: Vec<LinCheck<E>>,
    bound_claims: BoundClaims,
    runs: u64,
}

impl SlabVerifier {
    /// Bind the layout, the public `statement` and the root of `opening` into `t`, the opening at
    /// `target`'s row for `dest` (as the prover's [`SlabProver::commit`]).
    pub fn new(
        layout: Layout,
        commitment: &BinCommitment,
        target: BinTarget,
        dest: Destination,
        statement: &[u8],
        t: &mut BinTranscript,
    ) -> Result<Self, SlabError<core::convert::Infallible>> {
        let pcs_params = params(&layout, target, dest)?;
        Self::new_with_params(layout, commitment, pcs_params, statement, t)
    }

    /// Bind the layout, the public `statement`, and `commitment` under explicit canonical
    /// [`BinPcsParams`] matching `layout.committed_vars()`.
    pub fn new_with_params(
        layout: Layout,
        commitment: &BinCommitment,
        pcs_params: BinPcsParams,
        statement: &[u8],
        t: &mut BinTranscript,
    ) -> Result<Self, SlabError<core::convert::Infallible>> {
        if !pcs_params.target.is_deployable() {
            return Err(SlabError::Pcs(BinPcsError::Shape));
        }
        let canonical = pcs_params.canonical().map_err(SlabError::Pcs)?;
        if pcs_params != canonical || pcs_params.bit_vars != layout.committed_vars() {
            return Err(SlabError::Pcs(BinPcsError::Shape));
        }
        let bound = bind(&layout, &pcs_params, statement, commitment, t);
        Ok(Self { layout, params: pcs_params, bound, commitment: commitment.clone(), claims: Vec::new(), lin: Vec::new(), bound_claims: BoundClaims::empty(), runs: 0 })
    }
}

impl<E: ChallengeField> SlabVerifier<E> {
    /// This verifier over the challenge field `F`, before any coprocessor has run.
    pub fn over<F: ChallengeField>(self) -> SlabVerifier<F> {
        assert!(self.claims.is_empty() && self.lin.is_empty() && self.runs == 0, "a slab verifier's field is chosen before its first run");
        SlabVerifier {
            layout: self.layout,
            params: self.params,
            bound: self.bound,
            commitment: self.commitment,
            claims: Vec::new(),
            lin: Vec::new(),
            bound_claims: self.bound_claims,
            runs: 0,
        }
    }

    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    pub fn params(&self) -> &BinPcsParams {
        &self.params
    }

    /// The transcript-bound statement token minted during [`Self::new`] / [`Self::new_with_params`].
    pub fn bound_statement(&self) -> &BoundStatement {
        &self.bound
    }

    /// The table claims collected so far, in the order the runs returned them.
    pub fn collected_claims(&self) -> &[Claim<E>] {
        &self.claims
    }

    /// Append externally verified table claims, absorbing their count, points and values into `t`
    /// before returning (`wire.md` §2.3, §9.5).
    pub fn push_claims(
        &mut self,
        claims: impl IntoIterator<Item = Claim<E>>,
        t: &mut BinTranscript,
    ) -> Result<(), SlabError<core::convert::Infallible>> {
        let added: Vec<Claim<E>> = claims.into_iter().collect();
        check_claims(&self.layout, &added)?;
        self.bound_claims.bind_external(&added, t);
        self.claims.extend(added);
        Ok(())
    }

    /// Take all collected claims (for batching into one reduced claim before finishing).
    pub fn take_claims(&mut self) -> Vec<Claim<E>> {
        core::mem::take(&mut self.claims)
    }

    /// Verify a coprocessor's proof and keep its claims for the opening.
    pub fn run<C: CoVerifier<E>>(&mut self, c: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), SlabError<C::Error>> {
        t.absorb_word(LABEL_RUN, self.runs);
        self.runs += 1;
        let start = Span::now();
        let claims = c.verify(&self.layout, proof, t).map_err(SlabError::Coprocessor)?;
        if trace_enabled() {
            trace("verify run", start, format_args!("{} claims", claims.len()));
        }
        check_claims(&self.layout, &claims)?;
        self.claims.extend(claims);
        Ok(())
    }

    /// Replay a coprocessor that ends in linear claims ([`SlabProver::run_linear`]).
    pub fn run_linear<C: LinCoVerifier<E>>(&mut self, c: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), SlabError<C::Error>> {
        if self.layout.is_tiled() {
            return Err(SlabError::ClaimShape);
        }
        t.absorb_word(LABEL_RUN, self.runs);
        self.runs += 1;
        let lin = c.verify(&self.layout, proof, t).map_err(SlabError::Coprocessor)?;
        self.lin.extend(lin);
        Ok(())
    }

    /// Run a custom (for example deferred/holographic) verifier closure under the exact same
    /// coprocessor run counter absorption as [`Self::run`].
    pub fn run_custom<X>(
        &mut self,
        t: &mut BinTranscript,
        f: impl FnOnce(&Layout, &mut BinTranscript) -> Result<Vec<Claim<E>>, X>,
    ) -> Result<(), SlabError<X>> {
        t.absorb_word(LABEL_RUN, self.runs);
        self.runs += 1;
        let claims = f(&self.layout, t).map_err(SlabError::Coprocessor)?;
        check_claims(&self.layout, &claims)?;
        self.claims.extend(claims);
        Ok(())
    }

    /// Check an opening made by [`SlabProver::open_direct`]: the one `BinPcs` opening of every
    /// collected claim, with no claim batch.
    pub fn finish_direct(self, opening: &SlabOpening<E>, t: &mut BinTranscript) -> Result<(), OpeningError> {
        if opening.commitment != self.commitment {
            return Err(OpeningError::Commitment);
        }
        if self.layout.is_tiled() || opening.batch.is_some() || self.claims.is_empty() || self.claims.len() > pcs::MAX_CLAIMS || !self.lin.is_empty() {
            return Err(OpeningError::Batch(ClaimBatchError::Shape));
        }
        t.align();
        Ok(pcs::verify_bound(&self.bound, &self.commitment, &self.claims, &opening.pcs, t)?)
    }
}

/// The batched endings, at the fields the claim batch's verifier runs over.
impl<E: MulField> SlabVerifier<E> {
    /// Check an opening made by [`SlabProver::open_linear`]: the claim batch over the point claims
    /// and the linear claims, every claim's weight at its end point checked against this
    /// verifier's own evaluation, then the one opening.
    pub fn finish_linear(self, opening: &LinearOpening<E>, t: &mut BinTranscript) -> Result<(), OpeningError> {
        let o = &opening.opening;
        if o.commitment != self.commitment {
            return Err(OpeningError::Commitment);
        }
        let batch = o.batch.as_ref().ok_or(OpeningError::Batch(ClaimBatchError::Shape))?;
        if self.lin.is_empty() || self.layout.is_tiled() {
            return Err(OpeningError::Batch(ClaimBatchError::Shape));
        }
        let linear: Vec<(WeightAt<'_, E>, E)> = self.lin.iter().map(|l| (&*l.weight as WeightAt<'_, E>, l.value)).collect();
        let claim = crate::claim_batch::verify_claim_batch_linear(
            &self.bound_claims,
            self.layout.committed_vars(),
            &self.claims,
            &linear,
            batch,
            &opening.weights,
            t,
        )
        .map_err(OpeningError::Batch)?;
        t.align();
        Ok(pcs::verify_bound(&self.bound, &self.commitment, &[claim], &o.pcs, t)?)
    }

    /// Check the one opening of every collected claim. Until this returns `Ok`, nothing a
    /// coprocessor accepted is established.
    pub fn finish(self, opening: &SlabOpening<E>, t: &mut BinTranscript) -> Result<(), OpeningError> {
        let claims = self.opening_claims(opening, t)?;
        Ok(pcs::verify_bound(&self.bound, &self.commitment, &claims, &opening.pcs, t)?)
    }

    /// The claims the one opening is checked against (the collected claims, batched), leaving `t`
    /// aligned where [`pcs::verify_bound`] starts: what `finish` checks, for a verifier of the
    /// opening that runs elsewhere (the `BinPcs` verifier as a `sem_vm` program resumes from
    /// `t.state()`).
    pub fn opening_claims(&self, opening: &SlabOpening<E>, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, OpeningError> {
        if opening.commitment != self.commitment {
            return Err(OpeningError::Commitment);
        }
        self.deferred_claims(opening.batch.as_ref(), t)
    }

    /// [`Self::opening_claims`] of a table handed over unopened ([`SlabProver::defer`]): the
    /// claims an opening of this verifier's root must prove, from the claim batch alone.
    pub fn deferred_claims(&self, batch: Option<&ClaimBatchProof<E>>, t: &mut BinTranscript) -> Result<Vec<Claim<E>>, OpeningError> {
        if !self.lin.is_empty() {
            return Err(OpeningError::Batch(ClaimBatchError::Shape));
        }
        let claims = consolidated(&self.layout, &self.claims, &self.bound_claims, batch, t)?;
        t.align();
        Ok(claims)
    }

    /// Check the one opening using an external consensus PoW payload.
    pub fn finish_with_external_pow(
        self,
        opening: &SlabOpening<E>,
        external_pow: &[u8],
        t: &mut BinTranscript,
    ) -> Result<(), OpeningError> {
        let claims = self.opening_claims(opening, t)?;
        Ok(pcs::verify_bound_with_external_pow(&self.bound, &self.commitment, &claims, &opening.pcs, external_pow, t)?)
    }
}

/// The endings that defer the tiling to a carried public matrix, at `GF(2^320)`.
impl SlabVerifier {
    /// Collect prover-side tiling-weight advice for `opening`'s claim batch (empty when the opening
    /// has no claim batch). Does not modify `self`.
    pub fn collect_tiling_advice(&self, opening: &SlabOpening, t: &mut BinTranscript) -> Result<Vec<BinExt>, OpeningError> {
        if opening.commitment != self.commitment {
            return Err(OpeningError::Commitment);
        }
        match (batched(&self.layout, &self.claims), opening.batch.as_ref()) {
            (false, None) => Ok(Vec::new()),
            (true, Some(b)) => {
                let (r, _) = verify_claim_batch_bound_in(&self.bound_claims, &self.layout, &self.claims, b, t)
                    .map_err(OpeningError::Batch)?;
                crate::claim_batch::collect_tiling_advice(&self.layout, &self.claims, &r)
                    .map_err(OpeningError::Batch)
            }
            _ => Err(OpeningError::Batch(ClaimBatchError::Shape)),
        }
    }

    /// Deferred/holographic [`Self::opening_claims`]: verifies the claim batch without calling
    /// `Layout::terms`, emitting `ClaimBatchTiling` obligations targeting `tiling_matrix_id` into
    /// `acc`.
    pub fn opening_claims_deferred(
        &self,
        tiling_matrix_id: dsig_binfield::BinDigest,
        opening: &SlabOpening,
        tiling_vals: &[BinExt],
        acc: &mut dyn crate::carried_public::DeferredPublicEval,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>, OpeningError> {
        if opening.commitment != self.commitment {
            return Err(OpeningError::Commitment);
        }
        if !self.lin.is_empty() {
            return Err(OpeningError::Batch(ClaimBatchError::Shape));
        }
        let claims = match (batched(&self.layout, &self.claims), opening.batch.as_ref()) {
            (false, None) => {
                if !tiling_vals.is_empty() {
                    return Err(OpeningError::Batch(ClaimBatchError::Shape));
                }
                self.claims.clone()
            }
            (true, Some(b)) => vec![
                crate::claim_batch::verify_claim_batch_bound_deferred(
                    &self.bound_claims,
                    tiling_matrix_id,
                    self.layout.bit_vars(),
                    self.layout.committed_vars(),
                    &self.claims,
                    b,
                    tiling_vals,
                    acc,
                    t,
                )
                .map_err(OpeningError::Batch)?,
            ],
            _ => return Err(OpeningError::Batch(ClaimBatchError::Shape)),
        };
        t.align();
        Ok(claims)
    }

    /// Deferred/holographic [`Self::finish`]: verifies the claim batch in deferred mode (emitting
    /// tiling obligations into `acc`) and checks the single `BinPcs` opening.
    pub fn finish_deferred(
        self,
        tiling_matrix_id: dsig_binfield::BinDigest,
        opening: &SlabOpening,
        tiling_vals: &[BinExt],
        acc: &mut dyn crate::carried_public::DeferredPublicEval,
        t: &mut BinTranscript,
    ) -> Result<(), OpeningError> {
        let claims = self.opening_claims_deferred(tiling_matrix_id, opening, tiling_vals, acc, t)?;
        Ok(pcs::verify_bound(&self.bound, &self.commitment, &claims, &opening.pcs, t)?)
    }
}

#[cfg(test)]
#[test]
fn releasing_the_logical_table_preserves_the_opening() {
    use crate::Axis;
    let tiled = Layout::tiled(&[("data", &[Axis::zero(10, 500)])]).unwrap();
    let plain = Layout::new(&[("data", 16)]).unwrap();
    for layout in [tiled, plain] {
        let mut words = vec![0u64; layout.words()];
        for (i, w) in words[..500].iter_mut().enumerate() {
            *w = (i * 17 + 3) as u64;
        }
        let mut t = BinTranscript::new(b"slab-tables");
        let mut p = SlabProver::commit(layout.clone(), words, BinTarget::Qrom128, Destination::Offchain, b"stmt", &mut t).unwrap();
        let claims: Vec<_> = (0..2).map(|_| {
            let z = t.challenge_exts(layout.bit_vars());
            let v = dsig_binfield::poly::mle_eval_bits(&p.words, &z);
            (z, v)
        }).collect();
        p.push_claims(claims, &mut t).unwrap();
        if layout.is_tiled() {
            let dense = p.dense.take().unwrap();
            let packed = p.packed_for_opening();
            assert_eq!(dsig_binfield::gf64::as_words(&packed), dense);
            assert_eq!(p.committed_words(), dense);
        }
        let mut reference = t.clone();
        let (batch, claims) = consolidate(&layout, p.committed_words(), &p.claims, &p.bound_claims, &mut reference).unwrap();
        reference.align();
        let pcs = pcs::open_bound(&p.bound, &p.state, &claims, &mut reference).unwrap();
        let want = SlabOpening { commitment: p.commitment().clone(), batch, pcs };
        let deferred = p.defer(&mut t).unwrap();
        assert_eq!(deferred.claims, claims);
        assert_eq!(deferred.open(&mut t).unwrap().to_bytes(), want.to_bytes());
        assert_eq!(t.device_duplex(), reference.device_duplex());
    }
}

#[cfg(test)]
mod tests {
    /// A trace line that standard error does not take is dropped, and the traced process goes on.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_trace_survives_a_full_stderr() {
        const CHILD: &str = "DSIG_SLAB_TRACE_CHILD";
        if std::env::var_os(CHILD).is_some() {
            assert!(super::trace_enabled());
            super::PhaseTimer::start().lap("receiver");
            return;
        }
        let full = std::fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
        let child = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "slab::tests::a_trace_survives_a_full_stderr", "--nocapture"])
            .env(CHILD, "1")
            .env("DSIG_SLAB_TRACE", "1")
            .stderr(full)
            .output()
            .unwrap();
        assert!(child.status.success(), "the traced process exited with {}", child.status);
        assert!(String::from_utf8_lossy(&child.stdout).contains("1 passed"));
    }
}
