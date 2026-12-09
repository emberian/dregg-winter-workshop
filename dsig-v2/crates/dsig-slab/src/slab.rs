//! The batched opening: commit once, run coprocessors, open every claim together.

use dsig_binfield::pcs::{self, BinCommitment, BinPcsError, BinPcsParams, BinPcsProof, BinProverState};
use dsig_binfield::{BinExt, BinTarget, BinTranscript};
use dsig_field::rng::XofRng;

use crate::layout::{Layout, SegId};

/// `m~(z) = v` on the whole table (`z.len() == layout.bit_vars()`).
pub type Claim = (Vec<BinExt>, BinExt);

const LABEL_LAYOUT: &[u8] = b"dsig-spine/layout";
const LABEL_STATEMENT: &[u8] = b"dsig-spine/statement";
const LABEL_ROOT: &[u8] = b"dsig-spine/root";
const LABEL_RUN: &[u8] = b"dsig-spine/coprocessor";

/// `DSIG_SLAB_TRACE=1` prints the wall time and claim count of every commit, coprocessor run and
/// opening of a [`SlabProver`] or [`crate::zk::ZkSlabProver`] to stderr, so a system built on the slab can see where its proving
/// time goes without instrumenting each caller.
pub(crate) fn trace_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("DSIG_SLAB_TRACE").is_some_and(|v| v != "0"))
}

pub(crate) fn trace(what: &str, start: std::time::Instant, detail: core::fmt::Arguments<'_>) {
    eprintln!("[slab] {:>9.3} ms  {what}  {detail}", start.elapsed().as_secs_f64() * 1e3);
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlabError<E> {
    /// The table does not have `layout.words()` words.
    TableSize,
    /// A coprocessor returned a claim whose point is not a table point.
    ClaimShape,
    Pcs(BinPcsError),
    Coprocessor(E),
}

/// The prover's view of the committed table.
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

/// The proving half of a coprocessor.
pub trait CoProver {
    type Proof;
    type Error;
    /// Run on `t`, which has absorbed the table's root, and return the proof together with the
    /// claims on the table that it reduces to. Must absorb everything [`CoVerifier::verify`] does.
    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(Self::Proof, Vec<Claim>), Self::Error>;
}

/// The verifying half of a coprocessor.
pub trait CoVerifier {
    type Proof;
    type Error;
    /// Replay the prover's transcript. If every returned claim is true of the committed table,
    /// the coprocessor's relation holds on its segments up to its own soundness error.
    fn verify(&self, layout: &Layout, proof: &Self::Proof, t: &mut BinTranscript) -> Result<Vec<Claim>, Self::Error>;
}

/// The root and the one opening of every claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlabOpening {
    pub commitment: BinCommitment,
    pub pcs: BinPcsProof,
}

impl SlabOpening {
    const WIRE_TAG: &'static [u8; 4] = b"SPO1";

    pub fn byte_len(&self) -> usize {
        Self::WIRE_TAG.len() + dsig_field::keccak::DIGEST_BYTES + self.pcs.to_bytes().len()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let pcs = self.pcs.to_bytes();
        let mut out = Vec::with_capacity(Self::WIRE_TAG.len() + dsig_field::keccak::DIGEST_BYTES + pcs.len());
        out.extend_from_slice(Self::WIRE_TAG);
        out.extend_from_slice(&self.commitment.root);
        out.extend_from_slice(&pcs);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let rest = bytes.strip_prefix(Self::WIRE_TAG.as_slice())?;
        let (root_bytes, pcs_bytes) = rest.split_at_checked(dsig_field::keccak::DIGEST_BYTES)?;
        let commitment = BinCommitment { root: root_bytes.try_into().ok()? };
        let pcs = BinPcsProof::from_bytes(pcs_bytes)?;
        Some(Self { commitment, pcs })
    }
}

fn bind(layout: &Layout, pcs_params: &BinPcsParams, statement: &[u8], commitment: &BinCommitment, t: &mut BinTranscript) {
    t.absorb(LABEL_LAYOUT, &layout.descriptor());
    t.absorb(LABEL_LAYOUT, &[(pcs_params.target == BinTarget::Qrom128) as u8]);
    if !pcs_params.is_legacy_uniform() {
        t.absorb(b"dsig-spine/pcs-params", &pcs_params.descriptor());
    }
    t.absorb(LABEL_STATEMENT, statement);
    t.absorb_digest(LABEL_ROOT, &commitment.root);
}

fn params<E>(layout: &Layout, target: BinTarget) -> Result<BinPcsParams, SlabError<E>> {
    BinPcsParams::new(layout.bit_vars(), 2, 3, target).map_err(SlabError::Pcs)
}

fn check_claims<E>(layout: &Layout, claims: &[Claim]) -> Result<(), SlabError<E>> {
    if claims.iter().all(|(z, _)| z.len() == layout.bit_vars()) { Ok(()) } else { Err(SlabError::ClaimShape) }
}

pub struct SlabProver {
    layout: Layout,
    params: BinPcsParams,
    words: Vec<u64>,
    state: BinProverState,
    claims: Vec<Claim>,
    runs: u64,
}

impl SlabProver {
    /// Commit `words` (the whole table, `layout.words()` words) and bind the layout, the public
    /// `statement` and the root into `t`.
    pub fn commit(
        layout: Layout,
        words: Vec<u64>,
        target: BinTarget,
        statement: &[u8],
        t: &mut BinTranscript,
    ) -> Result<Self, SlabError<core::convert::Infallible>> {
        let pcs_params = params(&layout, target)?;
        Self::commit_with_params(layout, words, pcs_params, statement, t)
    }

    /// Commit `words` under explicit canonical [`BinPcsParams`] (for example with pre-query PoW
    /// grinding or a custom folding schedule) matching `layout.bit_vars()`.
    pub fn commit_with_params(
        layout: Layout,
        words: Vec<u64>,
        pcs_params: BinPcsParams,
        statement: &[u8],
        t: &mut BinTranscript,
    ) -> Result<Self, SlabError<core::convert::Infallible>> {
        if words.len() != layout.words() {
            return Err(SlabError::TableSize);
        }
        let canonical = pcs_params.canonical().map_err(SlabError::Pcs)?;
        if pcs_params != canonical || pcs_params.bit_vars != layout.bit_vars() {
            return Err(SlabError::Pcs(BinPcsError::Shape));
        }
        let start = std::time::Instant::now();
        let (commitment, state) = pcs::commit(&pcs_params, &words);
        if trace_enabled() {
            trace("commit", start, format_args!("2^{} bits", layout.bit_vars()));
        }
        bind(&layout, &pcs_params, statement, &commitment, t);
        Ok(Self { layout, params: pcs_params, words, state, claims: Vec::new(), runs: 0 })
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
    pub fn run<C: CoProver>(&mut self, c: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, SlabError<C::Error>> {
        t.absorb(LABEL_RUN, &self.runs.to_le_bytes());
        self.runs += 1;
        let table = Bits { layout: &self.layout, words: &self.words };
        let start = std::time::Instant::now();
        let (proof, claims) = c.prove(&table, rng, t).map_err(SlabError::Coprocessor)?;
        if trace_enabled() {
            trace(core::any::type_name::<C>(), start, format_args!("+{} claims", claims.len()));
        }
        check_claims(&self.layout, &claims)?;
        self.claims.extend(claims);
        Ok(proof)
    }

    /// Open every collected claim together.
    pub fn open(self, t: &mut BinTranscript) -> Result<SlabOpening, BinPcsError> {
        let start = std::time::Instant::now();
        let pcs = pcs::open(&self.params, &self.state, &self.claims, t)?;
        if trace_enabled() {
            trace("open", start, format_args!("{} claims", self.claims.len()));
        }
        Ok(SlabOpening { commitment: self.state.commitment().clone(), pcs })
    }

    /// Open every collected claim together and also return each stage's `2^min(canopy_depth, height)`
    /// depth-`canopy_depth` Merkle canopy digests.
    pub fn open_with_canopy(
        self,
        canopy_depth: usize,
        t: &mut BinTranscript,
    ) -> Result<(SlabOpening, Vec<Vec<dsig_field::keccak::Digest>>), BinPcsError> {
        let (pcs, canopies) = pcs::open_with_canopy(&self.params, &self.state, &self.claims, canopy_depth, t)?;
        Ok((SlabOpening { commitment: self.state.commitment().clone(), pcs }, canopies))
    }

    /// Open every collected claim together using an external consensus PoW payload.
    pub fn open_with_external_pow(self, external_pow: &[u8], t: &mut BinTranscript) -> Result<SlabOpening, BinPcsError> {
        let pcs = pcs::open_with_external_pow(&self.params, &self.state, &self.claims, external_pow, t)?;
        Ok(SlabOpening { commitment: self.state.commitment().clone(), pcs })
    }

    /// Append externally produced table claims (for example from a batch reduction).
    pub fn push_claims(&mut self, claims: impl IntoIterator<Item = Claim>) -> Result<(), SlabError<core::convert::Infallible>> {
        let added: Vec<Claim> = claims.into_iter().collect();
        check_claims(&self.layout, &added)?;
        self.claims.extend(added);
        Ok(())
    }

    /// Take all collected claims (for batching into one reduced claim before opening).
    pub fn take_claims(&mut self) -> Vec<Claim> {
        core::mem::take(&mut self.claims)
    }

    /// Read-only access to the committed table words.
    pub fn words(&self) -> &[u64] {
        &self.words
    }
}

pub struct SlabVerifier {
    layout: Layout,
    params: BinPcsParams,
    commitment: BinCommitment,
    claims: Vec<Claim>,
    runs: u64,
}

impl SlabVerifier {
    /// Bind the layout, the public `statement` and the root of `opening` into `t`.
    pub fn new(
        layout: Layout,
        commitment: &BinCommitment,
        target: BinTarget,
        statement: &[u8],
        t: &mut BinTranscript,
    ) -> Result<Self, SlabError<core::convert::Infallible>> {
        let pcs_params = params(&layout, target)?;
        Self::new_with_params(layout, commitment, pcs_params, statement, t)
    }

    /// Bind the layout, the public `statement`, and `commitment` under explicit canonical
    /// [`BinPcsParams`] matching `layout.bit_vars()`.
    pub fn new_with_params(
        layout: Layout,
        commitment: &BinCommitment,
        pcs_params: BinPcsParams,
        statement: &[u8],
        t: &mut BinTranscript,
    ) -> Result<Self, SlabError<core::convert::Infallible>> {
        let canonical = pcs_params.canonical().map_err(SlabError::Pcs)?;
        if pcs_params != canonical || pcs_params.bit_vars != layout.bit_vars() {
            return Err(SlabError::Pcs(BinPcsError::Shape));
        }
        bind(&layout, &pcs_params, statement, commitment, t);
        Ok(Self { layout, params: pcs_params, commitment: commitment.clone(), claims: Vec::new(), runs: 0 })
    }

    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    pub fn params(&self) -> &BinPcsParams {
        &self.params
    }

    /// Append externally verified table claims.
    pub fn push_claims(&mut self, claims: impl IntoIterator<Item = Claim>) -> Result<(), SlabError<core::convert::Infallible>> {
        let added: Vec<Claim> = claims.into_iter().collect();
        check_claims(&self.layout, &added)?;
        self.claims.extend(added);
        Ok(())
    }

    /// Take all collected claims (for batching into one reduced claim before finishing).
    pub fn take_claims(&mut self) -> Vec<Claim> {
        core::mem::take(&mut self.claims)
    }

    /// Verify a coprocessor's proof and keep its claims for the opening.
    pub fn run<C: CoVerifier>(&mut self, c: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), SlabError<C::Error>> {
        t.absorb(LABEL_RUN, &self.runs.to_le_bytes());
        self.runs += 1;
        let claims = c.verify(&self.layout, proof, t).map_err(SlabError::Coprocessor)?;
        check_claims(&self.layout, &claims)?;
        self.claims.extend(claims);
        Ok(())
    }

    /// Check the one opening of every collected claim. Until this returns `Ok`, nothing a
    /// coprocessor accepted is established.
    pub fn finish(self, opening: &BinPcsProof, t: &mut BinTranscript) -> Result<(), BinPcsError> {
        pcs::verify(&self.params, &self.commitment, &self.claims, opening, t)
    }

    /// Check the one opening using an external consensus PoW payload.
    pub fn finish_with_external_pow(
        self,
        opening: &BinPcsProof,
        external_pow: &[u8],
        t: &mut BinTranscript,
    ) -> Result<(), BinPcsError> {
        pcs::verify_with_external_pow(&self.params, &self.commitment, &self.claims, opening, external_pow, t)
    }
}
