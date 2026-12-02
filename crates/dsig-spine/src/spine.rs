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

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpineError<E> {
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
pub struct SpineOpening {
    pub commitment: BinCommitment,
    pub pcs: BinPcsProof,
}

impl SpineOpening {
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

fn bind(layout: &Layout, target: BinTarget, statement: &[u8], commitment: &BinCommitment, t: &mut BinTranscript) {
    t.absorb(LABEL_LAYOUT, &layout.descriptor());
    t.absorb(LABEL_LAYOUT, &[(target == BinTarget::Qrom128) as u8]);
    t.absorb(LABEL_STATEMENT, statement);
    t.absorb_digest(LABEL_ROOT, &commitment.root);
}

fn params<E>(layout: &Layout, target: BinTarget) -> Result<BinPcsParams, SpineError<E>> {
    BinPcsParams::new(layout.bit_vars(), 2, 3, target).map_err(SpineError::Pcs)
}

fn check_claims<E>(layout: &Layout, claims: &[Claim]) -> Result<(), SpineError<E>> {
    if claims.iter().all(|(z, _)| z.len() == layout.bit_vars()) { Ok(()) } else { Err(SpineError::ClaimShape) }
}

pub struct SpineProver {
    layout: Layout,
    params: BinPcsParams,
    words: Vec<u64>,
    state: BinProverState,
    claims: Vec<Claim>,
    runs: u64,
}

impl SpineProver {
    /// Commit `words` (the whole table, `layout.words()` words) and bind the layout, the public
    /// `statement` and the root into `t`.
    pub fn commit(
        layout: Layout,
        words: Vec<u64>,
        target: BinTarget,
        statement: &[u8],
        t: &mut BinTranscript,
    ) -> Result<Self, SpineError<core::convert::Infallible>> {
        if words.len() != layout.words() {
            return Err(SpineError::TableSize);
        }
        let params = params(&layout, target)?;
        let (commitment, state) = pcs::commit(&params, &words);
        bind(&layout, target, statement, &commitment, t);
        Ok(Self { layout, params, words, state, claims: Vec::new(), runs: 0 })
    }

    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    pub fn commitment(&self) -> &BinCommitment {
        self.state.commitment()
    }

    /// Number of claims collected so far.
    pub fn claims(&self) -> usize {
        self.claims.len()
    }

    /// Run a coprocessor and keep its claims for the opening.
    pub fn run<C: CoProver>(&mut self, c: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, SpineError<C::Error>> {
        t.absorb(LABEL_RUN, &self.runs.to_le_bytes());
        self.runs += 1;
        let table = Bits { layout: &self.layout, words: &self.words };
        let (proof, claims) = c.prove(&table, rng, t).map_err(SpineError::Coprocessor)?;
        check_claims(&self.layout, &claims)?;
        self.claims.extend(claims);
        Ok(proof)
    }

    /// Open every collected claim together.
    pub fn open(self, t: &mut BinTranscript) -> Result<SpineOpening, BinPcsError> {
        let pcs = pcs::open(&self.params, &self.state, &self.claims, t)?;
        Ok(SpineOpening { commitment: self.state.commitment().clone(), pcs })
    }
}

pub struct SpineVerifier {
    layout: Layout,
    params: BinPcsParams,
    commitment: BinCommitment,
    claims: Vec<Claim>,
    runs: u64,
}

impl SpineVerifier {
    /// Bind the layout, the public `statement` and the root of `opening` into `t`.
    pub fn new(
        layout: Layout,
        commitment: &BinCommitment,
        target: BinTarget,
        statement: &[u8],
        t: &mut BinTranscript,
    ) -> Result<Self, SpineError<core::convert::Infallible>> {
        let params = params(&layout, target)?;
        bind(&layout, target, statement, commitment, t);
        Ok(Self { layout, params, commitment: commitment.clone(), claims: Vec::new(), runs: 0 })
    }

    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    /// Verify a coprocessor's proof and keep its claims for the opening.
    pub fn run<C: CoVerifier>(&mut self, c: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), SpineError<C::Error>> {
        t.absorb(LABEL_RUN, &self.runs.to_le_bytes());
        self.runs += 1;
        let claims = c.verify(&self.layout, proof, t).map_err(SpineError::Coprocessor)?;
        check_claims(&self.layout, &claims)?;
        self.claims.extend(claims);
        Ok(())
    }

    /// Check the one opening of every collected claim. Until this returns `Ok`, nothing a
    /// coprocessor accepted is established.
    pub fn finish(self, opening: &BinPcsProof, t: &mut BinTranscript) -> Result<(), BinPcsError> {
        pcs::verify(&self.params, &self.commitment, &self.claims, opening, t)
    }
}
