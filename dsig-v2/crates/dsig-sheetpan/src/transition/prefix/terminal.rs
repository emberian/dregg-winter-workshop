//! A terminal receipt of the cycle: the last node's table is committed and
//! opened by the Ring71 lattice wrap of `dsig-compress` instead of BinPcs.
//!
//! The statement, the carry and the three reductions (Keccak, lookup and
//! unified) are those of an ordinary receipt under the same registered key,
//! so the receiver's decision is the same two checks with another opening:
//! one verification under the Base or Step key and one evaluation of the
//! registered line polynomial. A terminal receipt ends a history. A Step
//! verifies BinPcs openings and cannot take it as its child.
//!
//! This is compression and not hiding. The lattice opening is masked, but
//! the three reductions are sent as the transparent prover sends them, and
//! they are functions of the table. A hiding last node needs the unified
//! and Keccak reductions to run in `dsig_slab::hidden`'s mode
//! (`UnifiedStepCo` and `KeccakCo` implement only the transparent traits).
//! What then remains in the clear is the carry, which
//! `PanZk.Zkvm.CycleSeal.carry_eq_sim` shows to be a function of the
//! registered polynomial and the transcript draws.
use super::*;
use dsig_compress::{
    SecurityTier, SlabAkitaParams, SlabAkitaProof, SlabAkitaProver, SlabAkitaVerifier,
};
use dsig_slab::SelfShoutProof;

const LABEL: &[u8] = b"dsig-sheetpan/cycle/terminal/v1";
const TAG: &[u8; 4] = b"SCYT";

fn params(key: &Key) -> Result<SlabAkitaParams, String> {
    SlabAkitaParams::for_layout_with_tier(&key.layout, SecurityTier::Standard128)
        .ok_or_else(|| "no lattice parameters for this table".to_string())
}

// The transparent opening binds the layout through the BinPcs statement.
// The lattice commitment binds only the table size, so bind it here.
fn transcript(key: &Key) -> BinTranscript {
    let mut t = BinTranscript::new(LABEL);
    t.absorb_words(b"layout", &key.layout.descriptor_words());
    t
}

fn unified<'a>(key: &'a Key, values: &'a [u64]) -> UnifiedStepCo<'a> {
    UnifiedStepCo {
        spec: &key.spec,
        vk_digest: key.spec.spec_digest(),
        dynamic_values: values,
        // The lattice opening batches every claim itself.
        prior_claims: &[],
    }
}

pub(super) fn prove(
    key: &Key,
    values: &[u64],
    words: Vec<u64>,
    seed: [u8; 32],
) -> Result<Vec<u8>, String> {
    let params = params(key)?;
    let mut t = transcript(key);
    let mut rng = XofRng::from_seed(seed);
    let mut sp = SlabAkitaProver::commit(
        params.clone(),
        key.layout.clone(),
        words,
        &key.statement(values),
        &mut rng,
        &mut t,
    )
    .map_err(reason)?;
    let mut w = Writer::new();
    w.tag(TAG);
    let mut emit = |bytes: Vec<u8>| {
        w.count(bytes.len());
        w.part(&bytes)
    };
    for k in &key.keccak {
        emit(sp.run(k, &mut rng, &mut t).map_err(reason)?.to_bytes());
    }
    emit(
        sp.run(&key.lookup, &mut rng, &mut t)
            .map_err(reason)?
            .to_bytes(),
    );
    emit(
        sp.run(&unified(key, values), &mut rng, &mut t)
            .map_err(reason)?
            .to_bytes(),
    );
    emit(sp.open(&mut t).map_err(reason)?.to_bytes(&params));
    Ok(w.finish())
}

pub(super) fn verify(key: &Key, values: &[u64], packet: &[u8]) -> Result<(), String> {
    const BAD: &str = "malformed terminal proof";
    let params = params(key)?;
    let mut r = Reader::new(packet);
    r.tag(TAG).ok_or(BAD)?;
    let mut parts = Vec::with_capacity(key.keccak.len() + 3);
    for _ in 0..key.keccak.len() + 3 {
        let len = r.count().ok_or(BAD)?;
        parts.push(r.part(len).ok_or(BAD)?);
    }
    r.finish().ok_or(BAD)?;
    let n = key.keccak.len();
    let lookup = SelfShoutProof::from_bytes(parts[n]).ok_or(BAD)?;
    let u = UnifiedStepProof::from_bytes(parts[n + 1]).ok_or(BAD)?;
    let opening = SlabAkitaProof::from_bytes(&params, parts[n + 2]).ok_or(BAD)?;
    let mut t = transcript(key);
    let mut sv = SlabAkitaVerifier::new(
        params,
        key.layout.clone(),
        &opening.root,
        &key.statement(values),
        &mut t,
    )
    .map_err(reason)?;
    for (k, wire) in key.keccak.iter().zip(&parts) {
        sv.run(k, &GkrProof::from_bytes(wire).ok_or(BAD)?, &mut t)
            .map_err(reason)?;
    }
    sv.run(&key.lookup, &lookup, &mut t).map_err(reason)?;
    sv.run(&unified(key, values), &u, &mut t).map_err(reason)?;
    sv.finish(&opening, &mut t).map_err(reason)
}

impl Cycle<'_, '_> {
    /// As [`Cycle::advance`], ending the history: the new receipt carries a
    /// lattice opening and cannot be advanced again.
    pub fn advance_terminal(
        &self,
        count: Count,
        bytes: &[u8],
        witness: &[u64],
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        let frame = self.read(count, bytes)?;
        self.program
            .check(&frame.work[..self.program.state_words()], witness)?;
        self.advance_frame(
            frame,
            count,
            witness,
            seed,
            |old, fresh, out| self.quotient(old, fresh, out),
            true,
        )
    }

    /// The carried line claim of a receipt of either kind, as the words of
    /// its 224 field elements. Beside the statement it is the one part of
    /// a receipt that a hiding last node leaves in the clear.
    pub fn carry_words(&self, count: Count, bytes: &[u8]) -> Result<Vec<u64>, StepError> {
        let mut out = vec![];
        encode(&mut out, &self.read(count, bytes)?.carry);
        Ok(out)
    }

    /// Decide a terminal receipt as [`Cycle::verify`] decides an ordinary
    /// one, and return the statement it proves.
    pub fn verify_terminal(&self, count: Count, bytes: &[u8]) -> Result<Accepted, StepError> {
        self.decide(count, bytes, true)
    }
}
