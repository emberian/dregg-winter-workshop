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
//! The lattice ending is compression and not hiding. Its opening is
//! masked, but the three reductions are sent as the transparent prover
//! sends them, and they are functions of the table.
//!
//! A sealed receipt is the hiding ending: the same table and statement,
//! committed by `dsig_slab::zk`'s uniform opening, with every Keccak
//! coprocessor, the lookup and the unified reduction run in
//! `dsig_slab::hidden`'s mode. Every message is padded by a slot of the
//! mask bank committed with the table, every check of the receiver is a
//! linear query on that bank, and the one opening answers them. What it
//! leaves in the clear is the statement and the carry, which
//! `PanZk.Zkvm.CycleSeal.carry_eq_sim` shows to be a function of the
//! registered polynomial and the transcript draws.
use super::*;
use dsig_binfield::BinZkProfile;
use dsig_compress::{
    SecurityTier, SlabOuterLabParams, SlabOuterLabProof, SlabOuterLabProver, SlabOuterLabVerifier,
};
use dsig_slab::PointerLinkProof;
use dsig_slab::hidden::{Coprocessor, FieldPayload, HiddenProof};
use dsig_slab::zk::{ZkSlabError, ZkSlabProver, ZkSlabVerifier, ZkUniformOpening};

const LABEL: &[u8] = b"dsig-sheetpan/cycle/terminal/v1";
const TAG: &[u8; 4] = b"SCYT";
const SEALED_LABEL: &[u8] = b"dsig-sheetpan/cycle/sealed/v1";
const SEALED_TAG: &[u8; 4] = b"SCYZ";
/// 128-bit QROM soundness for the uniform opening's queries and trees.
const SEALED_PROFILE: BinZkProfile = BinZkProfile::Standard128;
/// Restarts of a sealing whose uniform rows drew a degenerate coin
/// (`ZkSlabError::GeneralPosition`, each with probability under 2^-252).
const SEALED_RETRIES: usize = 16;

fn params(key: &Key) -> Result<SlabOuterLabParams, String> {
    SlabOuterLabParams::for_layout_with_tier(&key.layout, SecurityTier::Standard128)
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
        bound: false,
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
    let mut sp = SlabOuterLabProver::commit(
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

// The layout and the mask shapes of every coprocessor in run order: the
// uniform opening binds its own statement, but not the layout's segments.
fn sealed_transcript(key: &Key) -> BinTranscript {
    let mut t = BinTranscript::new(SEALED_LABEL);
    t.absorb_words(b"layout", &key.layout.descriptor_words());
    t
}

fn sealed_shapes(key: &Key, unified: &UnifiedStepCo<'_>) -> Vec<Vec<Vec<usize>>> {
    let l = &key.layout;
    key.keccak
        .iter()
        .map(|k| k.hidden_shape(l).mask_shape())
        .chain([key.lookup.hidden_shape(l).mask_shape(), unified.hidden_shape(l).mask_shape()])
        .collect()
}

/// Seal the last node: the table and statement of an ordinary receipt
/// under `key`, proved in the hiding mode.
pub(super) fn prove_sealed(
    key: &Key,
    values: &[u64],
    words: Vec<u64>,
    seed: [u8; 32],
) -> Result<Vec<u8>, String> {
    let uni = unified(key, values);
    let shapes = sealed_shapes(key, &uni);
    let statement = key.statement(values);
    let mut rng = XofRng::from_seed(seed);
    for _ in 0..SEALED_RETRIES {
        let mut t = sealed_transcript(key);
        let mut sp = ZkSlabProver::commit_uniform(
            key.layout.clone(),
            &words,
            &shapes,
            &statement,
            SEALED_PROFILE,
            &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Chain),
            &mut rng,
            &mut t,
        )
        .map_err(reason)?;
        let mut w = Writer::new();
        w.tag(SEALED_TAG);
        for k in &key.keccak {
            let p = sp.run_hidden(k, &mut rng, &mut t).map_err(reason)?;
            p.write_with(&mut w, &p.inner().to_bytes());
        }
        let p = sp.run_hidden(&key.lookup, &mut rng, &mut t).map_err(reason)?;
        p.write_with(&mut w, &p.inner().to_bytes());
        let p = sp.run_hidden(&uni, &mut rng, &mut t).map_err(reason)?;
        p.write_with(&mut w, &p.inner().to_bytes());
        match sp.open_uniform(&mut t) {
            Ok(opening) => {
                let bytes = opening.to_bytes();
                w.count(bytes.len());
                w.part(&bytes);
                return Ok(w.finish());
            }
            Err(ZkSlabError::GeneralPosition) => continue,
            Err(e) => return Err(reason(e)),
        }
    }
    Err("sealing: no uniform rows in general position".into())
}

/// Decide a sealed last node from its bytes: every coprocessor replayed in
/// the hiding mode and the uniform opening checked against the bank
/// queries they leave.
pub(super) fn verify_sealed(key: &Key, values: &[u64], packet: &[u8]) -> Result<(), String> {
    const BAD: &str = "malformed sealed proof";
    let uni = unified(key, values);
    let shapes = sealed_shapes(key, &uni);
    let mut r = Reader::new(packet);
    r.tag(SEALED_TAG).ok_or(BAD)?;
    let keccak = key
        .keccak
        .iter()
        .map(|_| HiddenProof::read_with(&mut r, GkrProof::from_bytes).ok_or(BAD))
        .collect::<Result<Vec<_>, _>>()?;
    let lookup = HiddenProof::read_with(&mut r, PointerLinkProof::from_bytes).ok_or(BAD)?;
    let reduction = HiddenProof::read_with(&mut r, FieldPayload::from_bytes).ok_or(BAD)?;
    let len = r.count().ok_or(BAD)?;
    let opening = ZkUniformOpening::from_bytes(r.part(len).ok_or(BAD)?).ok_or(BAD)?;
    r.finish().ok_or(BAD)?;
    let mut t = sealed_transcript(key);
    let mut sv = ZkSlabVerifier::new_uniform(
        key.layout.clone(),
        &shapes,
        &opening,
        &key.statement(values),
        SEALED_PROFILE,
        &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Chain),
        &mut t,
    )
    .map_err(reason)?;
    for (k, p) in key.keccak.iter().zip(&keccak) {
        sv.run_hidden(k, p, &mut t).map_err(reason)?;
    }
    sv.run_hidden(&key.lookup, &lookup, &mut t).map_err(reason)?;
    sv.run_hidden(&uni, &reduction, &mut t).map_err(reason)?;
    sv.finish_uniform(&opening, &mut t).map_err(reason)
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
    let lookup = PointerLinkProof::from_bytes(parts[n]).ok_or(BAD)?;
    let u = UnifiedStepProof::from_bytes(parts[n + 1]).ok_or(BAD)?;
    let opening = SlabOuterLabProof::from_bytes(&params, parts[n + 2]).ok_or(BAD)?;
    let mut t = transcript(key);
    let mut sv = SlabOuterLabVerifier::new(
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

impl Cycle {
    /// Decide an ordinary SCYC Step from one verified leaf (fan two, deferred slot zero).
    /// The receiver supplies both the registration and the entire expected statement. In
    /// particular, register the flat evaluator from the trusted statement: the four cycle
    /// key digests alone do not identify it. Compute the expected digest with
    /// [`Program::leaf_digest`] followed by [`Program::digest`].
    ///
    /// Like [`Cycle::verify`], this checks only what the registered rows and map establish.
    /// It does not establish a binding absent from those rows, or make the receipt hiding.
    pub fn verify_one_step(&self, bytes: &[u8], expected: &Accepted) -> Result<Accepted, StepError> {
        const ONE: Count = [1, 0, 0, 0, 0];
        if !matches!(&self.start, Start::Verified(r) if r.defers() && r.flat == 0)
            || !matches!(self.maps.deferred.as_slice(), [d] if d.index == 0)
            || self.shared_arity() != Some(2)
            || self.program.copies() != 1
            || self.program.ports().state_out.len() != self.program.state_words()
        {
            return Err(StepError::BadStatement("expected a verified tree with one map at slot zero"));
        }
        let frame = self.read(ONE, bytes)?;
        // Both Join and Shared can also have size one.
        if frame.kind != ck::STEP {
            return Err(StepError::BadStatement("expected a cycle Step"));
        }
        // The flat endpoint at slot zero and the fresh Base endpoint have both bits zero.
        // Check the restriction on the received point. The third selector remains a field
        // element and the ordinary blend decides the full equation, including its endpoints.
        let form = self.maps.form;
        let hi = form.hi().ok_or(StepError::BadStatement("expected tree selectors"))?;
        if frame.carry[form.lo()] != E::ZERO || frame.carry[hi] != E::ZERO {
            return Err(StepError::BadStatement("unexpected cycle map selectors"));
        }
        let end = self.program.state_words() + self.program.public_words();
        if frame.work[end..frame.work.len() - 4].iter().any(|&w| w != 0) {
            return Err(StepError::BadStatement("nonzero cycle statement padding"));
        }

        // The same two checks as decide(Open). pins supplies the registered Step, Join and
        // fourth digests. The Base digest is fixed in the Step key itself.
        let (key, pins) = self.pins(&frame, ONE)?;
        key.verify_values(&pins, frame.proof).map_err(StepError::Verifier)?;
        let mut phase = dsig_slab::slab::PhaseTimer::start();
        let got = self.accept(frame)?;
        phase.lap("cycle/decision: carried equation");
        if &got != expected {
            return Err(StepError::BadStatement("unexpected cycle Step statement"));
        }
        Ok(got)
    }

    /// For a registered kind (0 Base, 1 Step, 2 Join, 3 Shared), the recorded tape's
    /// `[steps, explicit multiplication steps, registers, evaluations since registration]`.
    /// A table step is one instruction. Use opcount to include products inside table steps.
    /// Calls include the neutral carry check and concurrent users of this registration.
    pub fn key_weight_work(&self, kind: usize) -> Option<[usize; 4]> {
        Some(self.maps.codes.get(kind)?.as_ref()?.work())
    }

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
            Ending::Lattice,
        )
    }

    /// As [`Cycle::advance`], ending the history with a sealed receipt:
    /// the last node is proved in the hiding mode, so beside its statement
    /// only the carry is in the clear.
    pub fn advance_sealed(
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
            Ending::Sealed,
        )
    }

    /// Decide a sealed receipt as [`Cycle::verify`] decides an ordinary
    /// one, and return the statement it proves.
    pub fn verify_sealed(&self, count: Count, bytes: &[u8]) -> Result<Accepted, StepError> {
        self.decide(count, bytes, Ending::Sealed)
    }

    /// The carried line claim of a receipt of any kind, as the words of
    /// its 224 field elements. Beside the statement it is the one part of
    /// a sealed receipt in the clear.
    pub fn carry_words(&self, count: Count, bytes: &[u8]) -> Result<Vec<u64>, StepError> {
        let mut out = vec![];
        encode(&mut out, &self.read(count, bytes)?.carry);
        Ok(out)
    }

    /// Decide a terminal receipt as [`Cycle::verify`] decides an ordinary
    /// one, and return the statement it proves.
    pub fn verify_terminal(&self, count: Count, bytes: &[u8]) -> Result<Accepted, StepError> {
        self.decide(count, bytes, Ending::Lattice)
    }
}
