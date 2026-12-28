// SPDX-License-Identifier: AGPL-3.0-or-later
//! Limits of one draft. Never open an envelope or use its contents to size a
//! draft. Only the existing public reservations and actions run so far count.

use super::*;
use crate::core::{self, Inside};
use panzk_zkvm::solana_squared::collection::CollectionMove;

pub use crate::core::plan::{PlanError, ProgramBudget};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage { Raw, Published, Recursive }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Resource { Regions, Region(usize), ArenaWords, Hashes }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shortage {
    pub stage: Stage,
    pub resource: Resource,
    pub needed: usize,
    pub available: usize,
}

/// No room behind other actions says nothing about whether the action fits
/// by itself. Only a real attempt at the head of a fresh draft can tell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Capacity { RetryAlone, TooLargeAlone }

#[derive(Debug)]
pub enum Refusal {
    Short(Shortage),
    Proof(PlanError),
    First,
    Combination,
    Other(String),
}

impl From<String> for Refusal {
    fn from(reason: String) -> Self { Self::Other(reason) }
}

impl Refusal {
    pub(super) fn message(self) -> String {
        match self {
            // Do not put the usage of opened private orders in a receipt.
            Self::Short(_) => format!("{NO_ROOM} for it in its proof: send it for the next"),
            Self::First => format!("{NO_ROOM} for more than one credential action in a batch: send it for the next batch"),
            Self::Combination => format!("{NO_ROOM} for this combination of claims: send it for the next batch"),
            Self::Proof(e) => e.to_string(),
            Self::Other(e) => e,
        }
    }
}

/// Step counts including the publication blocks charged by admission.
#[derive(Debug)]
pub struct StepBudget {
    pub used: SemTileCounts,
    pub published_words: usize,
}

impl StepBudget {
    pub fn shortage(&self, stage: Stage, room: &SemTileCounts) -> Option<Shortage> {
        let used = &self.used;
        let over = |resource, needed, available| Shortage { stage, resource, needed, available };
        if used.activations.len() != room.activations.len() {
            return Some(over(Resource::Regions, used.activations.len(), room.activations.len()));
        }
        let pairs = used.activations.iter().zip(&room.activations).enumerate()
            .map(|(i, (&n, &m))| (Resource::Region(i), n, m));
        pairs.chain([
            (Resource::ArenaWords, used.arena_words, room.arena_words),
            (Resource::Hashes, used.hash_ops, room.hash_ops),
        ]).find_map(|(r, n, m)| (n > m).then(|| over(r, n, m)))
    }
}

impl Env {
    pub(super) fn measure(&self, batch: &mut Batch, beside: usize, stage: Stage) -> Result<Option<StepBudget>, Refusal> {
        let Some(room) = &self.room else { return Ok(None) };
        let mut used = batch.tile_counts().map_err(|e| Refusal::Other(format!("the ledger refuses it: {e:?}")))?;
        let overflow = || Refusal::Other("proof arena size overflow".into());
        let published_words = beside.checked_mul(4).ok_or_else(overflow)?;
        used.arena_words = used.arena_words.checked_add(published_words).ok_or_else(overflow)?;
        let budget = StepBudget { used, published_words };
        if !budget.used.fits(room) {
            return Err(Refusal::Short(budget.shortage(stage, room).expect("a failed tile bound")));
        }
        Ok(Some(budget))
    }
}

impl Work {
    /// Keep the incremental measurement of the raw prefix. Always roll the
    /// temporary seal back, on success as well as failure.
    pub(super) fn admission<T>(&mut self, env: &Env, inspect: impl FnOnce(&Batch, Option<StepBudget>) -> T) -> Result<T, Refusal> {
        if self.first_programs > 1 { return Err(Refusal::First); }
        if env.venues {
            let shown = self.shown();
            if shown.len() != self.batch.claims().len() {
                return Err(Refusal::Other("a claim that nothing in the batch shows".into()));
            }
            let direct = shown.iter().flatten().any(|p| matches!(p, Proof::Mosaic(_)));
            // A deferred sweep marks recursive. A pool has a visible order
            // beside it even when the pool's proof slot is still empty.
            let recursive = self.recursive || self.book.moves()
                || shown.iter().flatten().any(|p| core::is_taken_in(p));
            if (direct && recursive) || (!recursive && !mosaic::fits(&shown)) {
                return Err(Refusal::Combination);
            }
        }
        let shown: Vec<_> = self.proofs.iter().map(Option::as_ref).collect();
        env.custody_claims(self.batch.claims(), &shown).map_err(Refusal::Other)?;
        let raw = env.measure(&mut self.batch, 0, Stage::Raw)?;
        if self.book.is_empty() { return Ok(inspect(&self.batch, raw)); }
        self.batch.try_append(|batch| {
            let sealed = self.book.preview_seal(&self.state.names, &self.state.studio, batch, &env.bound_names, self.state.seq);
            Err(sealed.map_err(Refusal::Other).and_then(|()| {
                env.custody_claims(batch.claims(), &shown).map_err(Refusal::Other)?;
                let step = env.measure(batch, self.book.advice_blocks(), Stage::Published)?;
                Ok(inspect(batch, step))
            }))
        }).unwrap_err()
    }
}

/// Diagnostic for the current public prefix, never a promise that a final
/// proof exists. Pending private or producer work can still change the tape.
/// The prover plans again from the final claims and authenticated proofs.
#[derive(Debug)]
pub struct Budget {
    pub step: Option<StepBudget>,
    pub step_limit: Option<SemTileCounts>,
    /// The recursive raw child uses fold::room, not the standalone L1 key.
    /// This bound describes the current prefix and cannot size unseen work.
    pub recursive_limit: Option<SemTileCounts>,
    pub programs: Vec<ProgramBudget>,
    pub item_bytes: usize,
    /// The same nullifier reservation used by Env::orders_to_open.
    pub reserved_claim_bytes: usize,
    pub pending: bool,
}

impl Draft {
    pub fn capacity(&self, refusal: &str) -> Option<Capacity> {
        refusal.starts_with(NO_ROOM).then(|| if self.is_empty() { Capacity::TooLargeAlone } else { Capacity::RetryAlone })
    }

    fn pending_work(&self) -> bool {
        !self.offered_tickets.is_empty() || !self.swaps.is_empty()
            || !self.dealers.is_empty() || !self.ladders.is_empty() || !self.orders.is_empty()
    }

    /// Local, opt-in observation at proposal time. Never log a witness,
    /// verifier error text or the contents of an envelope. This cannot
    /// change what the sequencer takes, even if the output stream fails.
    pub(crate) fn write_proof_budget(&mut self, env: &Env, private: bool, out: &mut impl io::Write) -> io::Result<()> {
        if private || self.pending_work() {
            let spare = if env.keeps_caps() { SPARE_CLAIMS } else { 0 };
            return writeln!(out, "proof budget pending, {spare} claim bytes reserved");
        }
        let b = match self.proof_budget(env) {
            Ok(b) if !b.pending => b,
            Ok(_) => return writeln!(out, "proof budget pending producer work"),
            Err(Refusal::Short(s)) => return writeln!(out, "proof budget shortage {s:?}"),
            Err(Refusal::Proof(PlanError::Program { at, companion, reason })) =>
                return writeln!(out, "proof budget claim {at} beside {companion:?} refused {reason}"),
            Err(_) => return writeln!(out, "proof budget unavailable"),
        };
        if let (Some(step), Some(limit)) = (&b.step, &b.step_limit) {
            writeln!(out, "draft {} arena words and {} hashes free, {} claim bytes reserved",
                limit.arena_words - step.used.arena_words, limit.hash_ops - step.used.hash_ops, b.reserved_claim_bytes)?;
            if let Some(room) = &b.recursive_limit {
                writeln!(out, "recursive step {} arena words and {} hashes left, shortage {:?}",
                    room.arena_words as i128 - step.used.arena_words as i128,
                    room.hash_ops as i128 - step.used.hash_ops as i128, step.shortage(Stage::Recursive, room))?;
            }
        }
        for p in b.programs {
            let d = p.demand;
            let free: [usize; 9] = std::array::from_fn(|j| d.limits.lanes[j] - d.pair.lanes[j]);
            writeln!(out, "claim {} beside {:?}, {} Left, fixed lanes {free:?} and {} arena words free, wire {}..={} bytes",
                p.at, d.companion, p.left, d.limits.arena_words - d.pair.arena_words, d.wire.min, d.wire.max)?;
        }
        Ok(())
    }

    /// Measure only what the draft knows. Empty proof slots with no installed
    /// descriptor must not silently disappear and change a later companion.
    pub fn proof_budget(&mut self, env: &Env) -> Result<Budget, Refusal> {
        if self.w.batch.instance() != &env.inst {
            return Err(Refusal::Other("draft of another instance".into()));
        }
        let (step, claims) = self.w.admission(env, |batch, step| (step, batch.claims().to_vec()))?;
        let mut report = Budget {
            step, step_limit: env.room.clone(), recursive_limit: None,
            programs: vec![], item_bytes: self.bytes,
            reserved_claim_bytes: if env.keeps_caps() { SPARE_CLAIMS } else { 0 },
            pending: self.pending_work(),
        };
        // Populate deferred door work without draining producer slots.
        let w = &self.w;
        let doors = w.pending_doors.iter().map(|(at, prepared)| {
            w.door_input(env, *at, prepared).map(|p| (*at, p))
        }).collect::<Result<BTreeMap<_, _>, _>>()?;
        let directory = &env.bound_names;
        let mut pending = BTreeMap::new();
        for edit in &w.book.pending_bound {
            pending.insert(edit.claim_idx, &directory.descs.shapes[1]);
        }
        for piece in &w.book.pending_studio {
            let shape = match &piece.leg.action {
                CollectionMove::Mint(_) => 5,
                CollectionMove::Transfer(_) => 4,
            };
            pending.insert(piece.claim_idx, &directory.descs.shapes[shape]);
        }
        if w.book.moves() {
            pending.insert(w.proofs.len(), &directory.descs.shapes[0]);
        }
        if claims.len() != w.proofs.len() + usize::from(w.book.moves()) {
            return Err(Refusal::Other("a claim without a proof slot".into()));
        }
        if w.proofs.iter().enumerate().any(|(at, p)| p.is_none() && !pending.contains_key(&at) && !doors.contains_key(&at)) {
            report.pending = true;
            return Ok(report);
        }
        let shown: Vec<_> = w.proofs.iter().enumerate().filter_map(|(i, p)| {
            p.as_ref().or_else(|| doors.get(&i)).filter(|p| core::is_taken_in(p)).map(|p| (i, p))
        }).collect();
        let mut steps = core::inside(&shown)?;
        steps.extend(pending.into_iter().map(|(at, shape)| Inside::Pending(at, shape, &directory.key)));
        if !steps.is_empty() {
            steps.sort_by_key(|entry| entry.range().0);
            let keys = core::tree_keys()?;
            if env.code_below()?.tree != keys.digest() {
                return Err(Refusal::Other("batch descriptor tree differs from the network's".into()));
            }
            report.programs = core::plan::preflight(steps, &env.inst, &claims, core::SPAN_ROOM, &keys)
                .map_err(Refusal::Proof)?.programs;
            let room = panzk_zkvm::solana_squared::step::fold::room(core::SPAN_ROOM)
                .ok_or_else(|| Refusal::Other("missing recursive room".into()))?;
            report.recursive_limit = Some(room.counts().map_err(why)?);
        }
        Ok(report)
    }
}
