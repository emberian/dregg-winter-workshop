// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cells of one size, and flow orders that do not say which market they are for (Lean
//! `PanZk.Pool.MultiVenueSuperposition`).
//!
//! Two things on the wire told a filter what it was looking at before anything was opened: how long a sealed payload was,
//! and the venue that a flow order named in the clear. A seat could drop the long envelopes, or the orders of one market,
//! and let the rest through.
//!
//! **Cells** ([`UniformEnvelopeCell`]). What goes under the cipher of a [`SingleUseTicketEnvelope`] is always
//! [`UNIFORM_GGM_CELL_BYTES`] bytes: the payload's length in two bytes, the payload, and zeros. A cell is opened only when
//! every byte behind its payload is zero, so a payload has one cell (Lean `canonical_padding_unique`,
//! `unpad_rejects_altered_padding`). The cell with no payload is cover traffic. Every envelope of a committee is then as
//! long as every other (Lean `uniform_cell_length_indistinguishable`), and a seat can refuse the ones that are not by
//! their length, which says nothing of their senders ([`UniformEnvelopeCell::is_uniform`]). A payload over
//! [`UNIFORM_CELL_MAX_PAYLOAD_BYTES`] has no cell. An envelope with a blinded ticket token is longer than one without by
//! the token ([`PreFetchedTicket::WIRE_BYTES`]): that a token is there is seen.
//!
//! **Venues** ([`SuperpositionFlowDirectory`]). The 128 ticks of a side are cut into one block for each of the epoch's 1, 2,
//! 4, 8 or 16 venues. A trader for venue `v` writes the venue's schedule into block `v`, zero elsewhere, and encrypts that
//! under the one [`FlowEpochKey`]. The ciphertext names the directory, as every order of the epoch does. Its proof shows a
//! selector of bits that add up to one and that every step is in the selected block, so one escrow, tagged for that venue
//! and as large as the venue's own schedule asks, funds it (Lean `superpositionOrderSat_sound`). The batch is summed as
//! one, each seat gives one 4,096-byte share, and the sum opens to the demand and supply of every venue at once (Lean
//! `superposition_extracts_exact_per_venue_excess_demand`). An order that asks for nothing is a cover
//! ([`SuperpositionFlowDirectory::encrypt_cover`]).
//!
//! What stays seen: how many orders a batch has, and after it is opened the demand and supply of each venue, so a venue with
//! one order in a batch shows it ([`super::flow_curve::ambient_cover`]).

#![forbid(unsafe_code)]

use dreggference_wire::pool5::DrgPool5Note;
use dsig_field::keccak::TurboShake256;
use zeroize::Zeroizing;

use super::flow_curve::{
    AggregateExcessDemand, FLOW_TICKS, FlowBatchAggregate, FlowBatchShare, FlowEpochKey, FlowError,
    FlowOrderCiphertext, FlowOrderWitness, FlowStepSchedule, check_flow_ntt_products, escrow_terms,
    excess_demand_of_steps, flow_escrow_app_tag, reconstruct_excess_demand, seal_flow_schedule,
    try_sum_flow_batch,
};
use super::flow_keeper::FlowPayee;
use super::slot_encrypt::{
    GGM_AEAD_TAG_BYTES, GGM_TAPE_BYTES, GgmEnvelopeError, GgmWrapProfile, PreFetchedTicket, Release,
    SealedPayload, Setup, SingleUseTicketEnvelope, Vector, open_single_use_ticket,
    reopen_single_use_ticket, seal_single_use_ticket,
};

// ============================================================================
// 1. Cells
// ============================================================================

/// Bytes of every cell (Lean `uniformCellBytes`).
pub const UNIFORM_GGM_CELL_BYTES: usize = 2_496;
/// Bytes of a cell's length, least first.
pub const UNIFORM_CELL_LENGTH_BYTES: usize = 2;
/// Bytes of the longest payload that a cell holds (Lean `maxPayloadBytes`).
pub const UNIFORM_CELL_MAX_PAYLOAD_BYTES: usize = UNIFORM_GGM_CELL_BYTES - UNIFORM_CELL_LENGTH_BYTES;

const _: () = assert!(UNIFORM_CELL_MAX_PAYLOAD_BYTES == 2_494 && UNIFORM_CELL_MAX_PAYLOAD_BYTES < 1 << 16);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UniformCellError {
    /// A payload of this many bytes has no cell.
    PayloadTooLong(usize),
    /// Not [`UNIFORM_GGM_CELL_BYTES`] bytes.
    CellLength(usize),
    /// A length over the cell's, or a byte behind the payload that is not zero.
    Padding,
    /// An envelope whose sealed part is not a cell and a tag. It is refused unopened.
    NotUniform { got: usize, want: usize },
    Envelope(GgmEnvelopeError),
}

/// What a cell carries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UniformCellContent {
    /// Nothing: cover traffic.
    Chaff,
    /// Usually [`SealedPayload::to_bytes`].
    Payload(Vec<u8>),
}

/// The plaintext of an envelope: a payload in [`UNIFORM_GGM_CELL_BYTES`] bytes (Lean `padToUniformCell`). Wiped when dropped.
#[derive(Clone, PartialEq, Eq)]
pub struct UniformEnvelopeCell(Zeroizing<[u8; UNIFORM_GGM_CELL_BYTES]>);

impl core::fmt::Debug for UniformEnvelopeCell {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("UniformEnvelopeCell(..)")
    }
}

impl UniformEnvelopeCell {
    /// The cell of a payload.
    pub fn pad(payload: &[u8]) -> Result<Self, UniformCellError> {
        if payload.len() > UNIFORM_CELL_MAX_PAYLOAD_BYTES {
            return Err(UniformCellError::PayloadTooLong(payload.len()));
        }
        let mut cell = Zeroizing::new([0u8; UNIFORM_GGM_CELL_BYTES]);
        cell[..UNIFORM_CELL_LENGTH_BYTES].copy_from_slice(&(payload.len() as u16).to_le_bytes());
        cell[UNIFORM_CELL_LENGTH_BYTES..UNIFORM_CELL_LENGTH_BYTES + payload.len()].copy_from_slice(payload);
        Ok(Self(cell))
    }

    /// The cell that carries nothing (Lean `chaffCell`).
    pub fn chaff() -> Self {
        Self(Zeroizing::new([0u8; UNIFORM_GGM_CELL_BYTES]))
    }

    pub fn of_payload(payload: &SealedPayload) -> Result<Self, UniformCellError> {
        Self::pad(&Zeroizing::new(payload.to_bytes()))
    }

    pub fn as_bytes(&self) -> &[u8; UNIFORM_GGM_CELL_BYTES] {
        &self.0
    }

    /// What a cell carries (Lean `unpadUniformCell`). Every byte of the cell is read and the cell is accepted or refused once,
    /// by one test of what was gathered: where the padding is wrong is not told by how long this takes.
    pub fn unpad(cell: &[u8]) -> Result<UniformCellContent, UniformCellError> {
        let cell: &[u8; UNIFORM_GGM_CELL_BYTES] =
            cell.try_into().map_err(|_| UniformCellError::CellLength(cell.len()))?;
        let len = usize::from(u16::from_le_bytes([cell[0], cell[1]]));
        let top = usize::BITS - 1;
        // One where the length is over the cell's.
        let over = (UNIFORM_CELL_MAX_PAYLOAD_BYTES.wrapping_sub(len) >> top) as u8;
        let mut stray = 0u8;
        for (i, &b) in cell[UNIFORM_CELL_LENGTH_BYTES..].iter().enumerate() {
            // All ones at and behind the length.
            let behind = ((len.wrapping_sub(i + 1) >> top) as u8).wrapping_neg();
            stray |= b & behind;
        }
        if (stray | over) != 0 {
            return Err(UniformCellError::Padding);
        }
        Ok(if len == 0 {
            UniformCellContent::Chaff
        } else {
            UniformCellContent::Payload(cell[UNIFORM_CELL_LENGTH_BYTES..UNIFORM_CELL_LENGTH_BYTES + len].to_vec())
        })
    }

    pub fn content(&self) -> Result<UniformCellContent, UniformCellError> {
        Self::unpad(self.0.as_slice())
    }

    /// Bytes of the sealed part of every envelope that carries a cell, for `n` seats of which `t` open, at module rank `rank`.
    pub const fn ciphertext_bytes(rank: usize, n: usize, t: usize) -> usize {
        GgmWrapProfile::for_threshold(t).header_bytes_for_rank(rank, n) + UNIFORM_GGM_CELL_BYTES + GGM_AEAD_TAG_BYTES
    }

    /// Whether an envelope is a cell's, by its length alone. A seat asks this before anything is opened: it is the same
    /// question of every sender, and an envelope that fails it is not one of these at all.
    pub fn is_uniform(env: &SingleUseTicketEnvelope, t: usize, u_keys: &[Vector]) -> Result<(), UniformCellError> {
        let rank = u_keys.first().map_or(0, Vec::len);
        let want = Self::ciphertext_bytes(rank, u_keys.len(), t);
        if env.ciphertext.len() != want {
            return Err(UniformCellError::NotUniform { got: env.ciphertext.len(), want });
        }
        Ok(())
    }

    /// Seal this cell to the single-use ticket `(slab_id, ticket_j)` ([`seal_single_use_ticket`]).
    #[allow(clippy::too_many_arguments)]
    pub fn seal(
        &self,
        setup: &Setup,
        epoch: u64,
        slab_id: u32,
        ticket_j: u32,
        t: usize,
        u_keys: &[Vector],
        blind_token: Option<PreFetchedTicket>,
        raw_seed: &[u8; GGM_TAPE_BYTES],
    ) -> Result<(SingleUseTicketEnvelope, [u8; GGM_TAPE_BYTES]), UniformCellError> {
        seal_single_use_ticket(setup, epoch, slab_id, ticket_j, t, u_keys, blind_token, self.0.as_slice(), raw_seed)
            .map_err(UniformCellError::Envelope)
    }

    /// A cell of cover for the ticket: as long as any other envelope, and nothing in it.
    #[allow(clippy::too_many_arguments)]
    pub fn seal_chaff(
        setup: &Setup,
        epoch: u64,
        slab_id: u32,
        ticket_j: u32,
        t: usize,
        u_keys: &[Vector],
        blind_token: Option<PreFetchedTicket>,
        raw_seed: &[u8; GGM_TAPE_BYTES],
    ) -> Result<(SingleUseTicketEnvelope, [u8; GGM_TAPE_BYTES]), UniformCellError> {
        Self::chaff().seal(setup, epoch, slab_id, ticket_j, t, u_keys, blind_token, raw_seed)
    }

    /// Open an envelope with the keys that `t` seats released for its ticket ([`open_single_use_ticket`]), and read its cell.
    pub fn open(
        setup: &Setup,
        t: usize,
        u_keys: &[Vector],
        env: &SingleUseTicketEnvelope,
        releases: &[Release],
    ) -> Result<([u8; GGM_TAPE_BYTES], UniformCellContent), UniformCellError> {
        Self::is_uniform(env, t, u_keys)?;
        let (tape, cell) =
            open_single_use_ticket(setup, t, u_keys, env, releases).map_err(UniformCellError::Envelope)?;
        Ok((tape, Self::unpad(&Zeroizing::new(cell))?))
    }

    /// Read an envelope's cell with its tape and no key ([`reopen_single_use_ticket`]).
    pub fn reopen(
        setup: &Setup,
        t: usize,
        u_keys: &[Vector],
        env: &SingleUseTicketEnvelope,
        tape: &[u8; GGM_TAPE_BYTES],
    ) -> Result<UniformCellContent, UniformCellError> {
        Self::is_uniform(env, t, u_keys)?;
        let cell = reopen_single_use_ticket(setup, t, u_keys, env, tape).map_err(UniformCellError::Envelope)?;
        Self::unpad(&Zeroizing::new(cell))
    }
}

// ============================================================================
// 2. Venues in one ring element
// ============================================================================

/// Most venues that an epoch has: with 16, each has 8 ticks a side.
pub const SUPERPOSITION_MAX_VENUES: usize = 16;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SuperpositionError {
    /// A directory has 1, 2, 4, 8 or 16 venues, each of them once.
    Directory,
    /// The directory has no venue of this index.
    UnknownVenue(usize),
    /// A step at a tick that a venue of this directory does not have.
    TickOutsideVenue(usize),
    /// The selector is not one bit a venue, adding up to one.
    Selector,
    /// A step at this place of the wide schedule, in the block of a venue that the selector does not name.
    StepOutsideSelectedVenue(usize),
    /// What was opened is not a demand that falls and a supply that rises.
    NotACurve,
    Flow(FlowError),
}

impl From<FlowError> for SuperpositionError {
    fn from(e: FlowError) -> Self {
        Self::Flow(e)
    }
}

/// The venues of an epoch, in the order of their blocks (Lean `VenueCount`, `ticksPerSide`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SuperpositionFlowDirectory {
    venues: Vec<[u8; 32]>,
}

/// The proof witness of a superposition order: the selector, and what the five products are checked with. The schedule in
/// `flow` is the wide one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SuperpositionOrderWitness {
    /// One byte a venue of the directory, 0 or 1; one of them is 1.
    pub selector: Vec<u8>,
    pub flow: FlowOrderWitness,
}

/// The steps that a published demand and supply say (Lean `steps_of_published`), when they are curves.
pub fn steps_of_published(agg: &AggregateExcessDemand) -> Option<FlowStepSchedule> {
    let (d, s) = (&agg.buy_demand_by_tick, &agg.sell_supply_by_tick);
    let mut out = FlowStepSchedule { buy_steps: [0; FLOW_TICKS], sell_steps: [0; FLOW_TICKS] };
    for t in 0..FLOW_TICKS {
        out.buy_steps[t] = d[t].checked_sub(d.get(t + 1).copied().unwrap_or(0))?;
        out.sell_steps[t] = s[t].checked_sub(if t == 0 { 0 } else { s[t - 1] })?;
    }
    Some(out)
}

impl SuperpositionFlowDirectory {
    pub fn new(venues: Vec<[u8; 32]>) -> Result<Self, SuperpositionError> {
        let distinct = venues.iter().collect::<std::collections::BTreeSet<_>>().len() == venues.len();
        if !matches!(venues.len(), 1 | 2 | 4 | 8 | SUPERPOSITION_MAX_VENUES) || !distinct {
            return Err(SuperpositionError::Directory);
        }
        Ok(Self { venues })
    }

    pub fn venues(&self) -> &[[u8; 32]] {
        &self.venues
    }

    pub fn venue_count(&self) -> usize {
        self.venues.len()
    }

    /// Price ticks that each venue has on a side.
    pub fn ticks_per_side(&self) -> usize {
        FLOW_TICKS / self.venues.len()
    }

    pub fn index_of(&self, venue_id: &[u8; 32]) -> Option<usize> {
        self.venues.iter().position(|v| v == venue_id)
    }

    /// What every order, sum and share of the epoch carries where one venue's would carry its name.
    pub fn directory_id(&self) -> [u8; 32] {
        let mut ts = TurboShake256::new(0x1F);
        ts.absorb(b"ssq/flow-curve/superposition/v1");
        ts.absorb(&[self.venues.len() as u8]);
        for v in &self.venues {
            ts.absorb(v);
        }
        let mut out = [0u8; 32];
        ts.squeeze(&mut out);
        out
    }

    fn block(&self, venue: usize) -> Result<core::ops::Range<usize>, SuperpositionError> {
        if venue >= self.venues.len() {
            return Err(SuperpositionError::UnknownVenue(venue));
        }
        let tps = self.ticks_per_side();
        Ok(venue * tps..(venue + 1) * tps)
    }

    /// What a trader for `venue` encrypts: the venue's schedule in its block, and zero for every other venue (Lean
    /// `embedVenue`). The venue's schedule is on its own ticks, the first [`Self::ticks_per_side`] of a side.
    pub fn embed(&self, venue: usize, local: &FlowStepSchedule) -> Result<FlowStepSchedule, SuperpositionError> {
        let block = self.block(venue)?;
        let tps = self.ticks_per_side();
        if let Some(t) = (tps..FLOW_TICKS).find(|&t| local.buy_steps[t] != 0 || local.sell_steps[t] != 0) {
            return Err(SuperpositionError::TickOutsideVenue(t));
        }
        let mut wide = FlowStepSchedule { buy_steps: [0; FLOW_TICKS], sell_steps: [0; FLOW_TICKS] };
        wide.buy_steps[block.clone()].copy_from_slice(&local.buy_steps[..tps]);
        wide.sell_steps[block].copy_from_slice(&local.sell_steps[..tps]);
        Ok(wide)
    }

    /// A venue's part of a wide schedule, on the venue's own ticks (Lean `extractVenue`).
    pub fn extract(&self, venue: usize, wide: &FlowStepSchedule) -> Result<FlowStepSchedule, SuperpositionError> {
        let block = self.block(venue)?;
        let tps = self.ticks_per_side();
        let mut local = FlowStepSchedule { buy_steps: [0; FLOW_TICKS], sell_steps: [0; FLOW_TICKS] };
        local.buy_steps[..tps].copy_from_slice(&wide.buy_steps[block.clone()]);
        local.sell_steps[..tps].copy_from_slice(&wide.sell_steps[block]);
        Ok(local)
    }

    /// The venue that a selector names, when it is bits that add up to one and every step is its own product with the bit of
    /// its block (Lean `VenueSelectorSat`, `venue_selector_one_hot`).
    fn selected(&self, selector: &[u8], wide: &FlowStepSchedule) -> Result<usize, SuperpositionError> {
        let bits = selector.len() == self.venues.len() && selector.iter().all(|&b| b <= 1);
        if !bits || selector.iter().map(|&b| u32::from(b)).sum::<u32>() != 1 {
            return Err(SuperpositionError::Selector);
        }
        let tps = self.ticks_per_side();
        for (i, (&buy, &sell)) in wide.buy_steps.iter().zip(&wide.sell_steps).enumerate() {
            let keep = u64::from(selector[i / tps]);
            if buy * keep != buy || sell * keep != sell {
                return Err(SuperpositionError::StepOutsideSelectedVenue(i));
            }
        }
        Ok(selector.iter().position(|&b| b == 1).expect("one bit is set"))
    }

    /// That the escrow is tagged for this venue, this schedule of it and this collateral, and covers the schedule's lots: the
    /// venue's own, on one side or the other. The other venues of the directory ask for nothing (Lean `embedVenue_total_buy`).
    fn escrow_binds(
        &self,
        venue: usize,
        local: &FlowStepSchedule,
        collateral_per_lot: u64,
        escrow_note: &DrgPool5Note,
        payee: Option<&FlowPayee>,
    ) -> Result<(), SuperpositionError> {
        let venue_id = self.venues.get(venue).ok_or(SuperpositionError::UnknownVenue(venue))?;
        let buy = local.max_buy_lots().ok_or(FlowError::AggregateVolumeOverflow)?;
        let sell = local.max_sell_lots().ok_or(FlowError::AggregateVolumeOverflow)?;
        let need = buy.max(sell).checked_mul(collateral_per_lot).ok_or(FlowError::AggregateVolumeOverflow)?;
        if escrow_note.amount < need {
            return Err(FlowError::InsufficientEscrowCollateral { have: escrow_note.amount, need }.into());
        }
        if escrow_note.app_tag != flow_escrow_app_tag(venue_id, &escrow_terms(local, payee)?, collateral_per_lot) {
            return Err(FlowError::EscrowCommitmentMismatch.into());
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn seal(
        &self,
        epoch_key: &FlowEpochKey,
        venue: usize,
        local: &FlowStepSchedule,
        collateral_per_lot: u64,
        escrow_note: DrgPool5Note,
        payee: Option<FlowPayee>,
        enc_seed: &[u8; 32],
    ) -> Result<(FlowOrderCiphertext, SuperpositionOrderWitness), SuperpositionError> {
        let wide = self.embed(venue, local)?;
        self.escrow_binds(venue, local, collateral_per_lot, &escrow_note, payee.as_ref())?;
        let (ct, r_o, e_1, e_2) =
            seal_flow_schedule(epoch_key, self.directory_id(), escrow_note.commitment(), &wide, enc_seed);
        let mut selector = vec![0u8; self.venues.len()];
        selector[venue] = 1;
        let flow = FlowOrderWitness { r_o, e_1, e_2, schedule: wide, collateral_per_lot, escrow_note, payee };
        Ok((ct, SuperpositionOrderWitness { selector, flow }))
    }

    /// Encrypt an order for `venue` under the epoch's key. `local` is the venue's schedule on its own ticks; `escrow_note` is
    /// tagged for that venue as an order sent to it alone would be ([`flow_escrow_app_tag`]), so whoever settles the venue
    /// finds the escrow that it expects. The ciphertext names the directory.
    #[allow(clippy::too_many_arguments)]
    pub fn encrypt_order(
        &self,
        epoch_key: &FlowEpochKey,
        venue: usize,
        local: &FlowStepSchedule,
        collateral_per_lot: u64,
        escrow_note: DrgPool5Note,
        payee: Option<FlowPayee>,
        enc_seed: &[u8; 32],
    ) -> Result<(FlowOrderCiphertext, SuperpositionOrderWitness), SuperpositionError> {
        if local.buy_steps.iter().chain(&local.sell_steps).all(|&n| n == 0) {
            return Err(FlowError::ZeroQuantity.into());
        }
        self.seal(epoch_key, venue, local, collateral_per_lot, escrow_note, payee, enc_seed)
    }

    /// An order that asks for nothing: a ciphertext of the zero schedule, with a selector and an escrow like any other's. It
    /// adds nothing to any venue, and is not told from an order before the batch is opened (Lean
    /// `superposition_hides_target_venue`, `superposition_cover_has_no_venue`). The escrow is tagged for `venue` and for the
    /// zero schedule, and may hold nothing.
    pub fn encrypt_cover(
        &self,
        epoch_key: &FlowEpochKey,
        venue: usize,
        collateral_per_lot: u64,
        escrow_note: DrgPool5Note,
        enc_seed: &[u8; 32],
    ) -> Result<(FlowOrderCiphertext, SuperpositionOrderWitness), SuperpositionError> {
        let nothing = FlowStepSchedule { buy_steps: [0; FLOW_TICKS], sell_steps: [0; FLOW_TICKS] };
        self.seal(epoch_key, venue, &nothing, collateral_per_lot, escrow_note, None, enc_seed)
    }

    /// The relation that the proof of a superposition order is of (Lean `SuperpositionOrderSat`): the ciphertext names this
    /// directory, the selector names one venue and every step is in that venue's block, the committed escrow is tagged for
    /// that venue and covers its schedule, and the five products tie the wide schedule to `(u, w)` with short randomness.
    ///
    /// It is checked here on the witness itself, as [`super::flow_curve::verify_flow_order_ntt_relation`] checks its own:
    /// whoever runs this sees the venue. A seat is to be given a proof of it, and not the witness.
    pub fn verify_order_relation(
        &self,
        epoch_key: &FlowEpochKey,
        ct: &FlowOrderCiphertext,
        witness: &SuperpositionOrderWitness,
    ) -> Result<(), SuperpositionError> {
        if ct.venue_id != self.directory_id() {
            return Err(FlowError::VenueMismatch.into());
        }
        let flow = &witness.flow;
        let venue = self.selected(&witness.selector, &flow.schedule)?;
        let local = self.extract(venue, &flow.schedule)?;
        if flow.escrow_note.commitment() != ct.escrow_note_cm {
            return Err(FlowError::EscrowCommitmentMismatch.into());
        }
        self.escrow_binds(venue, &local, flow.collateral_per_lot, &flow.escrow_note, flow.payee.as_ref())?;
        Ok(check_flow_ntt_products(epoch_key, ct, &flow.r_o, &flow.schedule)?)
    }

    /// The sum of a batch, whichever venues its orders are for. An order that names a venue, or another directory, is refused.
    pub fn sum_batch(&self, orders: &[FlowOrderCiphertext]) -> Result<FlowBatchAggregate, SuperpositionError> {
        Ok(try_sum_flow_batch(self.directory_id(), orders)?)
    }

    /// Every venue's demand and supply out of what the one sum opened to, each on the venue's own ticks and under the
    /// venue's own name, in the order of the directory (Lean `extractVenue_superposition_sum`).
    pub fn demultiplex(&self, opened: &AggregateExcessDemand) -> Result<Vec<AggregateExcessDemand>, SuperpositionError> {
        if opened.venue_id != self.directory_id() {
            return Err(FlowError::VenueMismatch.into());
        }
        let wide = steps_of_published(opened).ok_or(SuperpositionError::NotACurve)?;
        (0..self.venues.len())
            .map(|v| -> Result<AggregateExcessDemand, SuperpositionError> {
                Ok(excess_demand_of_steps(self.venues[v], opened.log_seq, &self.extract(v, &wide)?)?)
            })
            .collect()
    }

    /// Open a batch's sum with one share from each seat of a quorum ([`reconstruct_excess_demand`]) and read every venue's
    /// demand and supply out of it.
    pub fn reconstruct_all_venues(
        &self,
        epoch_key: &FlowEpochKey,
        agg: &FlowBatchAggregate,
        log_seq: u64,
        shares: &[FlowBatchShare],
    ) -> Result<Vec<AggregateExcessDemand>, SuperpositionError> {
        if agg.venue_id != self.directory_id() {
            return Err(FlowError::VenueMismatch.into());
        }
        self.demultiplex(&reconstruct_excess_demand(epoch_key, agg, log_seq, shares)?)
    }
}

// ============================================================================
// 3. Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::super::flow_curve::{FLOW_BATCH_SHARE_PAYLOAD_BYTES, FlowKeyDeal, FlowOrderSpec, FlowSide};
    use super::super::slot_encrypt::{CombinatorialLeg, GgmTicketMaster, TicketSlabTree, verify_all_ticket_columns};
    use super::*;

    const PAYEE: FlowPayee = FlowPayee { money_owner: [0x71; 32], goods_owner: [0x72; 32], salt: [0x73; 24] };

    fn payloads() -> Vec<SealedPayload> {
        vec![
            SealedPayload::CombinatorialIntent {
                escrow_note_cm: [1; 32],
                max_total_debit: 500_000,
                min_fill_bps: 10_000,
                expiry_log_seq: 99,
                legs: vec![
                    CombinatorialLeg { market_id: [2; 32], outcome_or_bin: 0, signed_lots: 100, limit_price_q62: 1 << 61 },
                    CombinatorialLeg { market_id: [3; 32], outcome_or_bin: 1, signed_lots: -100, limit_price_q62: 1 << 61 },
                ],
            },
            SealedPayload::ZoleanSupercompilerBounty {
                bounty_account: [4; 32],
                submitter_owner: [5; 32],
                claimed_wcet_cycles: 1_024,
                slbc_bytes: vec![0xAA; 1_500],
                slrn_bytes: vec![0xBB; 400],
                ratchet_cert_bytes: vec![0xCC; 300],
            },
            SealedPayload::SovereignAgentTurn {
                agent_key: [6; 32],
                episode_nonce: 77,
                reply_encrypt_pk: [7; 32],
                message_bytes: b"hello".to_vec(),
            },
            SealedPayload::ObliviousHandleClaim {
                handle_commitment: [8; 32],
                owner_root: [9; 32],
                lease_epochs: 12,
                claim_witness: vec![0xDD; 32],
            },
        ]
    }

    #[test]
    fn a_payload_has_one_cell_and_a_changed_cell_is_refused() {
        for p in payloads() {
            let bytes = p.to_bytes();
            let cell = UniformEnvelopeCell::of_payload(&p).unwrap();
            assert_eq!(cell.as_bytes().len(), UNIFORM_GGM_CELL_BYTES);
            assert_eq!(cell.content().unwrap(), UniformCellContent::Payload(bytes.clone()));
            // Any byte behind the payload that is not zero, and the cell is refused: nobody makes a second cell of a payload.
            let behind = UNIFORM_CELL_LENGTH_BYTES + bytes.len();
            assert!(behind + 2 < UNIFORM_GGM_CELL_BYTES);
            for at in [behind, (behind + UNIFORM_GGM_CELL_BYTES) / 2, UNIFORM_GGM_CELL_BYTES - 1] {
                for bit in [0x01u8, 0x80] {
                    let mut bad = *cell.as_bytes();
                    bad[at] ^= bit;
                    assert_eq!(UniformEnvelopeCell::unpad(&bad), Err(UniformCellError::Padding));
                }
            }
            // A shorter length leaves payload bytes behind it.
            let mut short = *cell.as_bytes();
            short[..2].copy_from_slice(&((bytes.len() - 1) as u16).to_le_bytes());
            assert_eq!(UniformEnvelopeCell::unpad(&short), Err(UniformCellError::Padding));
        }
        assert_eq!(UniformEnvelopeCell::chaff().content().unwrap(), UniformCellContent::Chaff);
        assert_eq!(UniformEnvelopeCell::pad(&[]).unwrap(), UniformEnvelopeCell::chaff());

        // The longest payload fills the cell, and one byte more has none.
        let full = vec![0x5A; UNIFORM_CELL_MAX_PAYLOAD_BYTES];
        assert_eq!(UniformEnvelopeCell::pad(&full).unwrap().content().unwrap(), UniformCellContent::Payload(full));
        assert_eq!(
            UniformEnvelopeCell::pad(&vec![0; UNIFORM_CELL_MAX_PAYLOAD_BYTES + 1]),
            Err(UniformCellError::PayloadTooLong(UNIFORM_CELL_MAX_PAYLOAD_BYTES + 1))
        );
        // A length over the cell's, whatever follows it.
        for len in [UNIFORM_CELL_MAX_PAYLOAD_BYTES as u16 + 1, u16::MAX] {
            let mut bad = [0u8; UNIFORM_GGM_CELL_BYTES];
            bad[..2].copy_from_slice(&len.to_le_bytes());
            assert_eq!(UniformEnvelopeCell::unpad(&bad), Err(UniformCellError::Padding));
        }
        // And a cell is of one length.
        assert_eq!(
            UniformEnvelopeCell::unpad(&[0u8; UNIFORM_GGM_CELL_BYTES - 1]),
            Err(UniformCellError::CellLength(UNIFORM_GGM_CELL_BYTES - 1))
        );
        assert_eq!(
            UniformEnvelopeCell::unpad(&[0u8; UNIFORM_GGM_CELL_BYTES + 1]),
            Err(UniformCellError::CellLength(UNIFORM_GGM_CELL_BYTES + 1))
        );
        // Two payloads that differ in a trailing zero have two cells.
        assert_ne!(UniformEnvelopeCell::pad(&[1]).unwrap(), UniformEnvelopeCell::pad(&[1, 0]).unwrap());
    }

    #[test]
    fn every_envelope_of_a_committee_is_as_long_as_every_other() {
        let (n, t, epoch, slab_id, tickets) = (4usize, 3usize, 7u64, 3u32, 8u32);
        let setup = Setup::new_single_use([0x51; 32], n).unwrap();
        let mut masters: Vec<GgmTicketMaster> =
            (0..n).map(|i| GgmTicketMaster::from_seed(i, epoch, [i as u8 + 1; 32])).collect();
        let trees: Vec<TicketSlabTree> = masters.iter().map(|m| m.build_slab_tree(&setup, slab_id, tickets).unwrap()).collect();
        let roots: Vec<_> = trees.iter().map(TicketSlabTree::root).collect();
        let keys = |j: u32| {
            let cols: Vec<_> = trees.iter().map(|tr| tr.open_column(j).unwrap()).collect();
            verify_all_ticket_columns(&setup, epoch, slab_id, j, tickets, &roots, &cols).unwrap()
        };

        let mut cells: Vec<(UniformEnvelopeCell, UniformCellContent)> = payloads()
            .iter()
            .map(|p| (UniformEnvelopeCell::of_payload(p).unwrap(), UniformCellContent::Payload(p.to_bytes())))
            .collect();
        cells.push((UniformEnvelopeCell::chaff(), UniformCellContent::Chaff));

        let want = UniformEnvelopeCell::ciphertext_bytes(4, n, t);
        assert_eq!(want, SingleUseTicketEnvelope::header_bytes_for(n, t) + UNIFORM_GGM_CELL_BYTES + GGM_AEAD_TAG_BYTES);
        let mut wire = Vec::new();
        for (j, (cell, content)) in cells.iter().enumerate() {
            let j = j as u32;
            let u = keys(j);
            let (env, tape) = cell.seal(&setup, epoch, slab_id, j, t, &u, None, &[0x60 + j as u8; 32]).unwrap();
            assert_eq!(env.ciphertext.len(), want);
            UniformEnvelopeCell::is_uniform(&env, t, &u).unwrap();
            wire.push(env.to_bytes().len());
            let releases: Vec<Release> =
                masters.iter_mut().map(|m| m.release_and_puncture(&setup, slab_id, j).unwrap().into_release()).collect();
            let (opened_tape, opened) = UniformEnvelopeCell::open(&setup, t, &u, &env, &releases[..t]).unwrap();
            assert_eq!((opened_tape, &opened), (tape, content));
            assert_eq!(&UniformEnvelopeCell::reopen(&setup, t, &u, &env, &tape).unwrap(), content);
        }
        // A bounty, an intent, a turn, a claim and a cell of cover: one length on the wire.
        assert!(wire.iter().all(|&b| b == wire[0]), "{wire:?}");
        // Lean `uniformFrameBytes`, without a token: 29 bytes around the committee header, the cell and the tag.
        assert_eq!(wire[0], 29 + want);

        // A payload sealed without its cell is refused by its length, before any key is used.
        let (j, raw) = (5u32, payloads()[2].to_bytes());
        let u = keys(j);
        let (bare, _) = seal_single_use_ticket(&setup, epoch, slab_id, j, t, &u, None, &raw, &[0x70; 32]).unwrap();
        assert_ne!(bare.to_bytes().len(), wire[0]);
        assert!(matches!(UniformEnvelopeCell::open(&setup, t, &u, &bare, &[]), Err(UniformCellError::NotUniform { .. })));

        // A sender that seals 2,496 bytes of its own with a byte behind the payload set: the right length, and refused when read.
        let j = 6u32;
        let u = keys(j);
        let mut forged = *UniformEnvelopeCell::pad(&raw).unwrap().as_bytes();
        forged[UNIFORM_GGM_CELL_BYTES - 1] = 1;
        let (env, tape) = seal_single_use_ticket(&setup, epoch, slab_id, j, t, &u, None, &forged, &[0x71; 32]).unwrap();
        UniformEnvelopeCell::is_uniform(&env, t, &u).unwrap();
        assert_eq!(UniformEnvelopeCell::reopen(&setup, t, &u, &env, &tape), Err(UniformCellError::Padding));
        let releases: Vec<Release> =
            masters.iter_mut().map(|m| m.release_and_puncture(&setup, slab_id, j).unwrap().into_release()).collect();
        assert_eq!(UniformEnvelopeCell::open(&setup, t, &u, &env, &releases[..t]), Err(UniformCellError::Padding));
    }

    fn escrow(venue_id: &[u8; 32], local: &FlowStepSchedule, payee: Option<&FlowPayee>, collateral_per_lot: u64, amount: u64, seed: u8) -> DrgPool5Note {
        DrgPool5Note {
            asset_id: [0x11; 32],
            amount,
            owner_root: [seed; 32],
            app_tag: flow_escrow_app_tag(venue_id, &escrow_terms(local, payee).unwrap(), collateral_per_lot),
            salt: [seed ^ 0x5a; 24],
        }
    }

    fn directory(v: usize) -> SuperpositionFlowDirectory {
        SuperpositionFlowDirectory::new((0..v).map(|i| [0xA0 + i as u8; 32]).collect()).unwrap()
    }

    fn curves(local: &FlowStepSchedule) -> ([u64; FLOW_TICKS], [u64; FLOW_TICKS]) {
        let (mut buy, mut sell) = ([0u64; FLOW_TICKS], [0u64; FLOW_TICKS]);
        let mut run = 0;
        for t in (0..FLOW_TICKS).rev() {
            run += local.buy_steps[t];
            buy[t] = run;
        }
        run = 0;
        for t in 0..FLOW_TICKS {
            run += local.sell_steps[t];
            sell[t] = run;
        }
        (buy, sell)
    }

    #[test]
    fn one_share_from_each_seat_opens_every_venue_at_once() {
        let deal = FlowKeyDeal::deal_seeded([0x77; 32], 4, 3, 0, 0).unwrap();
        for v_count in [1usize, 2, 4, 8, 16] {
            let dir = directory(v_count);
            let tps = dir.ticks_per_side();
            assert_eq!(tps * v_count, FLOW_TICKS);
            let nothing = FlowStepSchedule { buy_steps: [0; FLOW_TICKS], sell_steps: [0; FLOW_TICKS] };
            let mut expected = vec![nothing.clone(); v_count];
            let mut orders = Vec::new();

            // Three orders a venue: a buy and a sell at one tick each, and a schedule of several ticks.
            for v in 0..v_count {
                for k in 0..3u64 {
                    let seed = (v as u64 * 3 + k) as u8;
                    let (local, payee) = if k < 2 {
                        let side = if k == 0 { FlowSide::Buy } else { FlowSide::Sell };
                        let limit_tick = ((7 * v as u64 + 3 * k) % tps as u64) as u8;
                        let spec = FlowOrderSpec { side, lot_qty: 100 + 17 * (v as u64 + k), limit_tick };
                        (FlowStepSchedule::from_limit_order(spec).unwrap(), Some(PAYEE))
                    } else {
                        let mut s = nothing.clone();
                        s.buy_steps[0] = 5 + v as u64;
                        s.buy_steps[tps - 1] = 9;
                        s.sell_steps[tps / 2] = 4;
                        (s, None)
                    };
                    let lots = local.max_buy_lots().unwrap().max(local.max_sell_lots().unwrap());
                    let note = escrow(&dir.venues()[v], &local, payee.as_ref(), 10, lots * 10, seed);
                    let (ct, wit) = dir.encrypt_order(&deal.epoch_key, v, &local, 10, note, payee, &[seed; 32]).unwrap();
                    if k == 0 || v == 0 {
                        dir.verify_order_relation(&deal.epoch_key, &ct, &wit).unwrap();
                    }
                    for t in 0..FLOW_TICKS {
                        expected[v].buy_steps[t] += local.buy_steps[t];
                        expected[v].sell_steps[t] += local.sell_steps[t];
                    }
                    orders.push(ct);
                }
            }
            // And an order that asks for nothing, with an escrow that holds nothing.
            let cover_note = escrow(&dir.venues()[v_count - 1], &nothing, None, 10, 0, 0xEE);
            let (cover, cover_wit) = dir.encrypt_cover(&deal.epoch_key, v_count - 1, 10, cover_note, &[0xEE; 32]).unwrap();
            dir.verify_order_relation(&deal.epoch_key, &cover, &cover_wit).unwrap();
            orders.push(cover);

            // Every order, whichever venue it is for and the cover with them: the same bytes where a venue was named, and the same length.
            let id = dir.directory_id();
            assert!(orders.iter().all(|o| o.venue_id == id && o.to_bytes().len() == FlowOrderCiphertext::WIRE_BYTES));

            let agg = dir.sum_batch(&orders).unwrap();
            let seq = 40 + v_count as u64;
            let shares: Vec<FlowBatchShare> = deal.seat_secrets.iter().map(|s| s.partial_decrypt(&agg, seq).unwrap()).collect();
            assert!(shares.iter().all(|s| s.d_share.len() * 16 == FLOW_BATCH_SHARE_PAYLOAD_BYTES));
            let opened = dir.reconstruct_all_venues(&deal.epoch_key, &agg, seq, &shares[..3]).unwrap();
            assert_eq!(opened.len(), v_count);
            for (v, got) in opened.iter().enumerate() {
                let (buy, sell) = curves(&expected[v]);
                assert_eq!((got.venue_id, got.log_seq), (dir.venues()[v], seq));
                assert_eq!((got.buy_demand_by_tick, got.sell_supply_by_tick), (buy, sell), "venue {v} of {v_count}");
            }
        }
    }

    #[test]
    fn an_order_for_two_venues_or_for_none_is_refused() {
        let deal = FlowKeyDeal::deal_seeded([0x42; 32], 4, 3, 0, 0).unwrap();
        let dir = directory(4);
        let tps = dir.ticks_per_side();
        let spec = FlowOrderSpec { side: FlowSide::Buy, lot_qty: 250, limit_tick: 9 };
        let local = FlowStepSchedule::from_limit_order(spec).unwrap();
        let good = |seed: u8| escrow(&dir.venues()[1], &local, Some(&PAYEE), 1_000, 250_000, seed);
        let (ct, wit) = dir.encrypt_order(&deal.epoch_key, 1, &local, 1_000, good(7), Some(PAYEE), &[0x99; 32]).unwrap();
        dir.verify_order_relation(&deal.epoch_key, &ct, &wit).unwrap();
        assert_eq!(dir.extract(1, &wit.flow.schedule).unwrap(), local);
        assert_eq!(wit.flow.schedule.buy_steps[tps + 9], 250);
        let refused = |w: &SuperpositionOrderWitness| dir.verify_order_relation(&deal.epoch_key, &ct, w).unwrap_err();

        // A selector with two bits, with none, with a byte that is not a bit, of another length, or for another venue.
        for selector in [vec![0, 1, 1, 0], vec![0, 0, 0, 0], vec![0, 2, 0, 0], vec![1, 0, 0, 255], vec![0, 1], vec![0, 1, 0, 0, 0]] {
            assert_eq!(refused(&SuperpositionOrderWitness { selector, ..wit.clone() }), SuperpositionError::Selector);
        }
        let other = SuperpositionOrderWitness { selector: vec![1, 0, 0, 0], ..wit.clone() };
        assert_eq!(refused(&other), SuperpositionError::StepOutsideSelectedVenue(tps + 9));

        // One escrow for steps in two venues: the second venue's step is outside the selected block.
        let mut two = wit.clone();
        two.flow.schedule.sell_steps[3 * tps + 2] = 1;
        assert_eq!(refused(&two), SuperpositionError::StepOutsideSelectedVenue(3 * tps + 2));

        // The same order with an escrow tagged for another venue of the directory, or that covers one lot less.
        let elsewhere = escrow(&dir.venues()[2], &local, Some(&PAYEE), 1_000, 250_000, 8);
        assert_eq!(
            dir.encrypt_order(&deal.epoch_key, 1, &local, 1_000, elsewhere, Some(PAYEE), &[1; 32]).unwrap_err(),
            SuperpositionError::Flow(FlowError::EscrowCommitmentMismatch)
        );
        let poor = escrow(&dir.venues()[1], &local, Some(&PAYEE), 1_000, 249_999, 9);
        assert!(matches!(
            dir.encrypt_order(&deal.epoch_key, 1, &local, 1_000, poor, Some(PAYEE), &[1; 32]),
            Err(SuperpositionError::Flow(FlowError::InsufficientEscrowCollateral { have: 249_999, need: 250_000 }))
        ));
        // A proof with another note than the committed one.
        let mut swapped = wit.clone();
        swapped.flow.escrow_note = good(8);
        assert_eq!(refused(&swapped), SuperpositionError::Flow(FlowError::EscrowCommitmentMismatch));

        // A ciphertext changed after it was proved.
        let mut poisoned = ct.clone();
        poisoned.w_compressed[(tps + 9) * 13 + 12] ^= 0x40;
        assert_eq!(
            dir.verify_order_relation(&deal.epoch_key, &poisoned, &wit),
            Err(SuperpositionError::Flow(FlowError::NttRelationFailed))
        );

        // A tick that a venue of this directory does not have, a venue that it does not have, and an order of nothing sent as an order.
        let mut far = local.clone();
        far.buy_steps[tps] = 1;
        let any = || good(1);
        assert_eq!(
            dir.encrypt_order(&deal.epoch_key, 1, &far, 1_000, any(), None, &[1; 32]).unwrap_err(),
            SuperpositionError::TickOutsideVenue(tps)
        );
        assert_eq!(
            dir.encrypt_order(&deal.epoch_key, 4, &local, 1_000, any(), Some(PAYEE), &[1; 32]).unwrap_err(),
            SuperpositionError::UnknownVenue(4)
        );
        let nothing = FlowStepSchedule { buy_steps: [0; FLOW_TICKS], sell_steps: [0; FLOW_TICKS] };
        assert_eq!(
            dir.encrypt_order(&deal.epoch_key, 1, &nothing, 1_000, any(), None, &[1; 32]).unwrap_err(),
            SuperpositionError::Flow(FlowError::ZeroQuantity)
        );

        // An order that names a venue, or another epoch's directory, is in no sum of this one; nor is its proof this one's.
        let mut named = ct.clone();
        named.venue_id = dir.venues()[1];
        assert_eq!(dir.sum_batch(&[ct.clone(), named.clone()]), Err(SuperpositionError::Flow(FlowError::VenueMismatch)));
        assert_eq!(
            dir.verify_order_relation(&deal.epoch_key, &named, &wit),
            Err(SuperpositionError::Flow(FlowError::VenueMismatch))
        );
        let later = directory(8);
        assert_ne!(later.directory_id(), dir.directory_id());
        assert_eq!(later.sum_batch(&[ct.clone()]), Err(SuperpositionError::Flow(FlowError::VenueMismatch)));

        // What another directory's sum opened to is not read as this one's, and something that is no curve is read as nothing.
        let agg = dir.sum_batch(&[ct]).unwrap();
        let shares: Vec<_> = deal.seat_secrets.iter().map(|s| s.partial_decrypt(&agg, 5).unwrap()).collect();
        let wide = reconstruct_excess_demand(&deal.epoch_key, &agg, 5, &shares).unwrap();
        assert_eq!(later.demultiplex(&wide), Err(SuperpositionError::Flow(FlowError::VenueMismatch)));
        assert_eq!(later.reconstruct_all_venues(&deal.epoch_key, &agg, 5, &shares), Err(SuperpositionError::Flow(FlowError::VenueMismatch)));
        let mut rising = wide.clone();
        rising.buy_demand_by_tick[FLOW_TICKS - 1] = 1;
        rising.buy_demand_by_tick[FLOW_TICKS - 2] = 0;
        assert_eq!(dir.demultiplex(&rising), Err(SuperpositionError::NotACurve));
        let per_venue = dir.demultiplex(&wide).unwrap();
        assert_eq!(per_venue[1].buy_demand_by_tick[9], 250);
        assert_eq!(per_venue[1].buy_demand_by_tick[10], 0);
        assert!(per_venue.iter().enumerate().all(|(v, a)| v == 1 || a.buy_demand_by_tick == [0; FLOW_TICKS]));
        assert!(per_venue.iter().all(|a| a.sell_supply_by_tick == [0; FLOW_TICKS]));
    }

    #[test]
    fn a_directory_has_a_power_of_two_of_venues_each_once() {
        for v in [0usize, 3, 5, 6, 7, 9, 12, 15, 17, 32] {
            assert_eq!(
                SuperpositionFlowDirectory::new((0..v).map(|i| [i as u8; 32]).collect()),
                Err(SuperpositionError::Directory)
            );
        }
        assert_eq!(SuperpositionFlowDirectory::new(vec![[1; 32], [1; 32]]), Err(SuperpositionError::Directory));
        // The directory is of its venues and of their order.
        let (a, b) = ([1u8; 32], [2u8; 32]);
        let ab = SuperpositionFlowDirectory::new(vec![a, b]).unwrap();
        let ba = SuperpositionFlowDirectory::new(vec![b, a]).unwrap();
        assert_ne!(ab.directory_id(), ba.directory_id());
        assert_eq!((ab.index_of(&b), ab.index_of(&[3; 32]), ab.ticks_per_side()), (Some(1), None, 64));
        // A venue's schedule goes into its block and comes back out, and is zero in every other venue's.
        let dir = directory(16);
        let mut local = FlowStepSchedule { buy_steps: [0; FLOW_TICKS], sell_steps: [0; FLOW_TICKS] };
        local.buy_steps[..8].copy_from_slice(&[1, 2, 3, 4, 5, 6, 7, 8]);
        local.sell_steps[7] = 11;
        let wide = dir.embed(13, &local).unwrap();
        for v in 0..16 {
            let part = dir.extract(v, &wide).unwrap();
            assert_eq!(part == local, v == 13);
            assert!(v == 13 || part.buy_steps.iter().chain(&part.sell_steps).all(|&n| n == 0));
        }
        // The lots of the wide schedule are its venue's: one escrow covers the order.
        assert_eq!((wide.max_buy_lots(), wide.max_sell_lots()), (Some(36), Some(11)));
        assert_eq!((wide.max_buy_lots(), wide.max_sell_lots()), (local.max_buy_lots(), local.max_sell_lots()));
    }
}
