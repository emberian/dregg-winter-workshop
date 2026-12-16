// SPDX-License-Identifier: Apache-2.0 OR MIT
//! **`DRGRPAY1`**: per-hop relay bandwidth metering paid with `DTIK0001` PayWord ticks.
//!
//! A client streaming over a 3-hop circuit keeps one independent PayWord hash chain per relay
//! ([`CircuitHopPayer`]). Each chain is funded from its own anonymous escrow, so the three relays
//! of one circuit are shown three unrelated `(tab_id, allowance_id, chain_id, pay_root)` tuples and
//! three unrelated session handles. [`CircuitHopPayer::new`] refuses any identifier shared between
//! hops.
//!
//! - **Session handle.** Relay `h` and the client both hold the circuit's forward hop key `k_h`;
//!   the handle is `BLAKE3_keyed(k_h, "DRGHOR03/RELAY_PAY_SESSION/v1")`
//!   ([`crate::hornet::ClientCircuit::relay_pay_sessions`],
//!   [`crate::hornet::RelayNode::process_forward_scratch_paid`]). It never travels with a forwarded
//!   cell, and no two hops can compute each other's.
//! - **Metering.** The relay counts the cells it forwards for a session
//!   ([`RelayBandwidthGate::admit_cell`]). One tick pays for `cells_per_tick` cells of the terms'
//!   [`CellClass`]. The relay forwards while `forwarded - paid <= max_unpaid_cells` and refuses
//!   the next cell otherwise, so a stream that stops releasing ticks costs the relay at most
//!   `max_unpaid_cells` cells. This holds before a session is opened too: an unopened session has
//!   paid for nothing.
//! - **Payment.** A tick is a `108 B` `DTIK0001` frame checked with one `Keccak-256` permutation
//!   per tick step ([`RelayBandwidthGate::apply_tick`]), carried to its relay in a `140 B`
//!   [`hop_tick_envelope`]. The envelope must reach the relay over a path that does not show the
//!   client's address to that relay (for a middle or exit relay: through a circuit); this module
//!   does not carry it.
//! - **Settlement.** At any time the relay holds one `108 B` `DVCH0001` voucher for the highest
//!   tick it verified ([`RelayBandwidthGate::settlement_voucher`]), which is all its escrow claim
//!   needs.
//!
//! The relay is responsible for checking, before [`RelayPayTable::open_session`], that the escrow
//! behind a [`HopPayOpen`] exists on its settlement layer with that `pay_root`, `max_ticks` and the
//! price it charges.
//!
//! [`RelayPayTable::create_durable`] provisions a dedicated checked hop. Its
//! cell admissions and ticks are persisted before success, and an exact
//! latest-envelope retry can recover a missing acknowledgement through
//! [`RelayPayTable::acknowledge_envelope`].

mod recovery;
pub use recovery::{HopContract, TickAck};

use std::collections::HashMap;

use dregg_tab::{
    CheckpointedTabPayer, Digest32, TabTickVerifier, TabTickVoucher, TabVoucherError,
    TAB_TICK_WIRE_BYTES, TAB_VOUCHER_WIRE_BYTES,
};

use crate::conveyor::CellClass;
use crate::hornet::HOPS;

/// Protocol identifier of per-hop relay bandwidth metering.
pub const RELAY_PAY_PROTOCOL_TAG: &[u8] = b"DRGRPAY1";

/// Handle of one pay session, known to one relay and the client only.
pub type PaySessionId = [u8; 32];

/// Wire length of a [`hop_tick_envelope`]: the session handle and one `DTIK0001` frame.
pub const HOP_TICK_ENVELOPE_BYTES: usize = 32 + TAB_TICK_WIRE_BYTES;

/// Errors of relay bandwidth metering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelayPayError {
    /// `cells_per_tick == 0` or `max_unpaid_cells < cells_per_tick`.
    InvalidTerms,
    /// The cell is not of the class the session's terms price.
    ClassMismatch { want: CellClass, got: CellClass },
    /// Forwarding this cell would leave more than `max_unpaid_cells` cells unpaid.
    UnpaidLagExceeded { unpaid: u64, max_unpaid_cells: u32 },
    /// The PayWord tick or allowance was refused.
    Tab(TabVoucherError),
    /// No session with this handle, or the session has no verifier yet.
    UnknownSession,
    /// The session already has a verifier.
    SessionAlreadyOpen,
    /// The session was closed for settlement.
    SessionClosed,
    /// The relay's session table is full.
    TableFull,
    /// Two hops of one circuit were given the same identifier.
    SharedHopIdentifier(&'static str),
    /// Restored circuit payers must refer to the same sent-cell boundary.
    CellCountMismatch,
    /// A tick envelope of the wrong length.
    MalformedEnvelope,
    /// Storage failed or another writer advanced this meter. Reopen before retry.
    Checkpoint,
    /// This operation requires a dedicated durable session.
    NotDurable,
}

impl From<TabVoucherError> for RelayPayError {
    fn from(e: TabVoucherError) -> Self {
        Self::Tab(e)
    }
}

impl std::fmt::Display for RelayPayError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for RelayPayError {}

/// What a relay charges: one tick per `cells_per_tick` cells of `class`, with at most
/// `max_unpaid_cells` forwarded ahead of payment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RelayPayTerms {
    pub class: CellClass,
    pub cells_per_tick: u32,
    pub max_unpaid_cells: u32,
}

impl RelayPayTerms {
    /// `cells_per_tick >= 1` and `max_unpaid_cells >= cells_per_tick`: a client paying each tick
    /// when it falls due is never refused.
    pub fn new(class: CellClass, cells_per_tick: u32, max_unpaid_cells: u32) -> Result<Self, RelayPayError> {
        if cells_per_tick == 0 || max_unpaid_cells < cells_per_tick {
            return Err(RelayPayError::InvalidTerms);
        }
        Ok(Self { class, cells_per_tick, max_unpaid_cells })
    }
}

/// The public half of one hop's allowance, shown to that hop's relay only.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HopPayOpen {
    pub tab_id: Digest32,
    pub allowance_id: Digest32,
    pub chain_id: Digest32,
    pub pay_root: Digest32,
    pub max_ticks: u32,
}

impl HopPayOpen {
    /// The streaming verifier of this allowance at the relay's `unit_price` per tick.
    pub fn verifier(&self, unit_price: u64, max_step_ticks: u32) -> Result<TabTickVerifier, RelayPayError> {
        Ok(TabTickVerifier::new(
            self.tab_id,
            self.allowance_id,
            self.chain_id,
            self.pay_root,
            self.max_ticks,
            unit_price,
            max_step_ticks,
        )?)
    }
}

/// `session || DTIK0001 frame`: one tick addressed to one relay's pay session.
pub fn hop_tick_envelope(
    session: &PaySessionId,
    tick_wire: &[u8; TAB_TICK_WIRE_BYTES],
) -> [u8; HOP_TICK_ENVELOPE_BYTES] {
    let mut out = [0u8; HOP_TICK_ENVELOPE_BYTES];
    out[..32].copy_from_slice(session);
    out[32..].copy_from_slice(tick_wire);
    out
}

/// One relay's meter for one pay session.
///
/// Invariant: `forwarded_cells() - paid_cells() <= terms.max_unpaid_cells` whenever
/// `forwarded_cells() > paid_cells()`. [`Self::admit_cell`] is the only operation that raises
/// `forwarded_cells`, and it refuses when the bound would break; ticks only raise `paid_cells`.
#[derive(Clone, Debug)]
pub struct RelayBandwidthGate {
    terms: RelayPayTerms,
    verifier: Option<TabTickVerifier>,
    forwarded_cells: u64,
    closed: bool,
}

impl RelayBandwidthGate {
    /// A meter over an allowance the relay has checked.
    pub fn new(terms: RelayPayTerms, verifier: TabTickVerifier) -> Self {
        Self { terms, verifier: Some(verifier), forwarded_cells: 0, closed: false }
    }

    /// A meter for a session that has shown no allowance yet. It has paid for nothing, so it
    /// forwards at most `max_unpaid_cells` cells until [`Self::open`].
    pub fn unopened(terms: RelayPayTerms) -> Self {
        Self { terms, verifier: None, forwarded_cells: 0, closed: false }
    }

    /// Attach the allowance of a session that started unopened. Cells already forwarded stay owed.
    pub fn open(&mut self, verifier: TabTickVerifier) -> Result<(), RelayPayError> {
        if self.closed {
            return Err(RelayPayError::SessionClosed);
        }
        if self.verifier.is_some() {
            return Err(RelayPayError::SessionAlreadyOpen);
        }
        self.verifier = Some(verifier);
        Ok(())
    }

    pub fn terms(&self) -> RelayPayTerms {
        self.terms
    }

    pub fn is_open(&self) -> bool {
        self.verifier.is_some()
    }

    /// Cells forwarded for this session.
    pub fn forwarded_cells(&self) -> u64 {
        self.forwarded_cells
    }

    /// Cells the verified ticks pay for: `highest_tick * cells_per_tick`.
    pub fn paid_cells(&self) -> u64 {
        let ticks = self.verifier.as_ref().map_or(0, TabTickVerifier::highest_tick);
        u64::from(ticks) * u64::from(self.terms.cells_per_tick)
    }

    /// Cells forwarded and not yet paid for.
    pub fn unpaid_cells(&self) -> u64 {
        self.forwarded_cells.saturating_sub(self.paid_cells())
    }

    /// Account one cell about to be forwarded. Refuses, leaving the meter unchanged, when the
    /// session is closed, the class is not the priced one, or the cell would be the
    /// `max_unpaid_cells + 1`-th unpaid one. Returns the unpaid count after the cell.
    pub fn admit_cell(&mut self, class: CellClass) -> Result<u64, RelayPayError> {
        if self.closed {
            return Err(RelayPayError::SessionClosed);
        }
        if class != self.terms.class {
            return Err(RelayPayError::ClassMismatch { want: self.terms.class, got: class });
        }
        let unpaid = self.forwarded_cells.saturating_add(1).saturating_sub(self.paid_cells());
        if unpaid > u64::from(self.terms.max_unpaid_cells) {
            return Err(RelayPayError::UnpaidLagExceeded {
                unpaid,
                max_unpaid_cells: self.terms.max_unpaid_cells,
            });
        }
        self.forwarded_cells += 1;
        Ok(unpaid)
    }

    /// Verify one `108 B` `DTIK0001` frame. Returns the number of newly paid ticks.
    pub fn apply_tick(&mut self, tick_wire: &[u8]) -> Result<u32, RelayPayError> {
        if self.closed {
            return Err(RelayPayError::SessionClosed);
        }
        let verifier = self.verifier.as_mut().ok_or(RelayPayError::UnknownSession)?;
        Ok(verifier.verify_wire_tick(tick_wire)?)
    }

    /// The one voucher this session's escrow claim needs: the highest verified tick.
    pub fn settlement_voucher(&self) -> Option<TabTickVoucher> {
        self.verifier.as_ref().map(TabTickVerifier::current_voucher)
    }

    /// [`Self::settlement_voucher`] as its `108 B` `DVCH0001` wire frame.
    pub fn settlement_wire(&self) -> Option<[u8; TAB_VOUCHER_WIRE_BYTES]> {
        self.settlement_voucher().map(|v| v.to_wire_bytes())
    }

    /// What the verified ticks are worth: `highest_tick * unit_price`.
    pub fn accrued_payout(&self) -> Result<u64, RelayPayError> {
        match &self.verifier {
            None => Ok(0),
            Some(v) => Ok(v.accrued_payout()?),
        }
    }

    /// Stop forwarding and accepting ticks for this session; returns the settlement voucher.
    pub fn close(&mut self) -> Option<TabTickVoucher> {
        self.closed = true;
        if let Some(v) = self.verifier.as_mut() {
            v.close();
        }
        self.settlement_voucher()
    }
}

/// One relay's pay sessions, by session handle. Holds at most `max_sessions` meters.
#[derive(Clone, Debug)]
pub struct RelayPayTable {
    terms: RelayPayTerms,
    max_sessions: usize,
    sessions: HashMap<PaySessionId, RelayBandwidthGate>,
    store: Option<recovery::Store>,
}

impl RelayPayTable {
    pub fn new(terms: RelayPayTerms, max_sessions: usize) -> Self {
        Self { terms, max_sessions, sessions: HashMap::new(), store: None }
    }

    pub fn terms(&self) -> RelayPayTerms {
        self.terms
    }

    pub fn len(&self) -> usize {
        self.sessions.len()
    }

    pub fn is_empty(&self) -> bool {
        self.sessions.is_empty()
    }

    pub fn gate(&self, session: &PaySessionId) -> Option<&RelayBandwidthGate> {
        self.sessions.get(session)
    }

    fn gate_or_unopened(&mut self, session: &PaySessionId) -> Result<&mut RelayBandwidthGate, RelayPayError> {
        if !self.sessions.contains_key(session) {
            if self.sessions.len() >= self.max_sessions {
                return Err(RelayPayError::TableFull);
            }
            self.sessions.insert(*session, RelayBandwidthGate::unopened(self.terms));
        }
        self.sessions.get_mut(session).ok_or(RelayPayError::UnknownSession)
    }

    /// Account one authenticated cell of `session` about to be forwarded
    /// ([`RelayBandwidthGate::admit_cell`]). A volatile session seen for the
    /// first time starts unopened. A durable table rejects unknown handles.
    pub fn admit_cell(&mut self, session: &PaySessionId, class: CellClass) -> Result<u64, RelayPayError> {
        if self.store.is_some() {
            return self.update(session, |gate| gate.admit_cell(class));
        }
        self.gate_or_unopened(session)?.admit_cell(class)
    }

    /// Attach a checked allowance to `session`.
    pub fn open_session(&mut self, session: &PaySessionId, verifier: TabTickVerifier) -> Result<(), RelayPayError> {
        self.gate_or_unopened(session)?.open(verifier)
    }

    /// Verify one tick for `session`.
    pub fn apply_tick(&mut self, session: &PaySessionId, tick_wire: &[u8]) -> Result<u32, RelayPayError> {
        if let Some(store) = &self.store {
            store.check_step(self.gate(session).ok_or(RelayPayError::UnknownSession)?, tick_wire)?;
        }
        self.update(session, |gate| gate.apply_tick(tick_wire))
    }

    /// Verify one [`hop_tick_envelope`].
    pub fn apply_envelope(&mut self, envelope: &[u8]) -> Result<u32, RelayPayError> {
        if envelope.len() != HOP_TICK_ENVELOPE_BYTES {
            return Err(RelayPayError::MalformedEnvelope);
        }
        let mut session = [0u8; 32];
        session.copy_from_slice(&envelope[..32]);
        self.apply_tick(&session, &envelope[32..])
    }

    /// Close `session` and keep its meter, so the handle cannot start a fresh unpaid window.
    /// Returns no voucher on storage failure. Use [`Self::try_close_session`] for the error.
    pub fn close_session(&mut self, session: &PaySessionId) -> Option<TabTickVoucher> {
        self.try_close_session(session).ok().flatten()
    }

    /// A durable close returns the voucher only after publishing the closed meter.
    pub fn try_close_session(&mut self, session: &PaySessionId) -> Result<Option<TabTickVoucher>, RelayPayError> {
        self.update(session, |gate| Ok(gate.close()))
    }

    /// Drop the meters of sessions whose circuits can no longer forward (their tick range ended),
    /// returning each dropped session's settlement voucher. A durable table
    /// keeps its single closed meter. Use [`Self::try_close_session`] to
    /// distinguish an I/O failure from no expiration.
    pub fn expire(&mut self, mut expired: impl FnMut(&PaySessionId) -> bool) -> Vec<TabTickVoucher> {
        if self.store.is_some() {
            let id = *self.sessions.keys().next().expect("dedicated session");
            if expired(&id) && !self.sessions[&id].closed {
                return self.close_session(&id).into_iter().collect();
            }
            return Vec::new();
        }
        let mut vouchers = Vec::new();
        self.sessions.retain(|id, gate| {
            if expired(id) {
                vouchers.extend(gate.close());
                false
            } else {
                true
            }
        });
        vouchers
    }
}

/// The client's payer for one hop: one PayWord chain and one session handle.
#[derive(Debug)]
pub struct HopPayer {
    session: PaySessionId,
    terms: RelayPayTerms,
    open: HopPayOpen,
    payer: CheckpointedTabPayer,
    // The final tick reveals the seed itself. Catch reuse even when the
    // tab and chain domains make the public roots unrelated.
    seed_check: SeedCheck,
    cells_sent: u64,
}

struct SeedCheck(zeroize::Zeroizing<Digest32>);

impl std::fmt::Debug for SeedCheck {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("[REDACTED]")
    }
}

impl HopPayer {
    /// A payer for the relay reachable under `session`, over the allowance
    /// `(tab_id, allowance_id, chain_id)` of `max_ticks` ticks with secret `pay_seed`.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        session: PaySessionId,
        terms: RelayPayTerms,
        tab_id: Digest32,
        allowance_id: Digest32,
        chain_id: Digest32,
        max_ticks: u32,
        pay_seed: Digest32,
    ) -> Result<Self, RelayPayError> {
        let terms = RelayPayTerms::new(terms.class, terms.cells_per_tick, terms.max_unpaid_cells)?;
        let (payer, pay_root) = CheckpointedTabPayer::new(tab_id, allowance_id, chain_id, max_ticks, pay_seed)?;
        let open = HopPayOpen { tab_id, allowance_id, chain_id, pay_root, max_ticks };
        let seed_check = SeedCheck(zeroize::Zeroizing::new(*blake3::hash(&pay_seed).as_bytes()));
        Ok(Self { session, terms, open, payer, seed_check, cells_sent: 0 })
    }

    pub fn session(&self) -> PaySessionId {
        self.session
    }

    /// What this hop's relay is shown to open the session.
    pub fn open(&self) -> HopPayOpen {
        self.open
    }

    pub fn cells_sent(&self) -> u64 {
        self.cells_sent
    }

    pub fn ticks_released(&self) -> u32 {
        self.payer.ticks_emitted()
    }

    /// Cells sent and not yet covered by a released tick.
    pub fn unpaid_cells(&self) -> u64 {
        self.cells_sent
            .saturating_sub(u64::from(self.ticks_released()) * u64::from(self.terms.cells_per_tick))
    }

    /// Account one cell sent through this hop. Every `cells_per_tick`-th cell releases the next
    /// tick, returned as the envelope to deliver to this hop's relay. Fails without counting the
    /// cell when the class is not the priced one or the allowance is spent; the caller then stops
    /// the stream or opens a new allowance.
    pub fn on_cell_sent(&mut self, class: CellClass) -> Result<Option<[u8; HOP_TICK_ENVELOPE_BYTES]>, RelayPayError> {
        if class != self.terms.class {
            return Err(RelayPayError::ClassMismatch { want: self.terms.class, got: class });
        }
        if self.unpaid_cells() + 1 < u64::from(self.terms.cells_per_tick) {
            self.cells_sent += 1;
            return Ok(None);
        }
        let tick = self.payer.next_tick()?;
        self.cells_sent += 1;
        Ok(Some(hop_tick_envelope(&self.session, &tick.to_wire_bytes())))
    }
}

/// The client's payers for the three hops of one circuit.
#[derive(Debug)]
pub struct CircuitHopPayer {
    hops: [HopPayer; HOPS],
}

impl CircuitHopPayer {
    /// Refuses hops that share a session handle, `tab_id`, `allowance_id`, `chain_id` or
    /// `pay_root`: colluding relays comparing what they were shown must find nothing in common.
    pub fn new(hops: [HopPayer; HOPS]) -> Result<Self, RelayPayError> {
        for i in 0..HOPS {
            for j in i + 1..HOPS {
                let (a, b) = (&hops[i], &hops[j]);
                if a.cells_sent != b.cells_sent {
                    return Err(RelayPayError::CellCountMismatch);
                }
                let ids = |h: &HopPayer| {
                    [h.session, h.open.tab_id, h.open.allowance_id, h.open.chain_id, h.open.pay_root]
                };
                let shared = if a.session == b.session {
                    Some("session")
                } else if a.open.tab_id == b.open.tab_id {
                    Some("tab_id")
                } else if a.open.allowance_id == b.open.allowance_id {
                    Some("allowance_id")
                } else if a.open.chain_id == b.open.chain_id {
                    Some("chain_id")
                } else if a.open.pay_root == b.open.pay_root {
                    Some("pay_root")
                } else if ids(a).iter().any(|field| ids(b).contains(field)) {
                    Some("cross-field")
                } else if a.seed_check.0 == b.seed_check.0 {
                    Some("pay_seed")
                } else {
                    None
                };
                if let Some(what) = shared {
                    return Err(RelayPayError::SharedHopIdentifier(what));
                }
            }
        }
        Ok(Self { hops })
    }

    pub fn hop(&self, h: usize) -> &HopPayer {
        &self.hops[h]
    }

    /// What each hop's relay is shown to open its session.
    pub fn opens(&self) -> [HopPayOpen; HOPS] {
        [self.hops[0].open, self.hops[1].open, self.hops[2].open]
    }

    /// Account one cell sent through the circuit: every relay forwards it, so every hop is
    /// charged. Returns, per hop, the tick envelope that fell due. Nothing is counted when any
    /// hop would refuse.
    pub fn on_cell_sent(
        &mut self,
        class: CellClass,
    ) -> Result<[Option<[u8; HOP_TICK_ENVELOPE_BYTES]>; HOPS], RelayPayError> {
        for hop in &self.hops {
            if class != hop.terms.class {
                return Err(RelayPayError::ClassMismatch { want: hop.terms.class, got: class });
            }
            let due = hop.unpaid_cells() + 1 >= u64::from(hop.terms.cells_per_tick);
            if due && hop.payer.remaining_ticks() == 0 {
                return Err(RelayPayError::Tab(TabVoucherError::TickExceedsMax));
            }
        }
        let mut out = [None; HOPS];
        for (slot, hop) in out.iter_mut().zip(self.hops.iter_mut()) {
            *slot = hop.on_cell_sent(class)?;
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const CLASS: CellClass = CellClass::Stream40KiB;

    fn terms() -> RelayPayTerms {
        RelayPayTerms::new(CLASS, 4, 8).unwrap()
    }

    fn hop_payer(tag: u8, max_ticks: u32) -> HopPayer {
        HopPayer::new([tag; 32], terms(), [tag ^ 0x10; 32], [tag ^ 0x20; 32], [tag ^ 0x30; 32], max_ticks, [tag ^ 0x40; 32])
            .unwrap()
    }

    #[test]
    fn terms_require_a_window_of_at_least_one_tick() {
        assert_eq!(RelayPayTerms::new(CLASS, 0, 8), Err(RelayPayError::InvalidTerms));
        assert_eq!(RelayPayTerms::new(CLASS, 4, 3), Err(RelayPayError::InvalidTerms));
        assert!(RelayPayTerms::new(CLASS, 4, 4).is_ok());
    }

    #[test]
    fn honest_stream_is_never_refused_and_settles_with_one_voucher() {
        let mut payer = CircuitHopPayer::new([hop_payer(1, 64), hop_payer(2, 64), hop_payer(3, 64)]).unwrap();
        let opens = payer.opens();
        let mut relays: Vec<RelayPayTable> = (0..HOPS).map(|_| RelayPayTable::new(terms(), 16)).collect();
        for h in 0..HOPS {
            relays[h].open_session(&payer.hop(h).session(), opens[h].verifier(7, 16).unwrap()).unwrap();
        }
        for cell in 1..=100u64 {
            let due = payer.on_cell_sent(CLASS).unwrap();
            for h in 0..HOPS {
                let session = payer.hop(h).session();
                relays[h].admit_cell(&session, CLASS).unwrap();
                if let Some(env) = due[h] {
                    assert_eq!(relays[h].apply_envelope(&env), Ok(1));
                }
                let gate = relays[h].gate(&session).unwrap();
                assert_eq!(gate.forwarded_cells(), cell);
                assert!(gate.unpaid_cells() < 4);
            }
        }
        for h in 0..HOPS {
            let session = payer.hop(h).session();
            let gate = relays[h].gate(&session).unwrap();
            assert_eq!(gate.paid_cells(), 100);
            assert_eq!(gate.accrued_payout(), Ok(25 * 7));
            let voucher = relays[h].close_session(&session).unwrap();
            assert_eq!(voucher.tick, 25);
            assert_eq!(voucher.to_wire_bytes().len(), 108);
            voucher.verify_against_root(&opens[h].chain_id, &opens[h].pay_root, opens[h].max_ticks).unwrap();
            assert_eq!(relays[h].admit_cell(&session, CLASS), Err(RelayPayError::SessionClosed));
        }
    }

    #[test]
    fn free_rider_is_cut_off_after_max_unpaid_cells() {
        let mut hop = hop_payer(9, 64);
        let mut gate = RelayBandwidthGate::new(terms(), hop.open().verifier(1, 16).unwrap());
        // Pay the first tick, then stop releasing ticks.
        let mut first_tick = None;
        for _ in 0..4 {
            gate.admit_cell(CLASS).unwrap();
            if let Some(env) = hop.on_cell_sent(CLASS).unwrap() {
                first_tick = Some(env);
            }
        }
        gate.apply_tick(&first_tick.unwrap()[32..]).unwrap();
        for _ in 0..8 {
            gate.admit_cell(CLASS).unwrap();
        }
        assert_eq!(
            gate.admit_cell(CLASS),
            Err(RelayPayError::UnpaidLagExceeded { unpaid: 9, max_unpaid_cells: 8 })
        );
        assert_eq!(gate.forwarded_cells(), 12);
        assert_eq!(gate.unpaid_cells(), 8);
        // A replayed tick buys nothing.
        assert_eq!(
            gate.apply_tick(&first_tick.unwrap()[32..]),
            Err(RelayPayError::Tab(TabVoucherError::StaleOrReplayTick))
        );
        assert!(gate.admit_cell(CLASS).is_err());
    }

    #[test]
    fn unopened_session_gets_the_same_window_and_no_more() {
        let mut table = RelayPayTable::new(terms(), 1);
        let session = [0x77; 32];
        for _ in 0..8 {
            table.admit_cell(&session, CLASS).unwrap();
        }
        assert!(matches!(table.admit_cell(&session, CLASS), Err(RelayPayError::UnpaidLagExceeded { .. })));
        assert_eq!(table.apply_tick(&session, &[0u8; 108]), Err(RelayPayError::UnknownSession));
        assert_eq!(table.admit_cell(&[0x78; 32], CLASS), Err(RelayPayError::TableFull));
        assert_eq!(
            table.admit_cell(&session, CellClass::Small4KiB),
            Err(RelayPayError::ClassMismatch { want: CLASS, got: CellClass::Small4KiB })
        );
        // Opening late does not forgive the cells already forwarded.
        let mut hop = hop_payer(5, 64);
        table.open_session(&session, hop.open().verifier(1, 16).unwrap()).unwrap();
        assert!(table.admit_cell(&session, CLASS).is_err());
        let mut env = None;
        for _ in 0..4 {
            env = env.or(hop.on_cell_sent(CLASS).unwrap());
        }
        table.apply_tick(&session, &env.unwrap()[32..]).unwrap();
        assert_eq!(table.admit_cell(&session, CLASS), Ok(5));
    }

    #[test]
    fn a_tick_for_one_hop_pays_no_other_hop() {
        let mut a = hop_payer(1, 64);
        let b = hop_payer(2, 64);
        let mut gate_b = RelayBandwidthGate::new(terms(), b.open().verifier(1, 16).unwrap());
        let mut env = None;
        for _ in 0..4 {
            env = env.or(a.on_cell_sent(CLASS).unwrap());
        }
        assert_eq!(
            gate_b.apply_tick(&env.unwrap()[32..]),
            Err(RelayPayError::Tab(TabVoucherError::TabIdMismatch))
        );
    }

    #[test]
    fn hops_sharing_any_identifier_are_refused() {
        let same_session = HopPayer::new([1; 32], terms(), [0xA1; 32], [0xA2; 32], [0xA3; 32], 8, [0xA4; 32]).unwrap();
        assert_eq!(
            CircuitHopPayer::new([hop_payer(1, 8), same_session, hop_payer(3, 8)]).err(),
            Some(RelayPayError::SharedHopIdentifier("session"))
        );
        let same_tab = HopPayer::new([7; 32], terms(), [1 ^ 0x10; 32], [0xB2; 32], [0xB3; 32], 8, [0xB4; 32]).unwrap();
        assert_eq!(
            CircuitHopPayer::new([hop_payer(1, 8), hop_payer(2, 8), same_tab]).err(),
            Some(RelayPayError::SharedHopIdentifier("tab_id"))
        );
    }

    #[test]
    fn a_spent_allowance_stops_the_circuit_without_charging_any_hop() {
        let mut payer = CircuitHopPayer::new([hop_payer(1, 1), hop_payer(2, 64), hop_payer(3, 64)]).unwrap();
        for _ in 0..7 {
            payer.on_cell_sent(CLASS).unwrap();
        }
        assert_eq!(payer.on_cell_sent(CLASS), Err(RelayPayError::Tab(TabVoucherError::TickExceedsMax)));
        for h in 0..HOPS {
            assert_eq!(payer.hop(h).cells_sent(), 7);
        }
    }
}
