//! A dedicated relay session in a private, trusted, existing directory.
//! One synced record per mutation. A separate stable lock serializes even
//! stale copies of the table across atomic replacement of the checkpoint.
//! A complete rollback of the directory is outside this local model.
use super::*;
use dregg_tab::TabTickFrame;
use std::{
    fs::{self, File, OpenOptions},
    io::{self, Read, Write},
    path::{Path, PathBuf},
};
use zeroize::Zeroizing;

const MAGIC: &[u8; 8] = b"DRGRCP01";
const BODY: usize = 8 + 8 + 1 + TAB_VOUCHER_WIRE_BYTES;
const SIZE: usize = BODY + 32;

type Result<T> = std::result::Result<T, RelayPayError>;

/// One relay's independently checked escrow and local tariff. The caller
/// must assign this allowance to exactly one session and directory.
#[derive(Clone, Copy)]
pub struct HopContract {
    pub session: PaySessionId,
    pub terms: RelayPayTerms,
    pub allowance: HopPayOpen,
    pub unit_price: u64,
    pub max_step_ticks: u32,
}

/// Digest of the exact cumulative payment at this hop, including its session.
/// Use only on an authenticated channel. Equality binds the response to the
/// client's pending bytes, but does not authenticate a remote relay.
#[derive(PartialEq, Eq)]
pub struct TickAck(Digest32);

impl TickAck {
    pub fn confirms(&self, pending: &[u8; HOP_TICK_ENVELOPE_BYTES]) -> bool {
        self.0 == Self::digest(pending)
    }

    fn digest(bytes: &[u8; HOP_TICK_ENVELOPE_BYTES]) -> Digest32 {
        blake3::derive_key("DRGRPAY1/accepted-envelope/v1", bytes)
    }

    pub fn into_bytes(self) -> Digest32 {
        self.0
    }

    /// Decode after authenticating the reply over this hop's private channel.
    pub fn from_bytes(bytes: Digest32) -> Self {
        Self(bytes)
    }
}

#[derive(Clone)]
pub(super) struct Store {
    dir: PathBuf,
    key: Zeroizing<Digest32>,
    max_step: u32,
}

impl std::fmt::Debug for Store {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Store(..)")
    }
}

fn storage<T>(_: T) -> RelayPayError {
    RelayPayError::Checkpoint
}

fn writable(path: &Path) -> io::Result<File> {
    let mut options = OpenOptions::new();
    options.create(true).read(true).write(true).truncate(false);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    options.open(path)
}

impl Store {
    fn new(dir: &Path, c: HopContract, key: Digest32) -> Result<Self> {
        let t = c.terms;
        RelayPayTerms::new(t.class, t.cells_per_tick, t.max_unpaid_cells)?;
        let a = c.allowance;
        a.verifier(c.unit_price, c.max_step_ticks)?;
        let mut h = blake3::Hasher::new_keyed(&key);
        h.update(MAGIC)
            .update(&c.session)
            .update(&a.tab_id)
            .update(&a.allowance_id)
            .update(&a.chain_id)
            .update(&a.pay_root)
            .update(&a.max_ticks.to_le_bytes())
            .update(&c.unit_price.to_le_bytes())
            .update(&c.max_step_ticks.to_le_bytes())
            .update(&(t.class.payload_bytes() as u64).to_le_bytes())
            .update(&t.cells_per_tick.to_le_bytes())
            .update(&t.max_unpaid_cells.to_le_bytes());
        Ok(Self {
            dir: dir.canonicalize().map_err(storage)?,
            key: Zeroizing::new(*h.finalize().as_bytes()),
            max_step: c.max_step_ticks,
        })
    }

    /// Wait for the lock. It is held for one mutation at a time, but also for a moment by a child
    /// this process forks meanwhile, until the child's `exec` closes the descriptor it inherited.
    fn lock(&self) -> Result<File> {
        let file = writable(&self.dir.join("lock")).map_err(storage)?;
        file.lock().map_err(storage)?;
        Ok(file)
    }

    fn encode(&self, gate: &RelayBandwidthGate) -> [u8; SIZE] {
        let mut bytes = [0; SIZE];
        bytes[..8].copy_from_slice(MAGIC);
        bytes[8..16].copy_from_slice(&gate.forwarded_cells.to_le_bytes());
        bytes[16] = u8::from(gate.closed);
        bytes[17..BODY].copy_from_slice(&gate.settlement_wire().expect("dedicated allowance"));
        let mac = blake3::keyed_hash(&self.key, &bytes[..BODY]);
        bytes[BODY..].copy_from_slice(mac.as_bytes());
        bytes
    }

    fn read(&self) -> Result<[u8; SIZE]> {
        let mut bytes = [0; SIZE];
        let mut file = File::open(self.dir.join("meter")).map_err(storage)?;
        file.read_exact(&mut bytes).map_err(storage)?;
        if file.read(&mut [0]).map_err(storage)? != 0
            || &bytes[..8] != MAGIC
            || blake3::keyed_hash(&self.key, &bytes[..BODY]) != bytes[BODY..]
        {
            return Err(RelayPayError::Checkpoint);
        }
        Ok(bytes)
    }

    fn sync_dir(&self) -> Result<()> {
        File::open(&self.dir)
            .and_then(|d| d.sync_all())
            .map_err(storage)
    }

    // Caller holds lock. An interrupted staging file has never been
    // acknowledged. Only the atomically replaced meter is authoritative.
    fn publish(&self, bytes: &[u8]) -> Result<()> {
        let path = self.dir.join("next");
        let mut file = writable(&path).map_err(storage)?;
        file.set_len(0).map_err(storage)?;
        file.write_all(bytes).map_err(storage)?;
        file.sync_all().map_err(storage)?;
        fs::rename(path, self.dir.join("meter")).map_err(storage)?;
        self.sync_dir()
    }

    // Restoring the full cumulative voucher requires verifying all its ticks
    // against the original root. Enforce the live step limit separately.
    pub(super) fn check_step(&self, gate: &RelayBandwidthGate, bytes: &[u8]) -> Result<()> {
        let tick = TabTickFrame::from_wire_bytes(bytes)?.tick;
        let paid = gate.settlement_voucher().expect("dedicated allowance").tick;
        if tick.saturating_sub(paid) > self.max_step {
            return Err(TabVoucherError::TickStepTooLarge.into());
        }
        Ok(())
    }
}

fn payment(v: TabTickVoucher) -> TabTickFrame {
    TabTickFrame {
        tab_id: v.tab_id,
        allowance_id: v.allowance_id,
        tick: v.tick,
        preimage: v.preimage,
    }
}

impl RelayPayTable {
    /// Create once after checking this hop's escrow. No other handle can
    /// receive credit or open an unpaid window through this table.
    pub fn create_durable(dir: &Path, contract: HopContract, key: Digest32) -> Result<Self> {
        Self::dedicated(dir, contract, key, true)
    }

    /// Missing state is an error. Reopen after an uncertain write and retry
    /// the last envelope. Do not retry a possibly forwarded cell as a tick.
    pub fn reopen_durable(dir: &Path, contract: HopContract, key: Digest32) -> Result<Self> {
        Self::dedicated(dir, contract, key, false)
    }

    fn dedicated(dir: &Path, c: HopContract, key: Digest32, create: bool) -> Result<Self> {
        let store = Store::new(dir, c, key)?;
        let _guard = store.lock()?;
        let verifier = c.allowance.verifier(c.unit_price, c.allowance.max_ticks)?;
        let mut gate = RelayBandwidthGate::new(c.terms, verifier);
        if create {
            if store.dir.join("meter").try_exists().map_err(storage)? {
                return Err(RelayPayError::SessionAlreadyOpen);
            }
            store.publish(&store.encode(&gate))?;
        } else {
            let bytes = store.read()?;
            let v = TabTickVoucher::from_wire_bytes(&bytes[17..BODY])?;
            if v.tick > 0 {
                gate.apply_tick(&payment(v).to_wire_bytes())?;
            }
            gate.forwarded_cells = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
            if bytes[16] == 1 {
                gate.close();
            }
            if store.encode(&gate) != bytes
                || gate.unpaid_cells() > u64::from(c.terms.max_unpaid_cells)
            {
                return Err(RelayPayError::Checkpoint);
            }
            store.sync_dir()?;
        }
        Ok(Self {
            terms: c.terms,
            max_sessions: 1,
            sessions: HashMap::from([(c.session, gate)]),
            store: Some(store),
        })
    }

    pub(super) fn update<T>(
        &mut self,
        session: &PaySessionId,
        change: impl FnOnce(&mut RelayBandwidthGate) -> Result<T>,
    ) -> Result<T> {
        let gate = self
            .sessions
            .get_mut(session)
            .ok_or(RelayPayError::UnknownSession)?;
        let Some(store) = &self.store else {
            return change(gate);
        };
        let _guard = store.lock()?;
        let old = store.encode(gate);
        if store.read()? != old {
            return Err(RelayPayError::Checkpoint);
        }
        let mut staged = gate.clone();
        let result = change(&mut staged)?;
        let next = store.encode(&staged);
        if old != next {
            store.publish(&next)?;
            *gate = staged;
        }
        Ok(result)
    }

    /// Record a cumulative payment, or acknowledge exactly the most recent
    /// positive frame again (even after close). All older or modified frames
    /// remain invalid. Never count acknowledgements as increments.
    pub fn acknowledge_envelope(&mut self, envelope: &[u8]) -> Result<TickAck> {
        let store = self.store.as_ref().ok_or(RelayPayError::NotDurable)?;
        let bytes: &[u8; HOP_TICK_ENVELOPE_BYTES] = envelope
            .try_into()
            .map_err(|_| RelayPayError::MalformedEnvelope)?;
        let session = bytes[..32].try_into().unwrap();
        let wire = &bytes[32..];
        store.check_step(
            self.gate(&session).ok_or(RelayPayError::UnknownSession)?,
            wire,
        )?;
        self.update(&session, |gate| {
            let current = gate.settlement_voucher().expect("dedicated allowance");
            if current.tick == 0 || payment(current).to_wire_bytes() != wire {
                gate.apply_tick(wire)?;
            }
            Ok(TickAck(TickAck::digest(bytes)))
        })
    }
}

impl HopPayer {
    /// Rebuild from the payer's independently protected sent-cell count and
    /// seed. Return the last cumulative envelope for exact reconciliation.
    /// Never take this count from a relay. Sending a future preimage pays it.
    pub fn recover_sent(
        session: PaySessionId,
        terms: RelayPayTerms,
        open: HopPayOpen,
        seed: Digest32,
        cells: u64,
    ) -> Result<(Self, Option<[u8; HOP_TICK_ENVELOPE_BYTES]>)> {
        let mut hop = Self::new(
            session,
            terms,
            open.tab_id,
            open.allowance_id,
            open.chain_id,
            open.max_ticks,
            seed,
        )?;
        if hop.open != open {
            return Err(RelayPayError::Checkpoint);
        }
        let tick = u32::try_from(cells / u64::from(terms.cells_per_tick))
            .map_err(|_| TabVoucherError::TickExceedsMax)?;
        let latest = if tick == 0 {
            None
        } else {
            let frame = hop.payer.issue_tick(tick)?;
            Some(hop_tick_envelope(&session, &frame.to_wire_bytes()))
        };
        hop.cells_sent = cells;
        Ok((hop, latest))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    const CLASS: CellClass = CellClass::Stream40KiB;
    const KEY: Digest32 = [99; 32];

    struct Temp(PathBuf);
    impl Temp {
        fn new() -> Self {
            let path = std::env::temp_dir().join(format!("drg-{:032x}", rand::random::<u128>()));
            fs::create_dir(&path).unwrap();
            Self(path)
        }
    }

    impl Drop for Temp {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }

    fn payer(i: u8) -> HopPayer {
        HopPayer::new(
            [i; 32],
            RelayPayTerms::new(CLASS, 2, 3).unwrap(),
            [i + 10; 32],
            [i + 20; 32],
            [i + 30; 32],
            12,
            [i + 40; 32],
        )
        .unwrap()
    }

    fn contract(h: &HopPayer) -> HopContract {
        HopContract {
            session: h.session(),
            terms: h.terms,
            allowance: h.open(),
            unit_price: 7,
            max_step_ticks: 1,
        }
    }

    #[test]
    fn three_hops_resume_a_partial_acknowledgement() {
        let dirs = [Temp::new(), Temp::new(), Temp::new()];
        let mut circuit = CircuitHopPayer::new([payer(1), payer(2), payer(3)]).unwrap();
        let start = Instant::now();
        let mut relays: Vec<_> = (0..HOPS)
            .map(|h| {
                RelayPayTable::create_durable(
                    &dirs[h].0,
                    contract(circuit.hop(h)),
                    [h as u8 + 100; 32],
                )
                .unwrap()
            })
            .collect();
        let mut outbox = Vec::new();
        for _ in 0..3 {
            let payment = circuit.on_cell_sent(CLASS).unwrap();
            for (h, table) in relays.iter_mut().enumerate() {
                table.admit_cell(&circuit.hop(h).session(), CLASS).unwrap();
                if let Some(env) = payment[h] {
                    outbox.push(env);
                }
            }
        }
        // Hop 1 confirmed. Hop 2 committed, then the reply was lost. Hop 3
        // never saw its request. All controllers lose their volatile state.
        let first = relays[0].acknowledge_envelope(&outbox[0]).unwrap();
        assert!(first.confirms(&outbox[0]) && !first.confirms(&outbox[1]));
        let lost = relays[1]
            .acknowledge_envelope(&outbox[1])
            .unwrap()
            .into_bytes();
        let setup = start.elapsed();
        drop(relays);
        drop(circuit);
        let start = Instant::now();
        for (h, dir) in dirs.iter().enumerate() {
            let i = h as u8 + 1;
            let key = [h as u8 + 100; 32];
            let c = contract(&payer(i));
            let (mut sender, last) =
                HopPayer::recover_sent(c.session, c.terms, c.allowance, [i + 40; 32], 3).unwrap();
            let last = last.unwrap();
            assert_eq!(last, outbox[h]);
            let mut table = RelayPayTable::reopen_durable(&dir.0, c, key).unwrap();
            let ack = table.acknowledge_envelope(&last).unwrap();
            assert!(ack.confirms(&last));
            if h == 1 {
                assert_eq!(ack.into_bytes(), lost);
            }
            assert!(table.acknowledge_envelope(&outbox[(h + 1) % HOPS]).is_err());
            let mut altered = last;
            altered[139] ^= 1;
            assert!(table.acknowledge_envelope(&altered).is_err());
            assert_eq!(table.gate(&c.session).unwrap().unpaid_cells(), 1);
            let next = sender.on_cell_sent(CLASS).unwrap().unwrap();
            table.admit_cell(&c.session, CLASS).unwrap();
            assert_eq!(table.apply_envelope(&next), Ok(1));
            assert!(table.acknowledge_envelope(&last).is_err());
            let voucher = table.try_close_session(&c.session).unwrap().unwrap();
            let mut table = RelayPayTable::reopen_durable(&dir.0, c, key).unwrap();
            assert!(table.acknowledge_envelope(&next).unwrap().confirms(&next));
            assert_eq!(
                table.admit_cell(&c.session, CLASS),
                Err(RelayPayError::SessionClosed)
            );
            assert_eq!(table.gate(&c.session).unwrap().accrued_payout(), Ok(14));
            assert_eq!(table.close_session(&c.session), Some(voucher));
            voucher
                .verify_against_root(&c.allowance.chain_id, &c.allowance.pay_root, 12)
                .unwrap();
        }
        eprintln!(
            "3 hops, {SIZE} bytes per meter, setup and cut {setup:?}, reconcile and close {:?}",
            start.elapsed()
        );
    }

    #[test]
    fn lost_window_stale_writer_and_failed_publication() {
        let dir = Temp::new();
        let c = contract(&payer(1));
        let mut relay = RelayPayTable::create_durable(&dir.0, c, KEY).unwrap();
        let mut stale = relay.clone();
        for _ in 0..3 {
            relay.admit_cell(&c.session, CLASS).unwrap();
        }
        assert_eq!(
            stale.admit_cell(&c.session, CLASS),
            Err(RelayPayError::Checkpoint)
        );
        let mut relay = RelayPayTable::reopen_durable(&dir.0, c, KEY).unwrap();
        assert!(matches!(
            relay.admit_cell(&c.session, CLASS),
            Err(RelayPayError::UnpaidLagExceeded { .. })
        ));
        let env = |n| {
            HopPayer::recover_sent(c.session, c.terms, c.allowance, [41; 32], n)
                .unwrap()
                .1
                .unwrap()
        };
        assert!(matches!(
            relay.acknowledge_envelope(&env(4)),
            Err(RelayPayError::Tab(TabVoucherError::TickStepTooLarge))
        ));
        let image = dir.0.join("meter");
        let bytes = fs::read(&image).unwrap();
        let next = dir.0.join("next");
        fs::create_dir(&next).unwrap();
        assert!(matches!(
            relay.acknowledge_envelope(&env(2)),
            Err(RelayPayError::Checkpoint)
        ));
        assert_eq!(relay.gate(&c.session).unwrap().paid_cells(), 0);
        assert_eq!(fs::read(&image).unwrap(), bytes);
        fs::remove_dir(next).unwrap();
        let mut relay = RelayPayTable::reopen_durable(&dir.0, c, KEY).unwrap();
        assert!(relay.acknowledge_envelope(&env(2)).is_ok());
        assert_eq!(relay.admit_cell(&c.session, CLASS), Ok(2));
        assert!(RelayPayTable::create_durable(&dir.0, c, KEY).is_err());
        assert!(
            RelayPayTable::reopen_durable(&dir.0, HopContract { unit_price: 8, ..c }, KEY).is_err()
        );
        assert!(RelayPayTable::reopen_durable(&dir.0, contract(&payer(2)), KEY).is_err());
        assert!(RelayPayTable::reopen_durable(&dir.0, c, [0; 32]).is_err());
        let mut broken = fs::read(&image).unwrap();
        assert_eq!(broken.len(), SIZE);
        broken[8] ^= 1;
        fs::write(&image, broken).unwrap();
        assert!(RelayPayTable::reopen_durable(&dir.0, c, KEY).is_err());
    }

    #[test]
    fn fresh_process_recovers_lost_ack() {
        const DIR: &str = "DRG_RELAY_RECOVERY_TEST_DIR";
        let c = contract(&payer(1));
        if let Some(dir) = std::env::var_os(DIR) {
            let mut relay = RelayPayTable::create_durable(Path::new(&dir), c, KEY).unwrap();
            let mut sender = payer(1);
            for _ in 0..2 {
                relay.admit_cell(&c.session, CLASS).unwrap();
                if let Some(env) = sender.on_cell_sent(CLASS).unwrap() {
                    // Relay exits after publication, without sending the ACK.
                    let _ = relay.acknowledge_envelope(&env).unwrap();
                }
            }
            return;
        }

        let dir = Temp::new();
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "relay_pay::recovery::tests::fresh_process_recovers_lost_ack",
                "--test-threads=1",
            ])
            .env(DIR, &dir.0)
            .status()
            .unwrap();
        assert!(status.success());
        let start = Instant::now();
        let mut relay = RelayPayTable::reopen_durable(&dir.0, c, KEY).unwrap();
        let restored = start.elapsed();
        let (_, last) =
            HopPayer::recover_sent(c.session, c.terms, c.allowance, [41; 32], 2).unwrap();
        let last = last.unwrap();
        let image = dir.0.join("meter");
        let before = fs::read(&image).unwrap();
        let start = Instant::now();
        let ack = relay.acknowledge_envelope(&last).unwrap().into_bytes();
        let retry = start.elapsed();
        assert!(TickAck::from_bytes(ack).confirms(&last));
        assert_eq!(before, fs::read(&image).unwrap());
        assert_eq!(relay.gate(&c.session).unwrap().accrued_payout(), Ok(7));
        assert_eq!(
            relay.apply_envelope(&last),
            Err(RelayPayError::Tab(TabVoucherError::StaleOrReplayTick))
        );
        assert_eq!(relay.expire(|_| true).len(), 1);
        let mut closed = RelayPayTable::reopen_durable(&dir.0, c, KEY).unwrap();
        assert!(closed.expire(|_| true).is_empty());
        assert_eq!(
            closed.admit_cell(&c.session, CLASS),
            Err(RelayPayError::SessionClosed)
        );
        eprintln!(
            "reopen {restored:?}, exact retry {retry:?}, {} B ack",
            ack.len()
        );
    }

    #[test]
    fn blind_meter_does_not_reset_the_cell_window() {
        use crate::blind_stream::pay_table_meter;
        use std::sync::{Arc, Mutex};
        let dir = Temp::new();
        let c = contract(&payer(1));
        let bytes = CLASS.payload_bytes();
        {
            let table = RelayPayTable::create_durable(&dir.0, c, KEY).unwrap();
            let factory = pay_table_meter(Arc::new(Mutex::new(table)));
            assert!(factory(&payer(2).session()).is_none());
            let mut meter = factory(&c.session).unwrap();
            assert!(meter.admit(bytes - 1));
            assert!(meter.admit(2 * bytes + 1));
        }
        let table = RelayPayTable::reopen_durable(&dir.0, c, KEY).unwrap();
        let table = Arc::new(Mutex::new(table));
        let factory = pay_table_meter(table.clone());
        assert!(!factory(&c.session).unwrap().admit(bytes));
        let (_, last) =
            HopPayer::recover_sent(c.session, c.terms, c.allowance, [41; 32], 3).unwrap();
        let tick = last.unwrap();
        for _ in 0..2 {
            assert!(
                table
                    .lock()
                    .unwrap()
                    .acknowledge_envelope(&tick)
                    .unwrap()
                    .confirms(&tick)
            );
        }
        let mut meter = factory(&c.session).unwrap();
        assert!(meter.admit(2 * bytes));
        assert!(!meter.admit(bytes));
        let current = RelayPayTable::reopen_durable(&dir.0, c, KEY).unwrap();
        assert_eq!(current.gate(&c.session).unwrap().forwarded_cells(), 5);
    }

    #[test]
    fn resumed_circuits_keep_hop_identifiers_private() {
        let c = contract(&payer(1));
        let (advanced, _) =
            HopPayer::recover_sent(c.session, c.terms, c.allowance, [41; 32], 1).unwrap();
        assert_eq!(
            CircuitHopPayer::new([advanced, payer(2), payer(3)]).unwrap_err(),
            RelayPayError::CellCountMismatch
        );
        let first = |session, seed| {
            HopPayer::new(session, c.terms, [11; 32], [21; 32], [31; 32], 12, seed).unwrap()
        };
        assert_eq!(
            CircuitHopPayer::new([first([12; 32], [41; 32]), payer(2), payer(3)]).unwrap_err(),
            RelayPayError::SharedHopIdentifier("cross-field")
        );
        assert_eq!(
            CircuitHopPayer::new([first([1; 32], [42; 32]), payer(2), payer(3)]).unwrap_err(),
            RelayPayError::SharedHopIdentifier("pay_seed")
        );
        assert!(HopPayer::recover_sent(c.session, c.terms, c.allowance, [42; 32], 1).is_err());
    }
}
