//! Buyer-owned restart data. Protect the latest head separately from the
//! two alternating checkpoint files and the worker's private journal.
use super::{
    close, codec, escrow, policy_digest, LiveLease, PurchaseRequest, ReservationRequest, Result,
    quote,
};
use dreggference_node::paid_service::checkpoint::CheckpointStore;
use dreggference_sdk::{
    dreggfi_router::{ledger::MAX_LEDGER_BYTES, ChainShieldedPool},
    provider_market::Acceptance,
};
use dreggference_wire::receipt::sha256;
use serde::{Deserialize, Serialize};
use std::{
    fs::File,
    io::{Read, Write},
    path::{Path, PathBuf},
};
type Word = [u8; 32];
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Order {
    pub mandate_pin: Word,
    pub prompt: Vec<u32>,
    pub temperature: u32,
    pub steps: u32,
    pub budget: u64,
    pub recovered: u64,
    pub socket: PathBuf,
    pub reservation: Vec<u8>,
    pub acceptance: Vec<u8>,
    pub funded_pin: Word,
}
pub(super) struct Records {
    store: CheckpointStore,
    head: PathBuf,
    order: Word,
    // None is valid only before the protected head is published for the first time.
    expected: Option<Word>,
    uncertain: bool,
}
pub(super) enum Progress {
    Approved(dreggference_node::paid_service::FundingSummary),
    Active(Vec<u8>, Word),
}
pub(super) struct Reopened {
    pub admission: super::mandate::Admission,
    pub request: PurchaseRequest,
    pub reservation: ReservationRequest,
    pub acceptance: Acceptance,
    pub socket: PathBuf,
    pub lease: LiveLease,
    pub recovered: u64,
    pub records: Records,
    pub progress: Progress,
}
fn read(p: &Path, limit: usize) -> Result<Vec<u8>> {
    let mut data = Vec::new();
    File::open(p)?
        .take(limit as u64 + 1)
        .read_to_end(&mut data)?;
    if data.len() > limit {
        return Err("oversized purchase record".into());
    }
    Ok(data)
}
pub(super) fn head(dir: &Path) -> PathBuf {
    std::env::var_os("DREGG_BUYER_HEAD")
        .map(PathBuf::from)
        .unwrap_or_else(|| dir.with_extension("head"))
}
impl Records {
    pub fn new(dir: &Path, order: Order, scope: Word, leaf: Word, nonce: Word) -> Result<Self> {
        let bytes = serde_json::to_vec(&order)?;
        close::retain(dir, "order.json", &bytes)?;
        let store = CheckpointStore::create(&dir.join("checkpoints"), scope, leaf)?;
        let mut records = Self {
            store,
            head: head(dir),
            order: sha256(&[&bytes]),
            expected: None,
            uncertain: false,
        };
        records.save(b"APPROVED".to_vec(), nonce)?;
        Ok(records)
    }
    pub fn save(&mut self, bytes: Vec<u8>, inner: Word) -> std::result::Result<(), String> {
        self.save_with(bytes, inner, publish_head)
    }

    fn save_with(
        &mut self,
        bytes: Vec<u8>,
        inner: Word,
        publish: impl FnOnce(&Path, Option<Word>, Word) -> Result<()>,
    ) -> std::result::Result<(), String> {
        if self.uncertain {
            return Err("reopen buyer after uncertain head publication".into());
        }
        check_head(&self.head, self.expected).map_err(|e| e.to_string())?;
        let pin = self
            .store
            .save(&self.order, &[inner.as_slice(), &bytes].concat())?;
        // Store::save has selected the new slot. A second save would now
        // target the slot still named by the previous protected head.
        self.uncertain = true;
        publish(&self.head, self.expected, pin).map_err(|e| e.to_string())?;
        self.expected = Some(pin);
        self.uncertain = false;
        Ok(())
    }
}

// One trusted writer per head. Check before slot mutation and immediately
// before publication to detect an intervening replacement or disappearance.
fn check_head(path: &Path, expected: Option<Word>) -> Result<()> {
    match expected {
        None => match path.symlink_metadata() {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(e.into()),
            Ok(_) => Err("buyer head already exists".into()),
        },
        Some(pin) => {
            if !path.symlink_metadata()?.is_file() || read(path, 32)? != pin {
                return Err("buyer head changed beneath writer".into());
            }
            Ok(())
        }
    }
}

fn publish_head(path: &Path, expected: Option<Word>, pin: Word) -> Result<()> {
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut tmp = tempfile::NamedTempFile::new_in(parent)?;
    tmp.write_all(&pin)?;
    tmp.as_file().sync_all()?;
    if expected.is_none() {
        tmp.persist_noclobber(path)?;
    } else {
        check_head(path, expected)?;
        tmp.persist(path)?;
    }
    File::open(parent)?.sync_all()?;
    Ok(())
}

pub(super) fn reopen(dir: &Path, read_only: bool) -> Result<Reopened> {
    open(dir, read_only, false)
}
fn open(dir: &Path, read_only: bool, reserve_only: bool) -> Result<Reopened> {
    if !read_only
        && (dir.join("exit/claim.bin").try_exists()?
            || dir.join("timeout-claim.bin").try_exists()?)
    {
        return Err("order already closing".into());
    }
    let bytes = read(&dir.join("order.json"), 256 << 10)?;
    let order: Order = serde_json::from_slice(&bytes)?;
    let reservation = ReservationRequest::from_bytes(&order.reservation)?;
    let terms = reservation.terms;
    let scope = reservation.plan.request.scope;
    let pin = read(&head(dir), 32)?
        .try_into()
        .map_err(|_| "invalid buyer pin")?;
    let (store, c) =
        CheckpointStore::resume(&dir.join("checkpoints"), scope, reservation.leaf, pin)?;
    let digest = sha256(&[&bytes]);
    if c.frontier != digest
        || reservation.plan.request.policy != policy_digest()
        || terms.payer_refund_owner_root != escrow::buyer_root()?
    {
        return Err("changed order or wallet".into());
    }
    let chain = super::pool5::deployment().is_some();
    // On a Pool5 network the buyer never holds the operator's wallet.
    if !chain {
        escrow::worker_descriptor(terms.payee_owner_root)?;
    }
    if read(&dir.join("operator.pin"), 32)? != reservation.operator {
        return Err("operator changed".into());
    }
    let acceptance: Acceptance = order
        .acceptance
        .try_into()
        .map_err(|_| "invalid retained acceptance")?;
    // A reopened order rechecks its acceptance from the reservation's own
    // bytes. Its activation window may have closed long ago.
    reservation.plan.verify_reservations(
        &[reservation.reservation()],
        &[acceptance],
        super::net()
            .schedule
            .accepted_at(reservation.offer.offer.ready_at),
    )?;
    let (inner, body) = c
        .controller
        .split_at_checked(32)
        .ok_or("short controller record")?;
    let request = PurchaseRequest {
        prompt: order.prompt,
        temperature_q16: order.temperature,
        steps: order.steps,
        max_ticks: terms.max_ticks.try_into()?,
        unit_price: terms.unit_price,
        budget: order.budget,
        expiry_slot: terms.expiry_slot,
        scope,
        asset: quote(),
        worker: terms.payee_owner_root,
        buyer: terms.payer_refund_owner_root,
    };
    let amount = request.reservation()?;
    let admission = super::mandate::reopen(
        dir,
        &request,
        &reservation,
        &order.socket,
        &acceptance,
        order.recovered,
        order.mandate_pin,
        order.funded_pin,
        if body == b"APPROVED" {
            Some(inner.try_into()?)
        } else {
            None
        },
    )?;
    let progress = if body == b"APPROVED" {
        Progress::Approved(dreggference_node::paid_service::FundingSummary {
            scope,
            asset: quote(),
            terms,
            amount,
            model: super::registration()?.commitment,
            nonce: inner.try_into()?,
        })
    } else {
        Progress::Active(body.to_vec(), inner.try_into()?)
    };
    if read_only && !reserve_only && !matches!(progress, Progress::Active(..)) {
        return Err("no completed controller record".into());
    }
    let lease = if chain {
        if order.funded_pin != reservation.leaf {
            return Err("funded order changed".into());
        }
        super::pool5::reopen(dir, &reservation, read_only)?
    } else {
        let pool = ChainShieldedPool::reopen_ledger(
            &read(&dir.join("funded.bin"), MAX_LEDGER_BYTES)?,
            order.funded_pin,
        )?;
        let (o, t) = codec::read_opening(dir, terms.max_ticks, terms.unit_price, terms.expiry_slot)?;
        if escrow::verify_reserve_source(&pool, o.index, &terms)? != order.recovered {
            return Err("buyer reserve amount differs from spent auction quote".into());
        }
        if t != terms || pool.current_root() != o.root {
            return Err("funded order changed".into());
        }
        if read_only {
            let market = super::shared_market()?.ok_or("missing ordered history")?;
            if !market.contains(order.funded_pin)? {
                return Err("order outside accepted history".into());
            }
        } else {
            super::check_head(
                order.funded_pin,
                &pool,
                o.index.into(),
                terms,
                o.secret,
                o.salt,
            )?;
        }
        // A live order is observed at the network slot and refused once its
        // channel has expired. Reading the retained history of a closed order
        // observes the funded snapshot at the last slot of the channel's life.
        let now = super::net().fresh()?;
        let observed = if read_only {
            now.min(terms.expiry_slot.saturating_sub(1))
        } else {
            now
        };
        let lease = LiveLease::admit_local(
            &pool,
            scope,
            quote(),
            o.index.into(),
            terms,
            o.secret,
            o.salt,
            observed,
        )?;
        let funding = dir.join("funded.pin");
        if !read_only && !funding.try_exists()? && matches!(progress, Progress::Approved(_)) {
            close::retain(dir, "funded.pin", &order.funded_pin)?;
        }
        if read(&funding, 32)? != order.funded_pin {
            return Err("funding pin changed".into());
        }
        lease
    };
    Ok(Reopened {
        admission,
        request,
        reservation,
        acceptance,
        socket: order.socket,
        lease,
        recovered: order.recovered,
        records: Records {
            store,
            head: head(dir),
            order: digest,
            expected: Some(pin),
            uncertain: false,
        },
        progress,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stale_writer_and_failed_head_publish_preserve_last_recoverable_slot() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("checkpoints");
        let head = dir.path().join("protected");
        let mut writer = Records {
            store: CheckpointStore::create(&path, [1; 32], [2; 32])?,
            head: head.clone(),
            order: [3; 32],
            expected: None,
            uncertain: false,
        };
        writer.save(vec![4; 128], [5; 32])?;
        let pin: Word = read(&head, 32)?.try_into().unwrap();
        std::fs::write(&head, [8; 32])?;
        assert!(writer.save(vec![6; 128], [7; 32]).is_err());
        assert_eq!(read(&head, 32)?, [8; 32]);
        assert!(!dir.path().join("checkpoints.previous").exists());
        std::fs::write(&head, pin)?;
        let failure = writer.save_with(vec![6; 128], [7; 32], |_, _, _| {
            Err("lost head storage".into())
        });
        assert_eq!(failure.unwrap_err(), "lost head storage");
        assert!(writer.save(vec![9; 128], [10; 32]).is_err());
        drop(writer);
        let (_, restored) = CheckpointStore::resume(&path, [1; 32], [2; 32], pin)?;
        assert_eq!(
            restored.controller,
            [[5; 32].as_slice(), &[4; 128]].concat()
        );
        Ok(())
    }
}

/// Reopen only an approved, still-live reservation. The normal recovery
/// path authenticates the buyer record and opens the ordered market under
/// its writer lock before restoring a missing acknowledgement. Never call
/// the auction, reserve another seat or issue a service tick here.
pub(super) fn recover_reserve(dir: &Path) -> Result<()> {
    let _lock = close::lock(dir)?;
    let buyer = open(dir, false, true)?;
    if !matches!(buyer.progress, Progress::Approved(_)) {
        return Err("order already active, use resume-buy".into());
    }
    println!("{}", bs58::encode(read(&dir.join("funded.pin"), 32)?).into_string());
    Ok(())
}

/// An inspection can read a funded reservation before the first inference,
/// and cannot issue a lease, settle a tick or repair a missing checkpoint.
pub(super) fn check_reserve(dir: &Path) -> Result<()> {
    let buyer = open(dir, true, true)?;
    let host = &buyer.admission.home;
    let amount = buyer.request.reservation()?;
    let report = serde_json::json!({
        "operation":"funded_reservation",
        "tier":format!("{:?}",super::tier()),
        "recovered":buyer.recovered,
        "ceiling":buyer.request.budget.min(super::workshop::EXPECTED_PROCEEDS),
        "reserved":amount,
        "change":buyer.recovered.checked_sub(amount).ok_or("invalid buyer change")?,
        "capacity":buyer.request.max_ticks,
        "price":buyer.request.unit_price,
        "book_sha256":bs58::encode(super::mandate::book_id()?).into_string(),
        "bushel_head":bs58::encode(host.bushel.log_head()).into_string(),
        "anchor_head":bs58::encode(host.latch.head()).into_string(),
        "authority":bs58::encode(buyer.admission.constraint).into_string(),
        "evidence":bs58::encode(buyer.admission.pin).into_string(),
    });
    println!("{report}");
    Ok(())
}
