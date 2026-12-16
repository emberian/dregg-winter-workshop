//! Buyer-owned restart data. Protect the latest head separately from the
//! two alternating checkpoint files and the worker's private journal.
use super::{
    close, codec, escrow, policy_digest, LiveLease, PurchaseRequest, ReservationRequest, Result,
    QUOTE,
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
    initial: bool,
}
pub(super) enum Progress {
    Approved(dreggference_node::paid_service::FundingSummary),
    Active(Vec<u8>, Word),
}
pub(super) struct Reopened {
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
            initial: true,
        };
        records.save(b"APPROVED".to_vec(), nonce)?;
        Ok(records)
    }
    pub fn save(&mut self, bytes: Vec<u8>, inner: Word) -> std::result::Result<(), String> {
        let pin = self
            .store
            .save(&self.order, &[inner.as_slice(), &bytes].concat())?;
        let mut publish = || -> std::io::Result<()> {
            let parent = self
                .head
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or(Path::new("."));
            let mut tmp = tempfile::NamedTempFile::new_in(parent)?;
            tmp.write_all(&pin)?;
            tmp.as_file().sync_all()?;
            if self.initial {
                tmp.persist_noclobber(&self.head)?;
                self.initial = false;
            } else {
                tmp.persist(&self.head)?;
            }
            File::open(parent)?.sync_all()
        };
        publish().map_err(|e| e.to_string())
    }
}

pub(super) fn reopen(dir: &Path, read_only: bool) -> Result<Reopened> {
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
    super::access::check(dir, reservation.plan.request.id)?;
    escrow::worker_descriptor(terms.payee_owner_root)?;
    if read(&dir.join("operator.pin"), 32)? != reservation.operator {
        return Err("operator changed".into());
    }
    let acceptance: Acceptance = order
        .acceptance
        .try_into()
        .map_err(|_| "invalid retained acceptance")?;
    reservation
        .plan
        .verify_reservations(&[reservation.reservation()], &[acceptance], 20)?;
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
        asset: QUOTE,
        worker: terms.payee_owner_root,
        buyer: terms.payer_refund_owner_root,
    };
    let amount = request.reservation()?;
    let progress = if body == b"APPROVED" {
        Progress::Approved(dreggference_node::paid_service::FundingSummary {
            scope,
            asset: QUOTE,
            terms,
            amount,
            model: dreggference_node::paid_service::REGISTERED,
            nonce: inner.try_into()?,
        })
    } else {
        Progress::Active(body.to_vec(), inner.try_into()?)
    };
    let pool = ChainShieldedPool::reopen_ledger(
        &read(&dir.join("funded.bin"), MAX_LEDGER_BYTES)?,
        order.funded_pin,
    )?;
    let (o, t) = codec::read_opening(dir, terms.max_ticks, terms.unit_price, terms.expiry_slot)?;
    if t != terms || pool.current_root() != o.root {
        return Err("funded order changed".into());
    }
    if read_only {
        let market = super::shared_market()?.ok_or("missing ordered history")?;
        if !market.contains(order.funded_pin)? {
            return Err("order outside accepted history".into());
        }
        if !matches!(progress, Progress::Active(..)) {
            return Err("no completed controller record".into());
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
    let lease = LiveLease::admit_local(
        &pool,
        scope,
        QUOTE,
        o.index.into(),
        terms,
        o.secret,
        o.salt,
        20,
    )?;
    let funding = dir.join("funded.pin");
    if !funding.try_exists()? && matches!(progress, Progress::Approved(_)) {
        close::retain(dir, "funded.pin", &order.funded_pin)?;
    }
    if read(&funding, 32)? != order.funded_pin {
        return Err("funding pin changed".into());
    }
    Ok(Reopened {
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
            initial: false,
        },
        progress,
    })
}
