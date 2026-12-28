// SPDX-License-Identifier: AGPL-3.0-or-later
//! Optional collection at the HTTP node. Only /swap/keeper enters here. Strip
//! the opening before submitting the ordinary encrypted order. In a later
//! batch submit the same proof as the owner, without changing the clearing.
use super::{MempoolAction, NetworkManifest, Reply, RpcRequest, Server, StatusCode, aside, flow_self_settle_action, parse, refuse, set, swap_action, WsEvent};
use crate::{book::PoolEnv, config::write_private, flow_claim};
use panzk_zkvm::solana_squared::{flow_keeper::KeeperFillCap, shielded_amm};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{collections::BTreeMap, fs, path::{Path, PathBuf}, sync::{Arc, Mutex}, time::Duration};

#[derive(Serialize, Deserialize)]
struct Job {
    opening: String,
    payout: Value,
    until: u64,
    #[serde(default)]
    receipt: Option<[u8; 32]>,
}

pub(super) struct Collection {
    pool: Arc<PoolEnv>,
    scope: [u8; 32],
    profile: dsig_binfield::BinZkProfile,
    pending: Pending,
}

struct Pending {
    dir: PathBuf,
    jobs: Mutex<BTreeMap<String, Arc<Job>>>,
}

impl Collection {
    pub(super) fn open(m: &NetworkManifest, pool: Arc<PoolEnv>, wal: &Path) -> Result<Option<Arc<Self>>, String> {
        if pool.shielded.on_l1() || pool.flow_key.is_none() { return Ok(None); }
        let scope = shielded_amm::scope(&m.step_chain()?.instance(), &pool.notes);
        let dir = wal.join("flow-collection").join(hex::encode(scope));
        let mut jobs = BTreeMap::new();
        if dir.exists() {
            for entry in fs::read_dir(&dir).map_err(|e| e.to_string())? {
                let path = entry.map_err(|e| e.to_string())?.path();
                if path.extension().is_none_or(|x| x != "order") { continue; }
                let loaded = fs::read(&path).ok().and_then(|b| serde_json::from_slice::<Job>(&b).ok())
                    .and_then(|j| Some((j.escrow(&pool).ok()?, Arc::new(j))));
                if let Some((cm, job)) = loaded {
                    jobs.insert(cm, job);
                } else {
                    eprintln!("cannot read a deferred collection job at {}", path.display());
                }
            }
        }
        Ok(Some(Arc::new(Self { pool, scope, profile: m.bin_profile(), pending: Pending { dir, jobs: Mutex::new(jobs) } })))
    }

}

impl Pending {
    // Save before forwarding, so an interrupted request can still be paid.
    // A repeated request must never replace a job which might be clearing.
    fn keep(&self, cm: &str, job: Job) -> Result<bool, String> {
        let mut jobs = self.jobs.lock().unwrap();
        if let Some(old) = jobs.get(cm) {
            if old.opening != job.opening || old.payout != job.payout || old.until != job.until
                || old.receipt.is_some() && old.receipt != job.receipt {
                return Err("a different order already has this escrow".into());
            }
            return Ok(false);
        }
        if jobs.len() >= 4096 { return Err("collection queue full".into()); }
        let tmp = self.dir.join(format!("{cm}.new"));
        write_private(&tmp, &serde_json::to_vec(&job).map_err(|e| e.to_string())?)?;
        fs::rename(tmp, self.dir.join(format!("{cm}.order"))).map_err(|e| e.to_string())?;
        #[cfg(unix)]
        fs::File::open(&self.dir).and_then(|f| f.sync_all()).map_err(|e| e.to_string())?;
        jobs.insert(cm.to_owned(), Arc::new(job));
        Ok(true)
    }

    fn finish_submission(&self, cm: &str, receipt: [u8; 32], result: &Reply) {
        if super::swap::definite_refusal(result, receipt) { self.forget(cm, Some(receipt)); }
    }

    fn forget(&self, cm: &str, receipt: Option<[u8; 32]>) {
        let mut jobs = self.jobs.lock().unwrap();
        if !jobs.get(cm).is_some_and(|job| job.receipt == receipt) { return; }
        if fs::remove_file(self.dir.join(format!("{cm}.order"))).is_ok() {
            jobs.remove(cm);
        }
    }

}

impl Collection {
    pub(super) async fn run(self: Arc<Self>, server: Arc<Server>) {
        let (mut stop, mut told) = (server.stop.clone(), server.ws.subscribe());
        loop {
            // An order clears in a batch, so a batch is when to look: its owner waits for the payout. The pause is for what was missed or refused.
            tokio::select! {
                () = set(&mut stop) => return,
                () = batch(&mut told) => {}
                () = tokio::time::sleep(Duration::from_secs(2)) => {}
            }
            let jobs = self.pending.jobs.lock().unwrap().clone();
            if jobs.is_empty() { continue; }
            let Ok(state) = server.asks(RpcRequest::GetDeskStateSince { leaves: usize::MAX, spent: usize::MAX, records: usize::MAX }).await else { continue };
            let slot = state["slot"].as_str().and_then(|s| s.parse::<u64>().ok());
            for (cm, job) in jobs {
                if *stop.borrow() { return; }
                let Ok(cap) = job.cap() else { continue };
                let escrow = flow_claim::escrow_of(&self.pool, &cap);
                let Some(clear) = flow_claim::cleared_at(&state, &escrow) else {
                    // Expiry is only for orders which did not clear. A pending
                    // payout remains collectible even after a long outage.
                    if slot.is_some_and(|s| s > job.until) { self.pending.forget(&cm, job.receipt); }
                    continue;
                };
                let receipt = job.receipt;
                let collector = self.clone();
                let Ok(Ok(body)) = aside(move || flow_claim::settlement(&collector.pool, &collector.scope, &cap, &job.payout, &clear, collector.profile)).await else { continue };
                let Ok(bytes) = serde_json::to_vec(&body) else { continue };
                let r = server.act("/flow-settle", bytes, flow_self_settle_action).await;
                if r.status().is_success() { self.pending.forget(&cm, receipt); }
            }
        }
    }
}

/// Until this node has another certified batch, or has said more than was heard here.
async fn batch(told: &mut tokio::sync::broadcast::Receiver<WsEvent>) {
    use tokio::sync::broadcast::error::RecvError;
    loop {
        match told.recv().await {
            Ok(WsEvent::BatchCertified { .. }) | Err(RecvError::Lagged(_)) => return,
            Ok(_) => {}
            // Nobody says anything any more.
            Err(RecvError::Closed) => std::future::pending::<()>().await,
        }
    }
}

/// Check even a replayed packet before consulting the public answer.
pub(super) fn checked_escrow(pool: &PoolEnv, opening: &str) -> Option<[u8; 32]> {
    if opening.len() != 2 * KeeperFillCap::WIRE_BYTES { return None; }
    let cap = KeeperFillCap::from_bytes(&hex::decode(opening).ok()?).ok()?;
    if cap.venue_id != shielded_amm::flow_venue(&pool.shielded) || cap.funded(&pool.ladder).is_err() { return None; }
    Some(flow_claim::escrow_of(pool, &cap))
}

impl Job {
    fn cap(&self) -> Result<KeeperFillCap, String> {
        KeeperFillCap::from_bytes(&hex::decode(&self.opening).map_err(|_| "invalid keeper opening")?).map_err(|_| "invalid keeper opening".into())
    }

    fn escrow(&self, pool: &PoolEnv) -> Result<String, String> {
        let cm = hex::encode(checked_escrow(pool, &self.opening).ok_or("invalid keeper opening")?);
        if self.payout["commitment"] != cm {
            return Err("keeper opening does not match the order".into());
        }
        Ok(cm)
    }
}

impl Server {
    pub(super) async fn delegate_flow(&self, body: Vec<u8>) -> Result<Reply, Reply> {
        let bad = |e: String| refuse(StatusCode::BAD_REQUEST, &e);
        let collector = self.collection.clone().ok_or_else(|| bad("this node does not collect deferred payouts".into()))?;
        let receipt = super::swap::keeper_id(&self.vault, &body);
        // Reject duplicate fields before a JSON object could collapse them.
        let _: super::FlowSwapRequest = parse(&body).map_err(|_| bad("invalid keeper request".into()))?;
        let mut order: Value = parse(&body).map_err(bad)?;
        let opening = order.as_object_mut().and_then(|o| o.remove("keeperCap")).and_then(|v| v.as_str().map(str::to_owned))
            .ok_or_else(|| bad("collection needs an explicit keeper opening".into()))?;
        if order.get("keeper_cap").is_some() { return Err(bad("duplicate keeper opening".into())); }
        let until = order["until"].as_str().and_then(|s| s.parse().ok()).ok_or_else(|| bad("missing expiry".into()))?;
        let job = Job { opening, payout: order["payout"].clone(), until, receipt: Some(receipt) };
        let cm = job.escrow(&collector.pool).map_err(bad)?;
        let stripped = serde_json::to_vec(&order).map_err(|e| bad(e.to_string()))?;
        let action = parse(&stripped).map(swap_action).map_err(bad)?;
        let MempoolAction::FlowCurveOrder { payout, spend_wire_hex, keeper_cap_hex: None, .. } = &action else {
            return Err(bad("expected a private order".into()));
        };
        if !payout.sized() || payout.sealed_hex.is_some() || spend_wire_hex.get(192..256) != Some(cm.as_str()) {
            return Err(bad("invalid escrow or payout record".into()));
        }
        let store = collector.clone();
        let id = cm.clone();
        let new = aside(move || store.pending.keep(&id, job)).await?.map_err(|_| refuse(StatusCode::SERVICE_UNAVAILABLE,
            "could not register keeper collection. The order was not forwarded."))?;
        // Only the registering call may submit the stripped packet. If
        // it is still in flight, a duplicate cannot race a refusal against
        // a second delivery or remove a job that may yet be needed.
        if !new { return Ok(self.follow_swap(receipt).await); }
        let result = self.swap(stripped, action, Some(receipt)).await;
        collector.pending.finish_submission(&cm, receipt, &result);
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::net::{CoreCmd, swap::Desk};

    /// A batch wakes the collector at once, and so does having missed some; nothing else that the node says does.
    #[tokio::test]
    async fn a_batch_wakes_the_collector() {
        async fn wakes(told: &mut tokio::sync::broadcast::Receiver<WsEvent>) -> bool {
            tokio::time::timeout(Duration::from_millis(100), batch(told)).await.is_ok()
        }
        let (tx, mut told) = tokio::sync::broadcast::channel(2);
        let certified = |seq| WsEvent::BatchCertified { seq, post_state_hex: String::new(), zoda_hex: String::new() };
        let _ = tx.send(WsEvent::WatchtowerAlert { kind: "a".into(), detail: "b".into() });
        assert!(!wakes(&mut told).await);
        let _ = tx.send(certified(7));
        assert!(wakes(&mut told).await && !wakes(&mut told).await);
        for n in 0..5 {
            let _ = tx.send(certified(n));
        }
        assert!(wakes(&mut told).await, "it was behind");
        drop(tx);
        while wakes(&mut told).await {}
    }

    #[tokio::test]
    async fn swap_local_queue_refusal_allows_one_later_delivery_of_the_same_keeper_order() {
        let dir = tempfile::tempdir().unwrap();
        let pending = Pending { dir: dir.path().into(), jobs: Mutex::default() };
        let (id, public) = ([3; 32], [4; 32]);
        let cm = "ab".repeat(32);
        let path = dir.path().join(format!("{cm}.order"));
        let job = || Job { opening: "fixture".into(), payout: serde_json::json!({}), until: 12, receipt: Some(id) };
        let body = serde_json::json!({"until":"12","spend":"00".repeat(96) + &cm,"flowCiphertext":"aa","flowAdmit":"bb",
            "payout":{"commitment":cm,"leafIndex":"0","body":"01","ciphertext":"02"}}).to_string();
        let action = || swap_action(parse(body.as_bytes()).unwrap());
        let desk = Desk::default();
        let (tx, mut rx) = tokio::sync::mpsc::channel(1);
        tx.try_send(CoreCmd::Stop).ok().unwrap();
        assert!(pending.keep(&cm, job()).unwrap());
        assert!(path.exists());
        let r = desk.arrive(&tx, id, public, body.len(), action()).await;
        assert_eq!(r.status(), 429);
        pending.finish_submission(&cm, id, &r);
        assert!(!path.exists());
        assert!(matches!(rx.try_recv(), Ok(CoreCmd::Stop)));
        assert!(pending.keep(&cm, job()).unwrap());
        let r = desk.arrive(&tx, id, public, body.len(), action()).await;
        assert_eq!(r.status(), 202);
        pending.finish_submission(&cm, id, &r);
        assert!(matches!(rx.try_recv(), Ok(CoreCmd::Rpc { req: RpcRequest::SubmitAction { .. }, .. })));
        for code in [StatusCode::BAD_REQUEST, StatusCode::TOO_MANY_REQUESTS] {
            pending.finish_submission(&cm, id, &refuse(code, "upstream refusal"));
            assert!(path.exists());
            assert!(!pending.keep(&cm, job()).unwrap(), "duplicate must only follow the existing order");
        }
        assert!(rx.try_recv().is_err());
    }
}
