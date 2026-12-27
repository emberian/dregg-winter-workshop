// SPDX-License-Identifier: AGPL-3.0-or-later
//! Optional collection at the HTTP node. Only /swap/keeper enters here. Strip
//! the opening before submitting the ordinary encrypted order. In a later
//! batch submit the same proof as the owner, without changing the clearing.
use super::{MempoolAction, NetworkManifest, Reply, RpcRequest, Server, StatusCode, admitted, aside, flow_self_settle_action, parse, refuse, set, swap_action};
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
}

pub(super) struct Collection {
    pool: PoolEnv,
    scope: [u8; 32],
    profile: dsig_binfield::BinZkProfile,
    dir: PathBuf,
    jobs: Mutex<BTreeMap<String, Arc<Job>>>,
}

impl Collection {
    pub(super) fn open(m: &NetworkManifest, wal: &Path) -> Result<Option<Arc<Self>>, String> {
        let Some(pool) = PoolEnv::of(m)?.filter(|p| !p.shielded.on_l1() && p.flow_key.is_some()) else { return Ok(None) };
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
        Ok(Some(Arc::new(Self { pool, scope, profile: m.bin_profile(), dir, jobs: Mutex::new(jobs) })))
    }

    // Save before forwarding, so an interrupted request can still be paid.
    // A repeated request must never replace a job which might be clearing.
    fn keep(&self, cm: &str, job: Job) -> Result<bool, String> {
        let mut jobs = self.jobs.lock().unwrap();
        if jobs.contains_key(cm) { return Ok(false); }
        if jobs.len() >= 4096 { return Err("collection queue full".into()); }
        let tmp = self.dir.join(format!("{cm}.new"));
        write_private(&tmp, &serde_json::to_vec(&job).map_err(|e| e.to_string())?)?;
        fs::rename(tmp, self.dir.join(format!("{cm}.order"))).map_err(|e| e.to_string())?;
        #[cfg(unix)]
        fs::File::open(&self.dir).and_then(|f| f.sync_all()).map_err(|e| e.to_string())?;
        jobs.insert(cm.to_owned(), Arc::new(job));
        Ok(true)
    }

    fn forget(&self, cm: &str) {
        let mut jobs = self.jobs.lock().unwrap();
        if fs::remove_file(self.dir.join(format!("{cm}.order"))).is_ok() {
            jobs.remove(cm);
        }
    }

    pub(super) async fn run(self: Arc<Self>, server: Arc<Server>) {
        let mut stop = server.stop.clone();
        loop {
            tokio::select! {
                () = set(&mut stop) => return,
                () = tokio::time::sleep(Duration::from_secs(2)) => {}
            }
            let jobs = self.jobs.lock().unwrap().clone();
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
                    if slot.is_some_and(|s| s > job.until) { self.forget(&cm); }
                    continue;
                };
                let collector = self.clone();
                let Ok(Ok(body)) = aside(move || flow_claim::settlement(&collector.pool, &collector.scope, &cap, &job.payout, &clear, collector.profile)).await else { continue };
                let Ok(bytes) = serde_json::to_vec(&body) else { continue };
                let r = server.act("/flow-settle", bytes, |b| parse(b).map(flow_self_settle_action)).await;
                if r.status().is_success() { self.forget(&cm); }
            }
        }
    }
}

impl Job {
    fn cap(&self) -> Result<KeeperFillCap, String> {
        KeeperFillCap::from_bytes(&hex::decode(&self.opening).map_err(|_| "invalid keeper opening")?).map_err(|_| "invalid keeper opening".into())
    }

    fn escrow(&self, pool: &PoolEnv) -> Result<String, String> {
        let cap = self.cap()?;
        let cm = hex::encode(flow_claim::escrow_of(pool, &cap));
        if cap.venue_id != shielded_amm::flow_venue(&pool.shielded) || cap.funded(&pool.ladder).is_err() || self.payout["commitment"] != cm {
            return Err("keeper opening does not match the order".into());
        }
        Ok(cm)
    }
}

impl Server {
    pub(super) async fn delegate_flow(&self, body: Vec<u8>) -> Result<Reply, Reply> {
        let bad = |e: String| refuse(StatusCode::BAD_REQUEST, &e);
        let collector = self.collection.clone().ok_or_else(|| bad("this node does not collect deferred payouts".into()))?;
        let mut order: Value = parse(&body).map_err(bad)?;
        let opening = order.as_object_mut().and_then(|o| o.remove("keeperCap")).and_then(|v| v.as_str().map(str::to_owned))
            .ok_or_else(|| bad("collection needs an explicit keeper opening".into()))?;
        if order.get("keeper_cap").is_some() { return Err(bad("duplicate keeper opening".into())); }
        let until = order["until"].as_str().and_then(|s| s.parse().ok()).ok_or_else(|| bad("missing expiry".into()))?;
        let job = Job { opening, payout: order["payout"].clone(), until };
        let cm = job.escrow(&collector.pool).map_err(bad)?;
        let stripped = serde_json::to_vec(&order).map_err(|e| bad(e.to_string()))?;
        let action = admitted(&stripped, |b| parse(b).map(swap_action)).map_err(bad)?;
        let MempoolAction::FlowCurveOrder { payout, spend_wire_hex, keeper_cap_hex: None, .. } = &action else {
            return Err(bad("expected a private order".into()));
        };
        if !payout.sized() || payout.sealed_hex.is_some() || spend_wire_hex.get(192..256) != Some(cm.as_str()) {
            return Err(bad("invalid escrow or payout record".into()));
        }
        let store = collector.clone();
        let id = cm.clone();
        let new = aside(move || store.keep(&id, job)).await?.map_err(|_| refuse(StatusCode::SERVICE_UNAVAILABLE,
            "could not register keeper collection. The order was not forwarded."))?;
        let result = self.act("/swap", stripped, |_| Ok(action)).await;
        // A lost reply can hide a successful admission. Retain the job on
        // transport failures and let the certified desk resolve it.
        if new && result.status() == StatusCode::BAD_REQUEST { collector.forget(&cm); }
        Ok(result)
    }
}
