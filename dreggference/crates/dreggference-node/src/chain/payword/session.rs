//! In-memory cache scoped to the immutable job, signer and RPC endpoint
//! borrowed by a single Job::run. Status and account snapshots are always fresh.
use super::*;

struct RecentUpload {
    hash: Hash,
    last_valid: u64,
    first_slot: u64,
    offset: u32,
}

#[derive(Default)]
pub(super) struct Session {
    identity: Option<(Address, [u8; 32])>,
    packets: Option<Vec<Vec<Instruction>>>,
    recent: Option<RecentUpload>,
    layout_tail: Option<(u8, usize)>,
    waiting: Option<String>,
    elapsed_ms: u64,
    lead_ms: u64,
    misses: u8,
}

impl Session {
    pub(super) fn bind(
        &mut self,
        job: &Job,
        rpc: &mut RpcChainClient,
        payer: &dyn Signer,
    ) -> Result<(Address, [u8; 32]), ChainError> {
        if let Some(identity) = self.identity {
            return Ok(identity);
        }
        Self::verify_cluster(job, rpc)?;
        let writer = payer
            .try_pubkey()
            .map_err(|e| ChainError::Signing(e.to_string()))?;
        let salt = Self::salt(job, writer)?;
        self.identity = Some((writer, salt));
        Ok((writer, salt))
    }

    pub(super) fn verify_cluster(job: &Job, rpc: &mut RpcChainClient) -> Result<(), ChainError> {
        let r = job.route;
        let genesis = rpc.verify_not_mainnet()?;
        let genesis: [u8; 32] = bs58::decode(genesis)
            .into_vec()
            .map_err(|_| bad("genesis"))?
            .try_into()
            .map_err(|_| bad("genesis length"))?;
        if pool5_scope(&r.program, &genesis, &r.pool_id) != job.scope {
            return Err(bad("wrong cluster or pool"));
        }
        Ok(())
    }

    pub(super) fn salt(job: &Job, writer: Address) -> Result<[u8; 32], ChainError> {
        let mut digest = blake3::Hasher::new_derive_key("dreggference PayWord job v1");
        digest.update(writer.as_ref());
        digest.update(&serde_json::to_vec(&job.route).map_err(|_| bad("route encode"))?);
        digest.update(&job.scope);
        digest.update(&[job.tier]);
        digest.update(&(job.args.len() as u64).to_le_bytes());
        digest.update(&job.args);
        digest.update(&job.proof);
        if let Some(ledger) = &job.ledger {
            let mut arm = ledger.clone();
            // The approval may be signed after staging starts; the stage stays.
            arm.approval.clear();
            digest.update(&serde_json::to_vec(&arm).map_err(|_| bad("ledger encode"))?);
        }
        Ok(*digest.finalize().as_bytes())
    }

    pub(super) fn plan(
        &mut self,
        build: impl FnOnce() -> Result<Vec<Vec<Instruction>>, ChainError>,
    ) -> Result<&[Vec<Instruction>], ChainError> {
        if self.packets.is_none() {
            self.packets = Some(build()?);
        }
        Ok(self.packets.as_deref().unwrap())
    }

    /// New D12 Everyday80 stages use the small shared head. A restart
    /// follows the existing account layout, including direct or roomy stages.
    /// Other tiers retain their direct full-upload schedule.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn packet(
        &mut self,
        job: &Job,
        writer: Address,
        salt: [u8; 32],
        stage: Address,
        root: [u8; 32],
        data: Option<&[u8]>,
        consumer: Instruction,
    ) -> Result<(Kind, Vec<Instruction>), ChainError> {
        use dreggference_sdk::pool_tab::compact::CompactPlan;
        let verifier = Address::from(job.route.verifier);
        let vk = Address::from(job.route.vk);
        let everyday = job.tier == SolanaSecurityTier::Everyday80.tag();
        let layout = match data {
            Some(h) => h[STAGE_LAYOUT],
            None if everyday && job.proof.len() > STAGE_COMPACT_HEAD => COMPACT_SHARED,
            None => 0,
        };
        let tail = match self.layout_tail {
            Some((pinned, tail)) if pinned == layout => tail,
            Some(_) => return Err(bad("stage layout changed during submission")),
            None => {
                let key = VkView::parse(job.vk_payload()).ok_or_else(|| bad("VK parse"))?;
                let tail = slab_tail_len(&key, job.tier, layout);
                self.layout_tail = Some((layout, tail));
                tail
            }
        };
        let compact = match layout {
            0 => None,
            COMPACT_SHARED | COMPACT_SHARED_ROOMY if everyday => Some(
                CompactPlan::new(verifier, writer, vk, salt, root, &job.proof, tail, layout)
                    .ok_or_else(|| bad("invalid compact stage plan"))?,
            ),
            _ => return Err(bad("unsupported PayWord stage layout")),
        };
        if let (Some(plan), Some(h)) = (&compact, data) {
            // The signed plan binds the exact proof in the stage PDA.
            // Recheck header/cursor even on restart partway through prelude.
            let written = plan
                .cursor(&stage, &verifier, h)
                .ok_or_else(|| bad("invalid compact stage header"))?;
            if zk_stage_can_finish_with_proof(h, &job.proof) && written != job.proof.len() {
                return Err(bad("incomplete compact proof at final step"));
            }
        }
        if let Some(h) = data.filter(|h| h[STAGE_PHASE] != PHASE_WRITING) {
            if zk_stage_verified(h) || (everyday && zk_stage_can_finish_with_proof(h, &job.proof)) {
                let packet = zk_finish_stage_with_proof(&verifier, &stage, h, &job.proof, consumer)
                    .ok_or_else(|| bad("invalid final stage packet"))?;
                return Ok((Kind::Consume, packet));
            }
            if !matches!(h[STAGE_PHASE], PHASE_FROZEN | PHASE_VERIFYING) {
                return Err(bad("unexpected stage phase"));
            }
            let ixs = match compact {
                Some(plan) => plan
                    .next(&stage, &verifier, h)
                    .ok_or_else(|| bad("invalid compact stage cursor"))?,
                None => vec![ix_zk_verify_crank_auto(&verifier, &vk, &stage, h)],
            };
            let kind = if write_offset(&ixs).is_some() {
                Kind::Upload
            } else {
                Kind::Crank
            };
            return Ok((kind, ixs));
        }
        let plan = self.plan(|| {
            match compact {
                Some(plan) => plan.prelude(),
                None => zk_stage_packets_v1(
                    &verifier, &writer, &vk, &salt, &root, job.tier, &job.proof, tail, 1,
                ),
            }
            .ok_or_else(|| bad("stage plan"))
        })?;
        Ok((Kind::Upload, next_upload(plan, data)?))
    }

    /// Only reuse across forward progress in the same upload. Repeating
    /// cranks can be byte-identical and need a fresh blockhash to sign a
    /// distinct transaction. A retry always uses the persisted signed bytes.
    pub(super) fn blockhash(
        &mut self,
        rpc: &RpcChainClient,
        slot: u64,
        upload_offset: Option<u32>,
    ) -> Result<(Hash, u64), ChainError> {
        if let (Some(recent), Some(offset)) = (&mut self.recent, upload_offset) {
            if offset > recent.offset
                && slot
                    .checked_sub(recent.first_slot)
                    .is_some_and(|age| age < 8)
            {
                recent.offset = offset;
                return Ok((recent.hash.clone(), recent.last_valid));
            }
        }
        self.recent = None;
        let latest = rpc.rpc_call(
            "getLatestBlockhash",
            json!([{"commitment":"confirmed","minContextSlot":slot}]),
        )?;
        let hash: Hash = latest["value"]["blockhash"]
            .as_str()
            .and_then(|v| v.parse().ok())
            .ok_or_else(|| bad("blockhash"))?;
        let last_valid = latest["value"]["lastValidBlockHeight"]
            .as_u64()
            .ok_or_else(|| bad("validity window"))?;
        self.recent = upload_offset.map(|offset| RecentUpload {
            hash: hash.clone(),
            last_valid,
            first_slot: slot,
            offset,
        });
        Ok((hash, last_valid))
    }

    // An immediate status miss is ordinary after a successful submission.
    // Do not rebroadcast during the first short polls. Fresh recovery calls
    // and long waits still use normal validity and expiry reconciliation.
    pub(super) fn can_retry(&self) -> bool {
        self.waiting.is_none() || self.elapsed_ms >= 800
    }

    // Track requested sleeps only. A slow RPC call is not evidence that
    // the next transaction needs a long wait. Reuse the last observed
    // miss as a short lead-in on the next packet. Halve it on a first-hit
    // confirmation so the driver adapts back to a fast bank.
    fn delay(&mut self, progress: &Progress) -> Option<Duration> {
        match progress {
            Progress::WaitingForBlockhash => Some(Duration::from_millis(200)),
            Progress::Pending(signature) if self.waiting.as_ref() == Some(signature) => {
                self.lead_ms = self.elapsed_ms.min(700);
                let delay = match self.misses {
                    0 | 1 => 100,
                    2 => 200,
                    3 => 400,
                    _ => 800,
                };
                self.misses = self.misses.saturating_add(1);
                self.elapsed_ms = self.elapsed_ms.saturating_add(delay);
                Some(Duration::from_millis(delay))
            }
            Progress::Pending(signature) => {
                self.waiting = Some(signature.clone());
                self.misses = 0;
                self.elapsed_ms = self.lead_ms;
                (self.lead_ms > 0).then(|| Duration::from_millis(self.lead_ms))
            }
            _ => {
                if self.misses == 0 {
                    self.lead_ms = if self.lead_ms < 100 {
                        0
                    } else {
                        self.lead_ms / 2
                    };
                }
                self.waiting = None;
                None
            }
        }
    }

    #[cfg(test)]
    pub(super) fn run(
        polls: std::num::NonZeroUsize,
        step: impl FnMut(&mut Self) -> Result<Progress, ChainError>,
        observe: impl FnMut(&Progress),
        sleep: impl FnMut(Duration),
    ) -> Result<Progress, ChainError> {
        Self::run_until(polls, step, observe, sleep, || None)
    }

    pub(super) fn run_until(
        polls: std::num::NonZeroUsize,
        mut step: impl FnMut(&mut Self) -> Result<Progress, ChainError>,
        mut observe: impl FnMut(&Progress),
        mut sleep: impl FnMut(Duration),
        mut remaining: impl FnMut() -> Option<Duration>,
    ) -> Result<Progress, ChainError> {
        let mut session = Self::default();
        for i in 1..=polls.get() {
            if remaining() == Some(Duration::ZERO) {
                return Ok(Progress::Deadline);
            }
            let progress = step(&mut session)?;
            observe(&progress);
            if !matches!(
                progress,
                Progress::Pending(_) | Progress::Advanced(_) | Progress::WaitingForBlockhash
            ) {
                return Ok(progress);
            }
            let left = remaining();
            if left == Some(Duration::ZERO) {
                return Ok(Progress::Deadline);
            }
            if i == polls.get() {
                return Ok(progress);
            }
            if let Some(wait) = session.delay(&progress) {
                sleep(left.map_or(wait, |d| d.min(wait)));
            }
        }
        unreachable!("nonzero poll budget")
    }
}
