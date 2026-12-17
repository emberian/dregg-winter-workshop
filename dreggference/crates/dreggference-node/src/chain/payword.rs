//! Durable Pool5 submission of one staged proof and the instruction that
//! consumes it: a PayWord collection or refund (`102`), the same collection
//! kept with a retained exit ticket (`118`), or the spend that releases a
//! ticket (`119`). The two ledger arms first open the operator's approval job
//! (`117`) in its own journaled packet. Persist the public Job and delivery
//! envelopes before calling step. Initialize one private SponsorBook per payer across all Jobs.
//! Confirmed means RPC confirmation, subject to rollback.
use super::*;
pub mod rescue;
mod ledger;
pub use ledger::{Arm, Ledger, Onward};
use dreggference_sdk::{
    coreceipt_flash::{ix_settle_or_refund_pool5_payword, pool5_pda},
    pool_tab::*,
};
use dreggference_wire::{
    coreceipt_flash::SettleOrRefundPool5PayWordArgs as Args,
    pool5::{pool5_scope, refresh::PREFIX_PROOF_BYTES, Pool5State, POOL5_QUAD_DEPTH},
    pool5_payword::*,
    pq_receipt::job_state,
};
use dsig_solana_wire::{pcs::SolanaSecurityTier, wire::*, wprg::VkView};
use serde::{Deserialize, Serialize};
use std::{fs::File, io::Write};

#[derive(Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Route {
    pub program: [u8; 32],
    pub pool_id: [u8; 32],
    pub verifier: [u8; 32],
    /// Address of the frozen D12 verification key.
    pub vk: [u8; 32],
    pub recipient: [u8; 32],
    pub recipient_token: Option<[u8; 32]>,
    pub memo_hash: [u8; 32],
}

#[derive(Serialize, Deserialize)]
pub struct Job {
    route: Route,
    scope: [u8; 32],
    tier: u8,
    args: Vec<u8>,
    proof: Vec<u8>,
    /// The ledger arm this job runs instead of `102`. `args` is then the `102`
    /// body for [`Arm::Retain`] and the `98` body for [`Arm::Release`].
    #[serde(default, skip_serializing_if = "Option::is_none")]
    ledger: Option<Ledger>,
    /// A private spend (`98`, [`Job::prove_spend`]): `args` is its body and no
    /// operator approves it.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    spend: bool,
    // Replaceable public transport data, excluded from package, stage salt
    // and obligation. Pending packets always replay their exact signed bytes.
    #[serde(skip)]
    prefix: Option<Box<[u8; PREFIX_PROOF_BYTES]>>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Progress {
    Pending(String),
    /// The new instruction would reproduce a previously charged signature.
    /// Nothing is pending in the journal. Retry with a fresh blockhash.
    WaitingForBlockhash,
    /// Wall clock budget reached, including verification, RPC and disk I/O.
    /// The journal is authoritative for any unresolved broadcast.
    Deadline,
    Advanced(usize),
    WaitingForExpiry(u64),
    Confirmed {
        signature: String,
        slot: u64,
    },
    Closed,
}

mod collection;
mod risk;
use risk::Journal;
pub use risk::SponsorBook;
mod session;
use session::Session;

fn bad(s: &str) -> ChainError {
    ChainError::Decode(s.into())
}
impl Route {
    /// Only the envelope builder and package verifier accept a route template.
    /// Zero requests the actual randomized delivery digest. A supplied nonzero
    /// digest is a pin and must match. Proof verification never uses a wildcard.
    pub(crate) fn bind_delivery(mut self, digest: [u8; 32]) -> Result<Self, ChainError> {
        if self.memo_hash != [0; 32] && self.memo_hash != digest {
            return Err(bad("settlement delivery digest mismatch"));
        }
        self.memo_hash = digest;
        Ok(self)
    }

    fn binding(&self, scope: &[u8; 32], expiry: u64, mode: u64) -> [u8; 32] {
        pool5_payword_binding(
            &self.program,
            &self.pool_id,
            scope,
            expiry,
            mode,
            &self.recipient,
            &self.recipient_token.unwrap_or_default(),
            &self.memo_hash,
        )
    }
}

#[derive(Serialize, Deserialize, Clone, Copy, PartialEq)]
enum Kind {
    Upload,
    Crank,
    /// The operator's approval job of a ledger arm (`117`, attestation inline).
    Approve,
    Consume,
    Close,
}
#[derive(Serialize, Deserialize)]
struct Packet {
    serial: u64,
    kind: Kind,
    signature: String,
    bytes: String,
    hash: String,
    last_valid: u64,
}
#[derive(Serialize, Deserialize, Default)]
struct State {
    slot: u64,
    uploaded: usize,
    charges: Vec<risk::Charge>,
    pending: Option<Packet>,
    settled: Option<String>,
    // A close request survives an interrupted status lookup. An older
    // settlement controller may still reconcile, but cannot resume sending.
    #[serde(default)]
    cancelling: bool,
    closed: bool,
    reserve_close: bool,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action {
    /// Submit the proof and invoke opcode 102.
    Settle,
    /// Abandon staging only. No channel payment or refund.
    CloseStage,
}

pub use dreggference_sdk::pool_tab::payword::sbf_key_digest;

impl Job {
    /// Original proven root for a public mirror to locate in append history.
    pub fn spend_root(&self) -> Result<[u8; 32], ChainError> {
        Ok(self.staged()?.pool_root)
    }

    /// Attach the result of SparsePool5Tree::prefix_proof for this run.
    /// The driver authenticates the anchor before signing a new packet.
    pub fn attach_prefix(&mut self, proof: [u8; PREFIX_PROOF_BYTES]) {
        self.prefix = Some(Box::new(proof));
    }

    pub fn route(&self) -> Route {
        self.route
    }

    pub fn memo_hash(&self) -> [u8; 32] {
        self.route.memo_hash
    }

    /// Check a persisted job before committing sponsor funds. This also
    /// checks that the saved route and the envelope digest match the proof.
    pub fn verify(&self) -> Result<(), ChainError> {
        use dsig_solana_wire::prover::{verify_solana_slab_host, ProvedSlab};
        let staged = self.staged()?;
        if self.is_payword() {
            let (a, _) = self.statement()?;
            a.to_public(
                self.scope,
                self.route
                    .binding(&self.scope, a.expiry_slot, a.settle_mode),
            )
            .check_onchain_invariants(a.expiry_slot)
            .map_err(|_| bad("invalid settlement"))?;
        }
        verify_solana_slab_host(
            self.vk_payload(),
            &ProvedSlab {
                proof_bytes: self.proof.clone(),
                statements_root: staged.root,
                vk_digest: self.key_digest(),
                batch_count: 1,
                security_tier: self.tier,
            },
        )
        .map_err(|_| bad("invalid saved proof"))
    }

    /// Authenticate the saved proof before recovering a private delivery.
    /// The caller must separately establish deployment and ledger inclusion.
    pub fn verified_statement(&self) -> Result<Pool5PayWordSettlePublic, ChainError> {
        self.verify()?;
        let (args, _) = self.statement()?;
        Ok(args.to_public(
            self.scope,
            self.route
                .binding(&self.scope, args.expiry_slot, args.settle_mode),
        ))
    }

    /// The PayWord statement of a `102` or `118` job and its statements root.
    fn statement(&self) -> Result<(Args, [u8; 32]), ChainError> {
        if !self.is_payword() {
            return Err(bad("not a PayWord job"));
        }
        let a = Args::decode(self.args.get(1..).ok_or_else(|| bad("missing opcode"))?)
            .ok_or_else(|| bad("payword arguments"))?;
        let r = self.route;
        if !matches!(self.tier, 1 | 2)
            || a.memo_hash != r.memo_hash
            || self.args != a.encode_bytes()
        {
            return Err(bad("incorrect route or tier"));
        }
        if let Some(l) = &self.ledger {
            self.check_retain(l, &a)?;
        }
        let binding = r.binding(&self.scope, a.expiry_slot, a.settle_mode);
        Ok((a, a.to_public(self.scope, binding).statements_root()))
    }

    /// A retry can use a refreshed inclusion path. The existing proof keeps
    /// its original root and must still spend exactly the same channel into
    /// the independently reconstructed output commitments.
    pub(crate) fn verify_claim(
        &self,
        claim: &Pool5PayWordSettleWitness,
        route: Route,
        tier: SolanaSecurityTier,
    ) -> Result<(), ChainError> {
        let (args, _) = self.statement()?;
        let (expected, _) = claim
            .build_statement_and_trace()
            .map_err(|_| bad("invalid claim"))?;
        let mut route = route.bind_delivery(self.memo_hash())?;
        if let Some(l) = &self.ledger {
            // A retained collection pays its ticket, whatever the template names.
            route.recipient = l.ticket(&route).to_bytes();
            route.recipient_token = None;
        }
        if self.tier != tier.tag()
            || self.scope != claim.pool_scope
            || self.route != route
            || args.nullifier != expected.nf
            || args.expiry_slot != expected.expiry_slot
            || args.settle_mode != expected.settle_mode
            || args.payee_proceeds_cm != expected.payee_proceeds_cm
            || args.payer_refund_cm != expected.payer_refund_cm
        {
            return Err(bad("saved job differs from expected claim"));
        }
        self.verify()
    }

    /// Drive the same journal until terminal, waiting for expiry, or out
    /// of polls. Each poll starts at most one new packet. Transport errors
    /// return to the caller with the pending packet already persisted.
    pub fn run(
        &self,
        rpc: &mut RpcChainClient,
        payer: &dyn Signer,
        journal: &Path,
        action: Action,
        polls: std::num::NonZeroUsize,
        observe: impl FnMut(&Progress),
    ) -> Result<Progress, ChainError> {
        self.run_until(rpc, payer, journal, action, polls, None, observe)
    }

    /// A monotonic deadline includes proof verification and all local I/O.
    /// Verification and fsync are not preemptible. No further request is
    /// started after expiry. Retry the same journal for pending outcomes.
    #[allow(clippy::too_many_arguments)]
    pub fn run_until(
        &self,
        rpc: &mut RpcChainClient,
        payer: &dyn Signer,
        journal: &Path,
        action: Action,
        polls: std::num::NonZeroUsize,
        deadline: Option<Instant>,
        observe: impl FnMut(&Progress),
    ) -> Result<Progress, ChainError> {
        let remaining = || deadline.map(|end| end.saturating_duration_since(Instant::now()));
        if remaining() == Some(Duration::ZERO) {
            return Ok(Progress::Deadline);
        }
        if action == Action::Settle {
            self.verify()?;
            self.check_approval()?;
        }
        let mut bounded;
        let rpc = if deadline.is_some() {
            bounded = rpc.clone();
            bounded.request_deadline = deadline;
            &mut bounded
        } else {
            rpc
        };
        Session::run_until(
            polls,
            |session| self.drive_in(rpc, payer, journal, action == Action::CloseStage, session),
            observe,
            std::thread::sleep,
            remaining,
        )
    }

    pub fn prove(
        route: Route,
        witness: &Pool5PayWordSettleWitness,
        tier: SolanaSecurityTier,
    ) -> Result<Self, ChainError> {
        let mut w = witness.clone();
        let mode = if w.k == 0 {
            PAYWORD_SETTLE_MODE_REFUND
        } else {
            PAYWORD_SETTLE_MODE_TICKS
        };
        w.binding = route.binding(&w.pool_scope, w.terms.expiry_slot, mode);
        let (p, proof) = dreggference_sdk::pool_tab::payword::prove_sbf(&w, tier)
            .map_err(|e| bad(&format!("PayWord proof: {e:?}")))?;
        let args = Args {
            pool_root: p.pool_root,
            nullifier: p.nf,
            payee_proceeds_cm: p.payee_proceeds_cm,
            payer_refund_cm: p.payer_refund_cm,
            expiry_slot: p.expiry_slot,
            settle_mode: p.settle_mode,
            memo_hash: route.memo_hash,
        };
        Ok(Self {
            route,
            scope: p.pool_scope,
            tier: tier.tag(),
            args: args.encode_bytes().to_vec(),
            proof: proof.proof_bytes,
            ledger: None,
            spend: false,
            prefix: None,
        })
    }

    /// Advance at most one signed packet. After a transport error call again
    /// with the same journal. Never regenerate the randomized proof on retry.
    pub fn step(
        &self,
        rpc: &mut RpcChainClient,
        payer: &dyn Signer,
        journal: &Path,
    ) -> Result<Progress, ChainError> {
        self.drive(rpc, payer, journal, false)
    }
    /// Cancel an unfinished upload and reclaim rent. This never refunds
    /// channel funds. To do that, prove a separate k=0 job after expiry.
    /// Cancellation is durable for this proof and signer. An already sent
    /// transaction may still land. Resume close until Confirmed or Closed.
    pub fn close(
        &self,
        rpc: &mut RpcChainClient,
        payer: &dyn Signer,
        journal: &Path,
    ) -> Result<Progress, ChainError> {
        self.drive(rpc, payer, journal, true)
    }
    fn drive(
        &self,
        rpc: &mut RpcChainClient,
        payer: &dyn Signer,
        path: &Path,
        close: bool,
    ) -> Result<Progress, ChainError> {
        self.drive_in(rpc, payer, path, close, &mut Session::default())
    }

    // A signature alone doesn't tell a restarted controller which effect it
    // is observing. Cross-check the exact deployment, channel and spend slot
    // in a bank at least as recent as the transaction.
    fn check_marker(&self, rpc: &RpcChainClient, slot: u64) -> Result<(), ChainError> {
        use dreggference_sdk::coreceipt_flash::pool5_nullifier_pda;
        use dreggference_wire::anon_pool::PoolNullifierRecord;
        let nullifiers = self.staged()?.nullifiers;
        let app = Address::from(self.route.program);
        let markers: Vec<_> = nullifiers
            .iter()
            .map(|nf| pool5_nullifier_pda(&app, &self.route.pool_id, nf))
            .collect();
        let mut keys: Vec<_> = markers.iter().map(|(addr, _)| *addr).collect();
        let len = match &self.ledger {
            None => PoolNullifierRecord::LEN,
            Some(l) => {
                keys.push(l.ticket(&self.route));
                PoolNullifierRecord::LEN.max(dreggference_wire::pool5_ledger::Pool5Ticket::LEN)
            }
        };
        let (_, entries) = headers(rpc, &keys, slot, len + 1)?;
        for ((nf, (_, bump)), entry) in nullifiers.iter().zip(&markers).zip(&entries) {
            let rec = entry
                .as_ref()
                .filter(|x| x.owner == app)
                .and_then(|x| PoolNullifierRecord::unpack(&x.data))
                .ok_or_else(|| bad("missing or invalid spend marker"))?;
            if rec.pool_id != self.route.pool_id
                || rec.nullifier != *nf
                || rec.spent_slot != slot
                || rec.bump != *bump
                || rec.chan_nym != [0; 32]
                || rec.channel_pda != [0; 32]
            {
                return Err(bad("spend marker disagrees with confirmation"));
            }
        }
        if let Some(l) = &self.ledger {
            l.check_effect(&self.route, entries[markers.len()].as_ref())?;
        }
        Ok(())
    }

    fn drive_in(
        &self,
        rpc: &mut RpcChainClient,
        payer: &dyn Signer,
        path: &Path,
        close: bool,
        session: &mut Session,
    ) -> Result<Progress, ChainError> {
        let r = self.route;
        let (writer, salt) = session.bind(self, rpc, payer)?;
        let mut journal =
            Journal::open(path, writer, self, bs58::encode(salt).into_string(), close)?;
        let s = journal.state();
        if s.settled.is_some() {
            return self
                .observe_attempt(rpc, s)?
                .ok_or_else(|| bad("saved settlement no longer confirmed"));
        }
        if s.closed {
            return Ok(Progress::Closed);
        }
        if s.pending.is_some() {
            return reconcile(rpc, self, &mut journal, close, session.can_retry());
        }
        if !close && s.cancelling {
            return Err(bad("stage cancellation in progress; resume close"));
        }
        let s = journal.state_mut();
        let verifier = Address::from(r.verifier);
        let vk = Address::from(r.vk);
        let stage = zk_stage_pda(&verifier, &writer, &salt);
        let staged = self.staged()?;
        let root = staged.root;
        let app = Address::from(r.program);
        let markers = staged.markers(&app, &r.pool_id);
        let mut keys = vec![stage, pool5_pda(&app, &r.pool_id).0];
        keys.extend_from_slice(&markers);
        // A ledger arm also reads the operator's approval job and the ticket.
        let approval = self.ledger.as_ref().map(|l| l.job(self, &writer)).transpose()?;
        if let (Some(l), Some((job, _))) = (&self.ledger, approval) {
            keys.extend([job, l.ticket(&r)]);
        }
        let (slot, a) = headers(rpc, &keys, s.slot, dreggference_wire::pool5::POOL5_STATE_LEN)?;
        let occupied = a[2..2 + markers.len()].iter().any(Option::is_some);
        let (job_account, ticket_account) = match approval {
            Some(_) => (a[2 + markers.len()].as_ref(), a[3 + markers.len()].as_ref()),
            None => (None, None),
        };
        // An expired packet can reappear in transaction history. The
        // occupied marker triggers a lookup, never a presumption of success.
        if occupied {
            if let Some(Progress::Confirmed { signature, slot }) = self.observe_attempt(rpc, s)? {
                let charge = s
                    .charges
                    .iter_mut()
                    .find(|c| c.signature == signature)
                    .ok_or_else(|| bad("missing recovered charge"))?;
                charge.unknown = false;
                s.settled = Some(signature.clone());
                s.slot = slot;
                s.reserve_close = false;
                journal.save()?;
                return Ok(Progress::Confirmed { signature, slot });
            }
            if close
                && s.charges
                    .iter()
                    .any(|c| c.kind == Kind::Consume && c.unknown)
            {
                // The spend can erase the stage before its signature becomes
                // searchable. Closing now would make later recovery terminal.
                // Pin this bank so a stale snapshot cannot hide the marker.
                s.slot = slot;
                journal.save()?;
                return Err(bad(
                    "payment outcome unknown at occupied nullifier; resume close",
                ));
            }
        }
        s.slot = slot;
        let key = self.key_digest();
        let data = if let Some(acc) = &a[0] {
            let d = &acc.data;
            if acc.owner != verifier
                || d.len() < STAGE_STATE_OFF
                || &d[..8] != STAGE_MAGIC
                || &d[STAGE_WRITER..STAGE_VK_KEY] != writer.as_ref()
                || &d[STAGE_VK_KEY..STAGE_VK_DIGEST] != vk.as_ref()
                || d[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT] != key
                || d[STAGE_STATEMENTS_ROOT..STAGE_TIER] != root
                || d[STAGE_TIER] != self.tier
            {
                return Err(bad("unexpected proof stage"));
            }
            Some(d.as_slice())
        } else {
            None
        };
        let (kind, ixs) = if close {
            let mut ixs = Vec::new();
            if data.is_some() {
                ixs.push(ix_zk_close_stage(&verifier, &writer, &stage));
            }
            // An approval the arm never consumed holds the payer's rent.
            if let (Some((_, digest)), Some(_)) = (approval, job_account.filter(|x| x.owner == app)) {
                ixs.push(dreggference_sdk::pq_receipt::ix_close_mldsa_receipt_job(&app, &writer, &digest));
            }
            if ixs.is_empty() {
                s.closed = true;
                s.reserve_close = false;
                journal.save()?;
                return Ok(Progress::Closed);
            }
            (Kind::Close, ixs)
        } else {
            if occupied {
                return Err(bad("nullifier occupied, settlement outcome unknown"));
            }
            let pool = a[1]
                .as_ref()
                .filter(|x| x.owner == app)
                .and_then(|x| Pool5State::load(&x.data))
                .ok_or_else(|| bad("missing Pool5"))?;
            let pinned = if self.is_payword() {
                pool.payword_vk_digest()
            } else {
                pool.spend_vk_digest()
            };
            if usize::from(pool.depth()) != POOL5_QUAD_DEPTH
                || pool.pool_id() != &r.pool_id
                || pool.pool_scope(&r.program) != self.scope
                || pool.verifier_program() != &r.verifier
                || pinned != &key
                || pool.min_security_tier() > self.tier
            {
                return Err(bad("stale opening or wrong deployment"));
            }
            let suffix = self.prefix.as_deref().map_or(&[][..], |p| p.as_slice());
            pool.check_spend_root(&staged.pool_root, suffix)
                .map_err(|_| bad("stale opening or invalid Pool5 prefix proof"))?;
            if self.is_payword() {
                let (args, _) = self.statement()?;
                if args.settle_mode == PAYWORD_SETTLE_MODE_REFUND && slot < args.expiry_slot {
                    return Ok(Progress::WaitingForExpiry(args.expiry_slot));
                }
                args.to_public(
                    self.scope,
                    r.binding(&self.scope, args.expiry_slot, args.settle_mode),
                )
                .check_onchain_invariants(slot)
                .map_err(|_| bad("invalid settlement"))?;
            }
            if let Some(l) = &self.ledger {
                l.check_ticket(&r, ticket_account)?;
            }
            if s.uploaded != 0 && data.is_none() {
                return Err(bad("stage and journal disagree"));
            }
            if data.is_none() {
                let (_, keys) = headers(rpc, &[vk], slot, VK_HEADER_BYTES)?;
                if !keys[0].as_ref().is_some_and(|x| {
                    x.owner == verifier
                        && zk_vk_frozen(&x.data)
                        && x.data.starts_with(VK_MAGIC)
                        && x.data.get(VK_DIGEST..VK_PHASE) == Some(key.as_slice())
                }) {
                    return Err(bad("missing frozen verification key"));
                }
            }
            let consumer = self.consumer(&writer, &stage, suffix)?;
            let packet = session.packet(self, writer, salt, stage, root, data, consumer)?;
            match (&self.ledger, approval) {
                // The operator's approval job is opened, verified and journaled
                // before the packet that consumes it, never in the same one.
                (Some(l), Some((_, digest))) if packet.0 == Kind::Consume => {
                    match l.job_state(&app, &writer, &digest, job_account)? {
                        Some(job_state::ACCEPTED) => packet,
                        Some(_) => return Err(bad("operator approval job rejected; close it")),
                        None => (Kind::Approve, vec![l.approval_ix(self, &writer, &digest)?]),
                    }
                }
                _ => packet,
            }
        };
        let serial = journal.ticket(kind)?;
        let offset = if kind == Kind::Upload {
            Some(write_offset(&ixs).ok_or_else(|| bad("upload contains no stage write"))?)
        } else {
            None
        };
        let (hash, last_valid) = session.blockhash(rpc, slot, offset)?;
        let tx = build_zk_tx_v1(&ixs, &writer, &[payer], hash.clone(), Some(1_400_000))
            .map_err(|e| ChainError::Signing(e.to_string()))?;
        let signature = tx.signatures[0].to_string();
        if journal
            .state()
            .charges
            .iter()
            .any(|c| c.signature == signature)
        {
            return Ok(Progress::WaitingForBlockhash);
        }
        let bytes = wincode::serialize(&tx).map_err(|_| bad("wire encode"))?;
        if bytes.len() > 4096 {
            return Err(bad("signed packet too large"));
        }
        journal.prepare(Packet {
            serial,
            kind,
            signature,
            bytes: BASE64.encode(bytes),
            hash: hash.to_string(),
            last_valid,
        })?;
        #[cfg(test)]
        tests::disruption::cut("prepared");
        broadcast(rpc, journal.state().pending.as_ref().unwrap())
    }
}

fn upload_offset(data: Option<&[u8]>) -> Result<u32, ChainError> {
    let written = match data {
        None => 0,
        Some(d) if d.get(STAGE_PHASE) == Some(&PHASE_WRITING) => {
            let bytes = d
                .get(STAGE_WRITTEN..STAGE_WRITTEN + 4)
                .ok_or_else(|| bad("missing upload cursor"))?;
            u32::from_le_bytes(bytes.try_into().unwrap())
        }
        _ => return Err(bad("unexpected stage phase")),
    };
    if data.is_some() && written == 0 {
        return Err(bad("stage missing first write"));
    }
    Ok(written)
}

fn write_offset(packet: &[Instruction]) -> Option<u32> {
    let ix = packet
        .iter()
        .find(|ix| ix.data.len() > 5 && ix.data[0] == OP_WRITE_STAGE)?;
    Some(u32::from_le_bytes(ix.data[1..5].try_into().ok()?))
}

// A lost status can leave the chain ahead of the local counter. Every
// planned packet writes at least one byte and grow-only instructions
// have just the five-byte header. Resume at the exact next write.
fn next_upload(
    plan: &[Vec<Instruction>],
    data: Option<&[u8]>,
) -> Result<Vec<Instruction>, ChainError> {
    let written = upload_offset(data)?;
    plan.iter()
        .find(|packet| write_offset(packet) == Some(written))
        .cloned()
        .ok_or_else(|| bad("stage cursor outside packet plan"))
}

// Use a common bank and one slice length for the whole batch. The pool
// must fit in full, but the crank only reads 168 bytes from a large stage.
fn headers(
    rpc: &RpcChainClient,
    keys: &[Address],
    min: u64,
    len: usize,
) -> Result<(u64, Vec<Option<AccountInfoSummary>>), ChainError> {
    let addresses: Vec<_> = keys.iter().map(ToString::to_string).collect();
    let v=rpc.rpc_call("getMultipleAccounts", json!([addresses,{"encoding":"base64","commitment":"confirmed","minContextSlot":min,"dataSlice":{"offset":0,"length":len}}]))?;
    let slot = v["context"]["slot"]
        .as_u64()
        .filter(|slot| *slot >= min)
        .ok_or_else(|| bad("stale bank"))?;
    let accounts = RpcChainClient::decode_escrow_snapshots(&v, keys.len())?;
    for entry in v["value"]
        .as_array()
        .ok_or_else(|| bad("missing accounts"))?
    {
        if !entry.is_null()
            && (entry["executable"] != false
                || entry["data"][1] != "base64"
                || !entry["lamports"].as_u64().is_some_and(|l| l > 0))
        {
            return Err(bad("invalid account header"));
        }
    }
    Ok((slot, accounts))
}

/// Read the confirmed history of one marker at the slot recorded by its
/// Pool5 program. A signature mentioning an address is not proof of a
/// particular effect. Check the instruction and marker before reporting it.
pub fn marker_history(
    rpc: &RpcChainClient,
    marker: Address,
    spent_slot: u64,
) -> Result<Vec<(String, Value)>, ChainError> {
    let entries = rpc.rpc_call(
        "getSignaturesForAddress",
        json!([marker.to_string(),{"commitment":"confirmed","minContextSlot":spent_slot,"limit":16}]),
    )?;
    let mut out = Vec::new();
    for row in entries
        .as_array()
        .ok_or_else(|| bad("missing marker history"))?
        .iter()
        .take(16)
    {
        if row["slot"].as_u64() != Some(spent_slot) || row.get("err") != Some(&Value::Null) {
            continue;
        }
        let sig = row["signature"]
            .as_str()
            .ok_or_else(|| bad("missing marker signature"))?;
        if sig.parse::<solana_signature::Signature>().is_err() {
            return Err(bad("invalid marker signature"));
        }
        let tx = rpc.rpc_call(
            "getTransaction",
            json!([sig,{
                "encoding":"json","commitment":"confirmed","maxSupportedTransactionVersion":1
            }]),
        )?;
        if tx["slot"].as_u64() == Some(spent_slot)
            && tx["transaction"]["signatures"][0].as_str() == Some(sig)
            && tx.pointer("/meta/err") == Some(&Value::Null)
        {
            out.push((sig.to_owned(), tx));
        }
    }
    Ok(out)
}

fn broadcast(rpc: &RpcChainClient, p: &Packet) -> Result<Progress, ChainError> {
    broadcast_wire(rpc, &p.bytes, &p.signature)
}

fn broadcast_wire(rpc: &RpcChainClient, bytes: &str, signature: &str) -> Result<Progress, ChainError> {
    let received = match rpc.rpc_call(
        "sendTransaction",
        json!([bytes,{"encoding":"base64","preflightCommitment":"confirmed","maxRetries":0}]),
    ) {
        // An earlier broadcast of these exact journal bytes may have landed
        // while the status RPC was still behind. Keep the existing ticket.
        // Only reconcile() can advance it after checking this signature.
        Err(ChainError::AlreadyProcessed) => return Ok(Progress::Pending(signature.to_owned())),
        result => result?,
    };
    if received.as_str() != Some(signature) {
        return Err(bad("unexpected submission signature"));
    }
    Ok(Progress::Pending(signature.to_owned()))
}

fn reconcile(
    rpc: &RpcChainClient,
    job: &Job,
    journal: &mut Journal<'_>,
    close: bool,
    can_retry: bool,
) -> Result<Progress, ChainError> {
    let s = journal.state();
    let p = s.pending.as_ref().unwrap();
    let result = rpc.rpc_call(
        "getSignatureStatuses",
        json!([[p.signature],{"searchTransactionHistory":true}]),
    )?;
    let status = result
        .pointer("/value/0")
        .ok_or_else(|| bad("missing signature status"))?;
    if status.is_null() {
        if !can_retry {
            return Ok(Progress::Pending(p.signature.clone()));
        }
        let valid = rpc.rpc_call(
            "isBlockhashValid",
            json!([p.hash,{"commitment":"confirmed","minContextSlot":s.slot}]),
        )?;
        let valid = valid["value"]
            .as_bool()
            .ok_or_else(|| bad("invalid blockhash validity response"))?;
        if valid {
            if (close || s.cancelling) && p.kind != Kind::Close {
                return Ok(Progress::Pending(p.signature.clone()));
            }
            return broadcast(rpc, p);
        }
        // Never turn an RPC miss into a payment receipt. Wait for a rooted
        // bank beyond the original validity window before permitting recovery.
        let height = rpc
            .rpc_call("getBlockHeight", json!([{"commitment":"finalized"}]))?
            .as_u64()
            .ok_or_else(|| bad("block height"))?;
        if height <= p.last_valid {
            return Ok(Progress::Pending(p.signature.clone()));
        }
        journal.record(true)?;
        journal.save()?;
        return Err(bad(
            "expired with no status; check stage and nullifier before retry",
        ));
    }
    if !matches!(
        status["confirmationStatus"].as_str(),
        Some("confirmed" | "finalized")
    ) {
        return Ok(Progress::Pending(p.signature.clone()));
    }
    let slot = status["slot"]
        .as_u64()
        .filter(|v| *v >= s.slot)
        .ok_or_else(|| bad("invalid confirmation slot"))?;
    let err = status
        .get("err")
        .ok_or_else(|| bad("missing transaction result"))?;
    if err.is_null() && p.kind == Kind::Consume {
        job.check_marker(rpc, slot)?;
    }
    #[cfg(test)]
    tests::disruption::cut("confirmed");
    let p = journal.record(false)?;
    let s = journal.state_mut();
    s.slot = slot;
    if !err.is_null() {
        journal.save()?;
        return Err(ChainError::TransactionFailed {
            message: err.to_string(),
            logs: String::new(),
        });
    }
    let progress = match p.kind {
        Kind::Consume => {
            s.settled = Some(p.signature.clone());
            s.reserve_close = false;
            Progress::Confirmed {
                signature: p.signature,
                slot,
            }
        }
        Kind::Close => {
            s.closed = true;
            Progress::Closed
        }
        kind => {
            if kind == Kind::Upload {
                s.uploaded += 1
            }
            Progress::Advanced(s.charges.len())
        }
    };
    journal.save()?;
    Ok(progress)
}

#[cfg(test)]
mod tests;
