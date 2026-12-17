//! The two `DRGPOOL5` ledger arms on the journaled driver.
//!
//! * [`Arm::Retain`] (`RETAIN_POOL5_PAYWORD`, `118`) is a worker's PayWord collection whose
//!   proceeds stay shielded with a retained exit ticket. Its route's recipient is the ticket
//!   account `[drgpool5_ticket, pool, channel]`, so the proof's binding names it.
//! * [`Arm::Release`] (`SPEND_POOL5_TICKET`, `119`) is a `2-in / 3-out` spend that releases one
//!   ticket: an onward purchase (`pub_out = 0`) or a reserved withdrawal to the route's
//!   recipient. Its binding is the ticket's own spend binding.
//!
//! Both need the approval of the operator named by the ticket: an `ML-DSA-44` signature by the
//! key its `OperatorNodeIdentity` pins over the arm's digest, carried in the job
//! ([`Job::approve_retain`], [`Job::approve_release`]). The driver opens that approval as a
//! `Ledger` job (`117`, attestation inline, verified in the same instruction) in its own
//! journaled packet once the proof is staged, and submits the arm after the job reads
//! `ACCEPTED`. The arm consumes the job. A stage closed before then also closes the job.
//!
//! Before it signs a release that buys onward, the operator admits the purchase under the
//! buyer's spending grant with [`PurchaseBook::admit`]: the grant must give the agent
//! `PURCHASE` now and have room for the amount. The agent's allowance notes are worth the cap,
//! so the cap also holds by the pool's conservation; the book is the operator's own refusal past
//! the cap or after the grant ends.
use super::*;
use dreggference_sdk::coreceipt_flash::ix_spend_pool5_private;
use crate::market_authority::{PublicKey, Purchase, PurchaseBook};
use crate::receipt_pq::ReceiptPqKey;
use dregg_authmesh::{GrantRecord, HostId, PrincipalPin};
use dreggference_sdk::pool5_ledger::{
    ix_retain_pool5_payword, ix_spend_pool5_ticket, pool5_ticket_pda, prove_spend_sbf,
    retain_job_digest, spend_sbf_key_digest, ticket_binding, ticket_spend_job_digest, with_job,
};
use dreggference_sdk::pq_receipt::{ix_open_mldsa_ledger_job_in, ix_verify_mldsa_job, mldsa_job_pda};
use dreggference_wire::{
    coreceipt_flash::SpendPool5PrivateArgs as SpendArgs,
    mldsa44::mldsa44_verify,
    pool5::{pool5_spend_d12_vk, Pool5SpendWitness},
    pool5_ledger::Pool5Ticket,
    pq_receipt::{job as mldsa_job, MldsaJobKind, PqAttestation},
    receipt::DeploymentDomain,
};

/// Which ledger arm a [`Job`] runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Arm {
    /// `RETAIN_POOL5_PAYWORD` (`118`).
    Retain,
    /// `SPEND_POOL5_TICKET` (`119`); `token_program` of an SPL withdrawal to
    /// the route's `recipient_token`.
    Release { token_program: Option<[u8; 32]> },
}

/// The ticket a ledger job creates or releases and the operator's approval of it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Ledger {
    pub arm: Arm,
    /// Solana key of the operator whose `OperatorNodeIdentity` pins the approving key.
    pub operator: [u8; 32],
    /// The collected PayWord channel's nullifier, which names the ticket.
    pub channel: [u8; 32],
    /// Opaque digest of the private terms the operator signed; the ticket stores it.
    pub effect: [u8; 32],
    /// Genesis of the cluster the approval is bound to.
    pub genesis: [u8; 32],
    /// `pk || signature` of the operator's approval; empty until signed.
    pub approval: Vec<u8>,
}

/// A buyer's onward purchase that a release pays for: what [`PurchaseBook::admit`] takes.
pub struct Onward<'a> {
    pub host: &'a HostId,
    pub buyer: &'a PrincipalPin,
    pub agent: &'a PublicKey,
    pub record: &'a GrantRecord,
    pub purchase: &'a Purchase,
    pub tag: &'a [u8],
    pub now_unix_s: u64,
}

/// The statements root a job's proof is staged under, the root it spends
/// from and the nullifiers its consumer marks.
pub(super) struct Staged {
    pub root: [u8; 32],
    pub pool_root: [u8; 32],
    pub nullifiers: Vec<[u8; 32]>,
}

impl Staged {
    pub fn markers(&self, app: &Address, pool_id: &[u8; 32]) -> Vec<Address> {
        use dreggference_sdk::coreceipt_flash::pool5_nullifier_pda;
        self.nullifiers
            .iter()
            .map(|nf| pool5_nullifier_pda(app, pool_id, nf).0)
            .collect()
    }
}

impl Ledger {
    /// A retained collection approved by `operator` in the cluster `genesis`.
    pub fn retain(operator: [u8; 32], effect: [u8; 32], genesis: [u8; 32]) -> Self {
        Self {
            arm: Arm::Retain,
            operator,
            channel: [0; 32],
            effect,
            genesis,
            approval: Vec::new(),
        }
    }

    /// The release of the ticket of `channel`, which stores `effect` and names `operator`.
    pub fn release(
        operator: [u8; 32],
        channel: [u8; 32],
        effect: [u8; 32],
        genesis: [u8; 32],
        token_program: Option<[u8; 32]>,
    ) -> Self {
        Self {
            arm: Arm::Release { token_program },
            operator,
            channel,
            effect,
            genesis,
            approval: Vec::new(),
        }
    }

    pub fn ticket(&self, route: &Route) -> Address {
        pool5_ticket_pda(&route.program.into(), &route.pool_id, &self.channel)
    }

    /// The approval job of `writer`, who pays for and submits the arm, and its digest.
    pub(super) fn job(&self, job: &Job, writer: &Address) -> Result<(Address, [u8; 32]), ChainError> {
        let digest = job.approval_digest()?;
        Ok((mldsa_job_pda(&job.route.program.into(), &digest, writer), digest))
    }

    /// `None` when the job account does not exist, otherwise its state once its
    /// header is this approval's.
    pub(super) fn job_state(
        &self,
        app: &Address,
        writer: &Address,
        digest: &[u8; 32],
        account: Option<&AccountInfoSummary>,
    ) -> Result<Option<u8>, ChainError> {
        let Some(account) = account else {
            return Ok(None);
        };
        let d = &account.data;
        let field = |at: usize| d.get(at..at + 32);
        if account.owner != *app
            || d.get(..8) != Some(&MldsaJobKind::Ledger.disc()[..])
            || field(mldsa_job::OWNER) != Some(writer.as_ref())
            || field(mldsa_job::OPERATOR) != Some(&self.operator[..])
            || field(mldsa_job::RECEIPT_DIGEST) != Some(&digest[..])
            || field(mldsa_job::CLUSTER_GENESIS) != Some(&self.genesis[..])
        {
            return Err(bad("unexpected operator approval job"));
        }
        Ok(d.get(mldsa_job::STATE).copied())
    }

    /// `OPEN_MLDSA_LEDGER_JOB` with the attestation inline: open, write and verify in one
    /// instruction, which leaves the job `ACCEPTED` or `REJECTED`.
    pub(super) fn approval_ix(
        &self,
        job: &Job,
        writer: &Address,
        digest: &[u8; 32],
    ) -> Result<Instruction, ChainError> {
        let att = self.attestation()?;
        let open = ix_open_mldsa_ledger_job_in(
            &job.route.program.into(),
            &self.genesis,
            writer,
            &self.operator.into(),
            digest,
        )
        .ok_or_else(|| bad("approval job needs a cluster genesis"))?;
        ix_verify_mldsa_job(open, &att).ok_or_else(|| bad("approval job"))
    }

    fn attestation(&self) -> Result<PqAttestation, ChainError> {
        if self.approval.len() != PqAttestation::LEN {
            return Err(bad("missing operator approval"));
        }
        PqAttestation::read(&self.approval).ok_or_else(|| bad("operator approval"))
    }

    fn sign(&mut self, key: &ReceiptPqKey, program: [u8; 32], digest: &[u8; 32]) {
        let att = key.attest_ledger_in(&DeploymentDomain::new(program, self.genesis), digest);
        let mut bytes = vec![0; PqAttestation::LEN];
        att.write(&mut bytes);
        self.approval = bytes;
    }

    /// Before the arm: a retained collection creates its ticket, a release spends an
    /// existing one that names this operator and effect.
    pub(super) fn check_ticket(
        &self,
        route: &Route,
        account: Option<&AccountInfoSummary>,
    ) -> Result<(), ChainError> {
        match (self.arm, account) {
            (Arm::Retain, None) => Ok(()),
            (Arm::Retain, Some(_)) => Err(bad("retained ticket already exists")),
            (Arm::Release { .. }, held) => {
                if !self.holds(route, held) {
                    return Err(bad("missing or different retained ticket"));
                }
                Ok(())
            }
        }
    }

    /// After a confirmed arm: a release has closed its ticket. A retained ticket is
    /// this one, or already released by a later spend.
    pub(super) fn check_effect(
        &self,
        route: &Route,
        account: Option<&AccountInfoSummary>,
    ) -> Result<(), ChainError> {
        let consistent = match self.arm {
            Arm::Retain => account.is_none() || self.holds(route, account),
            Arm::Release { .. } => account.is_none(),
        };
        if !consistent {
            return Err(bad("ticket disagrees with confirmation"));
        }
        Ok(())
    }

    fn holds(&self, route: &Route, account: Option<&AccountInfoSummary>) -> bool {
        account
            .filter(|a| a.owner == Address::from(route.program))
            .and_then(|a| Pool5Ticket::unpack(&a.data))
            .is_some_and(|t| {
                t.pool_id == route.pool_id
                    && t.channel == self.channel
                    && t.operator == self.operator
                    && t.effect == self.effect
            })
    }
}

impl Job {
    pub fn ledger(&self) -> Option<&Ledger> {
        self.ledger.as_ref()
    }

    /// A `102` or `118` job: its statement is a PayWord collection.
    pub(super) fn is_payword(&self) -> bool {
        !self.spend
            && !matches!(
                self.ledger,
                Some(Ledger {
                    arm: Arm::Release { .. },
                    ..
                })
            )
    }

    pub(super) fn vk_payload(&self) -> &'static [u8] {
        if self.is_payword() {
            &pool5_payword_d12_vk().0
        } else {
            &pool5_spend_d12_vk().0
        }
    }

    pub(super) fn key_digest(&self) -> [u8; 32] {
        if self.is_payword() {
            sbf_key_digest()
        } else {
            spend_sbf_key_digest()
        }
    }

    pub(super) fn staged(&self) -> Result<Staged, ChainError> {
        if self.is_payword() {
            let (a, root) = self.statement()?;
            return Ok(Staged {
                root,
                pool_root: a.pool_root,
                nullifiers: vec![a.nullifier],
            });
        }
        let (a, root) = self.spend()?;
        Ok(Staged {
            root,
            pool_root: a.pool_root,
            nullifiers: vec![a.nf0, a.nf1],
        })
    }

    /// The spend of a `119` job under the ticket's binding, or of a private
    /// spend (`98`) under the pool's spend binding, and its statements root.
    fn spend(&self) -> Result<(SpendArgs, [u8; 32]), ChainError> {
        let a = SpendArgs::decode(self.args.get(1..).ok_or_else(|| bad("missing opcode"))?)
            .ok_or_else(|| bad("spend arguments"))?;
        let r = self.route;
        if !matches!(self.tier, 1 | 2)
            || a.memo_hash != r.memo_hash
            || self.args != a.encode_bytes()
            || a.nf0 == a.nf1
        {
            return Err(bad("incorrect route, tier or spend"));
        }
        let binding = match (&self.ledger, self.spend) {
            (None, true) => dreggference_wire::pool5::pool5_spend_binding(
                &r.program,
                &r.pool_id,
                &r.recipient,
                &r.recipient_token.unwrap_or_default(),
                a.decimals,
                &a.memo_hash,
            ),
            (Some(l), false) => {
                let Arm::Release { token_program } = l.arm else {
                    return Err(bad("not a ticket release"));
                };
                if r.recipient_token.is_some() != token_program.is_some()
                    || pool5_scope(&r.program, &l.genesis, &r.pool_id) != self.scope
                {
                    return Err(bad("incorrect route, tier or release"));
                }
                ticket_binding(
                    &r.program.into(),
                    &r.pool_id,
                    &l.channel,
                    &r.recipient.into(),
                    r.recipient_token.map(Address::from).as_ref(),
                    a.decimals,
                    &a.memo_hash,
                )
            }
            _ => return Err(bad("not a spend")),
        };
        Ok((a, a.to_public(self.scope, binding).statements_root()))
    }

    /// A `118` job collects in tick mode, into the ticket account, approved in this cluster.
    pub(super) fn check_retain(&self, l: &Ledger, a: &Args) -> Result<(), ChainError> {
        let r = &self.route;
        if l.arm != Arm::Retain
            || l.channel != a.nullifier
            || a.settle_mode != PAYWORD_SETTLE_MODE_TICKS
            || a.payee_proceeds_cm == [0; 32]
            || r.recipient != l.ticket(r).to_bytes()
            || r.recipient_token.is_some()
            || pool5_scope(&r.program, &l.genesis, &r.pool_id) != self.scope
        {
            return Err(bad("incorrect retained collection"));
        }
        Ok(())
    }

    /// The digest the ticket's operator approves for this job.
    pub fn approval_digest(&self) -> Result<[u8; 32], ChainError> {
        let l = self.ledger.as_ref().ok_or_else(|| bad("not a ledger job"))?;
        let root = self.staged()?.root;
        let (program, r) = (Address::from(self.route.program), &self.route);
        Ok(match l.arm {
            Arm::Retain => retain_job_digest(&program, &r.pool_id, &l.channel, &l.effect, &root),
            Arm::Release { .. } => {
                ticket_spend_job_digest(&program, &r.pool_id, &l.channel, &l.effect, &root)
            }
        })
    }

    /// A ledger job carries an approval that verifies over its digest. A
    /// `102` job needs none.
    pub(super) fn check_approval(&self) -> Result<(), ChainError> {
        let Some(l) = &self.ledger else {
            return Ok(());
        };
        let att = l.attestation()?;
        let kind = MldsaJobKind::Ledger;
        let message = kind.attest_message_in(
            &DeploymentDomain::new(self.route.program, l.genesis),
            &self.approval_digest()?,
        );
        if !mldsa44_verify(&att.pk, &message, kind.ctx(), &att.signature) {
            return Err(bad("operator approval does not verify"));
        }
        Ok(())
    }

    /// The instruction that consumes the verified stage, with the root-refresh `suffix`.
    pub(super) fn consumer(
        &self,
        writer: &Address,
        stage: &Address,
        suffix: &[u8],
    ) -> Result<Instruction, ChainError> {
        let r = self.route;
        let (app, verifier) = (Address::from(r.program), Address::from(r.verifier));
        let Some(l) = &self.ledger else {
            if self.spend {
                // A private spend; a native withdrawal pays the route's recipient.
                let (args, _) = self.spend()?;
                let mut ix = ix_spend_pool5_private(
                    &app,
                    writer,
                    &verifier,
                    stage,
                    &r.pool_id,
                    &Address::from(r.recipient),
                    &args,
                    None,
                );
                ix.data.extend_from_slice(suffix);
                return Ok(ix);
            }
            let (args, _) = self.statement()?;
            let mut ix = ix_settle_or_refund_pool5_payword(
                &app,
                writer,
                &verifier,
                stage,
                &r.pool_id,
                &Address::from(r.recipient),
                &args,
                r.recipient_token.map(Address::from).as_ref(),
            );
            ix.data.extend_from_slice(suffix);
            return Ok(ix);
        };
        let operator = Address::from(l.operator);
        let ix = match l.arm {
            Arm::Retain => {
                let (args, _) = self.statement()?;
                ix_retain_pool5_payword(
                    &app, writer, &verifier, stage, &r.pool_id, &operator, &args, suffix, &l.effect,
                )
            }
            Arm::Release { token_program } => {
                let (args, _) = self.spend()?;
                let spl = r
                    .recipient_token
                    .zip(token_program)
                    .map(|(account, program)| (Address::from(account), Address::from(program)));
                ix_spend_pool5_ticket(
                    &app,
                    writer,
                    &verifier,
                    stage,
                    &r.pool_id,
                    &Address::from(r.recipient),
                    &args,
                    suffix,
                    spl.as_ref().map(|(a, p)| (a, p)),
                    &l.channel,
                    &operator,
                )
            }
        };
        Ok(with_job(ix, &app, writer, &self.approval_digest()?))
    }

    /// Prove a retained collection. `route` names the deployment, key account and delivery;
    /// its recipient becomes the ticket account of the collected channel. The job carries no
    /// approval yet: the operator adds it with [`Job::approve_retain`].
    pub fn prove_retain(
        mut route: Route,
        witness: &Pool5PayWordSettleWitness,
        tier: SolanaSecurityTier,
        mut ledger: Ledger,
    ) -> Result<Self, ChainError> {
        let (statement, _) = witness
            .build_statement_and_trace()
            .map_err(|_| bad("retained collection witness"))?;
        if ledger.arm != Arm::Retain || witness.k == 0 {
            return Err(bad("a retained collection is a tick collection"));
        }
        ledger.channel = statement.nf;
        route.recipient = ledger.ticket(&route).to_bytes();
        route.recipient_token = None;
        let mut job = Self::prove(route, witness, tier)?;
        job.ledger = Some(ledger);
        job.staged()?;
        Ok(job)
    }

    /// Prove a private spend (`98`) of `witness` under the pool's spend binding of `route`: its
    /// recipient (a native withdrawal of `pub_out`, or any account when `pub_out` is zero) and
    /// delivery digest. No operator approves it; the proof alone authorizes the spend.
    pub fn prove_spend(
        route: Route,
        witness: &Pool5SpendWitness,
        tier: SolanaSecurityTier,
        decimals: u8,
    ) -> Result<Self, ChainError> {
        if route.recipient_token.is_some() {
            return Err(bad("a private spend here pays native SOL only"));
        }
        let mut w = witness.clone();
        w.binding = dreggference_wire::pool5::pool5_spend_binding(
            &route.program,
            &route.pool_id,
            &route.recipient,
            &[0; 32],
            decimals,
            &route.memo_hash,
        );
        let (p, proof) = prove_spend_sbf(&w, tier).map_err(|e| bad(&format!("spend proof: {e}")))?;
        let args = SpendArgs {
            pool_root: p.pool_root,
            nf0: p.nf0,
            nf1: p.nf1,
            cm_out: p.cm_out,
            pub_asset: p.pub_asset,
            pub_out: p.pub_out,
            memo_hash: route.memo_hash,
            decimals,
        };
        let job = Self {
            route,
            scope: p.pool_scope,
            tier: tier.tag(),
            args: args.encode_bytes().to_vec(),
            proof: proof.proof_bytes,
            ledger: None,
            spend: true,
            prefix: None,
        };
        job.staged()?;
        Ok(job)
    }

    /// The outputs a private spend (`98`) appends, in order.
    pub fn spent_outputs(&self) -> Result<[[u8; 32]; 3], ChainError> {
        Ok(self.spend()?.0.cm_out)
    }

    /// Prove the spend that releases a ticket. `route.recipient` (and `recipient_token`,
    /// with the ledger's token program) receive `pub_out`; an onward purchase has
    /// `pub_out = 0`. The job carries no approval yet: see [`Job::approve_release`].
    pub fn prove_release(
        route: Route,
        witness: &Pool5SpendWitness,
        tier: SolanaSecurityTier,
        decimals: u8,
        ledger: Ledger,
    ) -> Result<Self, ChainError> {
        if !matches!(ledger.arm, Arm::Release { .. }) {
            return Err(bad("not a ticket release"));
        }
        let mut w = witness.clone();
        w.binding = ticket_binding(
            &route.program.into(),
            &route.pool_id,
            &ledger.channel,
            &route.recipient.into(),
            route.recipient_token.map(Address::from).as_ref(),
            decimals,
            &route.memo_hash,
        );
        let (p, proof) = prove_spend_sbf(&w, tier).map_err(|e| bad(&format!("ticket spend proof: {e}")))?;
        let args = SpendArgs {
            pool_root: p.pool_root,
            nf0: p.nf0,
            nf1: p.nf1,
            cm_out: p.cm_out,
            pub_asset: p.pub_asset,
            pub_out: p.pub_out,
            memo_hash: route.memo_hash,
            decimals,
        };
        let job = Self {
            route,
            scope: p.pool_scope,
            tier: tier.tag(),
            args: args.encode_bytes().to_vec(),
            proof: proof.proof_bytes,
            ledger: Some(ledger),
            spend: false,
            prefix: None,
        };
        job.staged()?;
        Ok(job)
    }

    /// The operator's approval of a retained collection: it checks the proof and signs the
    /// digest of the ticket, the effect and the statement.
    pub fn approve_retain(&mut self, key: &ReceiptPqKey) -> Result<(), ChainError> {
        if self.ledger.as_ref().map(|l| l.arm) != Some(Arm::Retain) {
            return Err(bad("not a retained collection"));
        }
        self.verify()?;
        let digest = self.approval_digest()?;
        let program = self.route.program;
        self.ledger.as_mut().unwrap().sign(key, program, &digest);
        Ok(())
    }

    /// The ticket operator's approval of a release. An onward purchase (`pub_out = 0`) is
    /// admitted under the buyer's spending grant first and nothing is signed if the book
    /// refuses it; a withdrawal names no purchase. Returns what is left of the grant's cap.
    pub fn approve_release(
        &mut self,
        key: &ReceiptPqKey,
        book: &mut PurchaseBook,
        onward: Option<Onward<'_>>,
    ) -> Result<Option<u64>, ChainError> {
        self.verify()?;
        let (args, _) = self.spend()?;
        let left = match (args.pub_out, onward) {
            (0, Some(o)) => Some(
                book.admit(o.host, o.buyer, o.agent, o.record, o.purchase, o.tag, o.now_unix_s)
                    .map_err(|e| bad(&format!("onward purchase: {e}")))?,
            ),
            (0, None) => return Err(bad("an onward purchase needs its grant")),
            (_, None) => None,
            (_, Some(_)) => return Err(bad("a withdrawal is not a purchase")),
        };
        let digest = self.approval_digest()?;
        let program = self.route.program;
        self.ledger.as_mut().unwrap().sign(key, program, &digest);
        Ok(left)
    }
}
