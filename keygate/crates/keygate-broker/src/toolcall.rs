//! The tool-call desk: an agent calls a web2 service under a capability it was granted, the broker
//! releases the service's credential into that one request, the notary witnesses the exchange, and
//! the agent gets back a record anyone can check and the response, never the credential.
//!
//! What a call is and when it is admitted is `PanZk.ToolCall` (`dregg_toolcall`). The desk:
//!
//! 1. finds the capability the call names ([`ToolRow`]: a Lean-defined capability, the service row
//!    whose secret fills its credential header, the values of the holes it pins, and the
//!    principal whose grants it honors);
//! 2. checks the agent's presentation: its `AMGRANT1` delegation chain from that principal, its
//!    ML-DSA-44 tag on [`dregg_toolcall::presentation_action`] and the discharges it presents for
//!    the grant's third-party caveats, each tagged by its verifier and not consumed by an earlier
//!    call (`GrantRecord::authorize_ops_discharged`, the one Authmesh verifier), giving the
//!    verified grant and tokens;
//! 3. decides the call with [`dregg_toolcall::call_clause`] against the grant's meter; a refusal is
//!    journaled with its clause and nothing is released; an admitted call consumes the one-shot
//!    keys of the discharges it used;
//! 4. debits the meter, assembles the request ([`dregg_toolcall::render`], the credential and the
//!    hidden slot values as the ranges the notary's seats do not see), appends the `ToolCall`
//!    admission to the audit log (durable, broker-signed) before any upstream effect, and hands the
//!    request to the [`Witness`] with the statement context [`dregg_toolcall::witnessed_context`]
//!    of the call's authorization, so the notary signs the authorization with the exchange;
//! 5. journals the witnessed record and returns it with the receipt and the response.
//!
//! **An operatorless agent's episode** ([`ToolDesk::episode`], `PanZk.ToolCall.Episode`): an agent
//! with no key calls under its own tool grant, which the host that accepted the episode's keeper
//! step answers for. The keeper hands the desk the episode (its thought, mail, canonical prompt
//! and seed) and the agent's pinned plan; the desk computes the calls itself
//! ([`dregg_toolcall::Episode::planned`]), so the keeper chooses none of them, and makes each
//! admitted one as above, in the run [`dregg_toolcall::Episode::run`] names. The desk does not
//! check the keeper step: like the spending slice a host hands a keeper, the grant is the host's
//! to answer for, and a receiver of the sealed episode checks the step itself.
//!
//! The credential exists in this process only: in the vault, in the assembled request (zeroized on
//! drop), and inside the witness's session. A receipt made with only the response's secret
//! disclosed carries the request's private bytes as zeros.

use std::collections::BTreeMap;
use std::sync::Mutex;

use dregg_authmesh::{
    AuthFailure, AuthGrant, ConsumedDischarges, GrantRecord, GrantScope, HostId, PolicyGate, PrincipalGenesis, PrincipalPin, RecordError,
    SignedDischarge,
};
use dregg_mldsa44::MLDSA44_PK_LEN;
use dregg_toolcall::{
    CallAuth, CallRecord, Capability, Clause, Episode, Filled, HoleView, Outcome, RunLengths, SlotFill, ToolPlan, call_clause, presentation_action,
    render, witnessed_context,
};
use keygate_core::audit::AuditEvent;
use keygate_core::proto::{Code, Refusal};

use crate::engine::Broker;

/// A capability the desk serves.
pub struct ToolRow {
    pub capability: Capability,
    /// The service row whose secret (with the row's prefix) fills credential header `0`.
    pub row: String,
    /// The values of the holes the capability pins (a system prompt), by hole.
    pub pinned: BTreeMap<u64, Vec<u8>>,
    /// Whose grants this capability honors.
    pub owner: Owner,
}

/// Whose grants a capability honors: the account's owner, the root of every grant presented for
/// it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Owner {
    /// A principal with a key: an agent presents a delegation chain from it and tags the call.
    Principal(PrincipalPin),
    /// An operatorless agent: the account is its own and it calls only in its episodes, under its
    /// own tool grant ([`ToolDesk::episode`]).
    Agent(u64),
}

/// What a witness returns for one exchange.
pub struct Witnessed {
    /// The notary's receipt (`pqtlsn-receipt`), with the response's secret disclosed and the
    /// request's not.
    pub receipt: Vec<u8>,
    /// The statement the seats signed.
    pub statement: Vec<u8>,
    /// The response as the server sent it.
    pub response: Vec<u8>,
    /// The same session's receipt with both traffic secrets disclosed: it opens the request, the
    /// credential included, so it never leaves the broker. It is the witness of the call's
    /// certificate (`PanZk.WitnessedCall`), which the broker proves.
    pub sealed: Vec<u8>,
}

/// What the broker keeps of a witnessed call to prove its certificate from: the session's receipt
/// with both traffic secrets disclosed (it opens the credential, so it never leaves the broker) and
/// the request's run lengths, which with the capability and the slot views fix the request's
/// layout blocks (`dregg_toolcall::layout_blocks`).
#[derive(Clone)]
pub struct Sealed {
    pub receipt: Vec<u8>,
    pub lengths: RunLengths,
}

/// Makes one request to a server with a notary witnessing it, the statement carrying `context`.
/// The request's private ranges are bytes no seat sees.
pub trait Witness: Send + Sync {
    fn witness(&self, server: &str, request: &Filled, context: [u8; 32]) -> Result<Witnessed, String>;
}

/// An agent's presentation of its grant.
pub struct Presented {
    /// The delegation chain from the capability's owner to the agent.
    pub grant: GrantRecord,
    /// The agent's ML-DSA-44 verifying key: its principal is the chain's last holder.
    pub agent_key: [u8; MLDSA44_PK_LEN],
    /// The agent's tag on the Authmesh presentation of [`dregg_toolcall::presentation_action`]
    /// with `discharges` (`GrantRecord::presentation_message_discharged`).
    pub tag: Vec<u8>,
    /// The discharges presented for the grant's third-party caveats, each tagged by its verifier.
    pub discharges: Vec<SignedDischarge>,
    /// The ML-DSA-44 keys of those verifiers: each is the principal its bytes name.
    pub verifier_keys: Vec<[u8; MLDSA44_PK_LEN]>,
}

/// One call as an agent asks for it.
pub struct ToolRequest {
    pub presented: Presented,
    /// [`Capability::digest`] of the capability.
    pub capability: [u8; 32],
    pub slots: Vec<SlotFill>,
    /// Where the call sits in the agent's run of witnessed calls (`PanZk.WitnessedCall.Run`).
    pub run: [u8; 32],
    pub index: u64,
    pub prev: [u8; 32],
}

/// What the desk returns for a call.
pub struct ToolAnswer {
    pub record: CallRecord,
    /// The notary's receipt, for a witnessed call.
    pub receipt: Option<Vec<u8>>,
    /// The server's response, for a witnessed call.
    pub response: Option<Vec<u8>>,
}

/// The desk: the broker that holds the credentials, its deployment's host id, the capabilities it
/// serves, each grant's meter, the journal of calls and the witness.
pub struct ToolDesk {
    broker: Broker,
    host: HostId,
    tools: BTreeMap<[u8; 32], ToolRow>,
    meters: Mutex<BTreeMap<[u8; 32], u64>>,
    journal: Mutex<Vec<CallRecord>>,
    /// What the prover keeps of each witnessed call, by record digest.
    sealed: Mutex<BTreeMap<[u8; 32], Sealed>>,
    /// The one-shot discharge keys admitted calls used.
    consumed: Mutex<ConsumedDischarges>,
    witness: Box<dyn Witness>,
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

impl ToolDesk {
    pub fn new(broker: Broker, host: HostId, witness: Box<dyn Witness>) -> Self {
        ToolDesk {
            broker,
            host,
            tools: BTreeMap::new(),
            meters: Mutex::new(BTreeMap::new()),
            journal: Mutex::new(Vec::new()),
            sealed: Mutex::new(BTreeMap::new()),
            consumed: Mutex::new(ConsumedDischarges::default()),
            witness,
        }
    }

    /// Serve a capability. A second capability with the same Authmesh object is refused: a grant on
    /// that object would cover both.
    pub fn register(&mut self, row: ToolRow) -> Result<[u8; 32], Refusal> {
        let digest = row.capability.digest();
        if row.capability.op().is_none() {
            return Err(Refusal::new(Code::BadRequest, "the capability's method has no operation bit"));
        }
        if self.tools.values().any(|t| t.capability.object() == row.capability.object()) {
            return Err(Refusal::new(Code::BadRequest, "another capability has this object"));
        }
        self.tools.insert(digest, row);
        Ok(digest)
    }

    /// What the broker keeps of the witnessed call whose record has digest `record`: the witness
    /// it proves the call's certificate from. Its receipt opens the credential.
    pub fn sealed(&self, record: &[u8; 32]) -> Option<Sealed> {
        self.sealed.lock().unwrap_or_else(|p| p.into_inner()).get(record).cloned()
    }

    /// The journal: one record per call, refused calls included, in order.
    pub fn journal(&self) -> Vec<CallRecord> {
        self.journal.lock().unwrap_or_else(|p| p.into_inner()).clone()
    }

    fn meter_key(grant: &AuthGrant) -> [u8; 32] {
        dregg_toolcall::keccak(b"toolcall/meter/v1", &grant.bytes())
    }

    fn finish(&self, record: CallRecord, statement: Option<&[u8]>) -> CallRecord {
        let clause = match &record.outcome {
            Outcome::Refused(c) => Some(c.code()),
            Outcome::Witnessed { .. } => None,
        };
        let statement = statement.map(|s| hex(&dregg_toolcall::keccak(b"", s)));
        // A trailing record: the outcome is in the journal; its signature lands with the next
        // durable append.
        let _ = self.broker.audit_log().append_trailing(&AuditEvent::ToolCallEnd {
            agent: &format!("{:016x}", record.auth.agent),
            record: &hex(&record.digest()),
            statement: statement.as_deref(),
            clause,
            failed: None,
        });
        self.journal.lock().unwrap_or_else(|p| p.into_inner()).push(record.clone());
        record
    }

    fn refuse(&self, auth: CallAuth, clause: Clause) -> ToolAnswer {
        ToolAnswer { record: self.finish(CallRecord { auth, outcome: Outcome::Refused(clause) }, None), receipt: None, response: None }
    }

    /// **One call.** Refusals are records with their clause; an error is a call that was admitted
    /// and audited but whose exchange failed (its meter debit is returned).
    pub fn call(&self, req: ToolRequest, era: u64) -> Result<ToolAnswer, Refusal> {
        let args: Vec<(Vec<u8>, HoleView)> = req.slots.iter().map(|s| (s.name.clone(), s.view.clone())).collect();
        let agent = PrincipalGenesis::of_key(&req.presented.agent_key).id();
        let claimed_root = req.presented.grant.root().unwrap_or(0);
        let tip = req.presented.grant.tip(claimed_root);
        let spent_of = |g: &AuthGrant| *self.meters.lock().unwrap_or_else(|p| p.into_inner()).get(&Self::meter_key(g)).unwrap_or(&0);
        let presented_tokens = req.presented.discharges.iter().map(|d| d.token).collect();
        let mut auth = CallAuth {
            agent,
            root: claimed_root,
            grant: tip.clone(),
            discharges: presented_tokens,
            capability: req.capability,
            args: args.clone(),
            spent: spent_of(&tip),
            era,
        };

        let Some(tool) = self.tools.get(&req.capability) else {
            return Ok(self.refuse(auth, Clause::Capability));
        };
        let cap = &tool.capability;
        let bit = cap.op().expect("registered capabilities have a method bit");
        let Owner::Principal(owner_pin) = &tool.owner else {
            // An operatorless agent's account is called in its episodes only.
            return Ok(self.refuse(auth, Clause::Presentation));
        };
        let owner = u64::from_le_bytes(owner_pin[..8].try_into().expect("eight bytes"));
        auth.root = owner;
        let action = presentation_action(&req.capability, &args, &req.run, req.index, &req.prev);
        let presented = &req.presented;
        let verifier_keys: Vec<&[u8; MLDSA44_PK_LEN]> = presented.verifier_keys.iter().collect();
        let authorized = {
            let consumed = self.consumed.lock().unwrap_or_else(|p| p.into_inner());
            presented.grant.authorize_ops_discharged(
                &self.host,
                owner_pin,
                &presented.agent_key,
                cap.object(),
                1 << bit,
                action,
                &presented.tag,
                era,
                &presented.discharges,
                &verifier_keys,
                &consumed,
            )
        };
        let mut verified = None;
        match authorized {
            Ok(ctx) => {
                auth.grant = ctx.grant().clone();
                auth.discharges = ctx.discharges().to_vec();
                verified = Some(ctx);
            }
            // The chain and the tag verified; the grant does not cover the call. `call_clause`
            // names which clause.
            Err(RecordError::NotGranted) => auth.grant = presented.grant.tip(owner),
            Err(RecordError::Auth(AuthFailure::GrantExpired)) => return Ok(self.refuse(auth, Clause::Expired)),
            Err(_) => return Ok(self.refuse(auth, Clause::Presentation)),
        }
        auth.spent = spent_of(&auth.grant);
        if let Err(clause) = call_clause(cap, &auth) {
            return Ok(self.refuse(auth, clause));
        }
        // Admitted: consume the discharges the call used, once (a concurrent call with the same
        // token finds it consumed). Without discharges a grant the gate refused fails a spend
        // clause first; with them, the gate also refuses a presented token the call does not use.
        let Some(ctx) = &verified else {
            return Ok(self.refuse(auth, Clause::Caveat));
        };
        let gate = PolicyGate { root: owner, scope: GrantScope::on(cap.object()), required_ops_mask: 1 << bit, max_era: u64::MAX };
        if !self.consumed.lock().unwrap_or_else(|p| p.into_inner()).admit(&gate, ctx, cap.object()) {
            return Ok(self.refuse(auth, Clause::Caveat));
        }

        Ok(self.release(tool, auth, &req.slots, req.run, req.index, req.prev)?.unwrap_or_else(|auth| self.refuse(auth, Clause::Budget)))
    }

    /// Make an admitted call: debit the meter, assemble the request, audit, witness it at `index`
    /// of run `run` after the call named `prev`, journal the record. `Err(auth)` inside: another
    /// call under the same grant moved the meter between the decision and now, and nothing was
    /// done.
    #[allow(clippy::too_many_arguments)]
    fn release(&self, tool: &ToolRow, auth: CallAuth, slots: &[SlotFill], run: [u8; 32], index: u64, prev: [u8; 32])
        -> Result<Result<ToolAnswer, CallAuth>, Refusal> {
        let cap = &tool.capability;
        let agent = auth.agent;
        // Admitted: debit the meter (the price fits, `callClause_eq_none_iff`).
        let key = Self::meter_key(&auth.grant);
        {
            let mut meters = self.meters.lock().unwrap_or_else(|p| p.into_inner());
            let mut meter = dregg_authmesh::Meter::at(*meters.get(&key).unwrap_or(&0));
            if meter.spent() != auth.spent || !meter.charge_within(auth.grant.cap, cap.price) {
                // Another call under the same grant moved the meter between the decision and now.
                drop(meters);
                return Ok(Err(auth));
            }
            meters.insert(key, meter.spent());
        }
        let refund = || {
            let mut meters = self.meters.lock().unwrap_or_else(|p| p.into_inner());
            if let Some(m) = meters.get_mut(&key) {
                *m -= cap.price;
            }
        };

        let (credential, generation) = match self.broker.service_credential(&tool.row) {
            Ok(c) => c,
            Err(e) => {
                refund();
                return Err(e);
            }
        };
        let pinned = |i: u64| tool.pinned.get(&i).cloned();
        let filled = match render(cap, slots, &pinned, &|i| (i == 0).then(|| credential.clone())) {
            Ok(f) => f,
            Err(e) => {
                refund();
                return Err(Refusal::new(Code::Internal, format!("the capability's request cannot be assembled: {e:?}")));
            }
        };
        drop(credential);
        let context = witnessed_context(&run, index, &prev, &auth.digest());
        let server = String::from_utf8_lossy(&cap.server).into_owned();

        // Audit before effect.
        if let Err(e) = self.broker.audit_log().append(&AuditEvent::ToolCall {
            agent: &format!("{agent:016x}"),
            row: &tool.row,
            capability: &hex(&auth.capability),
            auth: &hex(&auth.digest()),
            context: &hex(&context),
            generation,
            request_bytes: filled.text.len(),
        }) {
            refund();
            return Err(Refusal::new(Code::AuditFailed, e.to_string()));
        }
        let witnessed = match self.witness.witness(&server, &filled, context) {
            Ok(w) => w,
            Err(why) => {
                refund();
                let _ = self.broker.audit_log().append_trailing(&AuditEvent::ToolCallEnd {
                    agent: &format!("{agent:016x}"),
                    record: &hex(&auth.digest()),
                    statement: None,
                    clause: None,
                    failed: Some(&why),
                });
                return Err(Refusal::new(Code::UpstreamFailed, why));
            }
        };
        let lengths = filled.lengths.clone();
        drop(filled);
        let record = CallRecord {
            auth,
            outcome: Outcome::Witnessed { statement: witnessed.statement.clone(), run, index, prev },
        };
        let record = self.finish(record, Some(&witnessed.statement));
        self.sealed.lock().unwrap_or_else(|p| p.into_inner()).insert(record.digest(), Sealed { receipt: witnessed.sealed, lengths });
        Ok(Ok(ToolAnswer { record, receipt: Some(witnessed.receipt), response: Some(witnessed.response) }))
    }

    /// **An operatorless agent's episode.** `plan` is the agent's pinned plan and `episode` the
    /// episode its host accepted. The calls are [`Episode::planned`]: a refused one is journaled
    /// with its clause, an admitted one is made at the next place of the episode's run. The
    /// meter of the agent's grant must stand at `episode.start`, and the desk must serve every
    /// capability the calls name as the agent's own; otherwise nothing is done.
    pub fn episode(&self, plan: &ToolPlan, episode: &Episode) -> Result<Vec<ToolAnswer>, Refusal> {
        let grant = plan.grant(episode.agent, episode.epoch);
        if !grant.attenuates(&AuthGrant::own(episode.agent)) {
            return Err(Refusal::new(Code::BadRequest, "the plan's grant is not the agent's own"));
        }
        let planned = episode.planned(plan);
        for p in &planned {
            if !self.tools.get(&p.auth.capability).is_some_and(|t| t.owner == Owner::Agent(episode.agent)) {
                return Err(Refusal::new(Code::UnknownRow, format!("no capability {} of agent {:016x}", hex(&p.auth.capability), episode.agent)));
            }
        }
        let spent = *self.meters.lock().unwrap_or_else(|p| p.into_inner()).get(&Self::meter_key(&grant)).unwrap_or(&0);
        if spent != episode.start {
            return Err(Refusal::new(Code::BadRequest, format!("the episode starts at meter {}, the agent's grant stands at {spent}", episode.start)));
        }
        let run = episode.run();
        let (mut index, mut prev) = (0u64, [0u8; 32]);
        let mut answers = Vec::with_capacity(planned.len());
        for p in planned {
            let tool = &self.tools[&p.auth.capability];
            if let Err(clause) = p.clause {
                answers.push(self.refuse(p.auth, clause));
                continue;
            }
            let slots: Vec<SlotFill> = p
                .auth
                .args
                .iter()
                .map(|(name, view)| {
                    let HoleView::Shown(value) = view else { unreachable!("an episode's values are shown") };
                    SlotFill { name: name.clone(), value: value.clone(), view: view.clone() }
                })
                .collect();
            let answer = self.release(tool, p.auth, &slots, run, index, prev)?
                .map_err(|_| Refusal::new(Code::BadRequest, "another call moved the agent's meter during its episode"))?;
            let Outcome::Witnessed { statement, .. } = &answer.record.outcome else { unreachable!("release witnesses") };
            prev = dregg_toolcall::keccak(b"", statement);
            index += 1;
            answers.push(answer);
        }
        Ok(answers)
    }
}
