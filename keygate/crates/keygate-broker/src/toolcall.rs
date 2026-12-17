//! The tool-call desk: an agent calls a web2 service under a capability it was granted, the broker
//! releases the service's credential into that one request, the notary witnesses the exchange, and
//! the agent gets back a record anyone can check and the response, never the credential.
//!
//! What a call is and when it is admitted is `PanZk.ToolCall` (`dregg_toolcall`). The desk:
//!
//! 1. finds the capability the call names ([`ToolRow`]: a Lean-defined capability, the service row
//!    whose secret fills its credential header, the values of the holes it pins, and the
//!    principal whose grants it honors);
//! 2. checks the agent's presentation: its `AMGRANT1` delegation chain from that principal and its
//!    ML-DSA-44 tag on [`dregg_toolcall::presentation_action`] (`GrantRecord::authorize_ops`, the one Authmesh
//!    verifier), giving the verified grant;
//! 3. decides the call with [`dregg_toolcall::call_clause`] against the grant's meter; a refusal is
//!    journaled with its clause and nothing is released;
//! 4. debits the meter, assembles the request ([`dregg_toolcall::render`], the credential and the
//!    hidden slot values as the ranges the notary's seats do not see), appends the `ToolCall`
//!    admission to the audit log (durable, broker-signed) before any upstream effect, and hands the
//!    request to the [`Witness`] with the statement context [`dregg_toolcall::witnessed_context`]
//!    of the call's authorization, so the notary signs the authorization with the exchange;
//! 5. journals the witnessed record and returns it with the receipt and the response.
//!
//! The credential exists in this process only: in the vault, in the assembled request (zeroized on
//! drop), and inside the witness's session. A receipt made with only the response's secret
//! disclosed carries the request's private bytes as zeros.

use std::collections::BTreeMap;
use std::sync::Mutex;

use dregg_authmesh::{AuthFailure, AuthGrant, GrantRecord, HostId, PrincipalGenesis, PrincipalPin, RecordError};
use dregg_mldsa44::MLDSA44_PK_LEN;
use dregg_toolcall::{CallAuth, CallRecord, Capability, Clause, Filled, HoleView, Outcome, SlotFill, call_clause, presentation_action, render, witnessed_context};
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
    /// The principal whose grants this capability honors: the account's owner.
    pub owner: PrincipalPin,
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
    /// The agent's tag on the Authmesh presentation of [`dregg_toolcall::presentation_action`].
    pub tag: Vec<u8>,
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
    /// Each witnessed call's fully disclosed receipt, by record digest: the prover's witness.
    sealed: Mutex<BTreeMap<[u8; 32], Vec<u8>>>,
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

    /// The fully disclosed receipt of the witnessed call whose record has digest `record`: the
    /// witness the broker proves the call's certificate from. It opens the credential.
    pub fn sealed_receipt(&self, record: &[u8; 32]) -> Option<Vec<u8>> {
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
        let mut auth = CallAuth { agent, root: claimed_root, grant: tip.clone(), capability: req.capability, args: args.clone(), spent: spent_of(&tip), era };

        let Some(tool) = self.tools.get(&req.capability) else {
            return Ok(self.refuse(auth, Clause::Capability));
        };
        let cap = &tool.capability;
        let bit = cap.op().expect("registered capabilities have a method bit");
        let owner = u64::from_le_bytes(tool.owner[..8].try_into().expect("eight bytes"));
        auth.root = owner;
        let action = presentation_action(&req.capability, &args, &req.run, req.index, &req.prev);
        let presented = &req.presented;
        match presented.grant.authorize_ops(&self.host, &tool.owner, &presented.agent_key, cap.object(), 1 << bit, action, &presented.tag, era) {
            Ok(ctx) => auth.grant = ctx.grant().clone(),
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

        // Admitted: debit the meter (the price fits, `callClause_eq_none_iff`).
        let key = Self::meter_key(&auth.grant);
        {
            let mut meters = self.meters.lock().unwrap_or_else(|p| p.into_inner());
            let mut meter = dregg_authmesh::Meter::at(*meters.get(&key).unwrap_or(&0));
            if meter.spent() != auth.spent || !meter.charge_within(auth.grant.cap, cap.price) {
                // Another call under the same grant moved the meter between the decision and now.
                drop(meters);
                return Ok(self.refuse(auth, Clause::Budget));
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
        let filled = match render(cap, &req.slots, &pinned, &|i| (i == 0).then(|| credential.clone())) {
            Ok(f) => f,
            Err(e) => {
                refund();
                return Err(Refusal::new(Code::Internal, format!("the capability's request cannot be assembled: {e:?}")));
            }
        };
        drop(credential);
        let context = witnessed_context(&req.run, req.index, &req.prev, &auth.digest());
        let server = String::from_utf8_lossy(&cap.server).into_owned();

        // Audit before effect.
        if let Err(e) = self.broker.audit_log().append(&AuditEvent::ToolCall {
            agent: &format!("{agent:016x}"),
            row: &tool.row,
            capability: &hex(&req.capability),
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
        drop(filled);
        let record = CallRecord {
            auth,
            outcome: Outcome::Witnessed { statement: witnessed.statement.clone(), run: req.run, index: req.index, prev: req.prev },
        };
        let record = self.finish(record, Some(&witnessed.statement));
        self.sealed.lock().unwrap_or_else(|p| p.into_inner()).insert(record.digest(), witnessed.sealed);
        Ok(ToolAnswer { record, receipt: Some(witnessed.receipt), response: Some(witnessed.response) })
    }
}
