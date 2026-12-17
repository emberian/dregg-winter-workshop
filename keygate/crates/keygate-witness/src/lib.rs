//! A pqtlsn notary under keygate's tool-call desk, and the check a receiver runs on what the desk
//! returns.
//!
//! [`PqtlsnWitness`] is a [`keygate_broker::toolcall::Witness`]: the broker is the pqtlsn prover. It
//! sends the request the desk assembled, its private ranges (the credential, the hidden slot
//! values) bytes no seat sees, with the statement's `context` the desk computed from the call's
//! authorization, and returns the receipt with only `SATS_0` disclosed: anyone holding it reads the
//! response, and the request's private bytes stay zero in it.
//!
//! [`verify_call`] is what a receiver who trusts none of the agent and the broker's word about the
//! call checks, natively:
//!
//! * the agent's presentation: the `AMGRANT1` chain from the capability's owner (pinned) to the
//!   agent, and the agent's ML-DSA-44 tag on the call's presentation action (the one Authmesh
//!   verifier), ending in the record's grant;
//! * the admission: `dregg_toolcall::call_clause` of the record admits it (`callClause`, whose
//!   spend clauses are the compiled `spendClause64`);
//! * the notary: the receipt verifies under the pinned seat keys
//!   (`panzk_zktls::pqtlsn_receipt::verify_receipt`) and its certificate chain to the receiver's
//!   roots; the statement is the record's, for the capability's server, and its `context` is
//!   `Run.context` of the record's run, position, previous call and authorization digest;
//! * the request: the template every seat checked is the capability's request for the record's
//!   slot views (`dregg_toolcall::check_template`: every public byte, the private ranges exactly
//!   the credential and the hidden values).
//!
//! What is not checked here, and what it rests on: that the server's answer is the server's rests
//! on fewer than `threshold` seats deviating and on the WebPKI key of the name; that the broker
//! released the credential into no other request is the broker's (its signed audit log records
//! each release); the hidden values' meaning is the witnessed-call proof's
//! (`PanZk.WitnessedCall`), which this check does not run.

use std::net::TcpStream;
use std::sync::{Arc, Mutex};
use std::thread::JoinHandle;

use dregg_authmesh::{GrantRecord, HostId, PrincipalGenesis, PrincipalPin};
use dregg_mldsa44::MLDSA44_PK_LEN;
use dregg_toolcall::{CallRecord, Capability, Filled, Outcome, call_clause, check_template, presentation_action, witnessed_context};
use keygate_broker::toolcall::{Witness, Witnessed};
use panzk_zktls::pqtlsn_receipt::{verify_chain, verify_receipt};
use pqtlsn_crypto::keccak::sha3_256;
use pqtlsn_crypto::tls13::{CipherSuite, NamedGroup};
use pqtlsn_mpc::notarize::{Request, Timing, notarize};
use pqtlsn_mpc::receipt::{Disclose, Receipt, ReceiptExt};
use pqtlsn_mpc::session::{Config, Engine, Mode, Session};
use pqtlsn_tls::flight::FlightPolicy;
use pqtlsn_tls::webpki::{P256CaPolicy, Roots};

/// A notary session per call, with the seats in this process (a two-party session of pqtlsn's
/// authenticated engine). `connect` opens the TCP connection to a server name; `roots` are the
/// trust anchors the session checks the server's chain against.
pub struct PqtlsnWitness {
    pub connect: Box<dyn Fn(&str) -> std::io::Result<TcpStream> + Send + Sync>,
    pub roots: Vec<Vec<u8>>,
    pub now_unix: Box<dyn Fn() -> u64 + Send + Sync>,
}

impl PqtlsnWitness {
    /// The SHA3-256 pins of the seat keys of a receipt this witness made (what a receiver pins).
    pub fn pins(receipt: &[u8]) -> Result<Vec<[u8; 32]>, String> {
        let r = pqtlsn_wire::receipt::Receipt::from_bytes(receipt).map_err(|e| format!("{e:?}"))?;
        Ok(r.seat_keys.iter().map(|k| sha3_256(k)).collect())
    }
}

impl Witness for PqtlsnWitness {
    fn witness(&self, server: &str, request: &Filled, context: [u8; 32]) -> Result<Witnessed, String> {
        let policy = FlightPolicy {
            server_name: server.into(),
            alpn_protocols: vec![b"http/1.1".to_vec()],
            now_unix: (self.now_unix)(),
            p256_ca_policy: P256CaPolicy::ReportOnly,
            roots: Roots::Custom(self.roots.clone()),
        };
        let mut cfg = Config::new(NamedGroup::X25519MlKem768, CipherSuite::ChaCha20Poly1305Sha256, Mode::TwoParty);
        cfg.engine = Engine::Authenticated;
        cfg.max_request_len = request.text.len();
        cfg.context = context;
        let mut session = Session::new(cfg, policy).map_err(|e| format!("session: {e}"))?;
        let mut tcp = (self.connect)(server).map_err(|e| format!("connect {server}: {e}"))?;
        let n = notarize(&mut session, &mut tcp, server, &[Request::new(&request.text, &request.private)], Timing::default())
            .map_err(|e| format!("notarize: {e}"))?;
        let seat_keys = session.seat_keys();
        let receipt = Receipt::new(&n, seat_keys.clone(), Disclose::RESPONSE).to_bytes();
        let sealed = Receipt::new(&n, seat_keys, Disclose::ALL).to_bytes();
        let pins = Self::pins(&receipt)?;
        let v = verify_receipt(&receipt, &pins).map_err(|e| format!("the receipt does not verify: {e:?}"))?;
        Ok(Witnessed { receipt, statement: v.statement_bytes, response: n.response_plaintext, sealed })
    }
}

/// A stand-in for a web2 service: pqtlsn-test-support's offline TLS 1.3 server, one per
/// connection, answering for one host name under one test root with fixed HTTP bytes. What each
/// server read is kept ([`StandIn::seen`]).
pub struct StandIn {
    pub host: String,
    pub root: Vec<u8>,
    leaf: Vec<u8>,
    key: Vec<u8>,
    response: &'static [u8],
    seen: Arc<Mutex<Vec<JoinHandle<pqtlsn_test_support::server::Seen>>>>,
}

impl StandIn {
    pub fn new(host: &str, response: &'static [u8]) -> Self {
        let (pki, key) = pqtlsn_test_support::server::pki_named(host);
        StandIn { host: host.into(), root: pki.root_der.clone(), leaf: pki.leaf_der().to_vec(), key, response, seen: Arc::default() }
    }

    /// Connect to a fresh server for this host; any other name is refused.
    pub fn connector(&self) -> impl Fn(&str) -> std::io::Result<TcpStream> + Send + Sync + 'static {
        use pqtlsn_test_support::server::{pki_from_der, serve_shaped, ServerFault, Shape};
        let (host, root, leaf, key, response, seen) =
            (self.host.clone(), self.root.clone(), self.leaf.clone(), self.key.clone(), self.response, self.seen.clone());
        move |server: &str| {
            if server != host {
                return Err(std::io::Error::new(std::io::ErrorKind::NotFound, format!("no stand-in answers for {server}")));
            }
            let pki = pki_from_der(root.clone(), leaf.clone(), &key);
            let (port, h) = serve_shaped(pki, NamedGroup::X25519MlKem768, CipherSuite::ChaCha20Poly1305Sha256, ServerFault::None, Shape::Bytes(response));
            seen.lock().unwrap_or_else(|p| p.into_inner()).push(h);
            TcpStream::connect(("127.0.0.1", port))
        }
    }

    /// The requests the servers read so far, in order (each server's thread is joined).
    pub fn seen(&self) -> Vec<pqtlsn_test_support::server::Seen> {
        let handles: Vec<_> = self.seen.lock().unwrap_or_else(|p| p.into_inner()).drain(..).collect();
        handles.into_iter().filter_map(|h| h.join().ok()).collect()
    }
}

/// Why a receiver does not accept a call.
#[derive(Debug, PartialEq, Eq)]
pub enum Rejected {
    /// The chain or the agent's tag does not verify, or ends in another grant than the record's.
    Presentation(String),
    /// The record's admission does not hold, or a refusal names another clause than its own.
    Clause(String),
    /// The receipt, its chain, its statement or its context is not the record's.
    Receipt(String),
    /// The notarized request is not the capability's for the record's slot views.
    Request(String),
}

/// What a receiver is given for one call.
pub struct Evidence<'a> {
    pub record: &'a CallRecord,
    pub capability: &'a Capability,
    pub grant: &'a GrantRecord,
    pub agent_key: &'a [u8; MLDSA44_PK_LEN],
    pub tag: &'a [u8],
    /// The notary's receipt, for a witnessed record.
    pub receipt: Option<&'a [u8]>,
}

/// What a receiver pins: the deployment's host id, the capability owner's principal, the notary
/// seats' key digests and the roots it trusts for server names.
pub struct Pins<'a> {
    pub host: &'a HostId,
    pub owner: &'a PrincipalPin,
    pub seats: &'a [[u8; 32]],
    pub roots: &'a [Vec<u8>],
}

/// **The receiver's check of one call** (module docs). For a witnessed record, the call was made
/// under the agent's grant as the record says; for a refused one, the refusal is the clause
/// `callClause` names for the record.
pub fn verify_call(e: &Evidence<'_>, p: &Pins<'_>) -> Result<(), Rejected> {
    let a = &e.record.auth;
    if a.capability != e.capability.digest() {
        return Err(Rejected::Clause("the record names another capability".into()));
    }
    let (run, index, prev) = match &e.record.outcome {
        Outcome::Witnessed { run, index, prev, .. } => (*run, *index, *prev),
        Outcome::Refused(clause) => {
            return match call_clause(e.capability, a) {
                Err(c) if c == *clause => Ok(()),
                other => Err(Rejected::Clause(format!("the record says {clause}, the admission says {other:?}"))),
            };
        }
    };
    // The presentation: chain and tag, under the pinned owner, ending in the record's grant.
    if PrincipalGenesis::of_key(e.agent_key).id() != a.agent {
        return Err(Rejected::Presentation("the agent key is not the record's agent".into()));
    }
    let bit = e.capability.op().ok_or_else(|| Rejected::Clause("the capability has no method bit".into()))?;
    let action = presentation_action(&a.capability, &a.args, &run, index, &prev);
    let ctx = e
        .grant
        .authorize_ops(p.host, p.owner, e.agent_key, e.capability.object(), 1 << bit, action, e.tag, a.era)
        .map_err(|r| Rejected::Presentation(format!("{r:?}")))?;
    if *ctx.grant() != a.grant || ctx.grant().root != a.root {
        return Err(Rejected::Presentation("the verified grant is not the record's".into()));
    }
    call_clause(e.capability, a).map_err(|c| Rejected::Clause(c.to_string()))?;
    // The notary.
    let receipt = e.receipt.ok_or_else(|| Rejected::Receipt("a witnessed record comes with its receipt".into()))?;
    let v = verify_receipt(receipt, p.seats).map_err(|r| Rejected::Receipt(format!("{r:?}")))?;
    verify_chain(&v, p.roots).map_err(|r| Rejected::Receipt(format!("{r:?}")))?;
    let Outcome::Witnessed { statement, .. } = &e.record.outcome else { unreachable!("matched above") };
    if v.statement_bytes != *statement {
        return Err(Rejected::Receipt("the receipt's statement is not the record's".into()));
    }
    if v.server_name != e.capability.server {
        return Err(Rejected::Receipt("the statement names another server".into()));
    }
    if v.statement.core.context != witnessed_context(&run, index, &prev, &a.digest()) {
        return Err(Rejected::Receipt("the statement's context is not this call's".into()));
    }
    // The request every seat checked.
    let [t] = v.requests.as_slice() else {
        return Err(Rejected::Request("a call is one request".into()));
    };
    check_template(e.capability, &a.args, &t.text, &t.private).map_err(|m| Rejected::Request(format!("{m:?}")))
}
