// SPDX-License-Identifier: AGPL-3.0-or-later
//! `POST /v1/lab/grants/step`: Authmesh grants on a bench, decided by [`dregg_authmesh`].
//!
//! The caller of this route holds a delegation chain as JSON and sends it whole with each
//! request. The lab plays a fixed cast of principals (`you`, `agent`, `helper`, `visitor`),
//! each an ML-DSA-44 key whose principal id is [`PrincipalGenesis::of_key`] of its public key,
//! and it signs for whichever of them acts. What decides is what a deployment's verifier
//! holds: the verifying keys a [`GrantRecord`] carries, the era, and one budget [`Meter`] per
//! presented grant. Every decision is the crate's: [`AuthGrant::attenuates`] for a new link,
//! [`Verifier::authorize`] for a call, then [`AuthCtx::acts_for_on`] for the operation and
//! [`Meter::debit`] for the amount.
//!
//! Actions (`"action"`):
//! - `status`: the cast, the era, the vocabulary of the bench and the lab's receipt key.
//! - `delegate` (`root`, `chain`, `child`, optional `sign_anyway`): the holder of the chain's
//!   last grant signs a link to `child`. A link from the root's own authority is a mint, a
//!   link whose holder is the agent hands the grant to the agent, any other narrows it. When
//!   `child` does not attenuate the grant above it the reply names the clauses it widens and
//!   carries no link, unless `sign_anyway` is set: then the link is signed as asked, and a
//!   later `call` shows what the verifier makes of it.
//! - `call` (`root`, `chain`, `caller`, `target`, `op`, `amount`): `caller` signs a
//!   presentation of the chain to do operation bit `op` on `target`, spending `amount` units.
//!   The reply is the verifier's answer, and for an accepted call the meter's new reading.
//! - `advance_era`: the lab's era moves forward by one.
//! - `reset`: era zero, every meter empty, a new turn log.
//!
//! Every action is a turn of the bench's log, accepted or refused, and its reply carries the
//! turn's receipt: `digest = digest50("dregg.lab.grants.turn.v1", prev || seq || kind ||
//! request || verdict)` and the lab's ML-DSA-44 signature on it under context
//! [`TURN_CONTEXT`], so a receipt names the turn before it and a reader holding the receipt
//! key checks each one. In a grant, `root` and `holder` are cast handles (`1`..`4`, exact in
//! JSON); the record the verifier reads (`record_hex`, `AMGRANT2`) carries the 64-bit
//! principal ids and the keys that signed each link. A tool is the object named by its compact
//! index (`ObjectName::index`) in the bench's bushel.

use std::collections::BTreeMap;
use std::sync::{Mutex, MutexGuard, OnceLock};

use dregg_authmesh::{
    digest50, words_bytes, AuthFailure, AuthGrant, CallAuthority, CallEvidence, ConsumedDischarges, Digest50,
    GrantRecord, GrantScope, HostId, Meter, NoTranscript, ObjectName, Presentation, PrincipalGenesis, PrincipalId, Target,
    Verifier, MLDSA44_AUTH_CONTEXT,
};
use dreggference_wire::mldsa44::MLDSA44_PK_LEN;
use serde_json::{json, Value};

use super::{bad_request, bool_field, hex, str_field};
use crate::receipt_pq::ReceiptPqKey;

/// The deployment the bench's signatures are bound to.
pub(super) const HOST_ID: HostId = *b"dregg-lab-grants-bench-host-v2..";
/// The context of the lab's signature on a turn receipt.
pub const TURN_CONTEXT: &[u8] = b"dregg.lab.grants.turn.v1";
/// The cast: the handle a request names a principal by, and its name.
pub const CAST: [(u64, &str); 4] = [(1, "you"), (2, "agent"), (3, "helper"), (4, "visitor")];
/// The handle of the agent a grant is handed to.
pub const AGENT: u64 = 2;
/// The one bushel of the bench and its instances.
pub const TOOLS_BUSHEL: u64 = 7;
pub const TOOLS: [(u64, &str); 3] = [(1, "search"), (2, "terminal"), (3, "payments")];
/// Operation bits.
pub const OPS: [(u32, &str); 3] = [(0, "read"), (1, "call"), (2, "pay")];
/// Longest chain a request may carry.
pub const MAX_CHAIN: usize = 8;
/// Largest word a request may carry: every number in a request is exact in JSON.
const MAX_WORD: u64 = (1 << 53) - 1;
/// Longest link signature a request may carry, in bytes.
const MAX_TAG: usize = 4096;

struct Member {
    handle: u64,
    id: PrincipalId,
    key: ReceiptPqKey,
}

pub(super) struct Bench {
    cast: Vec<Member>,
    receipts: ReceiptPqKey,
    era: u64,
    meters: BTreeMap<Digest50, Meter>,
    seq: u64,
    head: Digest50,
}

fn seed(label: &[u8], name: &str) -> [u8; 32] {
    digest50(label, &[name.as_bytes()])[..32].try_into().expect("32 of 50 bytes")
}

impl Bench {
    fn new() -> Self {
        let cast = CAST
            .iter()
            .map(|(handle, name)| {
                let key = ReceiptPqKey::from_xi(&seed(b"dregg.lab.grants.cast-key.v2", name));
                Member { handle: *handle, id: PrincipalGenesis::of_key(key.pk()).id(), key }
            })
            .collect();
        let receipts = ReceiptPqKey::from_xi(&seed(b"dregg.lab.grants.receipt-key.v1", "lab"));
        Self { cast, receipts, era: 0, meters: BTreeMap::new(), seq: 0, head: [0; 50] }
    }

    fn member(&self, handle: u64) -> Option<&Member> {
        self.cast.iter().find(|m| m.handle == handle)
    }

    fn by_id(&self, id: PrincipalId) -> Option<&Member> {
        self.cast.iter().find(|m| m.id == id)
    }

    fn handle_of(&self, id: PrincipalId) -> Value {
        self.by_id(id).map_or_else(|| json!(id.to_string()), |m| json!(m.handle))
    }

    fn sign(&self, id: PrincipalId, message: &Digest50) -> Vec<u8> {
        let member = self.by_id(id).expect("signer is a cast member");
        member.key.sign_message(message, MLDSA44_AUTH_CONTEXT).map(|s| s.to_vec()).unwrap_or_default()
    }

    /// Append a turn to the log and return its receipt.
    fn turn(&mut self, kind: &str, request: &Value, accepted: bool, clause: Option<&str>) -> Value {
        self.seq += 1;
        let prev = self.head;
        let request_digest = digest50(b"dregg.lab.grants.request.v1", &[request.to_string().as_bytes()]);
        let verdict = [&[u8::from(accepted)][..], clause.unwrap_or("").as_bytes()].concat();
        let digest = digest50(
            b"dregg.lab.grants.turn.v1",
            &[&prev, &words_bytes(&[self.seq]), kind.as_bytes(), &request_digest, &verdict],
        );
        self.head = digest;
        let signature = self.receipts.sign_message(&digest, TURN_CONTEXT).map(|s| hex(&s)).unwrap_or_default();
        json!({
            "seq": self.seq,
            "kind": kind,
            "accepted": accepted,
            "clause": clause,
            "prev_hex": hex(&prev),
            "request_hex": hex(&request_digest),
            "digest_hex": hex(&digest),
            "signature_hex": signature,
            "key_hash_hex": hex(&self.receipts.pk_hash()),
        })
    }
}

/// What `toolcalls` reads of the bench: a cast member's key, the agent's tag, the era, a
/// presented chain, and the JSON of a grant and of a principal.
impl Bench {
    pub(super) fn member_key(&self, handle: u64) -> Option<&[u8; MLDSA44_PK_LEN]> {
        self.member(handle).map(|m| m.key.pk())
    }

    /// The tag of cast member `handle` on `message`, under the deployment's authentication
    /// context.
    pub(super) fn sign_as(&self, handle: u64, message: &Digest50) -> Vec<u8> {
        self.member(handle).map(|m| self.sign(m.id, message)).unwrap_or_default()
    }

    pub(super) fn era(&self) -> u64 {
        self.era
    }

    pub(super) fn principal_of(&self, v: &Value, key: &str) -> Result<PrincipalId, String> {
        principal(self, v, key)
    }

    pub(super) fn record_of(&self, root: PrincipalId, v: &Value) -> Result<GrantRecord, String> {
        record(self, root, v)
    }

    pub(super) fn grant_json(&self, g: &AuthGrant) -> Value {
        grant_json(self, g)
    }

    pub(super) fn handle_json(&self, id: PrincipalId) -> Value {
        self.handle_of(id)
    }
}

pub(super) fn bench() -> MutexGuard<'static, Bench> {
    static BENCH: OnceLock<Mutex<Bench>> = OnceLock::new();
    BENCH.get_or_init(|| Mutex::new(Bench::new())).lock().unwrap_or_else(|e| e.into_inner())
}

fn word(v: &Value, key: &str) -> Result<u64, String> {
    v.get(key).and_then(Value::as_u64).filter(|w| *w <= MAX_WORD).ok_or_else(|| format!("{key:?} must be an integer from 0 through 2^53 - 1"))
}

fn principal(b: &Bench, v: &Value, key: &str) -> Result<PrincipalId, String> {
    let handle = word(v, key)?;
    b.member(handle).map(|m| m.id).ok_or_else(|| format!("{key:?} is not a principal of the cast"))
}

/// A bushel word: an integer exact in JSON, or any 64-bit word as a decimal string (a tool's
/// host is a full word).
fn bushel_word(v: &Value) -> Result<u64, String> {
    match v.get("bushel") {
        Some(Value::String(d)) => d.parse().map_err(|_| "\"bushel\" as a string is a decimal 64-bit word".into()),
        _ => word(v, "bushel"),
    }
}

fn scope(v: &Value) -> Result<GrantScope, String> {
    let s = v.get("scope").ok_or("missing \"scope\"")?;
    match str_field(s, "kind") {
        Some("any") => Ok(GrantScope::Any),
        Some("bushel") => Ok(GrantScope::Bushel(bushel_word(s)?)),
        Some("object") => {
            let name = match str_field(s, "instance_hex") {
                Some(h) => unhex(h).and_then(|b| ObjectName::from_bytes(&b)).ok_or("\"instance_hex\" is a name of at most 50 bytes in hex")?,
                None => ObjectName::index(word(s, "instance")?),
            };
            Ok(GrantScope::Object(bushel_word(s)?, name))
        }
        _ => Err("scope.kind must be any | bushel | object".into()),
    }
}

/// A bushel word as JSON: a number when it is exact in JSON, else its decimal string.
fn bushel_json(b: u64) -> Value {
    if b <= MAX_WORD { json!(b) } else { json!(b.to_string()) }
}

fn scope_json(scope: &GrantScope) -> Value {
    match *scope {
        GrantScope::Any => json!({"kind": "any"}),
        GrantScope::Bushel(b) => json!({"kind": "bushel", "bushel": bushel_json(b)}),
        GrantScope::Object(b, i) => match i.as_index() {
            Some(n) => json!({"kind": "object", "bushel": bushel_json(b), "instance": n}),
            None => json!({"kind": "object", "bushel": bushel_json(b), "instance_hex": hex(i.as_bytes())}),
        },
    }
}

fn grant(b: &Bench, v: &Value) -> Result<AuthGrant, String> {
    Ok(AuthGrant {
        root: principal(b, v, "root")?,
        holder: principal(b, v, "holder")?,
        scope: scope(v)?,
        ops_mask: word(v, "ops_mask")?,
        offset: word(v, "offset")?,
        cap: word(v, "cap")?,
        expiry_era: word(v, "expiry_era")?,
        caveats: Vec::new(),
    })
}

fn grant_json(b: &Bench, g: &AuthGrant) -> Value {
    json!({
        "root": b.handle_of(g.root), "holder": b.handle_of(g.holder), "scope": scope_json(&g.scope), "ops_mask": g.ops_mask,
        "offset": g.offset, "cap": g.cap, "expiry_era": g.expiry_era,
    })
}

fn unhex(s: &str) -> Option<Vec<u8>> {
    if s.len() % 2 != 0 || s.len() > 2 * MAX_TAG {
        return None;
    }
    (0..s.len() / 2).map(|i| u8::from_str_radix(s.get(2 * i..2 * i + 2)?, 16).ok()).collect()
}

/// The record of a chain from `root`: each link with the key of the holder of the grant above
/// it, the principal the verifier requires to have signed it.
fn record(b: &Bench, root: PrincipalId, v: &Value) -> Result<GrantRecord, String> {
    let links = v.get("chain").and_then(Value::as_array).ok_or("\"chain\" must be an array of links")?;
    if links.len() > MAX_CHAIN {
        return Err(format!("a chain here has at most {MAX_CHAIN} links"));
    }
    let mut out = GrantRecord::default();
    let mut issuer = root;
    for l in links {
        let tag = str_field(l, "tag_hex").and_then(unhex).ok_or("a link needs \"tag_hex\": its signature in hex")?;
        let g = grant(b, l.get("grant").ok_or("a link needs \"grant\"")?)?;
        let key = *b.by_id(issuer).ok_or("a link's issuer is not a principal of the cast")?.key.pk();
        issuer = g.holder;
        out.push(key, g, tag);
    }
    Ok(out)
}

fn record_hex(r: &GrantRecord) -> Value {
    if r.links.is_empty() { Value::Null } else { json!(hex(&r.to_bytes())) }
}

/// The clauses of attenuation `child` breaks against `parent`: each is found by asking
/// [`AuthGrant::attenuates`] about `parent` with that one clause taken from `child`.
fn widened(child: &AuthGrant, parent: &AuthGrant) -> Vec<&'static str> {
    let probe = |edit: &dyn Fn(&mut AuthGrant)| {
        let mut g = parent.clone();
        g.holder = child.holder;
        edit(&mut g);
        !g.attenuates(parent)
    };
    let mut out = Vec::new();
    if child.root != parent.root {
        out.push("root");
    }
    if probe(&|g| g.scope = child.scope) {
        out.push("scope");
    }
    if probe(&|g| g.ops_mask = child.ops_mask) {
        out.push("operations");
    }
    if probe(&|g| (g.offset, g.cap) = (child.offset, child.cap)) {
        out.push("budget");
    }
    if probe(&|g| g.expiry_era = child.expiry_era) {
        out.push("expiry");
    }
    out
}

fn status(b: &Bench) -> Value {
    json!({
        "era": b.era,
        "calls": b.seq,
        "turns": b.seq,
        "head_hex": hex(&b.head),
        "cast": b.cast.iter().zip(CAST).map(|(m, (_, name))| json!({"id": m.handle, "name": name, "principal": m.id.to_string(), "key_hash_hex": hex(&m.key.pk_hash())})).collect::<Vec<_>>(),
        "agent": AGENT,
        "bushel": TOOLS_BUSHEL,
        "tools": TOOLS.iter().map(|(i, name)| json!({"instance": i, "name": name})).collect::<Vec<_>>(),
        "ops": OPS.iter().map(|(bit, name)| json!({"bit": bit, "name": name})).collect::<Vec<_>>(),
        "authenticator": "Mldsa44Keyring",
        "receipt_key_hex": hex(b.receipts.pk()),
        "turn_context": String::from_utf8_lossy(TURN_CONTEXT),
        "max_chain": MAX_CHAIN,
    })
}

/// `POST /v1/lab/grants/step`.
pub fn handle_step(body: &Value) -> (u16, Value) {
    let Some(action) = str_field(body, "action") else {
        return bad_request("missing \"action\" (status | delegate | call | advance_era | reset)");
    };
    let mut b = bench();
    let reply = match action {
        "status" => Ok(json!({"accepted": true})),
        "reset" => {
            *b = Bench::new();
            Ok(json!({"accepted": true}))
        }
        "advance_era" => {
            b.era += 1;
            let turn = b.turn("era", body, true, None);
            Ok(json!({"accepted": true, "turn": turn}))
        }
        "delegate" => delegate(&mut b, body),
        "call" => call(&mut b, body),
        other => Err(format!("unknown action {other:?}; expected status | delegate | call | advance_era | reset")),
    };
    match reply {
        Err(e) => bad_request(e),
        Ok(mut v) => {
            v["action"] = json!(action);
            v["bench"] = status(&b);
            (200, v)
        }
    }
}

fn delegate(b: &mut Bench, body: &Value) -> Result<Value, String> {
    let root = principal(b, body, "root")?;
    let mut rec = record(b, root, body)?;
    let child = grant(b, body.get("child").ok_or("missing \"child\"")?)?;
    let kind = if rec.links.is_empty() {
        "mint"
    } else if b.member(AGENT).is_some_and(|m| m.id == child.holder) {
        "hand"
    } else {
        "narrow"
    };
    let ring = rec.keyring(&[]).map_err(|e| format!("{e:?}"))?;
    let parent = match (Verifier { auth: &ring, host_id: &HOST_ID }).walk_chain(root, &rec.links) {
        Ok(g) => g,
        Err(f) => {
            let turn = b.turn(kind, body, false, Some("chain"));
            return Ok(json!({"accepted": false, "refusal": format!("{f:?}"), "clause": "chain", "stage": "chain", "turn": turn}));
        }
    };
    let ok = child.attenuates(&parent);
    let clauses = if ok { Vec::new() } else { widened(&child, &parent) };
    let mut out = json!({
        "accepted": ok,
        "refusal": if ok { Value::Null } else { json!("NotAnAttenuation") },
        "clause": if ok { Value::Null } else { json!("attenuation") },
        "widened": clauses,
        "issuer": b.handle_of(parent.holder),
        "kind": kind,
        "stage": "link",
    });
    if ok || bool_field(body, "sign_anyway") {
        let message = rec.delegation_message(&HOST_ID, root, &child);
        let tag = b.sign(parent.holder, &message);
        let issuer_key = *b.by_id(parent.holder).expect("the chain's holder is a cast member").key.pk();
        out["link"] = json!({"grant": grant_json(b, &child), "tag_hex": hex(&tag)});
        out["link_digest_hex"] = json!(hex(&message));
        rec.push(issuer_key, child, tag);
        out["record_hex"] = record_hex(&rec);
    }
    out["turn"] = b.turn(kind, body, ok, if ok { None } else { Some("attenuation") });
    Ok(out)
}

fn call(b: &mut Bench, body: &Value) -> Result<Value, String> {
    let root = principal(b, body, "root")?;
    let caller = principal(b, body, "caller")?;
    let rec = record(b, root, body)?;
    let t = body.get("target").ok_or("missing \"target\"")?;
    let target = Target::index(word(t, "bushel")?, word(t, "instance")?);
    let op = u32::try_from(word(body, "op")?).ok().filter(|bit| *bit < 64).ok_or("\"op\" is an operation bit from 0 through 63")?;
    let amount = word(body, "amount")?;
    let caller_key: [u8; MLDSA44_PK_LEN] = *b.by_id(caller).expect("caller is a cast member").key.pk();
    let ring = rec.keyring(&[&caller_key]).map_err(|e| format!("{e:?}"))?;

    let authority: CallAuthority<core::convert::Infallible> = CallAuthority::Chain(rec.links.clone());
    let evidence: CallEvidence<NoTranscript> = CallEvidence::default();
    let action = digest50(b"dregg.lab.grants.action", &[&words_bytes(&[u64::from(op), amount, b.seq + 1])]);
    let p = Presentation { caller, root, target, action, authority: &authority, evidence: &evidence };
    let message = p.message();
    let tag = b.sign(caller, &dregg_authmesh::host_bound_message(&HOST_ID, &message));
    let era = b.era;
    let decided = (Verifier { auth: &ring, host_id: &HOST_ID }).authorize(&ConsumedDischarges::default(), &p, &message, &tag, era);
    let refuse = |b: &mut Bench, refusal: &str, clause: &str, extra: Value| -> Result<Value, String> {
        let mut v = json!({"accepted": false, "refusal": refusal, "clause": clause, "era": era,
            "presentation_hex": hex(&message), "record_hex": record_hex(&rec)});
        if let (Value::Object(m), Value::Object(e)) = (&mut v, extra) {
            m.extend(e);
        }
        v["turn"] = b.turn("call", body, false, Some(clause));
        Ok(v)
    };
    let ctx = match decided {
        Ok(ctx) => ctx,
        Err(f) => {
            let clause = match f {
                AuthFailure::NotAnAttenuation => "attenuation",
                AuthFailure::GrantExpired => "expiry",
                AuthFailure::BadLinkTag => "holder",
                AuthFailure::BadCallTag => "caller",
                _ => "presentation",
            };
            return refuse(b, &format!("{f:?}"), clause, json!({}));
        }
    };
    let g = ctx.grant().clone();
    if ctx.acts_for_on(target, op) != root {
        let clause = if !g.scope.covers(target) { "scope" } else { "operations" };
        let gj = grant_json(b, &g);
        return refuse(b, "NotConferred", clause, json!({"grant": gj}));
    }
    let key = digest50(b"dregg.lab.grants.meter", &[&g.bytes()]);
    let mut meter = b.meters.get(&key).copied().unwrap_or_default();
    let before = meter.spent();
    if amount > 0 && !meter.debit(&g, amount) {
        let gj = grant_json(b, &g);
        return refuse(b, "BudgetExceeded", "budget", json!({"spent": before, "cap": g.cap, "grant": gj}));
    }
    b.meters.insert(key, meter);
    let turn = b.turn("call", body, true, None);
    Ok(json!({
        "accepted": true,
        "refusal": Value::Null,
        "clause": Value::Null,
        "acts_for": b.handle_of(root),
        "caller": b.handle_of(caller),
        "era": era,
        "spent_before": before,
        "spent": meter.spent(),
        "cap": g.cap,
        "grant": grant_json(b, &g),
        "presentation_hex": hex(&message),
        "record_hex": record_hex(&rec),
        "receipt_hex": turn["digest_hex"].clone(),
        "turn": turn,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::mldsa44::mldsa44_verify;

    fn step(v: Value) -> Value {
        let (status, out) = super::super::route_waiting("POST", "/v1/lab/grants/step", v.to_string().as_bytes());
        assert_eq!(status, 200, "{out}");
        out
    }

    fn tools(cap: u64, expiry: u64, holder: u64, ops: u64, instance: Option<u64>) -> Value {
        let scope = match instance {
            Some(i) => json!({"kind": "object", "bushel": TOOLS_BUSHEL, "instance": i}),
            None => json!({"kind": "bushel", "bushel": TOOLS_BUSHEL}),
        };
        json!({"root": 1, "holder": holder, "scope": scope, "ops_mask": ops, "offset": 0, "cap": cap, "expiry_era": expiry})
    }

    fn unhex_all(s: &Value) -> Vec<u8> {
        hex::decode(s.as_str().unwrap()).unwrap()
    }

    /// One pass over the bench: a grant minted, narrowed and handed to the agent, the agent's
    /// call inside it, and one call outside each clause; every turn is receipted and the
    /// receipts form one signed chain. The bench is process-wide, so this is the only test
    /// that moves it.
    #[test]
    fn a_grant_handed_to_the_agent_admits_what_it_names_and_each_clause_refuses_alone() {
        let mut turns = vec![step(json!({"action": "reset"}))];
        let a = step(json!({"action": "delegate", "root": 1, "chain": [], "child": tools(100, 5, 3, 0b011, None)}));
        assert_eq!((a["accepted"].clone(), a["kind"].clone()), (json!(true), json!("mint")));
        let first = a["link"].clone();
        turns.push(a);
        // Wider on every clause at once: each is named, and no link is issued.
        let wide = step(json!({"action": "delegate", "root": 1, "chain": [first],
            "child": {"root": 1, "holder": 2, "scope": {"kind": "any"}, "ops_mask": 0b111, "offset": 0, "cap": 101, "expiry_era": 6}}));
        assert_eq!(wide["accepted"], false);
        assert_eq!(wide["widened"], json!(["scope", "operations", "budget", "expiry"]));
        assert!(wide.get("link").is_none());
        turns.push(wide);
        let n = step(json!({"action": "delegate", "root": 1, "chain": [first], "child": tools(10, 3, AGENT, 0b010, Some(1))}));
        assert_eq!((n["accepted"].clone(), n["kind"].clone()), (json!(true), json!("hand")));
        let record = GrantRecord::from_bytes(&unhex_all(&n["record_hex"])).unwrap();
        assert_eq!(record.links.len(), 2);
        let chain = json!([first, n["link"]]);
        turns.push(n);
        let call = |caller: u64, instance: u64, op: u32, amount: u64| {
            step(json!({"action": "call", "root": 1, "chain": chain, "caller": caller,
                "target": {"bushel": TOOLS_BUSHEL, "instance": instance}, "op": op, "amount": amount}))
        };
        let ok = call(AGENT, 1, 1, 4);
        assert_eq!((ok["accepted"].clone(), ok["spent"].clone(), ok["acts_for"].clone()), (json!(true), json!(4), json!(1)));
        turns.push(ok);
        for (reply, clause) in [
            (call(AGENT, 2, 1, 1), "scope"),
            (call(AGENT, 1, 0, 1), "operations"),
            (call(AGENT, 1, 1, 7), "budget"),
            (call(3, 1, 1, 1), "holder"),
        ] {
            assert_eq!((reply["clause"].clone(), reply["turn"]["clause"].clone()), (json!(clause), json!(clause)));
            turns.push(reply);
        }
        assert_eq!(call(AGENT, 1, 1, 6)["spent"], 10);
        for _ in 0..4 {
            step(json!({"action": "advance_era"}));
        }
        let late = call(AGENT, 1, 1, 0);
        assert_eq!((late["refusal"].clone(), late["clause"].clone()), (json!("GrantExpired"), json!("expiry")));

        // The receipts of the pass: consecutive, each naming the one before, each signed.
        let key = unhex_all(&late["bench"]["receipt_key_hex"]);
        let receipted: Vec<&Value> = turns.iter().skip(1).map(|t| &t["turn"]).collect();
        for pair in receipted.windows(2) {
            assert_eq!(pair[1]["seq"].as_u64().unwrap(), pair[0]["seq"].as_u64().unwrap() + 1);
            assert_eq!(pair[1]["prev_hex"], pair[0]["digest_hex"]);
        }
        for t in &receipted {
            assert!(mldsa44_verify(&key, &unhex_all(&t["digest_hex"]), TURN_CONTEXT, &unhex_all(&t["signature_hex"])));
        }

        // A link signed over a widening is refused when it is presented.
        step(json!({"action": "reset"}));
        let forced = step(json!({"action": "delegate", "root": 1, "chain": [first], "sign_anyway": true,
            "child": tools(101, 5, AGENT, 0b011, None)}));
        assert_eq!(forced["turn"]["accepted"], false);
        let bad = step(json!({"action": "call", "root": 1, "chain": [first, forced["link"]], "caller": AGENT,
            "target": {"bushel": TOOLS_BUSHEL, "instance": 1}, "op": 1, "amount": 1}));
        assert_eq!(bad["refusal"], "NotAnAttenuation");
    }
}
