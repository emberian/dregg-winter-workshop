// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `POST /v1/lab/grants/step`: Authmesh grants on a bench, decided by [`dregg_authmesh`].
//!
//! The caller of this route holds a delegation chain as JSON and sends it whole with each
//! request. The lab holds what a verifier holds: the keyring of a fixed cast of test principals,
//! the era, and one budget [`Meter`] per presented grant. Every decision is the crate's:
//! [`AuthGrant::attenuates`] for a new link, [`Verifier::authorize`] for a call, then
//! [`AuthCtx::acts_for_on`] for the operation and [`Meter::debit`] for the amount.
//!
//! Actions (`"action"`):
//! - `status`: the cast, the era and the vocabulary of the bench.
//! - `delegate` (`root`, `chain`, `child`, optional `sign_anyway`): the holder of the chain's
//!   last grant tags a link to `child`. When `child` does not attenuate that grant the reply
//!   names the clauses it widens and carries no link, unless `sign_anyway` is set: then the
//!   link is tagged as asked, and a later `call` shows what the verifier makes of it.
//! - `call` (`root`, `chain`, `caller`, `target`, `op`, `amount`): `caller` presents the chain
//!   to do operation bit `op` on `target`, spending `amount` units. Nothing is executed: the
//!   reply is the verifier's answer, and for an accepted call the meter's new reading.
//! - `advance_era`: the lab's era moves forward by one.
//! - `reset`: era zero, every meter empty.
//!
//! Tags are [`MacKeyring`] keyed hashes under keys this process derives for the cast, so they
//! convince this lab only and the lab can tag for every cast member. A deployment enrolls
//! `ML-DSA-44` verifying keys ([`dregg_authmesh::Mldsa44Keyring`]) and never holds a signing
//! key. The link, presentation and host-binding messages are the crate's own.

use std::collections::BTreeMap;
use std::sync::{Mutex, MutexGuard, OnceLock};

use dregg_authmesh::{
    digest50, host_bound_message, link_message, words_bytes, AuthFailure, AuthGrant, CallAuthority, CallEvidence,
    ConsumedDischarges, DelegationLink, Digest50, GrantScope, HostId, MacKeyring, Meter, NoTranscript, Presentation,
    PrincipalId, Target, Verifier,
};
use serde_json::{json, Value};

use super::{bad_request, bool_field, hex, str_field};

/// The deployment the lab's tags are bound to.
const HOST_ID: HostId = *b"dregg-lab-grants-bench-host-v1..";
/// The cast: principal ids and the names the bench shows for them.
pub const CAST: [(PrincipalId, &str); 4] = [(1, "you"), (2, "agent"), (3, "helper"), (4, "visitor")];
/// The one bushel of the bench and its instances.
pub const TOOLS_BUSHEL: u64 = 7;
pub const TOOLS: [(u64, &str); 3] = [(1, "search"), (2, "terminal"), (3, "payments")];
/// Operation bits.
pub const OPS: [(u32, &str); 3] = [(0, "read"), (1, "call"), (2, "pay")];
/// Longest chain a request may carry.
pub const MAX_CHAIN: usize = 8;
/// Largest word a request may carry: every number in a request is exact in JSON.
const MAX_WORD: u64 = (1 << 53) - 1;

struct Bench {
    keys: MacKeyring,
    era: u64,
    meters: BTreeMap<Digest50, Meter>,
    calls: u64,
}

impl Bench {
    fn new() -> Self {
        let mut keys = MacKeyring::new();
        for (id, name) in CAST {
            let key = digest50(b"dregg.lab.grants.cast-key", &[name.as_bytes()]);
            keys.enroll(id, key[..32].try_into().expect("32 of 50 bytes"));
        }
        Self { keys, era: 0, meters: BTreeMap::new(), calls: 0 }
    }

    fn tag(&self, principal: PrincipalId, message: &Digest50) -> Vec<u8> {
        self.keys.tag(principal, &host_bound_message(&HOST_ID, message)).unwrap_or_default()
    }
}

fn bench() -> MutexGuard<'static, Bench> {
    static BENCH: OnceLock<Mutex<Bench>> = OnceLock::new();
    BENCH.get_or_init(|| Mutex::new(Bench::new())).lock().unwrap_or_else(|e| e.into_inner())
}

fn word(v: &Value, key: &str) -> Result<u64, String> {
    v.get(key).and_then(Value::as_u64).filter(|w| *w <= MAX_WORD).ok_or_else(|| format!("{key:?} must be an integer from 0 through 2^53 - 1"))
}

fn principal(v: &Value, key: &str) -> Result<PrincipalId, String> {
    let id = word(v, key)?;
    if CAST.iter().any(|(p, _)| *p == id) { Ok(id) } else { Err(format!("{key:?} is not a principal of the cast")) }
}

fn scope(v: &Value) -> Result<GrantScope, String> {
    let s = v.get("scope").ok_or("missing \"scope\"")?;
    match str_field(s, "kind") {
        Some("any") => Ok(GrantScope::Any),
        Some("bushel") => Ok(GrantScope::Bushel(word(s, "bushel")?)),
        Some("object") => Ok(GrantScope::Object(word(s, "bushel")?, word(s, "instance")?)),
        _ => Err("scope.kind must be any | bushel | object".into()),
    }
}

fn scope_json(scope: &GrantScope) -> Value {
    match *scope {
        GrantScope::Any => json!({"kind": "any"}),
        GrantScope::Bushel(b) => json!({"kind": "bushel", "bushel": b}),
        GrantScope::Object(b, i) => json!({"kind": "object", "bushel": b, "instance": i}),
    }
}

fn grant(v: &Value) -> Result<AuthGrant, String> {
    Ok(AuthGrant {
        root: principal(v, "root")?,
        holder: principal(v, "holder")?,
        scope: scope(v)?,
        ops_mask: word(v, "ops_mask")?,
        offset: word(v, "offset")?,
        cap: word(v, "cap")?,
        expiry_era: word(v, "expiry_era")?,
        caveats: Vec::new(),
    })
}

fn grant_json(g: &AuthGrant) -> Value {
    json!({
        "root": g.root, "holder": g.holder, "scope": scope_json(&g.scope), "ops_mask": g.ops_mask,
        "offset": g.offset, "cap": g.cap, "expiry_era": g.expiry_era,
    })
}

fn chain(v: &Value) -> Result<Vec<DelegationLink>, String> {
    let links = v.get("chain").and_then(Value::as_array).ok_or("\"chain\" must be an array of links")?;
    if links.len() > MAX_CHAIN {
        return Err(format!("a chain here has at most {MAX_CHAIN} links"));
    }
    links
        .iter()
        .map(|l| {
            let tag = str_field(l, "tag_hex").ok_or("a link needs \"tag_hex\"")?;
            if tag.len() != 64 || !tag.bytes().all(|b| b.is_ascii_hexdigit()) {
                return Err("tag_hex must be 64 hex characters".to_string());
            }
            let tag = (0..32).map(|i| u8::from_str_radix(&tag[2 * i..2 * i + 2], 16).expect("hex digit")).collect();
            Ok(DelegationLink { grant: grant(l.get("grant").ok_or("a link needs \"grant\"")?)?, tag })
        })
        .collect()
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
        "calls": b.calls,
        "cast": CAST.iter().map(|(id, name)| json!({"id": id, "name": name})).collect::<Vec<_>>(),
        "bushel": TOOLS_BUSHEL,
        "tools": TOOLS.iter().map(|(i, name)| json!({"instance": i, "name": name})).collect::<Vec<_>>(),
        "ops": OPS.iter().map(|(bit, name)| json!({"bit": bit, "name": name})).collect::<Vec<_>>(),
        "authenticator": "MacKeyring",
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
            Ok(json!({"accepted": true}))
        }
        "delegate" => delegate(&b, body),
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

fn delegate(b: &Bench, body: &Value) -> Result<Value, String> {
    let root = principal(body, "root")?;
    let links = chain(body)?;
    let child = grant(body.get("child").ok_or("missing \"child\"")?)?;
    let verifier = Verifier { auth: &b.keys, host_id: &HOST_ID };
    let parent = match verifier.walk_chain(root, &links) {
        Ok(g) => g,
        Err(f) => return Ok(json!({"accepted": false, "refusal": format!("{f:?}"), "stage": "chain"})),
    };
    let ok = child.attenuates(&parent);
    let clauses = if ok { Vec::new() } else { widened(&child, &parent) };
    let mut out = json!({
        "accepted": ok,
        "refusal": if ok { Value::Null } else { json!("NotAnAttenuation") },
        "widened": clauses,
        "issuer": parent.holder,
        "stage": "link",
    });
    if ok || bool_field(body, "sign_anyway") {
        let tag = b.tag(parent.holder, &link_message(&parent, &child));
        out["link"] = json!({"grant": grant_json(&child), "tag_hex": hex(&tag)});
        out["link_digest_hex"] = json!(hex(&link_message(&parent, &child)));
    }
    Ok(out)
}

fn call(b: &mut Bench, body: &Value) -> Result<Value, String> {
    let root = principal(body, "root")?;
    let caller = principal(body, "caller")?;
    let links = chain(body)?;
    let t = body.get("target").ok_or("missing \"target\"")?;
    let target: Target = (word(t, "bushel")?, word(t, "instance")?);
    let op = u32::try_from(word(body, "op")?).ok().filter(|bit| *bit < 64).ok_or("\"op\" is an operation bit from 0 through 63")?;
    let amount = word(body, "amount")?;
    b.calls += 1;
    let seq = b.calls;

    let authority: CallAuthority<core::convert::Infallible> = CallAuthority::Chain(links);
    let evidence: CallEvidence<NoTranscript> = CallEvidence::default();
    let action = digest50(b"dregg.lab.grants.action", &[&words_bytes(&[u64::from(op), amount, seq])]);
    let p = Presentation { caller, root, target, action, authority: &authority, evidence: &evidence };
    let message = p.message();
    let tag = b.tag(caller, &message);
    let verifier = Verifier { auth: &b.keys, host_id: &HOST_ID };
    let era = b.era;
    let refuse = |refusal: &str, clause: &str, extra: Value| {
        let mut v = json!({"accepted": false, "refusal": refusal, "clause": clause, "era": era, "presentation_hex": hex(&message)});
        if let (Value::Object(m), Value::Object(e)) = (&mut v, extra) {
            m.extend(e);
        }
        Ok(v)
    };
    let ctx = match verifier.authorize(&ConsumedDischarges::default(), &p, &message, &tag, era) {
        Ok(ctx) => ctx,
        Err(f) => {
            let clause = match f {
                AuthFailure::NotAnAttenuation => "attenuation",
                AuthFailure::GrantExpired => "expiry",
                AuthFailure::BadLinkTag => "holder",
                AuthFailure::BadCallTag => "caller",
                _ => "presentation",
            };
            return refuse(&format!("{f:?}"), clause, json!({}));
        }
    };
    let g = ctx.grant().clone();
    if ctx.acts_for_on(target, op) != root {
        let clause = if !g.scope.covers(target) { "scope" } else { "operations" };
        return refuse("NotConferred", clause, json!({"grant": grant_json(&g)}));
    }
    let key = digest50(b"dregg.lab.grants.meter", &[&g.bytes()]);
    let mut meter = b.meters.get(&key).copied().unwrap_or_default();
    let before = meter.spent();
    if amount > 0 && !meter.debit(&g, amount) {
        return refuse("BudgetExceeded", "budget", json!({"spent": before, "cap": g.cap, "grant": grant_json(&g)}));
    }
    b.meters.insert(key, meter);
    let receipt = digest50(b"dregg.lab.grants.receipt", &[&message, &words_bytes(&[meter.spent(), era])]);
    Ok(json!({
        "accepted": true,
        "refusal": Value::Null,
        "acts_for": root,
        "caller": caller,
        "era": era,
        "spent_before": before,
        "spent": meter.spent(),
        "cap": g.cap,
        "grant": grant_json(&g),
        "presentation_hex": hex(&message),
        "receipt_hex": hex(&receipt),
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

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

    /// One pass over the bench: a grant, a narrowed grant, a call inside it, and one call outside
    /// each clause. The bench is process-wide, so this is the only test that moves it.
    #[test]
    fn a_narrowed_grant_admits_what_it_names_and_each_clause_refuses_alone() {
        step(json!({"action": "reset"}));
        let a = step(json!({"action": "delegate", "root": 1, "chain": [], "child": tools(100, 5, 2, 0b011, None)}));
        assert_eq!(a["accepted"], true);
        let first = a["link"].clone();
        // Wider on every clause at once: each is named, and no link is issued.
        let wide = step(json!({"action": "delegate", "root": 1, "chain": [first],
            "child": {"root": 1, "holder": 3, "scope": {"kind": "any"}, "ops_mask": 0b111, "offset": 0, "cap": 101, "expiry_era": 6}}));
        assert_eq!(wide["accepted"], false);
        assert_eq!(wide["widened"], json!(["scope", "operations", "budget", "expiry"]));
        assert!(wide.get("link").is_none());
        let n = step(json!({"action": "delegate", "root": 1, "chain": [first], "child": tools(10, 3, 3, 0b010, Some(1))}));
        assert_eq!(n["accepted"], true);
        let chain = json!([first, n["link"]]);
        let call = |caller: u64, instance: u64, op: u32, amount: u64| {
            step(json!({"action": "call", "root": 1, "chain": chain, "caller": caller,
                "target": {"bushel": TOOLS_BUSHEL, "instance": instance}, "op": op, "amount": amount}))
        };
        let ok = call(3, 1, 1, 4);
        assert_eq!((ok["accepted"].clone(), ok["spent"].clone(), ok["acts_for"].clone()), (json!(true), json!(4), json!(1)));
        assert_eq!(call(3, 2, 1, 1)["clause"], "scope");
        assert_eq!(call(3, 1, 0, 1)["clause"], "operations");
        assert_eq!(call(3, 1, 1, 7)["clause"], "budget");
        assert_eq!(call(2, 1, 1, 1)["clause"], "holder");
        assert_eq!(call(3, 1, 1, 6)["spent"], 10);
        for _ in 0..4 {
            step(json!({"action": "advance_era"}));
        }
        assert_eq!(call(3, 1, 1, 0)["refusal"], "GrantExpired");
        // A link tagged over a widening is refused when it is presented.
        step(json!({"action": "reset"}));
        let forced = step(json!({"action": "delegate", "root": 1, "chain": [first], "sign_anyway": true,
            "child": tools(101, 5, 3, 0b011, None)}));
        let bad = step(json!({"action": "call", "root": 1, "chain": [first, forced["link"]], "caller": 3,
            "target": {"bushel": TOOLS_BUSHEL, "instance": 1}, "op": 1, "amount": 1}));
        assert_eq!(bad["refusal"], "NotAnAttenuation");
    }
}
