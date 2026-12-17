// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `POST /v1/lab/toolcalls/step`: the agent of the grants bench calls web2 services under the
//! grant the bench's chain gives it, through keygate's tool desk, witnessed by pqtlsn.
//!
//! The capabilities are `PanZk.ToolCall.Shapes` ([`dregg_toolcall::shapes`]): a model API, a git
//! host's issue comment and issues query, a mail API, and a notes service. A capability is an
//! Authmesh object: its bushel is its host, its instance the 50-byte name of its digest, and its
//! method an operation bit (`POST` is bit 2), so a bench grant scoped to a host's bushel covers the
//! host and one scoped to the object covers that one call shape. The bench's `you` owns every
//! account here; the desk honors grants rooted at `you` and holds the credentials. The notes service
//! is answered by a stand-in in this process (pqtlsn's offline TLS server for `notes.example.test`
//! under a test root); a call the grant admits to any other host is refused by the desk's witness,
//! which has no server for it.
//!
//! Actions (`"action"`):
//! - `status`: the capabilities (name, digest, server, method, target, slots, price, Authmesh
//!   object, and the bench scopes that cover the host and the call shape), the owner and agent
//!   handles, the stand-in, the journal's length.
//! - `call` (`root`, `chain`, `capability`, `slots`): the bench's agent presents the chain (the
//!   grants bench's link JSON) and signs the presentation of this call; `slots` is
//!   `[{"name", "value", "view": "shown" | "hidden"}]`. The reply is the call's record (its
//!   outcome witnessed or refused with the clause of `callClause`), the record's digest and the
//!   four words the agent's journal publishes, and for a witnessed call the notary's receipt, the
//!   response, and a fresh receiver's verdict ([`keygate_witness::verify_call`]).
//! - `journal`: every record so far, refusals included, in order.
//! - `reset`: a new desk (empty meters and journal) and a new run.
//! - `episode` (`mail`, `scope`, `cap`, `beacon`): an operatorless agent's episode of tool calls,
//!   from genesis under a plan the visitor narrows to a fresh receiver's verdict
//!   ([`super::toolcall_episode`]).
//!
//! The era of a call is the bench's era. The notary's seat runs in this process: a receiver pins
//! the seat key digests the reply names, which here only shows the check; a deployment pins seats
//! it does not run.

use std::collections::BTreeMap;
use std::sync::{Mutex, MutexGuard, OnceLock};

use dregg_authmesh::{HostId, PrincipalGenesis};
use dregg_toolcall::{CallRecord, Capability, HoleView, Outcome, SlotFill, presentation_action, shapes};
use keygate_broker::toolcall::{Owner, Presented, ToolAnswer, ToolDesk, ToolRequest, ToolRow};
use keygate_broker::{Broker, BrokerOptions, Caller};
use keygate_core::config::Config;
use keygate_core::secret::SecretBytes;
use keygate_core::Namespace;
use keygate_witness::{verify_call, Evidence, Pins, PqtlsnWitness, StandIn};
use serde_json::{json, Value};

use super::grants::{self, Bench};
use super::{bad_request, hex, str_field};

/// The host the stand-in answers for, and what it answers.
const STAND_IN_HOST: &str = "notes.example.test";
const STAND_IN_RESPONSE: &[u8] =
    b"HTTP/1.1 200 OK\r\ncontent-type: application/json\r\nContent-Length: 28\r\nConnection: close\r\n\r\n{\"id\":\"note-1\",\"saved\":true}";
/// The service rows of the lab's broker and the capability names they serve.
const ROWS: [(&str, &str, &str); 5] = [
    ("model-messages", "anthropic", "https://api.anthropic.com"),
    ("git-issue-comment", "github", "https://api.github.com"),
    ("git-issues-query", "github", "https://api.github.com"),
    ("mail-send", "resend", "https://api.resend.com"),
    ("notes-append", "notes", "https://notes.example.test"),
];
/// The bench's owner of every account, and its agent.
const OWNER: u64 = 1;

struct Lab {
    desk: ToolDesk,
    stand_in_root: Vec<u8>,
    run: [u8; 32],
    runs: u64,
    index: u64,
    prev: [u8; 32],
    _state: tempfile::TempDir,
}

fn now_unix() -> u64 {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0)
}

impl Lab {
    fn new(b: &Bench, runs: u64) -> Result<Self, String> {
        let state = tempfile::tempdir().map_err(|e| e.to_string())?;
        let mut config = String::from("[broker]\ndeployment = \"development\"\nretention_s = 600\n");
        let mut seen = Vec::new();
        for (_, row, origin) in ROWS {
            if !seen.contains(&row) {
                seen.push(row);
                config.push_str(&format!("\n[services.{row}]\norigin = \"{origin}\"\nmethods = [\"POST\"]\nbuffered_paths = [\"/\"]\n"));
            }
        }
        Broker::init_state(state.path()).map_err(|e| e.to_string())?;
        let cfg = Config::parse(&config).map_err(|e| e.to_string())?;
        let broker = Broker::open(state.path(), cfg, BrokerOptions::default()).map_err(|e| e.to_string())?;
        for row in seen {
            let secret = format!("lab-{row}-credential-held-by-the-broker");
            broker
                .set(Namespace::Service, row, SecretBytes::new(secret.into_bytes()), false, false, Caller { uid: None })
                .map_err(|e| e.to_string())?;
        }
        let stand_in = StandIn::new(STAND_IN_HOST, STAND_IN_RESPONSE);
        let stand_in_root = stand_in.root.clone();
        let witness = PqtlsnWitness { connect: Box::new(stand_in.connector()), roots: vec![stand_in_root.clone()], now_unix: Box::new(now_unix),
            seat: PqtlsnWitness::seat_from_seed(&dregg_toolcall::keccak(b"dregg.lab.toolcalls.seat.v1", &[])),
        };
        let mut desk = ToolDesk::new(broker, HOST_ID, Box::new(witness));
        let owner = PrincipalGenesis::of_key(b.member_key(OWNER).ok_or("the bench has no owner")?).pin();
        let shapes = shapes::all();
        for (name, row, _) in ROWS {
            let cap = shapes.iter().find(|(n, _)| *n == name).map(|(_, c)| c.clone()).ok_or("a capability is missing")?;
            desk.register(ToolRow { capability: cap, row: row.into(), pinned: pinned(name), owner: Owner::Principal(owner) }).map_err(|e| e.message)?;
        }
        let run: [u8; 32] = dregg_toolcall::keccak(b"dregg.lab.toolcalls.run.v1", &runs.to_le_bytes());
        Ok(Lab { desk, stand_in_root, run, runs, index: 0, prev: [0; 32], _state: state })
    }
}

/// The deployment the desk's presentations are bound to: the grants bench's, so the bench's
/// chains present here.
const HOST_ID: HostId = grants::HOST_ID;

/// The values of the holes a capability pins: the model API's system prompt.
fn pinned(name: &str) -> BTreeMap<u64, Vec<u8>> {
    let mut m = BTreeMap::new();
    if name == "model-messages" {
        m.insert(0, b"You are the lab's agent. Answer in one sentence.".to_vec());
    }
    m
}

fn lab(b: &Bench) -> Result<MutexGuard<'static, Option<Lab>>, String> {
    static LAB: OnceLock<Mutex<Option<Lab>>> = OnceLock::new();
    let mut guard = LAB.get_or_init(|| Mutex::new(None)).lock().unwrap_or_else(|e| e.into_inner());
    if guard.is_none() {
        *guard = Some(Lab::new(b, 0)?);
    }
    Ok(guard)
}

fn view_json(v: &HoleView) -> Value {
    match v {
        HoleView::Shown(s) => json!({"shown": String::from_utf8_lossy(s)}),
        HoleView::Hidden => json!("hidden"),
        HoleView::Committed(c) => json!({"committed_hex": hex(c)}),
    }
}

fn capability_json(name: &str, c: &Capability) -> Value {
    let o = c.object();
    json!({
        "name": name,
        "digest_hex": hex(&c.digest()),
        "server": String::from_utf8_lossy(&c.server),
        "method": String::from_utf8_lossy(&c.method),
        "target": String::from_utf8_lossy(&c.target),
        "slots": c.slots.iter().map(|(n, h)| json!({"name": String::from_utf8_lossy(n), "hole": h})).collect::<Vec<_>>(),
        "price": c.price,
        "op": c.op(),
        "object": {"bushel": o.bushel.to_string(), "instance_hex": hex(o.instance.as_bytes())},
        "host_scope": {"kind": "bushel", "bushel": o.bushel.to_string()},
        "call_scope": {"kind": "object", "bushel": o.bushel.to_string(), "instance_hex": hex(o.instance.as_bytes())},
    })
}

/// A record as JSON: what authorized the call and what became of it.
pub fn record_json(b: &Bench, r: &CallRecord) -> Value {
    let a = &r.auth;
    let outcome = match &r.outcome {
        Outcome::Witnessed { statement, run, index, prev } => json!({"witnessed": {
            "statement_hex": hex(statement),
            "statement_digest_hex": hex(&dregg_toolcall::keccak(b"", statement)),
            "run_hex": hex(run), "index": index, "prev_hex": hex(prev),
        }}),
        Outcome::Refused(c) => json!({"refused": {
            "clause": format!("{c:?}").split('(').next().unwrap_or("").to_lowercase(),
            "code": c.code(),
            "text": c.to_string(),
        }}),
    };
    json!({
        "digest_hex": hex(&r.digest()),
        "words": r.words().iter().map(|w| w.to_string()).collect::<Vec<_>>(),
        "auth": {
            "agent": b.handle_json(a.agent),
            "root": b.handle_json(a.root),
            "grant": b.grant_json(&a.grant),
            "capability_hex": hex(&a.capability),
            "args": a.args.iter().map(|(n, v)| json!({"name": String::from_utf8_lossy(n), "view": view_json(v)})).collect::<Vec<_>>(),
            "spent": a.spent,
            "era": a.era,
            "auth_digest_hex": hex(&a.digest()),
        },
        "outcome": outcome,
    })
}

fn slots(body: &Value) -> Result<Vec<SlotFill>, String> {
    let list = body.get("slots").and_then(Value::as_array).ok_or("\"slots\" must be an array of {name, value, view}")?;
    if list.len() > 16 {
        return Err("at most 16 slots".into());
    }
    list.iter()
        .map(|s| {
            let name = str_field(s, "name").ok_or("a slot needs \"name\"")?.as_bytes().to_vec();
            let value = str_field(s, "value").ok_or("a slot needs \"value\"")?.as_bytes().to_vec();
            if value.len() > 4096 {
                return Err("a slot value is at most 4096 bytes".to_string());
            }
            let view = match str_field(s, "view").unwrap_or("shown") {
                "shown" => HoleView::Shown(value.clone()),
                "hidden" => HoleView::Hidden,
                other => return Err(format!("a slot's view is shown | hidden, not {other:?}")),
            };
            Ok(SlotFill { name, value, view })
        })
        .collect()
}

fn call(b: &Bench, lab: &mut Lab, body: &Value) -> Result<Value, String> {
    let root = b.principal_of(body, "root")?;
    let record = b.record_of(root, body)?;
    let name = str_field(body, "capability").ok_or("missing \"capability\" (a name from status)")?;
    let shapes = shapes::all();
    let cap = shapes.iter().find(|(n, _)| *n == name).map(|(_, c)| c.clone()).ok_or_else(|| format!("no capability {name:?}"))?;
    let slots = slots(body)?;
    let args: Vec<(Vec<u8>, HoleView)> = slots.iter().map(|s| (s.name.clone(), s.view.clone())).collect();
    let action = presentation_action(&cap.digest(), &args, &lab.run, lab.index, &lab.prev);
    let agent_key = *b.member_key(grants::AGENT).ok_or("the bench has no agent")?;
    let message = record.presentation_message(&HOST_ID, &agent_key, cap.object(), action).ok_or("the chain is empty")?;
    let tag = b.sign_as(grants::AGENT, &message);
    let request = ToolRequest {
        presented: Presented { grant: record.clone(), agent_key, tag: tag.clone(), discharges: vec![], verifier_keys: vec![] },
        capability: cap.digest(),
        slots,
        run: lab.run,
        index: lab.index,
        prev: lab.prev,
    };
    let answer: ToolAnswer = match lab.desk.call(request, b.era()) {
        Ok(a) => a,
        Err(refusal) => {
            return Ok(json!({"outcome": "failed", "error": refusal.message, "journal_len": lab.desk.journal().len()}));
        }
    };
    let mut out = json!({"record": record_json(b, &answer.record), "journal_len": lab.desk.journal().len()});
    if let Outcome::Witnessed { statement, .. } = &answer.record.outcome {
        lab.index += 1;
        lab.prev = dregg_toolcall::keccak(b"", statement);
        let receipt = answer.receipt.as_deref().unwrap_or_default();
        let seats = PqtlsnWitness::pins(receipt)?;
        let owner = PrincipalGenesis::of_key(b.member_key(OWNER).ok_or("the bench has no owner")?).pin();
        let evidence = Evidence { record: &answer.record, capability: &cap, grant: &record, agent_key: &agent_key, tag: &tag, discharges: &[], verifier_keys: &[], receipt: Some(receipt) };
        let pins = Pins { host: &HOST_ID, owner: &owner, seats: &seats, roots: std::slice::from_ref(&lab.stand_in_root) };
        let verdict = verify_call(&evidence, &pins);
        out["receipt_hex"] = json!(hex(receipt));
        out["seat_pins_hex"] = json!(seats.iter().map(|p| hex(p)).collect::<Vec<_>>());
        out["response"] = json!(String::from_utf8_lossy(answer.response.as_deref().unwrap_or_default()));
        out["receiver"] = match verdict {
            Ok(()) => json!({"accepted": true}),
            Err(why) => json!({"accepted": false, "reason": format!("{why:?}")}),
        };
    }
    Ok(out)
}

fn status(b: &Bench, lab: &Lab) -> Value {
    json!({
        "capabilities": shapes::all().iter().map(|(n, c)| capability_json(n, c)).collect::<Vec<_>>(),
        "owner": OWNER,
        "agent": grants::AGENT,
        "era": b.era(),
        "stand_in": {"host": STAND_IN_HOST, "root_hex": hex(&lab.stand_in_root)},
        "notary": "pqtlsn, authenticated two-party engine, its seat in this process",
        "run_hex": hex(&lab.run),
        "journal_len": lab.desk.journal().len(),
    })
}

/// `POST /v1/lab/toolcalls/step`.
pub fn handle_step(body: &Value) -> (u16, Value) {
    let Some(action) = str_field(body, "action") else {
        return bad_request("missing \"action\" (status | call | journal | reset | episode)");
    };
    if action == "episode" {
        return match super::toolcall_episode::episode(body) {
            Ok(v) => (200, v),
            Err(e) => bad_request(e),
        };
    }
    let b = grants::bench();
    let mut guard = match lab(&b) {
        Ok(g) => g,
        Err(e) => return (500, json!({"error": e})),
    };
    let lab = guard.as_mut().expect("made above");
    match action {
        "status" => (200, status(&b, lab)),
        "journal" => (200, json!({"records": lab.desk.journal().iter().map(|r| record_json(&b, r)).collect::<Vec<_>>()})),
        "reset" => match Lab::new(&b, lab.runs + 1) {
            Ok(fresh) => {
                *lab = fresh;
                (200, status(&b, lab))
            }
            Err(e) => (500, json!({"error": e})),
        },
        "call" => match call(&b, lab, body) {
            Ok(v) => (200, v),
            Err(e) => bad_request(e),
        },
        other => bad_request(format!("unknown action {other:?} (status | call | journal | reset | episode)")),
    }
}
