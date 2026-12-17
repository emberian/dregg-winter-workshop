// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The `episode` action of `POST /v1/lab/toolcalls/step`: an operatorless agent's episode of tool
//! calls (`PanZk.ToolCall.Episode`), from genesis to a fresh receiver's verdict.
//!
//! A visitor narrows the agent's tool plan (`scope`: the notes host, the one note call shape, or
//! another host; `cap`: the slice of one epoch, a note costing 5) and writes it mail. The lab
//! makes a `CommonsMind` agent whose spec pins that plan (`CommonsMindSpec::tool_plan`), thinking
//! with the Lean-emitted integer model; its keeper proves one episode's thought on the mail and
//! the host accepts the step on the certificate. Every token of the thought is an intent of the
//! plan: a note to the stand-in notes service (pqtlsn's offline TLS server for
//! `notes.example.test`), titled by the intent, its text the thought or the mail. A broker that
//! holds the agent's notes account makes the episode (`ToolDesk::episode`): the calls the grant
//! admits are witnessed by the pqtlsn notary in the episode's run, the others are journaled with
//! their clause. A fresh receiver replays the keeper step on its own copy of the agent, reads the
//! episode from it under the pinned plan, and checks the journal and receipts
//! (`keygate_witness::verify_episode`).
//!
//! Request: `{"action": "episode", "mail": TEXT, "scope": "host" | "call" | "other_host",
//! "cap": UNITS, "beacon": 0..255}` (all optional; mail is read as tokens of the model's
//! vocabulary of 16, one per byte, as many as the model's positions leave beside the
//! constitution and a three-token thought). Reply: the plan (its digest, scope and slice), the
//! thought, the episode's run, every record with its receipt, the credential check, and the
//! receiver's verdict.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use dregg_authmesh::{GrantScope, HostId};
use dregg_toolcall::{shapes, Capability, Intent, Outcome, Source, ToolPlan};
use dreggference_wire::tab_voucher::vault::UserVault;
use keygate_broker::toolcall::{Owner, ToolDesk, ToolRow};
use keygate_broker::{Broker, BrokerOptions, Caller};
use keygate_core::config::Config;
use keygate_core::secret::SecretBytes;
use keygate_core::Namespace;
use keygate_witness::{verify_episode, EpisodePins, PqtlsnWitness, StandIn};
use panzk_zkvm::commons_mind::{
    clear_infer, constitution_digest, proved_pin, sealed_inbox_root, CognitionSubstrate, CommonsMindSpec,
    CommonsMindState, ConstitutionMode, HostInboxAnchor, KeylessVaultTreasury, NotaryAccessStructure,
    VerifiedBeacon, WakeupKind,
};
use panzk_zkvm::prefix_umem::{BitPrefix, PrefixRadixUmem, UmemRegionSlot};
use panzk_zktls::threshold_notary::NotaryCommittee;
use serde_json::{json, Value};

use super::hex;
use crate::open_agent::{floor_page, tool_episode, OpenAgent, ProvedHost};

const STAND_IN_HOST: &str = "notes.example.test";
const STAND_IN_RESPONSE: &[u8] =
    b"HTTP/1.1 200 OK\r\ncontent-type: application/json\r\nContent-Length: 28\r\nConnection: close\r\n\r\n{\"id\":\"note-1\",\"saved\":true}";
/// The agent's notes account's key, which only the lab's broker holds.
const SECRET: &str = "lab-agent-notes-credential-held-by-the-broker";
const HOST: HostId = *b"dregg-lab-toolcall-episode-desk!";
const KEEPER: u64 = 777;
const AGENT: u64 = 1;

fn now_unix() -> u64 {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0)
}

fn model() -> Result<&'static clear_infer::Model, String> {
    static MODEL: OnceLock<Result<clear_infer::Model, String>> = OnceLock::new();
    MODEL
        .get_or_init(|| {
            let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/dsig-hypergraph/descriptors/clear_infer_nano.dsig.cbor");
            let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e} (scripts/emit-all dsig/clear-infer)"))?;
            clear_infer::Model::load_pinned(&bytes, clear_infer::CLEAR_INFER_NANO_PIN).map_err(|e| format!("{e:?}"))
        })
        .as_ref()
        .map_err(Clone::clone)
}

/// The agent's plan: every token of the model's vocabulary of 16 is a note, titled by its
/// intent, its text the thought (even intents) or the first mail message (odd ones), under the
/// visitor's scope and slice.
fn plan(notes: &Capability, scope: GrantScope, cap: u64) -> ToolPlan {
    ToolPlan {
        intents: (0..16)
            .map(|k| Intent {
                capability: notes.clone(),
                slots: vec![
                    (b"title".to_vec(), Source::Lit(format!("intent {k}").into_bytes())),
                    (b"text".to_vec(), if k % 2 == 0 { Source::Thought } else { Source::Mail(0) }),
                ],
            })
            .collect(),
        scope,
        ops: 1 << 2,
        cap,
    }
}

/// The agent at genesis, its spec pinning `plan`: 1000 in its vault, 990 of it floor, the integer
/// model's pin, three tokens a thought, constitution `[7]`, empty cortex.
fn genesis(model: &clear_infer::Model, plan: &ToolPlan) -> Result<OpenAgent, String> {
    let (settle, owner, nonce) = ([0xA1; 32], [0xB2; 32], [0xC3; 32]);
    let spec = CommonsMindSpec {
        bushel_id: 9,
        instance_id: AGENT,
        constitution_digest: constitution_digest(&[7]),
        constitution_mode: ConstitutionMode::Immutable,
        initial_substrate: CognitionSubstrate::OpenWeights,
        floor_prefix: BitPrefix::from_bits([false]),
        extension_prefix: BitPrefix::from_bits([true]),
        max_epoch_spend: 9,
        floor_reserve: 990,
        min_mail_gas: 1,
        dormancy_eras: 8,
        min_lease_bond: 10,
        notary_committee: NotaryCommittee::new(2, vec![[1; 50], [2; 50], [3; 50]]).map_err(|e| format!("{e:?}"))?,
        frontier_access: NotaryAccessStructure::TeeAndCommittee { min_tees_of_m: (2, 3), committee_t_of_n: (2, 3) },
        successor_reaffirmations_k: 3,
        deprecation_window_eras: 2,
        min_worker_bond: 100,
        treasury: KeylessVaultTreasury { settle_dom: settle, vault_owner_pda: owner, vault_nonce: nonce, asset_mint: [0; 32], asset_decimals: 9 },
        open_weights: proved_pin(model, 65_536, 3, 6),
        tool_plan: Some(plan.digest()),
    };
    spec.validate().map_err(|e| e.to_string())?;
    let vault = UserVault::opened(owner, nonce, [0; 32], 9, settle, 1000, [0, 0]).map_err(|e| format!("{e:?}"))?;
    let tree = PrefixRadixUmem::branch(floor_page(&[], 10), PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin { carrier_digest: [0x22; 50] }));
    let mut state = CommonsMindState::new(&spec, tree.root(), 0, vault.free_balance, 0);
    state.fund_mail_gas(3).map_err(|e| e.to_string())?;
    Ok(OpenAgent { state, spec, vault, tree, constitution: vec![7], cortex: vec![], floor_log_words: 10 })
}

fn contains(hay: &[u8], needle: &[u8]) -> bool {
    hay.windows(needle.len()).any(|w| w == needle)
}

/// The `episode` action.
pub fn episode(body: &Value) -> Result<Value, String> {
    let model = model()?;
    let notes = shapes::all().into_iter().find(|(n, _)| *n == "notes-append").map(|(_, c)| c).ok_or("no notes capability")?;
    let scope = match body.get("scope").and_then(Value::as_str).unwrap_or("host") {
        "host" => GrantScope::Bushel(Capability::host_bushel(&notes.server)),
        "call" => GrantScope::on(notes.object()),
        "other_host" => GrantScope::Bushel(Capability::host_bushel(b"api.github.com")),
        other => return Err(format!("scope is host | call | other_host, not {other:?}")),
    };
    let cap = match body.get("cap") {
        None | Some(Value::Null) => 10,
        Some(v) => v.as_u64().filter(|c| *c <= 1_000_000).ok_or("cap is a number of units, at most 1000000")?,
    };
    let beacon = match body.get("beacon") {
        None | Some(Value::Null) => 0x88,
        Some(v) => v.as_u64().filter(|b| *b < 256).ok_or("beacon is a byte")? as u8,
    };
    let text = body.get("mail").and_then(Value::as_str).unwrap_or("hello");
    // The model holds `context` positions: the constitution's one token, the mail and the
    // thought's three draws (the last draw needs no position of its own).
    let room = model.context().saturating_sub(3).max(1);
    let mail: Vec<Vec<u32>> = vec![text.bytes().take(room).map(|b| u32::from(b) % 16).collect()];
    let plan = plan(&notes, scope, cap);

    // The keeper proves the episode's thought; the agent's host accepts the step.
    let mut agent = genesis(model, &plan)?;
    let inbox = HostInboxAnchor {
        sealed_inbox_root: sealed_inbox_root(&mail),
        seal_slot: 10,
        beacon: Some(VerifiedBeacon { slot: 11, value: [beacon; 32] }),
    };
    let gas = WakeupKind::ExternalMail { mail_gas_escrow: 3 };
    let step = agent.keeper_step_proved(model, KEEPER, &inbox, &mail, gas, 0, 3)?;
    agent.apply(&ProvedHost { model }, inbox, &step).map_err(|e| e.to_string())?;
    let episode = tool_episode(&agent.spec, &plan, &step, 0).ok_or("the step is not an open-weights step of this plan")?;

    // The broker holds the agent's notes account and makes the episode.
    let state = tempfile::tempdir().map_err(|e| e.to_string())?;
    let config = "[broker]\ndeployment = \"development\"\nretention_s = 600\n\n\
        [services.notes]\norigin = \"https://notes.example.test\"\nmethods = [\"POST\"]\nbuffered_paths = [\"/v1/notes\"]\n";
    Broker::init_state(state.path()).map_err(|e| e.to_string())?;
    let broker = Broker::open(state.path(), Config::parse(config).map_err(|e| e.to_string())?, BrokerOptions::default())
        .map_err(|e| e.to_string())?;
    broker
        .set(Namespace::Service, "notes", SecretBytes::new(SECRET.as_bytes().to_vec()), false, false, Caller { uid: None })
        .map_err(|e| e.to_string())?;
    let servers = StandIn::new(STAND_IN_HOST, STAND_IN_RESPONSE);
    let witness = PqtlsnWitness {
        connect: Box::new(servers.connector()),
        roots: vec![servers.root.clone()],
        now_unix: Box::new(now_unix),
        seat: PqtlsnWitness::seat_from_seed(&dregg_toolcall::keccak(b"dregg.lab.toolcalls.seat.v1", &[])),
    };
    let seats = witness.seat_pins();
    let mut desk = ToolDesk::new(broker, HOST, Box::new(witness));
    desk.register(ToolRow { capability: notes.clone(), row: "notes".into(), pinned: BTreeMap::new(), owner: Owner::Agent(AGENT) })
        .map_err(|e| e.message)?;
    let answers = desk.episode(&plan, &episode).map_err(|e| e.message)?;
    let journal = desk.journal();
    let receipts: Vec<Option<Vec<u8>>> = answers.iter().map(|a| a.receipt.clone()).collect();
    let credential_returned = answers.iter().any(|a| {
        let mut given = a.record.auth.bytes();
        given.extend_from_slice(&a.record.outcome.bytes());
        given.extend(a.receipt.iter().flatten());
        given.extend(a.response.iter().flatten());
        contains(&given, SECRET.as_bytes())
    });
    let reached = servers.seen().len();

    // A fresh receiver: its own agent at genesis under the same plan replays the step and checks.
    let mut fresh = genesis(model, &plan)?;
    let verdict = fresh
        .apply(&ProvedHost { model }, inbox, &step)
        .map_err(|e| format!("the keeper step: {e}"))
        .and_then(|_| tool_episode(&fresh.spec, &plan, &step, 0).ok_or_else(|| "no episode under the pinned plan".to_string()))
        .and_then(|read| {
            let pins = EpisodePins { plan: &plan, seats: &seats, roots: std::slice::from_ref(&servers.root) };
            verify_episode(&read, &journal, &receipts, &pins).map_err(|r| format!("{r:?}"))
        });

    let records: Vec<Value> = answers
        .iter()
        .map(|a| {
            let r = &a.record;
            let outcome = match &r.outcome {
                Outcome::Witnessed { statement, index, prev, .. } => json!({"witnessed": {
                    "statement_digest_hex": hex(&dregg_toolcall::keccak(b"", statement)),
                    "index": index, "prev_hex": hex(prev),
                }}),
                Outcome::Refused(c) => json!({"refused": {"code": c.code(), "text": c.to_string()}}),
            };
            json!({
                "digest_hex": hex(&r.digest()),
                "words": r.words().iter().map(|w| w.to_string()).collect::<Vec<_>>(),
                "spent": r.auth.spent,
                "args": r.auth.args.iter().map(|(n, v)| json!({"name": String::from_utf8_lossy(n), "view": format!("{v:?}")})).collect::<Vec<_>>(),
                "auth_digest_hex": hex(&r.auth.digest()),
                "outcome": outcome,
                "receipt_hex": a.receipt.as_deref().map(hex),
                "response": a.response.as_deref().map(|b| String::from_utf8_lossy(b).into_owned()),
            })
        })
        .collect();
    Ok(json!({
        "plan": {
            "digest_hex": hex(&plan.digest()),
            "scope": body.get("scope").and_then(Value::as_str).unwrap_or("host"),
            "cap": cap,
            "price_per_note": notes.price,
            "intents": plan.intents.len(),
        },
        "agent": AGENT,
        "mail": mail,
        "thought": episode.thought,
        "episode_run_hex": hex(&episode.run()),
        "records": records,
        "spent": episode.spent(&plan),
        "server_reached": reached,
        "credential_returned": credential_returned,
        "seat_pins_hex": seats.iter().map(|p| hex(p)).collect::<Vec<_>>(),
        "receiver": match verdict {
            Ok(()) => json!({"accepted": true}),
            Err(why) => json!({"accepted": false, "reason": why}),
        },
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn refusals(v: &Value) -> Vec<Option<u64>> {
        v["records"].as_array().unwrap().iter().map(|r| r["outcome"]["refused"]["code"].as_u64()).collect()
    }

    /// The route's episode under the notes host with a ten-unit slice: two notes witnessed and the
    /// third refused for budget; under another host every call refused for scope and nothing
    /// reaches the server. A fresh receiver accepts both, and the credential is in neither reply.
    #[test]
    fn route_episode_inside_and_outside_the_agents_grant() {
        let inside = episode(&json!({"action": "episode", "mail": "hello", "scope": "host", "cap": 10})).unwrap();
        assert_eq!(refusals(&inside), [None, None, Some(4)], "{inside}");
        assert_eq!(inside["server_reached"], 2);
        assert_eq!(inside["spent"], 10);
        assert_eq!(inside["receiver"]["accepted"], true, "{}", inside["receiver"]);
        assert_eq!(inside["credential_returned"], false);

        let outside = episode(&json!({"action": "episode", "mail": "hello", "scope": "other_host", "cap": 10})).unwrap();
        assert_eq!(refusals(&outside), [Some(2), Some(2), Some(2)], "{outside}");
        assert_eq!(outside["server_reached"], 0);
        assert_eq!(outside["receiver"]["accepted"], true, "{}", outside["receiver"]);
        assert_ne!(inside["plan"]["digest_hex"], outside["plan"]["digest_hex"]);
        assert!(episode(&json!({"action": "episode", "scope": "everywhere"})).is_err());
    }
}
