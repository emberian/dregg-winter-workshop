//! An operatorless agent's episode of tool calls, sealed (`PanZk.ToolCall.Episode`).
//!
//! The agent (`CommonsMind` on the Lean-emitted integer model) has no key. Its keeper proves one
//! episode's thought; the host accepts the step on the certificate. The thought decides the
//! agent's tool calls through its pinned plan: every token is an intent that appends a note to
//! the notes service (pqtlsn-test-support's offline TLS server for `notes.example.test`), under
//! the agent's own tool grant of ten units a slice at five a note. The keeper hands the episode to
//! keygate's desk, which computes the calls itself, makes the admitted ones through the notary
//! in the episode's run and journals the refused one with its clause. A fresh receiver replays the
//! keeper step on its own copy of the agent, reads the episode from it, and accepts the journal
//! and receipts; a journal with a call dropped, an outcome changed, or a call of another episode
//! is refused. The credential reaches the server and appears in nothing returned.
//!
//! The journal is then the history of the agent's cell (`PanZk.ToolCall.JournalCell`, the class
//! `tool_journal.wprog` Lean compiled): the host opens the cell for the agent and journals each
//! record at the next sequence number, one cycle step a turn, and the receiver, who registered
//! the class itself, replays the turns it derives from the journal it checked and decides the
//! cell's receipt at the statement they reach.

use std::collections::BTreeMap;

use dregg_authmesh::{GrantScope, HostId};
use dregg_toolcall::{Capability, Clause, Intent, Outcome, Source, ToolPlan, shapes};
use dreggference_node::open_agent::{floor_page, tool_episode, OpenAgent, ProvedHost};
use dreggference_wire::tab_voucher::vault::UserVault;
use keygate_broker::toolcall::{Owner, ToolDesk, ToolRow};
use keygate_broker::{Broker, BrokerOptions, Caller};
use keygate_core::config::Config;
use keygate_core::secret::SecretBytes;
use keygate_core::Namespace;
use keygate_witness::{verify_episode, EpisodePins, PqtlsnWitness, Rejected, StandIn};
use panzk_zkvm::bushel_host::{AuthCtx, AuthGrant};
use panzk_zkvm::cell::{Cell, Class};
use panzk_zkvm::commons_mind::{
    clear_infer, constitution_digest, proved_pin, sealed_inbox_root, CognitionSubstrate, CommonsMindSpec,
    CommonsMindState, ConstitutionMode, HostInboxAnchor, KeylessVaultTreasury, NotaryAccessStructure,
    VerifiedBeacon, WakeupKind,
};
use panzk_zkvm::prefix_umem::{BitPrefix, PrefixRadixUmem, UmemRegionSlot};
use panzk_zktls::threshold_notary::NotaryCommittee;

/// The agent's notes account's API key, which only the broker holds.
const SECRET: &str = "sk-agent-notes-4d1c88a0e7b2";
const HOST: HostId = *b"keygate-agent-episode-deploymnt!";
const OPERATOR: Caller = Caller { uid: Some(0) };
const RESPONSE: &[u8] =
    b"HTTP/1.1 200 OK\r\ncontent-type: application/json\r\nContent-Length: 28\r\nConnection: close\r\n\r\n{\"id\":\"note-1\",\"saved\":true}";
const KEEPER: u64 = 777;

fn contains(hay: &[u8], needle: &[u8]) -> bool {
    hay.windows(needle.len()).any(|w| w == needle)
}

fn now() -> u64 {
    keygate_core::unix_time().unwrap()
}

fn model() -> clear_infer::Model {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/dsig-hypergraph/descriptors/clear_infer_nano.dsig.cbor");
    clear_infer::Model::load_pinned(&std::fs::read(path).unwrap(), clear_infer::CLEAR_INFER_NANO_PIN).unwrap()
}

/// The agent at genesis: 1000 in its vault, 990 of it floor, the integer model's pin, three
/// tokens a thought, its tool plan `plan`; its constitution is `[7]` and its cortex empty.
fn genesis(model: &clear_infer::Model, plan: &ToolPlan) -> OpenAgent {
    let (settle, owner, nonce) = ([0xA1; 32], [0xB2; 32], [0xC3; 32]);
    let spec = CommonsMindSpec {
        bushel_id: 9,
        instance_id: 1,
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
        notary_committee: NotaryCommittee::new(2, vec![[1; 50], [2; 50], [3; 50]]).unwrap(),
        frontier_access: NotaryAccessStructure::TeeAndCommittee { min_tees_of_m: (2, 3), committee_t_of_n: (2, 3) },
        successor_reaffirmations_k: 3,
        deprecation_window_eras: 2,
        min_worker_bond: 100,
        treasury: KeylessVaultTreasury { settle_dom: settle, vault_owner_pda: owner, vault_nonce: nonce, asset_mint: [0; 32], asset_decimals: 9 },
        open_weights: proved_pin(model, 65_536, 3, 6),
        tool_plan: Some(plan.digest()),
    };
    spec.validate().unwrap();
    let vault = UserVault::opened(owner, nonce, [0; 32], 9, settle, 1000, [0, 0]).unwrap();
    let tree = PrefixRadixUmem::branch(floor_page(&[], 10), PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin { carrier_digest: [0x22; 50] }));
    let mut state = CommonsMindState::new(&spec, tree.root(), 0, vault.free_balance, 0);
    state.fund_mail_gas(3).unwrap();
    OpenAgent { state, spec, vault, tree, constitution: vec![7], cortex: vec![], floor_log_words: 10 }
}

/// The agent's plan: every token of the model's vocabulary is a note, titled by its intent, its
/// text the thought (even intents) or the first mail message (odd ones). The grant covers the
/// notes host, `POST`, ten units a slice: two notes an episode.
fn plan(notes: &Capability) -> ToolPlan {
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
        scope: GrantScope::Bushel(Capability::host_bushel(&notes.server)),
        ops: 1 << 2,
        cap: 10,
    }
}

/// The journal class as Lean compiled it (`scripts/emit-all` job `panzk/tool-journal`), from the
/// vacant start of two zero words.
fn journal_class() -> Class {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../panzk/crates/panzk-zkvm/artifacts");
    let read = |name: &str| std::fs::read(format!("{dir}/{name}")).unwrap_or_else(|e| panic!("{name}: {e} (run scripts/emit-all)"));
    Class::from_lean(&read("tool_journal.wprog"), &read("tool_journal.ports"), vec![0, 0]).unwrap()
}

/// The turns that journal `journal` in a vacant cell under `ctx`, as `Cell::call` lays their
/// words: the opening, then one `record` a record at sequence numbers `1, 2, ..` with the four
/// words of its digest and its clause word (`JournalCell.recordEntry`).
fn journal_calls(ctx: &AuthCtx, journal: &[dregg_toolcall::CallRecord]) -> Vec<Vec<u64>> {
    let context = |selector: u32| [ctx.caller(), ctx.acts_for(selector), ctx.grant().offset, ctx.slice_end(), ctx.verified_era()];
    let mut calls = vec![[&[0u64; 7][..], &context(0)].concat()];
    for (k, r) in journal.iter().enumerate() {
        let w = r.words();
        let clause = match &r.outcome {
            Outcome::Witnessed { .. } => 0,
            Outcome::Refused(c) => u64::from(c.code()),
        };
        calls.push([&[1, k as u64 + 1, w[0], w[1], w[2], w[3], clause][..], &context(1)].concat());
    }
    calls
}

#[test]
fn an_operatorless_agents_episode_of_tool_calls_is_sealed_and_a_fresh_receiver_checks_it() {
    let model = model();
    let notes = shapes::all().into_iter().find(|(n, _)| *n == "notes-append").unwrap().1;
    let plan = plan(&notes);

    // The keeper proves the episode's thought; the agent's host accepts the step.
    let mut agent = genesis(&model, &plan);
    let mail = vec![vec![9u32]];
    let inbox = HostInboxAnchor {
        sealed_inbox_root: sealed_inbox_root(&mail),
        seal_slot: 10,
        beacon: Some(VerifiedBeacon { slot: 11, value: [0x88; 32] }),
    };
    let gas = WakeupKind::ExternalMail { mail_gas_escrow: 3 };
    let step = agent.keeper_step_proved(&model, KEEPER, &inbox, &mail, gas, 0, 3).unwrap();
    agent.apply(&ProvedHost { model: &model }, inbox, &step).unwrap();
    let episode = tool_episode(&agent.spec, &plan, &step, 0).unwrap();
    assert_eq!(episode.thought.len(), 3);
    eprintln!("thought {:?}", episode.thought);

    // The broker holds the agent's notes account; its desk serves the capability as the agent's own.
    let dir = tempfile::tempdir().unwrap();
    let config = "[broker]\ndeployment = \"development\"\nretention_s = 600\n\n\
        [services.notes]\norigin = \"https://notes.example.test\"\nmethods = [\"POST\"]\nbuffered_paths = [\"/v1/notes\"]\n";
    Broker::init_state(dir.path()).unwrap();
    let broker = Broker::open(dir.path(), Config::parse(config).unwrap(), BrokerOptions::default()).unwrap();
    broker.set(Namespace::Service, "notes", SecretBytes::new(SECRET.as_bytes().to_vec()), false, false, OPERATOR).unwrap();
    let servers = StandIn::new("notes.example.test", RESPONSE);
    let witness = PqtlsnWitness {
        connect: Box::new(servers.connector()),
        roots: vec![servers.root.clone()],
        now_unix: Box::new(now),
        seat: PqtlsnWitness::seat_from_seed(&[0x5e; 32]),
    };
    // The notary seat is the same in every session: a receiver pins it once.
    let seats = witness.seat_pins();
    let mut desk = ToolDesk::new(broker, HOST, Box::new(witness));
    desk.register(ToolRow { capability: notes.clone(), row: "notes".into(), pinned: BTreeMap::new(), owner: Owner::Agent(agent.spec.instance_id) })
        .unwrap();

    // The keeper hands the desk the episode; the desk computes the calls itself.
    let answers = desk.episode(&plan, &episode).unwrap();
    let outcomes: Vec<Option<Clause>> = answers
        .iter()
        .map(|a| match &a.record.outcome {
            Outcome::Witnessed { .. } => None,
            Outcome::Refused(c) => Some(c.clone()),
        })
        .collect();
    assert_eq!(outcomes, [None, None, Some(Clause::Budget)], "two notes fit the slice, the third does not");
    assert_eq!(answers.iter().map(|a| a.record.auth.spent).collect::<Vec<_>>(), [0, 5, 10]);
    let journal = desk.journal();
    assert_eq!(journal, answers.iter().map(|a| a.record.clone()).collect::<Vec<_>>());
    let receipts: Vec<Option<Vec<u8>>> = answers.iter().map(|a| a.receipt.clone()).collect();

    // A keeper that hands the desk the same episode again finds the meter moved: nothing is done.
    assert!(desk.episode(&plan, &episode).is_err());

    // The server received the credential twice; nothing returned contains it.
    let seen = servers.seen();
    assert_eq!(seen.len(), 2, "only the two admitted calls reached the server");
    for s in &seen {
        assert!(contains(&s.request, format!("authorization: Bearer {SECRET}").as_bytes()));
        assert!(contains(&s.request, b"\"title\":\"intent "));
    }
    for a in &answers {
        let mut given = a.record.auth.bytes();
        given.extend_from_slice(&a.record.outcome.bytes());
        given.extend(a.receipt.iter().flatten());
        given.extend(a.response.iter().flatten());
        assert!(!contains(&given, SECRET.as_bytes()), "the credential is in what the keeper got back");
    }

    // A fresh receiver: its own copy of the agent at genesis replays and accepts the keeper step,
    // reads the episode from it, and checks the journal against the plan it pins.
    let mut fresh = genesis(&model, &plan);
    fresh.apply(&ProvedHost { model: &model }, inbox, &step).unwrap();
    let read = tool_episode(&fresh.spec, &plan, &step, 0).unwrap();
    assert_eq!(read, episode);
    // A plan the spec does not pin gives no episode.
    let wider = ToolPlan { cap: 1000, ..plan.clone() };
    assert!(tool_episode(&fresh.spec, &wider, &step, 0).is_none());
    for r in receipts.iter().flatten() {
        assert_eq!(PqtlsnWitness::pins(r).unwrap(), seats);
    }
    let pins = EpisodePins { plan: &plan, seats: &seats, roots: std::slice::from_ref(&servers.root) };
    assert_eq!(verify_episode(&read, &journal, &receipts, &pins), Ok(()));

    // What it does not accept: a call dropped, a witnessed call reported refused, the refusal
    // reported as another clause, the two witnessed calls swapped, another episode's thought.
    let refused = |r: &mut Vec<dregg_toolcall::CallRecord>, k: usize, c: Clause| r[k].outcome = Outcome::Refused(c);
    let mut dropped = journal.clone();
    dropped.remove(2);
    assert!(verify_episode(&read, &dropped, &receipts[..2], &pins).is_err());
    let mut hidden = journal.clone();
    refused(&mut hidden, 1, Clause::Budget);
    assert!(matches!(verify_episode(&read, &hidden, &[receipts[0].clone(), None, None], &pins), Err(Rejected::Clause(_))));
    let mut relabeled = journal.clone();
    refused(&mut relabeled, 2, Clause::Scope);
    assert!(matches!(verify_episode(&read, &relabeled, &receipts, &pins), Err(Rejected::Clause(_))));
    let swapped = vec![journal[1].clone(), journal[0].clone(), journal[2].clone()];
    let swapped_receipts = vec![receipts[1].clone(), receipts[0].clone(), None];
    assert!(verify_episode(&read, &swapped, &swapped_receipts, &pins).is_err());
    let mut elsewhere = read.clone();
    elsewhere.thought[0] = (elsewhere.thought[0] + 1) % 16;
    assert!(verify_episode(&elsewhere, &journal, &receipts, &pins).is_err());
    let mut later = read.clone();
    later.canonical[0] ^= 1;
    assert!(matches!(verify_episode(&later, &journal, &receipts, &pins), Err(Rejected::Receipt(_))));

    // The journal as the agent's cell. The host answers for the agent's own grant on its cell,
    // opens the cell for the agent and journals each record at the next number.
    let class = journal_class();
    let id = agent.spec.instance_id;
    let target = agent.spec.target();
    let ctx = AuthCtx::of_grant(AuthGrant::own(id), target, episode.era).unwrap();
    let mut cell = Cell::open(&class, target, [1; 32]).unwrap();
    let calls = journal_calls(&ctx, &journal);
    for call in &calls {
        let turn = cell.call(&class, &ctx, call[0] as u32, &call[1..7]).unwrap();
        assert_eq!(turn.public.last(), Some(&0), "the turn is accepted");
    }
    assert_eq!(cell.tip().state, [journal.len() as u64 + 1, id], "three records leave number four, for the agent");
    assert_eq!(cell.pending(), calls);
    // A record at a number already journaled is refused (stale sequence) and changes nothing;
    // so is a second opening.
    let again = cell.call(&class, &ctx, 1, &calls[1][1..7]).unwrap();
    assert_eq!((again.public.last(), &again.after[..]), (Some(&7), &[journal.len() as u64 + 1, id][..]));
    let reopened = cell.call(&class, &ctx, 0, &[0; 6]).unwrap();
    assert_eq!(reopened.public.last(), Some(&14));
    cell.attest(&class, [2; 32]).unwrap();

    // The receiver registers the class itself, derives the turns from the journal it checked
    // and the two refused calls it was shown, and decides the receipt at the statement they
    // reach. A journal with its two witnessed records exchanged reaches another statement.
    let receiver = journal_class();
    assert_eq!(receiver.key_digests(), class.key_digests());
    let mut shown = journal_calls(&ctx, &journal);
    shown.push(shown[1].clone());
    shown.push(shown[0].clone());
    let (tip, turns) = receiver.replay(&shown).unwrap();
    assert_eq!(turns.len(), journal.len() + 3);
    let (proved, receipt) = cell.proved();
    assert_eq!(&tip, proved);
    receiver.verify(&tip, receipt).unwrap();
    let exchanged = [journal[1].clone(), journal[0].clone(), journal[2].clone()];
    let mut other = journal_calls(&ctx, &exchanged);
    other.push(other[1].clone());
    other.push(other[0].clone());
    let (elsewhere, _) = receiver.replay(&other).unwrap();
    assert_eq!(elsewhere.state, tip.state);
    assert!(receiver.verify(&elsewhere, receipt).is_err());
}
