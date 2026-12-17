//! An agent with a narrowed grant calls a web2 service through keygate and the pqtlsn notary.
//!
//! The service is pqtlsn-test-support's offline TLS 1.3 server answering for
//! `notes.example.test` under a test root; the capability is `PanZk.ToolCall.Shapes.notesAppend`,
//! loaded from the bytes Lean writes. The account owner grants the agent `POST` on that host with a
//! budget of 12 units (a call costs 5) until an hour from now. Inside the grant a call succeeds and
//! leaves a record and a receipt that a fresh receiver accepts; outside it (another host, a slot the
//! capability does not have, an expired grant, past the budget) the call is refused with the clause
//! named and the refusal is journaled; the credential reaches the server and appears in nothing
//! the agent gets back.

use std::collections::BTreeMap;
use std::net::TcpStream;
use std::sync::{Arc, Mutex};
use std::thread::JoinHandle;

use dregg_authmesh::{AuthGrant, GrantRecord, GrantScope, HostId, MLDSA44_AUTH_CONTEXT, PrincipalGenesis};
use dregg_toolcall::{Capability, Clause, HoleView, Outcome, SlotFill, presentation_action};
use keygate_broker::toolcall::{Presented, ToolAnswer, ToolDesk, ToolRequest, ToolRow};
use keygate_broker::{Broker, BrokerOptions, Caller};
use keygate_core::Namespace;
use keygate_core::config::Config;
use keygate_core::secret::SecretBytes;
use keygate_witness::{Evidence, Pins, PqtlsnWitness, Rejected, verify_call};
use pqtlsn_crypto::tls13::{CipherSuite, NamedGroup};
use pqtlsn_test_support::server::{self, Seen, ServerFault, Shape};
use qsag_cred::{MlDsaLevel, MlDsaSigningKey, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};

/// `Capability.bytes PanZk.ToolCall.Shapes.notesAppend`.
const NOTES_APPEND: &str = "12000000000000006e6f7465732e6578616d706c652e746573740400000000000000504f535409000000000000002f76312f6e6f74657303000000000000000d00000000000000617574686f72697a6174696f6e0100000000000000000c00000000000000636f6e74656e742d747970650010000000000000006170706c69636174696f6e2f6a736f6e0a00000000000000636f6e6e656374696f6e000500000000000000636c6f736509000000000000000009000000000000007b227469746c65223a00010000000000000022010000000000000000000100000000000000220008000000000000002c2274657874223a00010000000000000022010100000000000000000100000000000000220001000000000000007d0000000000000000020000000000000005000000000000007469746c6500000000000000000400000000000000746578740100000000000000000500000000000000";
/// `Capability.bytes PanZk.ToolCall.Shapes.mailSend`.
const MAIL_SEND: &str = "0e000000000000006170692e726573656e642e636f6d0400000000000000504f535407000000000000002f656d61696c7303000000000000000d00000000000000617574686f72697a6174696f6e0100000000000000000c00000000000000636f6e74656e742d747970650010000000000000006170706c69636174696f6e2f6a736f6e0a00000000000000636f6e6e656374696f6e000500000000000000636c6f736513000000000000000008000000000000007b2266726f6d223a000100000000000000220013000000000000006167656e744064726567672e6578616d706c65000100000000000000220006000000000000002c22746f223a0001000000000000005b00010000000000000022001400000000000000656d62657240656d6265722e736f667477617265000100000000000000220001000000000000005d000b000000000000002c227375626a656374223a00010000000000000022010000000000000000000100000000000000220008000000000000002c2274657874223a00010000000000000022010100000000000000000100000000000000220001000000000000007d0000000000000000020000000000000007000000000000007375626a65637400000000000000000400000000000000746578740100000000000000003200000000000000";

/// The notes account's API key, which only the broker holds.
const SECRET: &str = "sk-notes-live-7f3a9c2e1b5d8f04";
const HOST: HostId = *b"keygate-toolcall-test-deployment";
const OPERATOR: Caller = Caller { uid: Some(0) };
const RESPONSE: &[u8] = b"HTTP/1.1 200 OK\r\ncontent-type: application/json\r\nContent-Length: 28\r\nConnection: close\r\n\r\n{\"id\":\"note-1\",\"saved\":true}";

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn contains(hay: &[u8], needle: &[u8]) -> bool {
    hay.windows(needle.len()).any(|w| w == needle)
}

struct Key {
    pk: [u8; 1312],
    sk: MlDsaSigningKey,
}

impl Key {
    fn new(seed: u8) -> Self {
        let (pk, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[seed; 32]);
        Key { pk: pk.try_into().unwrap(), sk }
    }
    fn id(&self) -> u64 {
        PrincipalGenesis::of_key(&self.pk).id()
    }
    fn sign(&self, msg: &[u8]) -> Vec<u8> {
        ml_dsa_sign_deterministic(&self.sk, msg, MLDSA44_AUTH_CONTEXT).unwrap()
    }
}

/// The owner's grant to the agent: `child` from the owner's own grant, tagged by the owner.
fn grant(owner: &Key, child: AuthGrant) -> GrantRecord {
    let mut record = GrantRecord::default();
    let message = record.delegation_message(&HOST, owner.id(), &child);
    record.push(owner.pk, child, owner.sign(&message));
    record
}

fn now() -> u64 {
    keygate_core::unix_time().unwrap()
}

/// A stand-in server per connection for one host, under one test PKI.
struct Servers {
    root: Vec<u8>,
    leaf: Vec<u8>,
    key: Vec<u8>,
    seen: Arc<Mutex<Vec<JoinHandle<Seen>>>>,
}

impl Servers {
    fn new(host: &str) -> Self {
        let (pki, key) = server::pki_named(host);
        Servers { root: pki.root_der.clone(), leaf: pki.leaf_der().to_vec(), key, seen: Arc::default() }
    }
    fn connect(&self) -> impl Fn(&str) -> std::io::Result<TcpStream> + Send + Sync + 'static {
        let (root, leaf, key, seen) = (self.root.clone(), self.leaf.clone(), self.key.clone(), self.seen.clone());
        move |_server: &str| {
            let pki = server::pki_from_der(root.clone(), leaf.clone(), &key);
            let (port, h) = server::serve_shaped(pki, NamedGroup::X25519MlKem768, CipherSuite::ChaCha20Poly1305Sha256, ServerFault::None, Shape::Bytes(RESPONSE));
            seen.lock().unwrap().push(h);
            TcpStream::connect(("127.0.0.1", port))
        }
    }
}

struct Agent<'a> {
    key: Key,
    record: GrantRecord,
    notes: &'a Capability,
}

impl Agent<'_> {
    fn ask(&self, cap: &Capability, slots: Vec<SlotFill>, run: [u8; 32], index: u64, prev: [u8; 32]) -> ToolRequest {
        let args: Vec<(Vec<u8>, HoleView)> = slots.iter().map(|s| (s.name.clone(), s.view.clone())).collect();
        let action = presentation_action(&cap.digest(), &args, &run, index, &prev);
        let message = self.record.presentation_message(&HOST, &self.key.pk, cap.object(), action).unwrap();
        ToolRequest {
            presented: Presented { grant: self.record.clone(), agent_key: self.key.pk, tag: self.key.sign(&message) },
            capability: cap.digest(),
            slots,
            run,
            index,
            prev,
        }
    }
    fn note(&self, title: &str, text: &str, run: [u8; 32], index: u64, prev: [u8; 32]) -> ToolRequest {
        let slots = vec![
            SlotFill { name: b"title".to_vec(), value: title.as_bytes().to_vec(), view: HoleView::Shown(title.as_bytes().to_vec()) },
            SlotFill { name: b"text".to_vec(), value: text.as_bytes().to_vec(), view: HoleView::Hidden },
        ];
        self.ask(self.notes, slots, run, index, prev)
    }
}

#[test]
fn a_tool_call_inside_its_grant_is_witnessed_and_outside_it_is_refused_by_clause() {
    let notes = Capability::from_bytes(&unhex(NOTES_APPEND)).unwrap();
    let mail = Capability::from_bytes(&unhex(MAIL_SEND)).unwrap();
    let owner = Key::new(1);
    let agent_key = Key::new(2);

    // The broker holds the notes API key.
    let dir = tempfile::tempdir().unwrap();
    let config = "[broker]\ndeployment = \"development\"\nretention_s = 600\n\n\
        [services.notes]\norigin = \"https://notes.example.test\"\nmethods = [\"POST\"]\nbuffered_paths = [\"/v1/notes\"]\n\n\
        [services.mail]\norigin = \"https://api.resend.com\"\nmethods = [\"POST\"]\nbuffered_paths = [\"/emails\"]\n";
    Broker::init_state(dir.path()).unwrap();
    let broker = Broker::open(dir.path(), Config::parse(config).unwrap(), BrokerOptions::default()).unwrap();
    broker.set(Namespace::Service, "notes", SecretBytes::new(SECRET.as_bytes().to_vec()), false, false, OPERATOR).unwrap();
    broker.set(Namespace::Service, "mail", SecretBytes::new(b"re_mail_secret_000".to_vec()), false, false, OPERATOR).unwrap();

    let servers = Servers::new("notes.example.test");
    let witness = PqtlsnWitness { connect: Box::new(servers.connect()), roots: vec![servers.root.clone()], now_unix: Box::new(now) };
    let mut desk = ToolDesk::new(broker, HOST, Box::new(witness));
    let owner_pin = PrincipalGenesis::of_key(&owner.pk).pin();
    for (cap, row) in [(&notes, "notes"), (&mail, "mail")] {
        desk.register(ToolRow { capability: cap.clone(), row: row.into(), pinned: BTreeMap::new(), owner: owner_pin }).unwrap();
    }

    // The owner narrows its own grant to POST on the notes host, 12 units, one hour.
    let t = now();
    let narrowed = AuthGrant {
        root: owner.id(),
        holder: agent_key.id(),
        scope: GrantScope::Bushel(Capability::host_bushel(&notes.server)),
        ops_mask: 1 << 2,
        offset: 0,
        cap: 12,
        expiry_era: t + 3600,
        caveats: vec![],
    };
    let agent = Agent { record: grant(&owner, narrowed.clone()), key: agent_key, notes: &notes };
    let run = [7u8; 32];
    let zero = [0u8; 32];

    let first = desk.call(agent.note("groceries", "eggs, \"oat\" milk\nand bread", run, 0, zero), t).unwrap();
    let Outcome::Witnessed { statement, .. } = &first.record.outcome else { panic!("refused: {:?}", first.record.outcome) };
    let prev = dregg_toolcall::keccak(b"", statement);

    // Outside the grant: a slot the capability does not have, another host, an expired grant.
    let mut slots = vec![
        SlotFill { name: b"title".to_vec(), value: b"x".to_vec(), view: HoleView::Shown(b"x".to_vec()) },
        SlotFill { name: b"text".to_vec(), value: b"y".to_vec(), view: HoleView::Hidden },
    ];
    slots.push(SlotFill { name: b"tags".to_vec(), value: b"z".to_vec(), view: HoleView::Shown(b"z".to_vec()) });
    let unknown = desk.call(agent.ask(&notes, slots, run, 1, prev), t).unwrap();
    let mail_slots = vec![
        SlotFill { name: b"subject".to_vec(), value: b"hi".to_vec(), view: HoleView::Shown(b"hi".to_vec()) },
        SlotFill { name: b"text".to_vec(), value: b"hello".to_vec(), view: HoleView::Hidden },
    ];
    let other_host = desk.call(agent.ask(&mail, mail_slots, run, 1, prev), t).unwrap();
    let stale = Agent { record: grant(&owner, AuthGrant { expiry_era: t - 10, ..narrowed.clone() }), key: Key::new(2), notes: &notes };
    let expired = desk.call(stale.note("late", "too late", run, 1, prev), t).unwrap();

    // Inside again, then past the budget (5 + 5 + 5 > 12).
    let second = desk.call(agent.note("errands", "post office", run, 1, prev), t).unwrap();
    let Outcome::Witnessed { statement: s2, .. } = &second.record.outcome else { panic!("refused: {:?}", second.record.outcome) };
    let over = desk.call(agent.note("more", "one too many", run, 2, dregg_toolcall::keccak(b"", s2)), t).unwrap();

    let clause = |a: &ToolAnswer| match &a.record.outcome {
        Outcome::Refused(c) => Some(c.clone()),
        Outcome::Witnessed { .. } => None,
    };
    assert_eq!(clause(&unknown), Some(Clause::UnknownSlot(b"tags".to_vec())));
    assert_eq!(clause(&other_host), Some(Clause::Scope));
    assert_eq!(clause(&expired), Some(Clause::Expired));
    assert_eq!(clause(&over), Some(Clause::Budget));
    assert_eq!(second.record.auth.spent, 5);
    assert_eq!(over.record.auth.spent, 10);

    // Every call is journaled once, in order, refusals included.
    let journal = desk.journal();
    let answers = [&first, &unknown, &other_host, &expired, &second, &over];
    assert_eq!(journal.len(), answers.len());
    for (r, a) in journal.iter().zip(answers) {
        assert_eq!(r.digest(), a.record.digest());
    }

    // The server received the credential; the agent received it nowhere.
    let seen: Vec<Seen> = servers.seen.lock().unwrap().drain(..).map(|h| h.join().unwrap()).collect();
    assert_eq!(seen.len(), 2, "only the two admitted calls reached the server");
    for s in &seen {
        assert!(s.client_finished_ok);
        assert!(contains(&s.request, format!("authorization: Bearer {SECRET}").as_bytes()));
    }
    for a in answers {
        let mut given = a.record.auth.bytes();
        given.extend_from_slice(&a.record.outcome.bytes());
        given.extend(a.receipt.iter().flatten());
        given.extend(a.response.iter().flatten());
        assert!(!contains(&given, SECRET.as_bytes()), "the credential is in what the agent got back");
    }
    assert_eq!(first.response.as_deref(), Some(RESPONSE));

    // A fresh receiver: the owner's pin, the deployment, the seats' keys and the test root.
    for (a, presented_by) in [(&first, &agent), (&second, &agent)] {
        let receipt = a.receipt.as_deref().unwrap();
        let seats = PqtlsnWitness::pins(receipt).unwrap();
        let Outcome::Witnessed { run: r, index, prev: p, .. } = &a.record.outcome else { unreachable!() };
        let action = presentation_action(&a.record.auth.capability, &a.record.auth.args, r, *index, p);
        let message = presented_by.record.presentation_message(&HOST, &presented_by.key.pk, notes.object(), action).unwrap();
        let tag = presented_by.key.sign(&message);
        let evidence = Evidence { record: &a.record, capability: &notes, grant: &presented_by.record, agent_key: &presented_by.key.pk, tag: &tag, receipt: Some(receipt) };
        let pins = Pins { host: &HOST, owner: &owner_pin, seats: &seats, roots: std::slice::from_ref(&servers.root) };
        assert_eq!(verify_call(&evidence, &pins), Ok(()));
        // The same receipt under another call's authorization is not this call.
        let mut other = a.record.clone();
        other.auth.args[0].1 = HoleView::Shown(b"something else".to_vec());
        let evidence = Evidence { record: &other, ..evidence };
        assert!(matches!(verify_call(&evidence, &pins), Err(Rejected::Presentation(_) | Rejected::Receipt(_))));
    }
    // A refusal checks as the clause the admission names for it.
    for a in [&unknown, &other_host, &expired, &over] {
        let cap = if a.record.auth.capability == mail.digest() { &mail } else { &notes };
        let pins = Pins { host: &HOST, owner: &owner_pin, seats: &[], roots: &[] };
        let evidence = Evidence { record: &a.record, capability: cap, grant: &agent.record, agent_key: &agent.key.pk, tag: &[], receipt: None };
        assert_eq!(verify_call(&evidence, &pins), Ok(()));
    }
}
