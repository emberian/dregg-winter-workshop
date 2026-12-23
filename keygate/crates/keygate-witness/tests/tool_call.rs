//! An agent with a narrowed grant calls a web2 service through keygate and the pqtlsn notary.
//!
//! The service is pqtlsn-test-support's offline TLS 1.3 server answering for
//! `notes.example.test` under a test root; the capability is `PanZk.ToolCall.Shapes.notesAppend`,
//! loaded from the bytes Lean writes. The account owner grants the agent `POST` on that host with a
//! budget of 12 units (a call costs 5) until an hour from now. Inside the grant a call succeeds and
//! leaves a record and a receipt that a fresh receiver accepts; outside it (another host, a slot the
//! capability does not have, an expired grant, past the budget) the call is refused with the clause
//! named and the refusal is journaled; the credential reaches the server and appears in nothing
//! the agent gets back. A grant that waits on a third party's caveat is refused without the
//! verifier's discharge, admitted once with it, and the same discharge is not admitted twice.

use std::collections::BTreeMap;

use dregg_authmesh::{
    AuthGrant, DischargeToken, GrantRecord, GrantScope, HostId, MLDSA44_AUTH_CONTEXT, PrincipalGenesis, SignedDischarge, ThirdPartyCaveat,
    discharge_message, host_bound_message,
};
use dregg_toolcall::{Capability, Clause, HoleView, Outcome, SlotFill, presentation_action};
use keygate_broker::toolcall::{Owner, Presented, ToolAnswer, ToolDesk, ToolRequest, ToolRow};
use keygate_broker::{Broker, BrokerOptions, Caller};
use keygate_core::Namespace;
use keygate_core::config::Config;
use keygate_core::secret::SecretBytes;
use keygate_witness::{Evidence, Pins, PqtlsnWitness, Rejected, StandIn, verify_call};
use dsig_mldsa::{MlDsaLevel, MlDsaSigningKey, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};

/// The notes account's API key, which only the broker holds.
const SECRET: &str = "sk-notes-live-7f3a9c2e1b5d8f04";
const HOST: HostId = *b"keygate-toolcall-test-deployment";
const OPERATOR: Caller = Caller { uid: Some(0) };
const RESPONSE: &[u8] = b"HTTP/1.1 200 OK\r\ncontent-type: application/json\r\nContent-Length: 28\r\nConnection: close\r\n\r\n{\"id\":\"note-1\",\"saved\":true}";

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

struct Agent<'a> {
    key: Key,
    record: GrantRecord,
    notes: &'a Capability,
    /// Discharges for the grant's third-party caveats, and their verifiers' keys.
    discharges: Vec<SignedDischarge>,
    verifier_keys: Vec<[u8; 1312]>,
}

impl Agent<'_> {
    fn ask(&self, cap: &Capability, slots: Vec<SlotFill>, run: [u8; 32], index: u64, prev: [u8; 32]) -> ToolRequest {
        let args: Vec<(Vec<u8>, HoleView)> = slots.iter().map(|s| (s.name.clone(), s.view.clone())).collect();
        let action = presentation_action(&cap.digest(), &args, &run, index, &prev);
        let message = self.record.presentation_message_discharged(&HOST, &self.key.pk, cap.object(), action, &self.discharges).unwrap();
        ToolRequest {
            presented: Presented {
                grant: self.record.clone(),
                agent_key: self.key.pk,
                tag: self.key.sign(&message),
                discharges: self.discharges.clone(),
                verifier_keys: self.verifier_keys.clone(),
            },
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
    let shapes = dregg_toolcall::shapes::all();
    let shape = |name: &str| shapes.iter().find(|(n, _)| *n == name).map(|(_, c)| c.clone()).unwrap();
    let (notes, mail) = (shape("notes-append"), shape("mail-send"));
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

    let servers = StandIn::new("notes.example.test", RESPONSE);
    let witness = PqtlsnWitness { connect: Box::new(servers.connector()), roots: vec![servers.root.clone()], now_unix: Box::new(now), seat: PqtlsnWitness::seat_from_seed(&[0x5e; 32]) };
    let mut desk = ToolDesk::new(broker, HOST, Box::new(witness));
    let owner_pin = PrincipalGenesis::of_key(&owner.pk).pin();
    for (cap, row) in [(&notes, "notes"), (&mail, "mail")] {
        desk.register(ToolRow { capability: cap.clone(), row: row.into(), pinned: BTreeMap::new(), owner: Owner::Principal(owner_pin) }).unwrap();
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
    let agent = Agent { record: grant(&owner, narrowed.clone()), key: agent_key, notes: &notes, discharges: vec![], verifier_keys: vec![] };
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
    let stale = Agent {
        record: grant(&owner, AuthGrant { expiry_era: t - 10, ..narrowed.clone() }),
        key: Key::new(2),
        notes: &notes,
        discharges: vec![],
        verifier_keys: vec![],
    };
    let expired = desk.call(stale.note("late", "too late", run, 1, prev), t).unwrap();

    // Inside again, then past the budget (5 + 5 + 5 > 12).
    let second = desk.call(agent.note("errands", "post office", run, 1, prev), t).unwrap();
    let Outcome::Witnessed { statement: s2, .. } = &second.record.outcome else { panic!("refused: {:?}", second.record.outcome) };
    let over = desk.call(agent.note("more", "one too many", run, 2, dregg_toolcall::keccak(b"", s2)), t).unwrap();

    // A grant that waits on verifier 3's caveat 77: refused without its discharge, admitted with
    // it, and the same one-shot discharge is not admitted again.
    let verifier = Key::new(3);
    let waiting = AuthGrant { caveats: vec![ThirdPartyCaveat { verifier: verifier.id(), caveat_id: 77 }], ..narrowed.clone() };
    let token = DischargeToken {
        verifier: verifier.id(),
        caveat_id: 77,
        subject: agent.key.id(),
        target_scope: GrantScope::Bushel(Capability::host_bushel(&notes.server)),
        discharge_nonce: 1,
        call_bind: None,
        expiry_era: t + 600,
    };
    let signed = SignedDischarge { token, tag: verifier.sign(&host_bound_message(&HOST, &discharge_message(&token))), transcript: None };
    let undischarged = Agent { record: grant(&owner, waiting.clone()), key: Key::new(2), notes: &notes, discharges: vec![], verifier_keys: vec![] };
    let discharged = Agent { discharges: vec![signed], verifier_keys: vec![verifier.pk], ..Agent { record: grant(&owner, waiting), key: Key::new(2), notes: &notes, discharges: vec![], verifier_keys: vec![] } };
    let run3 = [8u8; 32];
    let no_discharge = desk.call(undischarged.note("wait", "for the third party", run3, 0, zero), t).unwrap();
    let third = desk.call(discharged.note("approved", "after the third party", run3, 0, zero), t).unwrap();
    let Outcome::Witnessed { statement: s3, .. } = &third.record.outcome else { panic!("refused: {:?}", third.record.outcome) };
    assert_eq!(third.record.auth.discharges, vec![token]);
    let replayed = desk.call(discharged.note("again", "same discharge", run3, 1, dregg_toolcall::keccak(b"", s3)), t).unwrap();

    let clause = |a: &ToolAnswer| match &a.record.outcome {
        Outcome::Refused(c) => Some(c.clone()),
        Outcome::Witnessed { .. } => None,
    };
    assert_eq!(clause(&unknown), Some(Clause::UnknownSlot(b"tags".to_vec())));
    assert_eq!(clause(&other_host), Some(Clause::Scope));
    assert_eq!(clause(&expired), Some(Clause::Expired));
    assert_eq!(clause(&over), Some(Clause::Budget));
    assert_eq!(clause(&no_discharge), Some(Clause::Caveat));
    assert_eq!(clause(&replayed), Some(Clause::Presentation));
    assert_eq!(second.record.auth.spent, 5);
    assert_eq!(over.record.auth.spent, 10);

    // Every call is journaled once, in order, refusals included.
    let journal = desk.journal();
    let answers = [&first, &unknown, &other_host, &expired, &second, &over, &no_discharge, &third, &replayed];
    assert_eq!(journal.len(), answers.len());
    for (r, a) in journal.iter().zip(answers) {
        assert_eq!(r.digest(), a.record.digest());
    }

    // The server received the credential; the agent received it nowhere.
    let seen = servers.seen();
    assert_eq!(seen.len(), 3, "only the three admitted calls reached the server");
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
    for (a, presented_by) in [(&first, &agent), (&second, &agent), (&third, &discharged)] {
        let receipt = a.receipt.as_deref().unwrap();
        let seats = PqtlsnWitness::pins(receipt).unwrap();
        let Outcome::Witnessed { run: r, index, prev: p, .. } = &a.record.outcome else { unreachable!() };
        let action = presentation_action(&a.record.auth.capability, &a.record.auth.args, r, *index, p);
        let message = presented_by
            .record
            .presentation_message_discharged(&HOST, &presented_by.key.pk, notes.object(), action, &presented_by.discharges)
            .unwrap();
        let tag = presented_by.key.sign(&message);
        let evidence = Evidence {
            record: &a.record,
            capability: &notes,
            grant: &presented_by.record,
            agent_key: &presented_by.key.pk,
            tag: &tag,
            discharges: &presented_by.discharges,
            verifier_keys: &presented_by.verifier_keys,
            receipt: Some(receipt),
        };
        let pins = Pins { host: &HOST, owner: &owner_pin, seats: &seats, roots: std::slice::from_ref(&servers.root) };
        assert_eq!(verify_call(&evidence, &pins), Ok(()));
        // The same receipt under another call's authorization is not this call.
        let mut other = a.record.clone();
        other.auth.args[0].1 = HoleView::Shown(b"something else".to_vec());
        let evidence = Evidence { record: &other, ..evidence };
        assert!(matches!(verify_call(&evidence, &pins), Err(Rejected::Presentation(_) | Rejected::Receipt(_))));
    }
    // A refusal checks as the clause the admission names for it.
    for a in [&unknown, &other_host, &expired, &over, &no_discharge] {
        let cap = if a.record.auth.capability == mail.digest() { &mail } else { &notes };
        let pins = Pins { host: &HOST, owner: &owner_pin, seats: &[], roots: &[] };
        let evidence = Evidence {
            record: &a.record,
            capability: cap,
            grant: &agent.record,
            agent_key: &agent.key.pk,
            tag: &[],
            discharges: &[],
            verifier_keys: &[],
            receipt: None,
        };
        assert_eq!(verify_call(&evidence, &pins), Ok(()));
    }
}
