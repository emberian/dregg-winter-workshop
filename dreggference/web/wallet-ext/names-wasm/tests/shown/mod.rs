// SPDX-License-Identifier: AGPL-3.0-or-later
//! A ledger's directory as a node shows it, with its committee: what the desk is called with, and what a node answers.
#![allow(dead_code)]
use dsig_field::keccak::{digest50_framed, digest50_to_words, keccak_p12, turboshake256};
use dsig_realcrypto::sha256::sha256;
use oblivious_naming::toprf::{RateIssuer, RateTokenAdmission, ToprfBlindRequest, ToprfCommitteeSetup};
use oblivious_naming::{DirectoryRoot, job::Job, ledger, remote::active::RecordServer};
use serde_json::{Value, json};
use solana2_names::Desk;

pub const INSTANCE: [u8; 32] = [0x11; 32];
pub const EPOCH: u64 = 7;
/// What a lease costs: to whom, how much, for how long, and the slots after it in which it can still be renewed.
pub const LEASE: ([u8; 32], u64, u64, u64) = ([0x77; 32], 1_000_000, 10_000, 48);
type Root = [u64; 4];

fn compress(a: &Root, b: &Root) -> Root {
    let mut s = [0; 25];
    s[..4].copy_from_slice(a);
    s[4..8].copy_from_slice(b);
    (s[8], s[16]) = (0x1f, 1 << 63);
    keccak_p12(&mut s);
    [s[0], s[1], s[2], s[3]]
}
fn chain(l: &[Root]) -> Root {
    l.iter().fold([0; 4], |x, y| compress(&x, y))
}
fn words(b: &[u8]) -> Root {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}
fn bytes(r: Root) -> [u8; 32] {
    std::array::from_fn(|i| r[i / 8].to_le_bytes()[i % 8])
}
fn wide(d: &[u8; 50]) -> [Root; 2] {
    let w = digest50_to_words(d);
    [[w[0], w[1], w[2], w[3]], [w[4], w[5], w[6], 0]]
}
fn short(d: &[u8; 50]) -> Root {
    let [a, b] = wide(d);
    compress(&a, &b)
}
fn hash<const N: usize>(b: &[u8]) -> [u8; N] {
    let mut out = [0; N];
    turboshake256(b, 0x1f, &mut out);
    out
}

pub fn call(d: &mut Desk, request: Value, blob: &[u8]) -> Result<(Value, Vec<u8>), String> {
    d.call(request.to_string().as_bytes(), blob)
}
pub fn v2(d: &mut Desk, op: Value, blob: &[u8]) -> Result<(Value, Vec<u8>), String> {
    call(d, json!({ "v2": op }), blob)
}

/// A committee of three, of whom two evaluate a name.
pub struct Network {
    pub setup: ToprfCommitteeSetup,
    pub params: Vec<u8>,
    issuer: RateIssuer,
    tickets: std::cell::Cell<u8>,
}

/// The directory at a slot.
pub struct Shown {
    pub root: Value,
    pub terms: Value,
    pub pin: [u8; 32],
    pub server: RecordServer,
}

impl Network {
    pub fn new() -> Self {
        let setup = ToprfCommitteeSetup::deal_deterministic(EPOCH, 2, 3, &[55; 32]).unwrap();
        let params = setup.public.to_bytes();
        Self { setup, params, issuer: RateIssuer::new([99; 32]), tickets: 0.into() }
    }

    pub fn top(&self) -> String {
        hex::encode(self.setup.public.key_commit())
    }

    /// A ticket that nobody has used.
    pub fn ticket(&self) -> String {
        self.tickets.set(self.tickets.get() + 1);
        hex::encode(&self.issuer.issue(EPOCH, &[0, 1], [self.tickets.get(); 32]).unwrap().to_bytes()[..])
    }

    /// What the two seats answer to a blinded name.
    pub fn evaluates(&self, request: &[u8]) -> Vec<u8> {
        let request = ToprfBlindRequest::from_bytes(request).unwrap();
        let seat = |s: &oblivious_naming::toprf::ToprfSeat| {
            s.evaluate_blind(&self.setup.public, &request, &[0, 1], &mut RateTokenAdmission::new(EPOCH, self.issuer.issuer_pin())).unwrap().to_bytes()
        };
        self.setup.seats[..2].iter().flat_map(seat).collect()
    }

    /// Record `seq` of the handle `name` at the directory's place `at`, of whoever has `secret`, as their wallet makes it.
    pub fn record(&self, name: &str, at: u64, secret: u8, seq: u64) -> Vec<u8> {
        let mut d = Desk::default();
        let locator = json!({ "kind": "GlobalHandle", "handle": name });
        let (_, blind) = v2(&mut d, json!({ "begin": { "instance": hex::encode(INSTANCE), "locator": locator, "random": "21".repeat(32), "committee": self.top(), "token": self.ticket() } }), &self.params).unwrap();
        let shares = self.evaluates(&blind);
        if seq == 1 {
            // A first registration has the committee's receipt beside it.
            let (_, proof) = v2(&mut d, json!({ "issue": { "random": "44".repeat(32) } }), &shares).unwrap();
            let receipts: Vec<u8> = self.setup.seats[..2].iter().flat_map(|s| s.certify(&self.setup.public, &proof).unwrap()).collect();
            assert_eq!(v2(&mut d, json!("certified"), &receipts).unwrap().0["step"], "ready");
        } else {
            v2(&mut d, json!("unblind"), &shares).unwrap();
        }
        let meta = json!({ "mode": "global_handle", "slot": at.to_string(), "expiry": "9000", "recordSeq": seq.to_string(), "toprfKeyCommit": self.top() }).to_string();
        let job = Job {
            secret: [secret; 32], random: [seq as u8; 32], scope: ledger::scope(&INSTANCE), guardians: [0; 32], replaces: None,
            account: [secret; 32], solana: [secret + 100; 32], payment: [secret; 1584], name: name.into(),
        };
        let job = [&b"DRGNV2J1"[..], &(meta.len() as u32).to_le_bytes(), meta.as_bytes(), &job.to_bytes()].concat();
        let (_, signed) = v2(&mut d, json!("register"), &job).unwrap();
        hex::decode(serde_json::from_slice::<Value>(&signed).unwrap()["record"].as_str().unwrap()).unwrap()
    }

    /// The directory of `records`, `slots` after the last of them came.
    pub fn shows(&self, records: &[Vec<u8>], slots: u64) -> Shown {
        self.shows_edited(records, slots, 0)
    }

    /// The same, by an account that dates the last edit `ahead` slots after it.
    pub fn shows_edited(&self, records: &[Vec<u8>], slots: u64, ahead: u64) -> Shown {
        let scope = ledger::scope(&INSTANCE);
        let first = RecordServer::new(scope, EPOCH, Some(&self.setup.public), records).unwrap().descriptor;
        let mut pre: [u8; 397] = first[8 + DirectoryRoot::BYTES..][..397].try_into().unwrap();
        let edited = u64::from_le_bytes(pre[381..389].try_into().unwrap());
        let (slot, edited) = (edited + slots, edited + ahead);
        pre[381..389].copy_from_slice(&slot.to_le_bytes());
        let server = RecordServer::from_account(scope, &pre, Some(&self.setup.public), records).unwrap();
        let pin = sha256(&server.descriptor);

        let (count, next) = (records.len() as u64, records.len() as u64 + 1);
        let ([g0, mut g1], [r0, mut r1]) = (wide(&pre[15..65].try_into().unwrap()), wide(&pre[65..115].try_into().unwrap()));
        (g1[3], r1[3]) = (next, count);
        let (mail, log) = ([0; 4], [0x31, 0x32, 0x33, 0x34]);
        let meta = chain(&[g0, g1, r0, r1, words(&pre[281..313]), [edited, 0, 0, 0], mail, log]);
        let directory = compress(&words(&hash::<50>(&pre)[..32]), &meta);
        // The roster: who signs what the seats answer.
        let pk = dreggference_wire::mldsa44::MLDSA44_PK_LEN;
        let mut roster = [[0; 4]; 11];
        roster[0] = [2, 3, 0, 0];
        for (to, key) in roster[1..].iter_mut().zip(self.params[self.params.len() - 3 * pk..].chunks_exact(pk)) {
            *to = words(&hash::<32>(key));
        }
        let (treasury, price, most, grace) = LEASE;
        let home = digest50_framed(b"solana-squared.directory-home/v3", &[&scope]);
        let dir_authority = chain(&[short(self.setup.public.key_commit()), short(&home), words(&treasury), [price, most, grace, 0], chain(&roster)]);
        let (shape, edit, gate, studio_pin) = ([1; 4], [2; 4], [3; 4], [4; 4]);
        let authority = chain(&[dir_authority, shape]);
        let config = chain(&[authority, edit, gate, studio_pin]);
        let (studio, doors) = ([5; 50], [6; 32]);
        let state = ledger::state(&bytes(directory), &studio, &doors, &bytes(config));

        let h = |r: Root| hex::encode(bytes(r));
        let frame = json!({
            "directory": h(directory), "meta": h(meta), "studio": hex::encode(&studio[..32]), "doors": hex::encode(doors), "config": h(config),
            "authority": h(authority), "dirAuthority": h(dir_authority), "credShape": h(shape), "editPin": h(edit), "gatePin": h(gate), "studioPin": h(studio_pin),
            "mailRoot": h(mail), "v2Chain": h(log), "liveCount": count.to_string(), "nextFree": next.to_string(), "metaSlot": edited.to_string(), "mailCount": "0",
            "treasury": hex::encode(treasury), "lamports": price.to_string(), "slots": most.to_string(), "graceSlots": grace.to_string(), "roster": h(chain(&roster)),
        });
        let said = json!({
            "scope": hex::encode(scope), "snapshot": hex::encode(pin), "preimage": hex::encode(pre), "toprfKeyCommit": self.top(), "nextSlot": next, "web": true, "count": count,
        });
        Shown {
            root: json!({ "account": hex::encode(ledger::ACCOUNT), "state": hex::encode(state), "instance": hex::encode(INSTANCE), "boundFrame": frame }),
            terms: json!({ "v2": said, "boundFrame": frame }),
            pin, server,
        }
    }

    /// The desk takes the directory, and what it says of the terms.
    pub fn takes(&self, d: &mut Desk, s: &Shown) -> Value {
        assert_eq!(call(d, json!({ "root": s.root }), &[]).unwrap(), (Value::Null, vec![]));
        v2(d, json!({ "terms": s.terms }), &self.params).unwrap().0
    }

    /// The question that begins a look-up of `name` in the snapshot of `pin`.
    pub fn begin(&self, name: &str, pin: &[u8; 32]) -> Value {
        json!({ "begin": { "instance": hex::encode(INSTANCE), "locator": { "kind": "GlobalHandle", "handle": name }, "pin": hex::encode(pin), "token": self.ticket(), "random": "33".repeat(32) } })
    }

    /// Look `name` up in the snapshot of `s`, which the desk has taken: the page's way, which asks nobody for the record.
    pub fn walks(&self, d: &mut Desk, s: &Shown, name: &str) -> Result<Value, String> {
        let (_, blind) = v2(d, self.begin(name, &s.pin), &s.server.descriptor)?;
        v2(d, json!("unblind"), &self.evaluates(&blind))?;
        let said = v2(d, json!({ "walk": { "path": [], "slot": "", "batch": "9", "opening": "" } }), &[]).map(|w| w.0);
        v2(d, json!("cancel"), &[])?;
        said
    }

    /// Look `name` up in `s`, which the desk has taken, by a private query for its record.
    pub fn finds(&self, d: &mut Desk, s: &Shown, name: &str) -> Result<Value, String> {
        let (_, blind) = v2(d, self.begin(name, &s.pin), &s.server.descriptor)?;
        v2(d, json!("unblind"), &self.evaluates(&blind))?;
        let (_, query) = v2(d, json!({ "ask": { "random": "88".repeat(32) } }), &[])?;
        Ok(v2(d, json!("finish"), &s.server.answer(&query).unwrap())?.0)
    }
}
