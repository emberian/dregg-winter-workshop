// SPDX-License-Identifier: AGPL-3.0-or-later
//! Alice takes a name, and Bob, who has nothing but the network's address and its committee, finds her by it and pays her. The reader is the browser's own module
//! (`dreggference/web/wallet-ext/names-wasm`), and its root comes from an account that [`Net::shown`] has checked under a certified header.

use oblivious_naming::job::Job;
use oblivious_naming::mail;
use solana_squared_node::book::names_of;
use solana_squared_node::names::Published;

use super::*;

#[allow(dead_code)]
#[path = "../../../../../dreggference/web/wallet-ext/names-wasm/src/lib.rs"]
mod reader;
use reader::Desk;

/// Alice's wallet, as far as a name goes.
struct Named {
    secret: [u8; 32],
    account: [u8; 32],
    payment: Wallet,
}

impl Named {
    fn new(n: u8, account: [u8; 32]) -> Self {
        Named { secret: [n; 32], account, payment: Wallet::from_seed(&[n ^ 0x55; 32], &[n; 32]) }
    }

    fn job(&self, n: &Net, name: &str, replaces: Option<u64>, random: u8) -> Vec<u8> {
        let instance = wide(&n.inst)[..32].try_into().unwrap();
        let payment = self.payment.address(&self.payment.index(&[1; 8])).0;
        let scope = oblivious_naming::ledger::scope(&instance);
        Job { secret: self.secret, random: [random; 32], scope, guardians: [0; 32], replaces, account: self.account, solana: [0x50; 32], payment, name: name.into() }.to_bytes()
    }

    fn takes(&self, n: &Net, name: &str, replaces: Option<u64>, random: u8) -> MempoolAction {
        MempoolAction::Name { tx_hex: hex::encode(reader::prove(&self.job(n, name, replaces, random)).unwrap()) }
    }
}

/// A stranger's look-ups, and the bytes of each request that says anything of a name.
struct Stranger {
    desk: Desk,
    sent: Vec<(String, Vec<u8>)>,
}

impl Stranger {
    fn call(&mut self, request: Value, blob: &[u8]) -> Result<(Value, Vec<u8>), String> {
        self.desk.call(request.to_string().as_bytes(), blob)
    }

    /// Bytes from the node, or its answer to bytes.
    fn node(&mut self, n: &Net, path: &str, body: Option<Vec<u8>>) -> Vec<u8> {
        let (status, r) = http(if body.is_some() { "POST" } else { "GET" }, &format!("{}{path}", n.gateway), &[], body.as_deref());
        let mut out = Vec::new();
        r.into_reader().read_to_end(&mut out).unwrap();
        assert_eq!(status, 200, "{path}: {}", String::from_utf8_lossy(&out));
        self.sent.push((path.into(), body.unwrap_or_default()));
        out
    }

    /// Take the root, from the account that has it: whether the node would be asked privately.
    fn root(&mut self, n: &Net) -> bool {
        let v = ask("GET", &format!("{}/names", n.gateway), None).unwrap();
        let key = key_of(&unhex(&v["key_hex"]).try_into().unwrap());
        let state = n.shown(&key).account.as_vk().unwrap().commitment;
        let root = json!({ "root": { "root": v["root_hex"], "lettersChain": v["letters_chain_hex"], "letters": v["letters"], "studio": v["studio_hex"], "doors": v["doors_hex"], "account": v["key_hex"],
            "state": hex::encode(&state[..32]), "instance": hex_of(&n.inst) } });
        self.call(root.clone(), &[]).unwrap();
        // Another account's state is not taken, nor another root for this one.
        let mut lie = root.clone();
        lie["root"]["account"] = json!(hex::encode([7; 32]));
        assert!(Desk::default().call(lie.to_string().as_bytes(), &[]).is_err());
        let mut lie = root;
        lie["root"]["letters"] = json!("77");
        assert!(Desk::default().call(lie.to_string().as_bytes(), &[]).is_err());
        v["private"].as_bool().unwrap()
    }

    fn find(&mut self, n: &Net, name: &str) -> Value {
        if !self.root(n) {
            let whole = self.node(n, "/names/whole", None);
            self.call(json!("whole"), &whole).unwrap();
            return self.call(json!({ "find": { "name": name } }), &[]).unwrap().0;
        }
        let tables = self.node(n, "/names/tables", None);
        self.call(json!("tables"), &tables).unwrap();
        let (_, key) = self.call(json!({ "keys": { "random": hex::encode([self.sent.len() as u8; 32]) } }), &[]).unwrap();
        let id = self.node(n, "/names/key", Some(key));
        let (_, first) = self.call(json!({ "ask": { "name": name } }), &[]).unwrap();
        let reply = self.node(n, "/names/ask", Some([&id[..], &[0], &first].concat()));
        let (_, second) = self.call(json!("record"), &reply).unwrap();
        let reply = self.node(n, "/names/ask", Some([&id[..], &[1], &second].concat()));
        self.call(json!("finish"), &reply).unwrap().0
    }
}

/// What a request looks like to who answers it: its path, and how long it is.
fn seen(sent: &[(String, Vec<u8>)]) -> Vec<(String, usize)> {
    sent.iter().map(|(p, b)| (p.clone(), b.len())).collect()
}

/// `private` is whether the look-ups are private queries, or the whole directory.
fn found_and_paid(private: bool) {
    let n = Net::made(
        |o| o.pool = false,
        |made| {
            let c = RoleConfig::load(&made.light_client).unwrap();
            RoleConfig { private_names_from: Some(if private { 0 } else { u32::MAX as usize }), ..c }.save(&made.light_client).unwrap();
        },
    );
    let (alice, bob) = (user(70), user(71));
    [&alice, &bob].into_iter().for_each(|k| n.open_account(k));
    let [at_alice, at_bob] = [&alice, &bob].map(|k| address_of(&account_of(k)));
    n.deposit(&at_bob, 9_000_000);
    let here = Named::new(3, at_alice);

    // --- Taking it ---
    let seq = n.act(|_| here.takes(&n, "alice", None, 1));
    let Published { entries, letters, .. } = names_of(&n.served(1, seq).data).unwrap();
    assert_eq!((entries.len(), entries[0].record_seq, letters.len()), (1, 0, 0), "whoever has the batch's data has the entry");
    assert!(!entries[0].to_bytes().windows(5).any(|w| w == b"alice"));
    let eve = Named::new(4, at_bob);
    assert!(n.refused("a name that somebody has", |_| eve.takes(&n, "alice", None, 2)).contains("NameAlreadyRegistered"));
    assert!(n.refused("a change by somebody else", |_| eve.takes(&n, "alice", Some(0), 3)).contains("OwnerAuthMismatch"));
    let broken = here.takes(&n, "alicia", None, 4);
    n.refused("a proof of something else", |_| {
        let MempoolAction::Name { tx_hex } = &broken else { unreachable!() };
        let mut b = hex::decode(tx_hex).unwrap();
        let at = b.len() - 100;
        b[at] ^= 1;
        MempoolAction::Name { tx_hex: hex::encode(b) }
    });
    // The account that has the root is nobody's, though everybody knows its keys.
    let root_of = key_of(&oblivious_naming::ledger::ACCOUNT);
    n.refused("a payment into the directory's account", |slot| {
        let MempoolAction::TransferOrExit { salt, from, from_new_commitment, to_new_commitment, lamports, asset, token_amount, fee, auth_hex, signer_pubkey_hex, .. } =
            n.transfer([1, 2, 3, 4], &bob, To::Account(&alice), 5, None, slot)
        else { unreachable!() };
        MempoolAction::TransferOrExit { salt, from, from_new_commitment, to: Some(root_of), to_new_commitment, to_new_vk: None, exit_recipient_hex: None, lamports, asset, token_amount, fee, auth_hex, signer_pubkey_hex }
    });

    // --- Finding her ---
    let mut stranger = Stranger { desk: Desk::default(), sent: vec![] };
    let v = stranger.find(&n, "alice");
    assert_eq!((text(&v["account"]), text(&v["name"])), (&hex::encode(at_alice)[..], "alice"));
    let one = stranger.sent.len();
    assert_eq!(stranger.find(&n, "nobody"), Value::Null, "the gap between two names shows that this one is not there");
    let (first, second) = stranger.sent.split_at(one);
    assert_eq!(seen(first), seen(second), "the node sees the same of a name that is there and of one that is not");
    let keys = [b"alice".to_vec(), oblivious_naming::derive_name_key("alice").unwrap().to_vec()];
    assert!(stranger.sent.iter().all(|(_, b)| keys.iter().all(|k| !b.windows(k.len()).any(|w| w == &k[..]))));
    let v = stranger.find(&n, "alice");

    // --- What Bob calls her ---
    stranger.call(json!({ "pin": { "petname": "Alice K" } }), &[]).unwrap();
    assert_eq!(stranger.find(&n, "alice")["petname"], "Alice K");

    // --- Paying her ---
    let (seed, lamports) = ([0x5E; 32], 1_000_000u64);
    let (link, slot_salt) = (Keys::new(seed), n.salt());
    let to = home_of(&link.vk(), None, &COMMITMENT, 0);
    n.act(|slot| {
        let from = account_of(&bob);
        let tx = tx_of(&slot_salt, &[], [from, to].into_iter());
        let s = n.shown(&from);
        let paid = n.leg(&tx, &from, &s, &vk_of(&VkDesc::Signer(addr(&bob))), &COMMITMENT, Moves::lamports(-(lamports as i64)), s.nonce, slot);
        let got = Claim::Leg { tx, key: to, commitment: COMMITMENT, moves: Moves::lamports(lamports as i64), before: COMMITMENT, vk: link.vk(), nonce: 0, slot }.digest(&n.inst).unwrap();
        MempoolAction::TransferOrExit {
            salt: slot_salt, from, from_new_commitment: COMMITMENT, to: Some(to), to_new_commitment: Some(COMMITMENT), to_new_vk: Some(link.vk()), exit_recipient_hex: None,
            lamports, asset: NATIVE, token_amount: 0, fee: 0,
            auth_hex: [hex::encode(bob.sign(&wide(&paid)).to_bytes()), hex::encode(link.sign(0, &got).unwrap().to_bytes())].join(","),
            signer_pubkey_hex: Some(format!("{},", hex::encode(addr(&bob)))),
        }
    });
    let (_, envelope) = stranger.call(json!({ "seal": { "to": v["payment"], "seed": hex::encode(seed), "random": hex::encode([9; 32]) } }), &[]).unwrap();
    let seq = n.act(|_| MempoolAction::NameLetter { envelope_hex: hex::encode(&envelope) });
    assert_eq!(names_of(&n.served(1, seq).data).unwrap().letters, [envelope]);
    // She reads every letter, and one opens.
    let letters = ask("GET", &format!("{}/names/letters/0", n.gateway), None).unwrap();
    let opened: Vec<_> = letters.as_array().unwrap().iter().filter_map(|l| mail::open(&here.payment, &unhex(&l["envelope_hex"]))).collect();
    assert_eq!(opened.iter().map(|s| **s).collect::<Vec<_>>(), [seed]);
    assert!(letters.as_array().unwrap().iter().all(|l| mail::open(&eve.payment, &unhex(&l["envelope_hex"])).is_none()));
    assert_eq!(n.shown(&to).lamports, lamports, "what the seed opens is there for her to take");

    // --- And the name goes on ---
    let elsewhere = Named { account: [0x77; 32], ..Named::new(3, at_alice) };
    n.act(|_| elsewhere.takes(&n, "alice", Some(0), 5));
    let v = stranger.find(&n, "alice");
    assert_eq!((text(&v["account"]), text(&v["changes"]), &v["warning"]), (&hex::encode([0x77; 32])[..], "1", &Value::Null));
}

#[test]
fn a_name_is_found_and_paid_by_the_whole_directory() {
    found_and_paid(false);
}

#[test]
fn a_name_is_found_and_paid_by_private_queries() {
    found_and_paid(true);
}

#[path = "names_v2.rs"]
mod v2;
