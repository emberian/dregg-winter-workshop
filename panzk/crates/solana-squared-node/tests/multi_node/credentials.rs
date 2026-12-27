// SPDX-License-Identifier: AGPL-3.0-or-later
//! A browser that has a credential, against the processes of a network: it asks the gateway alone. The issuer is at the sequencer, the committee checks each act, the faucet is a process
//! of its own, and any of them may be away for a while.

use super::*;
use panzk_zkvm::solana_squared::credentials::Credential;
use panzk_zkvm::uniform_blind_vc::vc_hold;
use solana_squared_node::credentials::{claim_subject, vote_subject};

#[path = "../holder/mod.rs"]
mod holder;
use holder::{ACTED, act, act_claim_bound, act_vote_bound, hash as h32, policy};
use panzk_zkvm::solana_squared::shielded_note::words as root_words;

const FAUCET: &str = "credential-faucet";

struct Holder<'a> {
    n: &'a Net,
    slot: u64,
    attrs: [u64; 6],
    blind: [u64; 3],
}

impl<'a> Holder<'a> {
    fn enrolled(n: &'a Net, attrs: [u64; 6], blind: [u64; 3]) -> Self {
        let r = n.post("/credentials/enroll", &json!({ "attrs": attrs.map(|a| a.to_string()), "hold": hex::encode(vc_hold(&blind)) })).unwrap();
        Holder { n, slot: num(&r["slot"]), attrs, blind }
    }

    fn told(&self, path: &str) -> Value {
        ask("GET", &format!("{}{path}", self.n.gateway), None).unwrap()
    }

    fn credential(&self) -> Credential {
        holder::credential(&self.told("/credentials"), &self.told("/credentials/tree"), self.slot, self.attrs, self.blind)
    }

    fn claim(&self, to: [u8; 32], seed: u8) -> Result<Value, String> {
        let told = self.told("/credentials");
        let day = num(&told["faucet"]["window"]);
        let subj = claim_subject(b"faucet", day, &to);
        let a = if let Some(acct) = told["account"].as_str() {
            let inst = root_words(&h32(&self.told("/network")["instance"]));
            let door_acct = root_words(&hex::decode(acct).unwrap().try_into().unwrap());
            act_claim_bound(&policy(&told, "faucet"), &self.credential(), inst, door_acct, day, &to, &subj, seed).unwrap()
        } else {
            act(&policy(&told, "faucet"), &self.credential(), b"faucet", day, &subj, seed).unwrap()
        };
        self.n.post("/credentials/claim", &json!({ "kind": "faucet", "window": day.to_string(), "to": hex::encode(to), "admission": hex::encode(a.to_bytes().unwrap()) }))
    }

    fn vote(&self, choice: u64, seed: u8) -> Result<Value, String> {
        let told = self.told("/credentials");
        let subj = vote_subject(1, choice);
        let a = if let Some(acct) = told["account"].as_str() {
            let inst = root_words(&h32(&self.told("/network")["instance"]));
            let door_acct = root_words(&hex::decode(acct).unwrap().try_into().unwrap());
            act_vote_bound(&policy(&told, "poll"), &self.credential(), inst, door_acct, 1, choice, &subj, seed).unwrap()
        } else {
            act(&policy(&told, "poll"), &self.credential(), b"poll", 1, &subj, seed).unwrap()
        };
        self.n.post("/credentials/vote", &json!({ "poll": "1", "choice": choice, "admission": hex::encode(a.to_bytes().unwrap()) }))
    }
}

#[test]
fn a_credential_is_paid_and_votes_once_whichever_process_is_away() {
    let n = Net::made(|o| (o.credentials, o.gated_pool) = (true, true), |_| ());
    let (alice, bob) = (user(80), user(81));
    [&alice, &bob].into_iter().for_each(|k| n.open_account(k));
    let [at_alice, at_bob] = [&alice, &bob].map(|k| address_of(&account_of(k)));
    let (a, b) = (Holder::enrolled(&n, [34, 756, 1, 0, 1, 2], [1, 2, 3]), Holder::enrolled(&n, [40, 756, 1, 0, 1, 3], [4, 5, 6]));
    assert_eq!(a.told("/network")["credentials"], json!(true));

    // The faucet is away: the ledger has the claim, and it is paid when she asks again for the same address. For another it is not.
    n.of.stop(FAUCET).unwrap();
    assert!(a.claim(at_alice, 1).unwrap_err().contains("claim again"));
    assert_eq!(a.claim(at_bob, 2), Err(ACTED.into()));
    n.of.start(FAUCET).unwrap();
    let paid = a.claim(at_alice, 3).unwrap();
    let pays = num(&paid["paid"]["lamports"]) as i128;
    until("the payment", || (n.shown(&account_of(&alice)).holds(NATIVE) == pays).then_some(()));
    assert_eq!(a.claim(at_alice, 4), Err(ACTED.into()));

    // The node with the issuer dies and comes back with everybody it enrolled, and the ledger with who acted.
    n.of.kill("sequencer").unwrap();
    n.of.start("sequencer").unwrap();
    assert_eq!(a.claim(at_bob, 5), Err(ACTED.into()));
    b.claim(at_bob, 6).unwrap();
    assert_eq!(b.vote(1, 7).unwrap()["tally"], json!([0, 1]));
    assert_eq!(b.vote(0, 8), Err(ACTED.into()));
    let c = Holder::enrolled(&n, [25, 40, 1, 0, 1, 4], [7, 8, 9]);
    assert_eq!((c.slot, c.vote(0, 9).unwrap()["tally"].clone()), (2, json!([1, 1])));

    // The door before the pool is the ledger's, so it is there for whoever goes past the page.
    let sets = a.told("/credentials/sets");
    assert_eq!((&sets["clean"], &sets["bad"], &sets["depth"]), (&json!([]), &json!([]), &json!(6)));
    assert_eq!(http("GET", &format!("{}/credentials/journal", n.gateway), &[], None).0, 404);
}
