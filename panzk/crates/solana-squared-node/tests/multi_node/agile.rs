// SPDX-License-Identifier: AGPL-3.0-or-later
//! An account whose verifier is replaced, over a network's sockets: it begins under a chain of hashes, a stranger gives it a tree for a reward, its holder
//! gives it a protocol of two rounds, and it is paid into and pays out all the while. The backdoors are refused by name.

use panzk_zkvm::agile_verifier::{Cell, Impl};
use panzk_zkvm::solana_squared::agile::{First, Held, Move, Offers, Wallet, context, impl_bytes, steps};

use super::*;

/// Lamports for a step fewer.
const REWARD: u64 = 1_000_000;

/// The account as its users know it.
struct Known {
    first: First,
    key: Root,
    address_hex: String,
    held: Held,
    has: Wallet,
}

impl Known {
    fn vk(&self) -> Root {
        step::short(&self.first.terms.digest())
    }

    fn state(&self) -> Vec<Cell> {
        self.has.laid(&self.held.by).unwrap()
    }

    /// `m` as an action in which `other` gives or gets what the account does not keep, and `exits` leave; signed by the holder `by` if there is one.
    fn action(&self, n: &Net, m: Move, by: Option<&SigningKey>, other: Option<&SigningKey>, exits: Vec<([u8; 32], u64)>, salt: Root, slot: u64) -> MempoolAction {
        let after = self.held.after(&self.first.terms, &self.state(), &m).unwrap();
        let gain = after.gains.iter().filter(|g| g.0 == 0).map(|g| g.1 as i64).sum::<i64>();
        let theirs = -gain - exits.iter().map(|e| e.1 as i64).sum::<i64>();
        let mut keys = vec![self.key];
        if let Some(o) = other {
            keys.insert(usize::from(theirs >= 0), account_of(o));
        }
        let crossings: Vec<_> = exits.iter().map(|(to, l)| Crossing::value(key_of(to), *l)).collect();
        let tx = tx_of(&salt, &crossings, keys.into_iter());
        let m = match by {
            Some(k) => {
                let s = n.shown(&self.key);
                let d = n.leg(&tx, &self.key, &s, &self.vk(), &step::short(&after.held.commitment()), Moves::lamports(gain), s.nonce, slot);
                let sig = vec![(2, k.sign(&wide(&d)).to_bytes())];
                match m {
                    Move::Step { inn, out, .. } => {
                        let amounts = |l: &[Cell]| [0, 1].map(|i| l[i].as_u64().unwrap());
                        self.has.step(&self.held.by, amounts(&inn), amounts(&out), None, Some((k, context(&wide(&d))))).unwrap().1
                    }
                    Move::Replace { next, by, state, proof, admits, carries, .. } => Move::Replace { next, by, state, proof, admits, carries, holders: sig },
                    m => m,
                }
            }
            None => m,
        };
        let auth_hex = other.map_or(String::new(), |o| {
            let (a, s) = (account_of(o), n.shown(&account_of(o)));
            let d = n.leg(&tx, &a, &s, &vk_of(&VkDesc::Signer(addr(o))), &COMMITMENT, Moves::lamports(theirs), s.nonce, slot);
            hex::encode(o.sign(&wide(&d)).to_bytes())
        });
        MempoolAction::AgileMove {
            address_hex: self.address_hex.clone(),
            salt,
            move_hex: hex::encode(m.to_bytes()),
            exits: exits.iter().map(|(to, l)| (hex::encode(to), *l)).collect(),
            fee: 0,
            other: other.map(account_of),
            other_new_commitment: COMMITMENT,
            auth_hex,
            signer_pubkey_hex: other.map(|o| hex::encode(addr(o))),
        }
    }

    /// The ledger's account and what the gateway tells wallets are of the account as it should be.
    #[track_caller]
    fn stands(&self, n: &Net) {
        let s = n.shown(&self.key);
        let v = s.account.as_vk().unwrap();
        assert_eq!(step::narrow(&v.commitment), Some(step::short(&self.held.commitment())));
        assert_eq!((step::narrow(&v.vk), s.lamports), (Some(self.vk()), self.has.balances[0] + self.held.bounty), "what its port reads is what the ledger has");
        let state = ask("GET", &format!("{}/state", n.gateway), None).unwrap();
        let c = state["cells"].as_array().unwrap().iter().find(|c| text(&c["address"]) == self.address_hex).expect("the account").clone();
        assert_eq!(unhex(&c["by"]["bytes"]), impl_bytes(&self.held.by));
        assert_eq!(unhex(&c["ports"][0]["reads"]), Cell::from(self.has.balances[0]).to_be_bytes());
        assert_eq!(unhex(&c["identity"]), self.first.terms.digest(), "the identity does not change");
    }

    fn becomes(&mut self, m: &Move, has: Wallet) {
        self.held = self.held.after(&self.first.terms, &self.state(), m).unwrap().held;
        self.has = has;
    }
}

#[test]
fn an_account_outlives_its_verifiers() {
    let kept = std::env::var_os("SSQ_ADMISSIONS").map_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../target/solana-squared-certs"), PathBuf::from);
    let o = timed("certificates at hand", || Offers::load(&artifacts(), Some(&kept)).unwrap());
    let (holder, payer, stranger) = (user(0x61), user(0x62), user(0x63));
    let first = o.first(Cell::from_be_bytes(&addr(&holder)), 1, REWARD, 0).unwrap();
    let key = home_of(&step::short(&first.terms.digest()), Some(&step::short(&first.terms.floor_digest())), &step::short(&first.terms.first), 0);
    let mut c = Known { held: first.held().unwrap(), has: Wallet { balances: [0; 2], key: Cell::from_be_bytes(&addr(&holder)) }, first, key, address_hex: hex_of(&key) };
    let n = Net::with(|o| o.pool = false);
    let make = |f: &First| MempoolAction::AgileCreate { first_hex: hex::encode(f.to_bytes()) };

    // It begins under an admitted verifier and no other, whatever its terms say.
    for b in &o.bad {
        let mut f = First { by: b.by.clone(), admits: b.cert.clone(), ..c.first.clone() };
        let state = c.has.laid(&b.by).unwrap();
        let root = panzk_zkvm::agile_verifier::root(&panzk_zkvm::agile_verifier::Production, &b.by.com, &state).unwrap();
        f.terms.first = Held { by: b.by.clone(), root, bounty: 0 }.commitment();
        n.refused(b.name, |_| make(&f));
    }
    n.act(|_| make(&c.first));
    c.stands(&n);

    n.open_account(&payer);
    n.open_account(&stranger);
    n.deposit(&address_of(&account_of(&payer)), 1_000_000_000);
    let to = [0xC7; 32];
    let pays_in = |c: &mut Known, lamports: u64| {
        let (has, m) = c.has.step(&c.held.by, [lamports, 0], [0; 2], None, None).unwrap();
        let salt = n.salt();
        n.act(|slot| c.action(&n, m.clone(), None, Some(&payer), vec![], salt, slot));
        c.becomes(&m, has);
        c.stands(&n);
    };
    let pays_out = |c: &mut Known, lamports: u64| {
        let (has, m) = c.has.step(&c.held.by, [0; 2], [lamports, 0], None, None).unwrap();
        let (salt, before) = (n.salt(), n.balances(&[to]));
        let seq = n.act(|slot| c.action(&n, m.clone(), Some(&holder), None, vec![(to, lamports)], salt, slot));
        n.paid_out(seq, &[(to, lamports)], &before);
        c.becomes(&m, has);
        c.stands(&n);
    };
    pays_in(&mut c, 50_000_000);
    pays_out(&mut c, 20_000_000);
    let (m, salt) = (Move::Fund { bounty: 10 * REWARD }, n.salt());
    n.act(|slot| c.action(&n, m.clone(), None, Some(&payer), vec![], salt, slot));
    let has = c.has;
    c.becomes(&m, has);
    c.stands(&n);

    // The holder's signature for one recipient does not pay another, though the verifier takes the step.
    let (_, m) = c.has.step(&c.held.by, [0; 2], [5, 0], None, None).unwrap();
    let salt = n.salt();
    let why = n.refused("a payment sent elsewhere than its holder signed", |slot| {
        let MempoolAction::AgileMove { address_hex, salt, move_hex, fee, other, other_new_commitment, auth_hex, signer_pubkey_hex, .. } = c.action(&n, m.clone(), Some(&holder), None, vec![(to, 5)], salt, slot) else { unreachable!() };
        MempoolAction::AgileMove { address_hex, salt, move_hex, exits: vec![(hex::encode([0xBA; 32]), 5)], fee, other, other_new_commitment, auth_hex, signer_pubkey_hex }
    });
    assert!(why.contains("does not take the proof"), "{why}");

    let put = |c: &Known, next: &Impl, admits: &[u8]| -> Move {
        let Some(Move::Replace { next, by, state, proof, .. }) = c.has.replace(&c.held.by, next) else { unreachable!() };
        let carries = o.carries(&c.held.by, &next).to_vec();
        Move::Replace { next, by, state, proof, admits: admits.to_vec(), carries, holders: vec![] }
    };
    // No backdoor gets in, with its holder's own signature and the best certificate that there is for it.
    for b in &o.bad {
        let (m, salt) = (put(&c, &b.by, &b.cert), n.salt());
        let why = n.refused(b.name, |slot| c.action(&n, m.clone(), Some(&holder), None, vec![], salt, slot));
        assert!(why.contains("AdmitsVerifier"), "{}: {why}", b.name);
        c.stands(&n);
    }
    // A stranger gives it the tree and is paid for the steps that it saves. A tree with the chain's certificate is not taken.
    let (tree, rounds, chain) = (o.good("tree").unwrap(), o.good("rounds").unwrap(), o.good("chain").unwrap());
    let salt = n.salt();
    let why = n.refused("a verifier with another's certificate", |slot| c.action(&n, put(&c, &tree.by, &chain.cert), None, Some(&stranger), vec![], salt, slot));
    assert!(why.contains("AdmitsVerifier"), "{why}");
    let (had, m, salt) = (n.shown(&account_of(&stranger)).lamports, put(&c, &tree.by, &tree.cert), n.salt());
    n.act(|slot| c.action(&n, m.clone(), None, Some(&stranger), vec![], salt, slot));
    let prize = (steps(&chain.by.code) - steps(&tree.by.code)) as u64 * REWARD;
    let has = c.has;
    c.becomes(&m, has);
    c.stands(&n);
    assert_eq!(n.shown(&account_of(&stranger)).lamports, had + prize);
    pays_in(&mut c, 7);
    pays_out(&mut c, 1_000_000);
    // The protocol of two rounds takes more steps, so the holder has to want it.
    let (m, salt) = (put(&c, &rounds.by, &rounds.cert), n.salt());
    let why = n.refused("a dearer verifier from a stranger", |slot| c.action(&n, m.clone(), None, None, vec![], salt, slot));
    assert!(why.contains("holder of the key"), "{why}");
    n.act(|slot| c.action(&n, m.clone(), Some(&holder), None, vec![], salt, slot));
    c.becomes(&m, has_of(&c));
    c.stands(&n);
    pays_in(&mut c, 5);
    // And everything leaves by a proof of two rounds.
    let all = c.has.balances[0];
    pays_out(&mut c, all);
    assert_eq!(c.has.balances, [0, 0]);
    n.of.kill("committee-1").unwrap();
    n.of.start("committee-1").unwrap();
    c.stands(&n);
}

fn has_of(c: &Known) -> Wallet {
    c.has
}
