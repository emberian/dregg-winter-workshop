// SPDX-License-Identifier: AGPL-3.0-or-later
//! Accounts whose verifier is replaced, over a network's sockets. One begins under a chain of hashes, a stranger gives it a tree for a reward, its holder
//! gives it a protocol of two rounds, and it is paid into and pays out all the while. The backdoors are refused by name. The state of another is not public: its
//! holder signs for each root, and what strangers pay in waits for him.

use panzk_zkvm::agile_verifier::{Cell, Impl};
use panzk_zkvm::solana_squared::agile::Payee as Paid;
use panzk_zkvm::solana_squared::bounty::KernelPayout;
use panzk_zkvm::solana_squared::agile::{First, Held, Move, Offers, Store, Wallet, context, impl_bytes, improve, steps, write_words};

use super::*;

/// Lamports for a step fewer.
const REWARD: u64 = 1_000_000;

// Check the same hex JSON the gateway and draft receive. Even a negative case
// must fit so that verifier admission gets to check it.
fn fits_submission(action: MempoolAction) -> MempoolAction {
    use solana_squared_node::{book::{MOST_ITEMS, PublicItem}, net::MAX_BODY};
    let item = PublicItem::from(action);
    let bytes = serde_json::to_vec(&item).unwrap().len();
    assert!(bytes <= MOST_ITEMS && bytes <= MAX_BODY, "Agile public item takes {bytes} bytes");
    item.action
}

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

    /// The state, if a leg with `m` has it.
    fn shown(&self, m: &Move) -> Option<Vec<Cell>> {
        (self.first.terms.store == Store::Opened || matches!(m, Move::Improve { .. })).then(|| self.state())
    }

    /// The step of the wallet as this account has it, and the wallet after.
    fn step(&self, inn: [u64; 2], out: [u64; 2], swept: [u64; 2], by: Option<(&SigningKey, Cell)>) -> (Wallet, Move) {
        let (next, m) = self.has.step(&self.held.by, inn, out, None, by).unwrap();
        (next, m.stored(&self.first.terms, &self.held.by, &self.held.stewards).unwrap().sweeping(swept.to_vec()))
    }

    /// `m` as an action in which `other` gives or gets what the account does not keep, and `exits` leave; signed by the holder `by` if there is one.
    fn action(&self, n: &Net, m: Move, by: Option<&SigningKey>, other: Option<&SigningKey>, exits: Vec<([u8; 32], u64)>, salt: Root, slot: u64) -> MempoolAction {
        // An improvement is of whoever's account has a part in the leg.
        let m = match other {
            Some(o) => m.paying(Paid { finder: address_of(&account_of(o)), salt, payout: KernelPayout::Here(account_of(o)) }),
            None => m,
        };
        let shown = self.shown(&m);
        let after = self.held.after(&self.first.terms, shown.as_deref(), &m).unwrap();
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
                // Its key is at port 2, and it is the one steward.
                let sig = vec![(if self.first.terms.store == Store::Opened { 2 } else { 0 }, k.sign(&wide(&d)).to_bytes())];
                match m {
                    Move::Step { inn, out, swept, .. } => {
                        let amounts = |l: &[Cell]| [0, 1].map(|i| l[i].as_u64().unwrap());
                        self.step(amounts(&inn), amounts(&out), [swept[0], swept[1]], Some((k, context(&wide(&d))))).1.signed(sig)
                    }
                    m => m.signed(sig),
                }
            }
            None => m,
        };
        let auth_hex = other.map_or(String::new(), |o| {
            let (a, s) = (account_of(o), n.shown(&account_of(o)));
            let d = n.leg(&tx, &a, &s, &vk_of(&VkDesc::Signer(addr(o))), &COMMITMENT, Moves::lamports(theirs), s.nonce, slot);
            hex::encode(o.sign(&wide(&d)).to_bytes())
        });
        fits_submission(MempoolAction::AgileMove {
            address_hex: self.address_hex.clone(),
            salt,
            move_hex: hex::encode(m.to_bytes()),
            shown_hex: shown.filter(|_| self.first.terms.store == Store::Committed).map_or(String::new(), |s| {
                let mut w = vec![];
                write_words(&mut w, &s);
                hex::encode(w)
            }),
            exits: exits.iter().map(|(to, l)| (hex::encode(to), *l)).collect(),
            fee: 0,
            other: other.map(account_of),
            other_new_commitment: COMMITMENT,
            auth_hex,
            signer_pubkey_hex: other.map(|o| hex::encode(addr(o))),
        })
    }

    /// The ledger's account and what the gateway tells wallets are of the account as it should be.
    #[track_caller]
    fn stands(&self, n: &Net) {
        let s = n.shown(&self.key);
        let v = s.account.as_vk().unwrap();
        assert_eq!(step::narrow(&v.commitment), Some(step::short(&self.held.commitment())));
        assert_eq!((step::narrow(&v.vk), s.lamports), (Some(self.vk()), self.held.holds(&self.first.terms, &self.state()).unwrap()[&0] as u64), "what the account says is what the ledger has");
        let state = ask("GET", &format!("{}/state", n.gateway), None).unwrap();
        let c = state["cells"].as_array().unwrap().iter().find(|c| text(&c["address"]) == self.address_hex).expect("the account").clone();
        assert_eq!(unhex(&c["by"]["bytes"]), impl_bytes(&self.held.by));
        assert_eq!(text(&c["inbox"][0]), self.held.inbox[0].to_string());
        if self.first.terms.store == Store::Opened {
            assert_eq!(unhex(&c["ports"][0]["reads"]), Cell::from(self.has.balances[0]).to_be_bytes());
        } else {
            assert!(c["state"].is_null() && c["ports"][0]["reads"].is_null());
        }
        assert_eq!(unhex(&c["identity"]), self.first.terms.digest(), "the identity does not change");
    }

    fn becomes(&mut self, m: &Move, has: Wallet) {
        self.held = self.held.after(&self.first.terms, self.shown(m).as_deref(), m).unwrap().held;
        self.has = has;
    }
}

#[test]
fn an_account_outlives_its_verifiers() {
    let kept = std::env::var_os("SSQ_ADMISSIONS").map_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../target/solana-squared-certs"), PathBuf::from);
    let o = timed("certificates at hand", || Offers::load(&artifacts(), &address_of(&account_of(&user(0x63))), Some(&kept)).unwrap());
    let (holder, payer, stranger) = (user(0x61), user(0x62), user(0x63));
    let known = |store| {
        let first = o.first(Cell::from_be_bytes(&addr(&holder)), 1, store, REWARD, 0).unwrap();
        let key = home_of(&step::short(&first.terms.digest()), Some(&step::short(&first.terms.floor_digest())), &step::short(&first.terms.first), 0);
        Known { held: first.held().unwrap(), has: Wallet { balances: [0; 2], key: Cell::from_be_bytes(&addr(&holder)) }, first, key, address_hex: hex_of(&key) }
    };
    let (mut c, mut own) = (known(Store::Opened), known(Store::Committed));
    let n = Net::with(|o| o.pool = false);
    let make = |f: &First| fits_submission(MempoolAction::AgileCreate { first_hex: hex::encode(f.to_bytes()) });

    // It begins under an admitted verifier and no other, whatever its terms say.
    for b in &o.bad {
        let mut f = First { by: b.by.clone(), admits: b.cert.clone(), ..c.first.clone() };
        let state = c.has.laid(&b.by).unwrap();
        f.terms = f.terms.beginning(b.by.clone(), &state).unwrap().0;
        n.refused(b.name, |_| make(&f));
    }
    n.act(|_| make(&c.first));
    c.stands(&n);

    n.open_account(&payer);
    n.open_account(&stranger);
    n.deposit(&address_of(&account_of(&payer)), 1_000_000_000);
    let to = [0xC7; 32];
    let pays_in = |c: &mut Known, lamports: u64| {
        let (has, m) = c.step([lamports, 0], [0; 2], [0; 2], None);
        let salt = n.salt();
        n.act(|slot| c.action(&n, m.clone(), None, Some(&payer), vec![], salt, slot));
        c.becomes(&m, has);
        c.stands(&n);
    };
    let pays_out = |c: &mut Known, lamports: u64| {
        let (has, m) = c.step([0; 2], [lamports, 0], [0; 2], None);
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
    let (_, m) = c.step([0; 2], [5, 0], [0; 2], None);
    let salt = n.salt();
    let why = n.refused("a payment sent elsewhere than its holder signed", |slot| {
        let MempoolAction::AgileMove { address_hex, salt, move_hex, shown_hex, fee, other, other_new_commitment, auth_hex, signer_pubkey_hex, .. } = c.action(&n, m.clone(), Some(&holder), None, vec![(to, 5)], salt, slot) else { unreachable!() };
        MempoolAction::AgileMove { address_hex, salt, move_hex, shown_hex, exits: vec![(hex::encode([0xBA; 32]), 5)], fee, other, other_new_commitment, auth_hex, signer_pubkey_hex }
    });
    assert!(why.contains("does not take the proof"), "{why}");

    let put = |c: &Known, next: &Impl, admits: &[u8]| -> Move {
        let mut m = c.has.replace(&c.held.by, next).unwrap().stored(&c.first.terms, next, &[]).unwrap();
        let Move::Replace { admits: a, carries, .. } = &mut m else { unreachable!() };
        (*a, *carries) = (admits.to_vec(), o.carries(&c.held.by, next).to_vec());
        m
    };
    let better = |c: &Known, next: &Impl, admits: &[u8], cert: &[u8]| -> Move {
        let mut m = improve(&c.held.by, next).unwrap();
        let Move::Improve { admits: a, same, .. } = &mut m else { unreachable!() };
        (*a, *same) = (admits.to_vec(), cert.to_vec());
        m
    };
    // No backdoor gets in, with its holder's own signature and the best certificate that there is for it.
    for b in &o.bad {
        let (m, salt) = (put(&c, &b.by, &b.cert), n.salt());
        let why = n.refused(b.name, |slot| c.action(&n, m.clone(), Some(&holder), None, vec![], salt, slot));
        assert!(why.contains("AdmitsVerifier"), "{}: {why}", b.name);
        c.stands(&n);
    }
    // A stranger gives it the tree and is paid for the steps that it saves. A tree with the chain's certificate is not taken, nor one that comes with the
    // certificate that its layout carries over in place of the one that it does the same.
    let (tree, rounds, chain) = (o.good("tree").unwrap(), o.good("rounds").unwrap(), o.good("chain").unwrap());
    for (admits, same, lacks) in [(&chain.cert, &o.tree_as_chain, "AdmitsVerifier"), (&tree.cert, &o.to_tree, "ParetoEquiv")] {
        let salt = n.salt();
        let why = n.refused("a verifier with another's certificate", |slot| c.action(&n, better(&c, &tree.by, admits, same), None, Some(&stranger), vec![], salt, slot));
        assert!(why.contains(lacks), "{why}");
    }
    // Nor does somebody else have the prize by the stranger's certificates.
    let salt = n.salt();
    let why = n.refused("an improvement by another than its finder", |slot| c.action(&n, better(&c, &tree.by, &tree.cert, &o.tree_as_chain), None, Some(&payer), vec![], salt, slot));
    assert!(why.contains("ParetoEquiv"), "{why}");
    // Both certificates of a replacement, and nobody's signature.
    let salt = n.salt();
    let why = n.refused("a replacement by a stranger", |slot| c.action(&n, put(&c, &tree.by, &tree.cert), None, None, vec![], salt, slot));
    assert!(why.contains("holder of the key"), "{why}");
    let (had, m, salt) = (n.shown(&account_of(&stranger)).lamports, better(&c, &tree.by, &tree.cert, &o.tree_as_chain), n.salt());
    n.act(|slot| c.action(&n, m.clone(), None, Some(&stranger), vec![], salt, slot));
    let prize = (steps(&chain.by.code) - steps(&tree.by.code)) as u64 * REWARD;
    let has = c.has;
    c.becomes(&m, has);
    c.stands(&n);
    assert_eq!(n.shown(&account_of(&stranger)).lamports, had + prize);
    pays_in(&mut c, 7);
    pays_out(&mut c, 1_000_000);
    // The protocol of two rounds is for the holder to want.
    let (m, salt) = (put(&c, &rounds.by, &rounds.cert), n.salt());
    let why = n.refused("a dearer verifier from a stranger", |slot| c.action(&n, m.clone(), None, None, vec![], salt, slot));
    assert!(why.contains("holder of the key"), "{why}");
    n.act(|slot| c.action(&n, m.clone(), Some(&holder), None, vec![], salt, slot));
    c.becomes(&m, has_of(&c));
    c.stands(&n);
    pays_in(&mut c, 5);

    // Whose state is not public: a stranger's step that pays in has a proof, and is refused; what he pays into the inbox waits, and moves no root.
    n.act(|_| make(&own.first));
    own.stands(&n);
    let ((_, m), salt) = (own.step([9_000, 0], [0; 2], [0; 2], None), n.salt());
    let why = n.refused("a root that a stranger alone can open", |slot| own.action(&n, m.clone(), None, Some(&payer), vec![], salt, slot));
    assert!(why.contains("steward 0"), "{why}");
    for m in [Move::Deposit { amounts: vec![9_000, 0] }, Move::Deposit { amounts: vec![1_000, 0] }, Move::Fund { bounty: 10 * REWARD }] {
        let (root, salt, has) = (own.held.root, n.salt(), own.has);
        n.act(|slot| own.action(&n, m.clone(), None, Some(&payer), vec![], salt, slot));
        own.becomes(&m, has);
        own.stands(&n);
        assert_eq!(own.held.root, root);
    }
    // The holder takes it all in, and pays some of it out in the same step.
    let ((has, m), salt, before) = (own.step([10_000, 0], [4_000, 0], [10_000, 0], None), n.salt(), n.balances(&[to]));
    let seq = n.act(|slot| own.action(&n, m.clone(), Some(&holder), None, vec![(to, 4_000)], salt, slot));
    n.paid_out(seq, &[(to, 4_000)], &before);
    own.becomes(&m, has);
    own.stands(&n);
    assert_eq!((own.held.inbox[0], own.has.balances[0]), (0, 6_000));
    // Whoever knows the state improves its verifier, and the holder goes on from there.
    let (m, salt) = (better(&own, &tree.by, &tree.cert, &o.tree_as_chain), n.salt());
    n.act(|slot| own.action(&n, m.clone(), None, Some(&stranger), vec![], salt, slot));
    own.becomes(&m, has);
    own.stands(&n);
    pays_out(&mut own, 6_000);
    // And everything leaves by a proof of two rounds.
    let all = c.has.balances[0];
    pays_out(&mut c, all);
    assert_eq!(c.has.balances, [0, 0]);
    n.of.kill("committee-1").unwrap();
    n.of.start("committee-1").unwrap();
    c.stands(&n);
    own.stands(&n);
}

fn has_of(c: &Known) -> Wallet {
    c.has
}
