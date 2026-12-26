// SPDX-License-Identifier: AGPL-3.0-or-later
//! A contract that pays whoever makes its circuit cheaper, over a network's sockets: made, funded, improved twice by somebody its owner never heard
//! of, and used by its owner all the while.

use panzk_zkvm::ratchet_floor::Measure;
use panzk_zkvm::solana_squared::bounty::{Contract, Offers, Terms};
use panzk_zkvm::vk_refine::CircuitDesc;
use solana_squared_node::wire::write_bounty_terms;

use super::*;

/// Lamports for a constraint row.
const REWARD: u64 = 10_000_000;
const PAYS: u64 = 20_000_000;

/// The contract as its users know it.
struct Known {
    terms: Terms,
    key: Root,
    address_hex: String,
    now: Contract,
}

impl Known {
    fn vk(&self) -> Root {
        vk_of(&VkDesc::Bounty(self.terms))
    }

    /// What `who` signs of a transaction that moves `mine` lamports of its account, in the state the network shows.
    fn signed(&self, n: &Net, who: &SigningKey, salt: Root, mine: i64, slot: u64) -> String {
        let (a, s) = (account_of(who), n.shown(&account_of(who)));
        let keys = if mine < 0 { [a, self.key] } else { [self.key, a] };
        let m = n.leg(&tx_of(&salt, &[], keys.into_iter()), &a, &s, &vk_of(&VkDesc::Signer(addr(who))), &COMMITMENT, Moves::lamports(mine), s.nonce, slot);
        hex::encode(who.sign(&wide(&m)).to_bytes())
    }

    fn fund(&self, n: &Net, from: &SigningKey, principal: u64, bounty: u64, salt: Root, slot: u64) -> MempoolAction {
        MempoolAction::BountyFund {
            address_hex: self.address_hex.clone(),
            salt,
            principal,
            bounty,
            fee: 0,
            from: account_of(from),
            from_new_commitment: COMMITMENT,
            auth_hex: self.signed(n, from, salt, -((principal + bounty) as i64), slot),
            signer_pubkey_hex: Some(hex::encode(addr(from))),
        }
    }

    fn improve(&self, n: &Net, by: &SigningKey, next: &CircuitDesc, cert: &[u8], prize: u64, salt: Root, slot: u64) -> MempoolAction {
        MempoolAction::BountyImprove {
            address_hex: self.address_hex.clone(),
            salt,
            next_circuit_code_hex: hex::encode(next.code()),
            zolean_cert_hex: hex::encode(cert),
            to: account_of(by),
            to_new_commitment: COMMITMENT,
            auth_hex: self.signed(n, by, salt, prize as i64, slot),
            signer_pubkey_hex: Some(hex::encode(addr(by))),
        }
    }

    /// The owner's payment of `lamports` to `to` on L1.
    fn pay(&self, n: &Net, by: &SigningKey, to: &[u8; 32], lamports: u64, slot: u64) -> MempoolAction {
        let s = n.shown(&self.key);
        let after = Contract { released: self.now.released + lamports, principal: self.now.principal - lamports, ..self.now.clone() };
        let tx = tx_of(&[s.nonce, 0, 0, 0], &[Crossing::value(key_of(to), lamports)], std::iter::once(self.key));
        let m = n.leg(&tx, &self.key, &s, &self.vk(), &step::short(&after.commitment()), Moves::lamports(-(lamports as i64)), s.nonce, slot);
        MempoolAction::BountyPay {
            address_hex: self.address_hex.clone(),
            to_hex: hex::encode(to),
            lamports,
            wires_hex: None,
            signature_hex: hex::encode(by.sign(&wide(&m)).to_bytes()),
        }
    }

    /// The account in the ledger is of the contract as it should be, and holds what the two books say; and the gateway tells wallets the same.
    #[track_caller]
    fn stands(&self, n: &Net) {
        let s = n.shown(&self.key);
        let v = s.account.as_vk().unwrap();
        assert_eq!(step::narrow(&v.commitment), Some(step::short(&self.now.commitment())));
        assert_eq!((step::narrow(&v.vk), s.lamports), (Some(self.vk()), self.now.principal + self.now.bounty));
        let state = ask("GET", &format!("{}/state", n.gateway), None).unwrap();
        let c = state["contracts"].as_array().unwrap().iter().find(|c| text(&c["address"]) == self.address_hex).expect("the contract").clone();
        assert_eq!(["principal", "bounty", "released", "rows"].map(|k| num(&c[k])), [self.now.principal, self.now.bounty, self.now.released, self.now.circuit.rows]);
        assert_eq!((num(&c["cost"]) as u128, unhex(&c["circuit"])), (Measure::of(&self.now.circuit).cost, self.now.circuit.code()));
    }
}

#[test]
fn a_contract_pays_strangers_for_a_cheaper_circuit() {
    let kept = std::env::var_os("SSQ_ADMISSIONS").map_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../target/solana-squared-certs"), PathBuf::from);
    let o = timed("certificates at hand", || Offers::load(&artifacts(), Some(&kept)).unwrap());
    let (owner, payer, stranger) = (user(0x51), user(0x52), user(0x53));
    let terms = o.terms(&artifacts(), addr(&owner), REWARD, 0).unwrap();
    let key = home_of(&vk_of(&VkDesc::Bounty(terms)), Some(&step::short(&terms.floor_digest())), &step::short(&Contract::new(o.genesis.circuit.clone()).commitment()), 0);
    let mut c = Known { terms, key, address_hex: hex_of(&key), now: Contract::new(o.genesis.circuit.clone()) };
    let n = Net::with(|o| o.pool = false);

    // Made on the certificate of its first circuit, and on no other.
    let make = |cert: &[u8], statement: &[u64], circuit: &CircuitDesc| {
        let mut w = BinWriter::new();
        write_bounty_terms(&mut w, &terms);
        MempoolAction::BountyCreate {
            terms_hex: hex::encode(w.finish()),
            circuit_code_hex: hex::encode(circuit.code()),
            statement_words: statement.to_vec(),
            zolean_cert_hex: hex::encode(cert),
        }
    };
    n.refused("a contract on the certificate of an improvement", |_| make(&o.first.cert, &o.genesis.statement, &o.genesis.circuit));
    n.refused("a contract that begins with another circuit than its certificate is about", |_| make(&o.genesis.cert, &o.genesis.statement, &o.over.new));
    n.act(|_| make(&o.genesis.cert, &o.genesis.statement, &o.genesis.circuit));
    c.stands(&n);

    // Somebody pays 0.1 SOL and a bounty into it. Its owner has no account here.
    n.open_account(&payer);
    n.open_account(&stranger);
    n.deposit(&address_of(&account_of(&payer)), 1_000_000_000);
    let (principal, bounty) = (5 * PAYS, 8 * REWARD);
    let salt = n.salt();
    // Neither what no payment of the circuit takes out again, nor a bounty beyond the prizes for all of its rows.
    let all = REWARD * u64::try_from(Measure::of(&c.now.circuit).cost).unwrap();
    for (p, b, why) in [(PAYS + 1, 0, "multiple of"), (0, all + 1, "nobody could ever take the rest out")] {
        assert!(n.refused(why, |slot| c.fund(&n, &payer, p, b, salt, slot)).contains(why));
    }
    n.act(|slot| c.fund(&n, &payer, principal, bounty, salt, slot));
    (c.now.principal, c.now.bounty) = (principal, bounty);
    c.stands(&n);

    let (to, was) = ([0xB7; 32], n.balances(&[[0xB7; 32]]));
    let owner_pays = |c: &mut Known, times: u64| {
        let before = n.balances(&[to]);
        let seq = n.act(|slot| c.pay(&n, &owner, &to, PAYS, slot));
        n.paid_out(seq, &[(to, PAYS)], &before);
        (c.now.released, c.now.principal) = (times * PAYS, principal - times * PAYS);
        c.stands(&n);
    };
    owner_pays(&mut c, 1);

    // What is not an improvement, or not shown to be one. Nothing changes, and why it is refused says what is missing.
    let salt = n.salt();
    let refused = |c: &Known, what: &str, next: &CircuitDesc, cert: &[u8], prize: u64, names: &str| {
        let why = n.refused(what, |slot| c.improve(&n, &stranger, next, cert, prize, salt, slot));
        assert!(why.contains(names), "{what}: {why}");
        c.stands(&n);
    };
    let rows = |c: &CircuitDesc| Measure::of(c).cost as u64;
    let saved = |a: &CircuitDesc, b: &CircuitDesc| rows(a).saturating_sub(rows(b)) * REWARD;
    let first = saved(&o.first.old, &o.first.new);
    refused(&c, "a circuit that pays a lamport more, with its certificate for a larger floor", &o.over.new, &o.over.cert, saved(&o.over.old, &o.over.new), "Within new old: a payment of 20000001 lamports");
    let dead = CircuitDesc::from_code(&[&1u64.to_le_bytes()[..], &[0, 3], &1u64.to_le_bytes(), &[3], &0u64.to_le_bytes(), &[3], &0u64.to_le_bytes()].concat()).unwrap();
    refused(&c, "a circuit that never pays", &dead, &o.first.cert, saved(&o.first.old, &dead), "Within old new: a payment of");
    refused(&c, "the circuit in force again", &o.first.old, &o.first.cert, 0, "cost new < cost old: 12 constraint rows, where the circuit in force has 12");
    refused(&c, "a cheaper circuit with the certificate of another", &o.second.new, &o.second.cert, saved(&o.first.old, &o.second.new), "no proof of this improvement");
    refused(&c, "a cheaper circuit with a certificate in another environment", &o.first.new, &o.back.cert, first, "no proof of this improvement");
    refused(&c, "a larger prize than there is", &o.first.new, &o.first.cert, first + 1, "");

    // Two improvements by somebody without a role here, each paid in the batch that has it.
    for (i, step) in [&o.first, &o.second].into_iter().enumerate() {
        let (had, prize) = (n.shown(&account_of(&stranger)).lamports, saved(&step.old, &step.new).min(c.now.bounty));
        assert!(prize > 0);
        let salt = n.salt();
        n.act(|slot| c.improve(&n, &stranger, &step.new, &step.cert, prize, salt, slot));
        (c.now.circuit, c.now.bounty) = (step.new.clone(), c.now.bounty - prize);
        c.stands(&n);
        assert_eq!(n.shown(&account_of(&stranger)).lamports, had + prize);
        println!("  {} constraint rows where there were {}, and {prize} lamports for it", rows(&step.new), rows(&step.old));
        // The owner's payments are what they were.
        owner_pays(&mut c, 2 + i as u64);
    }
    // The first prize was whole; the second was what was left.
    assert_eq!((c.now.bounty, c.now.principal), (0, principal - 3 * PAYS));
    let salt = n.salt();
    let why = n.refused("the four rows back in force, with a proof that they do the same", |slot| c.improve(&n, &stranger, &o.back.new, &o.back.cert, 0, salt, slot));
    assert!(why.contains("cost new < cost old: 12 constraint rows, where the circuit in force has 3"), "{why}");
    // The owner takes out the rest, and needs nobody for it.
    let thief = n.refused("a payment that the owner did not sign", |slot| c.pay(&n, &stranger, &to, PAYS, slot));
    assert!(thief.contains("the owner's signature"), "{thief}");
    owner_pays(&mut c, 4);
    owner_pays(&mut c, 5);
    assert_eq!(n.shown(&c.key).lamports, 0);
    assert_eq!(n.balances(&[to])[0], was[0] + principal);
    // The members agree on it from their own logs, after a restart too.
    n.of.kill("committee-1").unwrap();
    n.of.start("committee-1").unwrap();
    c.stands(&n);
}

/// The CLI starts with a network manifest and a payout address. It has no
/// local copy of the program, the committee keys, or the sponsor's key.
#[test]
fn hunt_bounties_discovers_a_kernel_and_pays_the_finder_on_l1() {
    use dsig_slab::slab_circuit::LoadedSlabCircuit;
    use dsig_slab::word_ops::ShiftOp::{Id, Sll};
    use panzk_zkvm::solana_squared::bounty::{KernelContract, KernelTerms};
    use panzk_zkvm::solana_squared::bounty_hunter::{Circuit, Def, Form, Kind, Mul, Order, Row, Weights};
    use solana_squared_node::wire::write_kernel_bounty_terms;

    // Word 8 is b*p + p*a. Its carry (7) is private. The adder's operands
    // are in the opposite order to the low words of the products.
    let mut empty = b"SLBC".to_vec();
    empty.extend([1u32, 9, 0, 0, 0, 0, 0].into_iter().flat_map(u32::to_le_bytes));
    let mut c = Circuit::decode(&empty).unwrap();
    let word = |i| Form { k: 0, terms: vec![(i, Id)] };
    let with_carry = |i| Form { k: 0, terms: vec![(i, Id), (7, Sll(1))] };
    c.public = vec![0, 1, 2, 8];
    c.muls = vec![Mul([word(0), word(1), word(3), word(4)]), Mul([word(2), word(0), word(5), word(6)])];
    c.rows = vec![
        Row([with_carry(5), with_carry(3), with_carry(7)]),
        Row([Form::default(), Form::default(), Form { k: 0, terms: vec![(8, Id), (5, Id), (3, Id), (7, Sll(1))] }]),
    ];
    let order = Order {
        inputs: vec![(0, 0), (1, 1), (2, 2)],
        defs: vec![Def::Mul { row: 0 }, Def::Mul { row: 1 },
            Def::Word { kind: Kind::Carry, x: 7, row: 0 }, Def::Word { kind: Kind::Row, x: 8, row: 1 }],
    };
    let kernel = KernelContract::new(c.encode(), order.encode(&c));
    let sponsor = user(0x56);
    let finder = addr(&user(0x57));
    let terms = KernelTerms {
        owner: addr(&user(0x55)), sponsor: addr(&sponsor), number: 0, given: 3, reward: REWARD,
        weights: Weights { and: 0, ..Weights::default() }, max_steps: 4, max_nodes: c.nodes(&order),
    };
    kernel.direct(&terms).unwrap();
    assert_eq!(kernel.weight(&terms).unwrap(), 36);
    let mut w = BinWriter::new();
    write_kernel_bounty_terms(&mut w, &terms);
    let create = MempoolAction::KernelBountyCreate {
        terms_hex: hex::encode(w.finish()), slbc_hex: hex::encode(&kernel.slbc), slrn_hex: hex::encode(&kernel.slrn),
    };
    let key = home_of(&vk_of(&VkDesc::KernelBounty(terms)), Some(&step::short(&terms.floor_digest())), &step::short(&kernel.commitment(&terms).unwrap()), 0);
    let n = Net::with(|o| o.pool = false);
    n.act(|_| create.clone());
    let from = account_of(&sponsor);
    n.open_account(&sponsor);
    n.deposit(&address_of(&from), 1_000_000_000);
    let (principal, bounty) = (PAYS, 20 * REWARD);
    let salt = n.salt();
    n.act(|slot| {
        let s = n.shown(&from);
        let tx = tx_of(&salt, &[], [from, key].into_iter());
        let msg = n.leg(&tx, &from, &s, &vk_of(&VkDesc::Signer(addr(&sponsor))), &COMMITMENT,
            Moves::lamports(-((principal + bounty) as i64)), s.nonce, slot);
        MempoolAction::KernelBountyFund {
            address_hex: hex_of(&key), salt, principal, bounty, fee: 0, from, from_new_commitment: COMMITMENT,
            auth_hex: hex::encode(sponsor.sign(&wide(&msg)).to_bytes()), signer_pubkey_hex: Some(hex::encode(addr(&sponsor))),
        }
    });

    let hunt = || {
        let r = std::process::Command::new(env!("CARGO_BIN_EXE_solana-squared"))
            .args(["hunt-bounties", "--network"]).arg(n.of.dir.join("network.toml"))
            .arg("--finder").arg(hex::encode(finder)).output().unwrap();
        let out = String::from_utf8_lossy(&r.stdout);
        assert!(r.status.success() && !out.contains("Failed"), "{out} {}", String::from_utf8_lossy(&r.stderr));
        out.into_owned()
    };
    let (seq, _) = n.still();
    let before = n.balances(&[finder]);
    let outcome = hunt();
    assert!(outcome.contains("Offered"), "{outcome}");
    n.still();
    let prize = (36 - 23) * REWARD;
    n.paid_out(seq, &[(finder, prize)], &before);
    assert_eq!(n.balances(&[finder]), [before[0] + prize]);
    let state = ask("GET", &format!("{}/state", n.gateway), None).unwrap();
    let listing = state["contracts"].as_array().unwrap().iter().find(|v| v["address"] == hex_of(&key)).unwrap();
    assert_eq!(["weight", "principal", "bounty"].map(|field| num(&listing[field])), [23, principal, bounty - prize]);
    let new = KernelContract { slbc: unhex(&listing["slbc"]), slrn: unhex(&listing["slrn"]), principal, bounty: bounty - prize };
    new.direct(&terms).unwrap();
    assert_eq!(step::narrow(&n.shown(&key).account.as_vk().unwrap().commitment), Some(step::short(&new.commitment(&terms).unwrap())));
    let loaded = LoadedSlabCircuit::from_slbc_bytes(&new.slbc).unwrap();
    let witness = loaded.run(&new.slrn, &[13, u64::MAX, 3]).unwrap();
    loaded.check_witness(&[13, u64::MAX, 3, 26], &witness).unwrap();
    assert!(hunt().contains("Nothing"));
    assert_eq!(n.balances(&[finder]), [before[0] + prize]);
}
