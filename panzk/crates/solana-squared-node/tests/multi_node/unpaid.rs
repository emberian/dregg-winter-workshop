// SPDX-License-Identifier: AGPL-3.0-or-later
//! A frozen bound contract is still owed. Verify the two legs against the
//! settled ledger and locate the missing link at the direct vault's consumer.
//! No batch can settle here and no payment receipt is installed.

use super::*;
use crate::follow::{Follower, account_at, key_file};
use dsig_solana_wire::{
    claim_run::{Reader, Refused, book_vk},
    ledger_run::{self, KEY_PATH, Run, SHOWN},
    wind_out::{self, Escape, PROVED, TREASURY, Went},
};
use sha2::{Digest as _, Sha256};
use solana_squared_node::{config::write_private, holder::Holder};
use std::fs;
use step::{Ledger, StepLeg, Transaction, l1_claims::LastUpdate};

#[test]
fn operator_lost_before_the_unpaid_owner_returns() {
    let archive = tempfile::tempdir().unwrap();
    offline_owner(Some(archive.path()));
}

pub(super) fn after_loss(n: &Net, backup: &Path, archive: &Path, hash: &str, key: Root, finder: Root) {
    // Public archivist. A light batch gives the ledger tape, including the
    // commitment after each leg, but not the circuit or the terms it opens.
    let manifest = backup.join("network.toml");
    let end = n.still().0;
    let f = Follower::pinned(&[&n.gateway], archive, &manifest, hash, "512M");
    f.has(end);
    let state = ask("GET", &format!("{}/state", n.gateway), None).unwrap();
    let row = state["provenContracts"].as_array().unwrap().iter().find(|r| r["address"] == hex_of(&key)).unwrap();
    fs::write(archive.join("improved"), unhex(&row["opening"])).unwrap();
    drop(state);

    for p in &n.of.processes {
        if !matches!(p.name.as_str(), "l1-server" | "l1") {
            n.of.kill(&p.name).unwrap();
        }
    }
    for p in n.of.status().unwrap() {
        assert_eq!(p.alive, matches!(p.name.as_str(), "l1-server" | "l1"), "{}", p.name);
    }
    let to = addr(&user(88));
    let fees = user(89);
    let stranger = tempfile::tempdir().unwrap();
    let payer = key_file(stranger.path(), &fees);
    n.l1.airdrop_rpc(&addr(&fees), 5_000_000_000).unwrap();
    n.l1.airdrop_rpc(&to, RENT).unwrap();
    let was = n.l1.balance(&to).unwrap();
    let last = n.see();
    n.l1.warp_slots_rpc(last.lease_slots + last.wind_slots + 1).unwrap();
    let (ok, said) = n.tool(&["wind-out", "--manifest", manifest.to_str().unwrap(), "--payer-key", &payer]);
    assert!(ok, "{said}");
    let frozen = n.see();
    assert!(frozen.frozen && frozen.seq == end && frozen.state == last.state);
    until("follower sees freeze", || (f.get("/status").ok()?["vault"]["frozen"] == true).then_some(()));
    assert_eq!(http("GET", &format!("{}/state", f.url), &[], None).0, 404);

    // Only now does the wallet come back, from its pre-improvement backup.
    let restored = tempfile::tempdir().unwrap();
    for name in ["network.toml", "owner.key", "owner.key.signed"] {
        write_private(&restored.path().join(name), &fs::read(backup.join(name)).unwrap()).unwrap();
    }
    let network = restored.path().join("network.toml");
    assert_eq!(hex::encode(Sha256::digest(fs::read(&network).unwrap())), hash);
    let m = NetworkManifest::load(&network).unwrap();
    let vault = m.vault_address().unwrap();
    assert!(m.custody.is_none());
    assert_eq!(vault, frozen.roster.to_handoff().unwrap().instance);
    let inst = m.step_chain().unwrap().instance();
    let owner = Holder::load(&restored.path().join("owner.key"), &inst).unwrap();
    let pins = ProvenContractEnv::load_strict(&artifacts()).unwrap();
    assert_eq!(m.contract_shapes_hex, Some(ProvenContractEnv::encode_shapes(&pins.shapes)));
    assert_eq!(m.contract_ratchet_hex, Some(ProvenContractEnv::encode_statement(&pins.statement)));

    // Replay only what an independent follower serves after the outage.
    let mut ledger = m.genesis_ledger().unwrap();
    for seq in 0..frozen.seq {
        let batch = f.get(&format!("/light/batch/{seq}")).unwrap();
        assert_eq!(num(&batch["seq"]), seq);
        ledger.replay(&unhex(&batch["data_hex"])).unwrap();
    }
    assert_eq!(ledger.commitment().as_slice(), frozen.state.as_slice());
    assert_eq!(ledger.inbox, frozen.inbox);
    let page = |k| f.get(&account_at(&k)).unwrap();
    let contract = page(key);
    let mine = page(owner.account);
    let paid = page(finder);
    drop(f);
    // The zero-balance owner is an authentication witness. Escape::read
    // would rightly refuse it as an account to *pay*.
    let opens = |k: Root, v: &Value| {
        let raw = unhex(&v["escape"]["one_time"]);
        let mut r = Reader(&raw[1..]);
        wind_out::account(&frozen.state, frozen.inbox, &mut r)
            .is_ok_and(|rec| r.0.is_empty() && rec[0] == k && ledger.account_opening(&k).as_deref() == Some(&raw[1..]))
    };
    let old = |p: PathBuf| serde_json::from_slice::<Value>(&fs::read(p).unwrap()).unwrap();
    assert!(!opens(key, &old(archive.join("funded.json"))));
    assert!(!opens(owner.account, &old(backup.join("stale.json"))));
    assert!(opens(key, &contract) && opens(owner.account, &mine) && opens(finder, &paid));

    let went = Pubkey::find_program_address(&[bridge::WENT_SEED, &vault, &address_of(&key)], &Pubkey::new_from_array(m.program_id().unwrap())).0;
    let unpaid = || n.l1.rpc.accounts(&[went]).unwrap().pop().unwrap().is_none();
    assert!(unpaid(), "a prior withdrawal record exists");
    let ctx = Frozen { ledger: &ledger, inst, vault, key, finder, pins, to, settled: frozen.last_settled_slot, now: frozen.slot };
    ctx.exercise(&owner, &fs::read(archive.join("funded")).unwrap(), &fs::read(archive.join("improved")).unwrap());

    // These commands reject the direct vault before reading a descriptor.
    let file = restored.path().join("contract.json");
    fs::write(&file, contract.to_string()).unwrap();
    let address = Pubkey::new_from_array(address_of(&key)).to_string();
    let destination = Pubkey::new_from_array(to).to_string();
    for (flag, why) in [("--treasury", "no command sends them"), ("--legs", "no command sends them"), ("--program", "requires a custody vault")] {
        let mut args = vec![
            "escape",
            "--manifest",
            network.to_str().unwrap(),
            "--payer-key",
            &payer,
            "--address",
            &address,
            "--to",
            &destination,
            "--kept",
            file.to_str().unwrap(),
            flag,
            file.to_str().unwrap(),
        ];
        if flag == "--treasury" {
            args.extend(["--signer-key", &payer]);
        }
        let (ok, said) = n.tool(&args);
        assert!(!ok && said.contains(why), "{flag}: {said}");
        println!("{flag}: {said}");
    }
    assert!(unpaid());
    let still = n.see();
    assert_eq!((still.state, still.escaped, n.l1.balance(&to).unwrap()), (frozen.state, frozen.escaped, was));
}

struct Frozen<'a> {
    ledger: &'a Ledger,
    inst: Root,
    vault: [u8; 32],
    key: Root,
    finder: Root,
    pins: ProvenContractEnv,
    to: [u8; 32],
    settled: u64,
    now: u64,
}

impl Frozen<'_> {
    fn open(&self, by: u8) -> Escape {
        let raw = self.ledger.escape(&self.key, by).unwrap();
        let mut r = Reader(&raw);
        let e = Escape::read(&self.ledger.commitment(), self.ledger.inbox, &mut r).unwrap();
        assert!(r.0.is_empty() && e.key == self.key && e.slot == self.ledger.slot);
        e
    }

    // Same opening as /state, authenticated independently of all JSON labels.
    fn recover(&self, raw: &[u8], e: &Escape) -> Result<(Terms, Contract), &'static str> {
        let (names, mut rest) = raw.split_at_checked(64).ok_or("missing opening")?;
        if names != words(&self.pins.shapes) {
            return Err("shapes");
        }
        let t = contract::read_terms(&mut rest).ok_or("terms")?;
        let c = contract::read_contract(&mut rest).ok_or("contract")?;
        if !rest.is_empty() || t.statement != self.pins.statement {
            return Err("statement or trailing bytes");
        }
        if t.key(self.pins.shapes).bound_vk() != e.vk || home_of(&e.vk, None, &t.fresh().commitment(), 0) != e.key {
            return Err("bound key");
        }
        if c.commitment() != e.commitment || c.principal.checked_add(c.bounty) != Some(e.lamports) {
            return Err("stale contract");
        }
        Ok((t, c))
    }

    fn exercise(&self, owner: &Holder, funded: &[u8], improved: &[u8]) {
        let e = self.open(PROVED);
        assert_eq!((e.nonce, e.lamports), (2, PAYS));
        assert_eq!(self.recover(&[], &e), Err("missing opening"));
        assert_eq!(self.recover(funded, &e), Err("stale contract"));
        let (terms, now) = self.recover(improved, &e).unwrap();
        assert_eq!((terms.owner, &terms.first, terms.reward), (owner.account, &pays(5, 4), REWARD));
        assert_eq!((now.released, now.principal, now.bounty, &now.circuit), (0, PAYS, 0, &pays(10, 2)));
        let mut changed = terms.clone();
        changed.reward += 1;
        assert_eq!(self.recover(&archive(&self.pins, &changed, &now), &e), Err("bound key"));

        let mine = self.ledger.get(&terms.owner).unwrap().as_vk().unwrap();
        assert_eq!((mine.nonce, mine.commitment, mine.port.as_slice()), (1, wide(&COMMITMENT), &[(NATIVE, 0)][..]));
        let keys = owner.keys(mine).unwrap();
        let vk = step::narrow(&mine.vk).unwrap();
        assert_eq!(keys.vk(), vk);
        assert_eq!(owner.first, vk);
        assert!(Holder::new([0x57; 32], &self.inst).keys(mine).is_err());
        let finder = self.ledger.get(&self.finder).unwrap();
        assert_eq!(net(&finder.holds(), NATIVE), i128::from(PRIZE));

        // The program checks the transaction, including who receives the
        // credit. Rebuild a consistent place even for the negative control.
        let action = Move::Pay { lamports: now.principal, first: true };
        let place_for = |with| contract::place(&terms, &now, &action, e.vk, [e.key, self.inst], [e.nonce, e.slot], with).unwrap();
        let other = With { other: self.finder, first: false };
        assert!(
            Leg { terms: &terms, before: &now, action: &action, finding: None, place: &place_for(other).1, vk: e.vk, with: Some(other) }
                .run()
                .is_err()
        );
        let with = With { other: terms.owner, first: false };
        let (salt, place) = place_for(with);
        let leg = Leg { terms: &terms, before: &now, action: &action, finding: None, place: &place, vk: e.vk, with: Some(with) };
        let short = Move::Pay { lamports: PAYS - 1, first: true };
        let wrong = contract::place(&terms, &now, &short, e.vk, [e.key, self.inst], [e.nonce, e.slot], with).unwrap().1;
        assert!(Leg { action: &short, place: &wrong, ..leg }.run().is_err());
        let dir = artifacts().join("sem_vm/verifier");
        let shapes = [contract::PLAIN, contract::BETTER].map(|name| descriptor(&dir, name).unwrap());
        let (after, gain, proof) = leg.show(&shapes, [43; 32]).unwrap();
        assert_eq!(proof.key.bound_vk(), e.vk);
        assert_eq!((after.principal, after.bounty, after.released, gain), (0, 0, PAYS, -(PAYS as i64)));
        let call = ProgramCall::from_node_bytes(&proof.node_bytes().unwrap()).unwrap();
        let claim = Claim::Leg {
            tx: place.tx,
            key: e.key,
            commitment: after.commitment(),
            moves: Moves::lamports(gain),
            before: e.commitment,
            vk: e.vk,
            nonce: e.nonce,
            slot: e.slot,
        };
        call.check_node(&self.inst, &claim).unwrap();
        let mut altered = self.inst;
        altered[0] ^= 1;
        assert!(call.check_node(&altered, &claim).is_err());
        let mut displaced = claim.clone();
        if let Claim::Leg { slot, .. } = &mut displaced {
            *slot += 1;
        }
        assert!(call.check_node(&self.inst, &displaced).is_err());

        // Resume the original signing journal only after authenticating all
        // public data. Step verifies the signature and produces the sole
        // outstanding claim, which must be the leg verified above.
        let mut b = Batch::new(self.inst, self.ledger);
        let credit = Moves::lamports(-gain);
        assert!(!owner.due(mine).unwrap(), "restored signing history must cover the funding nonce");
        let turn = owner.turn(mine, 0).unwrap();
        assert!(turn.change().is_none() && turn.nonce == mine.nonce && turn.vk() == vk);
        let digest = b.leg_digest_for(&place.tx, &terms.owner, &COMMITMENT, &credit, turn.nonce).unwrap();
        let signature = hex::decode(turn.sign(&digest).unwrap()).unwrap();
        let tx = Transaction {
            salt,
            legs: vec![
                StepLeg { key: e.key, commitment: after.commitment(), moves: Moves::lamports(gain), auth: Auth::Claimed },
                StepLeg { key: terms.owner, commitment: COMMITMENT, moves: credit, auth: Auth::signed_from(&signature).unwrap() },
            ],
            ..Default::default()
        };
        assert_eq!(tx.digest(), place.tx);
        let mut tampered = tx.clone();
        tampered.salt[0] ^= 1;
        let mut invalid = Batch::new(self.inst, self.ledger);
        invalid.transaction(&tampered).unwrap();
        assert!(invalid.run().is_err());
        b.transaction(&tx).unwrap();
        b.run().unwrap();
        assert_eq!(b.claims(), &[claim]);
        let post = b.ledger();
        let spent = post.get(&e.key).unwrap().as_vk().unwrap();
        assert_eq!((spent.nonce, net(&spent.port, NATIVE)), (3, 0));
        assert_eq!(net(&post.get(&terms.owner).unwrap().holds(), NATIVE), i128::from(PAYS));
        assert_eq!(post.get(&self.finder), Some(finder));
        assert!(post.is_done(&place.tx) && !self.ledger.is_done(&place.tx));
        assert!(Batch::new(self.inst, post).transaction(&tx).is_err());
        assert!(after.after(&terms, &action).is_err());

        // The two-leg transaction names no L1 address. Verify separately
        // the reserved last key's consent under the actual opened owner VK.
        let consent = |to: [u8; 32]| wind_out::consent(&self.vault, &terms.owner, &to);
        let message = consent(self.to);
        let sig = keys.sign_last(&message);
        let mut run = Run::consent(addr(&user(89)), self.vault, message, vk, sig.salt, keys.generation());
        let items = [&[SHOWN, sig.shown.len() as u8][..], &words(&sig.shown), &[KEY_PATH], &words(&sig.path)].concat();
        run.items(&HostKeccak256, &items).unwrap();
        assert!(run.consents(&self.vault, &message, &vk));
        assert!(!run.consents(&self.vault, &consent(addr(&user(90))), &vk));
        assert!(!run.consents(&self.vault, &message, &e.vk));
        println!("Verified original payment proof, signed pair and last-key consent at slot {}, nonce {}. Finder keeps {PRIZE}.", e.slot, e.nonce);
        self.direct_vault(&e, &now, &after, &place.tx);
    }

    fn direct_vault(&self, e: &Escape, now: &Contract, after: &Contract, paired_tx: &Root) {
        use dsig_solana_wire::semvm::machine::{CHECK_MAGIC, DONE, STATEMENT_WORDS, c};
        let (vault, to) = (&self.vault, &self.to);
        let moved = after.commitment();
        assert_ne!(*paired_tx, dsig_solana_wire::escape_item::exit_tx(vault, &e.key, to, false));

        // Isolate the key check as in wind_out::a_book_goes_on_by_its_proofs.
        // Even granting DONE and the exact exit statement, the consumer
        // derives book_vk. These control words never go to the network.
        let name = address_of(&self.pins.shapes[0]);
        let ordinary = book_vk(&name);
        assert_ne!(ordinary, e.vk);
        let data = [&ledger_run::bytes(&moved)[..], &PAYS.to_le_bytes(), &self.now.to_le_bytes()].concat();
        let leaves = |account: &Escape| {
            let slot = account.slot + (self.now - self.settled);
            let st = wind_out::exit_leg(vault, &account.key, &account.vk, to, &account.commitment, &moved, PAYS, account.nonce, slot);
            let mut check = vec![0u64; c::LEN + STATEMENT_WORDS];
            check[c::MAGIC] = CHECK_MAGIC;
            check[c::KEY..c::PHASE].copy_from_slice(&key_of(&name));
            check[c::PHASE] = DONE;
            check[c::LEN + 4..c::LEN + 8].copy_from_slice(&st);
            account.leaves(vault, to, Went::default(), self.settled, self.now, &data, &check)
        };
        assert_eq!(leaves(&Escape { vk: ordinary, ..*e }).unwrap().0, PAYS);
        assert_eq!(leaves(e), Err(Refused::Signature));

        // The same wires work in a legacy treasury. Its commitment is
        // only the counter and its owner is an Ed25519 key.
        let treasury = self.open(TREASURY);
        let floor = wide(&self.pins.shapes[0]);
        let update = LastUpdate { floor: &floor, circuit: &now.circuit, settled: now.released, paid: 0, lamports: PAYS };
        let wires = now.circuit.solve(now.released, after.released).unwrap();
        let data = update.data(&wires).unwrap();
        assert_eq!(treasury.asks(vault, to, 0, &data).unwrap_err(), Refused::Program);
        let legacy = Escape { commitment: step::short(&vault::commitment(now.released)), ..treasury };
        let asked = legacy.asks(vault, to, 0, &data).unwrap();
        let pk = addr(&user(51));
        let old = vk_of(&VkDesc::Vault { floor, circuit: now.circuit.digest(), owner: pk });
        assert!(asked.of(&old, &pk) && !asked.of(&e.vk, &pk));
        let charged = Went::default().less(PAYS, e.lamports).unwrap();
        assert_eq!(charged.less(PAYS, e.lamports), Err(Refused::Amount));
        println!("Direct vault: PROVED refused Signature, TREASURY refused Program. No L1 payout.");
    }
}

fn words(roots: &[Root]) -> Vec<u8> {
    roots.as_flattened().iter().flat_map(|word| word.to_le_bytes()).collect()
}

fn archive(pins: &ProvenContractEnv, terms: &Terms, now: &Contract) -> Vec<u8> {
    let mut b = words(&pins.shapes);
    contract::write_terms(&mut b, terms);
    contract::write_contract(&mut b, now);
    b
}

/// Run the same proof and consumer checks without waiting for the process
/// network. Here Step and the actual contract program produce the ledger;
/// there is no L1 settlement or handover in this smaller test.
#[test]
fn funded_and_improved_step_ledger_checks_the_return_and_the_direct_vault_boundary() {
    let inst = [21, 22, 23, 24];
    let dir = tempfile::tempdir().unwrap();
    let path = key_file(dir.path(), &user(51));
    let owner = Holder::load(Path::new(&path), &inst).unwrap();
    let finder = Keys::new([0x56; 32]);
    let pins = ProvenContractEnv::load_strict(&artifacts()).unwrap();
    let terms = Terms { owner: owner.account, first: pays(5, 4), reward: REWARD, number: 0, statement: pins.statement };
    let vk = terms.key(pins.shapes).bound_vk();
    let mut b = Batch::new(inst, &Ledger::default());
    for k in [owner.first, finder.vk(), vk] {
        b.register(k).unwrap();
    }
    assert_eq!(b.create(owner.first, None, COMMITMENT, 0).unwrap(), owner.account);
    owner.opened().unwrap();
    let theirs = b.create(finder.vk(), None, COMMITMENT, 0).unwrap();
    let key = b.create(vk, None, terms.fresh().commitment(), 0).unwrap();
    b.deposit(owner.account, PAYS + PRIZE).unwrap();
    b.run().unwrap();

    let advance = |b: &mut Batch, before: &Contract, other: Root, action: Move, finding: Option<&Finding>, sign: &dyn Fn(&Root) -> Auth| {
        let at = b.ledger();
        let nonce = at.get(&key).unwrap().as_vk().unwrap().nonce;
        let with = With { other, first: false };
        let (salt, place) = contract::place(&terms, before, &action, vk, [key, inst], [nonce, at.slot], with).unwrap();
        let (after, gain, _) = Leg { terms: &terms, before, action: &action, finding, place: &place, vk, with: Some(with) }.run().unwrap();
        let digest = b.leg_digest(&place.tx, &other, &COMMITMENT, &Moves::lamports(-gain)).unwrap();
        let tx = Transaction {
            salt,
            legs: vec![
                StepLeg { key, commitment: after.commitment(), moves: Moves::lamports(gain), auth: Auth::Claimed },
                StepLeg { key: other, commitment: COMMITMENT, moves: Moves::lamports(-gain), auth: sign(&digest) },
            ],
            ..Default::default()
        };
        b.transaction(&tx).unwrap();
        b.run().unwrap();
        assert_eq!(
            b.claims().last(),
            Some(&Claim::Leg {
                tx: place.tx,
                key,
                commitment: after.commitment(),
                moves: Moves::lamports(gain),
                before: before.commitment(),
                vk,
                nonce,
                slot: place.slot
            })
        );
        after
    };
    let turn = owner.turn(b.ledger().get(&owner.account).unwrap().as_vk().unwrap(), 0).unwrap();
    let fund = Move::Fund { principal: PAYS, payment: PAYS, bounty: PRIZE };
    let funded =
        advance(&mut b, &terms.fresh(), owner.account, fund, None, &|d| Auth::signed_from(&hex::decode(turn.sign(d).unwrap()).unwrap()).unwrap());
    drop(turn);
    drop(owner);
    b.tick();
    let found = Finding::read(&artifacts(), FIRST_FOLD, &theirs).unwrap();
    let improved = advance(&mut b, &funded, theirs, Move::Improve { next: pays(10, 2) }, Some(&found), &|d| Auth::Signed(finder.sign(0, d).unwrap()));
    let (old, current) = (archive(&pins, &terms, &funded), archive(&pins, &terms, &improved));
    let restored = Holder::load(Path::new(&path), &inst).unwrap();
    let ctx = Frozen { ledger: b.ledger(), inst, vault: addr(&user(87)), key, finder: theirs, pins, to: addr(&user(88)), settled: 1, now: 100 };
    ctx.exercise(&restored, &old, &current);
}
