// SPDX-License-Identifier: AGPL-3.0-or-later
//! A bound-program contract that pays whoever makes its circuit cheaper, over a proof-settled
//! network's sockets: opened by `TreasuryOpen`, funded, improved twice by somebody its owner
//! never heard of via `.zolean` derivations (`bounty_first`, `bounty_second`), paid out to the
//! owner under every circuit (and the immutable first circuit), and settled on L1 by closing-book
//! proofs (`AcrossProof::Contract`). The owner and the finder each withdraw their own funds to L1.

use panzk_zkvm::ratchet_floor::Measure;
use panzk_zkvm::solana_squared::step::closing::{ProgramCall, descriptor};
use panzk_zkvm::solana_squared::step::contract::{
    self, Contract, FIRST_FOLD, Finding, Leg, Move, Opening, Terms, With,
};
use panzk_zkvm::vk_refine::{CircuitDesc, Gate, Wire};
use solana_squared_node::book::ProvenContractEnv;
use solana_squared_node::treasury::Policy;
use solana_squared_node::wire::{AcrossLeg, AcrossProof};

use super::*;

/// Theorem of `zklean_ratchet_proofs.export` folding two rows of a payment into one.
const SECOND_FOLD: &str = "PanZk.ZkLean.ParetoRatchetFloor.Export.bounty_second";
/// Lamports per constraint row saved.
const REWARD: u64 = 10_000_000;
/// Exact payment released per draw (4 * 5 * 1_000_000).
const PAYS: u64 = 20_000_000;

/// `share` times a million lamports a row, in `rows` rows.
fn pays(share: u64, rows: u64) -> CircuitDesc {
    let w = Wire::Wit(0);
    CircuitDesc {
        rows,
        gates: vec![
            Gate::Mul(Wire::Lit(1_000_000), Wire::Lit(share), w),
            Gate::Add(Wire::Inp, w, Wire::Out),
        ],
    }
}

/// Submit an action to `path` (`/submit` or `/improve`) for the next batch's slot and wait for L1 settlement.
#[track_caller]
fn act_at(n: &Net, path: &str, make: impl Fn(u64) -> MempoolAction) -> u64 {
    let mut last = String::new();
    for _ in 0..4 {
        let (_, slot) = n.still();
        match n.post(path, &serde_json::to_value(make(slot)).unwrap()) {
            Ok(r) => {
                let seq = num(&r["seq"]);
                let begun = Instant::now();
                loop {
                    let l1 = n.see();
                    if l1.seq > seq {
                        break;
                    }
                    assert!(
                        begun.elapsed() < PATIENCE,
                        "batch {seq} to settle on L1 (l1.seq={}, status={}): not in {PATIENCE:?}",
                        l1.seq,
                        n.status()
                    );
                    std::thread::sleep(Duration::from_millis(50));
                }
                n.still();
                return seq;
            }
            Err(e) => last = e,
        }
    }
    panic!("the action on {path} is refused: {last}");
}

/// An action on `path` that must be refused without advancing the ledger.
#[track_caller]
fn refused_at(n: &Net, path: &str, what: &str, make: impl Fn(u64) -> MempoolAction) -> String {
    let (seq, slot) = n.still();
    let state = n.see().state;
    let Err(why) = n.post(path, &serde_json::to_value(make(slot)).unwrap()) else {
        panic!("accepted on {path}: {what}");
    };
    assert_eq!(n.still().0, seq, "{what}: no batch was made of it");
    assert_eq!(n.see().state, state);
    println!("  refused: {what}: {why}");
    why
}

fn mutate_legs(action: &MempoolAction, change: impl FnOnce(&mut Vec<AcrossLeg>)) -> MempoolAction {
    let MempoolAction::AcrossInstances { salt, legs, fee } = action else {
        unreachable!("expected AcrossInstances");
    };
    let mut legs = legs.clone();
    change(&mut legs);
    MempoolAction::AcrossInstances { salt: *salt, legs, fee: *fee }
}

/// The bound contract as its users know it.
struct Known {
    shapes: [panzk_zkvm::verifier_machine::Descriptor; 2],
    shape_digests: [Root; 2],
    terms: Terms,
    key: Root,
    address_hex: String,
    now: Contract,
}

impl Known {
    fn vk(&self) -> Root {
        self.terms.key(self.shape_digests).bound_vk()
    }

    /// Prove a contract move and pair it with `other`'s one-time signature for batch slot `slot`.
    fn move_action(
        &self,
        n: &Net,
        action: Move,
        keys: &Keys,
        other: Root,
        finding: Option<&Finding>,
        slot: u64,
        seed: [u8; 32],
    ) -> (Contract, i64, MempoolAction) {
        let nonce = n.shown(&self.key).nonce;
        let other_s = n.shown(&other);
        let with = With { other, first: false };
        let (salt, place) = contract::place(
            &self.terms,
            &self.now,
            &action,
            self.vk(),
            [self.key, n.inst],
            [nonce, slot],
            with,
        )
        .unwrap();
        let (after, gain, leg) = Leg {
            terms: &self.terms,
            before: &self.now,
            action: &action,
            finding,
            place: &place,
            vk: self.vk(),
            with: Some(with),
        }
        .show(&self.shapes, seed)
        .unwrap();
        let opening = Opening {
            terms: self.terms.clone(),
            before: self.now.clone(),
            action,
        };
        let digest = n.leg(
            &place.tx,
            &other,
            &other_s,
            &keys.vk(),
            &COMMITMENT,
            Moves::lamports(-gain),
            other_s.nonce,
            slot,
        );
        let signed = AcrossProof::OneTime(hex::encode(
            keys.sign(other_s.nonce, &digest).unwrap().to_bytes(),
        ));
        let shown = AcrossProof::Contract {
            opening_hex: hex::encode(opening.to_bytes()),
            proof_hex: hex::encode(leg.node_bytes().unwrap()),
        };
        let leg = |account, commitment, lamports, shown| AcrossLeg {
            account,
            commitment,
            lamports,
            asset: NATIVE,
            amount: 0,
            shown,
        };
        let tx = MempoolAction::AcrossInstances {
            salt,
            legs: vec![
                leg(self.key, after.commitment(), gain, shown),
                leg(other, COMMITMENT, -gain, signed),
            ],
            fee: 0,
        };
        (after, gain, tx)
    }

    /// The account in the ledger is of the contract as it should be, and holds what the two books
    /// say; the gateway reports the same under `provenContracts` with `proofMode == "l1_proof"`.
    #[track_caller]
    fn stands(&self, n: &Net) {
        let s = n.shown(&self.key);
        let v = s.account.as_vk().unwrap();
        assert_eq!(v.commitment, wide(&self.now.commitment()));
        assert_eq!((v.vk, s.lamports), (wide(&self.vk()), self.now.principal + self.now.bounty));
        let state = ask("GET", &format!("{}/state", n.gateway), None).unwrap();
        let c = state["provenContracts"]
            .as_array()
            .unwrap()
            .iter()
            .find(|c| text(&c["address"]) == self.address_hex)
            .expect("the proven contract")
            .clone();
        assert_eq!(c["proofMode"], json!("l1_proof"));
        assert_eq!(c["l1Proved"], json!(true));
        assert_eq!(c["improvementCheck"], json!("zolean"));
        assert_eq!(
            ["principal", "bounty", "released", "rows", "lamports", "nonce"].map(|k| num(&c[k])),
            [
                self.now.principal,
                self.now.bounty,
                self.now.released,
                self.now.circuit.rows,
                self.now.principal + self.now.bounty,
                s.nonce,
            ]
        );
        assert_eq!(
            (num(&c["cost"]) as u128, unhex(&c["circuit"]), unhex(&c["first"])),
            (
                Measure::of(&self.now.circuit).cost,
                self.now.circuit.code(),
                self.terms.first.code()
            )
        );
        assert_eq!(num(&c["treasury"]["cap"]), PAYS);
        assert_eq!(c["treasury"]["flexible"], json!(false));
        assert!(!unhex(&c["opening"]).is_empty());
        assert!(
            state["venueProofs"]
                .as_array()
                .unwrap()
                .iter()
                .any(|vp| vp["venue"] == "provenContract"
                    && vp["address"] == self.address_hex
                    && vp["proofMode"] == "l1_proof"),
            "provenContract missing from venueProofs: {}",
            state["venueProofs"]
        );
    }
}

#[test]
fn a_contract_pays_strangers_for_a_cheaper_circuit() {
    let dir = artifacts();
    let pinned = ProvenContractEnv::load_strict(&dir).unwrap();
    let vdir = dir.join("sem_vm/verifier");
    let shapes = [
        descriptor(&vdir, contract::PLAIN).unwrap(),
        descriptor(&vdir, contract::BETTER).unwrap(),
    ];
    assert_eq!([shapes[0].digest(), shapes[1].digest()], pinned.shapes);

    let (owner, payer, stranger) = (Keys::new([0x51; 32]), Keys::new([0x52; 32]), Keys::new([0x53; 32]));
    let [mine, funder, finder] = [&owner, &payer, &stranger]
        .map(|k| home_of(&k.vk(), None, &COMMITMENT, 0));

    let n = Net::with(|o| {
        o.pool = false;
        // One prover avoids two workers duplicating ClosingBook + Root proofs after the 30s lease.
        o.provers = 1;
        o.relays = Some(0);
    });
    let network = ask("GET", &format!("{}/network", n.gateway), None).unwrap();
    assert_eq!(network["settledBy"], json!("proof"));
    assert_eq!(network["programCalls"], json!(true));
    assert_eq!(network["provenContracts"], json!(true));
    assert_eq!(network["provenTreasuries"], json!(true));
    assert!(
        network.get("contracts").is_none() || network["contracts"] == json!(false),
        "legacy committee contracts flag must remain disabled on L1ZkProof: {network}"
    );

    // Open one-time accounts for owner, payer and stranger; fund payer on L1.
    for k in [&owner, &payer, &stranger] {
        n.act(|_| MempoolAction::CreateAccount {
            vk: k.vk(),
            commitment: COMMITMENT,
            number: 0,
            signer_pubkey_hex: None,
        });
    }
    n.deposit(&address_of(&funder), 1_000_000_000);

    // Legacy Proof::Floor contract creation and malformed treasury policies are refused on L1ZkProof.
    let legacy_err = n.refused("legacy Proof::Floor BountyCreate", |_| MempoolAction::BountyCreate {
        terms_hex: "00".into(),
        circuit_code_hex: "00".into(),
        statement_words: vec![],
        zolean_cert_hex: "00".into(),
    });
    assert!(
        legacy_err.contains("not an action") || legacy_err.contains("Proof::Floor"),
        "unexpected legacy refusal: {legacy_err}"
    );
    let policy = Policy {
        owner: hex_of(&mine),
        unit: 1_000_000,
        share: 5,
        rows: 4,
        flexible: false,
        reward: REWARD,
        number: 0,
    };
    for (what, bad) in [
        ("zero-row treasury policy", Policy { rows: 0, ..policy.clone() }),
        ("multi-row flexible policy", Policy { flexible: true, rows: 4, ..policy.clone() }),
    ] {
        n.refused(what, |_| MempoolAction::TreasuryOpen(bad.clone()));
    }

    let terms = Terms {
        owner: mine,
        first: pays(5, 4),
        reward: REWARD,
        number: 0,
        statement: pinned.statement,
    };
    let vk = terms.key(pinned.shapes).bound_vk();
    let key = home_of(&vk, None, &terms.fresh().commitment(), 0);
    let mut c = Known {
        shapes,
        shape_digests: pinned.shapes,
        terms,
        key,
        address_hex: hex_of(&key),
        now: Contract {
            circuit: pays(5, 4),
            released: 0,
            principal: 0,
            bounty: 0,
        },
    };

    // Open the bound-program treasury on L1.
    n.act(|_| MempoolAction::TreasuryOpen(policy.clone()));
    c.stands(&n);

    // Negative controls on live /improve & /submit before funding.
    let (principal, bounty) = (3 * PAYS, 8 * REWARD);
    let (_, slot0) = n.still();
    let fund = Move::Fund { principal, bounty, payment: PAYS };
    // Neither what no payment of the circuit takes out again, nor a bounty beyond the prizes for all of its rows, has a proof. A maker that leaves its own check out is refused by the program.
    let all = REWARD * u64::try_from(Measure::of(&c.now.circuit).cost).unwrap();
    // One more lamport is all that tells a refused one from one that the program takes, at the same place.
    for (principal, bounty, payment, why) in [
        (PAYS, 0, PAYS, ""), (PAYS + 1, 0, PAYS, "whole number of payments"), (0, all, 0, ""), (0, all + 1, 0, "beyond the prizes for all rows"),
    ] {
        let action = Move::Fund { principal, bounty, payment };
        match c.now.after(&c.terms, &action) {
            Ok(_) => assert_eq!(why, ""),
            Err(e) => assert!(!why.is_empty() && format!("{e:?}").contains(why), "{e:?}"),
        }
        let place = panzk_zkvm::solana_squared::step::closing::Place { tx: [9; 4], nonce: 0, slot: slot0, key: c.key, inst: n.inst };
        let leg = Leg { terms: &c.terms, before: &c.now, action: &action, finding: None, place: &place, vk: c.vk(), with: None };
        let run = contract::contract_book().execute_with_args(25, 0, 0, &c.terms.hash(), 1 << 32, c.now.commitment(), leg.heap().unwrap());
        assert_eq!(run.is_ok_and(|r| r.statement.outcome == panzk_zkvm::sem_vm::SemOutcome::Ok), why.is_empty(), "{why}");
    }
    let (funded_after, _, fund_tx) = c.move_action(
        &n,
        fund.clone(),
        &payer,
        funder,
        None,
        slot0,
        [1; 32],
    );
    let bad_commitment = mutate_legs(&fund_tx, |l| l[0].commitment[0] ^= 1);
    assert!(refused_at(&n, "/improve", "tampered commitment", |_| bad_commitment.clone())
        .contains("does not move what the contract does"));
    let bad_lamports = mutate_legs(&fund_tx, |l| {
        l[0].lamports -= 1;
        l[1].lamports += 1;
    });
    assert!(refused_at(&n, "/improve", "tampered lamports", |_| bad_lamports.clone())
        .contains("does not move what the contract does"));
    let mutated_proof = mutate_legs(&fund_tx, |l| {
        if let AcrossProof::Contract { proof_hex, .. } = &mut l[0].shown {
            let mut raw = hex::decode(&*proof_hex).unwrap();
            let pos = raw.len() - 64;
            raw[pos] ^= 1;
            ProgramCall::from_node_bytes(&raw).expect("mutated proof still parses as SSQREG01");
            *proof_hex = hex::encode(raw);
        }
    });
    assert!(refused_at(&n, "/improve", "mutated contract proof", |_| mutated_proof.clone())
        .contains("program proof refused"));
    let bare_proven = mutate_legs(&fund_tx, |l| {
        if let AcrossProof::Contract { proof_hex, .. } = &l[0].shown {
            l[0].shown = AcrossProof::Proven(proof_hex.clone());
        }
    });
    let bare = refused_at(&n, "/improve", "bare Proven on /improve", |_| bare_proven.clone());
    assert!(bare.contains("AcrossProof::Contract"), "unexpected refusal of a bare proof: {bare}");
    c.stands(&n);

    // Fund principal + bounty via real closing-book proof on /improve.
    let payer_before = n.shown(&funder).lamports;
    act_at(&n, "/improve", |slot| {
        if slot == slot0 {
            fund_tx.clone()
        } else {
            c.move_action(&n, fund.clone(), &payer, funder, None, slot, [1; 32]).2
        }
    });
    c.now = funded_after;
    c.stands(&n);
    assert_eq!(n.shown(&funder).lamports, payer_before - principal - bounty);

    // Helper: owner draws PAYS into `mine`, verified by closing-book proof and settled on L1.
    let owner_pays = |c: &mut Known, first: bool, seed: u8| {
        let had = n.shown(&mine).lamports;
        let expected = c.now.after(&c.terms, &Move::Pay { lamports: PAYS, first }).unwrap().0;
        act_at(&n, "/improve", |slot| {
            c.move_action(&n, Move::Pay { lamports: PAYS, first }, &owner, mine, None, slot, [seed; 32]).2
        });
        c.now = expected;
        c.stands(&n);
        assert_eq!(n.shown(&mine).lamports, had + PAYS);
    };

    // A stranger cannot prove an owner payment, and cannot steal a finder-named derivation.
    {
        let (_, slot) = n.still();
        let nonce = n.shown(&c.key).nonce;
        let bad_pay = Move::Pay { lamports: PAYS, first: false };
        let with = With { other: finder, first: false };
        let (_, place) = contract::place(&c.terms, &c.now, &bad_pay, c.vk(), [c.key, n.inst], [nonce, slot], with).unwrap();
        assert!(
            Leg { terms: &c.terms, before: &c.now, action: &bad_pay, finding: None, place: &place, vk: c.vk(), with: Some(with) }
                .run()
                .is_err(),
            "stranger must not be able to prove Move::Pay"
        );
        let stolen = Finding::read(&dir, FIRST_FOLD, &mine).unwrap();
        let improve_two = Move::Improve { next: pays(10, 2) };
        let (_, place) = contract::place(&c.terms, &c.now, &improve_two, c.vk(), [c.key, n.inst], [nonce, slot], with).unwrap();
        assert!(
            Leg { terms: &c.terms, before: &c.now, action: &improve_two, finding: Some(&stolen), place: &place, vk: c.vk(), with: Some(with) }
                .run()
                .is_err(),
            "finder-named derivation for owner must not prove improvement for stranger"
        );
        let wrong_step = Finding::read(&dir, SECOND_FOLD, &finder).unwrap();
        assert!(
            Leg { terms: &c.terms, before: &c.now, action: &improve_two, finding: Some(&wrong_step), place: &place, vk: c.vk(), with: Some(with) }
                .run()
                .is_err(),
            "2->1 derivation must not prove 4->2 improvement"
        );
    }

    // Two improvements by a stranger with finder-named `.zolean` derivations: 4->2 rows, then 2->1 rows.
    let rows = |cd: &CircuitDesc| Measure::of(cd).cost as u64;
    let first_finding = timed("bounty_first finding", || Finding::read(&dir, FIRST_FOLD, &finder).unwrap());
    let second_finding = timed("bounty_second finding", || Finding::read(&dir, SECOND_FOLD, &finder).unwrap());
    let steps = [
        (pays(10, 2), &first_finding, 6 * REWARD, 3u8, 4u8),
        (pays(20, 1), &second_finding, 2 * REWARD, 5u8, 6u8),
    ];
    for (next_circuit, finding, expected_prize, imp_seed, pay_seed) in steps {
        let had = n.shown(&finder).lamports;
        let old_cost = rows(&c.now.circuit);
        let action = Move::Improve { next: next_circuit.clone() };
        let (expected_after, expected_gain) = c.now.after(&c.terms, &action).unwrap();
        assert_eq!((-expected_gain) as u64, expected_prize);
        act_at(&n, "/improve", |slot| {
            c.move_action(&n, action.clone(), &stranger, finder, Some(finding), slot, [imp_seed; 32]).2
        });
        c.now = expected_after;
        c.stands(&n);
        assert_eq!(n.shown(&finder).lamports, had + expected_prize);
        println!(
            "  {} constraint rows where there were {}, and {expected_prize} lamports for it",
            rows(&next_circuit),
            old_cost
        );
        // Owner's payments continue under the newly installed circuit.
        owner_pays(&mut c, false, pay_seed);
    }
    assert_eq!((c.now.bounty, c.now.principal, c.now.released), (0, PAYS, 2 * PAYS));

    // Owner draws the final payment using the immutable first circuit (`first: true`), emptying the contract.
    owner_pays(&mut c, true, 7);
    assert_eq!((c.now.bounty, c.now.principal, c.now.released), (0, 0, principal));
    assert_eq!(n.shown(&c.key).lamports, 0);
    assert_eq!(n.shown(&mine).lamports, principal);

    // Each holder spends the balance credited to their account in a separate
    // exit. Check its destination in the settled batch and the actual L1 balance.
    for (from, keys, to, lamports) in [
        (mine, &owner, [0xB7; 32], principal),
        (finder, &stranger, [0xB8; 32], bounty),
    ] {
        let was = n.balances(&[to]);
        let salt = n.salt();
        let exit_seq = n.act(|slot| {
            let exits = [Crossing::value(key_of(&to), lamports)];
            let tx = tx_of(&salt, &exits, std::iter::once(from));
            let s = n.shown(&from);
            assert_eq!(s.lamports, lamports);
            let m = n.leg(&tx, &from, &s, &keys.vk(), &COMMITMENT, Moves::lamports(-(lamports as i64)), s.nonce, slot);
            let auth_hex = hex::encode(keys.sign(s.nonce, &m).unwrap().to_bytes());
            MempoolAction::TransferOrExit {
                salt,
                from,
                from_new_commitment: COMMITMENT,
                to: None,
                to_new_commitment: None,
                to_new_vk: None,
                exit_recipient_hex: Some(hex::encode(to)),
                lamports,
                asset: NATIVE,
                token_amount: 0,
                fee: 0,
                auth_hex,
                signer_pubkey_hex: None,
            }
        });
        n.paid_out(exit_seq, &[(to, lamports)], &was);
        assert_eq!(n.balances(&[to])[0], was[0] + lamports);
        assert_eq!(n.shown(&from).lamports, 0);
        println!("  batch {exit_seq} paid {lamports} lamports on L1 to {}", hex::encode(to));
    }

    // The members agree on the proven contract from their own logs, after a restart too.
    n.of.kill("committee-1").unwrap();
    n.of.start("committee-1").unwrap();
    n.still();
    c.stands(&n);
}
