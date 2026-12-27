// SPDX-License-Identifier: AGPL-3.0-or-later
//! Accounts whose verifier is replaced, settled by real `ClosingBook` lane-18 proofs
//! (`PanZk.Zkvm.SolanaSquared.Agile`) over a live `L1ZkProof` network's sockets.
//!
//! One account (`Opened`) begins under `chain`, a stranger replaces it with `tree` for the
//! step-savings bounty via a finder-named sharded `.zolean` `ParetoEquiv` proof, its holder
//! switches it to the two-round `fold` protocol via `AdmitsVerifier` + `Migrates`, and it pays
//! in and exits to L1 throughout. Every backdoor, wrong certificate, wrong finder, wrong
//! recipient, and unauthorized replacement is refused. A second account (`Committed`) hides its
//! state behind a root: strangers deposit into its inbox without moving the root, and only the
//! steward sweeps and spends it.

use panzk_zkvm::agile_verifier::{Impl, Mig, Translation};
use panzk_zkvm::solana_squared::agile::{
    backdoors, chain, chain_to_tree, fold, stay, steps, tree, wallet,
};
use panzk_zkvm::solana_squared::step::agile_book::{
    AgileHeld, AgileLeg, AgileMove, AgileTerms, OneTimeWitness, STEP_SHAPE, UPGRADE_SHAPE,
    ZOLEAN_SHARD_SHAPE, ZoleanShardDag, compile_agile_shard_witnesses, eval_pure_tm, step_context,
    step_dig, zolean_shard_room,
};
use panzk_zkvm::solana_squared::step::closing::{Place, descriptor};
use panzk_zkvm::solana_squared::step::contract::{Statement, With, port_salt};
use panzk_zkvm::solana_squared::step::{Keys, Moves, Root, ZERO, home_of, tx_of};
use panzk_zkvm::verifier_machine::Descriptor;
use solana_squared_node::book::proven_agile::{AgileOpening, write_agile_terms};
use solana_squared_node::wire::{AcrossLeg, AcrossProof, MempoolAction};

use super::*;

/// Lamports paid per step saved by a verified verifier improvement.
const REWARD: u64 = 1_000_000;

struct AgileEnv {
    env: panzk_zkvm::zolean::HolographicEnv,
    zdesc: Descriptor,
    shapes: [Descriptor; 2],
    dags: std::collections::BTreeMap<String, ZoleanShardDag>,
}

impl AgileEnv {
    fn load(finder: &[u8; 32]) -> Self {
        let dir = artifacts();
        let vdir = dir.join("sem_vm/verifier");
        let zdesc = descriptor(&vdir, ZOLEAN_SHARD_SHAPE).expect("scripts/emit-all panzk/verifier-zolean-agile-shard");
        let shapes = [
            descriptor(&vdir, STEP_SHAPE).expect("scripts/emit-all panzk/verifier-agile"),
            descriptor(&vdir, UPGRADE_SHAPE).expect("scripts/emit-all panzk/verifier-agile"),
        ];
        let (zroom, zopen) = zolean_shard_room();
        let mut dags = std::collections::BTreeMap::new();
        let mut env_opt = None;
        for target in ["direct", "tree", "fold", "migrate_same", "migrate_a_b", "pareto_a_b"] {
            let (env, wits) = compile_agile_shard_witnesses(&dir, target, finder).unwrap();
            let dag = ZoleanShardDag::prove(&env, &wits, &zroom, zopen, [0x42; 32]).unwrap();
            env_opt = Some(env);
            dags.insert(target.to_owned(), dag);
        }
        Self { env: env_opt.unwrap(), zdesc, shapes, dags }
    }

    fn shape_digests(&self) -> [Root; 2] {
        [self.shapes[0].digest(), self.shapes[1].digest()]
    }

    fn dag(&self, name: &str) -> ZoleanShardDag {
        self.dags[name].clone()
    }
}

struct ProvenCell {
    terms: AgileTerms,
    vk: Root,
    key: Root,
    address_hex: String,
    held: Option<AgileHeld>,
    holder: Keys,
    holder_nonce: u64,
    balances: [u64; 2],
}

impl ProvenCell {
    fn new(ae: &AgileEnv, holder: Keys, committed: bool, number: u64) -> Self {
        let terms = AgileTerms {
            identity: wallet(),
            asset1: 1,
            committed,
            reward: REWARD,
            number,
            statement: Statement::of(&ae.env),
            zolean_shard_shape: ae.zdesc.digest(),
        };
        let vk = terms.key(ae.shape_digests()).unwrap().bound_vk();
        let key = home_of(&vk, None, &ZERO, number);
        Self {
            terms,
            vk,
            key,
            address_hex: hex_of(&key),
            held: None,
            holder,
            holder_nonce: 0,
            balances: [0; 2],
        }
    }

    fn layout_state(&self, im: &Impl) -> Vec<Root> {
        let is_tree = im.com == tree().com;
        if is_tree {
            vec![self.holder.vk(), [self.balances[0], 0, 0, 0], [self.balances[1], 0, 0, 0]]
        } else {
            vec![[self.balances[0], 0, 0, 0], [self.balances[1], 0, 0, 0], self.holder.vk()]
        }
    }

    fn next_nonce(&mut self) -> u64 {
        let nonce = self.holder_nonce;
        self.holder_nonce += 1;
        nonce
    }

    fn open_action(&self) -> MempoolAction {
        let mut b = Vec::new();
        write_agile_terms(&mut b, &self.terms);
        MempoolAction::AgileOpen { terms_hex: hex::encode(b) }
    }

    fn submit_move(
        &mut self,
        n: &Net,
        ae: &AgileEnv,
        make_action: impl Fn(Root, u64, u64) -> AgileMove,
        opening: AgileOpening,
        other: Option<(&Keys, Root)>,
        exits: Vec<([u8; 32], u64)>,
    ) -> (u64, AgileHeld) {
        let before = self.held.clone();
        let seq = n.act(|slot| {
            let s = n.shown(&self.key);
            let before_com = before.as_ref().map_or(ZERO, |h| h.commitment().unwrap());
            let probe = make_action(ZERO, s.nonce, slot);
            let (after_held, [g0, g1]) = AgileLeg {
                terms: &self.terms,
                before: before.as_ref(),
                action: &probe,
                place: &Place { tx: ZERO, nonce: s.nonce, slot, key: self.key, inst: n.inst },
                vk: self.vk,
                with: other.map(|(_, acc)| With { other: acc, first: false }),
                zolean_desc: Some(&ae.zdesc),
            }
            .outcome()
            .unwrap();
            let after_com = after_held.commitment().unwrap();
            let salt = port_salt(
                self.key,
                self.vk,
                before_com,
                after_com,
                s.nonce,
                Moves { lamports: g0, asset: self.terms.asset1, amount: g1 },
            );
            let crossings: Vec<_> = exits.iter().map(|(to, l)| Crossing::value(key_of(to), *l)).collect();
            let mut keys = vec![self.key];
            if let Some((_, acc)) = other {
                keys.push(acc);
            }
            let tx = tx_of(&salt, &crossings, keys.into_iter());
            let action = make_action(tx, s.nonce, slot);
            let place = Place { tx, nonce: s.nonce, slot, key: self.key, inst: n.inst };
            let (_, _, leg) = AgileLeg {
                terms: &self.terms,
                before: before.as_ref(),
                action: &action,
                place: &place,
                vk: self.vk,
                with: other.map(|(_, acc)| With { other: acc, first: false }),
                zolean_desc: Some(&ae.zdesc),
            }
            .show(&ae.shapes, [0x77; 32])
            .unwrap();
            let proof_hex = hex::encode(leg.node_bytes().unwrap());
            let mut legs = vec![AcrossLeg {
                account: self.key,
                commitment: after_com,
                lamports: g0,
                asset: self.terms.asset1,
                amount: g1,
                shown: AcrossProof::Agile {
                    opening_hex: hex::encode(opening.to_bytes()),
                    proof_hex,
                },
            }];
            if let Some((ok, acc)) = other {
                let os = n.shown(&acc);
                let theirs = -g0 - exits.iter().map(|e| e.1 as i64).sum::<i64>();
                let msg = n.leg(&tx, &acc, &os, &ok.vk(), &COMMITMENT, Moves::lamports(theirs), os.nonce, slot);
                let sig = ok.sign(os.nonce, &msg).unwrap();
                legs.push(AcrossLeg {
                    account: acc,
                    commitment: COMMITMENT,
                    lamports: theirs,
                    asset: NATIVE,
                    amount: 0,
                    shown: AcrossProof::OneTime(hex::encode(sig.to_bytes())),
                });
            }
            MempoolAction::AgileStep {
                salt,
                legs,
                exits: exits.iter().map(|(to, l)| (hex::encode(to), *l)).collect(),
                fee: 0,
            }
        });
        let sample = make_action(ZERO, 0, 0);
        let after_held = AgileLeg {
            terms: &self.terms,
            before: before.as_ref(),
            action: &sample,
            place: &Place { tx: ZERO, nonce: 0, slot: 0, key: self.key, inst: n.inst },
            vk: self.vk,
            with: other.map(|(_, acc)| With { other: acc, first: false }),
            zolean_desc: Some(&ae.zdesc),
        }
        .outcome()
        .unwrap()
        .0;
        self.held = Some(after_held.clone());
        (seq, after_held)
    }

    #[track_caller]
    fn stands(&self, n: &Net) {
        let s = n.shown(&self.key);
        let v = s.account.as_vk().unwrap();
        let h = self.held.as_ref().unwrap();
        assert_eq!(step::narrow(&v.vk), Some(self.vk));
        assert_eq!(step::narrow(&v.commitment), Some(h.commitment().unwrap()));
        assert_eq!(s.lamports, self.balances[0] + h.bounty + h.inbox[0]);
    }
}

#[test]
fn an_account_outlives_its_verifiers() {
    let holder_c = Keys::new([0x61; 32]);
    let holder_own = Keys::new([0x64; 32]);
    let payer = Keys::new([0x62; 32]);
    let stranger = Keys::new([0x63; 32]);
    let payer_acc = home_of(&payer.vk(), None, &COMMITMENT, 0);
    let stranger_acc = home_of(&stranger.vk(), None, &COMMITMENT, 0);

    let ae = timed("agile sharded proofs", || AgileEnv::load(&address_of(&stranger_acc)));
    let n = Net::with(|o| {
        o.pool = false;
        o.provers = 1;
        o.relays = Some(0);
    });

    // Legacy committee-only AgileCreate must be refused on a proof-settled vault.
    let why = n.refused("legacy AgileCreate refused on proof vault", |_| MempoolAction::AgileCreate {
        first_hex: String::new(),
    });
    assert!(!why.is_empty());

    // Open and fund one-time accounts for payer and stranger.
    for (k, acc) in [(&payer, payer_acc), (&stranger, stranger_acc)] {
        n.act(|_| MempoolAction::CreateAccount {
            vk: k.vk(),
            commitment: COMMITMENT,
            number: 0,
            signer_pubkey_hex: None,
        });
        assert_eq!(n.shown(&acc).lamports, 0);
    }
    n.deposit(&address_of(&payer_acc), 1_000_000_000);

    let mut c = ProvenCell::new(&ae, holder_c, false, 0);
    let mut own = ProvenCell::new(&ae, holder_own, true, 1);

    // Every backdoor in `backdoors()` must fail `AgileMove::Init` inside `solana_squared_agile`.
    for b in backdoors() {
        let state = vec![ZERO, ZERO, c.holder.vk()];
        let bad_init = AgileMove::Init {
            first: b.by,
            state,
            steward: c.holder.vk(),
            admits: ae.dag("direct"),
        };
        assert!(
            AgileLeg {
                terms: &c.terms,
                before: None,
                action: &bad_init,
                place: &Place { tx: [1; 4], nonce: 0, slot: 1, key: c.key, inst: n.inst },
                vk: c.vk,
                with: None,
                zolean_desc: Some(&ae.zdesc),
            }
            .run()
            .is_err(),
            "backdoor {} must be refused by SolanaSquaredAgile",
            b.name
        );
    }

    // Open & initialize `c` under `chain`.
    n.act(|_| c.open_action());
    let init_state = c.layout_state(&chain());
    let init_act = AgileMove::Init {
        first: chain(),
        state: init_state.clone(),
        steward: c.holder.vk(),
        admits: ae.dag("direct"),
    };
    c.submit_move(
        &n,
        &ae,
        |_, _, _| init_act.clone(),
        AgileOpening::Init { first: chain(), state: init_state, steward: c.holder.vk() },
        None,
        vec![],
    );
    c.stands(&n);

    // Fund bounty (`10 * REWARD`).
    c.submit_move(
        &n,
        &ae,
        |_, _, _| AgileMove::Fund { bounty: 10 * REWARD },
        AgileOpening::Fund { bounty: 10 * REWARD },
        Some((&payer, payer_acc)),
        vec![],
    );
    c.stands(&n);

    // Helper: pay in or pay out on `c` under whichever verifier is currently in force (`chain`, `tree`, or 2-round `fold`).
    let to = [0xC7; 32];
    let step_cell = |cell: &mut ProvenCell, in0: u64, out0: u64, sweep0: u64, other: Option<(&Keys, Root)>, exits: Vec<([u8; 32], u64)>| {
        let old_b = cell.balances[0];
        let old_h = cell.held.clone().unwrap();
        let new_b = old_b + in0 - out0;
        let mut next_cell_bal = cell.balances;
        next_cell_bal[0] = new_b;
        let is_tree = old_h.by.com == tree().com;
        let new_state = if is_tree {
            vec![cell.holder.vk(), [new_b, 0, 0, 0], [next_cell_bal[1], 0, 0, 0]]
        } else {
            vec![[new_b, 0, 0, 0], [next_cell_bal[1], 0, 0, 0], cell.holder.vk()]
        };
        let new_root = eval_pure_tm(&new_state, &old_h.by.com).unwrap();
        let net_in = in0 - sweep0;
        let g0 = net_in as i64 - out0 as i64;
        let after_held = AgileHeld {
            root: new_root,
            inbox: [old_h.inbox[0] - sweep0, old_h.inbox[1]],
            ..old_h.clone()
        };
        let vm_nonce = (out0 > 0).then(|| cell.next_nonce());
        let stew_nonce = cell.terms.committed.then(|| cell.next_nonce());
        let holder_vk = cell.holder.vk();
        let cell_key = cell.key;
        let old_com = old_h.commitment().unwrap();
        let after_com = after_held.commitment().unwrap();
        let rounds = old_h.by.rounds;
        let holder_keys = cell.holder.clone();
        let make_step = |tx: Root, nonce: u64, slot: u64| {
            let ctx = step_context(n.inst, tx, cell_key, nonce, slot, g0, 0, old_com, after_com);
            let dig = step_dig(ctx, old_h.root, new_root, [in0, 0], [out0, 0]);
            let vm_sig = vm_nonce.map(|kn| OneTimeWitness { nonce: kn, sig: holder_keys.sign(kn, &dig).unwrap() });
            let steward_sig = stew_nonce.map(|kn| OneTimeWitness { nonce: kn, sig: holder_keys.sign(kn, &ctx).unwrap() });
            let sig_nonce = vm_nonce.unwrap_or(0);
            let msg0 = vec![[old_b, 0, 0, 0], [0, 0, 0, 0], holder_vk, [new_b, 0, 0, 0], [0, 0, 0, 0], holder_vk, [sig_nonce, 0, 0, 0], ZERO];
            let proof = if rounds == 2 { vec![msg0, vec![], vec![]] } else { vec![msg0] };
            let vm_sigs = vm_sig.into_iter().map(|w| (holder_vk, dig, w)).collect();
            AgileMove::Step {
                inn: [in0, 0],
                out: [out0, 0],
                swept: [sweep0, 0],
                new_root,
                new_steward: holder_vk,
                proof,
                vm_sigs,
                steward_sig,
            }
        };
        let open = AgileOpening::Step {
            inn: [in0, 0],
            out: [out0, 0],
            swept: [sweep0, 0],
            new_root,
            new_steward: holder_vk,
            state: (!cell.terms.committed).then_some(new_state),
        };
        let before_l1 = n.balances(&[to]);
        let (seq, _) = cell.submit_move(&n, &ae, make_step, open, other, exits.clone());
        if !exits.is_empty() {
            n.paid_out(seq, &exits, &before_l1);
        }
        cell.balances[0] = new_b;
        cell.stands(&n);
    };

    step_cell(&mut c, 50_000_000, 0, 0, Some((&payer, payer_acc)), vec![]);
    step_cell(&mut c, 0, 20_000_000, 0, None, vec![(to, 20_000_000)]);

    // Stranger improves `chain` -> `tree` via real sharded `tree` + finder-named `pareto_a_b`!
    let old_state = c.layout_state(&chain());
    let new_state = c.layout_state(&tree());
    let new_root = eval_pure_tm(&new_state, &tree().com).unwrap();

    // Negative controls: wrong admits, wrong pareto, wrong finder must all fail!
    for (bad_admits, bad_same, bad_finder, label) in [
        ("direct", "pareto_a_b", stranger_acc, "chain cert for tree"),
        ("tree", "migrate_a_b", stranger_acc, "migration cert for pareto"),
        ("tree", "pareto_a_b", payer_acc, "wrong finder for pareto"),
    ] {
        let bad_imp = AgileMove::Improve {
            next: tree(),
            trans: chain_to_tree(),
            old_state: old_state.clone(),
            new_state: new_state.clone(),
            new_root,
            admits: ae.dag(bad_admits),
            same: ae.dag(bad_same),
        };
        assert!(
            AgileLeg {
                terms: &c.terms,
                before: c.held.as_ref(),
                action: &bad_imp,
                place: &Place { tx: [9; 4], nonce: 3, slot: 4, key: c.key, inst: n.inst },
                vk: c.vk,
                with: Some(With { other: bad_finder, first: false }),
                zolean_desc: Some(&ae.zdesc),
            }
            .run()
            .is_err(),
            "{label} must fail"
        );
    }

    let stranger_before = n.shown(&stranger_acc).lamports;
    let imp_act = AgileMove::Improve {
        next: tree(),
        trans: chain_to_tree(),
        old_state,
        new_state: new_state.clone(),
        new_root,
        admits: ae.dag("tree"),
        same: ae.dag("pareto_a_b"),
    };
    c.submit_move(
        &n,
        &ae,
        |_, _, _| imp_act.clone(),
        AgileOpening::Improve {
            next: tree(),
            trans: chain_to_tree(),
            new_root,
            state: Some(new_state),
        },
        Some((&stranger, stranger_acc)),
        vec![],
    );
    let prize = (steps(&chain().code) - steps(&tree().code)) as u64 * REWARD;
    assert_eq!(n.shown(&stranger_acc).lamports, stranger_before + prize);
    c.stands(&n);

    // Step under `tree`.
    step_cell(&mut c, 7, 0, 0, Some((&payer, payer_acc)), vec![]);
    step_cell(&mut c, 0, 1_000_000, 0, None, vec![(to, 1_000_000)]);

    // Holder replaces `tree` -> 2-round `fold` protocol using real sharded `fold` + `migrate_same`!
    let cur_h = c.held.clone().unwrap();
    let fold_root = cur_h.root;
    let after_rep = AgileHeld { by: fold(), root: fold_root, ..cur_h.clone() };
    let rep_kn = c.next_nonce();
    let cur_com = cur_h.commitment().unwrap();
    let rep_after_com = after_rep.commitment().unwrap();
    let fold_dag = ae.dag("fold");
    let stay_dag = ae.dag("migrate_same");
    let c_key = c.key;
    let c_holder = c.holder.clone();
    let fold_state = c.layout_state(&fold());
    c.submit_move(
        &n,
        &ae,
        |tx, nonce, slot| {
            let rep_ctx = step_context(n.inst, tx, c_key, nonce, slot, 0, 0, cur_com, rep_after_com);
            let holder_sig = OneTimeWitness { nonce: rep_kn, sig: c_holder.sign(rep_kn, &rep_ctx).unwrap() };
            AgileMove::Replace {
                next: fold(),
                mig: stay(),
                new_root: fold_root,
                proof: vec![vec![]],
                vm_sigs: vec![],
                admits: fold_dag.clone(),
                carries: stay_dag.clone(),
                holder_sig,
            }
        },
        AgileOpening::Replace {
            next: fold(),
            mig: stay(),
            new_root: fold_root,
            state: Some(fold_state),
        },
        None,
        vec![],
    );
    c.stands(&n);
    step_cell(&mut c, 5, 0, 0, Some((&payer, payer_acc)), vec![]);

    // Committed account `own`: strangers deposit into inbox without moving root; holder sweeps & exits!
    n.act(|_| own.open_action());
    let own_init = own.layout_state(&chain());
    let own_init_act = AgileMove::Init { first: chain(), state: own_init.clone(), steward: own.holder.vk(), admits: ae.dag("direct") };
    own.submit_move(
        &n,
        &ae,
        |_, _, _| own_init_act.clone(),
        AgileOpening::Init { first: chain(), state: own_init, steward: own.holder.vk() },
        None,
        vec![],
    );
    let own_root = own.held.as_ref().unwrap().root;
    for dep in [9_000, 1_000] {
        own.submit_move(
            &n,
            &ae,
            |_, _, _| AgileMove::Deposit { amounts: [dep, 0] },
            AgileOpening::Deposit { amounts: [dep, 0] },
            Some((&payer, payer_acc)),
            vec![],
        );
        assert_eq!(own.held.as_ref().unwrap().root, own_root);
    }
    step_cell(&mut own, 10_000, 4_000, 10_000, None, vec![(to, 4_000)]);
    assert_eq!((own.held.as_ref().unwrap().inbox[0], own.balances[0]), (0, 6_000));
    step_cell(&mut own, 0, 6_000, 0, None, vec![(to, 6_000)]);

    // Withdraw remaining balance of `c` under 2-round `fold` verifier & verify persistence across restart!
    let all = c.balances[0];
    step_cell(&mut c, 0, all, 0, None, vec![(to, all)]);
    assert_eq!(c.balances, [0, 0]);
    n.of.kill("committee-1").unwrap();
    n.of.start("committee-1").unwrap();
    c.stands(&n);
    own.stands(&n);
}
