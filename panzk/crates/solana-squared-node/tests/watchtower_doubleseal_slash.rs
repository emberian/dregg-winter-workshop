// SPDX-License-Identifier: AGPL-3.0-or-later
//! Two of seven seats, with a staker behind one of them, seal two anchors of one number. The watchtower finds it by itself, from what peers send it or from L1 alone; L1 takes the bonds of both and of the staker
//! behind, gives the finder a tenth and burns the rest; and the five others, who were no quorum before, go on in the same epoch: they anchor, a batch settles with what they anchored, and so after the epoch ends.
//!
//! The program is Lean's `vault_node.so` in LiteSVM, the nodes are [`NodeCore`]s, and what they submit goes through the client that a node has. What checks a batch's proof is a program of its own, whose
//! verdict is written into its account here: the vault goes by that account.
//!
//!     cargo test --profile measure -p solana-squared-node --test watchtower_doubleseal_slash -- --nocapture

#![cfg(feature = "litesvm-backend")]

use std::path::Path;
use std::sync::Arc;

use dsig_solana_wire::bridge_vault::{
    self as v, BATCH_SEED, CHECK_FLOWS, CHECK_SETTLE, D_CHAIN, DEPOSIT_SEED, EXIT_DEPTH, Header, RootPublicFrame, SETTLE, ULOG_SEED, exit_node, told_exits_chain, told_inputs_chain, ulog_evidence,
};
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::finality::AnchorSeal;
use dsig_solana_wire::keccak::HostKeccak256 as H;
use dsig_solana_wire::ledger_run::{Crossing, VALUE, ZERO, bytes as word_bytes, carried};
use dsig_solana_wire::samasika::{EPOCH_SLOTS, Tip};
use dsig_solana_wire::semvm::last_proof::{CHECK_WORDS, CHECKED, S_NAME, S_OPENER, S_STATEMENT, S_WORK, TAKE, TAKE_DECIDER_MODE, decider_key};
use dsig_solana_wire::semvm::settle::DEPOSIT as FLOW_DEPOSIT;
use ed25519_dalek::{Signer as _, SigningKey};
use solana_address::Address as Pubkey;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer as _;
use solana_squared_node::anchor::{AnchorError, AnchorVote, WitnessSeal, sign_anchor_ed25519_once};
use solana_squared_node::cli::{KeygenOptions, bootstrap_l1, generate_cluster_configs};
use solana_squared_node::config::{L1ExecutionKind, NetworkManifest, RoleConfig, load_ed25519_signing_key, load_solana_keypair};
use solana_squared_node::core::{NodeCore, NodeEffect, NodeIn, vrf_secret};
use solana_squared_node::l1::{InMemoryLiteSvmL1, L1Action, L1Adapter as _, L1Rpc as _};
use solana_squared_node::vault_program::LEAN;
use solana_squared_node::wal::{ReplayState, Wal};
use solana_squared_node::wire::{PeerId, WireMsg, WsEvent};
use solana_transaction::Transaction;

/// In least bonds. The second and the third seal twice.
const STAKES: [u64; 7] = [310, 210, 140, 120, 90, 70, 60];
const GUILTY: [usize; 2] = [1, 2];
/// What somebody who runs no node has behind the second.
const BEHIND: u64 = 150;
const BOND: u64 = 1_000_000_000_000;
/// The program that checks proofs, and its key's name.
const DECIDER: [u8; 32] = [0xA3; 32];
const DECIDER_KEY: [u8; 32] = [0xCD; 32];

fn rw(k: Pubkey) -> AccountMeta {
    AccountMeta::new(k, false)
}
fn ro(k: Pubkey) -> AccountMeta {
    AccountMeta::new_readonly(k, false)
}

struct Net {
    m: NetworkManifest,
    l1: InMemoryLiteSvmL1,
    /// The same L1 with the watchtower's purse.
    finder: InMemoryLiteSvmL1,
    payer: Keypair,
    keys: Vec<SigningKey>,
    logs: Vec<(Wal, ReplayState)>,
    decider: [u8; 32],
}

impl Net {
    fn seal(&self, log_seq: u64, digest: u8) -> AnchorSeal {
        AnchorSeal { vault: self.m.vault_address().unwrap(), log_seq, inputs_root: [digest; 32], zoda_da_root: [0xDA; 32] }
    }

    /// The seat signs by its log.
    fn vote(&mut self, i: usize, s: &AnchorSeal) -> Result<AnchorVote, String> {
        let (wal, said) = &mut self.logs[i];
        sign_anchor_ed25519_once(wal, said, &self.keys[i], i as u16, s)
    }

    /// The seat signs whatever its log has.
    fn anyway(&self, i: usize, s: &AnchorSeal) -> AnchorVote {
        AnchorVote::Ed25519 { seat: i as u16, voter_pk: self.key(i), sig: self.keys[i].sign(&s.to_bytes()).to_bytes() }
    }

    fn key(&self, i: usize) -> [u8; 32] {
        self.keys[i].verifying_key().to_bytes()
    }

    /// Show L1 the seal with these votes.
    fn anchor(&self, seal: AnchorSeal, votes: &[AnchorVote]) -> Result<u64, String> {
        self.l1.execute_action(&L1Action::AnchorMicroBatch { seal, signers: votes.iter().map(signed).map(|(k, s)| (0, k, s)).collect() })
    }

    fn send(&self, ixs: Vec<Instruction>) -> Result<u64, String> {
        let all: Vec<_> = [ComputeBudgetInstruction::set_compute_unit_limit(1_400_000)].into_iter().chain(ixs).collect();
        let tx = Transaction::new_signed_with_payer(&all, Some(&self.payer.pubkey()), &[&self.payer], self.l1.rpc.latest_blockhash().unwrap());
        self.l1.rpc.submit(&tx.into()).map_err(|e| format!("{e:?}"))
    }

    fn pda(&self, seed: &[u8; 8], n: u64) -> Pubkey {
        Pubkey::find_program_address(&[seed, &self.m.vault_address().unwrap(), &n.to_le_bytes()], &self.program()).0
    }

    fn program(&self) -> Pubkey {
        Pubkey::new_from_array(self.m.program_id().unwrap())
    }

    /// Settle batch `h.seq`, which takes in the next entry of the queue and all of the log up to now.
    fn settle(&self, last: Option<&Header>, post: [u64; 4]) -> Header {
        let (s, vault) = (self.l1.observe_vault().unwrap(), self.m.vault_address().unwrap());
        let account = |k: Pubkey| self.l1.rpc.accounts(&[k]).unwrap()[0].clone().unwrap();
        let (n, to) = (5_000_000, [0x11 + s.seq as u8; 32]);
        let mut to50 = [0; 50];
        to50[..32].copy_from_slice(&to);
        self.l1.deposit(n, &to50, Some(to)).unwrap();
        let entry = self.pda(DEPOSIT_SEED, s.inbox);
        let took = Crossing { to: dg(&to), n, kind: VALUE, data: carried(&dg(&to), &ZERO) };
        let pre = self.l1.observe_vault().unwrap().state;
        let frame = RootPublicFrame {
            pre_root: dg(pre[..32].try_into().unwrap()),
            post_root: post,
            inputs_chain: told_inputs_chain(&[took]),
            exits_root: told_exits_chain(&[]),
            exits_total: 0,
            exits_count: 0,
            roster_or_qax_root: [0; 4],
        };
        let chain: [u8; 32] = account(Pubkey::new_from_array(vault)).data[v::V_INPUTS_CHAIN..v::V_INPUTS_CHAIN + 32].try_into().unwrap();
        let words = frame.to_decider_words(self.m.step_chain().unwrap().instance(), 1, ulog_evidence(&chain, s.log_seq));
        // The verdict, and an empty account for the vault's check of it.
        let (verdict, check) = ([0xD0 + s.seq as u8; 32], [0xC0 + s.seq as u8; 32]);
        let mut data = vec![0; S_WORK];
        data[..8].copy_from_slice(&CHECKED.to_le_bytes());
        data[S_NAME..S_NAME + 32].copy_from_slice(&DECIDER_KEY);
        data[S_OPENER..S_STATEMENT].copy_from_slice(self.payer.pubkey().as_ref());
        data[S_STATEMENT..S_STATEMENT + 8 * words.len()].copy_from_slice(&words.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>());
        self.l1.rpc.put(&verdict, &DECIDER, data).unwrap();
        self.l1.rpc.put(&check, &self.m.program_id().unwrap(), vec![0; 8 * CHECK_WORDS]).unwrap();
        let (verdict, check, at) = (Pubkey::new_from_array(verdict), Pubkey::new_from_array(check), Pubkey::new_from_array(vault));
        let ix = |accounts, data| Instruction { program_id: self.program(), accounts, data };
        let me = AccountMeta::new(self.payer.pubkey(), true);
        self.send(vec![
            ix(vec![me.clone(), ro(verdict), rw(check)], vec![TAKE, TAKE_DECIDER_MODE]),
            ix(vec![me.clone(), ro(at), rw(check)], [&[CHECK_FLOWS, FLOW_DEPOSIT][..], &took.to_bytes()].concat()),
            ix(vec![me.clone(), ro(at), rw(check)], [&[CHECK_SETTLE][..], &self.decider].concat()),
        ])
        .unwrap();
        let mut after = [0; 50];
        after[..32].copy_from_slice(&word_bytes(&post));
        let h = Header {
            instance: vault,
            epoch: 0,
            seq: s.seq,
            prev_state: pre.try_into().unwrap(),
            post_state: after,
            zoda: [0; 144],
            inbox: s.inbox + 1,
            inbox_chain: account(entry).data[D_CHAIN..D_CHAIN + 32].try_into().unwrap(),
            exits_root: (0..EXIT_DEPTH).fold([0; 32], |a, _| exit_node(&H, &a, &a)),
            exits_total: 0,
            tip: Tip { length: 0, slot: 0, counts: [0; 11] },
            trail: last.map_or([0; 32], |l| l.leaves(&H)),
        };
        let instructions = Pubkey::from_str_const("Sysvar1nstructions1111111111111111111111111");
        let accounts = vec![me, rw(at), rw(self.pda(BATCH_SEED, s.seq)), ro(entry), ro(self.pda(DEPOSIT_SEED, s.inbox + 1)), ro(instructions), ro(Pubkey::default()), ro(check)];
        self.send(vec![ix(accounts, [&[SETTLE][..], &h.to_bytes()].concat())]).unwrap();
        h
    }
}

fn signed(v: &AnchorVote) -> ([u8; 32], [u8; 64]) {
    let AnchorVote::Ed25519 { voter_pk, sig, .. } = v else { unreachable!() };
    (*voter_pk, *sig)
}

/// What peers send a watchtower of a seal.
fn told(seal: &AnchorSeal, votes: &[AnchorVote]) -> NodeIn {
    NodeIn::Net { from: PeerId::Producer(0), msg: WireMsg::anchor_signed(seal, &votes.iter().map(signed).collect::<Vec<_>>()) }
}

fn up(m: &NetworkManifest, config: &Path, dir: &Path, l1: &InMemoryLiteSvmL1) -> NodeCore {
    let mut n = NodeCore::open(&RoleConfig { wal_dir: dir.to_path_buf(), ..RoleConfig::load(config).unwrap() }, m).unwrap();
    n.handle(NodeIn::L1Observed(l1.observe_vault().unwrap())).unwrap();
    n
}

/// Whom the node has slashed for, and its alerts.
fn does(out: &[NodeEffect]) -> (Vec<&L1Action>, usize) {
    let acts = out.iter().filter_map(|e| if let NodeEffect::SubmitL1(a) = e { Some(a) } else { None }).collect();
    (acts, out.iter().filter(|e| matches!(e, NodeEffect::WsBroadcast(WsEvent::WatchtowerAlert { kind, .. }) if kind == "two_seals")).count())
}

fn nothing(out: &[NodeEffect]) -> bool {
    let (acts, alerts) = does(out);
    acts.is_empty() && alerts == 0
}

fn whom(acts: &[&L1Action]) -> Vec<[u8; 32]> {
    let mut all: Vec<_> = acts.iter().map(|a| if let L1Action::Slash { staker, .. } = a { *staker } else { panic!("{a:?}") }).collect();
    all.sort_unstable();
    all
}

#[test]
fn two_seats_seal_twice_and_the_five_others_go_on() {
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions { producers: STAKES.to_vec(), seats: 9, provers: 1, pool: false, max_seqs: 1, slot_len: 1, wind_slots: 1 << 25, relays: Some(0), ..KeygenOptions::new(dir.path().join("net")) };
    let made = generate_cluster_configs(&o).unwrap();
    let mut m = made.manifest.clone();
    let decider = decider_key(&H, &DECIDER, &DECIDER_KEY, &word_bytes(&m.step_chain().unwrap().instance()));
    m.execution = L1ExecutionKind::in_room(format!("open:{}", hex::encode(decider)));
    let l1 = bootstrap_l1(&m, LEAN, &made.keys_dir).unwrap();
    let of = |name: &str| Arc::new(load_solana_keypair(made.keys_dir.join(name)).unwrap());
    let finder = InMemoryLiteSvmL1::new(l1.rpc.clone(), &m, Some(of("finder.key")), None).unwrap();
    let keys: Vec<SigningKey> = (0..7).map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
    let logs = (0..7).map(|i| Wal::open(dir.path().join(format!("seat-{i}.wal"))).unwrap()).map(|(w, r)| (w, ReplayState::from_records(&r))).collect();
    let mut n = Net { payer: of("payer.key").insecure_clone(), m, l1, finder, keys, logs, decider };

    // Somebody stakes behind the second seat, and is counted there from the next epoch on.
    let behind = SigningKey::from_bytes(&[0x72; 32]);
    let who = behind.verifying_key().to_bytes();
    n.l1.rpc.give_dregg(&n.m, &who, BEHIND * BOND).unwrap();
    n.l1.airdrop(&who, 1_000_000_000).unwrap();
    let staker = InMemoryLiteSvmL1::new(n.l1.rpc.clone(), &n.m, None, Some(Arc::new(Keypair::new_from_array(behind.to_bytes())))).unwrap();
    staker.stake_behind(BEHIND * BOND, &vrf_secret(&behind).public().0, &n.key(GUILTY[0])).unwrap();
    n.l1.warp_slots(EPOCH_SLOTS).unwrap();

    let mut tower = up(&n.m, &made.watchtower, &dir.path().join("tower"), &n.l1);
    let mut client = up(&n.m, &made.light_client, &dir.path().join("client"), &n.l1);
    for node in [&tower, &client] {
        let r = node.anchor_roster();
        assert_eq!((r.active_stake(), r.seats[1].stake, r.others), (1_150 * BOND, 360 * BOND, 0));
    }

    // Entry 0: everybody seals one thing.
    let zero = n.seal(0, 1);
    let votes: Vec<_> = (0..7).map(|i| n.vote(i, &zero).unwrap()).collect();
    n.anchor(zero, &votes).unwrap();
    tower.handle(NodeIn::L1Observed(n.l1.observe_vault().unwrap())).unwrap();
    assert!(nothing(&tower.handle(told(&zero, &votes)).unwrap()));

    // Entry 1: the two seal one thing with the first seat, and another with the rest. Both have more than two thirds.
    let (a, b) = (n.seal(1, 0xA), n.seal(1, 0xB));
    let mut one = vec![n.vote(0, &a).unwrap()];
    let mut two: Vec<_> = (3..7).map(|i| n.vote(i, &b).unwrap()).collect();
    assert!(n.vote(0, &b).unwrap_err().contains("SignsOnce"));
    for i in GUILTY {
        one.push(n.anyway(i, &a));
        two.push(n.anyway(i, &b));
    }
    let before = tower.anchor_roster();
    for (seal, votes) in [(&a, &one), (&b, &two)] {
        WitnessSeal::assemble_ed25519(seal, &before, votes).unwrap().verify(seal, &before).unwrap();
    }
    // L1 takes the first that comes, and the other fails there.
    n.anchor(a, &one).unwrap();
    n.anchor(b, &two).unwrap_err();

    // Whoever makes up a second seal of a seat on the rules shows nothing.
    assert!(nothing(&tower.handle(told(&a, &one)).unwrap()));
    let (key, sig) = signed(&one[0]);
    let made_up = AnchorVote::Ed25519 { seat: 0, voter_pk: key, sig };
    assert!(nothing(&tower.handle(told(&b, &[made_up])).unwrap()));

    // The other seal comes from a peer, and the watchtower does the rest.
    let out = tower.handle(told(&b, &two)).unwrap();
    let (acts, alerts) = does(&out);
    let mut guilty = GUILTY.map(|i| n.key(i));
    guilty.sort_unstable();
    assert_eq!((whom(&acts), alerts), (guilty.to_vec(), 2));

    // One that no peer tells anything reads both on L1 and finds the same.
    let mut alone = up(&n.m, &made.watchtower, &dir.path().join("alone"), &n.l1);
    let shown = n.finder.seals_shown(1).unwrap();
    assert_eq!(shown.len(), 2, "the seal that L1 took, and the one it did not");
    let found: Vec<_> = shown.iter().flat_map(|(s, by)| alone.handle(NodeIn::Net { from: PeerId::Watchtower(0), msg: WireMsg::anchor_signed(s, by) }).unwrap()).collect();
    assert_eq!(whom(&does(&found).0), guilty);

    // L1 takes 210 and 140 of the seats and 150 of the staker behind.
    let was = n.l1.observe_vault().unwrap();
    for a in &acts {
        println!("slash and its shares: {} units", n.finder.execute_action(a).unwrap());
    }
    let now = n.l1.observe_vault().unwrap();
    assert_eq!((now.finder_dregg - was.finder_dregg, was.dregg_supply - now.dregg_supply), (50 * BOND, 450 * BOND), "a tenth to the finder, the rest burnt");
    assert_eq!((was.staked, now.staked), (1_150 * BOND, 650 * BOND));
    let paid = n.l1.staker(&who).unwrap().unwrap();
    assert_eq!((paid.bonded, paid.unbonding, paid.convicted), (0, 0, false));
    assert!(GUILTY.iter().all(|i| n.l1.staker(&n.key(*i)).unwrap().unwrap().convicted));
    assert!([0, 3, 4, 5, 6].iter().all(|i| n.l1.staker(&n.key(*i)).unwrap().unwrap().bonded == STAKES[*i] * BOND));
    // Said again it takes nothing more.
    for a in &acts {
        n.finder.execute_action(a).unwrap();
    }
    assert_eq!(n.l1.observe_vault().unwrap().staked, now.staked);

    // The nodes go by what is left from their next look on, in the same epoch.
    assert_eq!(now.tables.last().map(|t| (t.epoch, t.left)), was.tables.last().map(|t| (t.epoch, 650 * BOND)));
    for node in [&mut tower, &mut client] {
        node.handle(NodeIn::L1Observed(now.clone())).unwrap();
        let r = node.anchor_roster();
        assert_eq!((r.active_stake(), r.seats[1].stake, r.seats[2].stake, r.others), (650 * BOND, 0, 0, 0));
    }

    // Entry 2: 650 of 1,150 were no quorum, and they are one now. The two convicted add nothing.
    let next = n.seal(2, 3);
    let honest: Vec<_> = [0, 3, 4, 5, 6].iter().map(|i| n.vote(*i, &next).unwrap()).collect();
    let roster = client.anchor_roster();
    assert!(matches!(WitnessSeal::assemble_ed25519(&next, &before, &honest), Err(AnchorError::InsufficientStake { .. })));
    WitnessSeal::assemble_ed25519(&next, &roster, &honest).unwrap().verify(&next, &roster).unwrap();
    let bought: Vec<_> = honest[..1].iter().cloned().chain(GUILTY.map(|i| n.anyway(i, &next))).collect();
    assert!(WitnessSeal::assemble_ed25519(&next, &roster, &bought).is_err());
    n.anchor(next, &bought).unwrap_err();
    n.anchor(next, &honest).unwrap();
    let first = n.settle(None, [20, 21, 22, 23]);
    assert_eq!(n.l1.observe_vault().unwrap().seq, 1);

    // The epoch ends, and the next one's table has nobody in it who cannot sign: 520 of 650.
    n.l1.warp_slots(EPOCH_SLOTS).unwrap();
    let later = n.l1.observe_vault().unwrap();
    assert_eq!(later.tables.last().map(|t| t.left), Some(650 * BOND));
    client.handle(NodeIn::L1Observed(later)).unwrap();
    let last = n.seal(3, 4);
    let some: Vec<_> = [0, 3, 4].iter().map(|i| n.vote(*i, &last).unwrap()).collect();
    WitnessSeal::assemble_ed25519(&last, &client.anchor_roster(), &some).unwrap();
    n.anchor(last, &some).unwrap();
    n.settle(Some(&first), [30, 31, 32, 33]);
    let end = n.l1.observe_vault().unwrap();
    assert_eq!((end.seq, end.log_seq, end.frozen), (2, 4, false));
    assert!(n.l1.rpc.accounts(&[n.pda(ULOG_SEED, 3)]).unwrap()[0].is_some());
}
