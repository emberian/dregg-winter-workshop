// SPDX-License-Identifier: AGPL-3.0-or-later
//! Sealed entries of L1's queue, through the nodes of a network as `keygen` makes it, before Lean's vault in LiteSVM: the transitions of Lean `PanZk.Zkvm.ForcedWindowLife`.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;

use panzk_zkvm::solana_squared::evidence::VkDesc;
use panzk_zkvm::solana_squared::slot_encrypt::{L1WindowEpoch, SingleUseTicketColumn, l1_window_key_hash};
use panzk_zkvm::solana_squared::step::claims::{key_of, vk_of};
use panzk_zkvm::solana_squared::step::home_of;
use panzk_zkvm::solana_squared::Account;

use super::*;
use crate::book::{Env, PublicPart};
use crate::config::write_secret_0600;
use crate::forced_windows::{self, over, window_at};
use crate::wire::{MempoolAction, RpcRequest};

const PLAIN: [u64; 4] = [1, 0, 0, 0];

/// What makes an account of the key `n`, and where that is.
fn makes_account(n: u8) -> (Vec<u8>, [u64; 4]) {
    let owner = ed25519_dalek::SigningKey::from_bytes(&[n; 32]).verifying_key().to_bytes();
    let vk = vk_of(&VkDesc::Signer(owner));
    let action = MempoolAction::CreateAccount { vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(owner)) };
    (serde_json::to_vec(&action).unwrap(), home_of(&vk, None, &PLAIN, 0))
}

/// Four members, a sequencer and a prover. No circuit is named for real: nothing settles here but where a test says so.
fn begin(dir: &std::path::Path, max_seqs: u64) -> Bus {
    let mut made = cluster(dir, max_seqs);
    let p = made.manifest.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit) = ([1; 32], [2; 32]);
    assert_eq!(p.seal_window_log2, 0);
    assert!(p.epoch_key_hash != [0; 32] && made.manifest.forced_windows.is_some(), "every network names the keys that entries are sealed to");
    let l1 = bootstrap_l1_with_verifier(&made.manifest, crate::vault_program::LEAN, &made.keys_dir, Some(crate::vault_program::LEAN)).unwrap();
    on(made, l1)
}

fn on(made: GeneratedCluster, l1: InMemoryLiteSvmL1) -> Bus {
    let mut b = Bus { made, l1, nodes: BTreeMap::new(), queue: VecDeque::new(), now: 0, loses: None, lost: 0, sent: vec![], spans: vec![], certified: vec![], custody: vec![], submissions: vec![], lost_reply: None, drops: None };
    (0..4).map(PeerId::Committee).chain([PeerId::Sequencer, PeerId::Prover(0)]).for_each(|p| b.up(p));
    b
}

impl Bus {
    fn slot(&self) -> u64 {
        self.l1.head().unwrap().slot
    }

    /// The keys of `epoch`'s windows and the columns of `seats`, as a wallet has them from member 0.
    fn columns(&mut self, epoch: u64, window: u64, seats: &[usize]) -> (std::sync::Arc<L1WindowEpoch>, Vec<SingleUseTicketColumn>) {
        self.until(&format!("the columns of window {window}"), |b| {
            let c = &b.nodes[&PeerId::Committee(0)].common;
            c.env.windows.get(&epoch).is_some_and(|k| k.is_some()) && (0..4).all(|i| c.columns.has((epoch, window), i))
        });
        let c = &self.nodes[&PeerId::Committee(0)].common;
        (c.env.windows[&epoch].clone().unwrap(), c.columns.get((epoch, window)).filter(|k| seats.contains(&k.member)).cloned().collect())
    }

    /// Post an entry that is sealed to `seats` in the window of now.
    fn force(&mut self, seats: &[usize], what: &[u8]) -> u64 {
        let (epoch, window) = (self.l1.head().unwrap().epoch, window_at(self.slot()));
        let (keys, columns) = self.columns(epoch, window, seats);
        let (seq, at, _) = self.l1.seal_window_ticket(keys.keys(), &columns, [9; 32], 0, None, what, &[0x77; 32], None).unwrap();
        assert_eq!(at, window);
        seq
    }

    /// L1 goes on to the first slot after the window of now.
    fn over(&mut self) {
        let now = self.slot();
        self.l1.warp_slots(over(window_at(now)) - now).unwrap();
    }

    /// L1 goes on by a slot of the ledger, in which there is one batch at the most.
    fn next_slot(&mut self) {
        self.l1.warp_slots(self.made.manifest.slot_len).unwrap();
    }

    /// Whether every member has the state after a batch that took in the first `n` entries.
    fn took(&self, n: u64) -> bool {
        (0..4).filter_map(|i| self.nodes.get(&PeerId::Committee(i))).all(|m| m.common.newest().ledger.inbox >= n)
    }

    /// Batches, one a slot, until the first `n` entries are taken in.
    fn takes_in(&mut self, n: u64) {
        for _ in 0..12 {
            let end = self.now + 10_000;
            self.until("the next batch", |b| b.now >= end || b.took(n));
            if self.took(n) {
                return;
            }
            self.next_slot();
        }
        panic!("the first {n} entries are not taken in");
    }

    fn has(&self, account: &[u64; 4]) -> bool {
        self.nodes.values().filter(|n| matches!(n.of, Role::Committee(_))).all(|n| n.common.newest().ledger.get(account).is_some())
    }

    fn logged(&self, i: u32) -> BTreeMap<(u64, u64), Vec<u8>> {
        let Role::Committee(s) = &self.nodes[&PeerId::Committee(i)].of else { panic!("a member") };
        s.window_releases()
    }
}

/// Of the messages, those that carry members' keys of windows.
fn is_key(m: &WireMsg) -> bool {
    matches!(m, WireMsg::WindowKey { .. })
}

/// **A sealed entry is opened by the members and runs.** The ledger takes it in at once, and what comes behind it as well. Nobody gives a key before its window is over. Member 3 never gives one. Member 1
/// stops after its log has its key and before anybody else does, starts again and gives the same.
#[test]
fn a_sealed_entry_runs_while_a_member_starts_again_and_another_keeps_silent() {
    let dir = tempfile::tempdir().unwrap();
    let mut b = begin(dir.path(), 64);
    let (what, account) = makes_account(0xee);
    assert_eq!(b.force(&[0, 1, 2, 3], &what), 0);
    b.l1.enqueue(Kind::Deposit, [0x71; 32], 1_500_000, None, &[], None).unwrap();
    b.until("the entry and the one behind it are taken in", |b| b.took(2));
    let end = b.now + 3_000;
    b.until("some seconds in which nobody gives a key", |b| b.now >= end);
    assert!((0..4).all(|i| b.logged(i).is_empty()) && !b.has(&account));

    // What member 1 says of its key before it starts again is lost, and what member 3 says is always.
    let stopped = Rc::new(RefCell::new(false));
    let again = stopped.clone();
    b.drops = Some(Box::new(move |from, _, msg| {
        let lost = is_key(&msg) && (from == PeerId::Committee(3) || from == PeerId::Committee(1) && !*again.borrow());
        (!lost).then_some(msg)
    }));
    b.over();
    b.until("member 1's log has its key", |b| b.logged(1).len() == 1);
    let end = b.now + 5_000;
    b.until("some seconds with two keys", |b| b.now >= end);
    assert!(!b.has(&account), "two keys open nothing");
    let key = b.logged(1);
    b.nodes.remove(&PeerId::Committee(1));
    *stopped.borrow_mut() = true;
    b.up(PeerId::Committee(1));
    b.until("the message ran", |b| b.has(&account));
    assert_eq!(b.logged(1), key);
    assert!(b.nodes[&PeerId::Sequencer].common.newest().sealed.is_empty());
}

/// **Nothing that a stranger posts stops the queue**: bytes of a sealed entry's length, one that names another window than it is posted in, and one that leaves out a member that answers and names one that
/// does not. Each is taken in with the honest entry behind it, which runs. That one waits for its time to be over.
#[test]
fn a_stranger_stops_the_queue_with_nothing() {
    let dir = tempfile::tempdir().unwrap();
    let mut b = begin(dir.path(), 64);
    let left_out = makes_account(0x11);
    b.force(&[0, 1, 3], &left_out.0);
    let good = b.l1.inbox_record(0).unwrap().payload;
    let post = |b: &Bus, bytes: &[u8]| b.l1.enqueue(Kind::EpochEnvelope, [9; 32], 0, None, bytes, None).unwrap();
    // Two of a window that is not this one: another, and one that no key is for.
    for window in [window_at(b.slot()) + 1, 1 << 40] {
        let mut other = good.clone();
        other[..8].copy_from_slice(&window.to_le_bytes());
        post(&b, &other);
    }
    // One that only the keys show to hold nothing, and one of no shape at all.
    let mut junk = good.clone();
    junk[16..].iter_mut().enumerate().for_each(|(i, x)| *x = (i * 31 + 7) as u8);
    post(&b, &junk);
    post(&b, &[0xff; 2_000]);
    let (what, account) = makes_account(0xee);
    assert_eq!(b.force(&[0, 1, 2, 3], &what), 5);
    // Member 3 keeps silent, as whoever sealed the first entry knows.
    b.drops = Some(Box::new(|from, _, msg| (!(from == PeerId::Committee(3) && is_key(&msg))).then_some(msg)));
    b.until("all six entries are taken in", |b| b.took(6));
    let shut = |b: &Bus| b.nodes[&PeerId::Committee(0)].common.newest().sealed.keys().copied().collect::<Vec<_>>();
    assert_eq!(shut(&b), [0, 3, 5]);
    b.over();
    b.until("the honest entry runs", |b| b.has(&account));
    // What the keys show to hold nothing is gone. The one that is sealed to a silent member waits.
    b.until("the junk is gone", |b| shut(b) == [0]);
    assert!(!b.has(&left_out.1));
}

/// **A message that is longer than an entry holds runs when all its pieces are there**, whatever is between them in the queue and in whatever order they are, also where one batch opens a part of it and
/// another the rest: so nobody who makes batches spoils one. Of a message of which a piece is missing the others wait and stop nothing.
#[test]
fn a_message_of_several_entries_runs_when_it_is_whole() {
    let dir = tempfile::tempdir().unwrap();
    let mut b = begin(dir.path(), 64);
    let long = |n: u8| {
        let (mut what, account) = makes_account(n);
        what.resize(4_000, b' ');
        (forced_windows::cut(&what, &[1_600, 1_600, 800]), account)
    };
    let ((good, account), (less, never)) = (long(0xee), long(0x11));
    for what in [&good[2], &less[0], &good[0], &less[2], &good[1]] {
        b.force(&[0, 1, 2, 3], what);
    }
    let (alone, beside) = makes_account(0x33);
    b.force(&[0, 1, 2, 3], &alone);
    // The sequencer has no keys at first, so that what the members could open can be looked at.
    b.drops = Some(Box::new(|_, to, msg| (!(to == PeerId::Sequencer && is_key(&msg))).then_some(msg)));
    b.until("all six are taken in", |b| b.took(6));
    b.over();
    let opens = |b: &Bus| {
        let c = &b.nodes[&PeerId::Committee(0)].common;
        c.openings(c.newest(), usize::MAX)
    };
    b.until("a member can open them all", |b| opens(b).iter().map(|w| w.entries.len()).sum::<usize>() == 6);
    let windows = opens(&b);
    let c = &b.nodes[&PeerId::Committee(0)].common;
    let state = c.newest();
    let all = c.env.opened_by(&state.sealed, &windows).unwrap();
    assert_eq!((all.messages.len(), all.gone, all.pieces.keys().copied().collect::<Vec<_>>()), (2, BTreeSet::from([0, 2, 4, 5]), vec![1, 3]));
    // First a part of it, and then the rest, by the state that has the part.
    let (mut part, mut rest) = (windows.clone(), windows.clone());
    part[0].entries.truncate(3);
    rest[0].entries.drain(..3);
    let first = c.env.opened_by(&state.sealed, &part).unwrap();
    assert!(first.messages.is_empty() && first.gone.is_empty() && first.pieces.len() == 3);
    let mut then = state.sealed.clone();
    first.pieces.iter().for_each(|(n, p)| then.get_mut(n).unwrap().piece = Some(p.clone()));
    assert_eq!(c.env.opened_by(&then, &rest).unwrap().messages, all.messages);

    // A member votes for no batch with anything of its maker's choice that leaves one shut, also while it cannot open it itself. L1's entries go on for a while.
    let c = &mut b.nodes.get_mut(&PeerId::Committee(0)).unwrap().common;
    let (state, bare, now) = (&c.newest_snapshot().clone(), PublicPart::default(), c.now_ms);
    let chosen = PublicPart { items: vec![serde_json::from_slice::<MempoolAction>(&alone).unwrap().into()], ..bare.clone() };
    assert_eq!((c.leaves_out(state, &bare, now), c.leaves_out(state, &chosen, now)), (None, Some(0)));
    assert_eq!(c.leaves_out(state, &bare, now + 60_000), Some(0));
    assert_eq!(c.leaves_out(state, &PublicPart { windows, ..chosen }, now), None);
    b.drops = None;
    b.until("the message ran", |b| b.has(&account) && b.has(&beside));
    assert!(!b.has(&never));
    assert_eq!(b.nodes[&PeerId::Committee(0)].common.newest().sealed.keys().copied().collect::<Vec<_>>(), [1, 3]);
}

/// **Junk in more windows than one message tells of holds up nobody.** A stranger seals to a member that is silent and leaves out one that answers, in window after window: nobody opens those. The entry behind
/// them all runs in a few batches.
#[test]
fn entries_that_nobody_can_open_hold_up_no_later_window() {
    let dir = tempfile::tempdir().unwrap();
    let mut b = begin(dir.path(), 64);
    b.drops = Some(Box::new(|from, _, msg| (!(from == PeerId::Committee(3) && is_key(&msg))).then_some(msg)));
    for n in 0..18 {
        b.force(&[0, 1, 3], &makes_account(n + 1).0);
        b.over();
    }
    let (what, account) = makes_account(0xee);
    b.force(&[0, 1, 2, 3], &what);
    b.takes_in(19);
    b.over();
    let end = b.now + 60_000;
    b.until("the honest entry runs", |b| b.has(&account) || b.now > end);
    assert!(b.has(&account), "within a minute");
    assert_eq!(b.nodes[&PeerId::Committee(0)].common.newest().sealed.len(), 18);
}

/// **More messages than one batch has room for all run**, in several batches, and whoever makes those again from their scripts has the same state: here the sequencer, which starts again between them.
#[test]
fn messages_that_find_no_room_run_in_the_next_batches() {
    let dir = tempfile::tempdir().unwrap();
    let mut b = begin(dir.path(), 64);
    let all: Vec<_> = (1..=40).map(makes_account).collect();
    // A stranger's text that says what the ledger says of a full batch is no message, and fills none.
    b.force(&[0, 1, 2, 3], format!("{{\"kind\":\"{}\"}}", crate::book::NO_ROOM).as_bytes());
    for (what, _) in &all {
        b.force(&[0, 1, 2, 3], what);
    }
    b.takes_in(41);
    b.over();
    let mut parts = 0;
    for _ in 0..12 {
        let left = |b: &Bus| b.nodes[&PeerId::Committee(0)].common.newest().sealed.len();
        let (end, had) = (b.now + 15_000, left(&b));
        b.until("the next of them", |b| b.now >= end || left(b) < had);
        if left(&b) < had && left(&b) > 0 {
            parts += 1;
            if parts == 1 {
                b.nodes.remove(&PeerId::Sequencer);
                b.up(PeerId::Sequencer);
            }
        }
        if left(&b) == 0 {
            break;
        }
        b.next_slot();
    }
    b.until("all have run", |b| all.iter().all(|a| b.has(&a.1)));
    assert!(parts > 0, "one batch has room for all of them, so this shows nothing");
}

/// **A batch comes also where nobody's key may still come.** Member 3 is silent and an entry waits for its key, so all the others have to vote, and two of them see Solana later than the sequencer does. What
/// is of the sequencer's choice waits for the pause and no longer.
#[test]
fn a_pause_runs_out_for_members_that_saw_it_later() {
    let dir = tempfile::tempdir().unwrap();
    let mut b = begin(dir.path(), 64);
    b.force(&[0, 1, 3], &makes_account(0x11).0);
    b.drops = Some(Box::new(|from, _, msg| (from != PeerId::Committee(3)).then_some(msg)));
    b.until("the entry is taken in", |b| (0..3).all(|i| b.nodes[&PeerId::Committee(i)].common.newest().ledger.inbox == 1));
    b.over();
    let what = makes_account(0x22);
    let action: MempoolAction = serde_json::from_slice(&what.0).unwrap();
    b.queue.push_back((PeerId::Sequencer, NodeIn::ClientRpc { req_id: 1, req: RpcRequest::SubmitAction { action } }));
    let runs = |b: &Bus| (0..3).all(|i| b.nodes[&PeerId::Committee(i)].common.newest().ledger.get(&what.1).is_some());
    // The members look at Solana up to a second later.
    let seen = b.l1.observe_vault().unwrap();
    b.queue.push_back((PeerId::Sequencer, NodeIn::L1Observed(seen)));
    b.until("the action is in a batch", runs);
}

/// **The control: without the members' keys an entry does not open**, whatever else goes on, and it opens when they come. So a vault is given the hash of keys only by nodes that give them.
#[test]
fn without_the_members_keys_an_entry_stays_shut() {
    let dir = tempfile::tempdir().unwrap();
    let mut b = begin(dir.path(), 64);
    let (what, account) = makes_account(0xee);
    b.force(&[0, 1, 2, 3], &what);
    b.drops = Some(Box::new(|_, _, msg| (!is_key(&msg)).then_some(msg)));
    b.until("the entry is taken in", |b| b.took(1));
    b.over();
    let end = b.now + 50_000;
    b.until("most of a minute", |b| b.now >= end);
    b.l1.enqueue(Kind::Deposit, [0x71; 32], 1_500_000, None, &[], None).unwrap();
    b.until("the queue goes on", |b| b.took(2));
    assert!((0..4).all(|i| b.logged(i).len() == 1) && !b.has(&account));
    b.drops = None;
    b.next_slot();
    b.until("the entry runs", |b| b.has(&account));
}

/// **Whoever makes batches cannot leave an entry shut that the members could open**: they vote for no batch without it. Here the sequencer has not got their keys, and its batch waits. When it has them it
/// makes another batch in the place of that one.
#[test]
fn a_batch_that_leaves_out_an_entry_gets_no_votes() {
    let dir = tempfile::tempdir().unwrap();
    let mut b = begin(dir.path(), 64);
    let (what, account) = makes_account(0xee);
    b.force(&[0, 1, 2, 3], &what);
    b.drops = Some(Box::new(|_, to, msg| (!(to == PeerId::Sequencer && is_key(&msg))).then_some(msg)));
    b.until("the entry is taken in", |b| b.took(1));
    b.over();
    let end = b.now + 50_000;
    b.until("the members could open it for long enough", |b| b.now >= end);
    // Each refusal sends the omitted entry back to its maker. Count the four answers
    // and observe the votes on the wire, so a sequencer that never asks cannot pass.
    let refused = Rc::new(RefCell::new(BTreeSet::new()));
    let seen = refused.clone();
    b.drops = Some(Box::new(move |from, to, msg| {
        if let WireMsg::ProposeBlind { public_hex: Some(bytes), .. } = &msg {
            let p = PublicPart::from_bytes(bytes.as_slice()).unwrap();
            assert_eq!((p.inbox, p.deposits.len(), p.windows.len()), (1, 1, 0));
        }
        if to == PeerId::Sequencer {
            match &msg {
                WireMsg::WindowKey { .. } => return None,
                WireMsg::SealedEntry { index: 0, .. } => {
                    seen.borrow_mut().insert(from);
                }
                WireMsg::CastVote { .. } => panic!("{from:?} voted for the omission"),
                _ => {}
            }
        }
        Some(msg)
    }));
    b.l1.enqueue(Kind::Deposit, [0x71; 32], 1_500_000, None, &[], None).unwrap();
    let end = b.now + 20_000;
    b.until("the sequencer asks for votes in vain", |b| b.now >= end);
    assert_eq!(*refused.borrow(), (0..4).map(PeerId::Committee).collect());
    assert!(!b.took(2) && !b.has(&account));
    assert_eq!(b.certified, [0]);
    b.drops = None;
    b.until("the entry runs, and the deposit is taken in", |b| b.took(2) && b.has(&account) && b.certified.contains(&1));
    let state = b.nodes[&PeerId::Sequencer].common.newest();
    assert!(state.sealed.is_empty());
    assert!(matches!(state.ledger.get(&key_of(&[0x71; 32])), Some(Account::Svm { lamports: 1_500_000, .. })));
}

/// The first entry never gets enough keys. The maker gets them for the next two only after it
/// has replayed the refused proposal from disk and spent several more timeouts retrying it.
#[test]
fn a_restarted_sequencer_keeps_a_round_for_the_entries_it_can_open() {
    let dir = tempfile::tempdir().unwrap();
    let mut b = begin(dir.path(), 64);
    let (lost, never) = makes_account(0x11);
    let (what, account) = makes_account(0xee);
    let (more, second) = makes_account(0x22);
    b.force(&[0, 1, 3], &lost);
    b.force(&[0, 1, 2, 3], &what);
    b.force(&[0, 1, 2], &more);
    let silent = PeerId::Committee(3);
    let maker = PeerId::Sequencer;
    b.drops = Some(Box::new(move |from, to, msg| (!is_key(&msg) || from != silent && to != maker).then_some(msg)));
    b.until("all three entries are taken in", |b| b.took(3));
    b.over();
    let end = b.now + 50_000;
    b.until("the members insist on opening the two readable entries", |b| b.now >= end);
    b.l1.enqueue(Kind::Deposit, [0x71; 32], 1_500_000, None, &[], None).unwrap();
    let end = b.now + 10_000;
    b.until("a refused plain batch", |b| b.now >= end);
    let round = b.nodes[&maker].status()["sealed_round"]["round"].clone();
    assert_eq!(round, b.made.manifest.max_rounds - 2);
    b.nodes.remove(&maker);
    b.up(maker);
    let end = b.now + 10_000;
    b.until("the same batch after restart", |b| b.now >= end);
    assert_eq!(b.nodes[&maker].status()["sealed_round"]["round"], round);
    assert!(!b.took(4) && !b.has(&account) && !b.has(&second));
    b.drops = Some(Box::new(move |from, _, msg| (from != silent || !is_key(&msg)).then_some(msg)));
    b.until("both readable entries run beside the deposit", |b| b.took(4) && b.has(&account) && b.has(&second) && b.certified.contains(&1));
    assert!(!b.has(&never));
    assert_eq!(b.nodes[&maker].common.newest().sealed.keys().copied().collect::<Vec<_>>(), [0]);
}

/// **Keys that come to a member and not to the sequencer cost a round or two, and not the ledger.** The members refuse what somebody handed in, because of an entry that they could open. The sequencer then
/// makes a batch of L1's entries alone, and they take that. When it has the keys, all runs.
#[test]
fn a_sequencer_that_lacks_a_key_goes_on_with_l1s_entries() {
    let dir = tempfile::tempdir().unwrap();
    let mut b = begin(dir.path(), 64);
    let (what, account) = makes_account(0xee);
    b.force(&[0, 1, 2, 3], &what);
    b.until("the entry is taken in", |b| b.took(1));
    b.drops = Some(Box::new(|_, to, msg| (!(to == PeerId::Sequencer && is_key(&msg))).then_some(msg)));
    b.over();
    b.until("the members have their keys", |b| (0..4).all(|i| b.logged(i).len() == 1));
    b.l1.enqueue(Kind::Deposit, [0x71; 32], 1_500_000, None, &[], None).unwrap();
    let other = makes_account(0x22);
    let action: MempoolAction = serde_json::from_slice(&other.0).unwrap();
    b.queue.push_back((PeerId::Sequencer, NodeIn::ClientRpc { req_id: 1, req: RpcRequest::SubmitAction { action } }));
    b.until("the deposit is taken in", |b| b.took(2));
    assert!(!b.has(&other.1) && !b.has(&account));
    b.drops = None;
    b.next_slot();
    b.until("the entry and the action run", |b| b.has(&account) && b.has(&other.1));
}

/// **Whoever refuses a batch for an entry sends its maker what opens it.** The members' own telling does not reach the sequencer here, and what comes with a refusal does: the batch after it opens the entry
/// and has the action.
#[test]
fn a_refusal_brings_the_maker_what_opens_the_entry() {
    let dir = tempfile::tempdir().unwrap();
    let mut b = begin(dir.path(), 64);
    let (what, account) = makes_account(0xee);
    b.force(&[0, 1, 2, 3], &what);
    b.until("the entry is taken in", |b| b.took(1));
    // A key counts as told in turn unless the entry's bytes come right after it from the same member.
    let refused = Rc::new(RefCell::new(BTreeSet::new()));
    let told = refused.clone();
    b.drops = Some(Box::new(move |from, to, msg| {
        if to != PeerId::Sequencer {
            return Some(msg);
        }
        if matches!(msg, WireMsg::SealedEntry { .. }) {
            told.borrow_mut().insert(from);
        }
        (!is_key(&msg) || told.borrow().contains(&from)).then_some(msg)
    }));
    b.over();
    b.until("the members have their keys", |b| (0..4).all(|i| b.logged(i).len() == 1));
    let other = makes_account(0x22);
    let action: MempoolAction = serde_json::from_slice(&other.0).unwrap();
    b.queue.push_back((PeerId::Sequencer, NodeIn::ClientRpc { req_id: 1, req: RpcRequest::SubmitAction { action } }));
    b.until("the entry and the action run", |b| b.has(&account) && b.has(&other.1));
    assert!(!refused.borrow().is_empty());
}

/// The sequencer stops while the members open an entry. It has the state from its log and the members' keys from them, and the network goes on. Then all of them stop at once.
#[test]
fn an_entry_is_opened_after_everybody_started_again() {
    let dir = tempfile::tempdir().unwrap();
    let mut b = begin(dir.path(), 64);
    let (what, account) = makes_account(0xee);
    b.force(&[0, 1, 2, 3], &what);
    b.drops = Some(Box::new(|_, _, msg| (!is_key(&msg)).then_some(msg)));
    b.until("the entry is taken in", |b| b.took(1));
    b.over();
    b.until("the members' logs have their keys", |b| (0..4).all(|i| b.logged(i).len() == 1));
    let keys = b.logged(2);
    for p in (0..4).map(PeerId::Committee).chain([PeerId::Sequencer]) {
        b.nodes.remove(&p);
    }
    b.drops = None;
    for p in (0..4).map(PeerId::Committee).chain([PeerId::Sequencer]) {
        b.up(p);
    }
    b.until("the entry runs", |b| b.has(&account));
    assert_eq!(b.logged(2), keys);
}

/// **The vault goes over to the next epoch's keys, and entries of both epochs are opened.** The members register their keys in the first batches of the epoch, the batch that closes it hands the vault to
/// them, and an entry that was sealed before that and one that was sealed after it both run.
#[test]
fn entries_on_both_sides_of_a_hand_over_run() {
    let dir = tempfile::tempdir().unwrap();
    let mut made = cluster(dir.path(), 3);
    let inst = made.manifest.clone().name_ledger().unwrap().instance();
    // The verifier's circuit names the hand-over, so what the members will register is made before.
    let committee = {
        let file = |c| RoleConfig::load(c).unwrap().step_key_file.unwrap();
        Quorum::each(made.committee.iter().map(|c| SeatKeys::open(&file(c), &inst).unwrap().vk(1)).collect(), 3).unwrap().root()
    };
    let env = Env::new(&made.manifest, None, &dir.path().join("reads")).unwrap();
    let roster = crate::book::DeskState::genesis(&env, &made.manifest).unwrap().seats.roster(&env, 1);
    let first_slab = forced_windows::slab_at(crate::l1::first_slot()).unwrap();
    let roots = (0..4u32).map(|i| {
        let (secret, node) = ([0x90 + i as u8; 32], RoleConfig::load(&made.committee[i as usize]).unwrap().wal_dir);
        write_secret_0600(forced_windows::secret_file(&node, 1), &secret).unwrap();
        (i, forced_windows::tree(&roster, i, &secret, first_slab).unwrap().root())
    }).collect();
    let next = forced_windows::keys(&roster, &[], first_slab, &roots).unwrap();
    let rotation = Rotation { committee, epoch_key_hash: l1_window_key_hash(&next) };
    let mut circuit = handover_circuit(rotation.commitment());
    // The batches take in L1's entries up to 1, 2 and 3, and the last hands over.
    let [a, b, c] = [1, 3, 2].map(|i| Ext3([i, 0, 0]));
    circuit.0[2][4 * (2 * 30 + 1) + 1] = a + c;
    circuit.0[2][1] = (a + b) * (b + c);
    circuit.0[3][1] = a * c;
    let p = made.manifest.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit) = (circuit.key_id(|b| Sha256::digest(b).into()), [0x63; 32]);
    let verifier = crate::vault_program::decider_of(None).unwrap().expect("emit solift/decider");
    let l1 = bootstrap_l1_with_verifier(&made.manifest, crate::vault_program::LEAN, &made.keys_dir, Some(&verifier)).unwrap();
    let mut b = on(made, l1);
    let settle = |b: &mut Bus, seq: u64| {
        b.until(&format!("the committee's word for batch {seq}"), |b| b.approval(seq).is_some());
        let (statement, ..) = b.approval(seq).unwrap();
        if seq == 2 {
            let c = &b.nodes[&PeerId::Sequencer].common;
            assert_eq!(c.newest().seats.window_keys(&c.env, 1).as_ref(), Some(&next), "the members' next keys");
        }
        let frame = Frame { batch: seq, statement, rotation: (seq == 2).then_some(rotation) };
        let mut witness = [Ext3::ZERO; 32];
        witness[0] = if seq == 2 { Ext3::ONE } else { Ext3::ZERO };
        assert_eq!(frame.statement.consumed_to, [1, 2, 3][seq as usize], "batch {seq} takes in as many entries as the circuit is for");
        let proof = b.l1.prove_decider_settlement(&frame, &circuit, &witness).unwrap();
        let at = b.l1.verify_external(&proof, VERIFIED_RECEIPT_V3_MIN_LEN, false).unwrap();
        b.l1.settle_receipt(at, &frame).unwrap();
    };
    // What a batch takes in is there before the slot that it is made in, and so are the members' words of their next keys.
    let deposit = |b: &Bus| b.l1.enqueue(Kind::Deposit, [0x71; 32], 1_500_000, None, &[], None).unwrap();
    deposit(&b);
    settle(&mut b, 0);
    deposit(&b);
    b.until("the members' next windows are on their way", |b| {
        let c = &b.nodes[&PeerId::Sequencer].common;
        c.newest().seats.windows_of(1).next_back().is_some_and(|w| w.1.len() + c.told_windows.len() >= 4)
    });
    b.next_slot();
    settle(&mut b, 1);
    // The epoch's last batch takes in the entry, whose window is not over.
    let (old, new) = (makes_account(0xa0), makes_account(0xa1));
    b.force(&[0, 1, 2, 3], &old.0);
    b.next_slot();
    settle(&mut b, 2);
    assert!(!b.has(&old.1));
    b.over();
    let head = b.l1.head().unwrap();
    assert_eq!((head.batch, head.epoch, head.epoch_key_hash), (3, 1, rotation.epoch_key_hash));
    b.until("the entry of the first epoch", |b| b.has(&old.1));
    b.force(&[0, 1, 2, 3], &new.0);
    b.over();
    // The members say their keys of the epoch after in the batches before.
    for _ in 0..8 {
        let end = b.now + 15_000;
        b.until("the next batch", |b| b.now >= end || b.has(&new.1));
        b.next_slot();
    }
    assert!(b.has(&new.1), "the entry of the second epoch");
    let shares = b.made.manifest.vault_shares();
    assert_eq!(shares.epoch_of(b.nodes[&PeerId::Sequencer].common.newest().seq - 1), 1);
}

/// The members return the bytes of every omission they can read. The maker gets the
/// keys of the two windows ten seconds apart. In the control nobody can open the second
/// window, but an old reply for its bytes arrives on every tick.
#[test]
fn a_second_window_can_catch_up_but_repeated_bytes_cannot_keep_the_batch_waiting() {
    for second in [true, false] {
        let dir = tempfile::tempdir().unwrap();
        let mut b = begin(dir.path(), 64);
        let maker = PeerId::Sequencer;
        let (x, first_account) = makes_account(0x11);
        let (y, next_account) = makes_account(0x22);
        let first = window_at(b.slot());
        let delivered = Rc::new(RefCell::new(BTreeSet::new()));
        let allowed = delivered.clone();
        b.drops = Some(Box::new(move |_, to, m| {
            if let WireMsg::WindowKey { window, .. } = &m
                && (!second && *window != first || to == maker && !allowed.borrow().contains(window))
            {
                return None;
            }
            Some(m)
        }));
        assert_eq!(b.force(&[0, 1, 2, 3], &x), 0);
        b.over();
        let next = window_at(b.slot());
        assert_ne!(first, next);
        assert_eq!(b.force(&[0, 1, 2, 3], &y), 1);
        b.takes_in(2);
        b.over();
        let end = b.now + 50_000;
        b.until("the members insist on the entries they can read", |b| b.now >= end);
        let sender = PeerId::Committee(0);
        for i in 0..4 {
            let c = &b.nodes[&PeerId::Committee(i)].common;
            assert_eq!(c.openings(c.newest(), 64).len(), if second { 2 } else { 1 });
        }
        let NodeEffect::Send { msg, .. } = b.nodes[&sender].common.show_sealed(maker, 1).pop().unwrap() else { panic!("entry") };
        b.l1.enqueue(Kind::Deposit, [0x71; 32], 1_500_000, None, &[], None).unwrap();
        let end = b.now + 20_000;
        b.until("a refused plain proposal", |b| b.now >= end);
        assert_eq!(b.nodes[&maker].status()["sealed_round"]["round"], b.made.manifest.max_rounds - 2);
        assert_eq!(b.certified, [0]);
        delivered.borrow_mut().insert(first);
        let start = b.now;
        let ran = |b: &Bus| b.took(3) && b.has(&first_account) && b.has(&next_account) == second && b.certified.contains(&1);
        while !ran(&b) && b.now < start + 70_000 {
            if !second {
                b.queue.push_back((maker, NodeIn::Net { from: sender, msg: msg.clone() }));
            } else if b.now == start + 10_000 {
                let n = &b.nodes[&maker];
                assert_eq!(n.common.openings(n.common.newest(), 64).len(), 1);
                assert_eq!(n.status()["sealed_round"]["round"], b.made.manifest.max_rounds - 2);
                assert_eq!(b.certified, [0]);
                delivered.borrow_mut().insert(next);
            }
            let tick = b.now + 100;
            b.until("another tick", |b| b.now >= tick);
        }
        assert!(ran(&b), "second window readable = {second}");
        let state = b.nodes[&maker].common.newest();
        assert_eq!(state.ledger.get(&next_account).is_some(), second);
        assert_eq!(state.sealed.keys().copied().collect::<Vec<_>>(), if second { vec![] } else { vec![1] });
        assert!(matches!(state.ledger.get(&key_of(&[0x71; 32])), Some(Account::Svm { lamports: 1_500_000, .. })));
    }
}
