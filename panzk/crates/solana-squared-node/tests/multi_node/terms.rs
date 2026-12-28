// SPDX-License-Identifier: AGPL-3.0-or-later
//! A committee hands its vault over to the next, in a network of processes: nobody asks it to, and nobody waits for a member that is away.

use solana_squared_node::terms::secret_file;

use super::*;

/// Epochs of three batches and then of four. One member is gone for the first hand-over and comes back late, another is gone for the second, and the sequencer is started again between two epochs. Every
/// batch settles under the committee of its number; a wallet that has the first committee's entry alone follows; and no member has a secret of an epoch that is over.
#[test]
fn committees_change_hands_and_wallets_follow() {
    let n = Net::with(|o| (o.pool, o.first_epoch, o.max_seqs, o.ticket_bits) = (false, Some(3), 4, 0));
    let alice = user(60);
    // Directory setup occupies batch zero. Keep the three-batch first
    // epoch: the full committee opens the account in batch one and the
    // first deposit must close the epoch with one member already away.
    assert!(n.m().directory_toprf_key_commit_hex.is_some());
    assert_eq!(n.still().0, 1);
    n.open_account(&alice);
    assert_eq!(n.still().0, 2);
    let opened = n.served(1, 1);
    assert_eq!((opened.header.seq, opened.header.epoch), (1, 0));
    assert_eq!(n.shown(&account_of(&alice)).lamports, 0);
    let (to, mut paid) = (address_of(&account_of(&alice)), 0);
    let mut settle = |what: &str| {
        let seq = n.still().0;
        n.deposit(&to, 1_000_000);
        paid += 1_000_000;
        let held = n.see().roster.to_handoff().unwrap();
        println!("  batch {seq} settled in epoch {}: {what}", held.epoch);
        let s = n.served(1, seq);
        assert_eq!((s.header.seq, s.header.epoch), (seq, n.m().shares().epoch_of(seq)));
        assert_eq!(n.shown(&account_of(&alice)).lamports, paid);
        seq
    };
    n.of.kill("committee-3").unwrap();
    assert_eq!(settle("the last of the first epoch, without a member"), 2);
    until("the first hand-over", || (n.see().roster.to_handoff().unwrap().epoch == 1).then_some(()));
    assert_eq!(settle("a quorum's new keys"), 3);

    // It is back, late for this epoch, and the next hand-over needs it.
    n.of.start("committee-3").unwrap();
    n.of.kill("sequencer").unwrap();
    n.of.start("sequencer").unwrap();
    assert_eq!(settle("a member that was away, and a sequencer that began again"), 4);
    let status = || n.node_status(3);
    until("the late member to have its keys", || {
        let s = status()?;
        (s["epoch"] == 1 && s["keys_of_epochs"].as_array()?.iter().any(|e| *e == 1)).then_some(())
    });
    n.of.kill("committee-0").unwrap();
    assert_eq!([settle("the late member's votes"), settle("the last of the second epoch")], [5, 6]);
    until("the second hand-over", || (n.see().roster.to_handoff().unwrap().epoch == 2).then_some(()));
    assert_eq!(settle("the third epoch"), 7);
    n.of.start("committee-0").unwrap();
    assert_eq!(settle("everybody"), 8);
    assert_eq!(settle("four members after both hand-overs"), 9);
    assert_eq!(paid, 8_000_000);

    let held = n.see().roster.to_handoff().unwrap();
    assert!(n.m().is_with(&held) && held.prev_closing_batch != [0; 32]);
    // The explorer checks each batch by the hand-overs up to that batch's committee.
    for (seq, epoch) in [(2, 0), (3, 1), (8, 2)] {
        let b = ask("GET", &format!("{}/light/batch/{seq}", n.m().light_client_url.trim_end_matches('/')), None).unwrap();
        let walk = hex::decode(b["handoffs_hex"].as_str().unwrap()).unwrap();
        assert_eq!((u64::from(walk[0]), walk.len() > 1), (epoch, epoch > 0), "batch {seq}");
    }
    let member = |i: u32| n.of.dir.join(format!("wal/committee-{i}"));
    for i in 0..4 {
        let gone = || !n.of.dir.join(format!("keys/committee-{i}.master.key")).exists() && !secret_file(&member(i), 1).exists();
        until("a member to lose the secrets of the epochs that are over, also one that was away then", || gone().then_some(()));
        assert!(secret_file(&member(i), 2).exists());
    }
}

impl Net {
    fn node_status(&self, member: usize) -> Option<Value> {
        ask("GET", &format!("{}/status", self.m().members[member].endpoint.trim_end_matches('/')), None).ok()
    }
}
