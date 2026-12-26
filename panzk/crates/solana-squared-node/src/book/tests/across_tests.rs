// SPDX-License-Identifier: AGPL-3.0-or-later
//! Steps across instances as a node takes them: by its action, in a batch that a member makes again.

use panzk_zkvm::solana_squared::atomic::book as records;
use panzk_zkvm::solana_squared::atomic::{BookLeg, LaneKey, LaneLeg, LaneState, Move};
use panzk_zkvm::solana_squared::step::home_of;

use super::*;
use crate::wire::{AcrossLeg, AcrossProof};

const PLAIN: Root = [1, 0, 0, 0];

fn two(dir: &Path) -> Two {
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool: false, ..KeygenOptions::new(dir.join("net")) }).unwrap();
    let env = |n: u8| Env { stakers: true, ..Env::new(&made.manifest, None, &dir.join(n.to_string())).unwrap() };
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &made.manifest).unwrap();
    Two { sequencer, member, state, records: vec![] }
}

fn make(vk: Root, commitment: Root) -> (Root, MempoolAction) {
    (home_of(&vk, None, &commitment, 0), MempoolAction::CreateAccount { vk, commitment, number: 0, signer_pubkey_hex: None })
}

fn ok(a: &Assembled) -> Vec<bool> {
    a.results.iter().map(Result::is_ok).collect()
}

/// Alice puts lamports under the key of a step. Nobody takes them out by adding.
#[test]
fn a_party_locks_through_the_node() {
    let dir = tempfile::tempdir().unwrap();
    let mut t = two(dir.path());
    let alice = SigningKey::from_bytes(&[5; 32]);
    let lane = LaneKey { step: [4, 3, 2, 1], party: 0 };
    let locked = LaneState::Locked.commitment(&[]);
    let (from, first) = make(vk_of(&VkDesc::Signer(alice.verifying_key().to_bytes())), PLAIN);
    let (to, second) = make(vk_of(&VkDesc::Lane(lane)), locked);
    assert_eq!(ok(&t.batch(&[], vec![first, second], &[])), [true, true]);
    let moves = |t: &Two, nonce: u64, n: i64| {
        let (salt, slot) = ([nonce, 9, 9, 9], t.state.ledger.slot + 1);
        let tx = tx_of(&salt, &[], [from, to].into_iter());
        let claim = Claim::Leg { tx, key: from, commitment: PLAIN, moves: Moves::lamports(-n), before: PLAIN, vk: vk_of(&VkDesc::Signer(alice.verifying_key().to_bytes())), nonce, slot };
        let signature_hex = hex::encode(alice.sign(&wide(&claim.digest(&t.member.inst).unwrap())).to_bytes());
        let signed = AcrossProof::Signed { signer_pubkey_hex: hex::encode(alice.verifying_key().to_bytes()), signature_hex };
        let fund = LaneLeg { key: lane, before: LaneState::Locked, reached: vec![], agreed: None, action: Move::Fund };
        let leg = |account, commitment, lamports, shown| AcrossLeg { account, commitment, lamports, asset: NATIVE, amount: 0, shown };
        MempoolAction::AcrossInstances { salt, legs: vec![leg(from, PLAIN, -n, signed), leg(to, locked, n, AcrossProof::Lane(hex::encode(fund.to_bytes())))], fee: 0 }
    };
    let holds = |t: &Two| [from, to].map(|k| net(&t.state.ledger.get(&k).unwrap().holds(), NATIVE));
    let a = t.batch(&[(address_of(&from), 9_000)], vec![], &[]);
    assert!(a.batch.claims().is_empty());
    let lock = moves(&t, 0, 5_000);
    let a = t.batch(&[], vec![lock], &[]);
    assert_eq!((ok(&a), a.batch.claims().len(), holds(&t)), (vec![true], 2, [4_000, 5_000]));
    // Her own signature on it, and still not hers to take.
    let back = moves(&t, 1, -5_000);
    assert_eq!((ok(&t.batch(&[], vec![back], &[])), holds(&t)), (vec![false], [4_000, 5_000]));
}

/// Two nodes see L1's stakes at two moments. What the batch says of them is in its public part, so both make one batch, and what is not there neither takes.
#[test]
fn a_table_of_stakes_is_what_the_public_part_says() {
    let dir = tempfile::tempdir().unwrap();
    let mut t = two(dir.path());
    let (at, create) = make(vk_of(&VkDesc::Book), records::empty());
    assert_eq!(at, records::address());
    t.batch(&[], vec![create], &[]);
    let table = |n: u64| Weights { total: 10 + n, of: BTreeMap::from([([n as u8; 32], n)]) };
    let writes = |book: &mut records::Book, epoch: u64, table: Weights| {
        let key = records::table_key(epoch);
        let leg = BookLeg { path: book.path(&key), action: BookMove::Table { epoch, table: table.clone() } };
        assert!(book.write(key, records::table_value(&table).to_vec()));
        let shown = AcrossProof::Book(hex::encode(leg.to_bytes()));
        MempoolAction::AcrossInstances { salt: [epoch, 8, 8, 8], legs: vec![AcrossLeg { account: at, commitment: book.root(), lamports: 0, asset: NATIVE, amount: 0, shown }], fee: 0 }
    };
    // The proposer's sight of L1, and the member's, after somebody was convicted.
    t.sequencer.world.tables = BTreeMap::from([(1, table(1)), (2, table(2))]);
    t.member.world.tables = BTreeMap::from([(1, table(7))]);
    let own = [t.sequencer.world.tables.clone(), t.member.world.tables.clone()];
    let mut book = records::Book::default();
    let a = t.batch(&[], vec![writes(&mut book, 1, table(1))], &[]);
    assert_eq!((ok(&a), t.commitment(&at)), (vec![true], wide(&book.root())));
    assert_eq!([&t.sequencer, &t.member].map(|e| e.world.tables.clone()), own, "and each has its own sight again");

    // A public part that has another table, or none, or is of a network where nobody votes for stake.
    let action = writes(&mut book.clone(), 2, table(2));
    let items = vec![PublicItem::from(action)];
    let said = t.sequencer.tables_in(&items);
    assert_eq!(said, [(2, hex::encode(table(2).to_bytes()))]);
    let slot = t.state.tip.slot + 1;
    let public = |tables| PublicPart { slot, inbox: t.state.ledger.inbox, items: items.clone(), prices: [1, 1, 1_000], tables, ..PublicPart::default() };
    let other = vec![(2, hex::encode(table(3).to_bytes()))];
    let bad = vec![(2, "00".into())];
    let mut headers = vec![];
    for (tables, stakers, taken) in [(said.clone(), true, true), (vec![], true, false), (other, true, false), (bad, true, false), (said, false, false)] {
        for env in [&mut t.sequencer, &mut t.member] {
            env.stakers = stakers;
            let a = assemble(env, &t.state, &public(tables.clone()), &[], false).unwrap();
            assert_eq!(ok(&a), [taken]);
            headers.push(a.header);
        }
    }
    assert!(headers.chunks(2).all(|h| h[0] == h[1]));
}
