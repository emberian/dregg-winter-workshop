// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::book::flow_orders::{Caps, Orders};

/// Numbers that are the same each time.
struct Draws(u64);

impl Draws {
    fn below(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % n
    }
}

/// The orders of a draft are what a list of them is from which each that goes is removed at once, and the first of them that spends a note is the one that a search
/// from the beginning of that list finds: through offers of other notes, later intents of the same ones, notes taken back, and one order with a note of each of two
/// others.
#[test]
fn orders_by_their_notes_are_the_list_searched_from_its_beginning() {
    for (seed, notes) in [(1, 3), (2, 8), (3, 40), (4, 400)] {
        let mut draws = Draws(seed);
        let note = |d: &mut Draws| [d.below(notes) as u8; 32];
        let (mut orders, mut list) = (Orders::new(), Vec::<([Hash; 2], u32)>::new());
        let first = |list: &[([Hash; 2], u32)], of: &[Hash]| list.iter().position(|s| s.0.iter().any(|n| of.contains(n)));
        for id in 0..600u32 {
            let of = [note(&mut draws), note(&mut draws)];
            let (found, wanted) = (orders.spending(&of), first(&list, &of));
            assert_eq!(found.map(|at| orders[at]), wanted.map(|at| list[at].1), "seed {seed}, at {id}");
            match (draws.below(4), found, wanted) {
                // A later intent takes the place of the first that spends one of its notes. Another that spends the other note stays.
                (0, Some(at), Some(old)) => {
                    assert_eq!(orders.take(at), list.remove(old).1);
                    orders.push(of, id);
                    list.push((of, id));
                }
                // Its owner takes a note back.
                (1, Some(at), Some(old)) => assert_eq!(orders.take(at), list.remove(old).1),
                (2, ..) => {}
                _ => {
                    orders.push(of, id);
                    list.push((of, id));
                }
            }
            assert_eq!((orders.len(), orders.is_empty()), (list.len(), list.is_empty()));
            if id % 97 == 0 {
                assert!(orders.iter().eq(list.iter().map(|s| &s.1)));
                assert!(orders.places().map(|at| orders[at]).eq(list.iter().map(|s| s.1)));
            }
            // Where a batch is cleared, each is at its number among those that are left, and orders may still come and go.
            if id % 211 == 210 {
                orders.close();
                assert!(orders.places().eq(0..list.len()) && (0..list.len()).all(|at| orders[at] == list[at].1));
                for of in (0..notes).map(|n| [[n as u8; 32]]) {
                    assert_eq!(orders.spending(&of), first(&list, &of));
                }
            }
        }
        assert!(notes > 8 || orders.len() < 40, "a few notes are spent by a few orders: {}", orders.len());
    }
}

/// What pays the orders is what a table is that is swept of all that ended at every insertion, whatever the slots are at which they come.
#[test]
fn caps_are_the_table_swept_at_each_insertion() {
    use panzk_zkvm::solana_squared::flow_curve::{FlowOrderSpec, FlowSide};
    use panzk_zkvm::solana_squared::flow_keeper::FlowPayee;
    let cap = |n: u8| KeeperFillCap {
        venue_id: [n; 32],
        spec: FlowOrderSpec { side: FlowSide::Buy, lot_qty: 1, limit_tick: 0 },
        collateral_per_lot: 1,
        amount: 1,
        owner: [n; 32],
        salt: [n; 24],
        to: FlowPayee { money_owner: [n; 32], goods_owner: [n; 32], salt: [n; 24] },
    };
    for seed in 1..=4 {
        let mut draws = Draws(seed);
        let (mut caps, mut table) = (Caps::default(), BTreeMap::<Hash, (KeeperFillCap, u64)>::new());
        let mut slot = 0;
        for i in 0..2000u32 {
            // Slots go on, and now and then one is asked at an earlier one.
            slot += draws.below(3);
            let at = if draws.below(10) == 0 { slot.saturating_sub(draws.below(5)) } else { slot };
            let (note, until, n) = ([draws.below(24) as u8; 32], at + draws.below(6), i as u8);
            caps.keep(at, note, cap(n), until);
            table.retain(|_, c| c.1 >= at);
            table.insert(note, (cap(n), until));
            for note in (0..24).map(|n| [n; 32]) {
                assert_eq!(caps.get(&note), table.get(&note), "seed {seed}, at {i}");
                assert_eq!(caps.contains_key(&note), table.contains_key(&note));
            }
        }
    }
}

/// A record is of the first note of its leg that has its commitment, records of one note are each of it, one of no note of the leg is left out, and they stay in their
/// order: as a search of the leg's notes for each record finds it, however many notes the ledger has from before.
#[test]
fn records_are_of_the_first_note_of_their_leg() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool: true, ..KeygenOptions::new(dir.path().join("net")) };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let mut env = Env::new(&m, None, dir.path()).unwrap();
    let pre = DeskState::genesis(&env, &m).unwrap();
    let cm = |n: u8| [n; 32];
    for before in [0usize, 1, 700] {
        let mut w = Draft::new(&mut env, &pre, &[]).unwrap().w;
        w.state.leaves = Arc::new((0..before).map(|i| [(i % 200) as u8 + 50; 32]).collect::<Vec<_>>().into());
        let notes = w.state.notes.as_deref().unwrap().clone();
        // Two legs: the second begins where the first ended, and has a note of the first leg's commitment and one twice.
        let legs = [(vec![cm(1), cm(2)], vec![cm(2), cm(9), cm(1)]), (vec![cm(3), cm(1), cm(3), cm(4)], vec![cm(4), cm(3), cm(2), cm(1), cm(3), cm(50)])];
        let (mut from, mut want) = (before, vec![]);
        for (made, records) in legs {
            want.extend(records.iter().filter_map(|c| Some((*c, (from + made.iter().position(|l| l == c)?) as u64))));
            w.notes_made(&env, notes.clone(), made.clone(), records.iter().map(a_record).collect(), true);
            from += made.len();
        }
        let got: Vec<(Hash, u64)> = w.state.records.pool.iter().map(|r| (decode_hex_exact("commitment_hex", &r.commitment_hex).unwrap(), r.leaf_index)).collect();
        assert_eq!(got, want, "{before} notes before");
        assert_eq!(want.iter().map(|x| x.1 - before as u64).collect::<Vec<_>>(), [1, 0, 5, 2, 3, 2]);
    }
}
