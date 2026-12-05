//! `delta_spine`: the Lean `checkTick` falsifiers with their toy hashes, completeness of the sparse
//! tree's rows against a plain map model, and forgery falsifiers on the production hash.

use std::collections::HashMap;

use dsig_certs::delta_spine::*;
use dsig_field::fp::P;
use dsig_field::rng::SplitMix64;

/// `leaf v ↦ [tag, v]`, `fork l r ↦ 1 :: l ++ r` (or without the tags).
struct Toy {
    tagged: bool,
}

impl SpineHash for Toy {
    type Anchor = Vec<u64>;
    fn leaf(&self, v: u64) -> Vec<u64> {
        if self.tagged { vec![0, v] } else { vec![v] }
    }
    fn fork(&self, l: &Vec<u64>, r: &Vec<u64>) -> Vec<u64> {
        let mut out = if self.tagged { vec![1] } else { vec![] };
        out.extend_from_slice(l);
        out.extend_from_slice(r);
        out
    }
}

#[test]
fn regression_tick_wrong_key_or_root_rejected() {
    let h = Toy { tagged: true };
    let root = |a: u64, b: u64| h.fork(&h.leaf(a), &h.leaf(b));
    let t = root(0, 7);
    let k = vec![false];
    let row = Row { old: 0, new: 1, path: vec![h.leaf(7)] };
    let fin = root(1, 7);
    let ch = |key: Vec<bool>| [Change { key, amount: 1 }];
    assert!(check_tick(&h, &t, &fin, &ch(k.clone()), std::slice::from_ref(&row)));
    assert!(!check_tick(&h, &t, &t, &ch(k), std::slice::from_ref(&row)));
    assert!(!check_tick(&h, &t, &fin, &ch(vec![true]), &[row]));
}

#[test]
fn regression_double_remove_underflow_rejected() {
    let h = Toy { tagged: false };
    let remove = Change { key: vec![], amount: -1 };
    let first = Row { old: 1, new: 0, path: vec![] };
    assert!(check_tick(&h, &h.leaf(1), &h.leaf(0), std::slice::from_ref(&remove), std::slice::from_ref(&first)));
    let twice = [remove.clone(), remove];
    assert!(!check_tick(&h, &h.leaf(1), &h.leaf(0), &twice, &[first.clone(), Row { old: 0, new: 0, path: vec![] }]));
    assert!(!check_tick(&h, &h.leaf(1), &h.leaf(P - 1), &twice, &[first, Row { old: 0, new: P - 1, path: vec![] }]));
}

#[test]
fn check_row_is_exact_at_the_field_boundaries() {
    assert!(check_row(P - 2, P - 1, 1));
    assert!(!check_row(P - 1, 0, 1), "no wrap upward");
    assert!(!check_row(0, P - 1, -1), "no wrap downward");
    assert!(check_row(5, 0, -5));
    assert!(!check_row(P, P, 0), "non-canonical values");
    for (old, z) in [(0u64, 0i128), (3, 4), (9, -9), (100, -1)] {
        let new = (old as i128 + z) as u64;
        assert!(check_row(old, new, z));
        assert!(!check_row(old, new + 1, z));
    }
}

#[test]
fn sparse_tree_ticks_match_map_model_and_are_accepted() {
    let depth = 32;
    let mut tree = SpineTree::new(TurboShakeSpine, depth);
    let mut model: HashMap<u64, i128> = HashMap::new();
    let mut rng = SplitMix64::new(31337);
    for _tick in 0..12 {
        let changes: Vec<Change> = (0..1 + rng.next_u64() % 8)
            .map(|_| {
                let k = rng.next_u64() % 24;
                let amount = (rng.next_u64() % 9) as i128 - 2;
                Change { key: key_of(k, depth), amount }
            })
            .collect();
        let before = tree.root();
        let mut trial = model.clone();
        let legal = changes.iter().all(|c| {
            let k = (0..depth).fold(0u64, |a, i| (a << 1) | c.key[i] as u64);
            let v = trial.entry(k).or_insert(0);
            *v += c.amount;
            *v >= 0
        });
        match tree.tick(&changes) {
            Some(rows) => {
                assert!(legal);
                model = trial;
                assert!(check_tick(&TurboShakeSpine, &before, &tree.root(), &changes, &rows));
                assert!(rows.iter().all(|r| r.path.len() == depth), "O(|Δ| · d) witness");
            }
            None => {
                assert!(!legal);
                assert_eq!(tree.root(), before, "rejected tick leaves the tree unchanged");
            }
        }
        for (k, v) in &model {
            assert_eq!(tree.read(&key_of(*k, depth)) as i128, *v);
        }
    }
}

type Anchor = <TurboShakeSpine as SpineHash>::Anchor;

/// A seeded tree, then one legal tick: `(tree, changes, rows, root before, root after)`.
type Fixture = (SpineTree<TurboShakeSpine>, Vec<Change>, Vec<Row<Anchor>>, Anchor, Anchor);

fn setup() -> Fixture {
    let depth = 20;
    let mut tree = SpineTree::new(TurboShakeSpine, depth);
    tree.tick(&[Change { key: key_of(5, depth), amount: 3 }, Change { key: key_of(9, depth), amount: 1 }]).expect("seed");
    let init = tree.root();
    let changes = vec![
        Change { key: key_of(5, depth), amount: -2 },
        Change { key: key_of(700, depth), amount: 4 },
        Change { key: key_of(5, depth), amount: -1 },
    ];
    let rows = tree.tick(&changes).expect("legal");
    let fin = tree.root();
    (tree, changes, rows, init, fin)
}

#[test]
fn regression_spine_forgeries_rejected() {
    let h = TurboShakeSpine;
    let (_, changes, rows, init, fin) = setup();
    assert!(check_tick(&h, &init, &fin, &changes, &rows));

    let mut r = rows.clone();
    r[1].path[7][0] ^= 1;
    assert!(!check_tick(&h, &init, &fin, &changes, &r), "forged sibling");

    let mut r = rows.clone();
    r[0].new += 1;
    assert!(!check_tick(&h, &init, &fin, &changes, &r), "inflated count");

    let mut c = changes.clone();
    c[1].key = key_of(701, 20);
    assert!(!check_tick(&h, &init, &fin, &c, &rows), "row moved to another key");

    let mut r = rows.clone();
    r.swap(0, 2);
    assert!(!check_tick(&h, &init, &fin, &changes, &r), "reordered rows");

    assert!(!check_tick(&h, &init, &fin, &changes, &rows[..2]), "missing row");
    assert!(!check_tick(&h, &init, &init, &changes, &rows), "stale final root");

    let mut r = rows.clone();
    r[2].path.pop();
    assert!(!check_tick(&h, &init, &fin, &changes, &r), "short path");
}

#[test]
fn regression_underflow_tick_has_no_rows() {
    let (mut tree, ..) = setup();
    let before = tree.root();
    assert!(tree.tick(&[Change { key: key_of(5, 20), amount: -1 }]).is_none(), "count at key 5 is already 0");
    assert_eq!(tree.root(), before);
}
