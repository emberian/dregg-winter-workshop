use super::*;

const LIVE: &[Access] = &[JointWitness(EAST), JointWitness(WEST)];
const SEALED: &[Access] = &[BoundReceipts(EAST), BoundReceipts(WEST)];
const BOTH: [Goal; 2] = [Collect(EAST), Collect(WEST)];

#[test]
fn cheapest_joint_plan_depends_on_private_access() {
    let menu = catalog();
    for roots in [BOTH, [BOTH[1], BOTH[0]]] {
        for (access, expected) in [
            (SEALED, 136),
            (LIVE, 132),
            (&[JointWitness(EAST), BoundReceipts(WEST)], 134),
            (
                &[JointWitness(EAST), JointWitness(WEST), BoundReceipts(EAST)],
                132,
            ),
        ] {
            let report = compare(&menu, &roots, access, &inventory());
            assert_eq!(report.first_bytes, Some(121));
            let (plan, rights) = report.best.unwrap();
            assert_eq!(plan.cost.bytes, expected);
            assert_eq!(rights, inventory());
            let preservation = |rank: usize| plan.steps[rank].imports[0];
            assert_eq!(preservation(plan.roots[0]), preservation(plan.roots[1]));
        }
    }
    let unlinked = compare(&menu, &BOTH, &[], &inventory());
    assert!(unlinked.best.is_none());
    assert!(unlinked.blocked.contains(&Block::Lossy(EAST)));
}

#[test]
fn two_separately_possible_upgrades_cannot_share_one_coupon() {
    let menu = catalog();
    let mut one = inventory();
    one.remove(&coupon(2));
    for root in BOTH {
        assert!(compare(&menu, &[root], LIVE, &one).best.is_some());
    }
    let together = compare(&menu, &BOTH, LIVE, &one);
    assert!(together.best.is_none());
    assert!(together.blocked.contains(&Block::Reused(coupon(1))));
    assert!(together.blocked.contains(&Block::Missing(coupon(2))));
}

#[test]
fn repeated_roots_distinguish_proof_delivery_from_action_requests() {
    let menu = catalog();
    let repeated = |g| compare(&menu, &[g, g], LIVE, &inventory());
    let (p, rights) = repeated(Preservation).best.unwrap();
    assert_eq!(p.cost.bytes, 100);
    assert_eq!(p.roots, [0, 0]);
    assert!(rights.is_empty());
    let east = repeated(Collect(EAST));
    assert!(east.best.is_none());
    assert!(east.blocked.contains(&Block::Reused(Right::Head(EAST))));
}

fn synthetic(menu: &mut Menu, output: Goal, inputs: &[Goal], spends: &[Right]) {
    menu.add(
        Rule {
            name: "test",
            output,
            inputs: inputs.to_vec(),
            requires: vec![],
            cost: Cost::ZERO,
        },
        Obligations {
            spends: spends.to_vec(),
            views: vec![],
        },
    );
}

#[test]
fn repeated_imports_count_even_through_a_long_chain_of_shared_parents() {
    // 2^100 paths from a single root, with one edge into the spending leaf.
    for spends in [&[][..], &[coupon(1)]] {
        let mut menu = Menu::new();
        synthetic(&mut menu, Redeem(0), &[], spends);
        synthetic(&mut menu, Redeem(1), &[Redeem(0)], &[]);
        for i in 1..=100 {
            synthetic(&mut menu, Redeem(i + 1), &[Redeem(i), Redeem(i)], &[]);
        }
        let report = compare(&menu, &[Redeem(101)], &[], &inventory());
        assert_eq!(report.best.is_some(), spends.is_empty());
        assert_eq!(
            report.blocked.contains(&Block::Reused(coupon(1))),
            !spends.is_empty()
        );
    }
}

#[test]
fn distinct_rules_and_repeated_spend_slots_cannot_alias_a_resource() {
    for split in [true, false] {
        let mut menu = Menu::new();
        let right = note(EAST);
        if split {
            synthetic(&mut menu, Redeem(1), &[], &[right]);
            synthetic(&mut menu, Redeem(2), &[], &[right]);
        } else {
            synthetic(&mut menu, Redeem(1), &[], &[right, right]);
            synthetic(&mut menu, Redeem(2), &[], &[]);
        }
        let report = compare(&menu, &[Redeem(1), Redeem(2)], &[], &inventory());
        assert!(report.best.is_none());
        assert!(report.blocked.contains(&Block::Reused(right)));
    }
}

#[test]
fn replay_uses_the_current_inventory_and_trusted_imports() {
    let menu = catalog();
    let access = SEALED;
    let (mut plan, _) = compare(&menu, &BOTH, access, &inventory()).best.unwrap();
    let mut changed = inventory();
    changed.remove(&Right::Head(WEST));
    changed.insert(Right::Head(Upgrade {
        sequence: 2,
        ..WEST
    }));
    let inspect =
        |p: &Plan, stock: &BTreeSet<Right>| menu.inspect(p, &BOTH, access, stock, compatible);
    assert_eq!(
        inspect(&plan, &changed),
        Err(Block::Missing(Right::Head(WEST)))
    );
    assert!(matches!(
        menu.inspect(&plan, &BOTH, &[], &inventory(), compatible),
        Err(Block::Structure(_))
    ));
    plan.steps[plan.roots[0]].imports.pop();
    assert!(matches!(
        inspect(&plan, &inventory()),
        Err(Block::Structure(_))
    ));
}

#[test]
fn every_pair_extends_but_the_forbidden_triple_has_no_common_history() {
    for pair in [
        [Sensitive, External],
        [Sensitive, Delegated],
        [External, Delegated],
    ] {
        assert!(compatible(EAST, &pair));
    }
    assert!(!compatible(EAST, &[Sensitive, External, Delegated]));
    assert!(!compatible(EAST, &[BoundRoute, Delegated]));
    assert!(compatible(EAST, &[BoundRoute, BoundFunding]));
    assert!(compatible(EAST, &[Joint]));
    // Dropping the key from the very same two projections is lossy.
    assert!(!lossless((0u8..7).map(|h| ((), vec![h & 6, h & 1]))));
}

#[test]
fn cardinality_check_matches_exhaustive_witness_search_on_all_three_bit_policies() {
    for policy in 1..=255u8 {
        let legal: Vec<u8> = (0..8).filter(|h| policy & (1 << h) != 0).collect();
        for mask in 0..8u8 {
            let key = |h: u8| h & mask;
            let expected = (0..8u8).all(|candidate| {
                legal.contains(&candidate)
                    || [1, 2, 4].iter().any(|&bit| {
                        !legal
                            .iter()
                            .any(|&h| key(h) == key(candidate) && h & bit == candidate & bit)
                    })
            });
            let actual = lossless(legal.iter().map(|&h| (key(h), vec![h & 1, h & 2, h & 4])));
            assert_eq!(expected, actual, "policy={policy} mask={mask}");
        }
    }
    assert!(!lossless([((), vec![0]), ((), vec![0, 1])]));
    assert!(!lossless([((), vec![0; 128]), ((), vec![1; 128])]));
}

#[test]
fn one_jobs_witness_cannot_discharge_another_jobs_policy() {
    let menu = catalog();
    let result = compare(&menu, &BOTH, &[JointWitness(EAST)], &inventory());
    assert!(result.best.is_none());
    assert!(result.blocked.contains(&Block::Lossy(WEST)));
}

#[test]
fn one_projection_used_twice_is_still_one_private_statement() {
    let menu = catalog();
    let same = Projection(EAST, Sensitive);
    assert!(
        compare(&menu, &[same, same], &[], &inventory())
            .best
            .is_some()
    );
    // Independent proofs about the same hidden field need an equality link.
    assert!(!compatible(EAST, &[Sensitive, Sensitive]));
}
