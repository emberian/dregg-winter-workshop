use super::*;
use Objective::{Bytes, SerialNs};
use planner::Plan;

fn plans(roots: &[Goal], caps: &[Capability]) -> Vec<Plan> {
    let rules = catalog();
    let results = search(&rules, roots, caps, Bytes, u64::MAX);
    for plan in &results.ranked {
        replay(plan, &rules, roots, caps, Bytes, u64::MAX).unwrap();
    }
    results.ranked
}

#[test]
fn joint_optimum_changes_when_a_separate_receipt_is_requested() {
    let caps = &[JointPair, Leaf2026, Leaf2033];
    assert_eq!(plans(&[QClient], caps)[0].cost.bytes, 607_784);
    for roots in [[QClient, Q2026], [Q2026, QClient]] {
        let p = plans(&roots, caps);
        assert_eq!(p.len(), 2);
        assert_eq!(p[0].cost.bytes, 1_106_400);
        assert_eq!(p[1].cost.bytes, 1_161_192);
    }
    // The same request can refer to the same rank more than once.
    let p = plans(&[Q2026, Q2026], caps);
    assert_eq!(p[0].roots, [0, 0]);
    assert_eq!(p[0].cost.bytes, 553_408);
}

#[test]
fn sealed_leaves_do_not_grant_joint_access_or_cast_a_guest_into_a_theorem() {
    let caps = &[Leaf2026, Leaf2033, ExperimentalBook];
    let p = plans(&[QClient], caps);
    assert_eq!(p.len(), 1);
    assert_eq!(p[0].cost.bytes, 1_106_400);
    assert!(plans(&[QSelector], caps).is_empty());
    assert!(plans(&[PairFormula], caps).is_empty());
    assert!(plans(&[QSequents], &[JointPair]).is_empty());
    assert!(plans(&[GuestOpenings], &[ExperimentalBook, Leaf2026]).is_empty());
    assert_eq!(plans(&[GuestOpenings], caps)[0].cost.bytes, 1_887_320);
}

#[test]
fn diamond_counts_one_bundle_and_keeps_both_verified_inputs() {
    let caps = &[Left, Right, Join, BundleA, BundleB];
    let p = plans(&[PairFormula], caps);
    assert_eq!(p.len(), 2);
    assert_eq!(p[0].cost.bytes, 1_985_808);
    assert_eq!(p[1].cost.bytes, 1_987_384);
    assert_eq!(p[0].steps[1].imports, [0]);
    assert_eq!(p[0].steps[2].imports, [0]);
    assert_eq!(p[0].steps[3].imports, [1, 2]);
    for missing in [Left, Right, Join] {
        let mut reduced = caps.to_vec();
        reduced.retain(|&x| x != missing);
        assert!(plans(&[PairFormula], &reduced).is_empty());
    }
    let budget = |limit| search(&catalog(), &[PairFormula], caps, Bytes, limit);
    assert_eq!(budget(1_985_808).ranked.len(), 1);
    assert!(budget(1_985_807).ranked.is_empty());
    assert!(budget(1_985_807).refused.contains(&Refusal::OverBudget));
}

#[test]
fn replay_rejects_dropped_swapped_forward_extra_or_repriced_steps() {
    let rules = catalog();
    let caps = &[Left, Right, Join, BundleA, SingleReceipt];
    let valid = |p: &Plan| replay(p, &rules, &[PairFormula], caps, Bytes, u64::MAX).is_ok();
    for change in [
        (|p: &mut Plan| p.steps[3].imports.reverse()) as fn(&mut Plan),
        |p| p.steps[3].imports.truncate(1),
        |p| p.steps[2].imports[0] = 3,
        |p| p.cost.bytes -= 1,
        |p| p.score = 0,
        |p| p.roots[0] = 0,
    ] {
        let mut p = plans(&[PairFormula], caps).remove(0);
        change(&mut p);
        assert!(!valid(&p));
    }
    let mut extra = plans(&[PairFormula, Single], caps).remove(0);
    extra.roots.truncate(1);
    assert!(!valid(&extra));
}

#[test]
fn alternatives_preserve_profile_and_conditional_receipt_costs() {
    let caps = &[SingleReceipt, BundleB, LinkReceipt, PublicRecipe];
    let p = plans(&[PairFormula], caps);
    assert_eq!(p.len(), 2);
    assert_eq!(p[0].cost.bytes, 994_408);
    assert_eq!(p[1].cost.bytes, 1_492_624);
    assert!(plans(&[PairFormula], &[LinkReceipt, BundleB]).is_empty());
    assert!(
        replay(
            &p[0],
            &catalog(),
            &[PairFormula],
            &caps[..3],
            Bytes,
            u64::MAX
        )
        .is_err()
    );
}

#[test]
fn audience_transport_and_sunk_cost_change_the_winner() {
    let rules = catalog();
    let best = |caps: &[Capability], checks, ns_per_byte| {
        let objective = SerialNs {
            checks,
            ns_per_byte,
        };
        let p = search(&rules, &[Eight], caps, objective, u64::MAX).ranked;
        rules[p[0].steps[0].rule].name
    };
    assert_eq!(best(&[JointEight], 1, 0), "shared-transport");
    assert_eq!(best(&[JointEight], 10_000, 0), "repeated-trans");
    assert_eq!(best(&[JointEight], 10_000, 30), "shared-trans");
    assert_eq!(best(&[JointEight, BundleA], 1, 0), "eight-a");
}

#[test]
fn unpriced_and_overflowing_work_do_not_become_free() {
    let serial = SerialNs {
        checks: u64::MAX,
        ns_per_byte: u64::MAX,
    };
    for (cap, reason) in [(BundleB, Refusal::Unmeasured), (BundleA, Refusal::Overflow)] {
        let result = search(&catalog(), &[Eight], &[cap], serial, u64::MAX);
        assert!(result.ranked.is_empty());
        assert!(result.refused.contains(&reason));
    }
}

#[test]
fn cyclic_branch_cannot_certify_itself_or_hide_an_acyclic_alternative() {
    let mut rules = catalog();
    rules.push(Action {
        name: "cycle",
        output: Eight,
        inputs: vec![Projection7],
        requires: vec![],
        cost: Cost::ZERO,
    });
    let result = search(&rules, &[Eight], &[Right, BundleA], Bytes, u64::MAX);
    assert!(result.refused.contains(&Refusal::Cycle(Eight)));
    assert_eq!(result.ranked.len(), 1);
    assert_eq!(result.ranked[0].cost.bytes, 542_128);
}
