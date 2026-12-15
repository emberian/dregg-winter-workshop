//! Offline planning for two sponsored class upgrades. All sizes, rights and
//! histories are synthetic. No proof checking, execution or reservation.
//! See docs/notes/authority-plans.md.
#[path = "authority_plans/check.rs"]
mod check;
#[path = "evidence_plans/planner.rs"]
pub mod planner;
#[cfg(test)]
#[path = "authority_plans/tests.rs"]
mod tests;

use check::{Catalog, Obligations, Refusal, lossless};
use planner::{Cost, Objective, Plan, Rule};
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct Upgrade {
    lair: u8,
    class: u8,
    sequence: u8,
}

const EAST: Upgrade = Upgrade {
    lair: 1,
    class: 5,
    sequence: 1,
};
const WEST: Upgrade = Upgrade { lair: 2, ..EAST };

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum Right {
    Head(Upgrade),
    Note { ledger: u8, nullifier: u8 },
    Coupon { issuer: u8, serial: u8 },
}

fn coupon(serial: u8) -> Right {
    Right::Coupon { issuer: 9, serial }
}

fn note(u: Upgrade) -> Right {
    Right::Note {
        ledger: u.lair,
        nullifier: 7,
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum View {
    Sensitive,
    External,
    Delegated,
    BoundRoute,
    BoundFunding,
    Joint,
}

use View::*;

// An upgrade job may not use delegated funds for sensitive material
// sent to an external prover. The three bits model an entire history.
fn compatible(_job: Upgrade, views: &[View]) -> bool {
    let bound = |v: View| matches!(v, BoundRoute | BoundFunding);
    // A common bit must be bound by every participant in a split proof.
    let uses_bit = views.iter().copied().any(bound);
    if uses_bit && !views.iter().copied().all(bound) {
        return false;
    }
    lossless((0u8..7).map(|history| {
        let needs_own = history & 0b110 == 0b110;
        let key = uses_bit && needs_own;
        let tuple = views
            .iter()
            .map(|v| match v {
                Sensitive => history & 4,
                External => history & 2,
                Delegated | BoundFunding => history & 1,
                BoundRoute => history & 6,
                Joint => history,
            })
            .collect();
        (key, tuple)
    }))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum Goal {
    Preservation,
    Redeem(u8),
    Projection(Upgrade, View),
    Policy(Upgrade),
    Collect(Upgrade),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Access {
    BoundReceipts(Upgrade),
    JointWitness(Upgrade),
}

use Access::*;
use Goal::*;
type Menu = Catalog<Goal, Access, Right, Upgrade, View>;
type Block = Refusal<Right, Upgrade>;

fn catalog() -> Menu {
    let mut menu = Menu::new();
    let mut add = |name,
                   output,
                   inputs: &[Goal],
                   requires: &[Access],
                   bytes,
                   spends: &[Right],
                   views: &[(Upgrade, View)]| {
        menu.add(
            Rule {
                name,
                output,
                inputs: inputs.to_vec(),
                requires: requires.to_vec(),
                cost: Cost {
                    bytes,
                    produce_us: None,
                    verify_us: None,
                },
            },
            Obligations {
                spends: spends.to_vec(),
                views: views.to_vec(),
            },
        );
    };

    // Both hosts consider exactly the same old/new designs and theorem.
    add("preserve", Preservation, &[], &[], 100, &[], &[]);
    for serial in [1, 2] {
        add(
            "redeem",
            Redeem(serial),
            &[],
            &[],
            5,
            &[coupon(serial)],
            &[],
        );
    }
    for u in [EAST, WEST] {
        let project = |v| Projection(u, v);
        for (name, view) in [
            ("source", Sensitive),
            ("service", External),
            ("budget", Delegated),
        ] {
            add(name, project(view), &[], &[], 1, &[], &[(u, view)]);
        }
        add(
            "independent",
            Policy(u),
            &[project(Sensitive), project(External), project(Delegated)],
            &[],
            0,
            &[],
            &[],
        );
        for (name, view) in [("route", BoundRoute), ("funding", BoundFunding)] {
            add(
                name,
                project(view),
                &[],
                &[BoundReceipts(u)],
                4,
                &[],
                &[(u, view)],
            );
        }
        add(
            "bound",
            Policy(u),
            &[project(BoundRoute), project(BoundFunding)],
            &[],
            0,
            &[],
            &[],
        );
        add(
            "joint",
            Policy(u),
            &[],
            &[JointWitness(u)],
            6,
            &[],
            &[(u, Joint)],
        );

        // The external sponsor's first coupon works in either Lair.
        // Only West admits the second coupon.
        for &serial in if u == EAST { &[1][..] } else { &[1, 2][..] } {
            add(
                "collect",
                Collect(u),
                &[Preservation, Policy(u), Redeem(serial)],
                &[],
                5,
                &[Right::Head(u), note(u)],
                &[],
            );
        }
    }
    menu
}

fn inventory() -> BTreeSet<Right> {
    [
        Right::Head(EAST),
        Right::Head(WEST),
        note(EAST),
        note(WEST),
        coupon(1),
        coupon(2),
    ]
    .into()
}

struct Report {
    first_bytes: Option<u64>,
    best: Option<(Plan, BTreeSet<Right>)>,
    blocked: BTreeSet<Block>,
}

fn compare(menu: &Menu, roots: &[Goal], available: &[Access], rights: &BTreeSet<Right>) -> Report {
    let search = planner::search(menu.rules(), roots, available, Objective::Bytes, u64::MAX);
    let first_bytes = search.ranked.first().map(|p| p.cost.bytes);
    let mut blocked = BTreeSet::new();
    let mut best = None;
    for plan in search.ranked {
        match menu.inspect(&plan, roots, available, rights, compatible) {
            Ok(needed) => {
                best = Some((plan, needed));
                break;
            }
            Err(why) => {
                blocked.insert(why);
            }
        }
    }
    Report {
        first_bytes,
        best,
        blocked,
    }
}

fn main() {
    let menu = catalog();
    let both = [Collect(EAST), Collect(WEST)];
    let sealed = [BoundReceipts(EAST), BoundReceipts(WEST)];
    let mut one = inventory();
    one.remove(&coupon(2));
    println!("Offline estimates only. No authority checked or consumed.");
    for (name, roots, access, rights) in [
        (
            "reuse theorem",
            &[Preservation, Preservation][..],
            &[][..],
            inventory(),
        ),
        ("one coupon", &both, &sealed, one),
        (
            "repeat East",
            &[Collect(EAST), Collect(EAST)],
            &sealed,
            inventory(),
        ),
        ("unlinked", &both, &[], inventory()),
        ("bound receipts", &both, &sealed, inventory()),
        (
            "East live, West sealed",
            &both,
            &[JointWitness(EAST), BoundReceipts(WEST)],
            inventory(),
        ),
        (
            "joint access",
            &both,
            &[JointWitness(EAST), JointWitness(WEST)],
            inventory(),
        ),
    ] {
        let report = compare(&menu, roots, access, &rights);
        let Some(bytes) = report.first_bytes else {
            println!("{name}  no structural plan");
            continue;
        };
        println!("{name}  structural={bytes} B");
        if let Some((plan, needed)) = report.best {
            let recipe: Vec<_> = plan
                .steps
                .iter()
                .map(|s| menu.rules()[s.rule].name)
                .collect();
            println!(
                "  candidate={} B  {}\n  would require {needed:?}",
                plan.cost.bytes,
                recipe.join(" ")
            );
        } else {
            println!("  no candidate");
        }
        for why in report.blocked {
            println!("  excluded {why:?}");
        }
    }
}
