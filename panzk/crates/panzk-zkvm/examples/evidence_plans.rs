//! Price admissible plans for the pinned prime library. Offline measurements
//! and capability scenarios, not proof acceptance. See docs/notes/evidence-plans.md.
#[path = "evidence_plans/local.rs"]
mod local;
#[path = "evidence_plans/planner.rs"]
pub mod planner;
#[cfg(test)]
#[path = "evidence_plans/tests.rs"]
mod tests;

use planner::{Cost, Objective, Refusal, Rule, replay, search};

#[derive(Debug, Copy, Clone, Ord, PartialOrd, Eq, PartialEq)]
enum Goal {
    // Padded Everyday80. Keep role-specific slots for the existing CLIs.
    Single,
    Eight,
    Projection0,
    Projection7,
    PairFormula,
    // Unpadded Qrom148. The client can explicitly allow either representation.
    Q2026,
    Q2033,
    QSelector,
    QSequents,
    QClient,
    // The experimental guest checks a weaker obligation.
    GuestOpenings,
}

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
enum Capability {
    SingleReceipt,
    BundleA,
    BundleB,
    JointEight,
    PublicRecipe,
    LinkReceipt,
    Left,
    Right,
    Join,
    Leaf2026,
    Leaf2033,
    JointPair,
    ExperimentalBook,
}

use Capability::*;
use Goal::*;

type Action = Rule<Goal, Capability>;

fn catalog() -> Vec<Action> {
    let mut rules = vec![];
    let mut add = |name, output, inputs: &[Goal], requires: &[Capability], cost| {
        rules.push(Action {
            name,
            output,
            inputs: inputs.to_vec(),
            requires: requires.to_vec(),
            cost,
        });
    };
    let sealed = |bytes| Cost {
        bytes,
        produce_us: Some(0),
        verify_us: None,
    };
    let measured = |bytes, p, v| Cost {
        bytes,
        produce_us: Some(p),
        verify_us: Some(v),
    };

    // math-sharing.md. Price production only for a fresh materialization.
    for (name, cost) in [
        ("shared-trans", measured(540_872, 3_483_000, 16_224)),
        ("shared-transport", measured(546_416, 3_391_000, 16_270)),
        ("repeated-trans", measured(542_128, 3_532_000, 16_198)),
    ] {
        add(name, Eight, &[], &[JointEight], cost);
    }
    add(
        "eight-a",
        Eight,
        &[],
        &[BundleA],
        measured(542_128, 0, 16_198),
    );
    add("eight-b", Eight, &[], &[BundleB], sealed(543_704));

    // math-certificates.md, math-linker.md and hol-diamond.md. Every
    // conditional receipt costs its own bytes AND its ordered obligations.
    add(
        "single",
        Single,
        &[],
        &[SingleReceipt],
        measured(450_704, 0, 14_209),
    );
    let parents = &[Single, Eight];
    add(
        "host-link",
        PairFormula,
        parents,
        &[PublicRecipe],
        measured(0, 0, 590),
    );
    add(
        "sealed-link",
        PairFormula,
        parents,
        &[LinkReceipt],
        measured(498_216, 0, 16_210),
    );
    add("project-0", Projection0, &[Eight], &[Left], sealed(503_864));
    add(
        "project-7",
        Projection7,
        &[Eight],
        &[Right],
        sealed(498_824),
    );
    add(
        "join",
        PairFormula,
        &[Projection0, Projection7],
        &[Join],
        sealed(440_992),
    );

    // fp-pcs.md. Only *aggregate* verification time was reported for
    // the two independent leaves, so no invented per-leaf timing.
    add("leaf-2026", Q2026, &[], &[Leaf2026], sealed(553_408));
    add("leaf-2033", Q2033, &[], &[Leaf2033], sealed(552_992));
    add("separate", QSequents, &[Q2026, Q2033], &[], Cost::ZERO);
    add(
        "joint-selector",
        QSelector,
        &[],
        &[JointPair],
        Cost {
            bytes: 607_784,
            produce_us: None,
            verify_us: Some(20_522),
        },
    );
    add("accept-selector", QClient, &[QSelector], &[], Cost::ZERO);
    add("accept-sequents", QClient, &[QSequents], &[], Cost::ZERO);
    // The producer consumes sealed leaves. These are availability
    // requirements, not extra deliveries to the cold receiver.
    add(
        "guest",
        GuestOpenings,
        &[],
        &[Leaf2026, Leaf2033, ExperimentalBook],
        Cost {
            bytes: 1_887_320,
            produce_us: None,
            verify_us: None,
        },
    );
    rules
}

struct Case {
    name: &'static str,
    roots: &'static [Goal],
    available: &'static [Capability],
}

const CASES: &[Case] = &[
    Case {
        name: "live",
        roots: &[QClient],
        available: &[JointPair, Leaf2026, Leaf2033],
    },
    Case {
        name: "extra",
        roots: &[QClient, Q2026],
        available: &[JointPair, Leaf2026, Leaf2033],
    },
    Case {
        name: "sealed",
        roots: &[QClient],
        available: &[Leaf2026, Leaf2033],
    },
    Case {
        name: "guest",
        roots: &[GuestOpenings],
        available: &[Leaf2026, Leaf2033, ExperimentalBook],
    },
    Case {
        name: "link",
        roots: &[PairFormula],
        available: &[
            SingleReceipt,
            BundleA,
            BundleB,
            PublicRecipe,
            LinkReceipt,
            Left,
            Right,
            Join,
        ],
    },
    Case {
        name: "diamond",
        roots: &[PairFormula],
        available: &[BundleA, BundleB, Left, Right, Join],
    },
    Case {
        name: "fallback",
        roots: &[PairFormula],
        available: &[BundleB, Left, Right, Join],
    },
    Case {
        name: "fresh",
        roots: &[Eight],
        available: &[JointEight],
    },
    Case {
        name: "stock",
        roots: &[Eight],
        available: &[JointEight, BundleA],
    },
];

fn run() -> Result<(), String> {
    let mut args = std::env::args().skip(1).peekable();
    if args.next_if(|x| x == "--verify-pair").is_some() {
        return local::verify_pair(&args.collect::<Vec<_>>());
    }
    let mut objective = Objective::Bytes;
    let mut max_bytes = u64::MAX;
    let mut chosen = None;
    let rules = catalog();
    while let Some(s) = args.next() {
        let mut number = || {
            args.next()
                .and_then(|s| s.parse::<u64>().ok())
                .ok_or("expected an unsigned integer")
        };
        match s.as_str() {
            "--max-bytes" => max_bytes = number()?,
            "--serial" => objective = Objective::SerialNs { checks: number()?, ns_per_byte: number()? },
            _ if chosen.is_none() && CASES.iter().any(|case| case.name == s) => chosen = Some(s),
            _ => return Err("usage: evidence_plans [live|extra|sealed|guest|link|diamond|fallback|fresh|stock] [--serial CHECKS NS_PER_BYTE] [--max-bytes B]".into()),
        }
    }
    let mut failed = false;
    for case in CASES
        .iter()
        .filter(|c| chosen.as_deref().is_none_or(|x| x == c.name))
    {
        println!(
            "{} request={:?} objective={objective:?}",
            case.name, case.roots
        );
        let results = search(&rules, case.roots, case.available, objective, max_bytes);
        failed |= results.ranked.is_empty();
        for (i, plan) in results.ranked.iter().enumerate() {
            replay(
                plan,
                &rules,
                case.roots,
                case.available,
                objective,
                max_bytes,
            )?;
            let steps = plan
                .steps
                .iter()
                .map(|s| format!("{}{:?}", rules[s.rule].name, s.imports))
                .collect::<Vec<_>>();
            println!(
                "  {} score={} bytes={} roots={:?} {}",
                if i == 0 { "best" } else { "    " },
                plan.score,
                plan.cost.bytes,
                plan.roots,
                steps.join(" ")
            );
        }
        for refusal in results.refused {
            match refusal {
                Refusal::Denied(i) => {
                    let missing: Vec<_> = rules[i]
                        .requires
                        .iter()
                        .filter(|c| !case.available.contains(c))
                        .collect();
                    println!("  {} missing {missing:?}", rules[i].name);
                }
                reason => println!("  excluded {reason:?}"),
            }
        }
    }
    if failed {
        return Err("no priced, admissible plan for at least one request".into());
    }
    Ok(())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1);
    }
}
