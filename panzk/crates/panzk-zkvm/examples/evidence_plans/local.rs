//! Optional execution of real Everyday80 plans against stable local files.
//! The caller supplies trusted executables independently of the artifacts.
use super::*;
use std::{path::Path, process::Command};

pub(super) fn verify_pair(args: &[String]) -> Result<(), String> {
    let [mode, library, diamond, linker_bin, diamond_bin] = args else {
        return Err(
            "expected --verify-pair (public|sealed|diamond) LIBRARY DIAMOND LINKER_BIN DIAMOND_BIN"
                .into(),
        );
    };
    let mut available = match mode.as_str() {
        "public" => vec![PublicRecipe],
        "sealed" | "diamond" => vec![],
        _ => return Err("expected public, sealed or diamond".into()),
    };
    let library = Path::new(library);
    let diamond = Path::new(diamond);
    let single = library.join("prime-2026.zolean");
    let a = library.join("bundle-search.zolean");
    let b = library.join("shared-eight.zolean");
    let link = library.join("linked-2026-2033.zolean");
    let mut rules = catalog();
    let mut inventory = vec![
        (BundleA, a.clone()),
        (BundleB, b.clone()),
        (Left, diamond.join("left.zolean")),
        (Right, diamond.join("right.zolean")),
        (Join, diamond.join("join.zolean")),
    ];
    if mode != "diamond" {
        inventory.extend([(SingleReceipt, single.clone()), (LinkReceipt, link.clone())]);
    }
    for (key, path) in inventory {
        if let Ok(metadata) = path.metadata()
            && metadata.is_file()
        {
            available.push(key);
            for rule in &mut rules {
                if rule.requires == [key] {
                    rule.cost.bytes = metadata.len();
                }
            }
        }
    }

    let roots = &[PairFormula];
    let choices = search(&rules, roots, &available, Objective::Bytes, u64::MAX);
    for plan in choices.ranked {
        replay(&plan, &rules, roots, &available, Objective::Bytes, u64::MAX)?;
        let action = |rank: usize| &rules[plan.steps[rank].rule];
        let root = action(plan.roots[0]);
        let eight = plan
            .steps
            .iter()
            .find_map(|step| {
                let r = &rules[step.rule];
                (r.output == Eight).then_some(r)
            })
            .ok_or("missing bundle")?;
        let bundle = match eight.requires.as_slice() {
            [BundleA] => &a,
            [BundleB] => &b,
            _ => return Err("unexpected producer".into()),
        };
        let mut command = match root.requires.as_slice() {
            [Join] => {
                let mut cmd = Command::new(diamond_bin);
                cmd.args(["0", "7", "--verify"]).arg(bundle).arg(diamond);
                cmd
            }
            [PublicRecipe] | [LinkReceipt] => {
                let mut cmd = Command::new(linker_bin);
                cmd.arg(&single).arg(bundle).arg("7");
                if root.requires == [LinkReceipt] {
                    cmd.arg("--verify").arg(&link);
                }
                cmd
            }
            _ => return Err("unsupported pair verifier".into()),
        };
        println!("try {} {} bytes={}", root.name, eight.name, plan.cost.bytes);
        match command.status() {
            Ok(status) if status.success() => {
                println!(
                    "verified {} {} bytes={}",
                    root.name, eight.name, plan.cost.bytes
                );
                return Ok(());
            }
            Ok(status) => eprintln!("checker refused ({status})"),
            Err(e) => eprintln!("checker unavailable ({e})"),
        }
    }
    Err("no verified pair".into())
}
