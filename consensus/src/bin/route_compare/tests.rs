use super::*;

fn query() -> Demand {
    Demand::new(&ORDER.map(String::from), false).unwrap()
}

#[test]
fn stable_receiver_identity() {
    let mut q = query();
    let pin = q.pin();
    assert_eq!(
        pin,
        "734584a8a632ebc557ba84971041f5232a28c127da6e8cd1449628595b70cc2d"
    );
    q.omitted = true;
    assert_ne!(q.pin(), pin);
    q.omitted = false;
    q.ids.reverse();
    assert_ne!(q.pin(), pin);
    assert!(Demand::new(&[], false).is_err());
    assert!(Demand::new(&["other".into()], false).is_err());
    let args = ["resume", "unused", &pin, "--names", "expire"].map(String::from);
    assert_eq!(run(&args).unwrap_err().to_string(), "request changed");
}

pub(super) fn inputs() -> Result<(Tools, Inventory, PathBuf)> {
    let path = |k| env::var(k).map(PathBuf::from);
    let items = inventory(
        &path("RUN10_NATIVE")?,
        &path("PUBLIC_AGENT_FIXTURES")?,
        Some(&path("RUN10_APPROVED")?),
    )?;
    Ok((Tools::load()?, items, path("RETENTION_SELECT")?))
}

#[test]
#[ignore = "requires Run10 packets, native verifiers and Lean selector"]
fn all_routes_export_and_erase() -> Result<()> {
    let (tools, items, selector) = inputs()?;
    let q = query();
    let folder = tempfile::tempdir()?;
    let export = folder.path().join("selected");
    let report = selection::compare(&tools, &q, &items, &selector, Some(&export), "warm")?;
    assert_eq!(report["alternatives"].as_object().unwrap().len(), 8);
    let warm = &report["warm"];
    assert_eq!(
        warm["retained_bytes"],
        items["history-compact"][0].len() + 20364
    );
    assert_eq!(warm["worst_transfer"], 20364);
    assert_eq!(warm["local_elf_bytes"], 2382344);
    assert_eq!(warm["routes"][ELF], "agent-public+public");
    assert_eq!(warm["routes"][REG], "history-compact");
    assert_eq!(
        report["cold"]["retained_bytes"],
        items["history-full"][0].len() + 20364
    );
    let payload = &report["registration_survives"];
    assert_eq!(payload["retained_bytes"], 735259);
    assert_eq!(payload["routes"]["public-credit"], "agent-proof+public");
    assert_eq!(payload["routes"]["public-expire"], "agent-public+proof");
    assert!(!export.join(ELF).exists());
    let remaining = inventory(&export, &export, None)?;
    let answer = selection::resume(&tools, &q, &remaining, 20364)?;
    assert_eq!(answer["records"], report["evm_inputs"]);
    assert_eq!(answer["route"], "agent-public+public");
    assert!(selection::resume(&tools, &q, &remaining, 20363).is_err());
    assert!(answer.get("authority").is_none());
    Ok(())
}

#[test]
#[ignore = "requires Run10 packets, native verifiers and Lean selector"]
fn policy_and_corruption_controls() -> Result<()> {
    let (tools, mut items, _) = inputs()?;
    let q = Demand::new(
        &["second", "credit", "expire", "credit"].map(String::from),
        false,
    )?;
    let original = selection::resume(&tools, &q, &items, usize::MAX)?;
    assert_eq!(original["records"][1], original["records"][3]);
    items.get_mut(ELF).unwrap()[0][0] ^= 1;
    assert!(selection::resume(&tools, &q, &items, usize::MAX).is_err());
    items.get_mut(ELF).unwrap()[0][0] ^= 1;
    items.get_mut("history-compact").unwrap()[0][0] ^= 1;
    assert!(selection::resume(&tools, &q, &items, usize::MAX).is_err());
    items.remove(ELF);
    let proof = Demand {
        omitted: true,
        ..q.clone()
    };
    let proof_answer = selection::resume(&tools, &proof, &items, usize::MAX)?;
    assert_eq!(proof_answer["records"], original["records"]);
    assert_eq!(proof_answer["route"], "agent-proof+proof");
    items.get_mut("proof-credit").unwrap()[1][0] ^= 1;
    assert!(selection::resume(&tools, &proof, &items, usize::MAX).is_err());
    items.remove("proof-credit");
    assert!(selection::resume(&tools, &proof, &items, usize::MAX).is_err());
    items.get_mut(REG).unwrap()[0][0] ^= 1;
    assert!(selection::resume(&tools, &q, &items, usize::MAX).is_err());
    items.remove(REG);
    assert!(selection::resume(&tools, &proof, &items, usize::MAX).is_err());
    Ok(())
}
