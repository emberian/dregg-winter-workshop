//! Choose a complete packet mix for each bank. A required verifier must
//! succeed on the selected bytes. Only physical absence permits a fallback.
use super::*;

struct Route {
    name: String,
    needs: Names,
    transfer: usize,
}

fn cost(items: &Inventory, groups: &Names) -> usize {
    groups
        .iter()
        .filter(|&&g| g != ELF)
        .flat_map(|&g| &items[g])
        .map(Vec::len)
        .sum()
}

fn routes(q: &Demand, items: &Inventory) -> Vec<Route> {
    let mut output = Vec::new();
    let mut add = |name: String, needs: Names| {
        if needs.iter().all(|&g| items.contains_key(g)) {
            output.push(Route {
                name,
                transfer: cost(items, &needs),
                needs,
            });
        }
    };
    if !q.omitted {
        for n in NATIVE {
            let mut needs = Names::from([n]);
            if n.ends_with("compact") {
                needs.insert(ELF);
            }
            add(n.to_owned(), needs);
        }
    }
    let banks = q.banks();
    for mask in 0..1 << banks.len() {
        let mut needs = Names::from([REG]);
        let mut modes = vec![];
        for (at, &b) in banks.iter().enumerate() {
            let mode = (mask >> at) & 1;
            needs.insert(PACKETS[b][mode]);
            modes.push(["public", "proof"][mode]);
        }
        if !q.omitted || !modes.contains(&"public") {
            add(format!("agent-{}", modes.join("+")), needs);
        }
    }
    output.sort_by(|a, b| (a.transfer, &a.name).cmp(&(b.transfer, &b.name)));
    output
}

pub(super) fn resume(t: &Tools, q: &Demand, items: &Inventory, limit: usize) -> Result<Value> {
    let choices = routes(q, items);
    let r = choices.first().ok_or("no complete evidence route")?;
    require(r.transfer <= limit, "evidence budget exceeded")?;
    let records = verify::read(t, q, items, &r.needs)?;
    let setup = if r.needs.contains(REG) {
        items[REG][0].len()
    } else if r.needs.contains(ELF) {
        items[ELF][0].len()
    } else {
        0
    };
    let packets = r.transfer - if r.needs.contains(REG) { setup } else { 0 };
    Ok(json!({
        "route": r.name, "setup_bytes": setup, "evidence_bytes": packets,
        "transfer_bytes": r.transfer, "records": records, "facts": q.facts()
    }))
}

// The receiver enumerates one copy of each packet, charging the shared
// registration only once. An already held ELF has zero marginal cost but
// can be lost. An individual proof is unavailable if either file disappears.
fn select(
    items: &Inventory,
    choices: &[Route],
    selector: &Path,
    cuts: &[&str],
    warm: bool,
    limit: usize,
) -> Result<Names> {
    let groups = items
        .keys()
        .copied()
        .filter(|&k| k != ELF)
        .collect::<Vec<_>>();
    let mut cmd = Command::new(selector);
    let required = (0..cuts.len()).map(|x| x.to_string()).collect::<Vec<_>>();
    cmd.arg(required.join(","));
    let mut rows = vec![];
    for mask in 0usize..1 << groups.len() {
        let mut held = Names::from_iter(
            groups
                .iter()
                .enumerate()
                .filter_map(|(i, &k)| (mask & (1 << i) != 0).then_some(k)),
        );
        if warm && items.contains_key(ELF) {
            held.insert(ELF);
        }
        let price = cost(items, &held);
        let mut row = vec![price.to_string()];
        for (i, &lost) in cuts.iter().enumerate() {
            if choices
                .iter()
                .any(|r| r.transfer <= limit && r.needs.is_subset(&held) && !r.needs.contains(lost))
            {
                row.push(i.to_string());
            }
        }
        cmd.arg(row.join(","));
        rows.push((held, price, row.len() == required.len() + 1));
    }
    let output = cmd.output()?;
    require(output.status.success(), "Lean selector failed")?;
    let out = std::str::from_utf8(&output.stdout)?.trim();
    if out == "hold" {
        return Err("no surviving selection".into());
    }
    let tokens = out.split_whitespace().collect::<Vec<_>>();
    let ["keep", index, price] = tokens.as_slice() else {
        return Err("invalid selector response".into());
    };
    let (kept, total, complete) = rows
        .get(index.parse::<usize>()?)
        .ok_or("unknown selection")?;
    require(
        *complete && *total == price.parse::<usize>()?,
        "unbound retention output",
    )?;
    Ok(kept.clone())
}

pub(super) fn compare(
    t: &Tools,
    q: &Demand,
    items: &Inventory,
    selector: &Path,
    save: Option<&Path>,
    profile: &str,
) -> Result<Value> {
    let choices = routes(q, items);
    let mut expected = None;
    let mut alternatives = BTreeMap::new();
    for r in &choices {
        let result = verify::read(t, q, items, &r.needs)?;
        if let Some(ref prev) = expected {
            require(prev == &result, "different EVM inputs")?;
        }
        expected = Some(result);
        alternatives.insert(&r.name, r.transfer);
    }
    let expected = expected.ok_or("no verified route")?;
    let mut report = json!({
        "request": q.pin(), "labels": q.labels(),
        "evm_inputs": expected, "alternatives": alternatives
    });
    let mut chosen = None;
    for name in ["warm", "cold", "registration_survives"] {
        let cuts = std::iter::once("intact")
            .chain(
                items
                    .keys()
                    .copied()
                    .filter(|k| name != "registration_survives" || ![ELF, REG].contains(k)),
            )
            .collect::<Vec<_>>();
        let kept = select(items, &choices, selector, &cuts, name == "warm", usize::MAX)?;
        let mut seen = BTreeSet::new();
        let mut outcomes = BTreeMap::new();
        let mut worst = 0;
        for &lost in &cuts {
            let mut surviving = kept.clone();
            surviving.remove(lost);
            let r = choices
                .iter()
                .find(|r| r.needs.is_subset(&surviving))
                .ok_or("uncovered loss")?;
            if seen.insert(surviving.clone()) {
                // Restrict the input even for the independent post-selection readback.
                let remaining =
                    Inventory::from_iter(surviving.iter().map(|&g| (g, items[g].clone())));
                let result = resume(t, q, &remaining, r.transfer)?;
                require(
                    result["records"] == report["evm_inputs"]
                        && result["route"] == r.name
                        && result["transfer_bytes"] == r.transfer,
                    "post-loss replay changed",
                )?;
            }
            outcomes.insert(lost, &r.name);
            worst = worst.max(r.transfer);
        }
        let mut retained = kept;
        let local = if retained.remove(ELF) {
            items[ELF][0].len()
        } else {
            0
        };
        report[name] = json!({
            "retained": retained, "retained_bytes": cost(items,&retained),
            "local_elf_bytes": local, "worst_transfer": worst, "routes": outcomes
        });
        if name == profile {
            chosen = Some(retained);
        }
    }
    let chosen = chosen.ok_or("unknown profile")?;
    if let Some(dir) = save {
        export(dir, items, &chosen)?;
    }
    Ok(report)
}

#[test]
#[ignore = "requires Run10 packets and Lean selector"]
fn exact_failover_budget() -> Result<()> {
    let (_, items, selector) = super::tests::inputs()?;
    let cuts = items.keys().copied().collect::<Vec<_>>();
    let mut q = Demand::new(&ORDER.map(String::from), false)?;
    let choices = routes(&q, &items);
    assert!(select(&items, &choices, &selector, &cuts, true, 20364).is_ok());
    let refusal = select(&items, &choices, &selector, &cuts, true, 20363).unwrap_err();
    assert_eq!(refusal.to_string(), "no surviving selection");
    q.omitted = true;
    let choices = routes(&q, &items);
    assert_eq!(choices.len(), 1);
    assert!(select(&items, &choices, &selector, &cuts, true, usize::MAX).is_err());
    Ok(())
}
