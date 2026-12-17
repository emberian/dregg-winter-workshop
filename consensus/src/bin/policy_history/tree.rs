//! Bridge only checked point seals to Proof's interval tree. A supplied plan
//! controls parenthesization and positions, never the authenticated policy.
use super::{parse, read, History, Receiver, Result, ISSUE};
use dreggference_wire::protocol::{
    COURT_WINDOW_SLOTS, DEFAULT_DISPUTE_OPEN_SLOTS, MAX_RECEIPT_FUTURE_SKEW_SLOTS,
};
use serde_json::json;
use std::{fs, path::Path, process::Command};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");

// Run.lean reads decimal Nat. Preserve all 256 bits, in digest byte order.
fn decimal(bytes: [u8; 32]) -> String {
    let mut digits = vec![0u16];
    for byte in bytes {
        let mut carry = u16::from(byte);
        for d in &mut digits {
            carry += *d * 256;
            *d = carry % 10;
            carry /= 10;
        }
        while carry != 0 {
            digits.push(carry % 10);
            carry /= 10;
        }
    }
    digits
        .iter()
        .rev()
        .map(|&d| char::from(b'0' + d as u8))
        .collect()
}

fn balanced(first: usize, end: usize) -> String {
    match end - first {
        0 => "empty".into(),
        1 => first.to_string(),
        _ => {
            let mid = first + (end - first) / 2;
            format!("{},{},+", balanced(first, mid), balanced(mid, end))
        }
    }
}

fn case(h: &History, issued: u64, plan: Option<&str>) -> Result<String> {
    let plan = plan
        .map(str::to_owned)
        .unwrap_or_else(|| balanced(0, h.seals().len() - 1));
    if !plan.split(',').all(|token| {
        matches!(token, "+" | "empty")
            || (!token.is_empty() && token.bytes().all(|b| b.is_ascii_digit()))
    }) {
        return Err("invalid tree plan".into());
    }
    let rows = h
        .seals()
        .map(|(pin, slot, index, window)| format!("{}:{slot}:{index}:{window}", decimal(pin)))
        .collect::<Vec<_>>()
        .join(",");
    Ok(format!("{} {issued} {rows} {plan}", h.through))
}

fn evaluate(input: &[String]) -> Result<Vec<String>> {
    let scratch = tempfile::tempdir()?;
    let cases = scratch.path().join("cases");
    fs::write(&cases, input.join("\n"))?;
    // The imported policy module already defines main. Evaluate the
    // adapter only here, with this caller's capture, outside the library.
    fs::write(
        scratch.path().join("Evaluate.lean"),
        "import Run\n#eval RetentionTree.run\n",
    )?;
    let compiler = Path::new(ROOT).join("compiler");
    let here = Path::new(ROOT).join("../docs/notes/proof-retention");
    let mut answers = Vec::new();
    for (dir, module) in [
        (compiler.as_path(), "PolicyHistory"),
        (here.as_path(), "RetentionTree"),
        (here.as_path(), "Run"),
        (scratch.path(), "Evaluate"),
    ] {
        let mut command = Command::new("lean");
        command
            .current_dir(dir)
            .args(["+leanprover/lean4:v4.37.0-rc2", "-j2"])
            .env("LEAN_PATH", scratch.path())
            .env("LEAN_NUM_THREADS", "2")
            .env("DWW_RETENTION_CASES", &cases);
        if module != "Evaluate" {
            command
                .arg("-o")
                .arg(scratch.path().join(format!("{module}.olean")));
        }
        let output = command.arg(format!("{module}.lean")).output()?;
        let stdout = String::from_utf8(output.stdout)?;
        let stderr = String::from_utf8_lossy(&output.stderr);
        if !output.status.success()
            || [&*stdout, &*stderr]
                .iter()
                .any(|s| s.contains("sorry") || s.contains("warning:"))
        {
            return Err(format!("{module} failed: {stdout}{stderr}").into());
        }
        if module == "Evaluate" {
            answers = stdout.lines().map(str::to_owned).collect();
        }
    }
    if answers.len() != input.len() {
        return Err("unexpected interval tree answer count".into());
    }
    Ok(answers)
}

fn expected(h: &History, issued: u64) -> Result<String> {
    if issued > h.through.saturating_add(MAX_RECEIPT_FUTURE_SKEW_SLOTS) {
        return Ok("future".into());
    }
    let q = h.query(issued)?;
    let (Some(k), Some(mark), Some(live)) = (q.cutoff, q.watermark, q.live) else {
        return Ok("refused".into());
    };
    let keep = mark.saturating_sub(issued) <= DEFAULT_DISPUTE_OPEN_SLOTS + COURT_WINDOW_SLOTS;
    Ok(format!("{k} {mark} {live} {keep}"))
}

fn controls() -> Result<()> {
    let policy = Path::new(ROOT).join("policy");
    let pins: Receiver = parse(&fs::read(policy.join("receiver.json"))?)?;
    let steady = read(&policy.join("fixture/steady.json"))?;
    let extended = read(&policy.join("fixture/extended.json"))?;
    let mut checks = Vec::new();
    let mut refused = 0;
    for (name, doc, other, pair) in [
        ("steady", &steady, &extended, &pins.steady),
        ("extended", &extended, &steady, &pins.extended),
    ] {
        let h = doc.check(pair)?;
        let result = h.query(ISSUE)?;
        let k = result.cutoff.ok_or("incomplete fixture")?;
        for i in [
            0,
            ISSUE,
            k - 1,
            k,
            h.through,
            h.through + 10,
            h.through + 11,
        ] {
            checks.push((case(&h, i, None)?, expected(&h, i)?));
        }
        for plan in ["0", "1", "1,0,+", "0,0,+", "0,1", "0,1,+,0,+", "empty"] {
            checks.push((case(&h, ISSUE, Some(plan))?, "refused".into()));
        }
        for kind in ["omitted", "renumbered", "swapped", "spliced"] {
            let mut bad = doc.clone();
            match kind {
                "swapped" => bad.updates.reverse(),
                "spliced" => bad.updates[0] = other.updates[0].clone(),
                _ => {
                    bad.updates.remove(0);
                    if kind == "renumbered" {
                        bad.updates[0].index -= 1;
                    }
                }
            }
            if bad.check(pair).is_ok() {
                return Err(format!("accepted {kind} capture").into());
            }
            refused += 1;
        }
        eprintln!("{name} issue {ISSUE} {}", serde_json::to_string(&result)?);
    }
    // Synthetic same-slot stress using the two real postimages.
    let mut doc = extended;
    doc.updates[0].slot = doc.updates[1].slot;
    let mut last = doc.updates[1].clone();
    last.index = 3;
    doc.updates.push(last);
    let sample = doc.check(&doc.enroll()?)?;
    if expected(&sample, ISSUE)? != "7600 61030 true true" {
        return Err("same-slot extension lost".into());
    }
    for plan in ["0,1,+,2,+", "0,1,2,+,+"] {
        checks.push((
            case(&sample, ISSUE, Some(plan))?,
            "7600 61030 true true".into(),
        ));
    }
    checks.push((case(&sample, ISSUE, Some("0,2,+"))?, "refused".into()));
    let (_, tail) = sample.split(3)?;
    checks.push((case(&tail, ISSUE, None)?, "refused".into()));
    doc.updates.clear();
    let empty = doc.check(&doc.enroll()?)?;
    checks.push((case(&empty, ISSUE, None)?, "11570 65000 false false".into()));
    let (cases, want): (Vec<_>, Vec<_>) = checks.into_iter().unzip();
    let rows = evaluate(&cases)?;
    for (i, (got, expected)) in rows.iter().zip(&want).enumerate() {
        if got != expected {
            return Err(format!("case {i}: received {got}, expected {expected}").into());
        }
    }
    println!(
        "{} Lean cases passed, {refused} invalid anchored captures refused",
        rows.len()
    );
    Ok(())
}

pub fn run(args: &[String]) -> Result<()> {
    if args.is_empty() {
        return controls();
    }
    let [path, start, end, issue, rest @ ..] = args else {
        return Err(
            "usage: policy-history tree FILE START_PIN END_PIN ISSUED [--plan PLAN]".into(),
        );
    };
    let plan = match rest {
        [] => None,
        [flag, plan] if flag == "--plan" => Some(plan.as_str()),
        _ => return Err("invalid plan arguments".into()),
    };
    let h = read(Path::new(path))?.check(&[start.clone(), end.clone()])?;
    let issued = issue.parse()?;
    let reply = evaluate(&[case(&h, issued, plan)?])?.remove(0);
    if reply != expected(&h, issued)? {
        return Err("interval tree disagrees with flat reduction".into());
    }
    let fields = reply.split_whitespace().collect::<Vec<_>>();
    let [k, clock, live, keep] = fields.as_slice() else {
        return Err(format!("interval tree {reply}").into());
    };
    println!(
        "{}",
        json!({"cutoff":k.parse::<u64>()?, "watermark":clock.parse::<u64>()?,
                             "live":live.parse::<bool>()?, "retain":keep.parse::<bool>()?})
    );
    Ok(())
}

#[test]
#[ignore = "requires the workshop Lean toolchain"]
fn retention_tree_agrees_and_refuses_invalid_captures() {
    controls().unwrap();
}

#[test]
fn seal_is_lossless() {
    assert_eq!(decimal([0; 32]), "0");
    assert_eq!(
        decimal([255; 32]),
        "115792089237316195423570985008687907853269984665640564039457584007913129639935"
    );
}
