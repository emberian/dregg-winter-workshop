//! Offline rehearsal of one ETH claim. No RPC, file, key or clock access.
//! Rust dispatches the actual compiled programs against hypothetical answers.
use dreggference_lease::program;
use program::WorkerOp::{self, *};

#[derive(Clone, Copy, PartialEq)]
enum Role {
    Worker,
    Relay,
}

// A rehearsal that says "recorded" also requires somewhere to retain
// the settlement result. Only the worker writes its own journal marker.
fn needs(role: Role, op: WorkerOp) -> Option<&'static [&'static str]> {
    Some(match op {
        Finished if role == Role::Worker => &["journal"],
        ReadClaim if role == Role::Relay => &["expected_hash", "journal", "wire"],
        Early | Earned | Claim | ReadClaim => &["journal"],
        Pin | Latest | PinsMatch | Receipt | Known | NonceMatches | LatestMargin | PaidSafe
        | Capacity | Estimate => &["chain"],
        VerifyVoucher => &["voucher"],
        Broadcast => &["submit"],
        Settled | PersistClaim => &["write"],
        CanSelect => &["policy"],
        Sign | RestoreWire => &["signer"],
        Finished | ExpiredUnpaid | OpenForRetry | HasWire | ExactWire | Wait | Succeeded
        | Margin => &[],
        // Provisional and expired cases have no device model here.
        _ => return None,
    })
}

fn walk(
    role: Role,
    available: &[&str],
    answer: impl Fn(WorkerOp, usize) -> Option<bool>,
) -> (String, Vec<WorkerOp>) {
    let mut path = vec![];
    let mut call = |op: WorkerOp| {
        let required = needs(role, op).ok_or_else(|| format!("unclassified {}", op.name()))?;
        let missing: Vec<_> = required
            .iter()
            .copied()
            .filter(|d| !available.contains(d))
            .collect();
        if !missing.is_empty() {
            return Err(format!("{} needs {}", op.name(), missing.join(",")));
        }
        let visit = path.iter().filter(|&&p| p == op).count();
        let reply = answer(op, visit).ok_or_else(|| format!("unknown {}", op.name()))?;
        path.push(op);
        Ok(reply)
    };
    let status = match role {
        Role::Worker => program::worker(&mut call),
        Role::Relay => program::relay(|op| call(op.into())),
    };
    let report = match status {
        Ok(true) if path.last() == Some(&Settled) => "recorded".into(),
        Ok(_) => "no record".into(),
        Err(reason) => reason,
    };
    (report, path)
}

#[test]
fn rehearse_missing_devices() {
    use Role::*;
    let laptop = [
        "chain",
        "voucher",
        "journal",
        "write",
        "policy",
        "expected_hash",
        "wire",
    ];
    let mut online = laptop.to_vec();
    online.push("submit");
    type Case<'a> = (&'a str, Role, bool, Option<bool>, &'a [&'a str], &'a str);
    let cases: [Case<'_>; 7] = [
        (
            "worker before selection",
            Worker,
            false,
            Some(false),
            &online,
            "sign needs signer",
        ),
        (
            "relay before selection",
            Relay,
            false,
            Some(false),
            &online,
            "no record",
        ),
        (
            "relay after export",
            Relay,
            true,
            Some(false),
            &online,
            "recorded",
        ),
        (
            "lost independent pin",
            Relay,
            true,
            Some(true),
            &["chain", "voucher", "journal", "write", "policy", "wire"],
            "readClaim needs expected_hash",
        ),
        (
            "no RPC answer",
            Relay,
            true,
            None,
            &online,
            "unknown receipt",
        ),
        (
            "no receipt or submitter",
            Relay,
            true,
            Some(false),
            &laptop,
            "broadcast needs submit",
        ),
        (
            "receipt already present",
            Relay,
            true,
            Some(true),
            &laptop,
            "recorded",
        ),
    ];
    for (title, role, selected, receipt, devices, expected) in cases {
        // A safely opened, unexpired lease. A successful broadcast here
        // leads to a receipt on the next probe.
        let (status, path) = walk(role, devices, |op, visit| match (op, visit) {
            (Finished | Early | ExpiredUnpaid | Known, 0) => Some(false),
            (Claim, 0) => Some(selected),
            (Receipt, 0) => receipt,
            (Receipt, 1) => Some(true),
            (
                Earned | Pin | Latest | VerifyVoucher | PinsMatch | ReadClaim | OpenForRetry
                | NonceMatches | LatestMargin | HasWire | ExactWire | Broadcast | Wait | Succeeded
                | PaidSafe | Settled | CanSelect | Capacity | Estimate | Margin | Sign
                | PersistClaim,
                0,
            ) => Some(true),
            _ => None,
        });
        let broadcasts = path.iter().filter(|&&op| op == Broadcast).count();
        println!("{title:<27} {status:<25} broadcasts={broadcasts}");
        assert_eq!(status, expected);
        assert_eq!(broadcasts, usize::from(title == "relay after export"));
        if status == "recorded" {
            assert!(path.ends_with(&[Succeeded, PaidSafe, Settled]));
        }
    }
    assert_eq!(walk(Worker, &laptop, |_, _| Some(true)).0, "no record");
    assert_eq!(walk(Worker, &[], |_, _| None).0, "finished needs journal");
    let absent = walk(Relay, &laptop[..5], |op, _| Some(op != Finished));
    assert_eq!(absent.0, "readClaim needs expected_hash,wire");
    let unsupported = walk(Worker, &laptop, |op, _| Some(op != Finished));
    assert_eq!(unsupported.0, "unclassified confirmEarly");
}
