//! Reporting for the public math fixtures. Search timings are local and
//! include all failed attempts. No optimizer metrics enter a receipt.
use panzk_zkvm::zolean::{ZoleanCert, ZoleanError, search::Search};
use std::io::Write;
use std::path::PathBuf;

pub fn trial(s: &mut Search, label: &str, make: impl FnOnce() -> Result<ZoleanCert, ZoleanError>) {
    match s.consider(label, make) {
        Ok(c) => println!(
            "{label}: {} bytes, produce {:?}, median verify {:?}",
            c.bytes, c.produce, c.verify
        ),
        Err(e) => println!("{label}: rejected {e:?}"),
    }
}

pub fn finish(s: Search, out: Option<PathBuf>) {
    let setting = |key: &str, default: u64| {
        std::env::var(key).map_or(default, |v| {
            v.parse::<u64>().expect("expected unsigned integer")
        })
    };
    let checks = setting("PANZK_CHECKS", 1000);
    let transport = setting("PANZK_NS_PER_BYTE", 0);
    let best = s.best_receipt(transport).expect("no verified candidate");
    let plan = s.best_plan(checks, transport).unwrap();
    println!(
        "{} trials in {:?}, frontier {:?}, plan for {checks} checks: {}, deliver: {} ({} ns/B)",
        s.attempts(),
        s.elapsed(),
        s.frontier()
            .iter()
            .map(|c| c.label.as_str())
            .collect::<Vec<_>>(),
        plan.label,
        best.label,
        transport
    );
    s.claim().verify(&best.receipt).unwrap();
    let mut other = s.claim().clone();
    other.goal[0] ^= 1;
    assert!(other.verify(&best.receipt).is_err());
    let mut other = s.claim().clone();
    other.root[0] ^= 1;
    assert!(other.verify(&best.receipt).is_err());
    let mut other = s.claim().clone();
    other.budgets.clear();
    assert!(other.verify(&best.receipt).is_err());
    if let Some(path) = out {
        let mut f = std::fs::File::create_new(&path).unwrap();
        f.write_all(&best.receipt).unwrap();
        drop(f);
        s.claim().verify(&std::fs::read(path).unwrap()).unwrap();
    }
}

pub fn verify(claim: &panzk_zkvm::zolean::search::Claim, path: PathBuf) {
    let bytes = std::fs::read(path).expect("read receipt");
    let now = std::time::Instant::now();
    claim
        .verify(&bytes)
        .expect("receipt does not establish the requested claim");
    println!(
        "Verified {:?} receipt ({} bytes) in {:?}",
        claim.domain,
        bytes.len(),
        now.elapsed()
    );
    // Only the independently supplied, already checked request defines
    // the admission list. Never construct it from a submitted receipt.
    for budget in &claim.budgets {
        println!(
            "admit {} {}",
            claim.profile.id(),
            identity::hex(&identity::permit(claim, budget))
        );
    }
}

#[path = "../repository/identity.rs"]
mod identity;
