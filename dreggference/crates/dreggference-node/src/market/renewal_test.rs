//! Reuse a genuine paid journal from check-market-network, in an isolated
//! pre-withdrawal fork. Never mutate the source authority or its directory.
use super::Result;
use dreggference_sdk::dreggfi_router::{local_market::LocalMarket, ChainShieldedPool};
use dreggference_wire::pool5::{DrgPool5Note, POOL5_RECENT_ROOTS_CAP};
use std::{
    fs,
    io::Write,
    path::PathBuf,
    process::{Command, Stdio},
};

#[test]
#[ignore = "requires DREGG_NETWORK_RUN, VERIFIED_PURCHASE and EARNED_EXIT"]
fn renew_after_root_eviction() -> Result<()> {
    let root = PathBuf::from(std::env::var("DREGG_NETWORK_RUN")?);
    let market = std::env::var("VERIFIED_PURCHASE")?;
    let host = std::env::var("EARNED_EXIT")?;
    let source = root.join("orders/first");
    let work = tempfile::tempdir()?;
    let fork = work.path();
    let ledger = fork.join("ledger");
    let order = fork.join("first");
    fs::create_dir(&order)?;
    for f in ["opening", "operator.pin", "funded.pin", "funded.bin"] {
        fs::copy(source.join(f), order.join(f))?;
    }
    let pin: [u8; 32] = fs::read(order.join("funded.pin"))?
        .try_into()
        .map_err(|_| "pin size")?;
    let pool = ChainShieldedPool::reopen_ledger(&fs::read(order.join("funded.bin"))?, pin)?;
    let original_root = pool.current_root();
    let mut candidate = pool.clone();
    assert_eq!(LocalMarket::open(&ledger)?.commit(pool)?, pin);
    let operator = fs::read(order.join("operator.pin"))?;
    let first_key = fs::read_to_string(root.join("a/provider"))?;
    let is_a =
        first_key.split_whitespace().nth(1) == Some(bs58::encode(operator).into_string().as_str());
    let (worker, rate, state) = if is_a {
        ("43", "3", "a")
    } else {
        ("45", "4", "b")
    };
    let collect = || {
        Command::new(&market)
            .env("DREGG_MARKET_ROOT", &ledger)
            .env("DREGG_OPERATOR_DIR", root.join(state))
            .env("DREGG_LOCAL_WORKER", worker)
            .arg("--collect")
            .arg(&order)
            .args(["3", rate, "1", &bs58::encode(pin).into_string()])
            .output()
    };
    let withdraw = |authority: &[u8]| -> Result<_> {
        let mut child = Command::new(&host)
            .env("DREGG_MARKET_ROOT", &ledger)
            .env("DREGG_LOCAL_WORKER", worker)
            .arg("--withdraw")
            .arg(order.join("exit"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        child.stdin.take().unwrap().write_all(authority)?;
        Ok(child.wait_with_output()?)
    };
    let initial = collect()?;
    assert!(
        initial.status.success(),
        "{}",
        String::from_utf8_lossy(&initial.stderr)
    );
    assert_eq!(initial.stdout.len(), 72);
    let prior = fs::read(order.join("exit/claim.bin"))?;
    for n in 0..POOL5_RECENT_ROOTS_CAP + 1 {
        let mut salt = [0u8; 24];
        salt[..8].copy_from_slice(&(n as u64).to_le_bytes());
        candidate
            .deposit_note(DrgPool5Note::standard([19; 32], 1, [20; 32], salt))
            .map_err(|e| format!("{e:?}"))?;
    }
    assert!(!candidate.is_known_root(&original_root));
    let moved = LocalMarket::open(&ledger)?.commit(candidate)?;
    assert!(!withdraw(&initial.stdout)?.status.success());
    assert_eq!(LocalMarket::open(&ledger)?.pin(), Some(moved));
    let renewed = collect()?;
    assert!(
        renewed.status.success(),
        "{}",
        String::from_utf8_lossy(&renewed.stderr)
    );
    assert_eq!(&renewed.stdout[..32], moved);
    assert_eq!(&renewed.stdout[32..], &initial.stdout[32..]);
    assert_eq!(fs::read(order.join("exit/claim.bin"))?, prior);
    assert!(!withdraw(&initial.stdout)?.status.success());
    let paid = withdraw(&renewed.stdout)?;
    assert!(
        paid.status.success(),
        "{}",
        String::from_utf8_lossy(&paid.stderr)
    );
    assert_eq!(paid.stdout, withdraw(&renewed.stdout)?.stdout);
    assert_eq!(
        LocalMarket::open(&ledger)?.pin().unwrap().as_slice(),
        paid.stdout
    );
    Ok(())
}
