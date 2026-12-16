//! Snapshot a real paid encrypted job into isolated local forks. No inference,
//! wallet keys, ledger writes or output files in the source directory.
use super::*;
use dreggference_wire::pool5::{DrgPool5Note, POOL5_RECENT_ROOTS_CAP};
use std::process::{Command, Output, Stdio};

fn call(exe: &Path, role: &str, dir: &Path, market: &Path, pin: &[u8]) -> Result<Output> {
    let mut child = Command::new(exe)
        .env_clear()
        .env("DREGG_MARKET_ROOT", market)
        .env("DREGG_LOCAL_WORKER", escrow::worker_prf()?[0].to_string())
        .env("RAYON_NUM_THREADS", "2")
        .arg(role)
        .arg(dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    child.stdin.take().unwrap().write_all(pin)?;
    Ok(child.wait_with_output()?)
}

fn accepted(reply: Output) -> Vec<u8> {
    assert!(
        reply.status.success(),
        "{}",
        String::from_utf8_lossy(&reply.stderr)
    );
    reply.stdout
}
fn refused(reply: Output) {
    assert_eq!(reply.status.code(), Some(1), "{reply:?}");
    assert!(reply.stdout.is_empty());
}

#[test]
#[ignore = "requires original DREGG_ENCRYPTED_JOB and DREGG_EXIT_PIN plus PRIVATE_PURCHASE and EARNED_EXIT executables"]
fn recover_evicted_encrypted_earnings() -> Result<()> {
    let src = PathBuf::from(env::var_os("DREGG_ENCRYPTED_JOB").unwrap());
    let initial = exact::<72>(File::open(env::var_os("DREGG_EXIT_PIN").unwrap())?)?;
    let due = u64::from_le_bytes(initial[64..].try_into()?);
    let pin = initial[..32].try_into()?;
    let base = ChainShieldedPool::reopen_ledger(&fs::read(src.join("ledger.bin"))?, pin)?;
    let buyer = PathBuf::from(env::var_os("PRIVATE_PURCHASE").unwrap());
    let wallet = PathBuf::from(env::var_os("EARNED_EXIT").unwrap());
    let original = fs::read(src.join("claim.bin"))?;
    let nonce: [u8; 16] = draw_os_bytes().unwrap();
    let tmp = env::temp_dir().join(format!(
        "encrypted-renew-{:032x}",
        u128::from_le_bytes(nonce)
    ));
    fs::DirBuilder::new().mode(0o700).create(&tmp)?;
    let dir = tmp.join("worker");
    fs::create_dir(&dir)?;
    for name in ["claim.pin", "ledger.bin", "claim.bin", "opening", "earned"] {
        fs::copy(src.join(name), dir.join(name))?;
    }
    let market = tmp.join("market");
    let renew = |authority: &[u8]| call(&buyer, "renew", &dir, &market, authority);
    let exit = |authority: &[u8]| call(&wallet, "--withdraw", &dir, &market, authority);
    assert_eq!(LocalMarket::open(&market)?.commit(base.clone())?, pin);
    assert_eq!(accepted(renew(&initial)?), initial);
    assert!(!dir.join("renewed.pin").exists());

    // Neither the other schedule nor a changed price reconstructs the leaf.
    let (o, terms) = opening(&dir)?;
    let other = match terms.max_ticks {
        1..=3 => 5,
        5 => 2,
        _ => panic!("unexpected channel capacity"),
    };
    assert!(codec::read_opening(&dir, other, 2, 500).is_err());
    assert!(codec::read_opening(&dir, terms.max_ticks, 1, 500).is_err());
    let outputs = 1 + usize::from(due < terms.registered_amount().unwrap());
    assert_eq!(codec::parse(&original)?.envelopes.len(), outputs);

    // A cryptographically valid lower tick can reuse the channel but
    // must never silently replace the independently retained amount.
    let earned = fs::read(dir.join("earned"))?;
    let voucher = TabTickFrame::from_wire_bytes(&earned).unwrap();
    let prior = dreggference_wire::pool5_payword::payword_step_ts12(
        &terms.chan_domain(),
        &voucher.preimage,
    );
    let mut lower = Vec::new();
    codec::write_claim(
        o.prove(terms, u64::from(voucher.tick - 1), prior)?,
        &mut lower,
    )?;
    fs::write(dir.join("claim.bin"), lower)?;
    refused(renew(&initial)?);
    fs::write(dir.join("claim.bin"), &original)?;

    // Timeout is an actual buyer-authorized proof on a separate test fork.
    let refund = tmp.join("timeout");
    let mut fork = base.clone();
    let (refund_opening, terms) = opening(&dir)?;
    let claim = refund_opening.prove(terms, 0, terms.pay_root)?;
    assert_eq!(claim.stmt.nf.as_slice(), &initial[32..64]);
    fork.settle_payword(
        &claim.stmt,
        &claim.proof,
        tier(),
        500,
        [79; 32],
        [80; 32],
        claim.envelopes,
    )
    .map_err(|e| format!("{e:?}"))?;
    LocalMarket::open(&refund)?.commit(base.clone())?;
    let refunded = LocalMarket::open(&refund)?.commit(fork)?;
    refused(call(&buyer, "renew", &dir, &refund, &initial)?);
    refused(call(&wallet, "--withdraw", &dir, &refund, &initial)?);
    assert_eq!(LocalMarket::open(&refund)?.pin(), Some(refunded));

    let mut pool = base.clone();
    for i in 0..=POOL5_RECENT_ROOTS_CAP {
        let mut salt = [0; 24];
        salt[..8].copy_from_slice(&(i as u64).to_le_bytes());
        pool.deposit_note(DrgPool5Note::standard([19; 32], 1, [20; 32], salt))
            .map_err(|e| format!("{e:?}"))?;
    }
    assert!(!pool.is_known_root(&base.current_root()));
    let moved = LocalMarket::open(&market)?.commit(pool)?;
    refused(exit(&initial)?);
    for i in [0, 32, 64] {
        let mut wrong = initial;
        wrong[i] ^= 1;
        refused(renew(&wrong)?);
    }
    assert!(!dir.join("renewed.pin").exists());
    let busy = File::open(dir.join("exit.lock"))?;
    busy.try_lock()?;
    refused(renew(&initial)?);
    drop(busy);
    assert!(!dir.join("renewed.pin").exists());
    let t = std::time::Instant::now();
    let refreshed = accepted(renew(&initial)?);
    let proof_time = t.elapsed();
    assert_eq!(refreshed.len(), 72);
    assert_eq!(&refreshed[..32], moved);
    assert_eq!(&refreshed[32..], &initial[32..]);
    assert_eq!(fs::read(dir.join("claim.bin"))?, original);
    let saved = package(&dir, moved).join("claim.bin");
    let bytes = fs::read(&saved)?;
    assert_eq!(codec::parse(&bytes)?.envelopes.len(), outputs);
    // Cut after package sync but before pointer publication.
    fs::remove_file(dir.join("renewed.pin"))?;
    assert_eq!(accepted(renew(&initial)?), refreshed);
    assert_eq!(fs::read(&saved)?, bytes);
    let retry = std::time::Instant::now();
    assert_eq!(accepted(renew(&initial)?), refreshed);
    let retry_time = retry.elapsed();
    for file in [
        dir.join("renewed.pin"),
        package(&dir, moved).join("claim.pin"),
        package(&dir, moved).join("ledger.bin"),
        saved.clone(),
    ] {
        let intact = fs::read(&file)?;
        fs::write(&file, &intact[..intact.len() - 1])?;
        refused(renew(&initial)?);
        fs::write(&file, intact)?;
    }
    let mut bad = bytes.clone();
    *bad.last_mut().unwrap() ^= 1;
    fs::write(&saved, bad)?;
    refused(renew(&initial)?);
    refused(exit(&refreshed)?);
    fs::write(&saved, &bytes)?;
    refused(exit(&initial)?);
    assert_eq!(LocalMarket::open(&market)?.pin(), Some(moved));
    // A second eviction must choose the latest eligible path and keep
    // the first renewal immutable. Use the original authority both times.
    let mut again = LocalMarket::open(&market)?.pool().unwrap().clone();
    for i in 0..=POOL5_RECENT_ROOTS_CAP {
        let mut salt = [1; 24];
        salt[..8].copy_from_slice(&(i as u64).to_le_bytes());
        again
            .deposit_note(DrgPool5Note::standard([19; 32], 1, [20; 32], salt))
            .map_err(|e| format!("{e:?}"))?;
    }
    let newer = LocalMarket::open(&market)?.commit(again)?;
    let second = accepted(renew(&initial)?);
    assert_eq!(&second[..32], newer);
    assert_eq!(&second[32..], &initial[32..]);
    assert_eq!(fs::read(&saved)?, bytes);
    refused(exit(&refreshed)?);
    let refreshed = second;
    let cut = call(&wallet, "--cut", &dir, &market, &refreshed)?;
    assert_eq!(
        cut.status.code(),
        Some(75),
        "{}",
        String::from_utf8_lossy(&cut.stderr)
    );
    assert_eq!(cut.stdout.len(), 32);
    let terminal = accepted(exit(&refreshed)?);
    assert_eq!(terminal, cut.stdout);
    assert_eq!(terminal, accepted(exit(&refreshed)?));
    refused(renew(&initial)?);
    let head = LocalMarket::open(&market)?;
    assert_eq!(head.pin().unwrap().as_slice(), terminal);
    assert_eq!(
        head.pool().unwrap().vault_balance(&QUOTE),
        base.vault_balance(&QUOTE) - due
    );
    eprintln!("renewal {:?}, retry {:?}, {} → {} bytes; two rounds of {} deposits, {} earned once, timeout fork refused",
              proof_time,retry_time,original.len(),bytes.len(),POOL5_RECENT_ROOTS_CAP+1,due);
    drop(head);
    fs::remove_dir_all(tmp)?;
    Ok(())
}
