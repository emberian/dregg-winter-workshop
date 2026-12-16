//! Replay a completed paid network run from its funding snapshot. No buyer
//! directory is present on this fork until the worker has finished collecting.
use super::super::{
    codec, funding_peer::Observation, payout, payout_apply, LocalMarket, ReservationRequest,
    Result, QUOTE,
};
use dreggference_sdk::dreggfi_router::ChainShieldedPool;
use dreggference_wire::pool5::{DrgPool5Note, POOL5_RECENT_ROOTS_CAP};
use std::{
    env, fs,
    io::{BufRead, BufReader, Write},
    os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    time::{Duration, Instant},
};

struct Server(Child);

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn copy_private(source: &Path, target: &Path, name: &str) -> Result<()> {
    let path = source.join(name);
    if !path.symlink_metadata()?.is_file() {
        return Err("expected a regular fixture file".into());
    }
    fs::File::options()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(target.join(name))?
        .write_all(&fs::read(path)?)?;
    Ok(())
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Full,
    Compact,
}

// Measure the actual signed fetch path on this exact host. A smaller local
// output directory alone would not establish a smaller network transfer.
fn fetch_size(
    mode: Mode,
    ledger: &Path,
    operator: &Path,
    leaf: [u8; 32],
    head: [u8; 32],
) -> Result<usize> {
    use super::{decode, handle, operator_claim, signed, ReceiptPqKey, Reply, Request};
    let payment = operator_claim::recover(operator, leaf, 1)?;
    let fetch = |key: &ReceiptPqKey, wire: &[u8], request_mode: Mode| -> Result<Vec<u8>> {
        let request = match request_mode {
            Mode::Full => Request::Fetch { payment: wire },
            Mode::Compact => Request::CompactFetch { payment: wire },
        };
        let packet = signed(key, [7; 32], leaf, &bincode::serialize(&request)?)?;
        handle(ledger, [7; 32], &packet, mode == Mode::Compact)
    };
    let mut wire = payment.wire();
    let reply = fetch(payment.key(), &wire, mode)?;
    assert!(matches!(
        (mode, decode::<Reply<'_>>(&reply)?),
        (Mode::Full, Reply::Active { .. }) | (Mode::Compact, Reply::Compact { .. })
    ));
    if mode == Mode::Compact {
        assert!(
            fetch(payment.key(), &wire, Mode::Full).is_err(),
            "compact host served a full ledger"
        );
    }
    assert!(fetch(&ReceiptPqKey::from_xi(&[71; 32]), &wire, mode).is_err());
    wire[107] ^= 1;
    assert!(fetch(payment.key(), &wire, mode).is_err());
    assert!(LocalMarket::open(ledger)?.pin() == Some(head));
    Ok(reply.len())
}

#[test]
#[ignore = "requires DREGG_NETWORK_RUN from check-market-node paid, VERIFIED_PURCHASE and EARNED_EXIT"]
fn independent_worker_after_departure_and_lost_payout_reply() -> Result<()> {
    replay(Mode::Full)
}

#[test]
#[ignore = "requires DREGG_NETWORK_RUN from check-market-node paid and VERIFIED_PURCHASE"]
fn compact_worker_after_intent_and_host_death() -> Result<()> {
    replay(Mode::Compact)
}

fn replay(mode: Mode) -> Result<()> {
    let run = PathBuf::from(env::var_os("DREGG_NETWORK_RUN").ok_or("missing paid run")?);
    let node = fs::canonicalize(env::var("VERIFIED_PURCHASE")?)?;
    let (host_cmd, client_cmd, prefix, exit) = match mode {
        Mode::Full => (
            "payout-host",
            "payout",
            "payout",
            Some(fs::canonicalize(env::var("EARNED_EXIT")?)?),
        ),
        Mode::Compact => ("compact-payout-host", "compact-payout", "compact", None),
    };
    let work = tempfile::tempdir()?;
    fs::set_permissions(work.path(), fs::Permissions::from_mode(0o700))?;
    let ledger = work.path().join("ledger");
    let state = work.path().join("payout-host");
    let operator = work.path().join("operator");
    let order = work.path().join("order");
    let original = run.join("host/order");
    let source = run.join("operator/state");
    let mut jobs = fs::read_dir(source.join("jobs"))?;
    let job = jobs.next().ok_or("no paid worker job")??.path();
    assert!(jobs.next().is_none(), "expected one paid job");
    let saved = fs::read(job.join("claim.opening"))?;
    let reservation = ReservationRequest::from_bytes(saved.get(56..).ok_or("short opening")?)?;
    let leaf = bs58::encode(reservation.leaf).into_string();
    assert!(job == source.join("jobs").join(&leaf));
    let target = operator.join("jobs").join(&leaf);
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&target)?;
    copy_private(&source, &operator, "operator.key")?;
    for file in ["claim.opening", "worker", "worker.frontier"] {
        copy_private(&job, &target, file)?;
    }
    let pin: [u8; 32] = fs::read(original.join("funded.pin"))?
        .try_into()
        .map_err(|_| "pin size")?;
    let mut pool = ChainShieldedPool::reopen_ledger(&fs::read(original.join("funded.bin"))?, pin)?;
    let observed = format!("observed-{leaf}");
    let host = run.join("host/ledger");
    let observation: Observation = bincode::deserialize(&fs::read(host.join(&observed))?)?;
    assert!(observation.pin == pin && observation.leaf == reservation.leaf);
    assert!(LocalMarket::open(&ledger)?.commit(pool.clone())? == pin);
    copy_private(&host, &ledger, &observed)?;
    let buyer = codec::read_opening(&original, 3, 3, 500)?.0.buyer;
    payout::register(&ledger, &observation, &reservation, &buyer)?;

    let size = |which, head| fetch_size(which, &ledger, &operator, reservation.leaf, head);
    let initial = size(mode, pin)?;
    let full_initial = if mode == Mode::Compact {
        size(Mode::Full, pin)?
    } else {
        initial
    };
    let old = pool.current_root();
    for n in 0..=POOL5_RECENT_ROOTS_CAP {
        let mut salt = [0; 24];
        salt[..8].copy_from_slice(&(n as u64).to_le_bytes());
        pool.deposit_note(DrgPool5Note::standard([19; 32], 1, [20; 32], salt))
            .map_err(|e| format!("{e:?}"))?;
    }
    assert!(!pool.is_known_root(&old));
    let before = pool.vault_balance(&QUOTE);
    let moved = LocalMarket::open(&ledger)?.commit(pool)?;
    if mode == Mode::Compact {
        let full = size(Mode::Full, moved)?;
        let compact = size(mode, moved)?;
        eprintln!("Fetch reply bytes after {} more deposits, full {full_initial} -> {full}, compact {initial} -> {compact}", POOL5_RECENT_ROOTS_CAP + 1);
        assert!(full > full_initial && initial < full_initial && compact < full);
        assert!(
            initial <= 4300 && compact <= 4300,
            "compact reply exceeded budget"
        );
    }
    let command = |dir: &Path| {
        let mut cmd = Command::new(&node);
        cmd.env_clear()
            .env("DSIG_THREADS", "2")
            .env("RAYON_NUM_THREADS", "2")
            .current_dir(dir)
            .stdin(Stdio::null());
        cmd
    };
    let mut server = Server(
        command(work.path())
            .env("DREGG_MARKET_ROOT", &ledger)
            .env("DREGG_CUT_PAYOUT_COMMIT", "1")
            .args([host_cmd, "127.0.0.1:0"])
            .arg(&state)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()?,
    );
    let start = Instant::now();
    while !state.join("provider").is_file() {
        if server.0.try_wait()?.is_some() || start.elapsed() > Duration::from_secs(10) {
            return Err("payout host failed to start".into());
        }
        std::thread::sleep(Duration::from_millis(25));
    }
    copy_private(&state, &operator, "provider")?;
    let worker = |root: &Path, tick: &str| {
        let mut c = command(root);
        if let Some(exit) = &exit {
            c.env("EARNED_EXIT", exit);
        }
        c.env("DREGG_LOCAL_WORKER", "43")
            .arg(client_cmd)
            .arg(root)
            .args([&leaf, tick])
            .arg(root.join("provider"));
        c
    };
    let collect_from = |root: &Path, tick: &str| worker(root, tick).output();
    let collect = |tick: &str| collect_from(&operator, tick);
    let wrong = collect("2")?;
    assert!(!wrong.status.success() && wrong.stdout.is_empty());
    {
        let market = LocalMarket::open(&ledger)?;
        assert!(market.pin() == Some(moved) && market.first_spend(observation.nf)?.is_none());
    }
    let suffix = if mode == Mode::Compact { "-1" } else { "" };
    let attempt = target.join(format!(
        "{prefix}-{}{suffix}",
        bs58::encode(moved).into_string()
    ));
    let saved = if mode == Mode::Compact {
        let cut = worker(&operator, "1")
            .env("DREGG_CUT_PAYOUT_INTENT", "1")
            .output()?;
        assert_eq!(
            cut.status.code(),
            Some(76),
            "{}",
            String::from_utf8_lossy(&cut.stderr)
        );
        assert!(cut.stdout.is_empty());
        assert_eq!(LocalMarket::open(&ledger)?.pin(), Some(moved));
        let mut names = fs::read_dir(&attempt)?
            .map(|e| e.unwrap().file_name())
            .collect::<Vec<_>>();
        names.sort();
        assert_eq!(names, ["claim.bin", "claim.tag", "spend.bin"]);
        let claim = fs::read(attempt.join("claim.bin"))?;
        let spend = fs::read(attempt.join("spend.bin"))?;
        // Neither a fresh signature over the wrong effect nor an old
        // predecessor authorizes publication, even with two valid proofs.
        {
            use super::{decode, handle, operator_claim, signed, Reply, Request};
            let worker = operator_claim::recover(&operator, reservation.leaf, 1)?;
            let submit = |base| -> Result<Vec<u8>> {
                let encoded = bincode::serialize(&Request::CompactSubmit {
                    payment: &worker.wire(),
                    base,
                    effect: [0; 32],
                    due: 3,
                    claim: &claim,
                    spend: &spend,
                })?;
                let packet = signed(worker.key(), [19; 32], reservation.leaf, &encoded)?;
                handle(&ledger, [19; 32], &packet, true)
            };
            assert!(matches!(decode::<Reply<'_>>(&submit(pin)?)?, Reply::Moved));
            let err = submit(moved).unwrap_err();
            assert!(err.to_string().contains("disagree on transition"), "{err}");
            assert_eq!(LocalMarket::open(&ledger)?.pin(), Some(moved));
        }
        Some((claim, spend))
    } else {
        None
    };
    let lost = collect("1")?;
    assert!(!lost.status.success() && lost.stdout.is_empty());
    let terminal = {
        let market = LocalMarket::open(&ledger)?;
        let accepted = market.first_spend(observation.nf)?.ok_or_else(|| {
            format!(
                "missing commit after lost reply, operator diagnostics {}",
                String::from_utf8_lossy(&lost.stderr)
            )
        })?;
        assert!(market.pin() == Some(accepted) && market.predecessor(accepted)? == Some(moved));
        assert_eq!(market.pool().unwrap().vault_balance(&QUOTE), before - 3);
        accepted
    };
    assert_eq!(server.0.wait()?.code(), Some(75));
    // The candidate is valid for exactly this predecessor. Verify that the
    // host rejects altered proof bytes without mutating the input snapshot.

    let claim = fs::read(attempt.join("claim.bin"))?;
    let mut spend = fs::read(attempt.join("spend.bin"))?;
    if let Some((before_claim, before_spend)) = saved {
        assert!(
            claim == before_claim && spend == before_spend,
            "attempt changed after restart"
        );
    }
    let prior = LocalMarket::open(&ledger)?.snapshot(moved)?;
    spend[200] ^= 1;
    assert!(payout_apply::apply(prior.clone(), observation.nf, 3, &claim, &spend).is_err());
    assert!(prior.export_ledger()?.1 == moved);
    spend[200] ^= 1;
    assert!(payout_apply::apply(prior.clone(), observation.nf, 4, &claim, &spend).is_err());
    assert!(prior.export_ledger()?.1 == moved);
    assert!(payout_apply::apply(prior, observation.nf, 3, &claim, &spend)?.1 == terminal);
    // Start a different process with the same pinned endpoint and no buyer.
    let mut restarted = Server(
        command(work.path())
            .env("DREGG_MARKET_ROOT", &ledger)
            .args([host_cmd, "127.0.0.1:0"])
            .arg(&state)
            .stdout(Stdio::null())
            .stderr(Stdio::piped())
            .spawn()?,
    );
    let mut ready = String::new();
    BufReader::new(restarted.0.stderr.take().unwrap()).read_line(&mut ready)?;
    assert!(ready.starts_with("Payout peer ready"));
    // Move the head again before retry. Returning the current pin would
    // otherwise look exactly like retrieving the original payout receipt.
    let later = {
        let mut market = LocalMarket::open(&ledger)?;
        let mut pool = market.pool().unwrap().clone();
        pool.deposit_note(DrgPool5Note::standard([19; 32], 1, [20; 32], [99; 24]))
            .map_err(|e| format!("{e:?}"))?;
        assert_eq!(pool.vault_balance(&QUOTE), before - 3);
        market.commit(pool)?
    };
    assert!(later != terminal);
    let wrong = collect("2")?;
    assert!(!wrong.status.success() && wrong.stdout.is_empty());

    // Reopen fresh worker directories against the same ledger after a
    // lost ACK. Keep the original paid journal and identity in each copy
    // and vary only the evidence of the prior withdrawal.
    let cold = |name: &str| -> Result<(PathBuf, PathBuf, u64)> {
        let root = work.path().join(name);
        let job = root.join("jobs").join(&leaf);
        let mut bytes = 0;
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&job)?;
        for file in ["operator.key", "provider"] {
            copy_private(&operator, &root, file)?;
            bytes += fs::metadata(root.join(file))?.len();
        }
        for file in ["claim.opening", "worker", "worker.frontier"] {
            copy_private(&target, &job, file)?;
            bytes += fs::metadata(job.join(file))?.len();
        }
        Ok((root, job, bytes))
    };
    let name = if mode == Mode::Full {
        format!("candidate-{}", bs58::encode(terminal).into_string())
    } else {
        let host = LocalMarket::open(&ledger)?;
        let receipt = super::compact::recover(&host, terminal, observation.nf, 3)?;
        format!(
            "compact-intent-{}",
            bs58::encode(receipt.effect).into_string()
        )
    };
    let (compact, compact_job, baseline_bytes) = cold("intent-only")?;
    copy_private(&target, &compact_job, &name)?;
    let intent_bytes = fs::metadata(compact_job.join(&name))?.len();
    assert_eq!(
        intent_bytes,
        dreggference_wire::mldsa44::MLDSA44_SIG_LEN as u64
    );
    let (bulky, bulky_job, _) = cold("attempt-only")?;
    let copied = bulky_job.join(attempt.file_name().unwrap());
    fs::DirBuilder::new().mode(0o700).create(&copied)?;
    let mut attempt_bytes = 0;
    for entry in fs::read_dir(&attempt)? {
        let entry = entry?;
        copy_private(&attempt, &copied, entry.file_name().to_str().unwrap())?;
        attempt_bytes += entry.metadata()?.len();
    }
    assert!(attempt_bytes > intent_bytes);
    let missing = collect_from(&bulky, "1")?;
    assert!(!missing.status.success() && missing.stdout.is_empty());
    assert_eq!(LocalMarket::open(&ledger)?.pin(), Some(later));
    let (damaged, damaged_job, _) = cold("damaged-intent")?;
    let mut changed = fs::read(target.join(&name))?;
    changed[0] ^= 1;
    super::super::close::retain(&damaged_job, &name, &changed)?;
    let invalid = collect_from(&damaged, "1")?;
    assert!(!invalid.status.success() && invalid.stdout.is_empty());
    assert!(String::from_utf8_lossy(&invalid.stderr)
        .contains("spent channel differs from operator candidate"));
    assert_eq!(LocalMarket::open(&ledger)?.pin(), Some(later));
    // Add only the missing signature to the same copy and try again.
    copy_private(&target, &bulky_job, &name)?;
    for root in [&bulky, &compact, &compact] {
        let retry = collect_from(root, "1")?;
        assert!(retry.status.success() && retry.stdout == terminal);
        let market = LocalMarket::open(&ledger)?;
        assert_eq!(market.pin(), Some(later));
        assert_eq!(market.pool().unwrap().vault_balance(&QUOTE), before - 3);
    }
    assert!(!compact_job
        .join(attempt.file_name().unwrap())
        .try_exists()?);
    eprintln!(
        "Payout after ACK loss, {baseline_bytes} B common worker state. \
         Extra {attempt_bytes} B of attempt files or a damaged signature failed. \
         Extra {intent_bytes} B of signed intent recovered the original terminal twice."
    );
    for _ in 0..2 {
        let retry = collect("1")?;
        assert!(
            retry.status.success() && retry.stdout == terminal,
            "retry lost original receipt"
        );
        assert!(LocalMarket::open(&ledger)?.pin() == Some(later));
    }
    drop(restarted);
    assert!(!order.try_exists()?);
    fs::DirBuilder::new().mode(0o700).create(&order)?;
    for file in ["opening", "funded.pin", "funded.bin", "market.pin"] {
        copy_private(&original, &order, file)?;
    }
    let funded = bs58::encode(pin).into_string();
    let balance = |mode: &str| {
        let mut c = command(&order);
        c.env("DREGG_MARKET_ROOT", &ledger)
            .arg(mode)
            .arg(&order)
            .args(["3", "3", "1", &funded]);
        c
    };
    let recovered = balance("recover-balance").output()?;
    assert!(recovered.status.success(), "buyer recovery failed");
    let mut child = balance("balance")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    child.stdin.take().unwrap().write_all(&terminal)?;
    let direct = child.wait_with_output()?;
    assert!(direct.status.success(), "receipt check failed");
    let bill = serde_json::from_slice::<serde_json::Value>(&fs::read(run.join("host/paid.bill"))?)?;
    for output in [recovered, direct] {
        assert!(serde_json::from_slice::<serde_json::Value>(&output.stdout)? == bill);
    }
    assert!(!order.join("exit").try_exists()?);
    assert!(LocalMarket::open(&ledger)?.pin() == Some(later));
    Ok(())
}

/// Recover a single-output claim from the existing two-operator purchase.
/// DREGG_LOCAL_WORKER selects the second order's awarded wallet.
#[test]
#[ignore = "requires DREGG_NETWORK_RUN from check-market-network and selected worker"]
fn exhausted_channel_uses_the_actual_ordered_position() -> Result<()> {
    use super::super::{compact_tree, escrow, tier};
    use dreggference_node::paid_service::compact::{spend, Delivery};
    use panzk_passkey_wasm::pool5::WasmPool5Vault;
    use std::{env, fs, path::PathBuf};
    let run = PathBuf::from(env::var_os("DREGG_NETWORK_RUN").ok_or("missing two-buyer run")?);
    let order = run.join("orders/second");
    let dir = order.join("exit");
    let claim = codec::parse(&fs::read(dir.join("claim.bin"))?)?;
    assert_eq!(claim.stmt.payer_refund_cm, [0; 32]);
    let host = LocalMarket::open(&run.join("ledger"))?;
    let terminal = host.first_spend(claim.stmt.nf)?.ok_or("unspent")?;
    let previous = host.predecessor(terminal)?.ok_or("missing prior")?;
    let pool = host.snapshot(previous)?;
    let closed = host.snapshot(terminal)?;
    drop(host);
    let due = pool
        .vault_balance(&QUOTE)
        .checked_sub(closed.vault_balance(&QUOTE))
        .ok_or("wrong debit")?;
    let (opening, terms) = codec::read_opening(&order, 1, due, 500)?;
    let index = opening.index;
    let leaf = terms
        .channel_note(QUOTE, due, &opening.secret, opening.salt)
        .commitment();
    let witness = compact_tree::witness_for_pool(&pool, index)?;
    let first = pool.tree().len();
    let mut outputs = vec![claim.stmt.payee_proceeds_cm];
    let verify = |out: &[[u8; 32]]| {
        compact_tree::verify(&witness, leaf, index, first, pool.current_root(), out)
    };
    let (_, paths, root) = verify(&outputs)?;
    let cached = fs::read(dir.join("spend.bin"))?;
    let vault = WasmPool5Vault::open(escrow::worker_prf()?, None)?;
    let mut claim = Delivery {
        reserved: due,
        stmt: &claim.stmt,
        proof: &claim.proof,
        envelopes: &claim.envelopes,
        vault: &vault,
        tier: tier(),
    };
    let actual = spend(&claim, due, first, &paths, root, Some(&cached))?;
    assert!(actual == cached);
    for cm in actual[64..160].chunks_exact(32) {
        outputs.push(cm.try_into()?);
    }
    assert_eq!(verify(&outputs)?.2, closed.current_root());
    assert!(spend(&claim, due + 1, first, &paths, root, Some(&cached)).is_err());
    assert!(spend(&claim, due, first + 1, &paths, root, Some(&cached)).is_err());
    claim.reserved += 1;
    assert!(spend(&claim, due, first, &paths, root, Some(&cached)).is_err());
    claim.reserved = due;
    let mut bad = cached;
    bad[0] ^= 1;
    assert!(spend(&claim, due, first, &paths, root, Some(&bad)).is_err());
    Ok(())
}
