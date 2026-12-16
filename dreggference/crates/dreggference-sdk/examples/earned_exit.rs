//! Exit a paid local D12 purchase after the buyer and prover have gone.
//! --fixture NEW_DIR runs independent funding, claim and exit processes.
//! --withdraw DIR reads the current claim package. For renewed shared
//! claims the immutable inputs live under renewal-<base58 checkpoint>.
//! Recovery outputs and locks stay at DIR. On stdin supply the trusted
//! pre-claim checkpoint pin (32), channel nullifier (32), and earned quote
//! (u64 LE). Keep the returned 32-byte final ledger pin separately.
//! DREGG_MARKET_ROOT selects an ordered shared host. In this mode --cut
//! commits after wallet confirmation and then loses the local reply. On a
//! standalone directory --cut stops after ACK before terminal publication.
//! Copying a directory does not confer finality.
#[path = "earned_exit/fund.rs"]
mod fund;
#[path = "earned_exit/wallet.rs"]
mod wallet;

use dreggference_sdk::dreggfi_router::{
    ledger::MAX_LEDGER_BYTES, local_market::LocalMarket, AuctionDelivery, ChainDomain,
    ChainShieldedPool as Pool,
};
use dreggference_wire::{
    pool5::{pool5_spend_binding, Pool5SpendPublic},
    pool5_joinsplit::pool5_joinsplit_memo_hash,
    pool5_payword::{Pool5PayWordChannelTerms as Terms, PAYWORD_SETTLE_MODE_TICKS},
};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use panzk_passkey_wasm::pool5::{verify_pool5_proof, Pool5DepthMode};
use std::{
    env,
    fs::{self, File},
    io::{Read, Write},
    os::unix::fs::{DirBuilderExt, OpenOptionsExt},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::Instant,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Word = [u8; 32];
const QUOTE: Word = [9; 32];
const MAX_PROOF: usize = 16 << 20;

// Pinned local exit destination independent of the submitted proof.
fn destination() -> Word {
    pool5_spend_binding(&[1; 32], &[3; 32], &[81; 32], &[82; 32], 0, &[0; 32])
}
fn tier() -> SolanaSecurityTier {
    if env::var("DREGG_AUCTION_TIER").as_deref() == Ok("Standard128") {
        SolanaSecurityTier::Standard128
    } else {
        SolanaSecurityTier::Everyday80
    }
}
fn fixed<const N: usize>(src: &mut impl Read) -> Result<[u8; N]> {
    let mut b = [0; N];
    src.read_exact(&mut b)?;
    Ok(b)
}
// Both offsets refer to the append surface just before this claim.
// A later withdrawal can add leaves without adding discovery frames.
fn delivery(pool: &Pool, hash: Word) -> Result<Vec<u8>> {
    let memo = u32::try_from(pool.published_memos().len())?;
    Ok([
        hash.as_slice(),
        &pool.tree().len().to_le_bytes(),
        &memo.to_le_bytes(),
    ]
    .concat())
}
fn bounded(src: impl Read, limit: usize) -> Result<Vec<u8>> {
    let mut bytes = vec![];
    src.take(limit as u64 + 1).read_to_end(&mut bytes)?;
    if bytes.is_empty() || bytes.len() > limit {
        return Err("missing or oversized input".into());
    }
    Ok(bytes)
}
// Stage next to the destination. link(2) exposes only synced contents,
// never replaces an existing file, and fails closed on a conflicting retry.
fn write_new(dir: &Path, name: &str, bytes: &[u8]) -> Result<()> {
    let nonce = dreggference_sdk::dreggfi_router::draw_os_bytes::<16>()
        .map_err(|e| format!("checkpoint entropy: {e:?}"))?;
    let tmp = dir.join(format!(".{name}.{:032x}", u128::from_le_bytes(nonce)));
    let file = File::options()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&tmp)?;
    let target = dir.join(name);
    let publish = || -> Result<()> {
        (&file).write_all(bytes)?;
        file.sync_all()?;
        match fs::hard_link(&tmp, &target) {
            Ok(()) => (),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                if !target.symlink_metadata()?.is_file()
                    || bounded(File::open(&target)?, bytes.len())? != bytes
                {
                    return Err(format!("conflicting immutable {name}").into());
                }
            }
            Err(e) => return Err(e.into()),
        }
        Ok(())
    };
    let result = publish();
    fs::remove_file(tmp)?;
    File::open(dir)?.sync_all()?;
    result
}
fn reopen(path: &Path, pin: Word) -> Result<Pool> {
    let bytes = bounded(File::open(path)?, MAX_LEDGER_BYTES)?;
    let pool = Pool::reopen_ledger(&bytes, pin)?;
    let domain = ChainDomain::Solana {
        cluster_genesis: [2; 32],
        program_id: [1; 32],
        pool_id: [3; 32],
    };
    if pool.chain() != domain {
        return Err("unexpected D12 fixture domain".into());
    }
    Ok(pool)
}
fn launch(
    role: &str,
    dir: &Path,
    input: &[u8],
    capture_error: bool,
) -> Result<std::process::Child> {
    let mut child = Command::new(env::current_exe()?)
        .arg(role)
        .arg(dir)
        .env_clear()
        .env("DSIG_THREADS", "2")
        .env("RAYON_NUM_THREADS", "2")
        .envs(env::var_os("DREGG_AUCTION_TIER").map(|v| ("DREGG_AUCTION_TIER", v)))
        .envs(env::var_os("DREGG_LOCAL_WORKER").map(|v| ("DREGG_LOCAL_WORKER", v)))
        .stdin(Stdio::piped())
        .stderr(if capture_error {
            Stdio::piped()
        } else {
            Stdio::inherit()
        })
        .stdout(Stdio::piped())
        .spawn()?;
    child
        .stdin
        .take()
        .ok_or("missing input pipe")?
        .write_all(input)?;
    Ok(child)
}
fn child(role: &str, dir: &Path, input: &[u8], limit: usize) -> Result<Vec<u8>> {
    let mut child = launch(role, dir, input, false)?;
    let out = bounded(child.stdout.take().ok_or("missing output pipe")?, limit);
    if !child.wait()?.success() {
        return Err(format!("{role} process failed").into());
    }
    out
}
fn fixture(dir: &Path) -> Result<()> {
    fs::DirBuilder::new().mode(0o700).create(dir)?;
    let worker = dir.join("worker");
    fs::DirBuilder::new().mode(0o700).create(&worker)?;
    let trusted = child("--fund", dir, &[], 72)?;
    let claim = child("--prove", &worker, &[], MAX_PROOF)?;
    write_new(dir, "claim.bin", &claim)?;
    // A wrong quote must stop at the worker scan, before expensive proving
    // or any durable output. Only the worker can read its encrypted amount.
    let mut wrong = trusted.clone();
    wrong[64..].copy_from_slice(&2u64.to_le_bytes());
    let refused = launch("--withdraw", dir, &wrong, true)?.wait_with_output()?;
    if refused.status.success()
        || !String::from_utf8_lossy(&refused.stderr).contains("wrong earned quote")
        || !refused.stdout.is_empty()
        || dir.join("settled.bin").try_exists()?
        || dir.join("spend.bin").try_exists()?
        || dir.join("withdrawn.bin").try_exists()?
    {
        return Err("wrong earned amount advanced settlement".into());
    }
    // Stop immediately after the worker confirms the candidate, then lose the first
    // success reply. No retry may replace the exit proof or debit again.
    let cut = launch("--cut", dir, &trusted, false)?.wait_with_output()?;
    if cut.status.code() != Some(75)
        || cut.stdout.len() != 32
        || dir.join("withdrawn.bin").try_exists()?
    {
        return Err("wrong interruption boundary".into());
    }
    let saved = bounded(File::open(dir.join("spend.bin"))?, MAX_PROOF)?;
    let pin = child("--withdraw", dir, &trusted, 32)?;
    let again = child("--withdraw", dir, &trusted, 32)?;
    if pin != cut.stdout
        || pin != again
        || saved != bounded(File::open(dir.join("spend.bin"))?, MAX_PROOF)?
    {
        return Err("retry changed the withdrawal".into());
    }
    eprintln!("recovered after proof save and lost reply, same exit proof and terminal pin");
    let funded = reopen(&dir.join("ledger.bin"), trusted[..32].try_into()?)?;
    let parsed = fund::parse(&claim)?;
    let [a, b] = parsed.envelopes.as_slice() else {
        return Err("expected fixture pair".into());
    };
    let location = delivery(&funded, pool5_joinsplit_memo_hash(&[a, b]))?;
    let buyer = child("--buyer", dir, &[pin.as_slice(), &location].concat(), 8)?;
    if buyer != 136u64.to_le_bytes() {
        return Err("missing buyer refund".into());
    }
    let pool = reopen(
        &dir.join("withdrawn.bin"),
        pin.try_into().map_err(|_| "bad terminal pin")?,
    )?;
    assert_eq!(pool.vault_balance(&QUOTE), 246);
    eprintln!("fresh host confirmed vault 246 and buyer 136 (130 change + 6 refund)");
    Ok(())
}
fn produce(dir: &Path) -> Result<()> {
    let (pool, nf, due) = fund::produce(&dir.join("worker"))?;
    let (bytes, pin) = pool.export_ledger()?;
    write_new(dir, "ledger.bin", &bytes)?;
    let mut out = std::io::stdout().lock();
    out.write_all(&pin)?;
    out.write_all(&nf)?;
    out.write_all(&due.to_le_bytes())?;
    Ok(())
}
// The collector publishes this pointer last, under the same per-exit
// lock as the reader. Never fall back to the original claim when the
// selected package is malformed or incomplete.
fn package_dir(dir: &Path, pin: Word, shared: bool) -> Result<PathBuf> {
    let marker = dir.join("renewed.pin");
    let package = match marker.symlink_metadata() {
        Ok(meta) => {
            if !shared || !meta.is_file() || bounded(File::open(&marker)?, 32)? != pin {
                return Err("stale or invalid renewed claim authority".into());
            }
            let name = solana_address::Address::new_from_array(pin);
            let selected = dir.join(format!("renewal-{name}"));
            if !selected.symlink_metadata()?.is_dir() {
                return Err("invalid renewed claim directory".into());
            }
            for field in ["claim.pin", "ledger.bin", "claim.bin"] {
                if !selected.join(field).symlink_metadata()?.is_file() {
                    return Err("incomplete renewed claim package".into());
                }
            }
            selected
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => dir.to_owned(),
        Err(e) => return Err(e.into()),
    };
    let claim_pin = package.join("claim.pin");
    if claim_pin.try_exists()? {
        if !shared {
            return Err("shared withdrawal requires DREGG_MARKET_ROOT".into());
        }
        if bounded(File::open(&claim_pin)?, 32)? != pin {
            return Err("claim authority differs from ordered checkpoint".into());
        }
    } else if !shared && dir.join("predecessor.pin").try_exists()? {
        return Err("shared withdrawal must reopen its ordered market".into());
    }
    Ok(package)
}

fn withdraw(dir: &Path, cut: bool) -> Result<()> {
    let mut src = std::io::stdin().lock();
    let pin = fixed(&mut src)?;
    let nf: Word = fixed(&mut src)?;
    let due = u64::from_le_bytes(fixed(&mut src)?);
    // Amount comes from the retained job. The receiving wallet must
    // independently open that exact amount before any checkpoint is published.
    if src.read(&mut [0])? != 0 || due == 0 {
        return Err("expected a pinned positive worker claim".into());
    }
    let lock = File::options()
        .write(true)
        .create(true)
        .truncate(false)
        .mode(0o600)
        .open(dir.join("exit.lock"))?;
    lock.try_lock()?;
    let market = env::var_os("DREGG_MARKET_ROOT").map(PathBuf::from);
    let package = package_dir(dir, pin, market.is_some())?;
    let claim_bytes = bounded(File::open(package.join("claim.bin"))?, MAX_PROOF)?;
    let claim = fund::parse(&claim_bytes)?;
    // A racing order can change the wallet spend root. Retain the original
    // claim and authority across attempts and never expose a stale ACK.
    for _ in 0..3 {
        if withdraw_attempt(dir, &package, cut, pin, nf, due, market.as_deref(), &claim)? {
            return Ok(());
        }
        eprintln!("market advanced during withdrawal, preparing against its new head");
    }
    Err("busy market, retry withdrawal with the same claim and authority".into())
}

/// False means an unrelated append moved the head before publication.
#[allow(clippy::too_many_arguments)]
fn withdraw_attempt(
    dir: &Path,
    package: &Path,
    cut: bool,
    pin: Word,
    nf: Word,
    due: u64,
    market: Option<&Path>,
    claim: &fund::Claim,
) -> Result<bool> {
    let funded = reopen(&package.join("ledger.bin"), pin)?;
    let funded_root = funded.current_root();
    let funded_chain = funded.chain();
    // Recheck the ordered predecessor of an already accepted claim, even
    // after another buyer moved the shared head. Release the market lock
    // before proof verification, wallet processes and attempt-file writes.
    let (mut pool, predecessor, prior_terminal) = match market {
        None => (funded, pin, None),
        Some(root) => {
            let host = LocalMarket::open(root)?;
            if !host.contains(pin)? {
                return Err("claim checkpoint is outside the accepted market history".into());
            }
            if let Some(terminal) = host.first_spend(nf)? {
                let parent = host
                    .predecessor(terminal)?
                    .ok_or("no withdrawal predecessor")?;
                (host.snapshot(parent)?, parent, Some(terminal))
            } else {
                (
                    host.pool().ok_or("missing market ledger")?.clone(),
                    host.pin().ok_or("market is empty")?,
                    None,
                )
            }
        }
    };
    let attempt = if market.is_some() {
        // A crash before publication can leave an attempt whose ledger
        // subsequently advanced. Keep each randomized proof with its own
        // root. Never reuse it on a different ordered predecessor.
        let tag: String = predecessor.iter().map(|b| format!("{b:02x}")).collect();
        let attempt = dir.join(format!("attempt-{tag}"));
        if !attempt.try_exists()? {
            if prior_terminal.is_some() {
                return Err("spent channel has no retained withdrawal proof".into());
            }
            fs::DirBuilder::new().mode(0o700).create(&attempt)?;
            File::open(dir)?.sync_all()?;
        }
        if !attempt.symlink_metadata()?.is_dir() {
            return Err("invalid withdrawal attempt".into());
        }
        attempt
    } else {
        dir.to_owned()
    };
    let committed = dir.join("withdrawn.bin").try_exists()?;
    let retained = attempt.join("spend.bin").try_exists()?;
    if (committed || prior_terminal.is_some()) && !retained {
        return Err("terminal ledger missing retained proof".into());
    }
    if committed && market.is_some() && prior_terminal.is_none() {
        return Err("terminal checkpoint missing from accepted history".into());
    }
    let before = pool.vault_balance(&QUOTE);
    let first = pool.tree().len();
    let s = &claim.stmt;
    if s.nf != nf
        || pool.is_nullifier_spent(&nf)
        || s.pool_scope != pool.pool_scope()
        || s.pool_root != funded_root
        || pool.chain() != funded_chain
        || s.settle_mode != PAYWORD_SETTLE_MODE_TICKS
        || s.expiry_slot != 500
        || s.payee_proceeds_cm == [0; 32]
    {
        return Err("claim differs from funded lease or pinned ledger".into());
    }
    let count = 1 + usize::from(s.payer_refund_cm != [0; 32]);
    if claim.envelopes.len() != count || due > before {
        return Err("unexpected settlement amount or deliveries".into());
    }
    let frames = claim
        .envelopes
        .iter()
        .map(Vec::as_slice)
        .collect::<Vec<_>>();
    let hash = pool5_joinsplit_memo_hash(&frames);
    let location = delivery(&pool, hash)?;
    let settle = |host: &mut Pool, recipient| {
        host.settle_payword(
            s,
            &claim.proof,
            tier(),
            450,
            recipient,
            [80; 32],
            claim.envelopes.clone(),
        )
    };
    // Exercise deliberately invalid alternatives in the interruption control.
    // Real withdrawals still verify the claim, spend and receiver confirmation.
    if cut && (settle(&mut pool, [78; 32]).is_ok() || pool.export_ledger()?.1 != predecessor) {
        return Err("unbound settlement destination accepted".into());
    }
    let start = Instant::now();
    let append = settle(&mut pool, [79; 32]).map_err(|e| format!("claim refused: {e:?}"))?;
    if append != (first, count)
        || !pool.is_nullifier_spent(&nf)
        || pool.leaf_commitment(first.into()) != Some(s.payee_proceeds_cm)
        || (count == 2 && pool.leaf_commitment((first + 1).into()) != Some(s.payer_refund_cm))
        || pool.vault_balance(&QUOTE) != before
    {
        return Err("unexpected claim effects".into());
    }
    let (settled, settled_pin) = pool.export_ledger()?;
    let input = [settled_pin.as_slice(), &location, &due.to_le_bytes()].concat();
    let inspect = [input.as_slice(), &settled].concat();
    let expected_nf = child("--inspect", dir, &inspect, 32)?;
    write_new(&attempt, "settled.bin", &settled)?;
    drop(pool);
    eprintln!(
        "D12 claim verified and settled in {:?}, {} ledger bytes",
        start.elapsed(),
        settled.len()
    );
    let mut pool = reopen(&attempt.join("settled.bin"), settled_pin)?;
    // The proof still authenticates, but the funded channel is consumed.
    if cut && (settle(&mut pool, [79; 32]).is_ok() || pool.export_ledger()?.1 != settled_pin) {
        return Err("reopened host accepted a duplicate claim".into());
    }

    let response = if retained {
        bounded(File::open(attempt.join("spend.bin"))?, MAX_PROOF)?
    } else {
        child("--wallet", &attempt, &input, MAX_PROOF)?
    };
    let mut proof = response.as_slice();
    // The wallet returns only nullifiers, outputs and raw proof. The host
    // selects the ledger, binding, asset, price and tier independently.
    let statement = Pool5SpendPublic {
        pool_root: pool.current_root(),
        pool_scope: pool.pool_scope(),
        nf0: fixed(&mut proof)?,
        nf1: fixed(&mut proof)?,
        cm_out: [fixed(&mut proof)?, fixed(&mut proof)?, fixed(&mut proof)?],
        pub_asset: QUOTE,
        pub_out: due,
        binding: destination(),
    };
    if expected_nf != statement.nf0 {
        return Err("worker proof spends another receipt".into());
    }
    let start = Instant::now();
    let verify =
        |stmt| verify_pool5_proof(Pool5DepthMode::ProductionD12, stmt, tier(), tier(), proof);
    verify(&statement)?;
    if cut {
        let mut redirect = statement;
        redirect.binding[0] ^= 1;
        if verify(&redirect).is_ok() {
            return Err("redirected withdrawal accepted".into());
        }
    }
    let balance = before.checked_sub(due).ok_or("vault overdraft")?;
    pool.apply_spend_transition(&statement)
        .map_err(|e| format!("exit refused: {e:?}"))?;
    let (final_bytes, terminal) = pool.export_ledger()?;
    // Check the exact bytes that will be committed, including both spent
    // markers. A replay must leave the entire checkpoint unchanged.
    let mut reopened = Pool::reopen_ledger(&final_bytes, terminal)?;
    if !reopened.is_nullifier_spent(&nf)
        || !reopened.is_nullifier_spent(&statement.nf0)
        || !reopened.is_nullifier_spent(&statement.nf1)
        || reopened.vault_balance(&QUOTE) != balance
        || (cut && reopened.apply_spend_transition(&statement).is_ok())
        || reopened.export_ledger()?.1 != terminal
    {
        return Err("reopened withdrawal did not apply exactly once".into());
    }
    // A retry at the same predecessor must reuse the randomized proof.
    write_new(&attempt, "spend.bin", &response)?;
    let confirmation = [
        terminal.as_slice(),
        &location,
        &due.to_le_bytes(),
        &statement.nf0,
        &settled_pin,
        &u32::try_from(settled.len())?.to_le_bytes(),
        &settled,
        &u32::try_from(response.len())?.to_le_bytes(),
        &response,
        &final_bytes,
    ]
    .concat();
    let ack = child("--confirm", dir, &confirmation, 32)?;
    if ack != terminal {
        return Err("worker confirmed a different terminal ledger".into());
    }
    if let Some(root) = market {
        if !publish_withdrawal(
            root,
            dir,
            pin,
            nf,
            predecessor,
            prior_terminal,
            terminal,
            reopened,
        )? {
            return Ok(false);
        }
        // These are per-order recovery records. In shared mode only the
        // independently ordered history can authorize this publication.
        write_new(dir, "predecessor.pin", &predecessor)?;
        write_new(dir, "settled.bin", &settled)?;
        write_new(dir, "spend.bin", &response)?;
    }
    if cut {
        // Test-only channel to compare this ACK with the eventual commit.
        let mut out = std::io::stdout().lock();
        out.write_all(&ack)?;
        out.flush()?;
        std::process::exit(75)
    }
    write_new(dir, "withdrawn.bin", &final_bytes)?;
    let action = if committed {
        "confirmed prior withdrawal of"
    } else {
        "worker withdrew"
    };
    eprintln!(
        "{action} {due} quote, vault {before} -> {balance}, exit verification and persistence {:?}",
        start.elapsed()
    );
    std::io::stdout().lock().write_all(&terminal)?;
    Ok(true)
}

// Compare and publish under the host lock. A previously accepted terminal
// is final for this order regardless of newer unrelated transactions.
#[allow(clippy::too_many_arguments)]
fn publish_withdrawal(
    root: &Path,
    dir: &Path,
    pin: Word,
    nf: Word,
    predecessor: Word,
    prior_terminal: Option<Word>,
    terminal: Word,
    candidate: Pool,
) -> Result<bool> {
    let mut host = LocalMarket::open(root)?;
    package_dir(dir, pin, true)?;
    if !host.contains(pin)? || !host.contains(predecessor)? {
        return Err("market no longer contains the verified history".into());
    }
    if let Some(accepted) = host.first_spend(nf)? {
        if accepted != terminal || host.predecessor(accepted)? != Some(predecessor) {
            return Err("channel consumed by a different outcome".into());
        }
        return Ok(true);
    }
    if prior_terminal.is_some() {
        return Err("accepted withdrawal disappeared during verification".into());
    }
    if host.pin() != Some(predecessor) {
        return Ok(false);
    }
    if host.commit(candidate)? != terminal {
        return Err("shared host committed a different withdrawal".into());
    }
    Ok(true)
}

#[test]
fn renewed_claim_requires_the_exact_complete_package_and_shared_authority() -> Result<()> {
    use dreggference_sdk::dreggfi_router::draw_os_bytes;
    let nonce = u128::from_le_bytes(draw_os_bytes().unwrap());
    let dir = env::temp_dir().join(format!("renewal-{nonce:032x}"));
    fs::DirBuilder::new().mode(0o700).create(&dir)?;
    let old = [1; 32];
    let next = [2; 32];
    write_new(&dir, "claim.pin", &old)?;
    assert_eq!(package_dir(&dir, old, true)?, dir);
    write_new(&dir, "renewed.pin", &next)?;
    assert!(package_dir(&dir, old, true).is_err());
    assert!(package_dir(&dir, next, false).is_err());
    assert!(package_dir(&dir, next, true).is_err());
    let selected = dir.join(format!(
        "renewal-{}",
        solana_address::Address::new_from_array(next)
    ));
    fs::DirBuilder::new().mode(0o700).create(&selected)?;
    write_new(&selected, "ledger.bin", &[3])?;
    write_new(&selected, "claim.bin", &[4])?;
    assert!(package_dir(&dir, next, true).is_err());
    write_new(&selected, "claim.pin", &next)?;
    assert_eq!(package_dir(&dir, next, true)?, selected);
    fs::write(selected.join("claim.pin"), old)?;
    assert!(package_dir(&dir, next, true).is_err());
    fs::remove_dir_all(dir)?;
    Ok(())
}

#[test]
fn withdrawal_candidate_loses_to_unrelated_advance_without_replacing_head() -> Result<()> {
    use dreggference_sdk::dreggfi_router::draw_os_bytes;
    use dreggference_wire::pool5::DrgPool5Note;
    let nonce = u128::from_le_bytes(draw_os_bytes().unwrap());
    let root = env::temp_dir().join(format!("market-exit-{nonce:032x}"));
    fs::DirBuilder::new().mode(0o700).create(&root)?;
    let mut funded = Pool::new(
        ChainDomain::Solana {
            cluster_genesis: [2; 32],
            program_id: [1; 32],
            pool_id: [3; 32],
        },
        12,
    )
    .unwrap();
    funded
        .deposit_note(DrgPool5Note::standard(QUOTE, 9, [3; 32], [4; 24]))
        .unwrap();
    let pin = LocalMarket::open(&root)?.commit(funded.clone())?;
    // Only exercise the publication boundary here. The normal wallet
    // path separately checks the withdrawal proof before reaching it.
    let mut stale = funded.clone();
    let nf = [7; 32];
    stale
        .apply_spend_transition(&Pool5SpendPublic {
            pool_root: funded.current_root(),
            pool_scope: funded.pool_scope(),
            nf0: nf,
            nf1: [8; 32],
            cm_out: [[10; 32], [11; 32], [12; 32]],
            pub_asset: QUOTE,
            pub_out: 3,
            binding: destination(),
        })
        .unwrap();
    let terminal = stale.export_ledger()?.1;
    funded
        .deposit_note(DrgPool5Note::standard(QUOTE, 5, [5; 32], [6; 24]))
        .unwrap();
    let newer = LocalMarket::open(&root)?.commit(funded)?;
    assert!(!publish_withdrawal(
        &root, &root, pin, nf, pin, None, terminal, stale
    )?);
    let host = LocalMarket::open(&root)?;
    assert_eq!(host.pin(), Some(newer));
    assert_eq!(host.first_spend(nf)?, None);
    assert!(!host.contains(terminal)?);
    drop(host);
    fs::remove_dir_all(root)?;
    Ok(())
}

fn main() -> Result<()> {
    match env::var("DREGG_AUCTION_TIER").as_deref() {
        Ok("Everyday80" | "Standard128") | Err(env::VarError::NotPresent) => (),
        _ => return Err("unknown settlement tier".into()),
    }
    let mut args = env::args_os().skip(1);
    let role = args
        .next()
        .ok_or("expected --fixture NEW_DIR or --withdraw DIR")?;
    let dir = PathBuf::from(args.next().ok_or("missing directory")?);
    if args.next().is_some() {
        return Err("unexpected extra argument".into());
    }
    match role.to_str() {
        Some("--fixture") => fixture(&dir),
        Some("--fund") => produce(&dir),
        Some("--prove") => fund::prove(&dir),
        Some("--withdraw") => withdraw(&dir, false),
        Some("--cut") => withdraw(&dir, true),
        Some("--wallet") => wallet::prove(&dir),
        Some("--inspect") => wallet::inspect(false),
        Some("--confirm") => wallet::inspect(true),
        Some("--buyer") => wallet::buyer(&dir),
        _ => Err("expected --fixture NEW_DIR or --withdraw DIR".into()),
    }
}
