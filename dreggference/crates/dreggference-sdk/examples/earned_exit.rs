//! Exit a paid local D12 purchase after the buyer and prover have gone.
//! --fixture NEW_DIR runs independent funding, claim and exit processes.
//! --withdraw DIR reads ledger.bin and claim.bin. On stdin supply the trusted
//! pre-claim checkpoint pin (32), channel nullifier (32), and earned quote
//! (u64 LE). Keep the returned 32-byte final ledger pin separately.
//! This is one ordered local host. Copying a directory does not confer finality.
#[path = "earned_exit/fund.rs"]
mod fund;
#[path = "earned_exit/wallet.rs"]
mod wallet;

use dreggference_sdk::dreggfi_router::{
    ledger::MAX_LEDGER_BYTES, AuctionDelivery, ChainDomain, ChainShieldedPool as Pool,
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
    let committed = dir.join("withdrawn.bin").try_exists()?;
    let retained = dir.join("spend.bin").try_exists()?;
    if committed && !retained {
        return Err("terminal ledger missing retained proof".into());
    }
    let mut pool = reopen(&dir.join("ledger.bin"), pin)?;
    let before = pool.vault_balance(&QUOTE);
    let first = pool.tree().len();
    let claim_bytes = bounded(File::open(dir.join("claim.bin"))?, MAX_PROOF)?;
    let claim = fund::parse(&claim_bytes)?;
    let s = &claim.stmt;
    if s.nf != nf
        || pool.is_nullifier_spent(&nf)
        || s.pool_scope != pool.pool_scope()
        || s.pool_root != pool.current_root()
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
    if settle(&mut pool, [78; 32]).is_ok() || pool.export_ledger()?.1 != pin {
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
    write_new(dir, "settled.bin", &settled)?;
    drop(pool);
    eprintln!(
        "D12 claim verified and settled in {:?}, {} ledger bytes",
        start.elapsed(),
        settled.len()
    );
    let mut pool = reopen(&dir.join("settled.bin"), settled_pin)?;
    // The proof still authenticates, but the funded channel is consumed.
    if settle(&mut pool, [79; 32]).is_ok() || pool.export_ledger()?.1 != settled_pin {
        return Err("reopened host accepted a duplicate claim".into());
    }

    let response = if retained {
        bounded(File::open(dir.join("spend.bin"))?, MAX_PROOF)?
    } else {
        child("--wallet", dir, &input, MAX_PROOF)?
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
    let mut redirect = statement;
    redirect.binding[0] ^= 1;
    if verify(&redirect).is_ok() {
        return Err("redirected withdrawal accepted".into());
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
        || reopened.apply_spend_transition(&statement).is_ok()
        || reopened.export_ledger()?.1 != terminal
    {
        return Err("reopened withdrawal did not apply exactly once".into());
    }
    // Freeze the randomized spend before requesting confirmation. A crash
    // after ACK must reproduce the very same statement and terminal pin.
    write_new(dir, "spend.bin", &response)?;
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
    eprintln!("{action} {due} quote, vault {before} -> {balance}, claim replay, withdrawal replay and redirect refused, exit verification and persistence {:?}",start.elapsed());
    std::io::stdout().lock().write_all(&terminal)?;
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
