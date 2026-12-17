//! Collection after the buyer disappears. The worker's snapshot is only a
//! witness. The caller must supply the same rollback-protected LocalMarket.
use super::{cold, draw_os_bytes, escrow, root, verify, LocalMarket, QUOTE};
use dreggference_node::{paid_service::r1_group, receipt_pq::ReceiptPqKey};
use dreggference_sdk::dreggfi_router::ledger::MAX_LEDGER_BYTES;
use dreggference_wire::{
    dregg_id::ed448::Ed448SigningKey,
    pool5::{pool5_nullifier, pool5_scope},
    pool5_discovery::TREE_POOL5_L1,
    pool5_joinsplit::pool5_joinsplit_memo_hash,
};
use panzk_passkey_wasm::pool5::WasmPool5Vault;
use std::{
    env,
    fs::{self, File},
    io::{Read, Write},
    os::unix::fs::{MetadataExt, OpenOptionsExt},
    path::Path,
    process::{Command, Stdio},
};
use zeroize::Zeroizing;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Word = [u8; 32];

fn private(path: &Path, max: usize) -> Result<File> {
    let m = path.symlink_metadata()?;
    if !m.is_file() || m.nlink() != 1 || m.mode() & 0o077 != 0 || m.len() > max as u64 {
        return Err("invalid private R1 job record".into());
    }
    let file = File::open(path)?;
    let opened = file.metadata()?;
    if opened.dev() != m.dev() || opened.ino() != m.ino() || opened.len() != m.len() {
        return Err("R1 job record changed".into());
    }
    Ok(file)
}

fn exact<const N: usize>(path: &Path) -> Result<[u8; N]> {
    let mut bytes = [0; N];
    private(path, N)?.read_exact(&mut bytes)?;
    Ok(bytes)
}

// The provider lock excludes other publishers. No partly written body
// should ever be mistaken for the proof or the rehydrated funding package.
fn publish(dir: &Path, path: &Path, bytes: &[u8]) -> Result<()> {
    let nonce = draw_os_bytes::<16>().map_err(|_| "missing R1 staging entropy")?;
    let staging = dir.join(format!(".r1-{:032x}", u128::from_le_bytes(nonce)));
    let mut file = File::options()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&staging)?;
    file.write_all(bytes)?;
    file.sync_all()?;
    fs::rename(staging, path)?;
    File::open(dir)?.sync_all()?;
    Ok(())
}

// Caller holds the provider directory lock. Never publish an incomplete
// randomized proof or generate a new one for an already selected claim.
pub(super) fn claim(dir: &Path) -> Result<Vec<u8>> {
    let path = dir.join("claim.bin");
    if !path.try_exists()? {
        let mut bytes = Vec::new();
        cold::prove_to(dir, &mut bytes)?;
        publish(dir, &path, &bytes)?;
    }
    let mut bytes = Vec::new();
    private(&path, 8 << 20)?.read_to_end(&mut bytes)?;
    File::open(dir)?.sync_all()?;
    cold::parse(&bytes)?;
    Ok(bytes)
}

// A different wallet process may have submitted another randomized proof.
// Require an isolated claim and withdrawal. Open the operator's receipt and
// check that this same transition spent it, even on a lost reply.
fn accepted(market: &LocalMarket, nf: Word, due: u64, refund_cm: Word) -> Result<Option<Word>> {
    let Some(pin) = market.first_spend(nf)? else {
        return Ok(None);
    };
    let base = market.predecessor(pin)?.ok_or("missing R1 predecessor")?;
    let before = market.snapshot(base)?;
    let after = market.snapshot(pin)?;
    after.payout_effect_since(&before, base, nf, QUOTE, due)?;
    let first = before.tree().len();
    let [pay, refund] = &after.published_memos()[before.published_memos().len()..] else {
        return Err("expected R1 proceeds and refund".into());
    };
    let cm = |i: u32| after.leaf_commitment(i.into()).ok_or("missing R1 output");
    let path = |i| after.tree().opening(i).ok_or("missing R1 path");
    let vault = WasmPool5Vault::open(escrow::worker_prf()?, None)?;
    let notes = vault.scan_pool5_joinsplit_memos(
        &after.pool_scope(),
        TREE_POOL5_L1,
        &after.current_root(),
        first.into(),
        &[cm(first)?, cm(first + 1)?],
        [&path(first)?.0, &path(first + 1)?.0],
        &pool5_joinsplit_memo_hash(&[pay, refund]),
        [pay, refund],
    )?;
    let [receipt] = notes.as_slice() else {
        return Err("missing R1 operator receipt".into());
    };
    if cm(first + 1)? != refund_cm
        || receipt.leaf_idx != u64::from(first)
        || receipt.note.commitment() != cm(first)?
        || receipt.note.owner_root != vault.owner_root()
        || !receipt.note.is_standard()
        || receipt.note.asset_id != QUOTE
        || receipt.note.amount != due
        || before.is_nullifier_spent(&receipt.nullifier)
        || !after.is_nullifier_spent(&receipt.nullifier)
    {
        return Err("ordered withdrawal differs from R1 earnings".into());
    }
    Ok(Some(pin))
}

pub(super) fn collect(dir: &Path) -> Result<()> {
    let ledger = env::var_os("DREGG_MARKET_ROOT").ok_or("missing ordered R1 market")?;
    let ledger = Path::new(&ledger);
    let wallet = env::var_os("EARNED_EXIT").ok_or("missing earned_exit")?;
    if env::var("DREGG_LOCAL_WORKER").as_deref() != Ok("43") {
        return Err("R1 primary requires DREGG_LOCAL_WORKER=43".into());
    }
    // LocalMarket::open can initialize an empty directory. Collection must
    // find a pre-existing ordered history independent of the job.
    if !ledger.symlink_metadata()?.is_dir()
        || !ledger.join("market-head").symlink_metadata()?.is_file()
    {
        return Err("expected an existing ordered R1 market".into());
    }
    let m = dir.symlink_metadata()?;
    if !m.is_dir() || m.mode() & 0o077 != 0 {
        return Err("private R1 job directory required".into());
    }
    let dir = dir.canonicalize()?;
    let state = dir.parent().ok_or("missing provider directory")?;
    let ledger = ledger.canonicalize()?;
    if ledger == dir || ledger == state {
        return Err("R1 market must be separate from provider state".into());
    }
    let provider = File::open(state)?;
    provider
        .try_lock()
        .map_err(|_| "stop R1 provider before collecting")?;
    let job = File::open(&dir)?;
    job.try_lock()?;
    let seed = Zeroizing::new(exact::<57>(&dir.join("key"))?);
    let key = Ed448SigningKey::from_seed(*seed);
    let public = exact::<89>(&dir.join("public"))?;
    if public[..57] != key.verifying_key().0
        || public[57..] != ReceiptPqKey::from_ed448(&key).pk_hash()
    {
        return Err("wrong R1 provider identity".into());
    }
    private(&dir.join("opening"), 8192)?;
    let (o, terms) = cold::opening(&dir)?;
    let tick = verify(terms, o.scope, &exact::<108>(&dir.join("earned"))?)?;
    let plan = r1_group::plan(&terms, tick)?;
    let reserve = terms
        .registered_amount()
        .map_err(|_| "invalid R1 reserve")?;
    let channel = terms.channel_note(QUOTE, reserve, &o.secret, o.salt);
    let leaf = channel.commitment();
    let credit = exact::<33>(&dir.join("credit"))?;
    if tick != 4
        || !plan.terminal
        || terms.max_ticks != 5
        || plan.earned.checked_add(plan.refund) != Some(reserve)
        || credit[..32] != leaf
        || u32::from(credit[32]) != tick
        || o.worker.owner_root != root(43)
        || o.buyer.owner_root != root(42)
        || o.scope != pool5_scope(&[1; 32], &[2; 32], &[3; 32])
    {
        return Err("expected a fully credited R1 primary".into());
    }
    let pin = exact::<32>(&dir.join("claim.pin"))?;
    let nf = pool5_nullifier(
        &terms.channel_key(&o.secret),
        &leaf,
        o.index.into(),
        &o.scope,
    );
    let market = LocalMarket::open(&ledger)?;
    let funded = market.snapshot(pin)?;
    if funded.current_root() != o.root
        || funded.pool_scope() != o.scope
        || funded.tree().len() != o.first
        || funded.live_payword_leaf(&terms, &channel, o.index.into(), &o.secret) != Some(leaf)
    {
        return Err("R1 opening differs from ordered funding".into());
    }
    let refund = terms
        .payer_refund_note(QUOTE, plan.refund, o.salt)
        .commitment();
    if let Some(terminal) = accepted(&market, nf, plan.earned, refund)? {
        return Ok(std::io::stdout().lock().write_all(&terminal)?);
    }
    drop(market);
    let path = dir.join("ledger.bin");
    let (snapshot, digest) = funded.export_ledger()?;
    if digest != pin {
        return Err("ordered R1 checkpoint changed".into());
    }
    if !path.try_exists()? {
        publish(&dir, &path, &snapshot)?;
    }
    let mut cached = Vec::new();
    private(&path, MAX_LEDGER_BYTES)?.read_to_end(&mut cached)?;
    if cached != snapshot {
        return Err("wrong local copy of R1 funding".into());
    }
    claim(&dir)?;
    let mut child = Command::new(wallet)
        .env_clear()
        .env("DREGG_LOCAL_WORKER", "43")
        .env("RAYON_NUM_THREADS", "2")
        .env("DSIG_THREADS", "2")
        .arg("--withdraw")
        .arg(&dir)
        .env("DREGG_MARKET_ROOT", &ledger)
        .env("DREGG_AUCTION_TIER", "Everyday80")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let authority = [pin.as_slice(), &nf, &plan.earned.to_le_bytes()].concat();
    child
        .stdin
        .take()
        .ok_or("missing R1 authority pipe")?
        .write_all(&authority)?;
    let out = child.wait_with_output()?;
    let market = LocalMarket::open(&ledger)?;
    let terminal = accepted(&market, nf, plan.earned, refund)?.ok_or("no ordered R1 withdrawal")?;
    if out.status.success() && out.stdout != terminal {
        return Err("wallet reply differs from ordered R1 receipt".into());
    }
    std::io::stdout().lock().write_all(&terminal)?;
    Ok(())
}
