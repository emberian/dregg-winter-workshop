//! Refresh only the path of an already earned encrypted claim. Private
//! workshop directories, one trusted ordered market, no buyer or inference.
use super::{
    cold::{codec, opening},
    escrow, tier, verify, LocalMarket, QUOTE,
};
use dreggference_sdk::dreggfi_router::{draw_os_bytes, ChainShieldedPool};
use dreggference_wire::{pool5::pool5_nullifier, tab_voucher::TabTickFrame};
use solana_address::Address;
use std::{
    env,
    fs::{self, File},
    io::{Read, Write},
    os::unix::fs::{DirBuilderExt, OpenOptionsExt},
    path::{Path, PathBuf},
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Word = [u8; 32];

fn exact<const N: usize>(mut f: impl Read) -> Result<[u8; N]> {
    let mut buf = [0; N];
    f.read_exact(&mut buf)?;
    if f.read(&mut [0])? != 0 {
        return Err("trailing bytes".into());
    }
    Ok(buf)
}
fn bounded(path: &Path, max: usize) -> Result<Vec<u8>> {
    let meta = path.symlink_metadata()?;
    if !meta.is_file() || meta.len() > max as u64 {
        return Err("invalid retained file".into());
    }
    let mut bytes = Vec::with_capacity(meta.len() as usize);
    File::open(path)?
        .take(max as u64 + 1)
        .read_to_end(&mut bytes)?;
    if bytes.len() != meta.len() as usize {
        return Err("retained file changed".into());
    }
    Ok(bytes)
}

fn store(path: &Path, data: &[u8]) -> Result<()> {
    let mut f = File::options()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)?;
    f.write_all(data)?;
    f.sync_all()?;
    Ok(())
}
fn package(dir: &Path, pin: Word) -> PathBuf {
    dir.join(format!("renewal-{}", Address::new_from_array(pin)))
}

// Validate even when recovering a complete publication whose reply was lost.
// Only the receiving wallet can confirm the encrypted proceeds amount.
fn validate(dir: &Path, pool: &ChainShieldedPool, nf: Word, refund: Word) -> Result<()> {
    let (snapshot, pin) = pool.export_ledger()?;
    if !dir.symlink_metadata()?.is_dir()
        || bounded(&dir.join("claim.pin"), 32)? != pin
        || bounded(&dir.join("ledger.bin"), snapshot.len())? != snapshot
    {
        return Err("claim checkpoint mismatch".into());
    }
    let raw = bounded(&dir.join("claim.bin"), 16 << 20)?;
    let claim = codec::parse(&raw)?;
    if claim.stmt.nf != nf
        || claim.stmt.payer_refund_cm != refund
        || claim.stmt.pool_root != pool.current_root()
        || claim.stmt.expiry_slot != 500
        || claim.stmt.payee_proceeds_cm == [0; 32]
        || claim.envelopes.len() != 1 + usize::from(refund != [0; 32])
    {
        return Err("claim binding mismatch".into());
    }
    pool.clone()
        .settle_payword(
            &claim.stmt,
            &claim.proof,
            tier(),
            450,
            [79; 32],
            [80; 32],
            claim.envelopes,
        )
        .map_err(|e| format!("invalid saved claim: {e:?}"))?;
    Ok(())
}

pub(super) fn run(dir: &Path) -> Result<()> {
    let root = PathBuf::from(env::var_os("DREGG_MARKET_ROOT").ok_or("ordered market required")?);
    let mut authority = exact::<72>(std::io::stdin().lock())?;
    let original: Word = authority[..32].try_into()?;
    let lock = File::options()
        .write(true)
        .create(true)
        .truncate(false)
        .mode(0o600)
        .open(dir.join("exit.lock"))?;
    lock.try_lock()?;
    let (mut o, terms) = opening(dir)?;
    if o.worker.owner_root != escrow::worker_root()? {
        return Err("wrong fixture participants".into());
    }
    let frame = exact::<108>(File::open(dir.join("earned"))?)?;
    let tick = verify(terms, o.scope, &frame)?;
    if !(1..=4).contains(&tick) || u64::from(tick) > terms.max_ticks || terms.unit_price != 2 {
        return Err("invalid earned tick or price".into());
    }
    let amount = terms.unit_price * u64::from(tick);
    let (index, secret) = (o.index, o.secret);
    let reserved = terms.registered_amount().map_err(|_| "invalid reserve")?;
    let channel = terms.channel_note(QUOTE, reserved, &o.secret, o.salt);
    let leaf = channel.commitment();
    let nf = pool5_nullifier(
        &terms.channel_key(&o.secret),
        &leaf,
        o.index.into(),
        &o.scope,
    );
    if authority[32..64] != nf || authority[64..] != amount.to_le_bytes() {
        return Err("earned frame disagrees with original authority".into());
    }
    // A valid older voucher for the same channel has the same nullifier.
    // The deterministic refund commitment also fixes the exact paid amount.
    // An exhausted two-tick suffix has no refund output.
    let refund = if amount == reserved {
        [0; 32]
    } else {
        terms
            .payer_refund_note(QUOTE, reserved - amount, o.salt)
            .commitment()
    };
    let pointer = dir.join("renewed.pin");
    let selected = match pointer.symlink_metadata() {
        Ok(m) if m.is_file() => Some(exact::<32>(File::open(&pointer)?)?),
        Ok(_) => return Err("bad renewal pointer".into()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => return Err(e.into()),
    };
    let market = LocalMarket::open(&root)?;
    let funded = market.snapshot(original)?;
    if funded.current_root() != o.root
        || funded.pool_scope() != o.scope
        || funded.live_payword_leaf(&terms, &channel, o.index.into(), &o.secret) != Some(leaf)
    {
        return Err("original opening mismatch".into());
    }
    let current = market.pool().ok_or("missing market")?.clone();
    let prior = match selected {
        Some(pin) => market.snapshot(pin)?,
        None => funded.clone(),
    };
    drop(market);
    validate(dir, &funded, nf, refund)?;
    if let Some(pin) = selected {
        validate(&package(dir, pin), &prior, nf, refund)?;
    }
    if current.live_payword_leaf(&terms, &channel, o.index.into(), &o.secret) != Some(leaf) {
        return Err("channel already consumed or unavailable".into());
    }
    let (target, target_root) = if current.is_known_root(&prior.current_root()) {
        (selected.unwrap_or(original), prior.current_root())
    } else {
        let (ledger, pin) = current.export_ledger()?;
        let dest = package(dir, pin);
        if !dest.try_exists()? {
            o.path = current
                .tree()
                .opening(o.index)
                .ok_or("missing channel path")?
                .0;
            o.root = current.current_root();
            o.first = current.tree().len();
            let v = TabTickFrame::from_wire_bytes(&frame).map_err(|_| "invalid frame")?;
            let mut data = Vec::new();
            codec::write_claim(o.prove(terms, tick.into(), v.preimage)?, &mut data)?;
            let nonce: [u8; 16] = draw_os_bytes().map_err(|_| "entropy failed")?;
            let stage = dir.join(format!(".staging-{:032x}", u128::from_le_bytes(nonce)));
            fs::DirBuilder::new().mode(0o700).create(&stage)?;
            store(&stage.join("ledger.bin"), &ledger)?;
            store(&stage.join("claim.pin"), &pin)?;
            store(&stage.join("claim.bin"), &data)?;
            File::open(&stage)?.sync_all()?;
            fs::rename(&stage, &dest)?;
        }
        validate(&dest, &current, nf, refund)?;
        (pin, current.current_root())
    };
    // Never hold the ledger lock across proving. A racing spend or another
    // eviction makes this attempt ineligible; a retry can choose a new path.
    let market = LocalMarket::open(&root)?;
    let latest = market.pool().ok_or("missing market")?;
    if latest.is_nullifier_spent(&nf)
        || !latest.is_known_root(&target_root)
        || latest.live_payword_leaf(&terms, &channel, index.into(), &secret) != Some(leaf)
    {
        return Err("market advanced past this claim; recheck the lease".into());
    }
    if selected.unwrap_or(original) != target {
        File::open(dir)?.sync_all()?;
        let nonce: [u8; 16] = draw_os_bytes().map_err(|_| "entropy failed")?;
        let tmp = dir.join(format!(".select-{:032x}", u128::from_le_bytes(nonce)));
        store(&tmp, &target)?;
        fs::rename(tmp, pointer)?;
    }
    File::open(dir)?.sync_all()?;
    drop(market);
    authority[..32].copy_from_slice(&target);
    std::io::stdout().lock().write_all(&authority)?;
    Ok(())
}

#[cfg(test)]
#[path = "renew_test.rs"]
mod tests;
