//! One fixed-order local handoff. No worker-to-worker state transfer.
use super::*;

// The loopback worker uses the absolute projection group to select the
// next matrix. Only this adapter translates relative voucher ticks.
pub(super) fn cursor(mode: &str, tick: u8) -> u8 {
    if mode == "suffix" {
        2 + tick
    } else {
        tick
    }
}

pub(super) struct Prefix {
    pub scope: [u8; 32],
    pub leaf: [u8; 32],
    pub authority: [u8; 72],
    pub authorized: [u8; 108],
    index: u32,
}

fn prefix(market: &LocalMarket) -> Result<Prefix, Box<dyn std::error::Error>> {
    let dir = PathBuf::from(env::var_os("DREGG_PREFIX_JOB").ok_or("missing prefix job")?);
    let mut authority = [0; 72];
    let mut input = std::io::stdin().lock();
    input.read_exact(&mut authority)?;
    if input.read(&mut [0])? != 0 {
        return Err("trailing prefix authority".into());
    }
    let funded = market.snapshot(authority[..32].try_into()?)?;
    let (o, first) = cold::codec::read_opening(&dir, 5, 2, 500)?;
    let channel = first.channel_note(QUOTE, 10, &o.secret, o.salt);
    let leaf = channel.commitment();
    let nf = dreggference_wire::pool5::pool5_nullifier(
        &first.channel_key(&o.secret),
        &leaf,
        o.index.into(),
        &o.scope,
    );
    let authorized: [u8; 108] = fs::read(dir.join("authorized"))?
        .try_into()
        .map_err(|_| "invalid checkpoint length")?;
    if first.payee_owner_root != root(43)
        || first.payer_refund_owner_root != root(42)
        || o.root != funded.current_root()
        || o.scope != funded.pool_scope()
        || funded.live_payword_leaf(&first, &channel, o.index.into(), &o.secret) != Some(leaf)
        || authority[32..64] != nf
        || authority[64..] != 4u64.to_le_bytes()
        || verify(first, o.scope, &authorized)? != 2
    {
        return Err("wrong funded prefix or checkpoint".into());
    }
    Ok(Prefix {
        scope: o.scope,
        leaf,
        authority,
        authorized,
        index: o.index,
    })
}

/// Reconstruct the award from the original buyer checkpoint and the
/// authenticated funding snapshots. Never re-sign or issue a new lease.
pub(super) fn audit(dir: &Path) -> Result<(), Box<dyn std::error::Error>> {
    let market = LocalMarket::open(Path::new(
        &env::var_os("DREGG_MARKET_ROOT").ok_or("missing market")?,
    ))?;
    let prior = prefix(&market)?;
    let (o, terms) = cold::codec::read_opening(dir, 2, 2, 500)?;
    let pin = fs::read(dir.join("claim.pin"))?
        .try_into()
        .map_err(|_| "invalid funding pin")?;
    let funded = market.snapshot(pin)?;
    let note = terms.channel_note(QUOTE, 4, &o.secret, o.salt);
    let leaf = note.commitment();
    if o.scope != prior.scope
        || o.scope != funded.pool_scope()
        || o.root != funded.current_root()
        || funded.live_payword_leaf(&terms, &note, o.index.into(), &o.secret) != Some(leaf)
    {
        return Err("wrong successor opening".into());
    }
    tender::Tender::audit(&prior, dir, terms, leaf)
}

pub(super) fn replacement(
    market: &LocalMarket,
    seed: &[u8; 32],
) -> Result<(escrow::Escrow, Terms, tender::Tender), Box<dyn std::error::Error>> {
    let prior = prefix(market)?;
    let funded = market.snapshot(prior.authority[..32].try_into()?)?;
    let award = tender::Tender::run(&prior)?;
    let terms = award.terms(seed)?;
    let bank = escrow::fund_change(
        market.pool().ok_or("missing head")?.clone(),
        &funded,
        prior.index,
        terms,
    )?;
    Ok((bank, terms, award))
}

/// Reopen the actual head using buyer custody. Verify the prefix refund and
/// the spend state of both change notes rather than inferring a balance.
pub(super) fn balance() -> Result<(), Box<dyn std::error::Error>> {
    use dreggference_sdk::dreggfi_router::PayWordStatus;
    use panzk_passkey_wasm::pool5::WasmPool5Vault;
    let dirs: Vec<_> = env::args_os().skip(2).map(PathBuf::from).collect();
    if dirs.len() != 2 {
        return Err("expected balance PREFIX SUFFIX".into());
    }
    let market = LocalMarket::open(Path::new(
        &env::var_os("DREGG_MARKET_ROOT").ok_or("missing market")?,
    ))?;
    let pool = market.pool().ok_or("missing ledger")?;
    let buyer =
        DreggFiClientWallet::from_webauthn_prf([42; 32], None).map_err(|e| format!("{e:?}"))?;
    let vault = WasmPool5Vault::open([42; 32], None)?;
    let mut total = 0;
    for (dir, change, spent) in [(&dirs[0], 130, true), (&dirs[1], 126, false)] {
        let (o, terms) = cold::opening(dir)?;
        let pin = fs::read(dir.join("claim.pin"))?
            .try_into()
            .map_err(|_| "invalid pin")?;
        let funded = market.snapshot(pin)?;
        if funded.current_root() != o.root
            || o.scope != pool.pool_scope()
            || terms.max_ticks != if spent { 5 } else { 2 }
            || !(terms.payee_owner_root == root(43)
                || (!spent && terms.payee_owner_root == root(45)))
        {
            return Err("wrong job".into());
        }
        let note = terms.channel_note(QUOTE, terms.max_ticks * 2, &o.secret, o.salt);
        match buyer
            .payword_status(pool, &terms, &note, o.index.into(), &o.secret)
            .map_err(|e| format!("{e:?}"))?
        {
            PayWordStatus::Refund {
                ticks: 2,
                output,
                spent: false,
            } if spent && output.note.amount == 6 => total += output.note.amount,
            PayWordStatus::Exhausted if !spent => (),
            _ => return Err("unexpected refund state".into()),
        }
        let notes = vault.scan_pool5_discovery_memos(
            &o.scope,
            &[funded.published_memos().last().ok_or("missing change")?],
        );
        let [n] = notes.as_slice() else {
            return Err("expected one change note".into());
        };
        if n.note.asset_id != QUOTE
            || n.note.amount != change
            || n.leaf_idx != u64::from(o.index) + 1
            || pool.leaf_commitment(n.leaf_idx) != Some(n.note.commitment())
            || pool.is_nullifier_spent(&n.nullifier) != spent
        {
            return Err("unexpected change".into());
        }
        if !spent {
            total += n.note.amount;
        }
    }
    if pool.vault_balance(&QUOTE) != 242 || total != 132 {
        return Err("wrong final balance".into());
    }
    eprintln!("buyer {total} = 126 change + 6 refund, vault 242");
    Ok(())
}
