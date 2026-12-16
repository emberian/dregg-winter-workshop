//! One fixed-order local handoff. No worker-to-worker state transfer.
use super::*;

// The loopback worker uses the absolute projection group to select the
// next matrix. Only this adapter translates relative voucher ticks.
pub(super) fn cursor(mode: &str, tick: u8, terms: Terms) -> u8 {
    if mode == "suffix" {
        assert!((1..=3).contains(&terms.max_ticks) && u64::from(tick) <= terms.max_ticks);
        4 - terms.max_ticks as u8 + tick
    } else {
        tick
    }
}

pub(super) fn request_tag() -> Result<Option<String>, Box<dyn std::error::Error>> {
    match env::var("DREGG_BUYER_TAG") {
        Err(env::VarError::NotPresent) => Ok(None),
        Ok(tag) if tag.len() == 64 && tag.bytes().all(|b| b.is_ascii_hexdigit()) => Ok(Some(tag)),
        _ => Err("invalid private request commitment".into()),
    }
}

pub(super) struct Prefix {
    pub tag: Option<String>,
    pub scope: [u8; 32],
    pub leaf: [u8; 32],
    pub authority: [u8; 72],
    pub authorized: [u8; 108],
    pub remaining: u32,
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
    let paid = verify(first, o.scope, &authorized)?;
    if first.payee_owner_root != root(43)
        || first.payer_refund_owner_root != root(42)
        || o.root != funded.current_root()
        || o.scope != funded.pool_scope()
        || funded.live_payword_leaf(&first, &channel, o.index.into(), &o.secret) != Some(leaf)
        || authority[32..64] != nf
        || !(1..=3).contains(&paid)
        || authority[64..] != (u64::from(paid) * first.unit_price).to_le_bytes()
    {
        return Err("wrong funded prefix or checkpoint".into());
    }
    // A provider may have already withdrawn while the buyer was offline.
    // Reject timeout or settlement of a different voucher on this channel.
    let head = market.pool().ok_or("missing market head")?;
    if head.is_nullifier_spent(&nf) {
        use dreggference_sdk::dreggfi_router::PayWordStatus;
        let buyer =
            DreggFiClientWallet::from_webauthn_prf([42; 32], None).map_err(|e| format!("{e:?}"))?;
        match buyer
            .payword_status(head, &first, &channel, o.index.into(), &o.secret)
            .map_err(|e| format!("{e:?}"))?
        {
            PayWordStatus::Refund { ticks, .. } if ticks == u64::from(paid) => (),
            _ => return Err("settled prefix differs from checkpoint".into()),
        }
    }
    Ok(Prefix {
        tag: request_tag()?,
        scope: o.scope,
        leaf,
        authority,
        authorized,
        remaining: 4 - paid,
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
    let (o, terms) = cold::codec::read_opening(dir, u64::from(prior.remaining), 2, 500)?;
    let pin = fs::read(dir.join("claim.pin"))?
        .try_into()
        .map_err(|_| "invalid funding pin")?;
    let funded = market.snapshot(pin)?;
    let note = terms.channel_note(QUOTE, 2 * u64::from(prior.remaining), &o.secret, o.salt);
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
    if !(1..=2).contains(&dirs.len()) {
        return Err("expected balance PREFIX [SUFFIX]".into());
    }
    let market = LocalMarket::open(Path::new(
        &env::var_os("DREGG_MARKET_ROOT").ok_or("missing market")?,
    ))?;
    let pool = market.pool().ok_or("missing ledger")?;
    let buyer =
        DreggFiClientWallet::from_webauthn_prf([42; 32], None).map_err(|e| format!("{e:?}"))?;
    let vault = WasmPool5Vault::open([42; 32], None)?;
    let mut paid = 0;
    let mut refund = 0;
    let mut change = 0;
    for (i, dir) in dirs.iter().enumerate() {
        let initial = i == 0;
        let spent = initial && dirs.len() == 2;
        let (o, terms) = cold::opening(dir)?;
        let pin = fs::read(dir.join("claim.pin"))?
            .try_into()
            .map_err(|_| "invalid pin")?;
        let funded = market.snapshot(pin)?;
        if funded.current_root() != o.root
            || o.scope != pool.pool_scope()
            || terms.max_ticks != if initial { 5 } else { 4 - paid }
            || !(terms.payee_owner_root == root(43)
                || (!initial && terms.payee_owner_root == root(45)))
        {
            return Err("wrong job".into());
        }
        let note = terms.channel_note(QUOTE, terms.max_ticks * 2, &o.secret, o.salt);
        match buyer
            .payword_status(pool, &terms, &note, o.index.into(), &o.secret)
            .map_err(|e| format!("{e:?}"))?
        {
            PayWordStatus::Refund {
                ticks,
                output,
                spent: false,
            } if initial
                && (if spent {
                    (1..=3).contains(&ticks)
                } else {
                    ticks == 4
                })
                && output.note.amount == 10 - 2 * ticks =>
            {
                paid = ticks;
                refund = output.note.amount;
            }
            PayWordStatus::Exhausted if !initial => (),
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
            || n.note.amount != if initial { 130 } else { 130 - 2 * (4 - paid) }
            || n.leaf_idx != u64::from(o.index) + 1
            || pool.leaf_commitment(n.leaf_idx) != Some(n.note.commitment())
            || pool.is_nullifier_spent(&n.nullifier) != spent
        {
            return Err("unexpected change".into());
        }
        if !spent {
            change = n.note.amount;
        }
    }
    let total = change + refund;
    if pool.vault_balance(&QUOTE) != 242 || total != 132 {
        return Err("wrong final balance".into());
    }
    eprintln!("buyer {total} = {change} change + {refund} refund, vault 242");
    Ok(())
}
