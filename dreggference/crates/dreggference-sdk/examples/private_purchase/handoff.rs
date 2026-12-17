//! One fixed-order local handoff. No worker-to-worker state transfer.
use super::*;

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

/// A stopped buyer can learn the original withdrawal from its own records.
/// Empty stdout means the exact authorized lease is still live. A competing
/// spend (including timeout), malformed receipt or ambiguous grant is an error.
pub(super) fn confirm(dir: &Path) -> Result<(), Box<dyn std::error::Error>> {
    let mut authority = [0; 72];
    let mut input = std::io::stdin().lock();
    input.read_exact(&mut authority)?;
    if input.read(&mut [0])? != 0 {
        return Err("trailing withdrawal authority".into());
    }
    let record = fs::read(dir.parent().ok_or("missing lease directory")?.join("state"))?;
    if let Some(terminal) = check_close(dir, &authority, &record)? {
        std::io::stdout().lock().write_all(&terminal)?;
    }
    Ok(())
}

// Reconstruct only the buyer's summary after the authoritative close
// digest was published. This never sends a voucher or grants new work.
pub(super) fn restore_summary() -> Result<(), Box<dyn std::error::Error>> {
    if env::var("DREGG_COMPACT_ORDER").as_deref() != Ok("1") {
        return Err("expected compact order".into());
    }
    let guard = fs::File::open(".")?;
    guard.try_lock()?;
    let dir = Path::new("buyer");
    let (o, terms) = cold::opening(dir)?;
    let auth: [u8; 72] = fs::read("pin")?
        .try_into()
        .map_err(|_| "missing final pin")?;
    let frame = fs::read(dir.join("authorized"))?;
    let tick = u8::try_from(verify(terms, o.scope, &frame)?)?;
    let amount = terms.registered_amount().map_err(|_| "invalid channel")?;
    let leaf = terms
        .channel_note(QUOTE, amount, &o.secret, o.salt)
        .commitment();
    let winner = [43, 45]
        .into_iter()
        .find(|id| terms.payee_owner_root == root(*id))
        .ok_or("unknown payee")?;
    let tag = request_tag()?;
    let saved = dir.join("request.tag");
    if tag.is_some() != saved.try_exists()?
        || (tag.is_some() && fs::read(&saved)? != tag.as_deref().unwrap().as_bytes())
    {
        return Err("different buyer request".into());
    }
    let record = [
        &[winner, tick][..],
        &leaf,
        tag.as_deref().unwrap_or_default().as_bytes(),
    ]
    .concat();
    check_close(dir, &auth, &record)?;
    let mut pending = fs::OpenOptions::new()
        .write(true)
        .truncate(true)
        .create(true)
        .mode(0o600)
        .open("state.tmp")?;
    pending.write_all(&record)?;
    pending.sync_all()?;
    fs::rename("state.tmp", "state")?;
    guard.sync_all()?;
    Ok(())
}

fn check_close(
    dir: &Path,
    authority: &[u8; 72],
    record: &[u8],
) -> Result<Option<[u8; 32]>, Box<dyn std::error::Error>> {
    use dreggference_sdk::dreggfi_router::PayWordStatus;
    use dreggference_wire::pool5::pool5_nullifier;
    let (state, tag) = record.split_at_checked(34).ok_or("short lease state")?;
    let (o, terms) = cold::opening(dir)?;
    let authorized: [u8; 108] = fs::read(dir.join("authorized"))?
        .try_into()
        .map_err(|_| "invalid authorization length")?;
    let tick = u64::from(verify(terms, o.scope, &authorized)?);
    let due = terms
        .unit_price
        .checked_mul(tick)
        .ok_or("earnings overflow")?;
    let reserve = terms
        .registered_amount()
        .map_err(|_| "invalid reservation")?;
    let channel = terms.channel_note(QUOTE, reserve, &o.secret, o.salt);
    let leaf = channel.commitment();
    let nf = pool5_nullifier(
        &terms.channel_key(&o.secret),
        &leaf,
        o.index.into(),
        &o.scope,
    );
    let funding: [u8; 32] = authority[..32].try_into()?;
    if tag != request_tag()?.unwrap_or_default().as_bytes()
        || !matches!(state[0], 43 | 45)
        || (terms.max_ticks == 5 && state[0] != 43)
        || terms.payee_owner_root != root(state[0])
        || terms.payer_refund_owner_root != root(42)
        || !(1..=4).contains(&tick)
        || u64::from(state[1]) != tick
        || state[2..] != leaf
        || authority[32..64] != nf
        || authority[64..] != due.to_le_bytes()
        || fs::read(dir.join("claim.pin"))? != funding
    {
        return Err("buyer authorization differs from lease".into());
    }
    let market_root = PathBuf::from(env::var_os("DREGG_MARKET_ROOT").ok_or("missing market")?);
    // The released operator right must be for this exact buyer voucher.
    // A payment or a registered lease on its own cannot close the order.
    let grant = dreggference_node::paid_service::r1::load(&market_root, leaf, &authorized)?;
    if Some(grant.public) != tender::pin(state[0])?
        || grant.funding != funding
        || grant.nf != nf
        || grant.index != o.index
        || grant.reservation.terms != terms
        || grant.reservation.leaf != leaf
        || grant.reservation.plan.request.scope != o.scope
        || grant.buyer.owner_root != terms.payer_refund_owner_root
    {
        return Err("payout grant differs from buyer order".into());
    }
    if terms.max_ticks != 5 {
        // The independently verified auction retained the winning bid in
        // buyer custody. Match the grant to that bid, including the job ID.
        let award = fs::read(dir.join("award"))?;
        // The award is the nonce, then each bid after its length (`u16`), then the signature.
        let bid = grant.reservation.offer.to_bytes();
        let mut rest = award.get(32..).ok_or("short award")?;
        let mut bids = Vec::with_capacity(2);
        for _ in 0..2 {
            let (len, tail) = rest.split_first_chunk::<2>().ok_or("short award")?;
            let (frame, tail) =
                tail.split_at_checked(usize::from(u16::from_le_bytes(*len))).ok_or("short award")?;
            bids.push(frame);
            rest = tail;
        }
        if bids[usize::from(state[0] == 45)] != bid.as_slice() {
            return Err("grant differs from signed suffix bid".into());
        }
    }
    let market = LocalMarket::open(&market_root)?;
    let funded = market.snapshot(funding)?;
    if funded.current_root() != o.root
        || funded.pool_scope() != o.scope
        || funded.live_payword_leaf(&terms, &channel, o.index.into(), &o.secret) != Some(leaf)
    {
        return Err("wrong encrypted funding snapshot".into());
    }
    let Some(terminal) = market.first_spend(nf)? else {
        return Ok(None);
    };
    let before = market.snapshot(
        market
            .predecessor(terminal)?
            .ok_or("missing withdrawal predecessor")?,
    )?;
    let after = market.snapshot(terminal)?;
    if before.live_payword_leaf(&terms, &channel, o.index.into(), &o.secret) != Some(leaf)
        || !after.is_nullifier_spent(&nf)
        || after.vault_balance(&QUOTE).checked_add(due) != Some(before.vault_balance(&QUOTE))
    {
        return Err("withdrawal differs from authorized earnings".into());
    }
    let buyer =
        DreggFiClientWallet::from_webauthn_prf([42; 32], None).map_err(|e| format!("{e:?}"))?;
    match buyer
        .payword_status(&after, &terms, &channel, o.index.into(), &o.secret)
        .map_err(|e| format!("{e:?}"))?
    {
        PayWordStatus::Refund {
            ticks,
            output,
            spent: false,
        } if ticks == tick && due < reserve && output.note.amount == reserve - due => (),
        PayWordStatus::Exhausted if due == reserve => (),
        _ => return Err("withdrawal does not match the authorized voucher".into()),
    }
    Ok(Some(terminal))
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
    let compact = env::var("DREGG_COMPACT_ORDER").as_deref() == Ok("1");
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
            PayWordStatus::Exhausted if !initial => paid += terms.max_ticks,
            PayWordStatus::Refund {
                ticks,
                output,
                spent: false,
            } if compact
                && !initial
                && ticks > 0
                && ticks < terms.max_ticks
                && output.note.amount == 2 * (terms.max_ticks - ticks) =>
            {
                paid += ticks;
                refund += output.note.amount;
            }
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
            || n.note.amount
                != if initial {
                    130
                } else {
                    130 - 2 * terms.max_ticks
                }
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
    // In compact mode confirm checked each exact debit against its own
    // predecessor. Unrelated deposits may have moved the global balance.
    let vault_balance = pool.vault_balance(&QUOTE);
    let expected_vault = if env::var("DREGG_R1_RETAIN").as_deref() == Ok("1") {
        250
    } else {
        242
    };
    if total + paid * 2 != 140 || (!compact && (vault_balance != expected_vault || total != 132)) {
        return Err("wrong final balance".into());
    }
    eprintln!("buyer {total} = {change} change + {refund} refund, vault {vault_balance}");
    Ok(())
}
