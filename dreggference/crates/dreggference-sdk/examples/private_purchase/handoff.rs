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

pub(super) fn replacement(
    market: &LocalMarket,
    terms: Terms,
) -> Result<escrow::Escrow, Box<dyn std::error::Error>> {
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
    if first.payee_owner_root != root(43)
        || first.payer_refund_owner_root != terms.payer_refund_owner_root
        || o.root != funded.current_root()
        || o.scope != funded.pool_scope()
        || funded.live_payword_leaf(&first, &channel, o.index.into(), &o.secret) != Some(leaf)
        || authority[32..64] != nf
        || authority[64..] != 4u64.to_le_bytes()
        || verify(first, o.scope, &fs::read(dir.join("authorized"))?)? != 2
    {
        return Err("wrong funded prefix or checkpoint".into());
    }
    Ok(escrow::fund_change(
        market.pool().ok_or("missing head")?.clone(),
        &funded,
        o.index,
        terms,
    )?)
}

/// Reopen the actual head using buyer custody. Verify both refunds and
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
    for (dir, id, change, spent) in [(&dirs[0], 43, 130, true), (&dirs[1], 45, 120, false)] {
        let (o, terms) = cold::codec::read_opening(dir, 5, 2, 500)?;
        let pin = fs::read(dir.join("claim.pin"))?
            .try_into()
            .map_err(|_| "invalid pin")?;
        let funded = market.snapshot(pin)?;
        if funded.current_root() != o.root
            || o.scope != pool.pool_scope()
            || terms.payee_owner_root != root(id)
        {
            return Err("wrong job".into());
        }
        let note = terms.channel_note(QUOTE, 10, &o.secret, o.salt);
        match buyer
            .payword_status(pool, &terms, &note, o.index.into(), &o.secret)
            .map_err(|e| format!("{e:?}"))?
        {
            PayWordStatus::Refund {
                ticks: 2,
                output,
                spent: false,
            } if output.note.amount == 6 => total += output.note.amount,
            _ => return Err("missing buyer refund".into()),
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
    eprintln!("buyer {total} = 120 change + 6 + 6 refunds, vault 242");
    Ok(())
}
