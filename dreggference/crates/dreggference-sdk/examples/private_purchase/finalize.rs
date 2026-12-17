//! A terminal authorization can survive its transport. Never synthesize
//! one from a result, a server counter or a lower voucher.
use super::*;
use dreggference_node::paid_service::r1_group;
use dreggference_sdk::dreggfi_router::PayWordStatus;
use dreggference_wire::{pool5::pool5_nullifier, receipt::sha256};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

pub(super) fn publish_state(winner: u8, tick: u32, leaf: [u8; 32]) -> Result<()> {
    if env::var("DREGG_COMPACT_ORDER").as_deref() == Ok("1") {
        // Only after the signer has persisted the exact cumulative DTIK.
        // A missing or lower delivery cannot close the funded channel.
        let wire = fs::read("buyer/authorized")?;
        if wire != fs::read("worker/earned")?
            || wire.len() != 108
            || u32::from_le_bytes(wire[72..76].try_into()?) != tick
        {
            return Err("unresolved final authorization".into());
        }
        let root = env::var_os("DREGG_MARKET_ROOT").ok_or("missing ordered ledger")?;
        let ack = fs::read(format!("worker/ack-{tick}"))?;
        dreggference_node::paid_service::r1::finalize(
            Path::new(&root),
            leaf,
            &wire,
            ack.as_slice().try_into()?,
        )?;
    }
    let mut state = fs::File::create("state.tmp")?;
    state.write_all(&[winner, tick as u8])?;
    state.write_all(&leaf)?;
    if let Some(tag) = handoff::request_tag()? {
        state.write_all(tag.as_bytes())?;
    }
    state.sync_all()?;
    fs::rename("state.tmp", "state")?;
    fs::File::open(".")?.sync_all()?;
    Ok(())
}

// The remote marker records the key actually given to the buyer. It is
// neither an operator ACK nor evidence of an accepted withdrawal.
fn remote_primary() -> Result<bool> {
    let marker = Path::new("worker/remote.pin");
    match marker.symlink_metadata() {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            if env::var_os("DREGG_R1_PROVIDER").is_some() {
                return Err("missing remote operator pin".into());
            }
            return Ok(false);
        }
        Err(e) => return Err(e.into()),
        Ok(meta) if meta.is_file() && meta.len() == 89 => (),
        Ok(_) => return Err("invalid remote operator pin".into()),
    }
    let operator = Path::new("worker/operator.pin");
    let meta = operator.symlink_metadata()?;
    if env::var("DREGG_COMPACT_ORDER").as_deref() == Ok("1")
        || !meta.is_file()
        || meta.len() != 89
        || fs::read(marker)? != fs::read(operator)?
    {
        return Err("wrong remote operator or settlement mode".into());
    }
    Ok(true)
}

// Never promote a voucher from a local hash alone. Replay the delivery
// before opening the ordered market, even when called directly.
pub(super) fn recover() -> Result<()> {
    let guard = fs::File::open(".")?;
    guard.try_lock()?;
    let remote = remote_primary()?;
    let recorded = Path::new("state").try_exists()?;
    if !remote && recorded {
        return Err("already confirmed".into());
    }
    let dir = Path::new(if remote { "buyer" } else { "worker" });
    let (o, terms) = cold::opening(dir)?;
    let winner = if terms.payee_owner_root == root(43) {
        43
    } else if terms.payee_owner_root == root(45) {
        45
    } else {
        return Err("unknown payee".into());
    };
    let authorized = fs::read("buyer/authorized")?;
    let tick = verify(terms, o.scope, &authorized)?;
    let row = r1_group::plan(&terms, tick)?;
    if !row.terminal || (remote && (winner != 43 || terms.max_ticks != 5)) {
        return Err("expected the terminal voucher for this lease".into());
    }
    let due = row.earned.to_le_bytes();
    let note = terms.channel_note(QUOTE, terms.max_ticks * terms.unit_price, &o.secret, o.salt);
    let leaf = note.commitment();
    let nf = pool5_nullifier(
        &terms.channel_key(&o.secret),
        &leaf,
        o.index.into(),
        &o.scope,
    );
    let pin = fs::read("pin")?;
    if !(64..=72).contains(&pin.len())
        || pin[32..64] != nf
        || pin[64..] != due[..pin.len() - 64]
        || pin[..32] != fs::read(dir.join("claim.pin"))?
        || terms.payer_refund_owner_root != root(42)
    {
        return Err("wrong channel authority".into());
    }
    if !Command::new(env::var_os("PRIVATE_BUYER").ok_or("missing buyer verifier")?)
        .args(["verify", "buyer/result.bin", "buyer/result.pin"])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .status()?
        .success()
    {
        return Err("terminal delivery failed replay".into());
    }
    let record = fs::read("buyer/result.bin")?;
    let tag = handoff::request_tag()?;
    if tag.is_some() != Path::new("buyer/request.tag").try_exists()?
        || (tag.is_some() && fs::read("buyer/request.tag")? != tag.as_ref().unwrap().as_bytes())
        || record.len() != 144
        || record[8..40] != leaf
        || fs::read("buyer/result.pin")? != sha256(&[&record])
        || authorized.len() != 108
    {
        return Err("unconfirmed final delivery".into());
    }
    if remote {
        for i in 1..=tick {
            r1_group::require_publication(dir, leaf, i)?;
        }
        if recorded {
            let expected = [
                &[winner, tick as u8][..],
                &leaf,
                tag.as_deref().unwrap_or_default().as_bytes(),
            ]
            .concat();
            if pin.len() != 72 || fs::read("state")? != expected {
                return Err("remote summary differs from buyer authorization".into());
            }
        }
    }
    let market = LocalMarket::open(Path::new(
        &env::var_os("DREGG_MARKET_ROOT").ok_or("missing market")?,
    ))?;
    let funded = market.snapshot(pin[..32].try_into()?)?;
    let live = market.pool().ok_or("missing ledger")?;
    if funded.current_root() != o.root
        || funded.pool_scope() != o.scope
        || funded.live_payword_leaf(&terms, &note, o.index.into(), &o.secret) != Some(leaf)
    {
        return Err("wrong funded channel".into());
    }
    if remote {
        // A lost frame ACK leaves an ambiguous worker mirror. Observe the
        // actual first spend. Never issue a second claim or repair a mailbox.
        let Some(terminal) = market.first_spend(nf)? else {
            if live.live_payword_leaf(&terms, &note, o.index.into(), &o.secret) != Some(leaf) {
                return Err("remote channel unavailable".into());
            }
            return Ok(());
        };
        let before = market.snapshot(
            market
                .predecessor(terminal)?
                .ok_or("missing withdrawal predecessor")?,
        )?;
        let after = market.snapshot(terminal)?;
        if before.live_payword_leaf(&terms, &note, o.index.into(), &o.secret) != Some(leaf)
            || !after.is_nullifier_spent(&nf)
            || after.vault_balance(&QUOTE).checked_add(row.earned)
                != Some(before.vault_balance(&QUOTE))
        {
            return Err("wrong remote withdrawal".into());
        }
        let buyer =
            DreggFiClientWallet::from_webauthn_prf([42; 32], None).map_err(|e| format!("{e:?}"))?;
        match buyer
            .payword_status(&after, &terms, &note, o.index.into(), &o.secret)
            .map_err(|e| format!("{e:?}"))?
        {
            PayWordStatus::Refund {
                ticks,
                output,
                spent: false,
            } if ticks == u64::from(tick) && output.note.amount == row.refund => (),
            _ => return Err("remote withdrawal differs from terminal voucher".into()),
        }
        drop(market);
        if !recorded {
            let mut authority = fs::OpenOptions::new().append(true).open("pin")?;
            authority.write_all(&due[pin.len() - 64..])?;
            authority.sync_all()?;
            publish_state(winner, tick, leaf)?;
        }
        std::io::stdout().lock().write_all(&terminal)?;
        return Ok(());
    }
    if live.live_payword_leaf(&terms, &note, o.index.into(), &o.secret) != Some(leaf) {
        return Err("channel unavailable".into());
    }
    drop(market);
    let mut authority = fs::OpenOptions::new().append(true).open("pin")?;
    // A compact delivery has a separate operator receipt. A mirrored
    // voucher is insufficient, and a valid receipt can outlive the signer.
    let acknowledged = if env::var("DREGG_COMPACT_ORDER").as_deref() == Ok("1") {
        let ack = dir.join(format!("ack-{tick}"));
        if ack.try_exists()? {
            let grant = dreggference_sdk::provider_market::ReservationRequest::from_bytes(
                &fs::read(dir.join("reservation"))?,
            )?;
            if grant.leaf != leaf
                || grant.terms != terms
                || Some(grant.operator)
                    != tender::pin(winner)?
                        .as_ref()
                        .map(dreggference_node::paid_service::r1::identity)
            {
                return Err("delivery belongs to another operator or grant".into());
            }
            dreggference_node::paid_service::r1::check_delivery(
                &grant,
                pin[..32].try_into()?,
                &authorized,
                fs::read(ack)?.as_slice().try_into()?,
            )?;
            true
        } else {
            false
        }
    } else {
        match fs::read(dir.join("earned")) {
            Ok(frame) => frame == authorized,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
            Err(e) => return Err(e.into()),
        }
    };
    if !acknowledged {
        tender::credit(dir, terms, leaf, &authorized, tick)?;
    }
    let earned = receive(dir, terms, o.scope, &authorized)?;
    publish(dir, leaf, earned as u8)?;
    authority.write_all(&due[pin.len() - 64..])?;
    authority.sync_all()?;
    publish_state(winner, earned, leaf)?;
    eprintln!("reconciled final voucher tick={earned}");
    Ok(())
}
