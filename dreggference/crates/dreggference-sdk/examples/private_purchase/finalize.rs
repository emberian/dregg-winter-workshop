//! A terminal authorization can survive its transport. Never synthesize
//! one from a result, a server counter or a lower voucher.
use super::*;
use dreggference_wire::{pool5::pool5_nullifier, receipt::sha256};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

pub(super) fn publish_state(winner: u8, tick: u32, leaf: [u8; 32]) -> Result<()> {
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

// Never promote a voucher from a local hash alone. Replay the delivery
// before opening the ordered market, even when called directly.
pub(super) fn recover() -> Result<()> {
    let guard = fs::File::open(".")?;
    guard.try_lock()?;
    if Path::new("state").try_exists()? {
        return Err("already confirmed".into());
    }
    let dir = Path::new("worker");
    let (o, terms) = cold::opening(dir)?;
    let winner = if terms.payee_owner_root == root(43) {
        43
    } else if terms.payee_owner_root == root(45) {
        45
    } else {
        return Err("unknown payee".into());
    };
    let tick = terms.max_ticks.min(4);
    let due = (tick * terms.unit_price).to_le_bytes();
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
    let market = LocalMarket::open(Path::new(
        &env::var_os("DREGG_MARKET_ROOT").ok_or("missing market")?,
    ))?;
    let funded = market.snapshot(pin[..32].try_into()?)?;
    let live = market.pool().ok_or("missing ledger")?;
    if funded.current_root() != o.root
        || funded.pool_scope() != o.scope
        || live.live_payword_leaf(&terms, &note, o.index.into(), &o.secret) != Some(leaf)
    {
        return Err("channel unavailable".into());
    }
    let authorized = fs::read("buyer/authorized")?;
    let record = fs::read("buyer/result.bin")?;
    let tag = handoff::request_tag()?;
    if tag.is_some() != Path::new("buyer/request.tag").try_exists()?
        || (tag.is_some() && fs::read("buyer/request.tag")? != tag.unwrap().as_bytes())
        || record.len() != 144
        || record[8..40] != leaf
        || fs::read("buyer/result.pin")? != sha256(&[&record])
        || authorized.len() != 108
        || u64::from(verify(terms, o.scope, &authorized)?) != tick
    {
        return Err("unconfirmed final delivery".into());
    }
    drop(market);
    let mut authority = fs::OpenOptions::new().append(true).open("pin")?;
    // In split mode the local mailbox is written only after the external
    // operator durably accepted this exact frame. A missing buyer ACK must
    // not require the operator to be online a second time.
    let mirrored = match fs::read(dir.join("earned")) {
        Ok(frame) => frame == authorized,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
        Err(e) => return Err(e.into()),
    };
    if !mirrored {
        tender::credit(terms, leaf, &authorized, tick as u32)?;
    }
    let earned = receive(dir, terms, o.scope, &authorized)?;
    publish(dir, leaf, earned as u8)?;
    authority.write_all(&due[pin.len() - 64..])?;
    authority.sync_all()?;
    publish_state(winner, earned, leaf)?;
    eprintln!("reconciled final voucher tick={earned}");
    Ok(())
}
