//! A Unix listener can read the trusted local publication directly.
//! A separate iroh operator receives only the privately provisioned opening
//! and asks the pinned funding peer to authenticate its observation.
use super::{
    codec,
    funding_peer::{self, Observation},
    net, quote, LiveLease, ReservationRequest, Result,
};
use dreggference_sdk::dreggfi_router::{ledger::MAX_LEDGER_BYTES, ChainShieldedPool};
use dreggference_wire::pool5::pool5_nullifier;
use std::{fs::File, io::Read, path::Path};
type Word = [u8; 32];

pub(super) fn inspect(
    r: &ReservationRequest,
    pin: Word,
    index: u64,
    secret: Word,
    salt: [u8; 24],
) -> Result<Observation> {
    let terms = r.terms;
    let amount = terms
        .registered_amount()
        .map_err(|_| "invalid reservation")?;
    let scope = r.plan.request.scope;
    let leaf = terms
        .channel_note(quote(), amount, &secret, salt)
        .commitment();
    if r.plan.request.asset != quote() || leaf != r.leaf {
        return Err("opening differs from reservation".into());
    }
    let nf = pool5_nullifier(&terms.channel_key(&secret), &leaf, index, &scope);
    Ok(Observation {
        pin,
        index,
        scope,
        asset: quote(),
        amount,
        leaf,
        nf,
    })
}

pub(super) fn local(
    root: &Path,
    id: &str,
    r: &ReservationRequest,
) -> Result<(LiveLease, Observation, Word, [u8; 24])> {
    let dir = root.join(id);
    let mut pin = [0; 32];
    let mut source = File::open(dir.join("funded.pin"))?;
    source.read_exact(&mut pin)?;
    if source.read(&mut [0])? != 0 {
        return Err("invalid ledger pin".into());
    }
    let mut bytes = Vec::new();
    File::open(dir.join("funded.bin"))?
        .take(MAX_LEDGER_BYTES as u64 + 1)
        .read_to_end(&mut bytes)?;
    let pool = ChainShieldedPool::reopen_ledger(&bytes, pin)?;
    let (o, terms) = codec::read_opening(
        &dir,
        r.terms.max_ticks,
        r.terms.unit_price,
        r.terms.expiry_slot,
    )?;
    if terms != r.terms
        || o.root != pool.current_root()
        || dir.join("timeout-claim.bin").try_exists()?
        || dir.join("exit/claim.bin").try_exists()?
    {
        return Err("wrong or closed funding".into());
    }
    let obs = inspect(r, pin, o.index.into(), o.secret, o.salt)?;
    super::check_head(pin, &pool, obs.index, terms, o.secret, o.salt)?;
    // The operator reads its clock after the ledger. A buyer within the
    // stated skew may name a slightly earlier slot for the same lease.
    let now = net().fresh()?;
    if now >= terms.expiry_slot {
        return Err("lease expired before activation".into());
    }
    let lease = LiveLease::admit_local(
        &pool,
        o.scope,
        quote(),
        obs.index,
        terms,
        o.secret,
        o.salt,
        net().schedule.earliest(now),
    )?;
    Ok((lease, obs, o.secret, o.salt))
}
pub(super) fn remote(
    peer: &Path,
    r: &ReservationRequest,
    a: &dreggference_node::paid_service::market_rpc::Activate,
) -> Result<(LiveLease, Observation)> {
    let obs = inspect(r, a.pin, a.index, a.secret, a.salt)?;
    let lease = funding_peer::admit(net(), peer, &obs, r.terms, a.secret, a.salt)?;
    Ok((lease, obs))
}
