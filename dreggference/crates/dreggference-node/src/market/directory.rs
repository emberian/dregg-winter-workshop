//! Query pinned operators concurrently. Only a durable reservation
//! over a proposed leaf permits funding a selected bid.
//!
//! Every check here is made on one network (`Deployment`). An operator dates
//! its offer at its own current slot and a buyer takes it only while that slot
//! is within the network's stated skew of the buyer's clock. The remaining
//! slots of a reservation follow from the signed offer by the network schedule,
//! so a retained reservation is rechecked from its own bytes at any later time.
//!
//! The operators a buyer may solicit come from the network's roster. A
//! trusted directory file pins each operator's endpoint, receipt key hash and
//! payee. A registry roster reads the program's on-chain operator registry:
//! every operator it admits with the required bond, reached at the iroh route
//! of its endpoint record (`DRGOPEP1`). The registry does not record a payee,
//! so a registered operator's payee is the one its bid names, and the bid
//! counts only when the registry accepts its signed offer
//! (`service_offer::Registry::verify`: signed by the operator's registered
//! receipt key, bonded, for a registered model, naming only endpoints its
//! record lists).
use super::transport::{connect_timeout, is_disconnect, recv, send};
use dreggference_node::{
    chain::ChainClient,
    market_authority::{ServedBid, Seller},
    market_network::{Deployment, Roster},
    receipt_pq::ReceiptPqKey,
    service_offer,
    worker_discovery::{registered_operators, RegisteredOperator},
};
use dreggference_wire::operator_endpoint::Route;
use solana_address::Address;
use dreggference_sdk::provider_market::{
    Acceptance, BuyerPolicy, Market, Offer, Plan, Request, ReservationRequest, SignedOffer,
    WorkerPin, MAX_BIDDERS, RESERVATION_DOMAIN,
};
use std::{
    collections::BTreeSet,
    fs::File,
    io::{self, Read, Write},
    os::unix::net::UnixStream,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

const BID: u8 = 1;
const RESERVE: u8 = 2;
const MAX_DIRECTORY: u64 = 256 * 1024;
const BID_WINDOW: Duration = Duration::from_millis(750);
type Candidate = (PathBuf, Plan, SignedOffer);

/// What a roster entry requires of an operator's bid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Pin {
    /// A trusted directory's entry: the receipt key hash and payee of every bid.
    Pinned(WorkerPin),
    /// An operator the registry admits: its Solana key and registered receipt key hash. Its
    /// bid names the payee and counts only when the registry accepts the bid's signed offer.
    Registered { operator: [u8; 32], key_hash: [u8; 32] },
}

impl Pin {
    pub(super) fn key_hash(&self) -> [u8; 32] {
        match self {
            Self::Pinned(pin) => pin.key_hash,
            Self::Registered { key_hash, .. } => *key_hash,
        }
    }
}

fn word(s: &str) -> Option<[u8; 32]> {
    if s.len() > 44 {
        return None;
    }
    let mut bytes = [0; 32];
    (bs58::decode(s).onto(&mut bytes[..]).ok()? == bytes.len()).then_some(bytes)
}

/// A malformed remote descriptor must never fall back to a local socket.
fn is_iroh(path: &Path) -> Result<bool, String> {
    let name = path.to_str().ok_or("invalid provider path")?;
    if let Some(address) = name.strip_prefix("iroh://") {
        if address.is_empty() || address.chars().any(char::is_whitespace) {
            return Err("invalid iroh endpoint".into());
        }
        return Ok(true);
    }
    if name.contains("://") || name.starts_with("iroh:") {
        return Err("unsupported provider endpoint".into());
    }
    Ok(false)
}

/// The operators a buyer may solicit on this network. `named` is the
/// DIRECTORY argument: the trusted file of the built-in workshop network,
/// and otherwise `-` or the path the description already names.
pub(super) fn roster(net: &Deployment, named: &Path) -> Result<Vec<(PathBuf, Pin)>, String> {
    let pinned = |entries: Vec<(PathBuf, WorkerPin)>| {
        entries.into_iter().map(|(endpoint, pin)| (endpoint, Pin::Pinned(pin))).collect()
    };
    match &net.roster {
        Roster::Trusted(None) => endpoints(named).map(pinned),
        Roster::Trusted(Some(file)) => {
            if named != Path::new("-") && named != file {
                return Err(format!(
                    "network {} names its roster ({}); pass - as DIRECTORY",
                    net.network,
                    file.display()
                ));
            }
            endpoints(file).map(pinned)
        }
        Roster::Registry { min_bond } => {
            if named != Path::new("-") {
                return Err(format!(
                    "network {} reads its roster from the registry; pass - as DIRECTORY",
                    net.network
                ));
            }
            let registry = registry(net)?;
            // The client has checked the cluster's genesis hash.
            let chain = net.chain()?;
            let admitted = registered_operators(&chain, &registry.program, *min_bond)
                .map_err(|e| e.to_string())?;
            registered(&chain, &registry, admitted)
        }
    }
}

/// The registry of the network's cluster and program, with the serving root its bids' grants
/// must come from.
fn registry(net: &Deployment) -> Result<service_offer::Registry, String> {
    let solana = net
        .solana
        .as_ref()
        .ok_or("registry roster needs the solana cluster")?;
    Ok(service_offer::Registry {
        program: solana.program,
        genesis: word(&solana.genesis).ok_or("solana genesis is not a base58 hash")?,
        serve_root: net
            .serve_root
            .ok_or("the network description pins no serving root (authority.serve_root)")?,
    })
}

/// That the registry of `net`'s registry roster, as it reads now, accepts `bid`'s signed offer
/// at the time the bid was signed ([`service_offer::Registry::verify`]), with the roster's least
/// bond: its signer is the registered receipt key of the operator it names, whose payee it then
/// names. The bid's freshness was checked when it was ranked; a reservation made on it is
/// rechecked here from its own bytes, when it is made and whenever a buyer resumes it.
pub(super) fn check_registered(net: &Deployment, bid: &SignedOffer) -> Result<(), String> {
    let Roster::Registry { min_bond } = &net.roster else {
        return Err("a registered route outside a registry roster".into());
    };
    let chain = net.chain()?;
    registry(net)?
        .verify(&chain, &bid.signed.to_bytes(), *min_bond, bid.signed.offer.issued_unix_s)
        .map(|_| ())
        .map_err(|e| e.to_string())
}

/// The admitted operators whose endpoint record names an iroh route, largest bond first, at
/// most [`MAX_BIDDERS`].
fn registered(
    chain: &dyn ChainClient,
    registry: &service_offer::Registry,
    mut admitted: Vec<RegisteredOperator>,
) -> Result<Vec<(PathBuf, Pin)>, String> {
    admitted.sort_by(|a, b| b.bonded_amount.cmp(&a.bonded_amount).then(a.operator.cmp(&b.operator)));
    let mut identities = BTreeSet::new();
    let mut peers = Vec::new();
    for op in admitted {
        let operator = Address::new_from_array(op.operator);
        let Some(record) = registry.endpoint(chain, &operator).map_err(|e| e.to_string())? else {
            eprintln!("Skipped registered operator {operator} (no endpoint record)");
            continue;
        };
        let route = match Route::from_entries(record.entries()) {
            Ok(route) if identities.insert(route.id) => route,
            Ok(_) => {
                eprintln!("Skipped registered operator {operator} (its route repeats another's)");
                continue;
            }
            Err(e) => {
                eprintln!("Skipped registered operator {operator} (no iroh route: {e:?})");
                continue;
            }
        };
        peers.push((
            PathBuf::from(route.to_text()),
            Pin::Registered { operator: op.operator, key_hash: op.mldsa44_pk_hash },
        ));
        if peers.len() == MAX_BIDDERS {
            break;
        }
    }
    if peers.is_empty() {
        return Err("no operator registered with the required bond names an iroh route".into());
    }
    Ok(peers)
}

/// Parse a directory or hints file. The lines carry no authority of their own.
fn endpoints(directory: &Path) -> Result<Vec<(PathBuf, WorkerPin)>, String> {
    let mut input = String::new();
    File::open(directory)
        .map_err(|e| e.to_string())?
        .take(MAX_DIRECTORY + 1)
        .read_to_string(&mut input)
        .map_err(|e| e.to_string())?;
    if input.len() as u64 > MAX_DIRECTORY {
        return Err("oversized provider directory".into());
    }
    let payee = super::escrow::worker_root()?;
    let mut paths = BTreeSet::new();
    let mut keys = BTreeSet::new();
    let mut identities = BTreeSet::new();
    let mut entries = Vec::new();
    let mut remote = None;
    for (n, line) in input.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let invalid = || format!("invalid or duplicate provider on line {}", n + 1);
        // Optional third field pins a distinct payee for this operator.
        let (prefix, last) = line.rsplit_once(char::is_whitespace).ok_or_else(invalid)?;
        let last = word(last).ok_or_else(invalid)?;
        let prefix = prefix.trim_end();
        let (name, key_hash, payee) = match prefix
            .rsplit_once(char::is_whitespace)
            .and_then(|(name, key)| word(key).map(|key| (name, key)))
        {
            Some((name, key)) => (name.trim_end(), key, last),
            None if !prefix.starts_with("iroh:") => (prefix, last, payee),
            None => return Err("iroh providers require an explicit payout pin".into()),
        };
        if name.is_empty()
            || name.chars().any(char::is_control)
            || payee == [0; 32]
            || entries.len() >= MAX_BIDDERS
        {
            return Err(invalid());
        }
        let socket = PathBuf::from(name);
        let mode = is_iroh(&socket)?;
        if mode {
            let addr = dreggference_node::paid_service::peer::parse(name)?;
            if !identities.insert(addr.id) {
                return Err(invalid());
            }
        }
        if *remote.get_or_insert(mode) != mode {
            return Err("use one transport per provider directory".into());
        }
        if key_hash == [0; 32] || !paths.insert(socket.clone()) || !keys.insert(key_hash) {
            return Err(invalid());
        }
        entries.push((socket, WorkerPin { key_hash, payee }));
    }
    if entries.is_empty() {
        return Err("empty provider directory".into());
    }
    Ok(entries)
}

/// A socket timeout applies to *one* kernel call. Reapply the remaining
/// budget before each partial read so a trickle cannot stall every buyer.
struct Reply<'a> {
    stream: &'a mut UnixStream,
    deadline: Instant,
}

impl Read for Reply<'_> {
    fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> {
        let left = self.deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            // A later provider can have a complete reply already queued.
            self.stream.set_nonblocking(true)?;
        } else {
            self.stream.set_read_timeout(Some(left))?;
        }
        self.stream.read(bytes)
    }
}

fn exchange(path: &Path, tag: u8, body: &[u8], limit: usize) -> Result<Vec<u8>, String> {
    let deadline = Instant::now() + BID_WINDOW;
    let mut stream = connect_timeout(path, BID_WINDOW)?;
    let left = deadline.saturating_duration_since(Instant::now());
    stream
        .set_write_timeout(Some(left))
        .map_err(|e| e.to_string())?;
    send(&mut stream, tag, body)?;
    let (reply, data) = recv(
        &mut Reply {
            stream: &mut stream,
            deadline,
        },
        limit,
    )?;
    if reply != tag || data.len() != limit {
        return Err("malformed provider response".into());
    }
    Ok(data)
}

/// A tender belongs to this network and was open for offers at slot `at`:
/// the operator's clock when it quotes, and afterwards the `ready_at` of the
/// signed offer, which is that same reading.
fn check_tender(net: &Deployment, t: &Request, at: u64) -> Result<(), String> {
    if t.scope != net.scope()
        || t.asset != net.asset
        || t.policy != super::policy_digest()
        || !net.schedule.tender_is_open(t.deadline, at)
        || t.buyer == [0; 32]
    {
        return Err("wrong purchase deployment, buyer, policy or expiry".into());
    }
    Ok(())
}

/// Send all local bids before collecting replies. Keep the original
/// index through every refusal or timeout so signatures cannot shift pins.
fn local_bids(peers: &[(PathBuf, Pin)], tender: Request) -> Vec<Option<ServedBid>> {
    let request = tender.to_bytes();
    let mut replies = vec![None; peers.len()];
    let mut pending = Vec::with_capacity(peers.len());
    let deadline = Instant::now() + BID_WINDOW;
    for (idx, (socket, _)) in peers.iter().enumerate() {
        let left = deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            break;
        }
        let Ok(mut stream) = connect_timeout(socket, left) else {
            continue;
        };
        if stream
            .set_write_timeout(Some(deadline.saturating_duration_since(Instant::now())))
            .is_ok()
            && send(&mut stream, BID, &request).is_ok()
        {
            pending.push((idx, stream));
        }
    }
    for (idx, mut stream) in pending {
        if let Ok((BID, reply)) = recv(
            &mut Reply {
                stream: &mut stream,
                deadline,
            },
            ServedBid::MAX_LEN,
        ) {
            replies[idx] = ServedBid::from_bytes(&reply).ok();
        }
    }
    replies
}

#[cfg(test)]
pub(super) fn ranked(
    net: &Deployment,
    directory: &Path,
    tender: Request,
    policy: BuyerPolicy,
) -> Result<Vec<Candidate>, String> {
    ranked_for(net, directory, tender, policy, None)
}

pub(super) fn ranked_for(
    net: &Deployment,
    directory: &Path,
    tender: Request,
    policy: BuyerPolicy,
    operator: Option<[u8; 32]>,
) -> Result<Vec<Candidate>, String> {
    check_tender(net, &tender, net.now()?)?;
    let mut peers = roster(net, directory)?;
    if let Some(key) = operator {
        // Never disclose even the tender to an unselected route.
        peers.retain(|(_, pin)| pin.key_hash() == key);
        if peers.is_empty() {
            return Err("no eligible bid matches the selected operator and payout".into());
        }
    }
    let replies = if is_iroh(&peers[0].0)? {
        let addresses = peers
            .iter()
            .map(|(path, _)| path.clone())
            .collect::<Vec<_>>();
        super::rpc::bids(&addresses, tender)?
    } else {
        local_bids(&peers, tender)
    };
    // The replies are compared with the buyer's clock as it reads now.
    rank_replies(net, peers, replies, tender, policy)
}

fn rank_replies(
    net: &Deployment,
    peers: Vec<(PathBuf, Pin)>,
    replies: Vec<Option<ServedBid>>,
    tender: Request,
    policy: BuyerPolicy,
) -> Result<Vec<Candidate>, String> {
    let registered = peers.iter().any(|(_, pin)| matches!(pin, Pin::Registered { .. }));
    match &net.roster {
        Roster::Registry { min_bond } if registered => {
            let (registry, chain) = (registry(net)?, net.chain()?);
            let chain: &dyn ChainClient = &chain;
            rank_checked(net, peers, replies, tender, policy, Some((&registry, chain, *min_bond)))
        }
        _ => rank_checked(net, peers, replies, tender, policy, None),
    }
}

/// [`rank_replies`] with the registry a registered operator's bid is checked against, the
/// client that reads it and the least bond: the bid's signed offer must be one the registry
/// accepts now, naming that operator.
fn rank_checked(
    net: &Deployment,
    peers: Vec<(PathBuf, Pin)>,
    replies: Vec<Option<ServedBid>>,
    tender: Request,
    policy: BuyerPolicy,
    registry: Option<(&service_offer::Registry, &dyn ChainClient, u64)>,
) -> Result<Vec<Candidate>, String> {
    if replies.len() != peers.len() {
        return Err("provider reply count differs from roster".into());
    }
    let serve_root = net.serve_root.ok_or("the network description pins no serving root (authority.serve_root)")?;
    let now_unix_s = super::unix_now()?;
    let now = net.now()?;
    let mut candidates = Vec::with_capacity(peers.len());
    for ((socket, pin), reply) in peers.into_iter().zip(replies) {
        let Some(served) = reply else {
            eprintln!(
                "No usable reply from operator {}",
                bs58::encode(pin.key_hash()).into_string()
            );
            continue;
        };
        let reason = |reason: &str| {
            eprintln!(
                "Skipped operator {} ({reason})",
                bs58::encode(pin.key_hash()).into_string()
            )
        };
        if let Err(e) = served.check(&serve_root, now_unix_s) {
            reason(&format!("no serving grant from the network's root: {e:?}"));
            continue;
        }
        let pin = match pin {
            Pin::Pinned(pin) => pin,
            Pin::Registered { operator, key_hash } => {
                let (registry, chain, min_bond) =
                    registry.ok_or("a registered operator outside a registry roster")?;
                match registry.verify(chain, &served.bid.signed.to_bytes(), min_bond, now_unix_s) {
                    Ok(signed) if signed.offer.operator == operator => {}
                    Ok(_) => {
                        reason("its bid names another operator than its registry entry");
                        continue;
                    }
                    Err(e) => {
                        reason(&e.to_string());
                        continue;
                    }
                }
                WorkerPin { key_hash, payee: served.bid.offer.payee }
            }
        };
        let signed = served.bid;
        let ask = signed.offer;
        if !net.schedule.offer_is_current(ask.ready_at, now)
            || ask.slots_per_tick != net.schedule.slots_per_tick
        {
            reason("offer dated outside the stated skew, or another schedule");
            continue;
        }
        // Award at the last slot the lease may begin, so that its finish
        // covers the whole activation window of this offer.
        let Ok(start) = net.schedule.service_start(ask.ready_at) else {
            reason("offer schedule out of range");
            continue;
        };
        if signed.offer.unit_price > policy.max_price || signed.offer.capacity < policy.ticks {
            reason("advertised price or capacity outside buyer limits");
            continue;
        }
        let Ok(plan) = Market::default().award(
            &tender,
            &policy,
            &[pin],
            std::slice::from_ref(&signed),
            start,
        ) else {
            reason("offer failed verification or eligibility checks");
            continue;
        };
        let winner = plan.leases[0];
        if winner.ticks != policy.ticks || plan.check_budget(&policy).is_err() {
            continue;
        }
        let cost =
            u128::from(plan.reserved) + u128::from(plan.switches) * u128::from(policy.switch_cost);
        candidates.push((
            (cost, plan.switches, winner.finish_by),
            (socket, plan, signed),
        ));
    }
    // Stable ordering preserves the trusted directory order on ties.
    candidates.sort_by_key(|(rank, _)| *rank);
    if candidates.is_empty() {
        return Err("no pinned provider offered the complete lease within budget".into());
    }
    Ok(candidates
        .into_iter()
        .map(|(_, candidate)| candidate)
        .collect())
}

#[cfg(test)]
pub(super) fn select(
    net: &Deployment,
    directory: &Path,
    tender: Request,
    policy: BuyerPolicy,
) -> Result<Candidate, String> {
    ranked(net, directory, tender, policy)?
        .into_iter()
        .next()
        .ok_or_else(|| "missing award".into())
}

/// The reservation is the one this network's schedule derives from its signed
/// offer. Nothing here reads a clock: whoever acts on the reservation checks
/// its own clock against `activate_before` and the tender deadline.
pub(super) fn check_selection(net: &Deployment, r: &ReservationRequest) -> Result<(), String> {
    let ask = r.offer.offer;
    check_tender(net, &r.plan.request, ask.ready_at)?;
    let [lease] = r.plan.leases.as_slice() else {
        return Err("expected one whole lease".into());
    };
    if r.index != 0
        || r.operator != lease.key_hash
        || lease.payee != ask.payee
        || Ok(r.activate_before) != net.schedule.activate_before(ask.ready_at)
        || ask.slots_per_tick != net.schedule.slots_per_tick
        || Ok(lease.finish_by) != net.schedule.finish_by(ask.ready_at, lease.ticks)
    {
        return Err("unexpected reservation route or schedule".into());
    }
    r.plan.check_terms(&[r.terms]).map_err(|e| e.to_string())
}

pub(super) fn reserve(
    net: &Deployment,
    socket: &Path,
    reservation: &ReservationRequest,
) -> Result<Acceptance, String> {
    check_selection(net, reservation)?;
    let sig: Acceptance = if is_iroh(socket)? {
        // The typed client retries only interrupted reservation deliveries.
        super::rpc::reserve(socket, reservation)?
    } else {
        let bytes = reservation.to_bytes().map_err(|e| e.to_string())?;
        // A provider can durably hold the leaf before its reply goes missing.
        // Retry the exact authenticated proposal. A busy/refused/malformed reply
        // is terminal for this candidate and never reissued under another ID.
        let mut attempts = 0;
        let reply = loop {
            attempts += 1;
            match exchange(socket, RESERVE, &bytes, std::mem::size_of::<Acceptance>()) {
                Err(e) if attempts < 3 && is_disconnect(&e) => continue,
                result => break result?,
            }
        };
        reply.try_into().map_err(|_| "wrong acceptance length")?
    };
    reservation
        .plan
        .verify_reservations(&[reservation.reservation()], &[sig], net.now()?)
        .map_err(|e| e.to_string())?;
    Ok(sig)
}

/// The operator's acceptance of a reservation it already holds, signed again
/// for a connecting buyer. The original hold checked the operator's clock.
/// Here the reservation is rechecked from its own bytes, so a live lease can
/// reconnect after its activation window has closed.
pub(super) fn accepted(
    net: &Deployment,
    reservation: &ReservationRequest,
    key: &ReceiptPqKey,
    price: u64,
    capacity: u32,
) -> Result<Acceptance, String> {
    sign_reservation(net, reservation, key, price, capacity, None)
}

fn sign_reservation(
    net: &Deployment,
    reservation: &ReservationRequest,
    key: &ReceiptPqKey,
    price: u64,
    capacity: u32,
    holds: Option<&mut super::capacity::Capacity>,
) -> Result<Acceptance, String> {
    check_selection(net, reservation)?;
    if reservation.offer.offer.payee != super::escrow::worker_root()?
        || reservation.operator != key.pk_hash()
        || reservation.offer.offer.unit_price != price
        || reservation.offer.offer.capacity != capacity
    {
        return Err("operator identity, rate or capacity changed".into());
    }
    // hold verifies the original signed quote before persisting the slot.
    // Reuse its exact digest instead of repeating signature verification.
    let digest = if let Some(holds) = holds {
        holds.hold(reservation, net.now()?)?
    } else {
        let at = net.schedule.accepted_at(reservation.offer.offer.ready_at);
        reservation
            .plan
            .reservation_digest(0, &reservation.reservation(), at)
            .map_err(|e| e.to_string())?
    };
    key.sign_message(&digest, RESERVATION_DOMAIN)
        .ok_or_else(|| "reservation signing failed".into())
}

pub(super) fn hold_reply(
    net: &Deployment,
    r: &ReservationRequest,
    key: &ReceiptPqKey,
    price: u64,
    capacity: u32,
    holds: &mut super::capacity::Capacity,
) -> Result<Acceptance, String> {
    sign_reservation(net, r, key, price, capacity, Some(holds))
}

pub(super) fn bid_reply(
    net: &Deployment,
    request: Request,
    seller: &Seller,
    price: u64,
    capacity: u32,
    holds: &super::capacity::Capacity,
) -> Result<ServedBid, String> {
    if !holds.available() {
        return Err("provider busy".into());
    }
    signed_quote(net, request, seller, price, capacity)
}

#[cfg(test)]
fn quote(
    net: &Deployment,
    data: &[u8],
    seller: &Seller,
    price: u64,
    capacity: u32,
) -> Result<Vec<u8>, String> {
    let tender = Request::from_bytes(data).map_err(|e| e.to_string())?;
    Ok(signed_quote(net, tender, seller, price, capacity)?.to_bytes())
}

/// The operator dates the offer at its own current slot and signs it, with its serving grant,
/// for its clock's window.
fn signed_quote(
    net: &Deployment,
    request: Request,
    seller: &Seller,
    price: u64,
    capacity: u32,
) -> Result<ServedBid, String> {
    let now = net.now()?;
    check_tender(net, &request, now)?;
    let offer = Offer {
        request,
        payee: super::escrow::worker_root()?,
        unit_price: price,
        capacity,
        ready_at: now,
        slots_per_tick: net.schedule.slots_per_tick,
    };
    seller.bid(offer, super::unix_now()?).map_err(|e| e.to_string())
}

pub(super) fn answer(
    net: &Deployment,
    stream: &mut impl Write,
    tag: u8,
    data: &[u8],
    seller: &Seller,
    price: u64,
    capacity: u32,
    holds: &mut super::capacity::Capacity,
) -> Result<(), String> {
    let key = seller.key();
    let reply = match tag {
        BID => Request::from_bytes(data)
            .map_err(|e| e.to_string())
            .and_then(|r| bid_reply(net, r, seller, price, capacity, holds))
            .map(|bid| bid.to_bytes()),
        RESERVE => ReservationRequest::from_bytes(data)
            .map_err(|e| e.to_string())
            .and_then(|r| {
                hold_reply(net, &r, key, price, capacity, holds).map(|sig| sig.to_vec())
            }),
        _ => Err("busy or unknown market operation".into()),
    };
    match reply {
        Ok(reply) => send(stream, tag, &reply),
        Err(_) => send(stream, 255, &[]),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_sdk::provider_market::Reservation;
    use dreggference_wire::pool5_payword::Pool5PayWordChannelTerms;
    use dreggference_node::chain::{
        AccountInfoSummary, ChainClient, ChainError, ProgramAccount, TxReceipt,
    };
    use dreggference_node::worker_discovery::full_pass::queue::RETAINED_PER_SLOT as RETAINED;
    use dreggference_sdk::{
        ed448_slash::node_id_pda, model_pda, operator_bond_pda,
        operator_endpoint::operator_endpoint_pda,
    };
    use dreggference_wire::{
        ed448_slash::OperatorNodeIdentity,
        operator_endpoint::{kind, push_entry, OperatorEndpoint},
        pool5::pool5_scope,
        protocol::{ModelRecord, OperatorBond},
    };
    use solana_address::Address;
    use std::{fs, os::unix::net::UnixListener, sync::mpsc, thread, time::Instant};

    const SLOT: u64 = 20;
    /// The built-in workshop network with its own manual clock at slot 20.
    fn net() -> Deployment {
        Deployment::workshop()
    }

    /// A workshop operator whose bids carry the workshop root's serving grant.
    fn seller(seed: u8) -> Seller {
        Seller::workshop(
            [seed; 57],
            dreggference_node::market_authority::local_endpoint("/operator.sock").unwrap(),
            4_000_000_000,
        )
        .unwrap()
    }

    #[test]
    fn pinned_bids_and_acceptance_across_actual_sockets() {
        let tmp = tempfile::tempdir().unwrap();
        let directory = tmp.path().join("providers");
        let tender = Request {
            id: Request::job_id([6; 32], [7; 32]),
            model_plan: [8; 32],
            scope: pool5_scope(&[1; 32], &[2; 32], &[3; 32]),
            policy: super::super::policy_digest(),
            asset: super::super::quote(),
            buyer: [44; 32],
            deadline: 500,
        };
        let policy = BuyerPolicy {
            ticks: 5,
            cap: 20,
            max_price: 4,
            incumbent: None,
            switch_cost: 0,
        };
        let mut roster = String::new();
        let mut workers = Vec::new();
        let mut pins = Vec::new();
        // Cheapest ask has the wrong key. Next cheapest has partial capacity.
        // The two complete 3-unit quotes tie. Keep the first pinned worker.
        for (i, (price, capacity, connections)) in
            [(1, 5, 1), (2, 4, 1), (4, 5, 2), (3, 5, 3), (3, 5, 1)]
                .into_iter()
                .enumerate()
        {
            let path = tmp.path().join(format!("op{i}"));
            let socket = UnixListener::bind(&path).unwrap();
            socket.set_nonblocking(true).unwrap();
            let (tx, rx) = mpsc::channel();
            workers.push(thread::spawn(move || {
                let seller = seller(30 + i as u8);
                let key = seller.receipt_key();
                let state = tempfile::tempdir().unwrap();
                let mut holds =
                    super::super::capacity::Capacity::open(state.path(), key.pk_hash(), false, net().schedule)
                        .unwrap();
                tx.send(key.pk_hash()).unwrap();
                let deadline = Instant::now() + Duration::from_secs(15);
                for _ in 0..connections {
                    let mut stream = loop {
                        match socket.accept() {
                            Ok((s, _)) => break s,
                            Err(e)
                                if e.kind() == std::io::ErrorKind::WouldBlock
                                    && Instant::now() < deadline =>
                            {
                                thread::sleep(Duration::from_millis(1));
                            }
                            Err(e) => panic!("missing buyer connection: {e}"),
                        }
                    };
                    stream.set_nonblocking(false).unwrap();
                    stream
                        .set_read_timeout(Some(Duration::from_secs(5)))
                        .unwrap();
                    let (tag, bytes) = recv(&mut stream, ReservationRequest::MAX_LEN).unwrap();
                    answer(&net(), &mut stream, tag, &bytes, &seller, price, capacity, &mut holds).unwrap();
                }
            }));
            let pin = rx.recv().unwrap();
            pins.push(pin);
            let trusted = if i == 0 { [99; 32] } else { pin };
            roster.push_str(&format!(
                "{} {}\n",
                path.display(),
                bs58::encode(trusted).into_string()
            ));
        }
        fs::write(&directory, &roster).unwrap();
        let (socket, plan, bid) = select(&net(), &directory, tender, policy).unwrap();
        assert_eq!(socket, tmp.path().join("op3"));
        assert_eq!(plan.reserved, 15);
        assert_eq!(plan.leases[0].key_hash, pins[3]);
        let terms = Pool5PayWordChannelTerms::open_from_seed(
            &[12; 32],
            5,
            3,
            500,
            bid.offer.payee,
            tender.buyer,
        )
        .unwrap();
        let leaf = terms
            .channel_note(tender.asset, 15, &[13; 32], [14; 24])
            .commitment();
        let r = ReservationRequest::new(
            &plan,
            0,
            Reservation {
                operator: pins[3],
                offer: &bid,
                terms,
                leaf,
                activate_before: 21,
            },
        )
        .unwrap();
        assert!(reserve(&net(), &tmp.path().join("op2"), &r).is_err());
        let signature = reserve(&net(), &socket, &r).unwrap();
        assert_eq!(reserve(&net(), &socket, &r).unwrap(), signature);
        let mut altered = r.clone();
        altered.leaf[0] ^= 1;
        assert!(plan
            .verify_reservations(&[altered.reservation()], &[signature], SLOT)
            .is_err());
        for worker in workers {
            worker.join().unwrap();
        }
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn full_socket_backlog_does_not_block_another_provider() {
        use std::os::fd::AsRawFd;
        let dir = tempfile::tempdir().unwrap();
        let busy = dir.path().join("busy");
        let good = dir.path().join("good");
        let blocked = UnixListener::bind(&busy).unwrap();
        // SAFETY: the listener owns the descriptor. Linux permits one queued
        // connection at backlog zero. No accept occurs while ranking.
        assert_eq!(unsafe { libc::listen(blocked.as_raw_fd(), 0) }, 0);
        let _queued = std::os::unix::net::UnixStream::connect(&busy).unwrap();
        let listener = UnixListener::bind(&good).unwrap();
        let seller = seller(44);
        let key = seller.receipt_key();
        let roster = dir.path().join("directory");
        fs::write(
            &roster,
            format!(
                "{} {}\n{} {}\n",
                busy.display(),
                bs58::encode([18; 32]).into_string(),
                good.display(),
                bs58::encode(key.pk_hash()).into_string()
            ),
        )
        .unwrap();
        let tender = Request {
            id: Request::job_id([15; 32], [16; 32]),
            model_plan: [9; 32],
            scope: pool5_scope(&[1; 32], &[2; 32], &[3; 32]),
            policy: super::super::policy_digest(),
            asset: super::super::quote(),
            buyer: [42; 32],
            deadline: 500,
        };
        let policy = BuyerPolicy {
            ticks: 2,
            cap: 8,
            max_price: 4,
            incumbent: None,
            switch_cost: 0,
        };
        let (release, stop) = mpsc::channel();
        // Bound this test even if a future change restores blocking connect.
        let guard = thread::spawn(move || {
            let timely = stop.recv_timeout(Duration::from_secs(3)).is_ok();
            drop(blocked);
            timely
        });
        let serve = thread::spawn(move || {
            let (mut s, _) = listener.accept().unwrap();
            let (BID, body) = recv(&mut s, Request::LEN).unwrap() else {
                panic!("expected bid")
            };
            send(&mut s, BID, &quote(&net(), &body, &seller, 3, 2).unwrap()).unwrap();
        });
        let (chosen, _, _) = select(&net(), &roster, tender, policy).unwrap();
        let _ = release.send(());
        assert!(guard.join().unwrap(), "buyer waited on a full listen queue");
        serve.join().unwrap();
        assert_eq!(chosen, good);
    }

    #[test]
    fn fanout_and_before_funding_fallback_across_real_sockets() {
        let root = tempfile::tempdir().unwrap();
        let first = root.path().join("best");
        let second = root.path().join("next");
        let primary = UnixListener::bind(&first).unwrap();
        let fallback = UnixListener::bind(&second).unwrap();
        let sa = seller(78);
        let a = sa.receipt_key();
        let sb = seller(79);
        let b = sb.receipt_key();
        let payee = super::super::escrow::worker_root().unwrap();
        let directory = root.path().join("directory");
        let mut roster = String::new();
        for (socket, key) in [(&first, a.pk_hash()), (&second, b.pk_hash())] {
            roster.push_str(&format!(
                "{} {} {}\n",
                socket.display(),
                bs58::encode(key).into_string(),
                bs58::encode(payee).into_string()
            ));
        }
        fs::write(&directory, roster).unwrap();
        let request = Request {
            id: Request::job_id([12; 32], [23; 32]),
            model_plan: [11; 32],
            scope: pool5_scope(&[1; 32], &[2; 32], &[3; 32]),
            policy: super::super::policy_digest(),
            asset: super::super::quote(),
            buyer: [42; 32],
            deadline: 500,
        };
        let policy = BuyerPolicy {
            ticks: 3,
            cap: 9,
            max_price: 3,
            incumbent: None,
            switch_cost: 0,
        };
        // The cheaper operator cannot respond until both bids are in flight.
        // Drop its listener before quoting, so a later reserve must fail.
        let (notify, heard) = mpsc::channel();
        let one = thread::spawn(move || {
            let (mut s, _) = primary.accept().unwrap();
            let (BID, bytes) = recv(&mut s, Request::LEN).unwrap() else {
                panic!("expected bid")
            };
            drop(primary);
            heard.recv_timeout(Duration::from_secs(2)).unwrap();
            send(&mut s, BID, &quote(&net(), &bytes, &sa, 1, 3).unwrap()).unwrap();
        });
        let two = thread::spawn(move || {
            let state = tempfile::tempdir().unwrap();
            let mut holds =
                super::super::capacity::Capacity::open(state.path(), b.pk_hash(), false, net().schedule).unwrap();
            let mut first_request = None;
            for expected in [BID, RESERVE, RESERVE] {
                let (mut s, _) = fallback.accept().unwrap();
                let (tag, bytes) = recv(&mut s, ReservationRequest::MAX_LEN).unwrap();
                assert_eq!(tag, expected);
                if tag == BID {
                    notify.send(()).unwrap();
                } else if let Some(original) = &first_request {
                    assert_eq!(&bytes, original);
                } else {
                    // Lose the reply after signing and committing the hold,
                    // then recover the listener's state from its durable file.
                    let r = ReservationRequest::from_bytes(&bytes).unwrap();
                    sign_reservation(&net(), &r, &b, 3, 3, Some(&mut holds)).unwrap();
                    first_request = Some(bytes);
                    drop(holds);
                    holds = super::super::capacity::Capacity::open(state.path(), b.pk_hash(), true, net().schedule)
                        .unwrap();
                    assert!(!holds.available());
                    continue;
                }
                answer(&net(), &mut s, tag, &bytes, &sb, 3, 3, &mut holds).unwrap();
            }
            assert!(!holds.available());
        });
        let choices = ranked(&net(), &directory, request, policy).unwrap();
        assert_eq!(
            choices
                .iter()
                .map(|(_, p, _)| p.reserved)
                .collect::<Vec<_>>(),
            vec![3, 9]
        );
        let mut activated = None;
        for (socket, plan, bid) in choices {
            let terms = Pool5PayWordChannelTerms::open_from_seed(
                &[55; 32],
                3,
                bid.offer.unit_price,
                500,
                bid.offer.payee,
                request.buyer,
            )
            .unwrap();
            let leaf = terms
                .channel_note(request.asset, plan.reserved, &[6; 32], [7; 24])
                .commitment();
            let r = ReservationRequest::new(
                &plan,
                0,
                Reservation {
                    operator: plan.leases[0].key_hash,
                    offer: &bid,
                    terms,
                    leaf,
                    activate_before: SLOT + 1,
                },
            )
            .unwrap();
            if reserve(&net(), &socket, &r).is_ok() {
                activated = Some(socket);
                break;
            }
        }
        assert_eq!(activated.as_ref(), Some(&second));
        one.join().unwrap();
        two.join().unwrap();
    }

    #[test]
    fn activation_rechecks_the_original_operator_terms_for_each_buyer() {
        let seller = seller(50);
        let key = seller.receipt_key();
        let other = ReceiptPqKey::from_xi(&[51; 32]);
        let policy = BuyerPolicy {
            ticks: 3,
            cap: 9,
            max_price: 3,
            incumbent: None,
            switch_cost: 0,
        };
        let mut prior = None;
        for id in [42, 44] {
            let tender = Request {
                id: Request::job_id([9; 32], [id; 32]),
                model_plan: [8; 32],
                scope: pool5_scope(&[1; 32], &[2; 32], &[3; 32]),
                policy: super::super::policy_digest(),
                asset: super::super::quote(),
                buyer: [id; 32],
                deadline: 500,
            };
            let served = quote(&net(), &tender.to_bytes(), &seller, 3, 5).unwrap();
            let signed = ServedBid::from_bytes(&served).unwrap().bid;
            let bytes = signed.to_bytes();
            let pin = WorkerPin {
                key_hash: key.pk_hash(),
                payee: super::super::escrow::worker_root().unwrap(),
            };
            let plan = Market::default()
                .award_wire(&tender, &policy, &[pin], &[&bytes], SLOT)
                .unwrap();
            let terms = Pool5PayWordChannelTerms::open_from_seed(
                &[id; 32],
                3,
                3,
                500,
                pin.payee,
                tender.buyer,
            )
            .unwrap();
            let leaf = terms
                .channel_note(tender.asset, 9, &[12; 32], [13; 24])
                .commitment();
            let r = ReservationRequest::new(
                &plan,
                0,
                Reservation {
                    operator: pin.key_hash,
                    offer: &signed,
                    terms,
                    leaf,
                    activate_before: 21,
                },
            )
            .unwrap();
            let signature = accepted(&net(), &r, &key, 3, 5).unwrap();
            assert!(accepted(&net(), &r, &other, 3, 5).is_err());
            assert!(accepted(&net(), &r, &key, 4, 5).is_err());
            assert!(accepted(&net(), &r, &key, 3, 4).is_err());
            if let Some(previous) = prior {
                assert!(plan
                    .verify_reservations(&[r.reservation()], &[previous], SLOT)
                    .is_err());
            }
            let mut changed = tender;
            changed.policy[0] ^= 1;
            assert!(quote(&net(), &changed.to_bytes(), &seller, 3, 5).is_err());
            prior = Some(signature);
        }
    }

    #[test]
    fn iroh_directory_requires_distinct_pinned_peers_and_explicit_payouts(
    ) -> super::super::Result<()> {
        let tmp = tempfile::tempdir()?;
        let file = tmp.path().join("roster");
        let id = iroh::SecretKey::from_bytes(&[42; 32]).public();
        let url = format!("iroh://{id}@127.0.0.1:7070");
        let a = bs58::encode([1; 32]).into_string();
        let b = bs58::encode([2; 32]).into_string();
        let payer = bs58::encode([3; 32]).into_string();
        let row = format!("{url} {a} {payer}");
        fs::write(&file, &row)?;
        let roster = endpoints(&file)?;
        assert_eq!(roster[0].0, PathBuf::from(&url));
        assert_eq!(roster[0].1.payee, [3; 32]);
        for invalid in [
            format!("{url} {a}"),
            format!("{row}\n/local {b} {payer}"),
            format!("{row}\niroh://{id}@127.0.0.1:8080 {b} {payer}"),
            format!("iroh://{id}@127.0.0.1:0 {a} {payer}"),
            format!("unknown://operator {b} {payer}"),
        ] {
            fs::write(&file, invalid)?;
            assert!(endpoints(&file).is_err());
        }
        Ok(())
    }

    #[test]
    fn typed_bid_positions_and_acceptance_must_match_original_pins() -> super::super::Result<()> {
        let tmp = tempfile::tempdir()?;
        let seller = seller(71);
        let key = seller.receipt_key();
        let mut holds = super::super::capacity::Capacity::open(tmp.path(), key.pk_hash(), false, net().schedule)?;
        let tender = Request {
            id: [1; 32],
            model_plan: [2; 32],
            policy: super::super::policy_digest(),
            scope: pool5_scope(&[1; 32], &[2; 32], &[3; 32]),
            asset: super::super::quote(),
            buyer: [42; 32],
            deadline: 500,
        };
        let policy = BuyerPolicy {
            ticks: 2,
            cap: 6,
            max_price: 3,
            incumbent: None,
            switch_cost: 0,
        };
        let ask = bid_reply(&net(), tender, &seller, 3, 2, &holds)?;
        let payee = ask.bid.offer.payee;
        let slots = vec![
            (
                PathBuf::from("first"),
                Pin::Pinned(WorkerPin {
                    key_hash: [2; 32],
                    payee,
                }),
            ),
            (
                PathBuf::from("second"),
                Pin::Pinned(WorkerPin {
                    key_hash: key.pk_hash(),
                    payee,
                }),
            ),
        ];
        assert!(rank_replies(&net(), slots.clone(), vec![Some(ask.clone())], tender, policy).is_err());
        assert!(
            rank_replies(&net(), slots.clone(), vec![Some(ask.clone()), None], tender, policy).is_err()
        );
        let ranked = rank_replies(&net(), slots, vec![None, Some(ask)], tender, policy)?;
        let (chosen, plan, signed) = &ranked[0];
        assert_eq!(chosen, Path::new("second"));
        let terms =
            Pool5PayWordChannelTerms::open_from_seed(&[4; 32], 2, 3, 500, payee, tender.buyer)
                .unwrap();
        let leaf = terms
            .channel_note(tender.asset, 6, &[8; 32], [9; 24])
            .commitment();
        let r = ReservationRequest::new(
            plan,
            0,
            Reservation {
                operator: key.pk_hash(),
                offer: signed,
                terms,
                leaf,
                activate_before: 21,
            },
        )?;
        let sig = hold_reply(&net(), &r, &key, 3, 2, &mut holds)?;
        assert!(bid_reply(&net(), tender, &seller, 3, 2, &holds).is_err());
        assert_eq!(hold_reply(&net(), &r, &key, 3, 2, &mut holds)?, sig);
        plan.verify_reservations(&[r.reservation()], &[sig], SLOT)?;
        Ok(())
    }

    #[test]
    fn directory_requires_distinct_endpoints_and_prior_key_hashes() {
        let tmp = tempfile::tempdir().unwrap();
        let file = tmp.path().join("roster");
        let a = bs58::encode([1; 32]).into_string();
        let b = bs58::encode([2; 32]).into_string();
        for bad in [
            "".to_string(),
            "one".to_string(),
            "one untrusted".to_string(),
            format!("one {a}\none {b}"),
            format!("one {a}\ntwo {a}"),
            format!("one {}", bs58::encode([0; 32]).into_string()),
        ] {
            fs::write(&file, bad).unwrap();
            assert!(endpoints(&file).is_err());
        }
    }

    fn tender_for(net: &Deployment, id: u8, deadline: u64) -> Request {
        Request {
            id: [id; 32],
            model_plan: [2; 32],
            policy: super::super::policy_digest(),
            scope: net.scope(),
            asset: net.asset,
            buyer: [42; 32],
            deadline,
        }
    }

    fn two_ticks() -> BuyerPolicy {
        BuyerPolicy {
            ticks: 2,
            cap: 6,
            max_price: 3,
            incumbent: None,
            switch_cost: 0,
        }
    }

    fn reservation(
        net: &Deployment,
        plan: &Plan,
        offer: &SignedOffer,
        seed: u8,
    ) -> ReservationRequest {
        let tender = plan.request;
        let terms = Pool5PayWordChannelTerms::open_from_seed(
            &[seed; 32],
            2,
            3,
            tender.deadline,
            offer.offer.payee,
            tender.buyer,
        )
        .unwrap();
        let leaf = terms
            .channel_note(tender.asset, 6, &[8; 32], [9; 24])
            .commitment();
        ReservationRequest::new(
            plan,
            0,
            Reservation {
                operator: offer.pk_hash(),
                offer,
                terms,
                leaf,
                activate_before: net
                    .schedule
                    .activate_before(offer.offer.ready_at)
                    .unwrap(),
            },
        )
        .unwrap()
    }

    /// The control for the clock seam: on the workshop network every slot of
    /// an offer, an award and a reservation is the value the fixed-slot code
    /// wrote, so the signed bytes are the ones the local flows always signed.
    #[test]
    fn workshop_network_signs_the_slots_it_always_has() -> super::super::Result<()> {
        let net = net();
        let tmp = tempfile::tempdir()?;
        let seller = seller(72);
        let key = seller.receipt_key();
        let mut holds =
            super::super::capacity::Capacity::open(tmp.path(), key.pk_hash(), false, net.schedule)?;
        assert_eq!(net.schedule.deadline(net.now()?)?, 500);
        let tender = tender_for(&net, 5, 500);
        let ask = bid_reply(&net, tender, &seller, 3, 2, &holds)?;
        let fixed = Offer {
            request: tender,
            payee: super::super::escrow::worker_root()?,
            unit_price: 3,
            capacity: 2,
            ready_at: 20,
            slots_per_tick: 1,
        };
        assert_eq!(ask.bid.offer, fixed);
        // ML-DSA signing here is deterministic, so equal statements give equal bytes.
        let resigned = fixed.sign(ask.bid.signed.offer.clone(), *key.pk(), |m, c| key.sign_message(m, c))?;
        assert!(ask.bid.to_bytes() == resigned.to_bytes());
        let pin = WorkerPin {
            key_hash: key.pk_hash(),
            payee: fixed.payee,
        };
        let ranked = rank_replies(
            &net,
            vec![(PathBuf::from("only"), Pin::Pinned(pin))],
            vec![Some(ask)],
            tender,
            two_ticks(),
        )?;
        let (_, plan, signed) = &ranked[0];
        assert_eq!(plan.leases[0].finish_by, 22);
        let at_fixed_slot = Market::default().award(
            &tender,
            &two_ticks(),
            &[pin],
            std::slice::from_ref(signed),
            20,
        )?;
        assert_eq!(plan, &at_fixed_slot);
        let r = reservation(&net, plan, signed, 4);
        assert_eq!(r.activate_before, 21);
        let sig = hold_reply(&net, &r, &key, 3, 2, &mut holds)?;
        let digest = plan.reservation_digest(0, &r.reservation(), 20)?;
        assert!(Some(sig) == key.sign_message(&digest, RESERVATION_DOMAIN));
        assert!(accepted(&net, &r, &key, 3, 2)? == sig);
        Ok(())
    }

    /// Two parties of one network with separate clocks, an activation window
    /// of eight slots and a stated skew of three.
    #[test]
    fn a_moving_clock_dates_offers_and_closes_their_windows() -> super::super::Result<()> {
        let party = |slot: u64| -> super::super::Result<Deployment> {
            let mut net = Deployment::workshop();
            net.schedule = dreggference_node::market_network::Schedule {
                activation_slots: 8,
                slots_per_tick: 2,
                horizon_slots: 400,
                skew_slots: 3,
            };
            net.clock()?.tell(slot)?;
            Ok(net)
        };
        let (buyer, operator) = (party(1_000)?, party(1_002)?);
        let tmp = tempfile::tempdir()?;
        let seller = seller(73);
        let key = seller.receipt_key();
        let open = |resume| {
            super::super::capacity::Capacity::open(
                tmp.path(),
                key.pk_hash(),
                resume,
                operator.schedule,
            )
        };
        let mut holds = open(false)?;
        let tender = tender_for(&buyer, 6, buyer.schedule.deadline(buyer.now()?)?);
        assert_eq!(tender.deadline, 1_400);
        // A tender written for another horizon is not this network's.
        assert!(bid_reply(&operator, tender_for(&buyer, 7, 1_500), &seller, 3, 2, &holds).is_err());
        let ask = bid_reply(&operator, tender, &seller, 3, 2, &holds)?;
        assert_eq!((ask.bid.offer.ready_at, ask.bid.offer.slots_per_tick), (1_002, 2));
        let pin = WorkerPin {
            key_hash: key.pk_hash(),
            payee: ask.bid.offer.payee,
        };
        let rank = |net: &Deployment| {
            rank_replies(
                net,
                vec![(PathBuf::from("only"), Pin::Pinned(pin))],
                vec![Some(ask.clone())],
                tender,
                two_ticks(),
            )
        };
        let ranked = rank(&buyer)?;
        let (_, plan, signed) = &ranked[0];
        // Service may begin as late as slot 1009 and takes two steps of two slots.
        assert_eq!(plan.leases[0].finish_by, 1_013);
        let r = reservation(&buyer, plan, signed, 4);
        assert_eq!(r.activate_before, 1_010);
        check_selection(&buyer, &r)?;
        // The same offer read four slots later is outside the stated skew.
        buyer.clock()?.tell(1_006)?;
        assert!(rank(&buyer).is_err());
        // A reservation for another window than the schedule derives is refused.
        let mut shifted = r.clone();
        shifted.activate_before += 1;
        assert!(check_selection(&operator, &shifted).is_err());

        // The operator holds capacity up to the last slot of the window.
        operator.clock()?.tell(1_009)?;
        let sig = hold_reply(&operator, &r, &key, 3, 2, &mut holds)?;
        plan.verify_reservations(&[r.reservation()], &[sig], 1_009)?;
        assert!(!holds.available());
        // A second reservation that arrives when the window has closed is refused.
        operator.clock()?.tell(1_010)?;
        let late = reservation(&buyer, plan, signed, 5);
        assert!(hold_reply(&operator, &late, &key, 3, 2, &mut holds).is_err());
        // The first one was never activated in its window, so the clock
        // released its hold. Its pair still refuses a replay.
        assert!(holds.available());
        assert_eq!(holds.remaining_jobs(), RETAINED - 1);
        let observed = dreggference_node::paid_service::unix::funding_peer::Observation {
            pin: [23; 32],
            scope: tender.scope,
            asset: tender.asset,
            leaf: r.leaf,
            index: 2,
            nf: [33; 32],
            amount: plan.reserved,
        };
        assert!(holds.activate_funded(&r, observed, 1_010).is_err());
        // A held or active reservation is still recognised from its own bytes.
        assert!(accepted(&operator, &r, &key, 3, 2)? == sig);
        // At the tender deadline the channel can never be admitted again.
        // The pair is dropped and its place in the replay bound is free.
        drop(holds);
        let mut holds = open(true)?;
        assert!(!holds.expire(1_399)?);
        assert!(holds.expire(1_400)?);
        assert_eq!(holds.remaining_jobs(), RETAINED);
        Ok(())
    }

    /// An activated lease keeps its capacity through reconnects after the
    /// activation window and gives it back when the channel expires.
    #[test]
    fn an_active_lease_outlives_its_window_and_ends_at_expiry() -> super::super::Result<()> {
        let mut net = Deployment::workshop();
        net.schedule.activation_slots = 4;
        net.schedule.horizon_slots = 100;
        let tmp = tempfile::tempdir()?;
        let seller = seller(74);
        let key = seller.receipt_key();
        let mut holds =
            super::super::capacity::Capacity::open(tmp.path(), key.pk_hash(), false, net.schedule)?;
        let tender = tender_for(&net, 8, 120);
        let ask = bid_reply(&net, tender, &seller, 3, 2, &holds)?;
        let pin = WorkerPin {
            key_hash: key.pk_hash(),
            payee: ask.bid.offer.payee,
        };
        let ranked = rank_replies(
            &net,
            vec![(PathBuf::from("only"), Pin::Pinned(pin))],
            vec![Some(ask)],
            tender,
            two_ticks(),
        )?;
        let (_, plan, signed) = &ranked[0];
        let r = reservation(&net, plan, signed, 4);
        assert_eq!(r.activate_before, 24);
        hold_reply(&net, &r, &key, 3, 2, &mut holds)?;
        let observed = dreggference_node::paid_service::unix::funding_peer::Observation {
            pin: [23; 32],
            scope: tender.scope,
            asset: tender.asset,
            leaf: r.leaf,
            index: 2,
            nf: [33; 32],
            amount: plan.reserved,
        };
        holds.activate_funded(&r, observed, 23)?;
        // A reconnect of the same lease long after the window.
        assert!(!holds.expire(90)?);
        holds.activate_funded(&r, observed, 90)?;
        assert!(!holds.available());
        assert!(holds.expire(120)?);
        assert!(holds.available());
        assert_eq!(holds.remaining_jobs(), RETAINED);
        Ok(())
    }

    /// A `ChainClient` over a fixed set of accounts, all owned by `program`, as the registry
    /// reads them.
    struct Chain {
        program: Address,
        accounts: Vec<(Address, Vec<u8>)>,
    }

    impl Chain {
        fn put(&mut self, at: Address, data: Vec<u8>) {
            self.accounts.retain(|(a, _)| *a != at);
            self.accounts.push((at, data));
        }

        fn enroll(&mut self, operator: [u8; 32], ed448_pk: [u8; 57], key_hash: [u8; 32], verified: u8, bond: u64) {
            let address = Address::new_from_array(operator);
            let identity = OperatorNodeIdentity {
                operator,
                operator_id: operator,
                ed448_pk,
                x448_pk: [2; 56],
                pq_root: [3; 32],
                verified,
                bump: 0,
                mldsa44_pk_hash: key_hash,
                prev_operator_id: [0; 32],
                prev_ed448_pk: [0; 57],
                prev_pq_root: [0; 32],
                prev_mldsa44_pk_hash: [0; 32],
                rotated_at_slot: 0,
                prev_valid_until_slot: 0,
                generation: 0,
            };
            let mut data = vec![0; OperatorNodeIdentity::LEN];
            identity.pack(&mut data).unwrap();
            self.put(node_id_pda(&self.program, &address).0, data);
            let bond = OperatorBond {
                operator,
                vault: [4; 32],
                bonded_amount: bond,
                unbonding_amount: 0,
                unbond_requested_slot: 0,
                unbond_ready_slot: 0,
                withdraw_locked_until_slot: 0,
                epochs_clean: 0,
                reputation_weight: 0,
                slashed_count: 0,
                active_challenges: 0,
                active_disputes: 0,
                total_slashed: 0,
                auto_compound: 0,
                active: 1,
                bump: 0,
                vault_bump: 0,
                last_clean_epoch: 0,
            };
            let mut data = vec![0; OperatorBond::LEN];
            bond.pack(&mut data).unwrap();
            self.put(operator_bond_pda(&self.program, &address).0, data);
        }

        /// The operator's endpoint record (`DRGOPEP1`) listing `entries`.
        fn publish(&mut self, operator: [u8; 32], entries: &[u8]) {
            let mut record = OperatorEndpoint {
                operator,
                published_slot: 1,
                bump: 0,
                len: entries.len() as u16,
                entries: [0; dreggference_wire::operator_endpoint::MAX_ENTRIES_LEN],
            };
            record.entries[..entries.len()].copy_from_slice(entries);
            let mut data = vec![0; OperatorEndpoint::LEN];
            record.pack(&mut data).unwrap();
            self.put(operator_endpoint_pda(&self.program, &Address::new_from_array(operator)).0, data);
        }

        fn model(&mut self, model_id: u64, root: [u8; 32]) {
            let record = ModelRecord {
                model_id,
                registrar: [1; 32],
                ptq1_merkle_root: root,
                dim_m: 128,
                dim_k: 256,
                dim_n: 256,
                dim_r: 128,
                num_layers: 1,
                block_admissible_flag: 1,
                creator_royalty_pubkey: [0; 32],
                royalty_bps: 0,
                bump: 255,
                w_mat_root: [0; 32],
                h_mat_root: [0; 32],
                case_a_len: 0,
                scale_mode: 0,
                scale_shift_s: 0,
            };
            let mut data = vec![0; ModelRecord::LEN];
            record.pack(&mut data).unwrap();
            self.put(model_pda(&self.program, model_id).0, data);
        }

        fn data(&self, address: &Address) -> Option<&Vec<u8>> {
            self.accounts.iter().find(|(at, _)| at == address).map(|(_, data)| data)
        }
    }

    impl ChainClient for Chain {
        fn get_slot(&self) -> Result<u64, ChainError> {
            Ok(0)
        }
        fn get_account_info(&self, _: &Address) -> Result<Option<AccountInfoSummary>, ChainError> {
            unreachable!("not read")
        }
        fn get_account_data(&self, address: &Address) -> Result<Option<Vec<u8>>, ChainError> {
            Ok(self.data(address).cloned())
        }
        fn get_account_owner(&self, address: &Address) -> Result<Option<Address>, ChainError> {
            Ok(self.data(address).map(|_| self.program))
        }
        fn get_lamports(&self, _: &Address) -> Result<u64, ChainError> {
            unreachable!("not read")
        }
        fn get_program_accounts(
            &self,
            program: &Address,
            discriminator: &[u8; 8],
        ) -> Result<Vec<ProgramAccount>, ChainError> {
            Ok(self
                .accounts
                .iter()
                .filter(|(_, data)| program == &self.program && data.starts_with(discriminator))
                .map(|(address, data)| ProgramAccount {
                    address: *address,
                    data: data.clone(),
                    lamports: 1,
                })
                .collect())
        }
        fn send_and_confirm(
            &mut self,
            _: &[solana_instruction::Instruction],
            _: &dyn solana_signer::Signer,
            _: &[&dyn solana_signer::Signer],
        ) -> Result<TxReceipt, ChainError> {
            unreachable!("nothing is sent")
        }
        fn request_airdrop(&mut self, _: &Address, _: u64) -> Result<String, ChainError> {
            unreachable!("nothing is sent")
        }
    }

    #[test]
    fn registry_roster_reaches_admitted_operators_by_route_and_takes_the_payee_their_bid_names(
    ) -> super::super::Result<()> {
        // The workshop network's program and cluster.
        let program = Address::new_from_array([1; 32]);
        let mut chain = Chain {
            program,
            accounts: Vec::new(),
        };
        let key = |seed: u8| ReceiptPqKey::from_xi(&[seed; 32]).pk_hash();
        let route = |seed: u8| Route {
            id: [seed; 32],
            direct: Vec::new(),
            relays: vec!["https://relay.invalid/".into()],
        };
        for (seed, verified, bond) in [(1, 1, 5_000), (2, 1, 10), (3, 0, 5_000), (4, 1, 5_000), (5, 1, 5_000)] {
            chain.enroll([seed; 32], [1; 57], key(80 + seed), verified, bond);
        }
        for seed in [1, 2, 3] {
            chain.publish([seed; 32], &route(seed).to_entries());
        }
        // Operator 5's record names a session URL and no iroh route; operator 4 has none.
        let mut session = Vec::new();
        push_entry(&mut session, kind::SESSION, b"wss://operator.invalid/s").unwrap();
        chain.publish([5; 32], &session);
        let net = net();
        let registry = service_offer::Registry {
            program,
            genesis: [2; 32],
            serve_root: net.serve_root.unwrap(),
        };
        let roster = |chain: &Chain, min_bond| -> Result<Vec<(PathBuf, Pin)>, String> {
            let admitted = registered_operators(chain, &program, min_bond).map_err(|e| e.to_string())?;
            registered(chain, &registry, admitted)
        };
        let routes = |peers: Vec<(PathBuf, Pin)>| {
            peers
                .into_iter()
                .map(|(endpoint, pin)| {
                    assert!(matches!(pin, Pin::Registered { .. }));
                    endpoint.to_str().unwrap().to_owned()
                })
                .collect::<Vec<_>>()
        };
        // Operators with no record, no iroh route, an unverified identity or a bond below the
        // floor are left out; the larger bond comes first.
        assert_eq!(routes(roster(&chain, 1_000)?), [route(1).to_text()]);
        assert_eq!(routes(roster(&chain, 1)?), [route(1).to_text(), route(2).to_text()]);
        assert!(roster(&chain, 5_001).is_err());

        // The registry records no payee: a registered operator's bid names it, and counts only
        // when the registry accepts the bid's signed offer.
        let seller = seller(81);
        let tender = tender_for(&net, 9, 500);
        let offer = signed_quote(&net, tender, &seller, 3, 2)?;
        let standing = offer.bid.signed.offer.clone();
        let key_hash = seller.key().pk_hash();
        chain.enroll(standing.operator, standing.worker_ed448_pk, key_hash, 1, 5_000);
        let pin = Pin::Registered {
            operator: standing.operator,
            key_hash,
        };
        let rank = |chain: &Chain, pin: Pin, min_bond: u64| {
            rank_checked(
                &net,
                vec![(PathBuf::from("bonded"), pin)],
                vec![Some(offer.clone())],
                tender,
                two_ticks(),
                Some((&registry, chain as &dyn ChainClient, min_bond)),
            )
        };
        // Not until the model is registered and the operator's record lists the bid's endpoints.
        assert!(rank(&chain, pin, 1).is_err());
        chain.model(standing.model_id, standing.model_root);
        assert!(rank(&chain, pin, 1).is_err());
        chain.publish(standing.operator, &standing.endpoints);
        let ranked = rank(&chain, pin, 1)?;
        assert_eq!(ranked[0].1.leases[0].payee, offer.bid.offer.payee);
        assert_eq!(ranked[0].1.leases[0].key_hash, key_hash);
        // Nor under another operator's entry, nor below the floor.
        assert!(rank(&chain, Pin::Registered { operator: [1; 32], key_hash }, 1).is_err());
        assert!(rank(&chain, pin, 5_001).is_err());
        Ok(())
    }

    #[test]
    fn a_described_roster_is_not_replaced_from_the_command_line() -> super::super::Result<()> {
        let tmp = tempfile::tempdir()?;
        let file = tmp.path().join("directory");
        fs::write(&file, format!("one {}\n", bs58::encode([1; 32]).into_string()))?;
        let mut net = net();
        assert_eq!(roster(&net, &file)?.len(), 1);
        net.roster = Roster::Trusted(Some(file.clone()));
        assert_eq!(roster(&net, &file)?.len(), 1);
        assert_eq!(roster(&net, Path::new("-"))?.len(), 1);
        assert!(roster(&net, &tmp.path().join("another")).is_err());
        // A registry roster is read from the chain, never from a file.
        net.roster = Roster::Registry { min_bond: 1 };
        assert!(roster(&net, &file).unwrap_err().contains("registry"));
        Ok(())
    }
}
