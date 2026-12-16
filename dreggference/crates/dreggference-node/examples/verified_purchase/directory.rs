//! Independent provider keys with one shared fixture wallet. Compare
//! complete singleton awards to preserve the market's distinct-payee rule.
use super::transport::{connect, recv, send};
use dreggference_node::receipt_pq::ReceiptPqKey;
use dreggference_sdk::provider_market::{
    Acceptance, BuyerPolicy, Market, Offer, Plan, Request, ReservationRequest, SignedOffer,
    WorkerPin, MAX_BIDDERS, RESERVATION_DOMAIN,
};
use dreggference_wire::pool5::pool5_scope;
use std::{
    collections::BTreeSet,
    fs::File,
    io::Read,
    os::unix::net::UnixStream,
    path::{Path, PathBuf},
    time::Duration,
};

const BID: u8 = 1;
const RESERVE: u8 = 2;
const SLOT: u64 = 20;
const MAX_DIRECTORY: u64 = 256 * 1024;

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
    let mut entries = Vec::new();
    for (n, line) in input.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let invalid = || format!("invalid or duplicate provider on line {}", n + 1);
        let (name, pin) = line.rsplit_once(char::is_whitespace).ok_or_else(invalid)?;
        let name = name.trim_end();
        if name.is_empty()
            || name.chars().any(char::is_control)
            || pin.len() > 44
            || entries.len() >= MAX_BIDDERS
        {
            return Err(invalid());
        }
        let key_hash: [u8; 32] = bs58::decode(pin)
            .into_vec()
            .map_err(|_| invalid())?
            .try_into()
            .map_err(|_| invalid())?;
        let socket = PathBuf::from(name);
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

fn exchange(path: &Path, tag: u8, body: &[u8], limit: usize) -> Result<Vec<u8>, String> {
    let mut stream = connect(path)?;
    let timeout = Some(Duration::from_secs(5));
    stream
        .set_read_timeout(timeout)
        .map_err(|e| e.to_string())?;
    stream
        .set_write_timeout(timeout)
        .map_err(|e| e.to_string())?;
    send(&mut stream, tag, body)?;
    let (reply, data) = recv(&mut stream, limit)?;
    if reply != tag || data.len() != limit {
        return Err("malformed provider response".into());
    }
    Ok(data)
}

fn check_tender(t: &Request) -> Result<(), String> {
    if t.scope != pool5_scope(&[1; 32], &[2; 32], &[3; 32])
        || t.asset != super::QUOTE
        || t.policy != super::policy_digest()
        || t.deadline != 500
        || t.buyer == [0; 32]
    {
        return Err("wrong purchase deployment, buyer, policy or expiry".into());
    }
    Ok(())
}

pub(super) fn select(
    directory: &Path,
    tender: Request,
    policy: BuyerPolicy,
) -> Result<(PathBuf, Plan, SignedOffer), String> {
    check_tender(&tender)?;
    let request = tender.to_bytes();
    let mut best = None;
    for (socket, pin) in endpoints(directory)? {
        let Ok(reply) = exchange(&socket, BID, &request, SignedOffer::LEN) else {
            continue;
        };
        let Ok(signed) = SignedOffer::from_bytes(&reply) else {
            continue;
        };
        if signed.offer.ready_at != SLOT || signed.offer.slots_per_tick != 1 {
            continue;
        }
        let Ok(plan) = Market::default().award(
            &tender,
            &policy,
            &[pin],
            std::slice::from_ref(&signed),
            SLOT,
        ) else {
            continue;
        };
        let winner = plan.leases[0];
        if winner.ticks != policy.ticks || plan.check_budget(&policy).is_err() {
            continue;
        }
        let cost =
            u128::from(plan.reserved) + u128::from(plan.switches) * u128::from(policy.switch_cost);
        let rank = (cost, plan.switches, winner.finish_by);
        // Strict improvement preserves the locally selected order on ties.
        if best.as_ref().is_none_or(|(prev, _)| rank < *prev) {
            best = Some((rank, (socket, plan, signed)));
        }
    }
    best.map(|(_, result)| result)
        .ok_or_else(|| "no pinned provider offered the complete lease within budget".into())
}

fn check_selection(r: &ReservationRequest) -> Result<(), String> {
    check_tender(&r.plan.request)?;
    let [lease] = r.plan.leases.as_slice() else {
        return Err("expected one whole lease".into());
    };
    if r.index != 0
        || r.operator != lease.key_hash
        || lease.payee != super::escrow::worker_root()?
        || r.activate_before != SLOT + 1
        || r.offer.offer.ready_at != SLOT
        || r.offer.offer.slots_per_tick != 1
        || lease.finish_by != SLOT + u64::from(lease.ticks)
    {
        return Err("unexpected reservation route or schedule".into());
    }
    r.plan.check_terms(&[r.terms]).map_err(|e| e.to_string())
}

pub(super) fn reserve(
    socket: &Path,
    reservation: &ReservationRequest,
) -> Result<Acceptance, String> {
    check_selection(reservation)?;
    let bytes = reservation.to_bytes().map_err(|e| e.to_string())?;
    let sig: Acceptance = exchange(socket, RESERVE, &bytes, std::mem::size_of::<Acceptance>())?
        .try_into()
        .map_err(|_| "wrong acceptance length")?;
    reservation
        .plan
        .verify_reservations(&[reservation.reservation()], &[sig], SLOT)
        .map_err(|e| e.to_string())?;
    Ok(sig)
}

pub(super) fn accepted(
    reservation: &ReservationRequest,
    key: &ReceiptPqKey,
    price: u64,
    capacity: u32,
) -> Result<Acceptance, String> {
    check_selection(reservation)?;
    if reservation.operator != key.pk_hash()
        || reservation.offer.offer.unit_price != price
        || reservation.offer.offer.capacity != capacity
    {
        return Err("operator identity, rate or capacity changed".into());
    }
    let digest = reservation
        .plan
        .reservation_digest(0, &reservation.reservation(), SLOT)
        .map_err(|e| e.to_string())?;
    key.sign_message(&digest, RESERVATION_DOMAIN)
        .ok_or_else(|| "reservation signing failed".into())
}

fn response(
    tag: u8,
    data: &[u8],
    key: &ReceiptPqKey,
    price: u64,
    capacity: u32,
) -> Result<Vec<u8>, String> {
    match tag {
        BID => {
            let request = Request::from_bytes(data).map_err(|e| e.to_string())?;
            check_tender(&request)?;
            let offer = Offer {
                request,
                payee: super::escrow::worker_root()?,
                unit_price: price,
                capacity,
                ready_at: SLOT,
                slots_per_tick: 1,
            };
            let signed = offer
                .sign(*key.pk(), |msg, ctx| key.sign_message(msg, ctx))
                .map_err(|e| e.to_string())?;
            Ok(signed.to_bytes().to_vec())
        }
        RESERVE => {
            let r = ReservationRequest::from_bytes(data).map_err(|e| e.to_string())?;
            Ok(accepted(&r, key, price, capacity)?.to_vec())
        }
        _ => Err("unknown market operation".into()),
    }
}

pub(super) fn answer(
    stream: &mut UnixStream,
    tag: u8,
    data: &[u8],
    key: &ReceiptPqKey,
    price: u64,
    capacity: u32,
) -> Result<(), String> {
    match response(tag, data, key, price, capacity) {
        Ok(reply) => send(stream, tag, &reply),
        Err(_) => send(stream, 255, &[]),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_sdk::provider_market::Reservation;
    use dreggference_wire::pool5_payword::Pool5PayWordChannelTerms;
    use std::{fs, os::unix::net::UnixListener, sync::mpsc, thread, time::Instant};

    #[test]
    fn pinned_bids_and_acceptance_across_actual_sockets() {
        let tmp = tempfile::tempdir().unwrap();
        let directory = tmp.path().join("providers");
        let tender = Request {
            id: Request::job_id([6; 32], [7; 32]),
            model_plan: [8; 32],
            scope: pool5_scope(&[1; 32], &[2; 32], &[3; 32]),
            policy: super::super::policy_digest(),
            asset: super::super::QUOTE,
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
                let key = ReceiptPqKey::from_xi(&[30 + i as u8; 32]);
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
                    answer(&mut stream, tag, &bytes, &key, price, capacity).unwrap();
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
        let (socket, plan, bid) = select(&directory, tender, policy).unwrap();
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
        assert!(reserve(&tmp.path().join("op2"), &r).is_err());
        let signature = reserve(&socket, &r).unwrap();
        assert_eq!(reserve(&socket, &r).unwrap(), signature);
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
    fn activation_rechecks_the_original_operator_terms_for_each_buyer() {
        let key = ReceiptPqKey::from_xi(&[50; 32]);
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
                asset: super::super::QUOTE,
                buyer: [id; 32],
                deadline: 500,
            };
            let bytes = response(BID, &tender.to_bytes(), &key, 3, 5).unwrap();
            let signed = SignedOffer::from_bytes(&bytes).unwrap();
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
            let signature = accepted(&r, &key, 3, 5).unwrap();
            assert!(accepted(&r, &other, 3, 5).is_err());
            assert!(accepted(&r, &key, 4, 5).is_err());
            assert!(accepted(&r, &key, 3, 4).is_err());
            if let Some(previous) = prior {
                assert!(plan
                    .verify_reservations(&[r.reservation()], &[previous], SLOT)
                    .is_err());
            }
            let mut changed = tender;
            changed.policy[0] ^= 1;
            assert!(response(BID, &changed.to_bytes(), &key, 3, 5).is_err());
            prior = Some(signature);
        }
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
}
