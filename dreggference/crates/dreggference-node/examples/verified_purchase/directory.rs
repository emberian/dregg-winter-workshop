//! Query pinned operators concurrently. Only a durable reservation
//! over a proposed leaf permits funding a selected bid.
use super::transport::{is_disconnect, recv, send};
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
    time::{Duration, Instant},
};

const BID: u8 = 1;
const RESERVE: u8 = 2;
const SLOT: u64 = 20;
const MAX_DIRECTORY: u64 = 256 * 1024;
const BID_WINDOW: Duration = Duration::from_millis(750);
type Candidate = (PathBuf, Plan, SignedOffer);

fn word(s: &str) -> Option<[u8; 32]> {
    if s.len() > 44 {
        return None;
    }
    let mut bytes = [0; 32];
    (bs58::decode(s).onto(&mut bytes[..]).ok()? == bytes.len()).then_some(bytes)
}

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
        // Optional third field pins a distinct payee for this operator.
        let (prefix, last) = line.rsplit_once(char::is_whitespace).ok_or_else(invalid)?;
        let last = word(last).ok_or_else(invalid)?;
        let prefix = prefix.trim_end();
        let (name, key_hash, payee) = match prefix
            .rsplit_once(char::is_whitespace)
            .and_then(|(name, key)| word(key).map(|key| (name, key)))
        {
            Some((name, key)) => (name.trim_end(), key, last),
            None => (prefix, last, payee),
        };
        if name.is_empty()
            || name.chars().any(char::is_control)
            || payee == [0; 32]
            || entries.len() >= MAX_BIDDERS
        {
            return Err(invalid());
        }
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

/// UnixStream::connect waits for a full listen queue before any read or
/// write timeout can take effect. Discovery treats a saturated queue as
/// unavailable for this round and never leaves a waiting connector thread.
fn dial(path: &Path) -> std::io::Result<UnixStream> {
    use std::os::{
        fd::{AsRawFd, FromRawFd},
        unix::ffi::OsStrExt,
    };
    let name = path.as_os_str().as_bytes();
    // SAFETY: sockaddr_un is a plain C struct; zero-fill all padding and the
    // pathname terminator. Only filesystem pathnames are supported.
    let mut addr: libc::sockaddr_un = unsafe { std::mem::zeroed() };
    if name.is_empty() || name.len() >= addr.sun_path.len() || name.contains(&0) {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "invalid local operator socket path",
        ));
    }
    addr.sun_family = libc::AF_UNIX as _;
    for (dst, &src) in addr.sun_path.iter_mut().zip(name) {
        *dst = src as libc::c_char;
    }
    let len = std::mem::size_of_val(&addr) as libc::socklen_t;
    #[cfg(any(target_os = "linux", target_os = "android"))]
    let kind = libc::SOCK_STREAM | libc::SOCK_CLOEXEC;
    #[cfg(not(any(target_os = "linux", target_os = "android")))]
    let kind = libc::SOCK_STREAM;
    // SAFETY: socket returns a new owned fd on success. Transfer it exactly
    // once into UnixStream so all early returns close it.
    let fd = unsafe { libc::socket(libc::AF_UNIX, kind, 0) };
    if fd < 0 {
        return Err(std::io::Error::last_os_error());
    }
    let stream = unsafe { UnixStream::from_raw_fd(fd) };
    #[cfg(not(any(target_os = "linux", target_os = "android")))]
    {
        // SAFETY: stream owns this live descriptor.
        if unsafe { libc::fcntl(stream.as_raw_fd(), libc::F_SETFD, libc::FD_CLOEXEC) } < 0 {
            return Err(std::io::Error::last_os_error());
        }
    }
    stream.set_nonblocking(true)?;
    // SAFETY: the socket is live and the initialized address spans len bytes.
    if unsafe {
        libc::connect(
            stream.as_raw_fd(),
            (&addr as *const libc::sockaddr_un).cast(),
            len,
        )
    } != 0
    {
        return Err(std::io::Error::last_os_error());
    }
    stream.set_nonblocking(false)?;
    Ok(stream)
}

fn exchange(path: &Path, tag: u8, body: &[u8], limit: usize) -> Result<Vec<u8>, String> {
    let mut stream = dial(path).map_err(|_| "cannot connect to local operator")?;
    let timeout = Some(BID_WINDOW);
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

/// Issue every request before waiting on any reply. MAX_BIDDERS bounds
/// live sockets. After the common wait budget we still drain queued replies
/// without waiting for any later peer.
pub(super) fn ranked(
    directory: &Path,
    tender: Request,
    policy: BuyerPolicy,
) -> Result<Vec<Candidate>, String> {
    check_tender(&tender)?;
    let request = tender.to_bytes();
    let peers = endpoints(directory)?;
    let mut pending = Vec::with_capacity(peers.len());
    for (socket, pin) in peers {
        let Ok(mut stream) = dial(&socket) else {
            continue;
        };
        if stream.set_write_timeout(Some(BID_WINDOW)).is_ok()
            && send(&mut stream, BID, &request).is_ok()
        {
            pending.push((socket, pin, stream));
        }
    }
    let deadline = Instant::now() + BID_WINDOW;
    let mut candidates = Vec::with_capacity(pending.len());
    for (socket, pin, mut stream) in pending {
        let wait = deadline.saturating_duration_since(Instant::now());
        let ready = if wait.is_zero() {
            stream.set_nonblocking(true)
        } else {
            stream.set_read_timeout(Some(wait))
        };
        if ready.is_err() {
            continue;
        }
        let Ok((BID, reply)) = recv(&mut stream, SignedOffer::LEN) else {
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
    directory: &Path,
    tender: Request,
    policy: BuyerPolicy,
) -> Result<Candidate, String> {
    ranked(directory, tender, policy)?
        .into_iter()
        .next()
        .ok_or_else(|| "missing award".into())
}

fn check_selection(r: &ReservationRequest) -> Result<(), String> {
    check_tender(&r.plan.request)?;
    let [lease] = r.plan.leases.as_slice() else {
        return Err("expected one whole lease".into());
    };
    if r.index != 0
        || r.operator != lease.key_hash
        || lease.payee != r.offer.offer.payee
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
    let sig: Acceptance = reply.try_into().map_err(|_| "wrong acceptance length")?;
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
    sign_reservation(reservation, key, price, capacity, None)
}

fn sign_reservation(
    reservation: &ReservationRequest,
    key: &ReceiptPqKey,
    price: u64,
    capacity: u32,
    holds: Option<&mut super::capacity::Capacity>,
) -> Result<Acceptance, String> {
    check_selection(reservation)?;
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
        holds.hold(reservation)?
    } else {
        reservation
            .plan
            .reservation_digest(0, &reservation.reservation(), SLOT)
            .map_err(|e| e.to_string())?
    };
    key.sign_message(&digest, RESERVATION_DOMAIN)
        .ok_or_else(|| "reservation signing failed".into())
}

fn quote(data: &[u8], key: &ReceiptPqKey, price: u64, capacity: u32) -> Result<Vec<u8>, String> {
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

pub(super) fn answer(
    stream: &mut UnixStream,
    tag: u8,
    data: &[u8],
    key: &ReceiptPqKey,
    price: u64,
    capacity: u32,
    holds: &mut super::capacity::Capacity,
) -> Result<(), String> {
    let reply = match tag {
        BID if holds.available() => quote(data, key, price, capacity),
        RESERVE => ReservationRequest::from_bytes(data)
            .map_err(|e| e.to_string())
            .and_then(|r| {
                sign_reservation(&r, key, price, capacity, Some(holds)).map(|sig| sig.to_vec())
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
                let state = tempfile::tempdir().unwrap();
                let mut holds =
                    super::super::capacity::Capacity::open(state.path(), key.pk_hash(), false)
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
                    answer(&mut stream, tag, &bytes, &key, price, capacity, &mut holds).unwrap();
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
        let _queued = UnixStream::connect(&busy).unwrap();
        let listener = UnixListener::bind(&good).unwrap();
        let key = ReceiptPqKey::from_xi(&[44; 32]);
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
            asset: super::super::QUOTE,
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
            send(&mut s, BID, &quote(&body, &key, 3, 2).unwrap()).unwrap();
        });
        let (chosen, _, _) = select(&roster, tender, policy).unwrap();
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
        let a = ReceiptPqKey::from_xi(&[78; 32]);
        let b = ReceiptPqKey::from_xi(&[79; 32]);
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
            asset: super::super::QUOTE,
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
            send(&mut s, BID, &quote(&bytes, &a, 1, 3).unwrap()).unwrap();
        });
        let two = thread::spawn(move || {
            let state = tempfile::tempdir().unwrap();
            let mut holds =
                super::super::capacity::Capacity::open(state.path(), b.pk_hash(), false).unwrap();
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
                    sign_reservation(&r, &b, 3, 3, Some(&mut holds)).unwrap();
                    first_request = Some(bytes);
                    drop(holds);
                    holds = super::super::capacity::Capacity::open(state.path(), b.pk_hash(), true)
                        .unwrap();
                    assert!(!holds.available());
                    continue;
                }
                answer(&mut s, tag, &bytes, &b, 3, 3, &mut holds).unwrap();
            }
            assert!(!holds.available());
        });
        let choices = ranked(&directory, request, policy).unwrap();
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
            if reserve(&socket, &r).is_ok() {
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
            let bytes = quote(&tender.to_bytes(), &key, 3, 5).unwrap();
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
            assert!(quote(&changed.to_bytes(), &key, 3, 5).is_err());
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
