use super::*;
use crate::net::{run_wire_session, StageStat, Traffic, WireError};
use std::collections::BTreeMap;

fn secret(i: usize) -> SeatSecret {
    SeatSecret::from_seeds(&[i as u8 + 1; ED448_SEED_BYTES], &[i as u8 + 101; 32])
}

fn roster_with(miner: bool) -> Roster {
    let seats: [Option<SeatPublic>; SEATS] = std::array::from_fn(|i| {
        (i <= CLIENT_SEAT || miner).then(|| secret(i).public(format!("operator-{i}").as_bytes()))
    });
    Roster::new(seats).unwrap()
}

fn endpoint(seat: usize, roster: &Arc<Roster>, session: u8) -> TcpEndpoint {
    TcpEndpoint {
        seat,
        session_id: [session; 32],
        roster: roster.clone(),
        secret: Arc::new(secret(seat)),
        io_timeout: Duration::from_secs(20),
        setup_timeout: Duration::from_secs(20),
    }
}

fn bind() -> (TcpListener, SocketAddr) {
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let a = l.local_addr().unwrap();
    (l, a)
}

fn soon() -> Instant {
    Instant::now() + Duration::from_secs(20)
}

/// Accept one connection on `l` and run the responder for initiator seat `a` alone.
fn respond_one(ep: &TcpEndpoint, l: &TcpListener, a: usize) -> std::io::Result<(usize, Link)> {
    let (s, _) = l.accept()?;
    respond(ep, s, &Seats::new(|x| x == a), soon())
}

#[test]
fn roster_refuses_shared_operators_and_keys() {
    let pubs: Vec<SeatPublic> = (0..SEATS).map(|i| secret(i).public(format!("op{i}").as_bytes())).collect();
    let base: [Option<SeatPublic>; SEATS] = std::array::from_fn(|i| Some(pubs[i].clone()));
    assert!(Roster::new(base.clone()).is_ok());

    let mut same_op = base.clone();
    same_op[2].as_mut().unwrap().operator_id = b"op0".to_vec();
    assert_eq!(Roster::new(same_op).unwrap_err(), RosterError::SharedOperator(0, 2));

    // one operator re-registering its custodian key under another name
    let mut same_ed = base.clone();
    same_ed[1] = Some(SeatPublic { operator_id: b"fresh-name".to_vec(), ..pubs[0].clone() });
    assert_eq!(Roster::new(same_ed).unwrap_err(), RosterError::SharedKey(0, 1));

    let mut same_ml = base.clone();
    same_ml[CLIENT_SEAT].as_mut().unwrap().mldsa87 = pubs[2].mldsa87.clone();
    assert_eq!(Roster::new(same_ml).unwrap_err(), RosterError::SharedKey(2, CLIENT_SEAT));

    let mut missing = base.clone();
    missing[1] = None;
    assert_eq!(Roster::new(missing).unwrap_err(), RosterError::MissingSeat(1));

    let mut short_ml = base.clone();
    short_ml[0].as_mut().unwrap().mldsa87.pop();
    assert_eq!(Roster::new(short_ml).unwrap_err(), RosterError::BadKey(0));

    // the Ed448 identity point (y = 1) and a non-canonical y = p are refused like any undecodable key
    let mut small_order = base.clone();
    small_order[1].as_mut().unwrap().ed448 = { let mut k = [0u8; ED448_PK_BYTES]; k[0] = 1; k };
    assert_eq!(Roster::new(small_order).unwrap_err(), RosterError::BadKey(1));
    let mut non_canonical = base.clone();
    non_canonical[2].as_mut().unwrap().ed448 = { let mut k = [0xffu8; ED448_PK_BYTES]; k[28] = 0xfe; k[56] = 0; k };
    assert_eq!(Roster::new(non_canonical).unwrap_err(), RosterError::BadKey(2));

    let mut no_op = base;
    no_op[MINER_SEAT].as_mut().unwrap().operator_id.clear();
    assert_eq!(Roster::new(no_op).unwrap_err(), RosterError::BadOperatorId(MINER_SEAT));
}

/// The same exchange schedule on a mesh: online and offline rounds, a two-peer exchange, a large frame, and the
/// commit-then-open pair-seed exchange. Returns stats, per-peer bytes and every received payload.
type Run = (BTreeMap<String, StageStat>, [(u64, u64); 3], Vec<Vec<u8>>, Vec<u8>);

fn schedule(mut m: Mesh) -> Run {
    let id = m.id;
    let (nx, pv) = ((id + 1) % 3, (id + 2) % 3);
    let mut got = Vec::new();
    m.set_stage("online");
    got.extend(m.exchange(vec![(pv, vec![id as u8; 100]), (nx, vec![id as u8 + 10; 7])], &[nx, pv], Traffic::Online));
    got.extend(m.exchange(vec![(nx, (0..(3 << 20)).map(|i| (i * (id + 1)) as u8).collect())], &[pv], Traffic::Online));
    m.set_stage("offline");
    got.extend(m.exchange(vec![(pv, vec![1; 33])], &[nx], Traffic::Offline));
    m.pair_seeds().unwrap();
    m.client.send(&[id as u8; 5]).unwrap();
    m.set_stage("done");
    let opened = m.client.recv().unwrap();
    (m.stats.clone(), m.peer_bytes(), got, opened)
}

fn strip_ms(r: &Run) -> (Vec<(String, u64, u64, u64, u64, u64)>, [(u64, u64); 3], Vec<Vec<u8>>, Vec<u8>) {
    let st = r.0.iter().map(|(k, s)| (k.clone(), s.online_sent, s.offline_sent, s.rounds, s.calls, s.exchanges)).collect();
    (st, r.1, r.2.clone(), r.3.clone())
}

#[test]
fn tcp_mesh_carries_the_same_payloads_and_accounting_as_the_unix_mesh() {
    let (meshes, mut clients) = Mesh::local_three().unwrap();
    let unix: Vec<Run> = std::thread::scope(|sc| {
        let hs: Vec<_> = meshes.into_iter().map(|m| sc.spawn(move || schedule(m))).collect();
        for (i, c) in clients.iter_mut().enumerate() {
            assert_eq!(c.recv().unwrap(), vec![i as u8; 5]);
            c.send(b"bye").unwrap();
        }
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });

    let roster = Arc::new(roster_with(false));
    let (l0, a0) = bind();
    let (l1, a1) = bind();
    let (lc, ac) = bind();
    let addrs = [Some(a0), Some(a1), None, Some(ac), None];
    let ls = [Some(l0), Some(l1), None];
    let tcp: Vec<Run> = std::thread::scope(|sc| {
        let hs: Vec<_> = ls
            .into_iter()
            .enumerate()
            .map(|(id, l)| {
                let ep = endpoint(id, &roster, 7);
                sc.spawn(move || {
                    let m = ep.start_mesh(l.as_ref(), &addrs, false).unwrap();
                    assert!(m.peers.iter().flatten().all(Link::is_authenticated) && m.client.is_authenticated());
                    schedule(m)
                })
            })
            .collect();
        let mut cl = endpoint(CLIENT_SEAT, &roster, 7).accept_custodians(&lc).unwrap();
        for (i, c) in cl.iter_mut().enumerate() {
            assert_eq!(c.recv().unwrap(), vec![i as u8; 5]);
            c.send(b"bye").unwrap();
        }
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    for id in 0..3 {
        assert_eq!(strip_ms(&unix[id]), strip_ms(&tcp[id]), "custodian {id}");
    }
}

/// One authenticated link between initiator seat 1 and responder seat 0, optionally through `proxy`.
type Proxy = Box<dyn FnOnce(TcpStream, TcpStream) + Send>;

fn link_pair(proxy: Option<Proxy>, init_secret: Option<SeatSecret>, init_session: u8) -> (std::io::Result<Link>, std::io::Result<(usize, Link)>) {
    let roster = Arc::new(roster_with(false));
    let (l0, a0) = bind();
    let target = match proxy {
        None => a0,
        Some(f) => {
            let (lp, ap) = bind();
            std::thread::spawn(move || {
                let (from_init, _) = lp.accept().unwrap();
                let to_resp = TcpStream::connect(a0).unwrap();
                f(from_init, to_resp);
            });
            ap
        }
    };
    let resp = std::thread::spawn({
        let roster = roster.clone();
        move || {
            let ep = endpoint(0, &roster, 7);
            respond_one(&ep, &l0, 1)
        }
    });
    let mut ep = endpoint(1, &roster, init_session);
    if let Some(s) = init_secret {
        ep.secret = Arc::new(s);
    }
    let init = initiate(&ep, TcpStream::connect(target).unwrap(), 0, soon());
    (init, resp.join().unwrap())
}

fn copy_frame(from: &mut TcpStream, aead: bool) -> Option<Vec<u8>> {
    let mut h = [0u8; 8];
    from.read_exact(&mut h).ok()?;
    let n = u64::from_le_bytes(h) as usize + if aead { TAG_BYTES } else { 0 };
    let mut f = h.to_vec();
    f.resize(8 + n, 0);
    from.read_exact(&mut f[8..]).ok()?;
    Some(f)
}

#[test]
fn hybrid_mlkem1024_x448_derivation_and_malformed_key_rejection() {
    assert_eq!((MLKEM1024_EK_BYTES, MLKEM1024_CT_BYTES, X448_BYTES), (1568, 1568, 56));
    assert_eq!((ED448_PK_BYTES, ED448_SIG_BYTES, MLDSA87_PK_BYTES, MLDSA87_SIG_BYTES), (57, 114, 2592, 4627));
    let dk = MlKem1024DecapsKey::keygen_from_seed(&[0x41; 32], &[0x42; 32]);
    for tamper_ct in [false, true] {
        let a = Ephemeral::new();
        let b = Ephemeral::new();
        let (e_a, e_b) = (a.pk, b.pk);
        let (mut ct, ss_b) = mlkem1024::encapsulate_deterministic(dk.encapsulation_key(), &[0x43; 32]).unwrap();
        let mut m1 = Vec::with_capacity(M1_BYTES);
        m1.extend_from_slice(b"H3");
        m1.extend_from_slice(&e_a);
        m1.extend_from_slice(&a.nonce);
        m1.extend_from_slice(dk.encapsulation_key());
        let th = transcript(&m1, &e_b, &b.nonce, &ct);
        if tamper_ct {
            ct[0] ^= 1;
        }
        let ss_a = dk.decapsulate(&ct).unwrap();
        if tamper_ct {
            assert_ne!(ss_a, ss_b, "FIPS 203 implicit rejection must yield another secret");
        } else {
            assert_eq!(ss_a, ss_b);
        }
        let (a_ab, a_ba) = a.keys(&e_b, ss_a, &th).unwrap();
        let (b_ab, b_ba) = b.keys(&e_a, ss_b, &th).unwrap();
        if tamper_ct {
            assert_ne!((a_ab, a_ba), (b_ab, b_ba));
        } else {
            assert_eq!((a_ab, a_ba), (b_ab, b_ba));
        }
    }

    let mut bad_ek = *dk.encapsulation_key();
    bad_ek[..2].fill(0xff); // the first 12-bit coefficient is 4095, not canonical modulo 3329
    assert!(mlkem1024::validate_ek(&bad_ek).is_err());
    assert!(mlkem1024::encapsulate_deterministic(&bad_ek, &[0x43; 32]).is_err());

    // RFC 7748 §6.2: a low-order peer ephemeral (u = 0, u = 1, u = p - 1) gives the all-zero X448 secret and is refused
    let mut p_minus_1 = [0xffu8; X448_BYTES];
    p_minus_1[0] = 0xfe;
    p_minus_1[28] = 0xfe;
    let mut one = [0u8; X448_BYTES];
    one[0] = 1;
    for low in [[0u8; X448_BYTES], one, p_minus_1] {
        let e = Ephemeral::new().keys(&low, [0x11; 32], &[0x22; 32]);
        assert_eq!(e.unwrap_err().kind(), ErrorKind::InvalidData);
    }
}

fn flip_m2_kem_ciphertext(from_init: TcpStream, to_resp: TcpStream) {
    let mut read_m1 = from_init.try_clone().unwrap();
    let mut write_m1 = to_resp.try_clone().unwrap();
    let m1 = copy_frame(&mut read_m1, false).unwrap();
    assert_eq!(m1.len(), 8 + M1_BYTES);
    write_m1.write_all(&m1).unwrap();
    let mut read_m2 = to_resp;
    let mut write_m2 = from_init;
    let mut m2 = copy_frame(&mut read_m2, false).unwrap();
    assert_eq!(m2.len(), 8 + M2_BYTES);
    m2[8 + M2_CT_OFFSET] ^= 1;
    write_m2.write_all(&m2).unwrap();
}

fn make_m1_kem_key_noncanonical(from_init: TcpStream, to_resp: TcpStream) {
    let mut read_m1 = from_init;
    let mut write_m1 = to_resp;
    let mut m1 = copy_frame(&mut read_m1, false).unwrap();
    assert_eq!(m1.len(), 8 + M1_BYTES);
    m1[8 + M1_FIXED_BYTES..8 + M1_FIXED_BYTES + 2].fill(0xff);
    write_m1.write_all(&m1).unwrap();
}

#[test]
fn handshake_refuses_tampered_kem_ciphertext_and_noncanonical_key() {
    let (init, resp) = link_pair(Some(Box::new(flip_m2_kem_ciphertext)), None, 7);
    assert_eq!(init.err().unwrap().kind(), ErrorKind::PermissionDenied, "ct_kem is signed in th");
    assert!(resp.is_err());

    // the hello signature covers ek_A, so an on-path edit is refused before the key is even parsed
    let (init, resp) = link_pair(Some(Box::new(make_m1_kem_key_noncanonical)), None, 7);
    assert!(init.is_err());
    assert_eq!(resp.err().unwrap().kind(), ErrorKind::PermissionDenied);

    // a pinned initiator that signs a non-canonical ek_A is refused by the key check
    let roster = Arc::new(roster_with(false));
    let (l, a) = bind();
    let m1 = hello_with(&secret(1), 7, &roster, 1, 0, |body| body[M1_FIXED_BYTES..M1_FIXED_BYTES + 2].fill(0xff));
    std::thread::spawn(move || junk(a, &m1));
    assert_eq!(respond_one(&endpoint(0, &roster, 7), &l, 1).err().unwrap().kind(), ErrorKind::InvalidData);
}

/// Forward responder -> initiator untouched; initiator -> responder: the two handshake frames, then `edit` the first
/// two AEAD frames, then the rest; the initiator's close reaches the responder as EOF.
fn mitm(from_init: TcpStream, to_resp: TcpStream, edit: fn(Vec<Vec<u8>>) -> Vec<Vec<u8>>) {
    let (mut ri, mut wr) = (from_init.try_clone().unwrap(), to_resp.try_clone().unwrap());
    let (mut rr, mut wi) = (to_resp, from_init);
    std::thread::spawn(move || {
        let _ = std::io::copy(&mut rr, &mut wi);
    });
    for _ in 0..2 {
        let f = copy_frame(&mut ri, false).unwrap();
        wr.write_all(&f).unwrap();
    }
    let mut frames = Vec::new();
    while let Some(f) = copy_frame(&mut ri, true) {
        frames.push(f);
        if frames.len() == 2 {
            break;
        }
    }
    for f in edit(frames) {
        let _ = wr.write_all(&f);
    }
    let _ = std::io::copy(&mut ri, &mut wr);
    let _ = wr.shutdown(Shutdown::Write);
}

fn through(edit: fn(Vec<Vec<u8>>) -> Vec<Vec<u8>>) -> Option<Proxy> {
    Some(Box::new(move |a, b| mitm(a, b, edit)))
}

fn two_frames_through(edit: fn(Vec<Vec<u8>>) -> Vec<Vec<u8>>) -> Vec<Result<Vec<u8>, ErrorKind>> {
    let (init, resp) = link_pair(through(edit), None, 7);
    let (mut i, (_, mut r)) = (init.unwrap(), resp.unwrap());
    i.send(b"first frame").unwrap();
    i.send(b"second frame").unwrap();
    drop(i);
    (0..3).map(|_| r.recv().map_err(|e| e.kind())).collect()
}

fn replay(f: Vec<Vec<u8>>) -> Vec<Vec<u8>> {
    vec![f[0].clone(), f[0].clone(), f[1].clone()]
}
fn flip(mut f: Vec<Vec<u8>>) -> Vec<Vec<u8>> {
    f[1][10] ^= 1;
    f
}
fn swap(f: Vec<Vec<u8>>) -> Vec<Vec<u8>> {
    vec![f[1].clone(), f[0].clone()]
}

#[test]
fn untouched_frames_pass_the_proxy() {
    let r = two_frames_through(|f| f);
    assert_eq!(r[0], Ok(b"first frame".to_vec()));
    assert_eq!(r[1], Ok(b"second frame".to_vec()));
    assert_eq!(r[2], Err(ErrorKind::UnexpectedEof), "a closed initiator is EOF, not a hang");
}

#[test]
fn a_replayed_frame_kills_the_link() {
    let r = two_frames_through(replay);
    assert_eq!(r[0], Ok(b"first frame".to_vec()));
    assert_eq!(r[1], Err(ErrorKind::InvalidData), "the replayed copy must fail authentication");
    assert_eq!(r[2], Err(ErrorKind::BrokenPipe), "the link stays dead after a failure");
}

#[test]
fn a_flipped_ciphertext_bit_or_a_reordering_fails_authentication() {
    let r = two_frames_through(flip);
    assert_eq!(r[0], Ok(b"first frame".to_vec()));
    assert_eq!(r[1], Err(ErrorKind::InvalidData));
    let r = two_frames_through(swap);
    assert_eq!(r[0], Err(ErrorKind::InvalidData));
}

#[test]
fn unpinned_identity_other_session_and_other_roster_are_refused() {
    // a valid hybrid key pair that is not the one pinned for seat 1
    let (i, r) = link_pair(None, Some(SeatSecret::from_seeds(&[200; ED448_SEED_BYTES], &[201; 32])), 7);
    assert_eq!(r.err().unwrap().kind(), ErrorKind::PermissionDenied);
    assert!(i.is_err());
    let (i, r) = link_pair(None, None, 8);
    assert_eq!(r.err().unwrap().kind(), ErrorKind::PermissionDenied);
    assert!(i.is_err());

    // an initiator with a different roster digest (an extra miner seat)
    let (l0, a0) = bind();
    let resp = std::thread::spawn(move || {
        let ep = endpoint(0, &Arc::new(roster_with(false)), 7);
        respond_one(&ep, &l0, 1).map(|_| ())
    });
    let ep = endpoint(1, &Arc::new(roster_with(true)), 7);
    assert!(initiate(&ep, TcpStream::connect(a0).unwrap(), 0, soon()).is_err());
    assert_eq!(resp.join().unwrap().unwrap_err().kind(), ErrorKind::PermissionDenied);
}

#[test]
fn oversized_length_header_is_refused_before_allocation() {
    fn huge(mut f: Vec<Vec<u8>>) -> Vec<Vec<u8>> {
        f[0][..8].copy_from_slice(&((MAX_FRAME as u64) + 1).to_le_bytes());
        f
    }
    let (init, resp) = link_pair(through(huge), None, 7);
    let (mut i, (_, mut r)) = (init.unwrap(), resp.unwrap());
    i.send(b"x").unwrap();
    i.send(b"y").unwrap();
    assert_eq!(r.recv().unwrap_err().kind(), ErrorKind::InvalidData);
}

#[test]
fn authenticated_link_failure_aborts_the_session_with_a_wire_error() {
    let roster = Arc::new(roster_with(false));
    let (l0, a0) = bind();
    let (l1, a1) = bind();
    let (lc, ac) = bind();
    let addrs = [Some(a0), Some(a1), None, Some(ac), None];
    let ls = [Some(l0), Some(l1), None];
    let res: Vec<Result<(), String>> = std::thread::scope(|sc| {
        let hs: Vec<_> = ls
            .into_iter()
            .enumerate()
            .map(|(id, l)| {
                let mut ep = endpoint(id, &roster, 9);
                ep.io_timeout = Duration::from_millis(300);
                sc.spawn(move || {
                    let mut m = ep.start_mesh(l.as_ref(), &addrs, false).unwrap();
                    // custodian 2 never speaks; 0 and 1 wait for it and must time out cleanly
                    if id == 2 {
                        std::thread::sleep(Duration::from_millis(1500));
                        return Ok(());
                    }
                    run_wire_session(|| {
                        m.recv_from(2, Traffic::Online);
                        Ok(())
                    })
                })
            })
            .collect();
        let _cl = endpoint(CLIENT_SEAT, &roster, 9).accept_custodians(&lc).unwrap();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let want: String = WireError::Transport.into();
    assert_eq!(res[0], Err(want.clone()));
    assert_eq!(res[1], Err(want));
    assert_eq!(res[2], Ok(()));
}

// ------------------------------------------------------------------------------------------------------
// Strangers on the listeners
// ------------------------------------------------------------------------------------------------------

fn signs(s: &SeatSecret) -> usize {
    s.signs.load(std::sync::atomic::Ordering::Relaxed)
}

/// A framed, well-formed hello from seat `a` to seat `b`, signed by `signer` (pinned or not).
fn hello(signer: &SeatSecret, session: u8, roster: &Roster, a: usize, b: usize) -> Vec<u8> {
    hello_with(signer, session, roster, a, b, |_| ())
}

/// [`hello`] with `edit` applied to the body before it is signed.
fn hello_with(signer: &SeatSecret, session: u8, roster: &Roster, a: usize, b: usize, edit: impl FnOnce(&mut Vec<u8>)) -> Vec<u8> {
    let eph = Ephemeral::new();
    let dk = MlKem1024DecapsKey::generate();
    let mut m1 = b"H3".to_vec();
    m1.extend_from_slice(&[session; 32]);
    m1.extend_from_slice(&roster.digest());
    m1.extend_from_slice(&[a as u8, b as u8]);
    m1.extend_from_slice(&eph.pk);
    m1.extend_from_slice(&eph.nonce);
    m1.extend_from_slice(dk.encapsulation_key());
    edit(&mut m1);
    let h1 = hello_hash(&m1);
    m1.extend_from_slice(&signer.sign(&signed(b"hello", &h1)));
    assert_eq!(m1.len(), M1_BYTES);
    framed(&m1)
}

fn framed(b: &[u8]) -> Vec<u8> {
    let mut f = (b.len() as u64).to_le_bytes().to_vec();
    f.extend_from_slice(b);
    f
}

/// Connect, send `bytes`, half-close, and wait for the listener to drop the connection.
fn junk(to: SocketAddr, bytes: &[u8]) {
    let mut s = TcpStream::connect(to).unwrap();
    s.set_read_timeout(Some(Duration::from_secs(30))).unwrap();
    let _ = s.write_all(bytes);
    let _ = s.shutdown(Shutdown::Write);
    let _ = std::io::copy(&mut s, &mut std::io::sink());
}

/// A stranger that connects and then, in the background, sends nothing (`dribble = false`) or, one byte every
/// 20 ms, a hello length header followed by zeros, until the listener closes the connection.
fn lurker(to: SocketAddr, dribble: bool) {
    let mut s = TcpStream::connect(to).unwrap();
    std::thread::spawn(move || {
        let end = Instant::now() + Duration::from_secs(60);
        if dribble {
            let hdr = (M1_BYTES as u64).to_le_bytes();
            let mut sent = 0usize;
            while Instant::now() < end && s.write_all(&[hdr.get(sent).copied().unwrap_or(0)]).is_ok() {
                sent += 1;
                std::thread::sleep(Duration::from_millis(20));
            }
        } else {
            s.set_read_timeout(Some(Duration::from_secs(60))).unwrap();
            let _ = std::io::copy(&mut s, &mut std::io::sink());
        }
    });
}

/// Run the three custodians and the client over TCP after `strangers(listener addresses)` has run, returning the
/// setup time and the client's and custodian 0's signature counts.
fn mesh_after(strangers: impl FnOnce(&[SocketAddr; 3]), session: u8) -> (Duration, usize, usize) {
    let roster = Arc::new(roster_with(false));
    let (l0, a0) = bind();
    let (l1, a1) = bind();
    let (lc, ac) = bind();
    strangers(&[a0, a1, ac]);
    std::thread::sleep(Duration::from_millis(50)); // the strangers are first in every backlog
    let addrs = [Some(a0), Some(a1), None, Some(ac), None];
    let ls = [Some(l0), Some(l1), None];
    let client = endpoint(CLIENT_SEAT, &roster, session);
    let eps: Vec<TcpEndpoint> = (0..3).map(|id| endpoint(id, &roster, session)).collect();
    let (client_secret, c0_secret) = (client.secret.clone(), eps[0].secret.clone());
    let t = Instant::now();
    std::thread::scope(|sc| {
        let hs: Vec<_> = ls
            .into_iter()
            .zip(&eps)
            .map(|(l, ep)| {
                sc.spawn(move || {
                    let m = ep.start_mesh(l.as_ref(), &addrs, false).unwrap();
                    assert!(m.peers.iter().flatten().all(Link::is_authenticated) && m.client.is_authenticated());
                })
            })
            .collect();
        let cl = client.accept_custodians(&lc).unwrap();
        assert_eq!(cl.len(), CUSTODIANS);
        for h in hs {
            h.join().unwrap();
        }
    });
    (t.elapsed(), signs(&client_secret), signs(&c0_secret))
}

#[test]
fn eight_random_bytes_before_the_custodians_do_not_cost_the_mesh() {
    let (took, client_signs, c0_signs) = mesh_after(
        |addrs| {
            for &a in addrs {
                std::thread::spawn(move || junk(a, &urandom32()[..8]));
            }
        },
        11,
    );
    assert!(took < HANDSHAKE_BUDGET / 2, "setup waited on strangers: {took:?}");
    // the client signs one M2 per custodian; custodian 0 one M2 per higher custodian plus hello and M3 to the client
    assert_eq!((client_signs, c0_signs), (3, 4));
}

#[test]
fn silent_and_dribbling_strangers_do_not_stall_setup() {
    let (took, _, _) = mesh_after(
        |addrs| {
            for &a in addrs {
                for i in 0..6 {
                    lurker(a, i % 2 == 1);
                }
            }
        },
        12,
    );
    assert!(took < HANDSHAKE_BUDGET / 2, "setup waited on strangers: {took:?}");
}

#[test]
fn a_dribbled_hello_times_out_at_the_absolute_deadline() {
    let roster = Arc::new(roster_with(false));
    let ep = endpoint(0, &roster, 7);
    let (l, a) = bind();
    lurker(a, true);
    let (s, _) = l.accept().unwrap();
    let t = Instant::now();
    let r = respond(&ep, s, &Seats::new(|x| x == 1), t + Duration::from_millis(300));
    assert_eq!(r.err().unwrap().kind(), ErrorKind::TimedOut);
    assert!(t.elapsed() < Duration::from_millis(1500), "a byte every 20 ms stretched a 300 ms deadline to {:?}", t.elapsed());
}

#[test]
fn a_listener_with_only_strangers_fails_at_the_setup_deadline() {
    let roster = Arc::new(roster_with(false));
    let mut client = endpoint(CLIENT_SEAT, &roster, 7);
    client.setup_timeout = Duration::from_millis(400);
    let (l, a) = bind();
    lurker(a, true);
    lurker(a, false);
    let t = Instant::now();
    assert_eq!(client.accept_custodians(&l).err().unwrap().kind(), ErrorKind::TimedOut);
    assert!(t.elapsed() < Duration::from_millis(2000), "in-flight strangers held the loop: {:?}", t.elapsed());
}

/// Run `before` against a client listener that is already accepting, then connect the three real custodians as
/// initiators. Returns the client's signature count after `before` and after setup.
fn client_after(session: u8, before: impl FnOnce(&Roster, SocketAddr)) -> (usize, usize) {
    let roster = Arc::new(roster_with(false));
    let client = endpoint(CLIENT_SEAT, &roster, session);
    let secret = client.secret.clone();
    let (l, a) = bind();
    std::thread::scope(|sc| {
        let acc = sc.spawn(|| client.accept_custodians(&l));
        before(&roster, a);
        let junk_signs = signs(&secret);
        for id in 0..CUSTODIANS {
            let ep = endpoint(id, &roster, session);
            initiate(&ep, TcpStream::connect(a).unwrap(), CLIENT_SEAT, soon()).unwrap();
        }
        assert_eq!(acc.join().unwrap().unwrap().len(), CUSTODIANS);
        (junk_signs, signs(&secret))
    })
}

#[test]
fn junk_hellos_cost_the_responder_no_signature() {
    let (junk_signs, total) = client_after(13, |roster, a| {
        let stranger = SeatSecret::from_seeds(&[200; ED448_SEED_BYTES], &[201; 32]);
        for i in 0..40u8 {
            let mut forged = hello(&secret(0), 13, roster, 0, CLIENT_SEAT);
            forged[8 + M1_BODY_BYTES + 5] ^= 1 + i % 7; // a valid-looking hello with a broken signature
            let mut random = framed(&[0u8; M1_BYTES]);
            random[8..].iter_mut().zip(urandom32().iter().cycle()).for_each(|(b, r)| *b = r.wrapping_add(i));
            random[8..10].copy_from_slice(b"H3");
            junk(a, &urandom32()[..8]);
            junk(a, &random);
            junk(a, &forged);
            junk(a, &hello(&stranger, 13, roster, 0, CLIENT_SEAT)); // unpinned key
            junk(a, &hello(&secret(1), 13, roster, 0, CLIENT_SEAT)); // a pinned key claiming another seat
        }
    });
    assert_eq!(junk_signs, 0, "200 junk hellos made the responder sign");
    assert_eq!(total, 3);
}

#[test]
fn a_replayed_hello_buys_one_signature_at_most_and_cannot_finish() {
    let (junk_signs, total) = client_after(14, |roster, a| {
        let m1 = hello(&secret(0), 14, roster, 0, CLIENT_SEAT);
        // first copy: the responder answers, but the replayer cannot sign M3 over the fresh transcript
        let mut s = TcpStream::connect(a).unwrap();
        s.set_read_timeout(Some(Duration::from_secs(20))).unwrap();
        s.write_all(&m1).unwrap();
        assert_eq!(copy_frame(&mut s, false).unwrap().len(), 8 + M2_BYTES);
        s.write_all(&framed(&[0u8; HYBRID_SIG_BYTES])).unwrap();
        assert!(copy_frame(&mut s, true).is_none(), "no key confirmation for a replayer");
        // second copy: refused before the responder signs again
        junk(a, &m1);
    });
    assert_eq!(junk_signs, 1);
    assert_eq!(total, 4);
}

#[test]
fn a_second_authenticated_connection_for_a_filled_seat_is_refused() {
    let roster = Arc::new(roster_with(false));
    let client = endpoint(CLIENT_SEAT, &roster, 15);
    let (l, a) = bind();
    std::thread::scope(|sc| {
        let acc = sc.spawn(|| client.accept_custodians(&l));
        let ep0 = endpoint(0, &roster, 15);
        initiate(&ep0, TcpStream::connect(a).unwrap(), CLIENT_SEAT, soon()).unwrap();
        assert!(initiate(&ep0, TcpStream::connect(a).unwrap(), CLIENT_SEAT, soon()).is_err());
        for id in 1..CUSTODIANS {
            initiate(&endpoint(id, &roster, 15), TcpStream::connect(a).unwrap(), CLIENT_SEAT, soon()).unwrap();
        }
        assert_eq!(acc.join().unwrap().unwrap().len(), CUSTODIANS);
    });
}

#[test]
fn a_dribbled_session_frame_hits_its_frame_deadline() {
    let roster = Arc::new(roster_with(false));
    let (l0, a0) = bind();
    let (lp, ap) = bind();
    // forward the handshake, then deliver the first session frame one byte every 20 ms
    std::thread::spawn(move || {
        let (mut ri, _) = lp.accept().unwrap();
        let mut wr = TcpStream::connect(a0).unwrap();
        let (mut rr, mut wi) = (wr.try_clone().unwrap(), ri.try_clone().unwrap());
        std::thread::spawn(move || {
            let _ = std::io::copy(&mut rr, &mut wi);
        });
        for _ in 0..2 {
            let f = copy_frame(&mut ri, false).unwrap();
            wr.write_all(&f).unwrap();
        }
        let f = copy_frame(&mut ri, true).unwrap();
        for b in f {
            if wr.write_all(&[b]).is_err() {
                break;
            }
            std::thread::sleep(Duration::from_millis(20));
        }
    });
    let resp = std::thread::spawn({
        let roster = roster.clone();
        move || {
            let mut ep = endpoint(0, &roster, 7);
            ep.io_timeout = Duration::from_millis(300);
            let (_, mut r) = respond_one(&ep, &l0, 1).unwrap();
            let t = Instant::now();
            (r.recv().map_err(|e| e.kind()), t.elapsed())
        }
    });
    let mut i = initiate(&endpoint(1, &roster, 7), TcpStream::connect(ap).unwrap(), 0, soon()).unwrap();
    i.send(&[7u8; 200]).unwrap();
    let (got, took) = resp.join().unwrap();
    assert_eq!(got, Err(ErrorKind::TimedOut));
    assert!(took < Duration::from_millis(1500), "a byte every 20 ms stretched a 300 ms frame deadline to {took:?}");
}
