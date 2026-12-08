use super::*;
use crate::net::{run_wire_session, StageStat, Traffic, WireError};
use std::collections::BTreeMap;

fn secret(i: usize) -> SeatSecret {
    SeatSecret::from_seeds(&[i as u8 + 1; 32], &[i as u8 + 101; 32])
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
    same_ml[CLIENT_SEAT].as_mut().unwrap().mldsa44 = pubs[2].mldsa44.clone();
    assert_eq!(Roster::new(same_ml).unwrap_err(), RosterError::SharedKey(2, CLIENT_SEAT));

    let mut missing = base.clone();
    missing[1] = None;
    assert_eq!(Roster::new(missing).unwrap_err(), RosterError::MissingSeat(1));

    let mut short_ml = base.clone();
    short_ml[0].as_mut().unwrap().mldsa44.pop();
    assert_eq!(Roster::new(short_ml).unwrap_err(), RosterError::BadKey(0));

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
            let s = accept_until(&l0, Instant::now() + Duration::from_secs(20))?;
            respond(&ep, s, |a| a == 1)
        }
    });
    let mut ep = endpoint(1, &roster, init_session);
    if let Some(s) = init_secret {
        ep.secret = Arc::new(s);
    }
    let init = initiate(&ep, TcpStream::connect(target).unwrap(), 0);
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
fn hybrid_mlkem768_x25519_derivation_and_malformed_key_rejection() {
    assert_eq!((MLKEM768_EK_BYTES, MLKEM768_CT_BYTES), (1184, 1088));
    let dk = MlKem768DecapsKey::keygen_from_seed(&[0x41; 32], &[0x42; 32]);
    for tamper_ct in [false, true] {
        let a = Ephemeral::new();
        let b = Ephemeral::new();
        let (e_a, e_b) = (a.pk, b.pk);
        let (mut ct, ss_b) = mlkem768::encapsulate_deterministic(dk.encapsulation_key(), &[0x43; 32]).unwrap();
        let mut m1 = Vec::with_capacity(M1_BYTES);
        m1.extend_from_slice(b"H1");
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
    assert!(mlkem768::validate_ek(&bad_ek).is_err());
    assert!(mlkem768::encapsulate_deterministic(&bad_ek, &[0x43; 32]).is_err());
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
    m2[8 + 64] ^= 1;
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

    let (init, resp) = link_pair(Some(Box::new(make_m1_kem_key_noncanonical)), None, 7);
    assert!(init.is_err());
    assert_eq!(resp.err().unwrap().kind(), ErrorKind::InvalidData);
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
    let (i, r) = link_pair(None, Some(SeatSecret::from_seeds(&[200; 32], &[201; 32])), 7);
    assert_eq!(r.err().unwrap().kind(), ErrorKind::PermissionDenied);
    assert!(i.is_err());
    let (i, r) = link_pair(None, None, 8);
    assert_eq!(r.err().unwrap().kind(), ErrorKind::PermissionDenied);
    assert!(i.is_err());

    // an initiator with a different roster digest (an extra miner seat)
    let (l0, a0) = bind();
    let resp = std::thread::spawn(move || {
        let ep = endpoint(0, &Arc::new(roster_with(false)), 7);
        let s = accept_until(&l0, Instant::now() + Duration::from_secs(20))?;
        respond(&ep, s, |a| a == 1).map(|_| ())
    });
    let ep = endpoint(1, &Arc::new(roster_with(true)), 7);
    assert!(initiate(&ep, TcpStream::connect(a0).unwrap(), 0).is_err());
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
