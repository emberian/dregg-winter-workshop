//! A two-layer (GDN + full attention) trunk step on three custodians that each own one thread and talk only over
//! the authenticated TCP mesh, against the in-process reference ([`super::run_three`]).

use super::*;
use crate::distributed::{accept_custodians, CustodianHost, PartySeeds};
use crate::model_rns::traffic;
use dark_3pc_core::net::tcp::{Roster, SeatPublic, SeatSecret, TcpEndpoint, CLIENT_SEAT, SEATS};
use std::io::{Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::time::Duration;

/// Opened token, opened last hidden row (evaluators 0 and 1 only) and `(online, offline, rounds)` traffic.
type Outcome = (Option<Vec<i128>>, Option<Vec<i128>>, (u64, u64, u64));

fn forward(p: &mut Party, flip_share: bool) -> Outcome {
    let mut cfg = BonsaiConfig::tiny_test();
    cfg.num_layers = 2;
    cfg.full_attention_interval = 2;
    cfg.mtp = None;
    let d = cfg.hidden_size;
    let frot = cfg.hadamard_frot();
    let (gdn_plan, gdn_pr) = synth_gdn_plan_and_planr(&cfg, 0);
    let attn_w = synth_attn_layer(&cfg, 1);
    let (_, attn_mlp_src) = synth_gdn_plan_and_planr(&cfg, 1);
    let head = HeadR {
        rs: gdn_plan.rs_post.clone(),
        site: NormSite { pre: 4, vb_x: 30, vb_out: 55 },
        norm_w: gdn_pr.ln_in.clone(),
        lm: synth_proj_r(&cfg, 500, cfg.vocab_size, d, 0.02),
        logit_shift: FN + frot + FQ - 10,
        logit_vb: FN + frot + FQ + 6,
    };
    let model = ModelR {
        cfg: cfg.clone(),
        layers: vec![LayerR::Gdn { plan: gdn_plan, pr: gdn_pr }, LayerR::Attn { mlp: attn_mlp_src.mlp, slot: 0 }],
        head,
        mtp: None,
    };
    let mut st = ModelState::new_recurrent(&cfg, 2, vec![Box::new(AttnRns::new(attn_w))]);
    let tabs = CmpTables::new();
    let x_vals: Vec<i128> = (0..d).map(|i| ((i as i128 % 9) - 4) << (FX - 4)).collect();
    let mut x0 = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &x_vals));
    if flip_share && p.id == 1 {
        x0.v[0] = ZmExt2::add(x0.v[0], ZmExt2::from_i128(1));
    }
    let mut local = LocalShareMatmul;
    let (tok, last) = step_with_hidden_and_backend(p, &model, &mut st, &tabs, &x0, &mut local);
    let t = open_zm(p, &tok);
    let h = open_zm(p, &last);
    (t, h, traffic(p))
}

/// `run_three`'s seeds, so a fixed-seed TCP run replays the reference transcript.
fn fixed(id: usize) -> PartySeeds {
    PartySeeds::Fixed {
        pair: std::array::from_fn(|j| if j == id { [0u8; 32] } else { [(id.min(j) * 13 + id.max(j)) as u8 + 17; 32] }),
        own: [id as u8 + 83; 32],
    }
}

fn secret(i: usize) -> SeatSecret {
    SeatSecret::from_seeds(&[i as u8 + 31; dark_3pc_core::net::tcp::ED448_SEED_BYTES], &[i as u8 + 131; 32])
}

fn bind() -> (TcpListener, SocketAddr) {
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let a = l.local_addr().unwrap();
    (l, a)
}

/// Three custodian threads and a client on loopback; custodian 2 dials custodian 0 at `c2_to_c0` when given (a
/// proxy). Returns each custodian's result.
fn run_tcp(seeds: fn(usize) -> PartySeeds, flip_share: bool, c2_to_c0: Option<(TcpListener, fn(TcpListener, SocketAddr))>) -> Vec<Result<Outcome, String>> {
    let seats: [Option<SeatPublic>; SEATS] = std::array::from_fn(|i| (i <= CLIENT_SEAT).then(|| secret(i).public(format!("custody-operator-{i}").as_bytes())));
    let roster = Arc::new(Roster::new(seats).unwrap());
    let endpoint = |seat: usize| TcpEndpoint {
        seat,
        session_id: [0x5a; 32],
        roster: roster.clone(),
        secret: Arc::new(secret(seat)),
        io_timeout: Duration::from_secs(60),
        setup_timeout: Duration::from_secs(60),
    };
    let (l0, a0) = bind();
    let (l1, a1) = bind();
    let (lc, ac) = bind();
    let mut a0_for_2 = a0;
    if let Some((lp, start)) = c2_to_c0 {
        a0_for_2 = lp.local_addr().unwrap();
        start(lp, a0);
    }
    let hosts: Vec<CustodianHost> = [Some(l0), Some(l1), None]
        .into_iter()
        .enumerate()
        .map(|(id, listener)| CustodianHost {
            endpoint: endpoint(id),
            listener,
            addrs: [Some(if id == 2 { a0_for_2 } else { a0 }), Some(a1), None, Some(ac), None],
            miner: false,
        })
        .collect();
    let client = endpoint(CLIENT_SEAT);
    std::thread::scope(|sc| {
        let hs: Vec<_> = hosts
            .into_iter()
            .enumerate()
            .map(|(id, h)| sc.spawn(move || h.run(seeds(id), Correlations::Dealt, |p| forward(p, flip_share))))
            .collect();
        // the client holds its links open until every custodian has finished
        let links = accept_custodians(&client, &lc).unwrap();
        let out = hs.into_iter().map(|h| h.join().unwrap()).collect();
        drop(links);
        out
    })
}

#[test]
fn tcp_custodians_reproduce_the_in_process_step_bit_for_bit() {
    let reference = run_three(|mut p| forward(&mut p, false));
    let tcp = run_tcp(fixed, false, None);
    for id in 0..3 {
        let got = tcp[id].as_ref().unwrap_or_else(|e| panic!("custodian {id}: {e}"));
        assert_eq!(got, &reference[id], "custodian {id}: opened token, opened hidden row and traffic");
    }
    assert!(reference[0].0.is_some() && reference[0].1.as_ref().is_some_and(|h| !h.is_empty()));
    assert_eq!(reference[0].0, reference[1].0);
}

#[test]
fn tcp_custodians_with_agreed_seeds_complete_and_agree() {
    let tcp = run_tcp(|_| PartySeeds::Agreed, false, None);
    let r: Vec<&Outcome> = tcp.iter().map(|r| r.as_ref().unwrap()).collect();
    assert!(r[0].0.is_some());
    assert_eq!(r[0].0, r[1].0, "evaluators open the same token");
    assert_eq!(r[0].1, r[1].1, "evaluators open the same hidden row");
}

#[test]
fn one_flipped_share_aborts_every_custodian_before_any_output() {
    let tcp = run_tcp(fixed, true, None);
    for (id, r) in tcp.iter().enumerate() {
        assert!(r.is_err(), "custodian {id} finished on a corrupted share: {r:?}");
    }
}

fn frame(s: &mut TcpStream, aead: bool) -> Option<Vec<u8>> {
    let mut h = [0u8; 8];
    s.read_exact(&mut h).ok()?;
    let n = u64::from_le_bytes(h) as usize + if aead { dark_3pc_core::net::tcp::TAG_BYTES } else { 0 };
    let mut f = h.to_vec();
    f.resize(8 + n, 0);
    s.read_exact(&mut f[8..]).ok()?;
    Some(f)
}

/// Forward custodian 2 -> custodian 0, sending its fourth session frame twice; forward the other direction as is.
fn replay_fourth_frame(lp: TcpListener, a0: SocketAddr) {
    std::thread::spawn(move || {
        let (mut from2, _) = lp.accept().unwrap();
        let mut to0 = TcpStream::connect(a0).unwrap();
        let (mut back_r, mut back_w) = (to0.try_clone().unwrap(), from2.try_clone().unwrap());
        std::thread::spawn(move || {
            let _ = std::io::copy(&mut back_r, &mut back_w);
            let _ = back_w.shutdown(Shutdown::Write);
        });
        // two handshake frames (hello, initiator signature), then session frames
        let mut k = 0usize;
        while let Some(f) = frame(&mut from2, k >= 2) {
            if to0.write_all(&f).is_err() || (k == 2 + 3 && to0.write_all(&f).is_err()) {
                break;
            }
            k += 1;
        }
        let _ = to0.shutdown(Shutdown::Write);
    });
}

#[test]
fn one_replayed_tcp_frame_aborts_every_custodian_before_any_output() {
    let (lp, _) = bind();
    let tcp = run_tcp(fixed, false, Some((lp, replay_fourth_frame)));
    for (id, r) in tcp.iter().enumerate() {
        assert!(r.is_err(), "custodian {id} finished across a replayed frame: {r:?}");
    }
    let transport: String = dark_3pc_core::net::WireError::Transport.into();
    assert!(tcp[0].as_ref().err().unwrap().contains(&transport), "custodian 0 rejects the replay at the frame layer: {:?}", tcp[0]);
}
