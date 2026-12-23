// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;

use dregg_id::decaf448::Decaf448Point;
use rand::seq::index::sample;

use crate::hornet::{
    decapsulate_worker_session_key, encapsulate_worker_session_key, generate_worker_keypair,
    HornetError, RelayNode, TickDedupSet, WorkerPublicKey, HOPS,
};

const T_START: u32 = 100;
const T_END: u32 = 164;
const TICK: u64 = 103;
const WORKER_ID: u32 = 9_000;

/// What a malicious relay does to the one cell it carries for a circuit.
#[derive(Clone, Copy, Debug)]
enum Fault {
    /// Silently drops the cell.
    Drop,
    /// Replaces the cell with uniformly random junk of the right length.
    Junk,
    /// Flips one bit inside the shard body (a cell that still parses).
    BitFlip,
}

struct Net {
    relays: Vec<[RelayNode; HOPS]>,
    circuits: Vec<ClientCircuit>,
}

fn net(n: usize) -> Net {
    let mut relays = Vec::with_capacity(n);
    let mut circuits = Vec::with_capacity(n);
    for c in 0..n {
        let base = 1 + 3 * c as u32;
        let r = [
            RelayNode::new(base),
            RelayNode::new(base + 1),
            RelayNode::new(base + 2),
        ];
        circuits.push(ClientCircuit::setup(&r, WORKER_ID, 40 + c as u32, T_START, T_END).unwrap());
        relays.push(r);
    }
    Net { relays, circuits }
}

fn random_payload(len: usize) -> Vec<u8> {
    let mut p = vec![0u8; len];
    OsRng.fill_bytes(&mut p);
    p
}

fn apply_fault(buf: &mut [u8], fault: Fault) {
    match fault {
        Fault::Drop => unreachable!("drops are handled by the router"),
        Fault::Junk => OsRng.fill_bytes(buf),
        // Past the 24 B header-protected shard header lies the sealed shard body.
        Fault::BitFlip => buf[SHARD_HEADER_LEN + 7] ^= 0x10,
    }
}

/// Route one forward packet `R_1 -> R_2 -> R_3` with real per-hop AEAD processing; a fault at hop
/// `h` is applied to the frame that hop forwards. Returns the exit cell delivered to the worker.
fn route_forward(
    relays: &[RelayNode; HOPS],
    mut pkt: ForwardPacket,
    fault: Option<(usize, Fault)>,
    aead_rejects: &mut usize,
) -> Option<Vec<u8>> {
    for (h, relay) in relays.iter().enumerate() {
        let mut seen = TickDedupSet::with_capacity(4);
        match relay.process_forward_in_place(&mut pkt, &mut seen) {
            Ok(_) => {}
            Err(HornetError::ActiveTaggingRejected) => {
                *aead_rejects += 1;
                return None;
            }
            Err(e) => panic!("unexpected hop error {e:?}"),
        }
        match fault {
            Some((fh, Fault::Drop)) if fh == h => return None,
            Some((fh, f)) if fh == h => apply_fault(&mut pkt.payload, f),
            _ => {}
        }
    }
    Some(pkt.payload)
}

/// Route one backward packet `R_3 -> R_2 -> R_1` . Each relay checks its payload tag, so a
/// frame altered after hop `h` is dropped by the next relay.
fn route_backward(
    relays: &[RelayNode; HOPS],
    mut pkt: BackwardPacket,
    fault: Option<(usize, Fault)>,
) -> Option<BackwardPacket> {
    for h in (0..HOPS).rev() {
        relays[h].process_backward_in_place(&mut pkt).ok()?;
        match fault {
            Some((fh, Fault::Drop)) if fh == h => return None,
            Some((fh, f)) if fh == h => apply_fault(&mut pkt.payload, f),
            _ => {}
        }
    }
    Some(pkt)
}

#[test]
fn gf256_tables_are_a_field() {
    for a in 1..=255u8 {
        assert_eq!(gf_mul(a, gf_inv(a)), 1, "inverse of {a}");
        assert_eq!(gf_mul(a, 1), a);
        assert_eq!(gf_mul(a, 0), 0);
    }
    // Distributivity spot-check against carry-less multiply mod 0x11d.
    let clmul = |mut a: u8, mut b: u8| {
        let mut r = 0u8;
        while b != 0 {
            if b & 1 != 0 {
                r ^= a;
            }
            let hi = a & 0x80;
            a <<= 1;
            if hi != 0 {
                a ^= 0x1d;
            }
            b >>= 1;
        }
        r
    };
    for a in 0..=255u8 {
        for b in [0u8, 1, 2, 3, 0x53, 0x8e, 0xca, 0xff] {
            assert_eq!(gf_mul(a, b), clmul(a, b));
        }
    }
}

#[test]
fn every_k_subset_of_n_shards_reconstructs() {
    let params = CodeParams::new(4, 3).unwrap();
    let shard_len = 257;
    let data = random_payload(4 * shard_len - 13);
    let shards = rs_encode(params, &data, shard_len).unwrap();
    let mut padded = data.clone();
    padded.resize(4 * shard_len, 0);
    let mut subsets = 0;
    for mask in 0u32..(1 << 7) {
        if mask.count_ones() != 4 {
            continue;
        }
        let picked: Vec<(usize, &[u8])> = (0..7)
            .filter(|i| mask & (1 << i) != 0)
            .map(|i| (i, shards[i].as_slice()))
            .collect();
        assert_eq!(
            rs_reconstruct(params, &picked, shard_len).unwrap(),
            padded,
            "subset {mask:07b}"
        );
        subsets += 1;
    }
    assert_eq!(subsets, 35);
    let three: Vec<(usize, &[u8])> = (4..7).map(|i| (i, shards[i].as_slice())).collect();
    assert_eq!(
        rs_reconstruct(params, &three, shard_len),
        Err(CodedError::InsufficientShards { have: 3, need: 4 })
    );
}

/// A `37,120 B` 58-bit `StreamReinsPIRe` query on `4 KiB` cells: `k = 10` data + `m = 3` parity
/// across 13 relay-disjoint circuits. For every hop position and every fault type, 3 malicious
/// relays (one per victim circuit) cannot stop delivery within the single tick it was sent.
#[test]
fn stream_query_survives_m_malicious_relays_in_one_tick() {
    let class = CellClass::Small4KiB;
    let k = CodedMultiCircuitConveyor::data_shards_for(class, 37_120);
    assert_eq!(k, 10);
    let params = CodeParams::new(k, 3).unwrap();
    let Net { relays, circuits } = net(params.n());
    let worker_key = [0x42u8; 32];
    let stripe_key = derive_stripe_key(&worker_key);
    let conveyor = CodedMultiCircuitConveyor::new(circuits, params, class, worker_key).unwrap();
    assert_eq!(conveyor.stripe_key(), &stripe_key);
    let query = random_payload(37_120);

    for hop in 0..HOPS {
        for fault in [Fault::Drop, Fault::Junk, Fault::BitFlip] {
            let tick = TICK + (hop * 3) as u64;
            let packets = conveyor.emit_tick(tick, &query).unwrap();
            assert_eq!(packets.len(), params.n());
            assert!(packets
                .iter()
                .all(|p| p.tick_id == tick && p.payload.len() == class.payload_bytes()));

            let bad: Vec<usize> = sample(&mut OsRng, params.n(), params.m()).into_vec();
            let mut aead_rejects = 0;
            let mut cells = Vec::new();
            for (i, pkt) in packets.into_iter().enumerate() {
                let f = bad.contains(&i).then_some((hop, fault));
                if let Some(cell) = route_forward(&relays[i], pkt, f, &mut aead_rejects) {
                    // Tampered exit cells go first so the decoder must actively reject them.
                    if f.is_some() {
                        cells.insert(0, cell);
                    } else {
                        cells.push(cell);
                    }
                }
            }
            // Tampering before the exit dies at the next hop's AEAD; exit tampering reaches the worker.
            let tampered_mid_path = !matches!(fault, Fault::Drop) && hop < HOPS - 1;
            assert_eq!(aead_rejects, if tampered_mid_path { params.m() } else { 0 });
            let delivered_bad = if matches!(fault, Fault::Drop) || tampered_mid_path {
                0
            } else {
                params.m()
            };
            assert_eq!(cells.len(), params.k() + delivered_bad);

            let opened = open_coded_cells(class, &stripe_key, tick, &cells).unwrap();
            assert_eq!(opened.payload, query, "hop {hop} fault {fault:?}");
            assert_eq!(opened.authentic, params.k());
            assert_eq!(opened.rejected, delivered_bad);
        }
    }
}

#[test]
fn one_failure_beyond_m_is_reported_not_misdecoded() {
    let class = CellClass::Small4KiB;
    let params = CodeParams::new(3, 2).unwrap();
    let Net { relays, circuits } = net(params.n());
    let worker_key = [7u8; 32];
    let stripe_key = derive_stripe_key(&worker_key);
    let conveyor = CodedMultiCircuitConveyor::new(circuits, params, class, worker_key).unwrap();
    let payload = random_payload(9_000);
    let packets = conveyor.emit_tick(TICK, &payload).unwrap();
    let mut aead_rejects = 0;
    let cells: Vec<Vec<u8>> = packets
        .into_iter()
        .enumerate()
        .filter_map(|(i, p)| {
            let f = (i < 3).then_some((1, Fault::Junk));
            route_forward(&relays[i], p, f, &mut aead_rejects)
        })
        .collect();
    assert_eq!(aead_rejects, 3);
    assert_eq!(
        open_coded_cells(class, &stripe_key, TICK, &cells),
        Err(CodedError::InsufficientShards { have: 2, need: 3 })
    );
}

/// A `64 KiB` snapshot returned over `SURB-AHDR` replies: `k = 17` + `m = 2` across 19 circuits, with
/// one backward relay dropping its reply and another altering its reply payload, which the next relay
/// then drops.
#[test]
fn snapshot_reply_survives_backward_droppers_and_tamperers() {
    let class = CellClass::Small4KiB;
    let k = 65_536usize.div_ceil(CodedMultiCircuitConveyor::reply_shard_capacity(class));
    assert_eq!(k, 17);
    let params = CodeParams::new(k, 2).unwrap();
    let Net { relays, circuits } = net(params.n());
    let worker_key = [0x99u8; 32];
    let stripe_key = derive_stripe_key(&worker_key);
    let conveyor = CodedMultiCircuitConveyor::new(circuits, params, class, worker_key).unwrap();
    assert!(conveyor.max_reply_payload() >= 65_536);

    let (envelopes, states) = conveyor.build_surbs(TICK);
    let surbs: Vec<(SurbEnvelope, u32)> = envelopes
        .into_iter()
        .zip(conveyor.circuits())
        .map(|(e, c)| (e, c.cohort_id))
        .collect();
    let snapshot = random_payload(65_536);
    let replies = seal_coded_reply(class, &stripe_key, TICK, params, surbs, &snapshot).unwrap();
    assert!(replies
        .iter()
        .all(|r| r.payload.len() == class.payload_bytes()));

    let arrived: Vec<Option<BackwardPacket>> = replies
        .into_iter()
        .enumerate()
        .map(|(i, r)| {
            let fault = match i {
                5 => Some((1, Fault::Drop)),
                11 => Some((2, Fault::BitFlip)),
                _ => None,
            };
            route_backward(&relays[i], r, fault)
        })
        .collect();
    assert!(arrived.iter().enumerate().all(|(i, r)| r.is_none() == [5, 11].contains(&i)));

    let opened = conveyor.open_coded_reply(TICK, &states, &arrived).unwrap();
    assert_eq!(opened.payload, snapshot);
    assert_eq!(opened.authentic, params.k());
}

#[test]
fn circuits_sharing_a_relay_are_refused() {
    let r = [RelayNode::new(1), RelayNode::new(2), RelayNode::new(3)];
    let s = [RelayNode::new(4), RelayNode::new(2), RelayNode::new(5)];
    let a = ClientCircuit::setup(&r, WORKER_ID, 1, T_START, T_END).unwrap();
    let b = ClientCircuit::setup(&s, WORKER_ID, 2, T_START, T_END).unwrap();
    let params = CodeParams::new(1, 1).unwrap();
    assert_eq!(
        CodedMultiCircuitConveyor::new(vec![a, b], params, CellClass::Small4KiB, [0x11; 32]).err(),
        Some(CodedError::NotRelayDisjoint { relay_id: 2 })
    );
}

#[test]
fn from_circuits_enforces_shared_nonzero_worker_key_and_derives_stripe_key() {
    let class = CellClass::Small4KiB;
    let params = CodeParams::new(2, 1).unwrap();

    // Independent random worker_keys from plain ClientCircuit::setup are rejected by from_circuits.
    let Net { circuits, .. } = net(params.n());
    assert_eq!(
        CodedMultiCircuitConveyor::from_circuits(circuits, params, class).err(),
        Some(CodedError::WorkerKeyMismatch { circuit: 1 })
    );

    // All-zero worker_key is rejected.
    let Net { circuits, .. } = net(params.n());
    assert_eq!(
        CodedMultiCircuitConveyor::new(circuits, params, class, [0u8; 32]).err(),
        Some(CodedError::ZeroWorkerKey)
    );

    // Hybrid ML-KEM-768 + Decaf448 KEM establishes an identical end-to-end client<->worker key
    // and rejects identity Decaf448 public keys.
    let worker_kp = generate_worker_keypair();
    let bad_pk = WorkerPublicKey {
        mlkem768_ek: worker_kp.public.mlkem768_ek,
        decaf448_pk: Decaf448Point::IDENTITY,
    };
    assert_eq!(
        encapsulate_worker_session_key(&bad_pk, WORKER_ID),
        Err(HornetError::InvalidAlphaPoint)
    );
    let (cap, client_wk) = encapsulate_worker_session_key(&worker_kp.public, WORKER_ID).unwrap();
    let worker_wk = decapsulate_worker_session_key(&worker_kp, &cap, WORKER_ID).unwrap();
    assert_eq!(client_wk, worker_wk);

    let Net { circuits, .. } = net(params.n());
    let bound: Vec<ClientCircuit> = circuits
        .into_iter()
        .map(|c| c.with_worker_key(client_wk))
        .collect();
    let conv = CodedMultiCircuitConveyor::from_circuits(bound, params, class).unwrap();
    assert_eq!(conv.stripe_key(), &derive_stripe_key(&worker_wk));
}

/// Full 1-RTT coded round-trip with in-band return SURBs and E2E DH `worker_key` -> `stripe_key`:
/// a `37,120 B` query rides forward with all `n` SURBs encrypted + erasure-coded inside the stripe,
/// survives `m = 3` forward faults (`Drop`, `Junk`, `BitFlip`) on circuits `{0, 1, 2}`, and the
/// worker extracts all `n` SURBs with zero out-of-band state and returns a `38 KiB` coded reply
/// surviving `m = 3` *different* backward faults on circuits `{3, 4, 5}` in the same RTT.
#[test]
fn in_band_surbs_round_trip_survives_independent_fwd_and_bwd_faults() {
    let class = CellClass::Stream40KiB;
    let query_len = 37_120usize;
    let m = 3usize;
    let k = CodedMultiCircuitConveyor::data_shards_for_with_surbs(class, query_len, m).max(3);
    let params = CodeParams::new(k, m).unwrap();

    // Post-quantum hybrid ML-KEM-768 + Decaf448 client<->worker key agreement (invisible to all 3n relays).
    let worker_kp = generate_worker_keypair();
    let (cap, client_wk) = encapsulate_worker_session_key(&worker_kp.public, WORKER_ID).unwrap();
    let worker_wk = decapsulate_worker_session_key(&worker_kp, &cap, WORKER_ID).unwrap();
    let worker_stripe_key = derive_stripe_key(&worker_wk);

    let mut relays = Vec::with_capacity(params.n());
    let mut circuits = Vec::with_capacity(params.n());
    for c in 0..params.n() {
        let base = 200 + 3 * c as u32;
        let r = [
            RelayNode::new(base),
            RelayNode::new(base + 1),
            RelayNode::new(base + 2),
        ];
        circuits.push(
            ClientCircuit::setup_with_worker_key(&r, WORKER_ID, 80 + c as u32, T_START, T_END, client_wk)
                .unwrap(),
        );
        relays.push(r);
    }
    let conveyor = CodedMultiCircuitConveyor::from_circuits(circuits, params, class).unwrap();
    assert!(conveyor.max_payload_with_surbs() >= query_len);

    let query = random_payload(query_len);
    let reply_tick = TICK + 1;
    let (fwd_pkts, states) = conveyor.emit_tick_with_surbs(TICK, reply_tick, &query).unwrap();
    assert_eq!(fwd_pkts.len(), params.n());
    assert_eq!(states.len(), params.n());

    // Inject m = 3 forward faults across circuits {0, 1, 2}.
    let mut aead_rejects = 0;
    let mut exit_cells = Vec::new();
    for (i, pkt) in fwd_pkts.into_iter().enumerate() {
        let fault = match i {
            0 => Some((0, Fault::Drop)),
            1 => Some((1, Fault::Junk)),
            2 => Some((2, Fault::BitFlip)),
            _ => None,
        };
        if let Some(cell) = route_forward(&relays[i], pkt, fault, &mut aead_rejects) {
            if fault.is_some() {
                exit_cells.insert(0, cell);
            } else {
                exit_cells.push(cell);
            }
        }
    }
    assert_eq!(aead_rejects, 1);

    // Direction AAD domain separation: plain `open_coded_cells` rejects `ForwardWithSurbs` cells.
    assert_eq!(
        open_coded_cells(class, &worker_stripe_key, TICK, &exit_cells),
        Err(CodedError::InsufficientShards { have: 0, need: 1 })
    );

    // Worker reconstructs BOTH the query AND all `n` return SURBs in-band!
    let opened_req = open_coded_cells_with_surbs(class, &worker_stripe_key, TICK, &exit_cells).unwrap();
    assert_eq!(opened_req.payload, query);
    assert_eq!(opened_req.surbs.len(), params.n());
    assert_eq!(opened_req.reply_tick_id, reply_tick);
    assert_eq!(opened_req.params, params);
    assert_eq!(opened_req.authentic, params.k());
    assert_eq!(opened_req.rejected, 1);

    // Worker seals a 38 KiB coded reply directly from `opened_req` (zero out-of-band SURBs).
    let reply_payload = random_payload(38_000);
    let bwd_pkts = opened_req
        .seal_reply(class, &worker_stripe_key, &reply_payload)
        .unwrap();
    assert_eq!(bwd_pkts.len(), params.n());

    // Inject m = 3 *different* backward faults across circuits {3, 4, 5}!
    let arrived: Vec<Option<BackwardPacket>> = bwd_pkts
        .into_iter()
        .enumerate()
        .map(|(i, pkt)| {
            let fault = match i {
                3 => Some((2, Fault::Drop)),
                4 => Some((1, Fault::Junk)),
                5 => Some((0, Fault::BitFlip)),
                _ => None,
            };
            route_backward(&relays[i], pkt, fault)
        })
        .collect();

    let opened_reply = conveyor
        .open_coded_reply(reply_tick, &states, &arrived)
        .unwrap();
    assert_eq!(opened_reply.payload, reply_payload);
    assert_eq!(opened_reply.authentic, params.k());
}

#[test]
fn emit_tick_with_surbs_enforces_payload_and_tick_bounds() {
    let class = CellClass::Stream40KiB;
    let params = CodeParams::new(2, 1).unwrap();
    let Net { circuits, .. } = net(params.n());
    let conveyor = CodedMultiCircuitConveyor::new(circuits, params, class, [0x55; 32]).unwrap();
    let max = conveyor.max_payload_with_surbs();
    assert!(conveyor.emit_tick_with_surbs(TICK, TICK + 1, &vec![0xabu8; max]).is_ok());
    assert_eq!(
        conveyor.emit_tick_with_surbs(TICK, TICK + 1, &vec![0xabu8; max + 1]).err(),
        Some(CodedError::PayloadTooLarge { have: max + 1, max })
    );
    assert_eq!(
        conveyor.emit_tick_with_surbs(TICK, T_END as u64, b"x").err(),
        Some(CodedError::TickOutsideCircuit {
            circuit: 0,
            tick: T_END as u64,
        })
    );
}

#[test]
fn shards_are_bound_to_key_tick_and_direction() {
    let params = CodeParams::new(3, 2).unwrap();
    let key = [3u8; 32];
    let payload = random_payload(1_000);
    let msgs = seal_stripe(&key, StripeDirection::Forward, 50, params, 4_000, &payload).unwrap();
    let as_slices = || msgs.iter().map(Vec::as_slice);

    let ok = open_stripe(&key, StripeDirection::Forward, 50, as_slices()).unwrap();
    assert_eq!(ok.payload, payload);
    let insufficient = Err(CodedError::InsufficientShards { have: 0, need: 1 });
    assert_eq!(
        open_stripe(&key, StripeDirection::Forward, 51, as_slices()),
        insufficient
    );
    assert_eq!(
        open_stripe(&key, StripeDirection::Reply, 50, as_slices()),
        insufficient
    );
    assert_eq!(
        open_stripe(&[4u8; 32], StripeDirection::Forward, 50, as_slices()),
        insufficient
    );

    // Authentic shards of an older stripe for the same tick, replayed by relays, are a separate
    // group and cannot displace or poison the live stripe.
    let stale = seal_stripe(
        &key,
        StripeDirection::Forward,
        50,
        params,
        4_000,
        &random_payload(1_000),
    )
    .unwrap();
    let mixed: Vec<&[u8]> = stale[..2]
        .iter()
        .chain(&msgs[2..])
        .chain(&msgs[..1])
        .map(Vec::as_slice)
        .collect();
    let opened = open_stripe(&key, StripeDirection::Forward, 50, mixed).unwrap();
    assert_eq!(opened.payload, payload);
}

#[test]
fn small_and_empty_payloads_round_trip() {
    let params = CodeParams::new(4, 2).unwrap();
    let key = [1u8; 32];
    for len in [0usize, 1, 3, 4, 5, 4_000] {
        let payload = random_payload(len);
        let msgs = seal_stripe(&key, StripeDirection::Reply, 9, params, 4_000, &payload).unwrap();
        let opened = open_stripe(
            &key,
            StripeDirection::Reply,
            9,
            msgs[2..].iter().map(Vec::as_slice),
        )
        .unwrap();
        assert_eq!(opened.payload, payload, "len {len}");
    }
    assert_eq!(
        seal_stripe(
            &key,
            StripeDirection::Reply,
            9,
            params,
            10,
            &random_payload(41)
        ),
        Err(CodedError::PayloadTooLarge { have: 41, max: 40 })
    );
}

#[test]
fn gf_mul_acc_matches_reference_all_coeffs_and_ragged_lengths() {
    for &len in &[0usize, 1, 7, 31, 32, 33, 63, 64, 65, 129, 513] {
        let src: Vec<u8> = (0..len).map(|i| ((i * 73 + 19) & 0xff) as u8).collect();
        let base: Vec<u8> = (0..len).map(|i| ((i * 29 + 5) & 0xff) as u8).collect();
        for c in 0u8..=255 {
            let mut got = base.clone();
            gf_mul_acc(&mut got, &src, c);
            let mut want = base.clone();
            for (w, &s) in want.iter_mut().zip(&src) {
                *w ^= gf_mul(c, s);
            }
            assert_eq!(got, want, "gf_mul_acc mismatch len={len} c={c}");
        }
    }
}

#[test]
fn open_coded_reply_rejects_mismatched_slice_lengths() {
    let params = CodeParams::new(2, 1).unwrap();
    let circuits = net(params.n()).circuits;
    let conv = CodedMultiCircuitConveyor::new(circuits, params, CellClass::Small4KiB, [0x42u8; 32]).unwrap();
    let (_envs, states) = conv.build_surbs(TICK);
    let replies: Vec<Option<BackwardPacket>> = vec![None; params.n()];

    assert_eq!(
        conv.open_coded_reply(TICK, &states[..2], &replies),
        Err(CodedError::CircuitCountMismatch { have: 2, want: 3 })
    );
    assert_eq!(
        conv.open_coded_reply(TICK, &states, &replies[..2]),
        Err(CodedError::CircuitCountMismatch { have: 2, want: 3 })
    );
}

/// Exit relays must not be able to link the `n` relay-disjoint circuits of one stripe by a shared
/// clear-text `stripe_id` (or `(k, m)`) in the shard header.
#[test]
fn shard_headers_do_not_link_circuits_of_one_stripe() {
    let stripe_key = derive_stripe_key(&[0x5Eu8; 32]);
    let params = CodeParams::new(4, 2).unwrap();
    let payload = random_payload(3_000);
    let msgs = seal_stripe(&stripe_key, StripeDirection::Forward, TICK, params, 1024, &payload).unwrap();
    for i in 0..msgs.len() {
        for j in i + 1..msgs.len() {
            assert_ne!(msgs[i][..16], msgs[j][..16], "shards {i} and {j} share a visible stripe id");
        }
    }
    assert!(
        !msgs.iter().all(|m| m[16] == 4 && m[17] == 2),
        "(k, m) must not be readable on the wire"
    );
    let opened = open_stripe(&stripe_key, StripeDirection::Forward, TICK, msgs.iter().map(Vec::as_slice)).unwrap();
    assert_eq!(opened.payload, payload);
    let wrong = derive_stripe_key(&[0x5Fu8; 32]);
    assert!(open_stripe(&wrong, StripeDirection::Forward, TICK, msgs.iter().map(Vec::as_slice)).is_err());
}

/// Every coded stripe cell must be padded to the full fixed `CellClass` width with no plaintext
/// 5-byte cell length header, so colluding exit relays cannot infer payload length or link
/// the `n` relay-disjoint circuits of a stripe by matching shard sizes or headers.
#[test]
fn coded_exit_cells_are_fixed_class_width_and_hide_payload_length_from_exits() {
    let class = CellClass::Small4KiB;
    let params = CodeParams::new(4, 2).unwrap();
    let Net { relays, circuits } = net(params.n());
    let worker_key = [0x7Bu8; 32];
    let stripe_key = derive_stripe_key(&worker_key);
    let conv = CodedMultiCircuitConveyor::new(circuits, params, class, worker_key).unwrap();

    let short_payload = random_payload(17);
    let long_payload = random_payload(11_000);

    let pkts_short = conv.emit_tick(TICK, &short_payload).unwrap();
    let pkts_long = conv.emit_tick(TICK + 1, &long_payload).unwrap();

    let mut aead_rejects = 0;
    let unwrap_all = |pkts: Vec<ForwardPacket>, rej: &mut usize| -> Vec<Vec<u8>> {
        pkts.into_iter()
            .enumerate()
            .map(|(i, p)| route_forward(&relays[i], p, None, rej).unwrap())
            .collect()
    };
    let cells_short = unwrap_all(pkts_short, &mut aead_rejects);
    let cells_long = unwrap_all(pkts_long, &mut aead_rejects);
    assert_eq!(aead_rejects, 0);

    // Every exit cell has exact fixed `class.payload_bytes()` length, and none carries a shared
    // plaintext `[1, len_le4]` cell header across the `n` circuits of a stripe.
    for cells in [&cells_short, &cells_long] {
        assert!(cells.iter().all(|c| c.len() == class.payload_bytes()));
        let distinct_prefixes: BTreeSet<[u8; 5]> = cells
            .iter()
            .map(|c| c[..5].try_into().unwrap())
            .collect();
        assert!(
            distinct_prefixes.len() > 1,
            "exit cells of one stripe must not share a plaintext 5-byte cell framing prefix"
        );
    }

    assert_eq!(
        open_coded_cells(class, &stripe_key, TICK, &cells_short)
            .unwrap()
            .payload,
        short_payload
    );
    assert_eq!(
        open_coded_cells(class, &stripe_key, TICK + 1, &cells_long)
            .unwrap()
            .payload,
        long_payload
    );
}

#[test]
fn stripe_circuits_must_be_operator_bound_operator_disjoint_and_domain_diverse() {
    use dregg_id::node::{DirectoryEntry, EpochDirectory, OperatorId};
    let class = CellClass::Small4KiB;
    let params = CodeParams::new(1, 1).unwrap();
    let r = [RelayNode::new(11), RelayNode::new(12), RelayNode::new(13)];
    let s = [RelayNode::new(14), RelayNode::new(15), RelayNode::new(16)];
    let a = ClientCircuit::setup(&r, WORKER_ID, 1, T_START, T_END).unwrap();
    let b = ClientCircuit::setup(&s, WORKER_ID, 2, T_START, T_END).unwrap();

    // Distinct relay ids, but one operator runs a relay in each shard's circuit.
    let mut sybil = b.clone();
    sybil.relay_operators[1] = a.relay_operators[0];
    assert_eq!(
        CodedMultiCircuitConveyor::new(vec![a.clone(), sybil], params, class, [0x11; 32]).err(),
        Some(CodedError::NotOperatorDisjoint { circuit: 1 })
    );
    // A circuit with no operator binding proves nothing about who runs it.
    let mut unbound = b.clone();
    unbound.relay_operators[2] = OperatorId([0u8; 32]);
    assert_eq!(
        CodedMultiCircuitConveyor::new(vec![a.clone(), unbound], params, class, [0x11; 32]).err(),
        Some(CodedError::UnboundOperator { circuit: 1 })
    );

    let bind = |mut circuits: Vec<ClientCircuit>| {
        for c in &mut circuits {
            c.worker_key = [0x11; 32];
        }
        circuits
    };
    let entries = |relays: &[&RelayNode]| -> Vec<DirectoryEntry> {
        relays
            .iter()
            .map(|n| DirectoryEntry { descriptor: n.descriptor, bonded_dregg: 1_000, mlkem768_ek: None })
            .collect()
    };
    let all: Vec<&RelayNode> = r.iter().chain(s.iter()).collect();
    let full = EpochDirectory::new(0, entries(&all)).unwrap();
    assert!(CodedMultiCircuitConveyor::from_circuits_in_directory(
        bind(vec![a.clone(), b.clone()]),
        params,
        class,
        &full
    )
    .is_ok());
    // A stripe relay the directory does not list (or does not bond) is refused.
    let partial = EpochDirectory::new(0, entries(&all[..5])).unwrap();
    assert_eq!(
        CodedMultiCircuitConveyor::from_circuits_in_directory(bind(vec![a, b]), params, class, &partial).err(),
        Some(CodedError::DirectoryDiversity)
    );
}

fn route_compact_forward(
    relays: &[RelayNode; HOPS],
    mut pkt: CompactForwardPacket,
    fault: Option<(usize, Fault)>,
    aead_rejects: &mut usize,
) -> Option<Vec<u8>> {
    for (h, relay) in relays.iter().enumerate() {
        let mut seen = TickDedupSet::with_capacity(4);
        match relay.process_compact_forward_in_place(&mut pkt, &mut seen) {
            Ok(_) => {}
            Err(HornetError::ActiveTaggingRejected) => {
                *aead_rejects += 1;
                return None;
            }
            Err(e) => panic!("unexpected compact forward hop error {e:?}"),
        }
        match fault {
            Some((fh, Fault::Drop)) if fh == h => return None,
            Some((fh, f)) if fh == h => apply_fault(&mut pkt.payload, f),
            _ => {}
        }
    }
    Some(pkt.payload)
}

fn route_affine_backward(
    relays: &[RelayNode; HOPS],
    mut pkt: AffineBackwardPacket,
    fault: Option<(usize, Fault)>,
    midpath_rejects: &mut usize,
) -> Option<AffineBackwardPacket> {
    for h in (0..HOPS).rev() {
        let mut seen = TickDedupSet::with_capacity(4);
        match relays[h].process_affine_backward_in_place_dedup(&mut pkt, &mut seen) {
            Ok(_) => {}
            Err(HornetError::ActiveTaggingRejected) => {
                *midpath_rejects += 1;
                return None;
            }
            Err(_) => return None,
        }
        match fault {
            Some((fh, Fault::Drop)) if fh == h => return None,
            Some((fh, f)) if fh == h => apply_fault(&mut pkt.payload, f),
            _ => {}
        }
    }
    Some(pkt)
}

/// Live `37,120 B` `StreamReinsPIRe` query over `Small4KiB` shards with in-band affine-compiled
/// `POLYVAL` return SURBs (`180 B` 1-MAC / `276 B` 2-MAC):
/// - Stateless `3,896 B` SURBs require `306 > 255` data shards on `Small4KiB` (RS-impossible).
/// - 1-MAC affine SURBs (`180 B`, `21.6x` smaller) fit in **10 data + 3 parity = 13 `Small4KiB` shards**!
/// - 2-MAC affine SURBs (`276 B`, `14.1x` smaller, 128-bit integrity) fit in **11 data + 3 parity = 14 `Small4KiB` shards**!
/// - Zero `ML-KEM-768` operations on the entire 1-RTT data path (`0` vs `12` per circuit round trip).
#[test]
fn stream_reinspire_37120b_small4kib_affine_surb_rs_roundtrip() {
    let class = CellClass::Small4KiB;
    let query_len = 37_120usize;
    let m = 3usize;

    // Stateless SURBs on Small4KiB exceed the GF(2^8) 255-shard RS ceiling (306 data shards!).
    let stateless_k = CodedMultiCircuitConveyor::data_shards_for_with_surbs(class, query_len, m);
    assert_eq!(stateless_k, 306);
    assert!(CodeParams::new(stateless_k, m).is_err());

    for (mode, want_k, want_surb_bytes) in [
        (AffineSurbMode::SingleMac, 10usize, 180usize),
        (AffineSurbMode::DualMac, 11usize, 276usize),
    ] {
        assert_eq!(coded_affine_surb_entry_len(mode), want_surb_bytes);
        let k = CodedMultiCircuitConveyor::data_shards_for_with_affine_surbs(class, mode, query_len, m);
        assert_eq!(k, want_k, "mode={mode:?}");
        let params = CodeParams::new(k, m).unwrap();

        let worker_kp = generate_worker_keypair();
        let (cap, client_wk) = encapsulate_worker_session_key(&worker_kp.public, WORKER_ID).unwrap();
        let worker_wk = decapsulate_worker_session_key(&worker_kp, &cap, WORKER_ID).unwrap();
        let worker_stripe_key = derive_stripe_key(&worker_wk);

        let mut relays = Vec::with_capacity(params.n());
        let mut circuits = Vec::with_capacity(params.n());
        for c in 0..params.n() {
            let base = 500 + (mode as u32) * 100 + 3 * c as u32;
            let r = [
                RelayNode::new(base),
                RelayNode::new(base + 1),
                RelayNode::new(base + 2),
            ];
            circuits.push(
                ClientCircuit::setup_with_worker_key(
                    &r,
                    WORKER_ID,
                    120 + c as u32,
                    T_START,
                    T_END,
                    client_wk,
                )
                .unwrap(),
            );
            relays.push(r);
        }
        let conveyor = CodedMultiCircuitConveyor::from_circuits(circuits, params, class).unwrap();
        assert!(conveyor.max_payload_with_affine_surbs(mode) >= query_len);

        let query = random_payload(query_len);
        let fwd_tick = TICK + (mode as u64) * 10;
        let reply_tick = fwd_tick + 1;
        let (fwd_pkts, states) = conveyor
            .emit_tick_with_affine_surbs(mode, fwd_tick, reply_tick, &query)
            .unwrap();
        assert_eq!(fwd_pkts.len(), params.n());
        assert_eq!(states.len(), params.n());

        // Inject m = 3 forward faults across circuits {0, 1, 2}.
        let mut fwd_aead_rejects = 0;
        let mut exit_cells = Vec::new();
        for (i, pkt) in fwd_pkts.into_iter().enumerate() {
            let fault = match i {
                0 => Some((0, Fault::Drop)),
                1 => Some((1, Fault::Junk)),
                2 => Some((2, Fault::BitFlip)),
                _ => None,
            };
            if let Some(cell) = route_compact_forward(&relays[i], pkt, fault, &mut fwd_aead_rejects) {
                if fault.is_some() {
                    exit_cells.insert(0, cell);
                } else {
                    exit_cells.push(cell);
                }
            }
        }
        assert_eq!(fwd_aead_rejects, 1);

        // Direction domain separation: plain/stateless openers reject ForwardWithAffineSurbs cells.
        assert_eq!(
            open_coded_cells(class, &worker_stripe_key, fwd_tick, &exit_cells),
            Err(CodedError::InsufficientShards { have: 0, need: 1 })
        );
        assert_eq!(
            open_coded_cells_with_surbs(class, &worker_stripe_key, fwd_tick, &exit_cells),
            Err(CodedError::InsufficientShards { have: 0, need: 1 })
        );

        let opened_req =
            open_coded_cells_with_affine_surbs(class, &worker_stripe_key, fwd_tick, &exit_cells)
                .unwrap();
        assert_eq!(opened_req.payload, query);
        assert_eq!(opened_req.mode, mode);
        assert_eq!(opened_req.surbs.len(), params.n());
        assert_eq!(opened_req.reply_tick_id, reply_tick);
        assert_eq!(opened_req.params, params);
        assert_eq!(opened_req.authentic, params.k());
        assert_eq!(opened_req.rejected, 1);

        // Worker seals a 38,000 B reply using the in-band compact affine SURBs!
        let reply_payload = random_payload(38_000);
        let bwd_pkts = opened_req
            .seal_reply(class, &worker_stripe_key, &reply_payload)
            .unwrap();
        assert_eq!(bwd_pkts.len(), params.n());
        assert!(bwd_pkts.iter().all(|p| p.to_wire().len() == mode.header_len() + class.payload_bytes()));

        // Inject m = 3 different backward faults across circuits {3, 4, 5}.
        let mut bwd_midpath_rejects = 0;
        let arrived: Vec<Option<AffineBackwardPacket>> = bwd_pkts
            .into_iter()
            .enumerate()
            .map(|(i, pkt)| {
                let fault = match i {
                    3 => Some((2, Fault::Drop)),
                    4 => Some((1, Fault::Junk)),
                    5 => Some((0, Fault::BitFlip)),
                    _ => None,
                };
                route_affine_backward(&relays[i], pkt, fault, &mut bwd_midpath_rejects)
            })
            .collect();
        // Circuit 4 tampered at R_2 (hop 1) is caught mid-path by R_1 (hop 0)'s affine POLYVAL tag!
        assert_eq!(bwd_midpath_rejects, 1);

        let opened_reply = conveyor
            .open_coded_affine_reply(reply_tick, &states, &arrived)
            .unwrap();
        assert_eq!(opened_reply.payload, reply_payload);
        assert_eq!(opened_reply.authentic, params.k());

        // Every single relay across all n circuits executed 0 ML-KEM decapsulations!
        for r_triple in &relays {
            for r in r_triple {
                assert_eq!(r.fs_kem_decaps_ops(), 0);
            }
        }
    }
}
