// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a relay spends to forward: time and heap allocations per packet for each `hornet` hop,
//! and the throughput of a two-relay `blind_stream` over loopback TCP.
//!
//! Run: `cargo run --profile measure -p dregg-onion --example relay_forward_bench`

use std::alloc::{GlobalAlloc, Layout, System};
use std::io::{Read, Write};
use std::net::TcpListener;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use dregg_onion::blind_stream::{
    BlindEgressRelay, BlindIngressRelay, BlindRelayPolicy, BlindRoute, BlindStreamClient, BlindStreamConfig,
};
use dregg_onion::hornet::{
    generate_worker_keypair, AffineSurbMode, ClientCircuit, RelayNode, TickDedupSet, SURB_E2E_TAG_LEN,
};

struct Counting;

static ALLOCS: AtomicU64 = AtomicU64::new(0);

// SAFETY: every call is passed unchanged to the system allocator.
#[allow(unsafe_code)]
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Ordering::Relaxed);
        unsafe { System.alloc(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        unsafe { System.dealloc(p, l) }
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        ALLOCS.fetch_add(1, Ordering::Relaxed);
        unsafe { System.realloc(p, l, n) }
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

const PACKETS: usize = 2000;
const ROUNDS: usize = 5;

/// Best of [`ROUNDS`] rounds over fresh packets: microseconds and allocations per packet.
fn per_packet<P>(label: &str, mut packets: impl FnMut(u64) -> Vec<P>, mut hop: impl FnMut(&mut P)) {
    let (mut best, mut allocs) = (f64::MAX, 0.0);
    for round in 0..ROUNDS {
        let mut batch = packets(round as u64);
        let n = batch.len() as f64;
        let before = ALLOCS.load(Ordering::Relaxed);
        let t = Instant::now();
        for p in &mut batch {
            hop(p);
        }
        best = best.min(t.elapsed().as_secs_f64() * 1e6 / n);
        allocs = (ALLOCS.load(Ordering::Relaxed) - before) as f64 / n;
    }
    println!("{label:<44} {best:9.2} us/packet {allocs:7.2} allocs/packet");
}

fn main() {
    const CELL: usize = 4096;
    let relays = [RelayNode::new(1), RelayNode::new(2), RelayNode::new(3)];
    // One circuit a packet: a relay admits each circuit once per tick.
    let circuits: Vec<ClientCircuit> =
        (0..PACKETS).map(|c| ClientCircuit::setup(&relays, 9, c as u32, 0, 1 << 20).unwrap()).collect();
    let payload = vec![7u8; CELL];
    let mut seen = TickDedupSet::with_capacity(PACKETS);

    per_packet(
        "hornet forward hop (4 KiB)",
        |r| circuits.iter().map(|c| c.build_forward(1 + r, &payload).to_wire()).collect(),
        |p| {
            relays[0].process_forward_wire(p, &mut seen).unwrap();
        },
    );
    seen.reset_tick();
    per_packet(
        "hornet backward hop (4 KiB)",
        |r| {
            circuits
                .iter()
                .map(|c| {
                    let (env, _) = c.build_surb_envelope(20 + r, CELL);
                    env.seal_reply(20 + r, c.cohort_id, &payload[..CELL - SURB_E2E_TAG_LEN])
                })
                .collect()
        },
        |p| {
            relays[2].process_backward_in_place_dedup(p, &mut seen).unwrap();
        },
    );
    seen.reset_tick();
    per_packet(
        "compact forward hop (4 KiB)",
        |r| circuits.iter().map(|c| c.build_compact_forward(40 + r, &payload).to_wire()).collect(),
        |p| {
            relays[0].process_compact_forward_wire(p, &mut seen).unwrap();
        },
    );
    for (label, mode, base) in [
        ("affine backward hop, 1 MAC (4 KiB)", AffineSurbMode::SingleMac, 60),
        ("affine backward hop, 2 MACs (4 KiB)", AffineSurbMode::DualMac, 80),
    ] {
        seen.reset_tick();
        per_packet(
            label,
            |r| {
                circuits
                    .iter()
                    .map(|c| {
                        let (env, _) = c.build_affine_surb_envelope(mode, base + r, CELL);
                        env.try_seal_reply(base + r, CELL, &payload[..CELL - SURB_E2E_TAG_LEN]).unwrap()
                    })
                    .collect()
            },
            |p| {
                relays[2].process_affine_backward_in_place_dedup(p, &mut seen).unwrap();
            },
        );
    }
    for pad_to in [1024, 4096, 16 * 1024] {
        tunnel(pad_to);
    }
}

/// Bulk throughput each way through an ingress and an egress relay, and the round trip of one byte.
fn tunnel(pad_to: u32) {
    const BYTES: usize = 64 << 20;
    const PINGS: usize = 2000;
    let worker = TcpListener::bind("127.0.0.1:0").unwrap();
    let worker_addr = worker.local_addr().unwrap().to_string();
    let serve = thread::spawn(move || {
        let (mut conn, _) = worker.accept().unwrap();
        conn.set_nodelay(true).unwrap();
        let mut b = [0u8; 1];
        for _ in 0..PINGS {
            conn.read_exact(&mut b).unwrap();
            conn.write_all(&b).unwrap();
        }
        let mut buf = vec![0u8; 256 * 1024];
        let mut left = BYTES;
        while left > 0 {
            left -= conn.read(&mut buf).unwrap();
        }
        conn.write_all(&b).unwrap();
        for _ in 0..BYTES / buf.len() {
            conn.write_all(&buf).unwrap();
        }
    });

    let ingress_keys = generate_worker_keypair();
    let ingress_pk = ingress_keys.public.clone();
    let egress = BlindEgressRelay::new(generate_worker_keypair(), BlindRelayPolicy::only([worker_addr.clone()]))
        .with_ingress(ingress_pk.clone());
    let egress_pk = egress.public_key().clone();
    let egress = egress.spawn(TcpListener::bind("127.0.0.1:0").unwrap()).unwrap();
    let egress_addr = egress.local_addr().to_string();
    let ingress = BlindIngressRelay::new(ingress_keys, BlindRelayPolicy::only([egress_addr.clone()]))
        .spawn(TcpListener::bind("127.0.0.1:0").unwrap())
        .unwrap();
    let ingress_addr = ingress.local_addr().to_string();
    let route = BlindRoute {
        ingress_addr: &ingress_addr,
        ingress_pk: &ingress_pk,
        egress_addr: &egress_addr,
        egress_pk: &egress_pk,
        worker_addr: &worker_addr,
    };
    let cfg = BlindStreamConfig { pad_to, handshake_timeout: Duration::from_secs(10), ..Default::default() };
    let mut client = BlindStreamClient::connect(&route, &cfg).unwrap();

    let mut b = [1u8; 1];
    let t = Instant::now();
    for _ in 0..PINGS {
        client.write_all(&b).unwrap();
        client.read_exact(&mut b).unwrap();
    }
    let rtt = t.elapsed().as_secs_f64() * 1e6 / PINGS as f64;

    let data = vec![3u8; BYTES];
    let before = ALLOCS.load(Ordering::Relaxed);
    let t = Instant::now();
    client.send(&data).unwrap();
    client.read_exact(&mut b).unwrap();
    let up = BYTES as f64 / t.elapsed().as_secs_f64() / 1e6;
    let mut buf = vec![0u8; 256 * 1024];
    let mut left = BYTES;
    let t = Instant::now();
    while left > 0 {
        left -= client.read(&mut buf).unwrap();
    }
    let down = BYTES as f64 / t.elapsed().as_secs_f64() / 1e6;
    let frames = (2 * BYTES).div_ceil(pad_to as usize - 4) as f64;
    let allocs = (ALLOCS.load(Ordering::Relaxed) - before) as f64 / frames;
    println!(
        "blind stream, {pad_to:>5} B frames: up {up:7.0} MB/s, down {down:7.0} MB/s, round trip {rtt:6.1} us, \
         {allocs:.2} allocs/frame (client, relays and worker)"
    );
    drop(client);
    serve.join().unwrap();
}
