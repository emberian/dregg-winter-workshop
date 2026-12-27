// SPDX-License-Identifier: AGPL-3.0-or-later
//! Measured RSS, peak heap allocation, wire-byte, and latency benchmark & regression gate for
//! `PublicPart` (`16 x 512 KiB` opened envelopes + `FlowPaid` + `FlowCurveOrder` items),
//! 5-seat cloning, commitment hashing (`digest`, `inputs`, `locked`), `again::Script::follows`
//! replay stripping, `WalRecord::LedgerStep` V2 packed encode/decode, `peer_frame::Receiver::is_sent`
//! 5-seat broadcast, and zero-allocation streaming `AnchorRoster::roster_or_qax_root`.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use dsig_solana_wire::bridge_vault::{HEADER_BYTES, Header};
use panzk_zkvm::solana_squared::flow_keeper::{FlowClear, GRAINS};
use panzk_zkvm::solana_squared::shielded_amm::{FlowPaid, Proven};
use solana_squared_node::again::Script;
use solana_squared_node::anchor::AnchorRoster;
use solana_squared_node::book::{PublicItem, PublicPart};
use solana_squared_node::net::Receiver;
use solana_squared_node::wal::WalRecord;
use solana_squared_node::wire::{
    BinWriter, BodyWire, MempoolAction, PayloadBytes, PeerId, Sequencing, ShieldedRecordWire,
    WireMsg,
};

struct CountingAlloc;

static LIVE_BYTES: AtomicUsize = AtomicUsize::new(0);
static PEAK_BYTES: AtomicUsize = AtomicUsize::new(0);
static TOTAL_ALLOC_BYTES: AtomicUsize = AtomicUsize::new(0);
static ALLOC_COUNT: AtomicUsize = AtomicUsize::new(0);

#[global_allocator]
static GLOBAL: CountingAlloc = CountingAlloc;

#[inline]
fn record_grow(delta: usize, total: usize) {
    let live = LIVE_BYTES.fetch_add(delta, Ordering::Relaxed) + delta;
    PEAK_BYTES.fetch_max(live, Ordering::Relaxed);
    TOTAL_ALLOC_BYTES.fetch_add(total, Ordering::Relaxed);
    ALLOC_COUNT.fetch_add(1, Ordering::Relaxed);
}

unsafe impl GlobalAlloc for CountingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let ptr = unsafe { System.alloc(layout) };
        if !ptr.is_null() {
            record_grow(layout.size(), layout.size());
        }
        ptr
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let ptr = unsafe { System.alloc_zeroed(layout) };
        if !ptr.is_null() {
            record_grow(layout.size(), layout.size());
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE_BYTES.fetch_sub(layout.size(), Ordering::Relaxed);
        unsafe { System.dealloc(ptr, layout) };
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let out = unsafe { System.realloc(ptr, layout, new_size) };
        if !out.is_null() {
            if new_size >= layout.size() {
                record_grow(new_size - layout.size(), new_size);
            } else {
                LIVE_BYTES.fetch_sub(layout.size() - new_size, Ordering::Relaxed);
                TOTAL_ALLOC_BYTES.fetch_add(new_size, Ordering::Relaxed);
                ALLOC_COUNT.fetch_add(1, Ordering::Relaxed);
            }
        }
        out
    }
}

fn proc_rss_kib() -> (Option<u64>, Option<u64>) {
    let Ok(status) = std::fs::read_to_string("/proc/self/status") else {
        return (None, None);
    };
    let parse = |prefix: &str| {
        status
            .lines()
            .find_map(|l| l.strip_prefix(prefix))
            .and_then(|rest| rest.split_whitespace().next())
            .and_then(|n| n.parse::<u64>().ok())
    };
    (parse("VmRSS:"), parse("VmHWM:"))
}

fn format_kib(kib: Option<u64>) -> String {
    kib.map_or_else(|| "unavailable".to_string(), |v| v.to_string())
}

struct PhaseStats {
    elapsed_us: u128,
    peak_delta: usize,
    live_delta: isize,
    total_alloc: usize,
    alloc_count: usize,
    rss_kib: Option<u64>,
    hwm_kib: Option<u64>,
}

fn measure<R>(label: &str, f: impl FnOnce() -> R) -> (R, PhaseStats) {
    let live_before = LIVE_BYTES.load(Ordering::SeqCst);
    PEAK_BYTES.store(live_before, Ordering::SeqCst);
    TOTAL_ALLOC_BYTES.store(0, Ordering::SeqCst);
    ALLOC_COUNT.store(0, Ordering::SeqCst);

    let start = Instant::now();
    let result = f();
    let elapsed_us = start.elapsed().as_micros();

    let peak_after = PEAK_BYTES.load(Ordering::SeqCst);
    let live_after = LIVE_BYTES.load(Ordering::SeqCst);
    let total_alloc = TOTAL_ALLOC_BYTES.load(Ordering::SeqCst);
    let alloc_count = ALLOC_COUNT.load(Ordering::SeqCst);
    let (rss_kib, hwm_kib) = proc_rss_kib();

    #[cfg(target_os = "linux")]
    {
        assert!(
            rss_kib.is_some_and(|v| v > 0),
            "{label}: expected positive Linux VmRSS from /proc/self/status, got {rss_kib:?}"
        );
        assert!(
            hwm_kib.is_some_and(|v| v > 0),
            "{label}: expected positive Linux VmHWM from /proc/self/status, got {hwm_kib:?}"
        );
    }

    let stats = PhaseStats {
        elapsed_us,
        peak_delta: peak_after.saturating_sub(live_before),
        live_delta: live_after as isize - live_before as isize,
        total_alloc,
        alloc_count,
        rss_kib,
        hwm_kib,
    };
    eprintln!(
        "BENCH|{label}|time_us={}|peak_delta_bytes={}|live_delta_bytes={}|total_alloc_bytes={}|allocs={}|vm_rss_kib={}|vm_hwm_kib={}",
        stats.elapsed_us,
        stats.peak_delta,
        stats.live_delta,
        stats.total_alloc,
        stats.alloc_count,
        format_kib(stats.rss_kib),
        format_kib(stats.hwm_kib),
    );
    (result, stats)
}

fn deterministic_bytes(seed: u8, len: usize) -> Vec<u8> {
    (0..len)
        .map(|i| seed.wrapping_mul(31).wrapping_add((i as u8).wrapping_mul(17)) ^ ((i >> 8) as u8))
        .collect()
}

fn build_fixture_json() -> (Vec<u8>, Vec<u8>) {
    let mut slab_proof = deterministic_bytes(0x5a, 512 << 10);
    slab_proof[..4].copy_from_slice(b"SLAB");
    let flow_paid = FlowPaid {
        clear: FlowClear {
            tick: 60,
            price: 1_000,
            size: 16,
            k_buy: GRAINS,
            k_sell: GRAINS,
        },
        pool_paid: Some(42_000),
        notes: (0..16u8)
            .map(|i| [[i.wrapping_add(1); 32], [i.wrapping_add(17); 32]])
            .collect(),
        amounts: (0..16u8)
            .map(|i| [[i.wrapping_add(33); 24], [i.wrapping_add(49); 24]])
            .collect(),
        runs: vec![([100, 0], Proven::OnL1(slab_proof), 0)],
        waiting_crossed: [0, 0],
        waiting_escrows: vec![],
    };
    let flow_paid_bytes = flow_paid.to_bytes();
    assert!(
        FlowPaid::from_bytes(&flow_paid_bytes).is_some(),
        "synthetic FlowPaid must round-trip cleanly through FlowPaid::from_bytes"
    );

    let items: Vec<PublicItem> = (0..4u64)
        .map(|j| {
            PublicItem::from(MempoolAction::FlowCurveOrder {
                venue_id_hex: hex::encode([0x22u8; 32]),
                until: 100 + j,
                spend_wire_hex: hex::encode(deterministic_bytes(0x70 + j as u8, 256 << 10)),
                flow_ciphertext_wire_hex: hex::encode(deterministic_bytes(0x80 + j as u8, 128)),
                flow_admit_hex: Some(hex::encode(deterministic_bytes(0x90 + j as u8, 256 << 10))),
                payout: ShieldedRecordWire {
                    commitment_hex: hex::encode([0x33u8; 32]),
                    leaf_index: j,
                    ciphertext_hex: hex::encode([0x44u8; 64]),
                    body_hex: hex::encode([0x55u8; 64]),
                    sealed_hex: None,
                },
                change: None,
                keeper_cap_hex: None,
                admission_hex: None,
                crowd: Default::default(),
            })
        })
        .collect();

    let opened_ggm_hex: Vec<String> = (0..16u8)
        .map(|i| hex::encode(deterministic_bytes(0xa0 + i, 512 << 10)))
        .collect();
    let flow_shares_hex: Vec<String> = (0..5u8)
        .map(|i| hex::encode(deterministic_bytes(0x40 + i, 4 << 10)))
        .collect();

    let deposits: Vec<String> = (0..2u8)
        .map(|i| hex::encode(deterministic_bytes(0x10 + i, 128)))
        .collect();
    let keys: Vec<String> = (0..5u8)
        .map(|i| hex::encode(deterministic_bytes(0x20 + i, 128)))
        .collect();
    let seats: Vec<String> = vec![hex::encode(deterministic_bytes(0x30, 96))];
    let slabs: Vec<String> = (0..5u8)
        .map(|i| hex::encode(deterministic_bytes(0x35 + i, 256)))
        .collect();
    let step_keys: Vec<String> = (0..5u8)
        .map(|i| hex::encode(deterministic_bytes(0x3b + i, 128)))
        .collect();
    let tables: Vec<(u64, String)> = vec![(1, hex::encode(deterministic_bytes(0x3f, 256)))];

    let json_val = serde_json::json!({
        "slot": 42,
        "inbox": 7,
        "deposits": deposits,
        "items": items,
        "prices": [10, 20, 30],
        "keys": keys,
        "seats": seats,
        "slabs": slabs,
        "step_keys": step_keys,
        "tables": tables,
        "flow_items": [0, 1, 2, 3],
        "open_tickets": (0..16u64).collect::<Vec<_>>(),
        "flow_shares_hex": flow_shares_hex,
        "flow_paid_hex": hex::encode(&flow_paid_bytes),
        "opened_ggm_hex": opened_ggm_hex,
    });
    let fixture = serde_json::to_vec(&json_val).expect("fixture JSON");
    (fixture, flow_paid_bytes)
}

#[test]
fn wire_rss_and_allocation_benchmark() {
    // Commitment pins for the fixture (EXPECTED_DIGEST reflects the 8-byte OnL1 run fee field in FlowPaid;
    // EXPECTED_LOCKED and EXPECTED_ROSTER_ROOT match the pre-HexBytes 32c6dc04e baseline bit-for-bit; EXPECTED_MADE is of the
    // script's tail without the draw of the block before, which 01a046ab29 took out of `again::Script`).
    const EXPECTED_DIGEST: &str = "cc3be8e0ce06e30b63f83a002de621904a458c56e155c53711ce9ff607f35ee7712b7c8a861759a4d67fd33c793ecb24df4e";
    const EXPECTED_LOCKED: &str = "9a8e9a87da0bd5035a215768fe6c686c3f9c492d22ab6eed6a1293d6fe497458c0f41ae099f5e4dc12aec5fbaba57dc276ee";
    const EXPECTED_MADE: &str = "2a372734c9fd8fb2c6b779aef4bfae7aa2d542ffd5bb4a2435fd9269cbaf391074049b3da4152275dc343f35f68a3c9ebdf4";
    const EXPECTED_ROSTER_ROOT: &str = "1c2441362e3097b9f0d0857cb134f83d07f0da90278bd6cbfd3f242482228b2f";

    let (fixture_json, flow_paid_bytes) = build_fixture_json();
    eprintln!(
        "BENCH|fixture|json_bytes={}|flow_paid_raw_bytes={}|opened_ggm_raw_bytes={}",
        fixture_json.len(),
        flow_paid_bytes.len(),
        16 * (512 << 10)
    );

    let (part, _) = measure("public_part_initial_parse", || {
        PublicPart::from_bytes(&fixture_json).expect("parse fixture PublicPart")
    });

    // Phase 1: Clone PublicPart across 5 committee seats simultaneously.
    // All 11 binary fields share Arc<[u8]>, so only the 4 FlowCurveOrder items clone.
    let (seats, clone_stats) = measure("public_part_5_seat_clone", || {
        let mut v = Vec::with_capacity(5);
        for _ in 0..5 {
            v.push(part.clone());
        }
        v
    });
    assert_eq!(seats.len(), 5);
    // Pre-HexBytes baseline peaked at 110,389,060 B; Arc<[u8]> drops opened_ggm/flow_paid/etc. (>89 MiB saved).
    assert!(
        clone_stats.peak_delta < 25 << 20,
        "5-seat PublicPart clone regressed: {} bytes",
        clone_stats.peak_delta
    );
    drop(seats);

    // Phase 1b: Clone the same fixture with `items` emptied across 5 seats.
    // Tightly gates every shared HexBytes field (deposits/keys/seats/slabs/step_keys/tables/flow_shares_hex/flow_paid_hex/opened_ggm_hex).
    let no_items = PublicPart { items: vec![], ..part.clone() };
    let (no_items_seats, no_items_stats) = measure("public_part_no_items_5_seat_clone", || {
        let mut v = Vec::with_capacity(5);
        for _ in 0..5 {
            v.push(no_items.clone());
        }
        v
    });
    assert_eq!(no_items_seats.len(), 5);
    assert!(
        no_items_stats.peak_delta < 64 << 10,
        "5-seat no-items PublicPart clone regressed: {} bytes",
        no_items_stats.peak_delta
    );
    drop(no_items_seats);
    drop(no_items);

    // Phase 2: PublicPart::to_bytes + PublicPart::from_bytes round-trip.
    let (encoded, _) = measure("public_part_to_bytes", || part.to_bytes());
    let (decoded, _) = measure("public_part_from_bytes", || {
        PublicPart::from_bytes(&encoded).expect("round-trip PublicPart")
    });
    assert_eq!(decoded.slot, part.slot);
    assert_eq!(decoded.opened_ggm_hex.len(), 16);
    assert!(decoded.flow_paid_hex.is_some());
    drop(decoded);

    // Phase 3: Commitment hashing (digest, inputs, locked) + exact hash stability pins.
    let (digest, _) = measure("public_part_digest", || PublicPart::digest(&encoded));
    let (inputs_bytes, _) = measure("public_part_inputs", || part.inputs());
    let (locked, _) = measure("public_part_locked", || {
        PublicPart::locked(&encoded).expect("locked digest")
    });
    assert_eq!(locked, PublicPart::digest(&inputs_bytes));
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(&encoded).expect("encoded JSON"),
        serde_json::from_slice::<serde_json::Value>(&fixture_json).expect("fixture JSON"),
        "HexBytes JSON encoding must match plain String hex JSON"
    );
    eprintln!(
        "BENCH|hashes|encoded_bytes={}|inputs_bytes={}|digest={}|locked={}",
        encoded.len(),
        inputs_bytes.len(),
        hex::encode(digest),
        hex::encode(locked)
    );
    assert_eq!(hex::encode(digest), EXPECTED_DIGEST, "PublicPart::digest must stay bit-exact");
    assert_eq!(hex::encode(locked), EXPECTED_LOCKED, "PublicPart::locked must stay bit-exact");

    // Phase 4: again::Script encode/decode & streaming replay stripping (`follows`).
    let script = Script {
        public: encoded.clone(),
        opened: vec![],
        checks: vec![true; 16],
        epoch_openings: vec![],
    };
    let (script_bytes, _) = measure("again_script_to_bytes", || script.to_bytes());
    let (script_rt, _) = measure("again_script_from_bytes", || {
        Script::from_bytes(&script_bytes).expect("round-trip Script")
    });
    let header_raw = [0x11u8; HEADER_BYTES];
    let header = Header::from_bytes(&header_raw);
    let before = [0x22u8; 50];
    let flow = [0x33u8; 50];
    let (made, follows_stats) = measure("again_script_follows_strip", || {
        script_rt.follows(&before, &header, Some(&flow))
    });
    assert_eq!(hex::encode(made), EXPECTED_MADE, "Script::follows digest must stay bit-exact");
    // Pre-streaming baseline peaked at 97,643,280 B (154.3 MB total alloc).
    assert!(
        follows_stats.peak_delta < 25 << 20,
        "Script::follows replay strip regressed: {} bytes",
        follows_stats.peak_delta
    );
    eprintln!(
        "BENCH|replay|script_bytes={}|made={}",
        script_bytes.len(),
        hex::encode(made)
    );

    // Phase 5: WAL LedgerStep V2 packed encode/decode.
    let wal_rec = WalRecord::LedgerStep {
        seq: 42,
        header_bytes: header_raw,
        script: script_bytes,
        beside: vec![0x44u8; 4096],
    };
    let (wal_bytes, _) = measure("wal_ledger_step_to_bytes", || wal_rec.to_bytes());
    let (wal_rt, _) = measure("wal_ledger_step_from_bytes", || {
        WalRecord::from_bytes(&wal_bytes).expect("round-trip WalRecord::LedgerStep")
    });
    assert!(matches!(wal_rt, WalRecord::LedgerStep { seq: 42, .. }));
    // Pre-packed baseline was 22,079,626 B; packed hex shrinks to ~11.1 MiB.
    assert!(
        wal_bytes.len() < 14 << 20,
        "packed WalRecord::LedgerStep regressed: {} bytes",
        wal_bytes.len()
    );
    eprintln!("BENCH|wal|ledger_step_bytes={}", wal_bytes.len());
    drop(wal_rt);
    drop(wal_bytes);

    // Phase 6: Peer wire framing V2 (`peer_frame::Receiver::is_sent`) across 5 seats.
    let payload: PayloadBytes = encoded.clone().into();
    let body = BodyWire {
        batch_wire_hex: "ab".into(),
        availability_wire_hex: vec![4u8; 1024].into(),
        public_hex: payload.clone(),
        shows: Default::default(),
    };
    let sequencing = Arc::new(Sequencing {
        batch_wire_hex: "08".into(),
        lock_cert_hex: "09".into(),
        public_hex: payload.clone(),
        ticket_keys: vec![],
        releases: vec![],
        slot_part_hex: None,
        seal: None,
        tickets_hex: vec![],
        after_hex: "0a".into(),
    });
    let mut script_wire = BinWriter::new();
    script_wire.bytes(&encoded);
    script_wire.u32(0);
    let msgs = [
        WireMsg::ProposeBlock {
            number: 42,
            round: 0,
            block_hex: "01".into(),
            body: Some(body),
            polka_hex: None,
            proof: None,
        },
        WireMsg::CertifySettledBatch {
            at_instance_hex: "01".into(),
            at_epoch: 2,
            at_seq: 42,
            at_inbox_chain_hex: "04".into(),
            inbox: 7,
            pre_state_hex: "06".into(),
            settled_wire_hex: vec![7u8; 4096].into(),
            sequencing,
        },
        WireMsg::PublishDaStrip {
            seq: 42,
            header_bytes_hex: "01".into(),
            cert_wire_hex: "02".into(),
            data_hex: vec![3u8; 2048].into(),
            availability_wire_hex: vec![4u8; 1024].into(),
            operator_sig_hex: "05".into(),
            after_hex: "06".into(),
            after_cert_hex: "07".into(),
            records: Default::default(),
            script_hex: Some(script_wire.finish().into()),
            shown: None,
        },
    ];
    let from = PeerId::Producer(0);
    let (peer_bytes, _) = measure("peer_frame_5_seats_3_msgs", || {
        let mut total_wire = 0usize;
        for _seat in 0..5 {
            let mut rx = Receiver::default();
            for msg in &msgs {
                total_wire += rx.is_sent(from, msg).expect("framed peer msg");
            }
        }
        total_wire
    });
    // Pre-V2 baseline sent 378,588,315 B across 5 seats; V2 packed hex cuts this nearly in half.
    assert!(
        peer_bytes < 250 << 20,
        "V2 peer_frame 5-seat wire bytes regressed: {peer_bytes} bytes"
    );
    eprintln!("BENCH|peer_frame|total_wire_bytes_5_seats={peer_bytes}");

    // Phase 7: Streaming AnchorRoster::roster_or_qax_root (128 seats x 1000 iterations, zero alloc).
    let roster = AnchorRoster::from_ed25519_stakes(
        (0..128u16).map(|i| ([i as u8; 32], 1_000 + u64::from(i))),
    );
    let (roster_root, anchor_stats) = measure("anchor_roster_128_x1000", || {
        let mut root = [0u8; 32];
        for _ in 0..1_000 {
            root = roster.roster_or_qax_root();
        }
        root
    });
    assert_eq!(hex::encode(roster_root), EXPECTED_ROSTER_ROOT, "AnchorRoster root must stay bit-exact");
    assert_eq!(anchor_stats.total_alloc, 0, "streaming AnchorRoster::roster_or_qax_root must allocate 0 bytes");
    eprintln!("BENCH|anchor|roster_root={}", hex::encode(roster_root));

    // Phase 8: Zero-copy Arc<[u8]> clone & lock parity for flow_clearing_hex and flow_board.
    let clearing_raw = deterministic_bytes(0xc1, 256 << 10);
    let board_raw: Vec<Vec<u8>> = (0..4u8)
        .map(|i| deterministic_bytes(0xd0 + i, 128 << 10))
        .collect();
    let dark_json = serde_json::to_vec(&serde_json::json!({
        "slot": 43,
        "inbox": 8,
        "deposits": [],
        "items": [],
        "prices": [10, 20, 30],
        "flow_clearing_hex": hex::encode(&clearing_raw),
        "flow_board": board_raw.iter().map(hex::encode).collect::<Vec<_>>(),
    }))
    .expect("dark fixture JSON");
    let dark_part = PublicPart::from_bytes(&dark_json).expect("parse dark PublicPart");
    let dark_encoded = dark_part.to_bytes();
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(&dark_encoded).expect("dark encoded JSON"),
        serde_json::from_slice::<serde_json::Value>(&dark_json).expect("dark fixture JSON"),
    );
    let dark_inputs = dark_part.inputs();
    let dark_inputs_part = PublicPart::from_bytes(&dark_inputs).expect("parse dark inputs");
    assert!(dark_inputs_part.flow_clearing_hex.is_none());
    assert_eq!(dark_inputs_part.flow_board.len(), 4);
    assert_eq!(
        PublicPart::locked(&dark_encoded).expect("dark locked digest"),
        PublicPart::digest(&dark_inputs)
    );
    let (dark_seats, dark_clone_stats) = measure("public_part_clearing_board_5_seat_clone", || {
        let mut v = Vec::with_capacity(5);
        for _ in 0..5 {
            v.push(dark_part.clone());
        }
        v
    });
    assert_eq!(dark_seats.len(), 5);
    assert!(
        dark_clone_stats.peak_delta < 16 << 10,
        "5-seat flow_clearing_hex + flow_board clone regressed: {} bytes",
        dark_clone_stats.peak_delta
    );
    drop(dark_seats);
}
