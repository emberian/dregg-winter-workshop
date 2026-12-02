//! Benchmark real 3-custodian `Ext5` (`304`-bit SPDZ MAC) actively-secure sealed Dark FBA
//! clearing latency, certificate size, and Farkas lock verification for `N = 16, 64, 256`:
//! `cargo run --release -p dsig-dark-coord --example bench_dark_fba_ext5 -- [N...]`

use dsig_dark_coord::dark_fba::{
    Order, clear_ext5_fba, ingest_sealed_order, setup_ext5_committee,
};
use dsig_field::rng::XofRng;
use std::time::Instant;

fn hex_encode(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn hex_decode_32(hex: &str) -> [u8; 32] {
    assert_eq!(hex.len(), 64, "expected 64-char hex batch address");
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("valid hex");
    }
    out
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().map(String::as_str) == Some("--emit") {
        let n: usize = args.get(1).expect("N").parse().expect("usize N");
        let batch_address = hex_decode_32(args.get(2).expect("batch_addr_hex"));
        let salt = [0x22u8; 32];
        let mut rng = XofRng::from_seed([0x5A; 32]);
        let mut custodians = setup_ext5_committee([2026, n as u64], &mut rng);
        for i in 0..n {
            let order = Order {
                buy: i % 2 == 0,
                tick: ((i * 29 + i / 64) % 64) as u8,
                quantity: (1 + (i * 17) % 31) as u16,
            };
            ingest_sealed_order(&mut custodians, order, &mut rng).expect("ingest");
        }
        let out = clear_ext5_fba(&custodians, batch_address, salt).expect("clear_ext5_fba");
        let cert = &out.cert;
        let offset: u32 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(37);
        println!("init_ix={}", hex_encode(&cert.encode_init_ix().expect("init_ix")));
        println!("book_bytes={}", hex_encode(&cert.encode_book_bytes().expect("book")));
        println!("fills_bytes={}", hex_encode(&cert.encode_fills_bytes()));
        println!("settle_staged_ix={}", hex_encode(&cert.encode_settle_ix_staged(offset)));
        println!("settle_inline_ix={}", hex_encode(&cert.encode_settle_ix_inline(offset)));
        println!(
            "settle_single_pkt_ix={}",
            hex_encode(&cert.encode_settle_ix_single_packet().expect("single_pkt"))
        );
        println!("expected_state={}", hex_encode(&cert.expected_settled_state()));
        println!(
            "meta price={} dual={} volume={} surplus={}",
            cert.price, cert.dual, cert.volume, cert.surplus
        );
        return;
    }

    let sizes: Vec<usize> = args.iter().filter_map(|s| s.parse().ok()).collect();
    let sizes = if sizes.is_empty() {
        vec![16, 64, 256]
    } else {
        sizes
    };

    let mut rng = XofRng::from_seed([0x5A; 32]);
    let batch_address = [0x11u8; 32];
    let salt = [0x22u8; 32];

    for n in sizes {
        let t_setup = Instant::now();
        let mut custodians = setup_ext5_committee([2026, n as u64], &mut rng);
        for i in 0..n {
            let order = Order {
                buy: i % 2 == 0,
                tick: ((i * 29 + 5) % 64) as u8,
                quantity: (1 + (i * 17) % 31) as u16,
            };
            ingest_sealed_order(&mut custodians, order, &mut rng).expect("ingest");
        }
        let ingest_ms = t_setup.elapsed().as_secs_f64() * 1000.0;

        let t_clear = Instant::now();
        let out = clear_ext5_fba(&custodians, batch_address, salt).expect("clear_ext5_fba");
        let clear_ms = t_clear.elapsed().as_secs_f64() * 1000.0;

        let t_verify = Instant::now();
        out.cert.verify().expect("cert verify");
        let verify_us = t_verify.elapsed().as_secs_f64() * 1_000_000.0;

        let t_farkas = Instant::now();
        assert!(out.cert.verify_farkas_unsat(), "Farkas UNSAT lock failed");
        let farkas_us = t_farkas.elapsed().as_secs_f64() * 1_000_000.0;

        let single_pkt_bytes = out
            .cert
            .encode_settle_ix_single_packet()
            .map(|v| v.len())
            .unwrap_or(0);

        println!(
            "N={n:3} ingest_ms={ingest_ms:.2} clear_ms={clear_ms:.2} verify_us={verify_us:.1} farkas_us={farkas_us:.1} \
             price={} dual={} volume={} surplus={} muls={} triples={} mac_opens={} \
             cert_bytes={} witness_book_bytes={} settle_staged_bytes={} settle_inline_bytes={} settle_single_pkt_bytes={}",
            out.cert.price,
            out.cert.dual,
            out.cert.volume,
            out.cert.surplus,
            out.stats.authenticated_muls,
            out.stats.triples_verified,
            out.stats.spdz_mac_openings,
            out.stats.cert_bytes,
            out.stats.witness_book_bytes,
            out.stats.settle_ix_staged_bytes,
            out.stats.settle_ix_inline_bytes,
            single_pkt_bytes,
        );
    }
}
