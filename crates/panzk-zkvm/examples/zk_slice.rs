//! Prove and verify the zero-knowledge slice, and print its size and time beside the plain
//! XOR-AND slice of the same payload.
//!
//!     cargo run --release -p panzk-zkvm --example zk_slice [K]
//!
//! `K` is the payload in words (4, 8 or 16; default 4).

use std::time::{Duration, Instant};

use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::sha256;
use dsig_spine::zk::ZkOpening;
use panzk_zkvm::{Backend, Message, Statement, System};

fn median(mut v: Vec<Duration>) -> Duration {
    v.sort();
    v[v.len() / 2]
}

fn main() {
    let k: usize = std::env::args().nth(1).map_or(4, |a| a.parse().expect("K is a number"));
    let payload: Vec<u8> = (0..8 * k).map(|i| (7 * i + 3) as u8).collect();
    let msg = Message::well_formed(&payload);
    let stmt = Statement { base: 4096, digest: sha256(&payload) };
    println!("payload: {} bytes; threads {}, clmul {:?}", payload.len(), dsig_field::par::threads(), dsig_binfield::clmul::backend());
    let runs = 5;

    let plain = System::embedded_with(k, Backend::XorAnd).expect("artifacts");
    let (mut prove, mut verify, mut size) = (Vec::new(), Vec::new(), 0);
    for i in 0..runs {
        let start = Instant::now();
        let p = plain.prove(&stmt, &msg, [i as u8; 32]).expect("prove");
        prove.push(start.elapsed());
        let start = Instant::now();
        plain.verify(&stmt, &p).expect("verify");
        verify.push(start.elapsed());
        size = p.byte_len().0;
    }
    println!("plain XOR-AND: table 2^{} bits, prove {:?}, verify {:?}, proof {size} B", plain.layout().bit_vars(), median(prove), median(verify));

    let zk = System::embedded_zk(k).expect("artifacts");
    for (label, profile) in [
        ("Everyday80 (default)", BinZkProfile::Everyday80),
        ("Standard128 (QROM-128)", BinZkProfile::Standard128),
    ] {
        let (mut prove, mut verify, mut table, mut parts) = (Vec::new(), Vec::new(), Vec::new(), (0, [0; 5]));
        for i in 0..runs {
            let start = Instant::now();
            let words = zk.zk_table(&stmt, &msg, &mut XofRng::from_seed([i as u8; 32])).expect("table");
            table.push(start.elapsed());
            let p = zk
                .zk_prove_table_with_profile(&stmt, &words, profile, &mut XofRng::from_seed([100 + i as u8; 32]))
                .expect("prove");
            prove.push(start.elapsed());
            let start = Instant::now();
            zk.zk_verify_with_profile(&stmt, profile, &p).expect("verify");
            verify.push(start.elapsed());
            if i == 0 {
                let encoded = p.opening.to_bytes();
                assert_eq!(encoded.len(), p.opening.byte_len());
                let decoded = ZkOpening::from_bytes(&encoded).expect("ZkOpening roundtrip");
                assert_eq!(decoded, p.opening);
                let other = match profile {
                    BinZkProfile::Everyday80 => BinZkProfile::Standard128,
                    BinZkProfile::Standard128 => BinZkProfile::Everyday80,
                };
                assert!(zk.zk_verify_with_profile(&stmt, other, &p).is_err(), "profile mismatch must reject");
            }
            parts = p.byte_len();
        }
        let (total, [opening, prog, sha, ram, wiring]) = parts;
        println!(
            "zero knowledge [{label}]: table 2^{} bits (data half), prove {:?} (table {:?} of it), verify {:?}, proof {total} B ({:.2} KiB) = opening {opening} + prog {prog} + sha {sha} + ram {ram} + wiring {wiring}",
            zk.layout().bit_vars(),
            median(prove),
            median(table),
            median(verify),
            total as f64 / 1024.0
        );
    }
    for s in zk.layout().segments() {
        println!("  segment {:<10} 2^{}", s.name, s.vars);
    }
}
