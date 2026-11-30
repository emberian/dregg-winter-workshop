//! Prove and verify the `valid` passkey vector and print the costs.
//!
//! ```text
//! RUSTFLAGS='-C target-cpu=native' cargo run --release -p panzk-passkey --example passkey [VECTOR] [RUNS] [fp|xorand] [13|a]
//! ```
//!
//! The third argument picks the SHA-256 backend (default `fp`).
//!
//! Prints the binary-field multiplication backend, the committed table size, the proof size by
//! part, and the median prover time by phase and verifier time over `RUNS` runs (default 3).

use panzk_passkey::artifacts;
use panzk_passkey::statement::{Assertion, Statement};

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex")).collect()
}

fn vector(name: &str) -> (Statement, Assertion) {
    let all: serde_json::Value = serde_json::from_str(include_str!("../vectors/assertions.json")).expect("json");
    let v = all.as_array().unwrap().iter().find(|v| v["name"] == name).unwrap_or_else(|| panic!("no vector {name}"));
    let (st, a) = (&v["statement"], &v["assertion"]);
    let s = |x: &serde_json::Value| x.as_str().expect("string").to_string();
    let a32 = |x: &serde_json::Value| -> [u8; 32] { unhex(&s(x)).try_into().expect("32 bytes") };
    let cdj = unhex(&s(&a["client_data_json"]));
    (
        Statement {
            base: 1 << 20,
            rp_id: s(&st["rp_id"]).into_bytes(),
            challenge: unhex(&s(&st["challenge"])),
            origin: s(&st["origin"]),
            stored_sign_count: st["stored_sign_count"].as_u64().unwrap() as u32,
            require_uv: st["require_uv"].as_bool().unwrap(),
            key_commitment: a32(&st["key_commitment"]),
            cdj_len: cdj.len(),
        },
        Assertion {
            auth_data: unhex(&s(&a["authenticator_data"])),
            client_data_json: cdj,
            cose_key: unhex(&s(&a["credential_public_key"])),
            blind: a32(&a["blind"]),
            sig_r: a32(&a["sig_r"]),
            sig_s: a32(&a["sig_s"]),
        },
    )
}

fn median(mut v: Vec<std::time::Duration>) -> std::time::Duration {
    v.sort();
    v[v.len() / 2]
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let name = args.get(1).map_or("valid", String::as_str);
    let runs: usize = args.get(2).map_or(3, |r| r.parse().expect("RUNS"));
    let backend = match args.get(3).map(String::as_str) {
        None | Some("fp") => panzk_passkey::sha::ShaBackend::Fp,
        Some("xorand") => panzk_passkey::sha::ShaBackend::XorAnd,
        Some(b) => panic!("unknown backend {b}"),
    };
    let (stmt, a) = vector(name);
    let p256 = match args.get(4).map(String::as_str) {
        None | Some("13") => panzk_passkey::ecdsa::Variant::Bits13,
        Some("a") => panzk_passkey::ecdsa::Variant::A,
        Some(v) => panic!("unknown P-256 variant {v} (13 or a)"),
    };
    let sys = artifacts::system_with_p256(&stmt, backend, p256).expect("an emitted program for this shape");
    println!("P-256 variant {p256:?}");
    println!("sha256 backend: {backend:?}");
    println!("vector {name}: clientDataJSON {} bytes, {} gates, table 2^{} bits", stmt.cdj_len, sys.gates(), sys.layout().bit_vars());
    println!("threads: {}, clmul: {:?}", dsig_field::par::threads(), dsig_binfield::clmul::backend());
    let mut times = Vec::new();
    let mut verify = Vec::new();
    let mut last = None;
    for i in 0..runs {
        let (proof, t) = sys.prove(&stmt, &a, [i as u8; 32]).expect("proves");
        let clock = std::time::Instant::now();
        sys.verify(&stmt, &proof).expect("verifies");
        verify.push(clock.elapsed());
        times.push(t);
        last = Some(proof);
    }
    let proof = last.expect("one run");
    let (total, parts) = proof.byte_len();
    println!("proof {total} bytes: opening {}, prog {}, sha {}, p256 {}, cdj {}, ram {}, wiring {}", parts[0], parts[1], parts[2], parts[3], parts[4], parts[5], parts[6]);
    let phase = |f: fn(&panzk_passkey::system::Timings) -> std::time::Duration| median(times.iter().map(f).collect());
    let total_time = median(times.iter().map(|t| t.witness + t.commit + t.prog + t.sha + t.p256 + t.cdj + t.ram + t.wiring + t.open).collect());
    println!(
        "prove {:?} (median of {runs}): witness {:?}, commit {:?}, prog {:?}, sha {:?}, p256 {:?}, cdj {:?}, ram {:?}, wiring {:?}, open {:?}",
        total_time,
        phase(|t| t.witness),
        phase(|t| t.commit),
        phase(|t| t.prog),
        phase(|t| t.sha),
        phase(|t| t.p256),
        phase(|t| t.cdj),
        phase(|t| t.ram),
        phase(|t| t.wiring),
        phase(|t| t.open)
    );
    println!("verify {:?} (median of {runs})", median(verify));
}
