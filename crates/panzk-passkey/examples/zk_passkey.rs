//! Prove and verify a WebAuthn passkey assertion in zero knowledge (`ZkPasskeySystem`: VOLEitH
//! binary half + `p256_ecdsa_a_linked` hiding WHIR + 3-repetition `GF(2^128)` interface-only MAC
//! link), printing exact byte breakdown and prove/verify timings.
//!
//! ```text
//! RUSTFLAGS='-C target-cpu=native' cargo run --release -p panzk-passkey --example zk_passkey -- [VECTOR] [qrom_s|qrom_f|faest_128s|faest_128f] [RUNS]
//! ```

use std::time::Instant;

use dsig_realcrypto::p256_ecdsa_circuit::EcdsaCircuit;
use dsig_realcrypto::p256_link::EcdsaLinkedCircuit;
use panzk_passkey::statement::{Assertion, Statement};
use panzk_passkey::zk_passkey::ZkPasskeySystem;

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

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let name = args.get(1).map_or("valid", String::as_str);
    let params = match args.get(2).map(String::as_str) {
        None | Some("qrom_s") => panzk_voleith::Params::qrom_s(),
        Some("qrom_f") => panzk_voleith::Params::qrom_f(),
        Some("faest_128s") => panzk_voleith::Params::faest_128s(),
        Some("faest_128f") => panzk_voleith::Params::faest_128f(),
        Some(other) => panic!("unknown params {other}"),
    };
    let runs: usize = args.get(3).map_or(1, |s| s.parse().expect("positive run count"));
    let (stmt, assertion) = vector(name);
    let t_setup = Instant::now();
    let sys = ZkPasskeySystem::new(&stmt).expect("zk passkey system");
    let _ = EcdsaLinkedCircuit::get();
    let _ = EcdsaCircuit::get_a_shared();
    let setup_s = t_setup.elapsed().as_secs_f64();

    for run in 0..runs {
        let mut seed = [0x42u8; 32];
        seed[0] = seed[0].wrapping_add(run as u8);
        let t_prove = Instant::now();
        let proof = sys.prove(&stmt, &assertion, &params, seed).expect("zk passkey prove");
        let prove_s = t_prove.elapsed().as_secs_f64();

        let t_verify = Instant::now();
        sys.verify(&stmt, &params, &proof).expect("zk passkey verify");
        let verify_ms = t_verify.elapsed().as_secs_f64() * 1e3;

        let sz = proof.size_breakdown(&sys, &stmt, &params).expect("size breakdown");
        println!(
            "zk_passkey vector={name} params={} run={}/{runs} threads={} setup={setup_s:.2}s prove={prove_s:.2}s verify={verify_ms:.1}ms vole={}B p256={}B mac={}B total={}B ({:.1} KiB)",
            params.name,
            run + 1,
            dsig_field::par::threads(),
            sz.vole_bytes,
            sz.p256_bytes,
            sz.mac_bytes,
            sz.total_bytes,
            sz.total_bytes as f64 / 1024.0
        );
    }
}
