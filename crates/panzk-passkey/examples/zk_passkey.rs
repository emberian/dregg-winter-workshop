//! Prove and verify a WebAuthn passkey assertion in zero knowledge using native `Circle-P256`
//! paired with either the unified `GF(2^64)` Binary Spine (default) or `panzk-voleith`.
//!
//! ```text
//! RUSTFLAGS='-C target-cpu=native' cargo run --release -p panzk-passkey --example zk_passkey -- [VECTOR] [everyday80|standard128|vole_everyday80|vole_qrom_s|vole_faest_128s|all] [RUNS]
//! ```

use std::time::Instant;

use panzk_passkey::statement::{Assertion, Statement};
use panzk_passkey::zk_passkey::{
    PasskeyProfile, ZkPasskeyProof, ZkPasskeySystem, ZkSpinePasskeyProof,
};

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex"))
        .collect()
}

fn vector(name: &str) -> (Statement, Assertion) {
    let all: serde_json::Value =
        serde_json::from_str(include_str!("../vectors/assertions.json")).expect("json");
    let v = all
        .as_array()
        .unwrap()
        .iter()
        .find(|v| v["name"] == name)
        .unwrap_or_else(|| panic!("no vector {name}"));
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

fn bench_spine(
    name: &str,
    sys: &ZkPasskeySystem,
    stmt: &Statement,
    assertion: &Assertion,
    profile: PasskeyProfile,
    runs: usize,
) {
    for run in 0..runs {
        let mut seed = [0x42u8; 32];
        seed[0] = seed[0].wrapping_add(run as u8);
        let t_prove = Instant::now();
        let proof = sys
            .prove_spine_with_profile(stmt, assertion, profile, seed)
            .expect("zk passkey spine prove");
        let prove_ms = t_prove.elapsed().as_secs_f64() * 1e3;

        let t_verify = Instant::now();
        sys.verify_spine_with_profile(stmt, profile, &proof)
            .expect("zk passkey spine verify");
        let verify_ms = t_verify.elapsed().as_secs_f64() * 1e3;

        let sz = proof.size_breakdown();
        let wire = proof.to_bytes();
        assert_eq!(wire.len(), sz.total_bytes, "canonical wire matches size_breakdown");
        let decoded = ZkSpinePasskeyProof::from_bytes(&wire).expect("wire decode");
        sys.verify_spine_with_profile(stmt, profile, &decoded)
            .expect("decoded spine passkey verifies");
        println!(
            "zk_passkey backend=spine vector={name} profile={} run={}/{runs} threads={} prove={prove_ms:.1}ms verify={verify_ms:.1}ms bin={}B p256={}B mac={}B total={}B ({:.1} KiB)",
            profile.name(),
            run + 1,
            dsig_field::par::threads(),
            sz.bin_bytes,
            sz.p256_bytes,
            sz.mac_bytes,
            sz.total_bytes,
            sz.total_bytes as f64 / 1024.0
        );
    }
}

fn bench_vole(
    name: &str,
    sys: &ZkPasskeySystem,
    stmt: &Statement,
    assertion: &Assertion,
    params: &panzk_voleith::Params,
    runs: usize,
) {
    for run in 0..runs {
        let mut seed = [0x61u8; 32];
        seed[0] = seed[0].wrapping_add(run as u8);
        let t_prove = Instant::now();
        let proof = sys
            .prove(stmt, assertion, params, seed)
            .expect("zk passkey vole prove");
        let prove_ms = t_prove.elapsed().as_secs_f64() * 1e3;

        let t_verify = Instant::now();
        sys.verify(stmt, params, &proof).expect("zk passkey vole verify");
        let verify_ms = t_verify.elapsed().as_secs_f64() * 1e3;

        let sz = proof.size_breakdown(sys, stmt, params).expect("size");
        let wire = proof.to_bytes(sys, stmt, params).expect("encode");
        assert_eq!(wire.len(), sz.total_bytes);
        let decoded = ZkPasskeyProof::from_bytes(&wire, sys, stmt, params).expect("decode");
        sys.verify(stmt, params, &decoded).expect("decoded vole passkey verifies");
        println!(
            "zk_passkey backend=vole  vector={name} params={} run={}/{runs} threads={} prove={prove_ms:.1}ms verify={verify_ms:.1}ms vole={}B p256={}B mac={}B total={}B ({:.1} KiB)",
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

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let name = args.get(1).map_or("valid", String::as_str);
    let mode = args.get(2).map_or("all", String::as_str);
    let runs: usize = args.get(3).map_or(2, |s| s.parse().expect("positive run count"));
    let (stmt, assertion) = vector(name);
    let t_setup = Instant::now();
    let sys = ZkPasskeySystem::new(&stmt).expect("zk passkey system");
    println!("setup={:.2}ms", t_setup.elapsed().as_secs_f64() * 1e3);

    match mode {
        "everyday80" => bench_spine(name, &sys, &stmt, &assertion, PasskeyProfile::Everyday80, runs),
        "standard128" => bench_spine(name, &sys, &stmt, &assertion, PasskeyProfile::Standard128, runs),
        "vole_everyday80" => bench_vole(name, &sys, &stmt, &assertion, &panzk_voleith::Params::everyday_80(), runs),
        "vole_qrom_s" | "qrom_s" => bench_vole(name, &sys, &stmt, &assertion, &panzk_voleith::Params::qrom_s(), runs),
        "vole_faest_128s" | "faest_128s" => bench_vole(name, &sys, &stmt, &assertion, &panzk_voleith::Params::faest_128s(), runs),
        "all" => {
            bench_spine(name, &sys, &stmt, &assertion, PasskeyProfile::Everyday80, runs);
            bench_spine(name, &sys, &stmt, &assertion, PasskeyProfile::Standard128, runs);
            bench_vole(name, &sys, &stmt, &assertion, &panzk_voleith::Params::everyday_80(), runs);
            bench_vole(name, &sys, &stmt, &assertion, &panzk_voleith::Params::qrom_s(), runs);
        }
        other => panic!("unknown mode {other}"),
    }
}
