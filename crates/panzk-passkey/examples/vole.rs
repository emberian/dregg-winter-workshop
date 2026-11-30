//! Prove the passkey's binary half with VOLE-in-the-head, and measure it. Run on a build box with
//! `-C target-cpu=native`: `cargo run --release -p panzk-passkey --example vole -- [VECTOR]`.
//! Not a passkey proof: P-256 is not in it (see `panzk_passkey::vole`).

use std::time::Instant;

use panzk_passkey::statement::{Assertion, Statement};
use panzk_passkey::vole::VoleSystem;
use panzk_voleith::{Instance, Params, Shape, prove, verify};

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex")).collect()
}

fn main() {
    let name = std::env::args().nth(1).unwrap_or_else(|| "valid".into());
    let all: serde_json::Value = serde_json::from_str(include_str!("../vectors/assertions.json")).unwrap();
    let v = all.as_array().unwrap().iter().find(|v| v["name"] == name.as_str()).expect("a vector");
    let (st, a) = (&v["statement"], &v["assertion"]);
    let s = |x: &serde_json::Value| x.as_str().unwrap().to_string();
    let cdj = unhex(&s(&a["client_data_json"]));
    let stmt = Statement {
        base: 1 << 20,
        rp_id: s(&st["rp_id"]).into_bytes(),
        challenge: unhex(&s(&st["challenge"])),
        origin: s(&st["origin"]),
        stored_sign_count: st["stored_sign_count"].as_u64().unwrap() as u32,
        require_uv: st["require_uv"].as_bool().unwrap(),
        key_commitment: unhex(&s(&st["key_commitment"])).try_into().unwrap(),
        cdj_len: cdj.len(),
    };
    let asr = Assertion {
        auth_data: unhex(&s(&a["authenticator_data"])),
        client_data_json: cdj,
        cose_key: unhex(&s(&a["credential_public_key"])),
        blind: unhex(&s(&a["blind"])).try_into().unwrap(),
        sig_r: unhex(&s(&a["sig_r"])).try_into().unwrap(),
        sig_s: unhex(&s(&a["sig_s"])).try_into().unwrap(),
    };
    let t = Instant::now();
    let sys = VoleSystem::new(&stmt).unwrap();
    let (fixed, claims, shared) = sys.instance(&stmt);
    let w = sys.witness(&stmt, &asr).unwrap();
    assert!(sys.holds(&stmt, &w), "the honest assignment satisfies the instance");
    println!(
        "{name}: build {:?}; circuit {} wires ({} inputs, {} rows), {} fixed, {} claims, {} shared bits",
        t.elapsed(),
        sys.circuit().wires(),
        sys.circuit().inputs(),
        sys.circuit().rows().len(),
        fixed.len(),
        claims.len(),
        shared.len()
    );
    let inst = Instance { circuit: sys.circuit(), fixed, claims };
    for params in [Params::faest_128s(), Params::faest_128f(), Params::qrom_s(), Params::qrom_f()] {
        let shape = Shape::new(&inst, &params).unwrap();
        let t = Instant::now();
        let proof = prove(inst.clone(), &params, w.clone(), [9; 32]).unwrap();
        let pt = t.elapsed();
        let t = Instant::now();
        verify(&inst, &params, &proof).unwrap();
        println!(
            "{name} {}: committed {} constraints {} prove {pt:?} verify {:?} proof {} bytes",
            params.name,
            shape.ell,
            shape.constraints(&inst),
            t.elapsed(),
            proof.byte_len(&shape, &params)
        );
    }
}
