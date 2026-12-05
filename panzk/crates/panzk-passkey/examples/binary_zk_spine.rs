//! The passkey's binary half on the hiding spine: the same XOR-AND instance `examples/vole.rs`
//! proves by VOLE-in-the-head, proved by `XorAndZkCo` and `WiringZk` on `dsig-spine`'s hiding
//! table, so the two zero-knowledge backends are compared on identical rows.
//!
//! The spine has no claims, so each claim `L(w) = b` becomes a linear row `o = 1 · L` whose
//! output `o` the wiring fixes to `b`, and each fixed wire is a wiring constant.
//!
//! `cargo run --release -p panzk-passkey --example binary_zk_spine -- [VECTOR]` on a build box with
//! `-C target-cpu=native`. Not a passkey proof: P-256 is not in it (see `panzk_passkey::vole`).

use std::time::Instant;

use dsig_binfield::BinTranscript;
use dsig_field::rng::XofRng;
use dsig_spine::Layout;
use dsig_spine::wiring::{Wiring, WiringZk};
use dsig_spine::zk::{ZkCoProver, ZkSpineProver, ZkSpineVerifier};
use panzk_passkey::statement::{Assertion, Statement};
use panzk_passkey::vole::VoleSystem;
use panzk_xorand::zk::XorAndZkCo;
use panzk_xorand::{Circuit, Lin};

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex")).collect()
}

fn render(l: &Lin) -> String {
    let mut s = String::from(if l.c { "1" } else { "0" });
    for w in &l.ws {
        s.push(' ');
        s.push_str(&w.to_string());
    }
    s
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
    let sys = VoleSystem::new(&stmt).unwrap();
    let (fixed, claims, _) = sys.instance(&stmt);
    let w = sys.witness(&stmt, &asr).unwrap();
    assert!(sys.holds(&stmt, &w), "the honest assignment satisfies the instance");

    // The merged circuit, then one linear row per claim.
    let c = sys.circuit();
    let mut text = format!("xorand inputs {} rows {} outputs 0\n", c.inputs(), c.rows().len() + claims.len());
    for r in c.rows() {
        text.push_str(&format!("{} | {} | {} | {}\n", r.out, render(&r.a), render(&r.b), render(&r.c)));
    }
    for (k, (l, _)) in claims.iter().enumerate() {
        text.push_str(&format!("{} | 1 | {} | 0\n", c.wires() + k, render(l)));
    }
    let c2 = Circuit::parse(text.trim_end()).unwrap();
    let w2 = c2.eval(&w[..c.inputs()]);
    assert!(claims.iter().enumerate().all(|(k, (_, b))| w2[c.wires() + k] == *b), "every claim row holds its value");

    let layout = Layout::new(&[("bin", XorAndZkCo::segment_vars(&c2))]).unwrap();
    let co = XorAndZkCo::new(&layout, "bin", &c2).unwrap();
    let mut wiring = Wiring::default();
    for &(i, b) in &fixed {
        wiring.fix(co.position(&layout, i as usize), b);
    }
    for (k, (_, b)) in claims.iter().enumerate() {
        wiring.fix(co.position(&layout, c.wires() + k), *b);
    }
    let wz = WiringZk(&wiring);
    let shapes = vec![co.mask_degrees(&layout), ZkCoProver::mask_degrees(&wz, &layout)];
    println!(
        "{name}: circuit {} wires ({} claim rows), segment 2^{} bits, {} wiring constants",
        c2.wires(),
        claims.len(),
        XorAndZkCo::segment_vars(&c2),
        fixed.len() + claims.len()
    );
    let statement = b"panzk-passkey/binary-half/zk-spine";
    let t = Instant::now();
    let mut rng = XofRng::from_seed([3; 32]);
    let mut words = vec![0u64; layout.words()];
    co.fill(&layout, &w2, &mut words, &mut rng);
    let mut tr = BinTranscript::new(b"panzk-passkey/binary-half/zk-spine/v1");
    let mut p = ZkSpineProver::commit(layout.clone(), &words, &shapes, statement, &mut rng, &mut tr).unwrap();
    let cp = p.run(&co, &mut rng, &mut tr).unwrap();
    let wp = p.run(&wz, &mut rng, &mut tr).unwrap();
    let opening = p.open(&mut tr).unwrap();
    let pt = t.elapsed();
    let t = Instant::now();
    let mut tr = BinTranscript::new(b"panzk-passkey/binary-half/zk-spine/v1");
    let mut v = ZkSpineVerifier::new(layout.clone(), &shapes, &opening, statement, &mut tr).unwrap();
    v.run(&co, &cp, &mut tr).unwrap();
    v.run(&wz, &wp, &mut tr).unwrap();
    v.finish(&opening, &mut tr).unwrap();
    println!(
        "{name} hiding spine: prove {pt:?} verify {:?} proof {} bytes (opening {}, rows {}, wiring {})",
        t.elapsed(),
        opening.byte_len() + cp.byte_len() + wp.byte_len(),
        opening.byte_len(),
        cp.byte_len(),
        wp.byte_len()
    );
}
