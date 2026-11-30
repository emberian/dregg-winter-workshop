//! The passkey's binary half as one XOR-AND instance (`panzk_passkey::vole`), on the vectors.

use panzk_passkey::statement::{Assertion, Statement};
use panzk_passkey::vole::VoleSystem;

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex")).collect()
}

fn arr32(s: &str) -> [u8; 32] {
    unhex(s).try_into().expect("32 bytes")
}

fn vectors() -> Vec<(String, Statement, Assertion)> {
    let all: serde_json::Value = serde_json::from_str(include_str!("../vectors/assertions.json")).expect("json");
    all.as_array()
        .unwrap()
        .iter()
        .map(|v| {
            let (st, a) = (&v["statement"], &v["assertion"]);
            let s = |x: &serde_json::Value| x.as_str().expect("string").to_string();
            let cdj = unhex(&s(&a["client_data_json"]));
            let stmt = Statement {
                base: 1 << 20,
                rp_id: s(&st["rp_id"]).into_bytes(),
                challenge: unhex(&s(&st["challenge"])),
                origin: s(&st["origin"]),
                stored_sign_count: st["stored_sign_count"].as_u64().unwrap() as u32,
                require_uv: st["require_uv"].as_bool().unwrap(),
                key_commitment: arr32(&s(&st["key_commitment"])),
                cdj_len: cdj.len(),
            };
            let assertion = Assertion {
                auth_data: unhex(&s(&a["authenticator_data"])),
                client_data_json: cdj,
                cose_key: unhex(&s(&a["credential_public_key"])),
                blind: arr32(&s(&a["blind"])),
                sig_r: arr32(&s(&a["sig_r"])),
                sig_s: arr32(&s(&a["sig_s"])),
            };
            (v["name"].as_str().unwrap().to_string(), stmt, assertion)
        })
        .collect()
}

/// Whether the binary half accepts `a` for `stmt`: the statement checks pass, an honest
/// assignment exists, and it satisfies every row, fixed wire and claim.
fn accepts(stmt: &Statement, a: &Assertion) -> bool {
    let Ok(sys) = VoleSystem::new(stmt) else { return false };
    sys.check_statement(stmt).is_ok() && sys.witness(stmt, a).is_ok_and(|w| sys.holds(stmt, &w))
}

#[test]
fn the_binary_half_decides_every_check_but_the_signature() {
    let mut seen = 0;
    for (name, stmt, a) in vectors().into_iter().filter(|(_, s, _)| s.cdj_len == 132) {
        // The signature is P-256's, which this half leaves to the prime-field proof and the MAC
        // link (not built): a tampered signature passes every check this half makes.
        let want = matches!(name.as_str(), "valid" | "valid_uv_required" | "tampered_signature");
        assert_eq!(accepts(&stmt, &a), want, "{name}");
        seen += 1;
    }
    assert!(seen >= 14, "the 132-byte vectors ({seen})");
}

#[test]
fn the_longer_shape_accepts_the_chrome_vector_and_rejects_its_forgeries() {
    for (name, stmt, a) in vectors().into_iter().filter(|(_, s, _)| s.cdj_len == 241) {
        assert_eq!(accepts(&stmt, &a), name == "valid_chrome_member", "{name}");
    }
}

/// The P-256 forms name the key and digest bytes the honest run reads.
#[test]
fn the_shared_bits_are_the_key_and_digest() {
    let (_, stmt, a) = vectors().into_iter().find(|(n, _, _)| n == "valid").unwrap();
    let sys = VoleSystem::new(&stmt).unwrap();
    let w = sys.witness(&stmt, &a).unwrap();
    let (_, _, shared) = sys.instance(&stmt);
    let number = |k: usize| -> Vec<u8> {
        let bits: Vec<bool> = shared[256 * k..256 * (k + 1)].iter().map(|l| l.eval(&w)).collect();
        (0..32).map(|i| (0..8).fold(0u8, |acc, j| acc | ((bits[8 * (31 - i) + j] as u8) << j))).collect()
    };
    assert_eq!(number(0), a.cose_key[10..42], "x");
    assert_eq!(number(1), a.cose_key[45..77], "y");
    let mut msg = a.auth_data.clone();
    msg.extend(dsig_realcrypto::sha256::sha256(&a.client_data_json));
    assert_eq!(number(2), dsig_realcrypto::sha256::sha256(&msg), "e = SHA-256(authData || SHA-256(clientDataJSON))");
}
