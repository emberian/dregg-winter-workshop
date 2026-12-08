//! The passkey's binary half as one XOR-AND instance (`panzk_passkey::binary_half`), on the vectors.

use panzk_passkey::statement::{Assertion, Statement};
use panzk_passkey::binary_half::BinaryHalf;

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex")).collect()
}

fn arr32(s: &str) -> [u8; 32] {
    unhex(s).try_into().expect("32 bytes")
}

/// Every vector: its name, statement, assertion and the relation checks it fails.
fn vectors_with_failing() -> Vec<(String, Statement, Assertion, Vec<String>)> {
    let all: serde_json::Value = serde_json::from_str(include_str!("../vectors/assertions.json")).expect("json");
    let failing: Vec<Vec<String>> = all
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v["failing"].as_array().expect("a failing list").iter().map(|f| f.as_str().unwrap().to_string()).collect())
        .collect();
    vectors().into_iter().zip(failing).map(|((n, s, a), f)| (n, s, a, f)).collect()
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

/// Whether the binary half accepts `a` for `stmt`: a program exists for the statement's shape
/// (a statement whose challenge and origin give another prefix length has none, and is rejected),
/// the statement checks pass, and the honest assignment satisfies every row, fixed wire and
/// claim. The assignment must exist for an assertion of the program's shape: a builder failure is
/// a test failure, not a rejection.
fn accepts(stmt: &Statement, a: &Assertion) -> bool {
    let Ok(sys) = BinaryHalf::new(stmt) else { return false };
    let w = sys.witness(stmt, a).expect("an assignment for an assertion of the program's shape");
    sys.check_statement(stmt).is_ok() && sys.holds(stmt, &w)
}

/// The half accepts a vector exactly when every check it fails is the signature. The signature is
/// P-256's, which this half leaves to the prime-field proof and the MAC link, so a
/// tampered signature and a swapped key (the commitment is the other key's) pass here.
#[test]
fn the_binary_half_decides_every_check_but_the_signature() {
    let (mut seen, mut signature_only) = (0, 0);
    for (name, stmt, a, failing) in vectors_with_failing().into_iter().filter(|(_, s, _, _)| s.cdj_len == 132 || s.cdj_len == 241) {
        let want = failing.iter().all(|f| f == "signature");
        assert_eq!(accepts(&stmt, &a), want, "{name} (fails {failing:?})");
        seen += 1;
        signature_only += (want && !failing.is_empty()) as usize;
    }
    assert!(seen >= 17 && signature_only >= 2, "the vectors of emitted shapes ({seen}, {signature_only} failing only the signature)");
}

/// The P-256 forms name the key and digest bytes the honest run reads.
#[test]
fn the_shared_bits_are_the_key_and_digest() {
    let (_, stmt, a) = vectors().into_iter().find(|(n, _, _)| n == "valid").unwrap();
    let sys = BinaryHalf::new(&stmt).unwrap();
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

/// A vector that fails only the signature has an honest binary half and no P-256 witness, so the
/// default (`Standard128`) prover refuses it at the `Circle-P256` commitment.
#[test]
fn rejects_invalid_signatures_and_swapped_credentials() {
    use panzk_passkey::{PasskeyError, zk_passkey::ZkPasskeySystem};
    let mut checked = 0;
    for (name, stmt, assertion, failing) in vectors_with_failing() {
        if failing == ["signature"] {
            let system = ZkPasskeySystem::new(&stmt).unwrap();
            let result = system.prove_spine(&stmt, &assertion, [41; 32]);
            assert!(matches!(result, Err(PasskeyError::Witness(_))), "{name}");
            checked += 1;
        }
    }
    assert!(checked >= 2);
}

/// Every public statement field is baked into the binary half or checked against it: a system
/// built for one statement refuses a statement that differs in the challenge, the origin, the RP
/// ID or the `clientDataJSON` length.
#[test]
fn a_system_refuses_a_statement_it_was_not_built_for() {
    let (_, stmt, _) = vectors().into_iter().find(|(n, _, _)| n == "valid").unwrap();
    let sys = BinaryHalf::new(&stmt).unwrap();
    assert!(sys.check_statement(&stmt).is_ok());

    let mut challenge = stmt.clone();
    challenge.challenge[0] ^= 1;
    assert!(sys.check_statement(&challenge).is_err());

    let mut origin = stmt.clone();
    origin.origin.push_str("/x");
    assert!(sys.check_statement(&origin).is_err());

    let mut rp_id = stmt.clone();
    rp_id.rp_id.push(b'x');
    assert!(sys.check_statement(&rp_id).is_err());

    let mut len = stmt.clone();
    len.cdj_len += 1;
    assert!(sys.check_statement(&len).is_err());
}
