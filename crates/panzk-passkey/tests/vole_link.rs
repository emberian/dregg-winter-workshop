//! The binary half's side of the MAC link (`VoleSystem::prove_linked`, `panzk_passkey::mac`).

use panzk_passkey::mac::{REPS, all_macs, challenges, shared_bits};
use panzk_passkey::statement::{Assertion, Statement};
use panzk_passkey::vole::VoleSystem;
use panzk_voleith::{Instance, Params, link_challenge};

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex")).collect()
}

fn vector(name: &str) -> (Statement, Assertion) {
    let all: serde_json::Value = serde_json::from_str(include_str!("../vectors/assertions.json")).expect("json");
    let v = all.as_array().unwrap().iter().find(|v| v["name"] == name).expect("a vector");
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
        key_commitment: unhex(&s(&st["key_commitment"])).try_into().unwrap(),
        cdj_len: cdj.len(),
    };
    let a = Assertion {
        auth_data: unhex(&s(&a["authenticator_data"])),
        client_data_json: cdj,
        cose_key: unhex(&s(&a["credential_public_key"])),
        blind: unhex(&s(&a["blind"])).try_into().unwrap(),
        sig_r: unhex(&s(&a["sig_r"])).try_into().unwrap(),
        sig_s: unhex(&s(&a["sig_s"])).try_into().unwrap(),
    };
    (stmt, a)
}

/// `e = SHA-256(authData || SHA-256(clientDataJSON))`.
fn digest(a: &Assertion) -> [u8; 32] {
    let mut msg = a.auth_data.clone();
    msg.extend(dsig_realcrypto::sha256::sha256(&a.client_data_json));
    dsig_realcrypto::sha256::sha256(&msg)
}

#[test]
fn the_linked_proof_reveals_the_mac_of_its_own_key_and_digest() {
    let (stmt, a) = vector("valid");
    let (_, other) = vector("swapped_key");
    let sys = VoleSystem::new(&stmt).unwrap();
    let p = Params::faest_128f();
    let ext = b"the P-256 proof's commitment";
    let mask: [u128; REPS] = core::array::from_fn(|r| (0x1357_9bdf_0246_8ace_u128 << 32 | 0x89ab) * (r as u128 + 3));
    let (proof, m) = sys.prove_linked(&stmt, &a, &p, [6; 32], ext, mask).unwrap();
    assert_eq!(sys.verify_linked(&stmt, &p, &proof, ext, &m), Ok(()));

    // m is the MAC of this assertion's key and digest under the challenges the proof was made
    // under: what the P-256 proof, committing the same key and digest, must reproduce.
    let (fixed, claims, _) = sys.instance(&stmt);
    let inst = Instance { circuit: sys.circuit(), fixed, claims };
    let ch = link_challenge(&inst, &p, &proof, ext).unwrap();
    let ac = challenges(&ch[..]);
    let key = |a: &Assertion| -> ([u8; 32], [u8; 32]) { (a.cose_key[10..42].try_into().unwrap(), a.cose_key[45..77].try_into().unwrap()) };
    let (x, y) = key(&a);
    assert_eq!(m, all_macs(&ac, &shared_bits(&x, &y, &digest(&a)), &mask));

    // A P-256 proof of another key (or another digest) gives another m, which this proof refuses.
    let (x2, y2) = key(&other);
    let m_other_key = all_macs(&ac, &shared_bits(&x2, &y2, &digest(&a)), &mask);
    let mut e2 = digest(&a);
    e2[0] ^= 1;
    let m_other_digest = all_macs(&ac, &shared_bits(&x, &y, &e2), &mask);
    let mut wrongs = vec![m_other_key, m_other_digest];
    for r in 0..REPS {
        let mut one = m;
        one[r] ^= 1;
        wrongs.push(one);
    }
    for wrong in wrongs {
        assert_ne!(wrong, m);
        assert!(sys.verify_linked(&stmt, &p, &proof, ext, &wrong).is_err(), "MACs of other bits, or one MAC bit off, are rejected");
    }
    // The link is bound to the P-256 proof's commitment.
    assert!(sys.verify_linked(&stmt, &p, &proof, b"another commitment", &m).is_err());
}
