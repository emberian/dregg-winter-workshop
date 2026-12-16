//! Offline, ordinary (no hard fork suffix) bank policy. Caller pins the bank
//! and routes independently. Never obtain them from the proof archive.
use super::*;
use sha2::{Digest, Sha256};
use sha3::Keccak256;
use solana_pubkey::Pubkey;
fn k(parts: &[&[u8]]) -> [u8; 32] {
    Keccak256::digest(parts.concat()).into()
}
fn h(parts: &[&[u8]]) -> [u8; 32] {
    Sha256::digest(parts.concat()).into()
}
fn fixed(v: &Value) -> [u8; 32] {
    bytes(v).try_into().unwrap()
}

pub fn bank(v: &Value, child: &[u8]) -> [u8; 32] {
    let parent = h(&[&fixed(&v["parent_inner"]), &bytes(&v["parent_raw"])]);
    let inner = h(&[
        &parent,
        &v["signatures"].as_u64().unwrap().to_le_bytes(),
        &fixed(&v["last"]),
    ]);
    h(&[&inner, child])
}

pub(crate) fn record(v: &Value, p: &Value) -> Vec<u8> {
    let program = fixed(&p["program"]);
    let genesis = fixed(&p["genesis"]);
    assert_eq!(genesis, fixed(&v["genesis"]));
    let pda = |seeds: &[&[u8]]| {
        Pubkey::find_program_address(seeds, &Pubkey::new_from_array(program))
            .0
            .to_bytes()
    };
    let terms = bytes(&p["terms"]);
    assert_eq!(terms.len(), 376);
    let tier = u8::try_from(p["tier"].as_u64().unwrap()).unwrap();
    assert!(matches!(tier, 1 | 2));
    let pool = pda(&[b"JSP2SOL1", &genesis, &[tier]]);
    assert_eq!(
        &terms[32..64],
        k(&[b"DRGPOOL5/SCOPE/v1", &program, &genesis, &pool])
    );
    let id = k(&[b"DRGXC/TERMS/v1", &terms]);
    let key = pda(&[b"JSP2REV1", &id]);
    let mut r = [program, genesis, key].concat();
    assert_eq!(k(&[&r]), fixed(&p["pin"]));
    let row = v["changes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| fixed(&row["key"]) == key)
        .unwrap();
    let a = &row["new"];
    assert_eq!(fixed(&a["owner"]), program);
    assert_eq!(a["executable"], false);
    let data = bytes(&a["data"]);
    assert_eq!(data.len(), 101);
    assert_eq!(&data[..8], b"JSP2REV1");
    assert_eq!(&data[8..40], id);
    assert_ne!(&data[49..81], [0; 32]);
    let expiry = u64::from_be_bytes(terms[288..296].try_into().unwrap());
    let when = u64::from_be_bytes(data[41..49].try_into().unwrap());
    assert!(matches!(data[40], 1 | 2));
    assert_eq!(when <= expiry, data[40] == 1);
    assert_eq!(data[81..] != [0; 20], data[40] == 1);
    r.extend(data);
    r
}

pub fn accept(v: &Value, p: &Value, child: &[u8]) {
    println!("{}", answer(v, p, child));
}

// Buffer both answers before publishing any result of a joint check.
pub(crate) fn answer(v: &Value, p: &Value, child: &[u8]) -> Value {
    assert_eq!(bank(v, child), fixed(&p["bank"]));
    let mut leaves = vec![];
    let mut records = vec![];
    let mut seen = std::collections::HashSet::new();
    let routes = p["routes"].as_array().unwrap();
    for policy in routes {
        let r = record(v, policy);
        assert_eq!(policy["program"], routes[0]["program"]);
        assert!(seen.insert(r[64..96].to_vec()));
        leaves.push(k(&[b"JSP2REV1/ACCOUNT/v1", &r]));
        records.push(hex::encode(r));
    }
    assert!(!leaves.is_empty());
    while leaves.len() > 1 {
        if leaves.len() % 2 == 1 {
            leaves.push([0; 32]);
        }
        leaves = leaves
            .chunks_exact(2)
            .map(|x| k(&[b"DRGSPV02/EVM/NODE/v1", &x[0], &x[1]]))
            .collect();
    }
    serde_json::json!({"root":hex::encode(leaves[0]),"records":records})
}
