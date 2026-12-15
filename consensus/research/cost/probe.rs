//! Fixed-vector work and timing probe. No checkpoint admission, fork choice, or network input.
//! Uses the sibling Breadstuffs SSZ routines and a historical Fulu capture. See docs/notes/finality-cost.md.
#[allow(dead_code, clippy::doc_overindented_list_items)]
#[rustfmt::skip]
#[path = "../../../../breadstuffs/eth-lightclient/tests/fixtures/e2e_mainnet.rs"]
mod f;
#[rustfmt::skip]
#[path = "../../../../breadstuffs/eth-lightclient/src/ssz.rs"]
mod ssz;

use blst::min_pk::{AggregatePublicKey as Sum, PublicKey as Key, Signature};
use blst::BLST_ERROR::BLST_SUCCESS;
use f::*;
use ssz::*;
use std::{hint::black_box, time::Instant};

type Root = [u8; 32];
const DST: &[u8] = b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_";

fn bytes<const N: usize>(s: &str) -> [u8; N] {
    let mut out = [0; N];
    hex::decode_to_slice(s, &mut out).unwrap();
    out
}
fn nodes(s: &[&str]) -> Vec<Root> {
    s.iter().map(|x| bytes(x)).collect()
}

// Branch for field 12 of the captured 17-field payload header. The 5th
// sibling covers leaves 16..32, with the last 15 leaves fixed to zero.
fn block_branch() -> Vec<Root> {
    let left = merkleize(vec![
        bytes(EX_PARENT_HASH),
        htr_bytes20(&bytes(EX_FEE_RECIPIENT)),
        bytes(EX_STATE_ROOT),
        bytes(EX_RECEIPTS_ROOT),
        htr_logs_bloom(&bytes(EX_LOGS_BLOOM)),
        bytes(EX_PREV_RANDAO),
        htr_u64(EX_BLOCK_NUMBER),
        htr_u64(EX_GAS_LIMIT),
    ]);
    let middle = merkleize(vec![
        htr_u64(EX_GAS_USED),
        htr_u64(EX_TIMESTAMP),
        htr_bytelist_le32(&hex::decode(EX_EXTRA_DATA).unwrap()),
        bytes(EX_BASE_FEE_LE32),
    ]);
    let mut end = vec![[0; 32]; 16];
    end[0] = htr_u64(EX_EXCESS_BLOB_GAS);
    let mut branch = vec![
        bytes(EX_TRANSACTIONS_ROOT),
        hash_pair(&bytes(EX_WITHDRAWALS_ROOT), &htr_u64(EX_BLOB_GAS_USED)),
        middle,
        left,
        merkleize(end),
    ];
    branch.extend(nodes(EXECUTION_BRANCH));
    branch
}

fn aggregate_by_absence(all: Sum, keys: &[Key], bits: &[u8; 64]) -> Key {
    assert_eq!(keys.len(), 512);
    let missing: Vec<_> = keys
        .iter()
        .enumerate()
        .filter_map(|(i, key)| (bits[i / 8] >> (i % 8) & 1 == 0).then_some(key))
        .collect();
    assert!(missing.len() <= 170);
    let mut result = all;
    if !missing.is_empty() {
        // All inputs were already subgroup-validated at committee installation.
        result.sub_aggregate(&Sum::aggregate(&missing, false).unwrap());
    }
    result.to_public_key()
}

fn measure<R>(name: &str, mut op: impl FnMut() -> R) {
    black_box(op());
    let mut us = [0.0; 31];
    for elapsed in &mut us {
        let start = Instant::now();
        let result = black_box(op());
        *elapsed = start.elapsed().as_secs_f64() * 1e6;
        drop(result);
    }
    us.sort_by(f64::total_cmp);
    println!("{name:38} median {:9.1} us", us[15]);
}

fn main() {
    let raw: Vec<[u8; 48]> = COMMITTEE_PUBKEYS.iter().map(|s| bytes(s)).collect();
    let claimed = bytes(COMMITTEE_AGGREGATE_PUBKEY);
    let committee_path = nodes(COMMITTEE_BRANCH);
    let origin = bytes(PREV_ATTESTED_STATE_ROOT);
    assert_eq!((raw.len(), committee_path.len()), (512, 6));
    let bind = || {
        let root = hash_pair(
            &merkleize(raw.iter().map(htr_bytes48).collect()),
            &htr_bytes48(&claimed),
        );
        assert!(is_valid_merkle_branch(&root, &committee_path, 23, &origin));
        root
    };
    let install = || {
        let keys: Vec<_> = raw.iter().map(|k| Key::key_validate(k).unwrap()).collect();
        let all = Sum::aggregate(&keys.iter().collect::<Vec<_>>(), false).unwrap();
        assert_eq!(all.to_public_key().to_bytes(), claimed);
        (keys, all)
    };
    let bits: [u8; 64] = bytes(SYNC_COMMITTEE_BITS);
    let n: u32 = bits.iter().map(|x| x.count_ones()).sum();
    assert_eq!(n, 397);
    let sig: [u8; 96] = bytes(SYNC_COMMITTEE_SIGNATURE);
    let block: Root = bytes(EX_BLOCK_HASH);
    let state = bytes(ATTESTED_STATE_ROOT);
    let body = bytes(FIN_BODY_ROOT);
    let fin_branch = nodes(FINALITY_BRANCH);
    let branch = block_branch();
    // Generalized index (25 << 5) | 12 = 812, subtree index 300.
    let block_in_body = |h: &Root| is_valid_merkle_branch(h, &branch, 300, &body);
    assert_eq!((branch.len(), fin_branch.len()), (9, 7));
    let mut bad_block = block;
    bad_block[0] ^= 1;
    assert!(!block_in_body(&bad_block));
    let att_parent = bytes(ATTESTED_PARENT_ROOT);
    let att_body = bytes(ATTESTED_BODY_ROOT);
    let fin_parent = bytes(FIN_PARENT_ROOT);
    let fin_state = bytes(FIN_STATE_ROOT);
    let genesis = bytes(GENESIS_VALIDATORS_ROOT);
    let paths = || {
        assert!(block_in_body(&block));
        let fin = merkleize(vec![
            htr_u64(FIN_SLOT),
            htr_u64(FIN_PROPOSER),
            fin_parent,
            fin_state,
            body,
        ]);
        assert!(is_valid_merkle_branch(&fin, &fin_branch, 41, &state));
        let att = merkleize(vec![
            htr_u64(ATTESTED_SLOT),
            htr_u64(ATTESTED_PROPOSER),
            att_parent,
            state,
            att_body,
        ]);
        let mut version = [0; 32];
        version[..4].copy_from_slice(&FORK_VERSION);
        let mut domain = [0; 32];
        domain[0] = 7;
        domain[4..].copy_from_slice(&hash_pair(&version, &genesis)[..28]);
        hash_pair(&att, &domain)
    };
    let verify = |pk: &Key, message: &Root| {
        Signature::from_bytes(&sig)
            .unwrap()
            .verify(true, message, DST, &[], pk, true)
            == BLST_SUCCESS
    };
    let direct = || {
        let pks: Vec<_> = raw
            .iter()
            .enumerate()
            .filter(|(i, _)| bits[i / 8] >> (i % 8) & 1 == 1)
            .map(|(_, k)| Key::from_bytes(k).unwrap())
            .collect();
        Sum::aggregate(&pks.iter().collect::<Vec<_>>(), true)
            .unwrap()
            .to_public_key()
    };
    let root = bind();
    let (keys, all) = install();
    let by_absence = || aggregate_by_absence(all, &keys, &bits);
    let pk = by_absence();
    assert_eq!(
        aggregate_by_absence(all, &keys, &[0xff; 64]),
        all.to_public_key()
    );
    assert_eq!(pk, direct());
    let message = paths();
    assert!(verify(&pk, &message));
    let mut bad_bits = bits;
    bad_bits[0] ^= 1;
    assert!(!verify(
        &aggregate_by_absence(all, &keys, &bad_bits),
        &message
    ));
    let mut bad_message = message;
    bad_message[0] ^= 1;
    assert!(!verify(&pk, &bad_message));
    println!(
        "execution {EX_BLOCK_NUMBER}, {n} participants, {} absences",
        512 - n
    );
    println!(
        "committee {}, signing root {}",
        hex::encode(root),
        hex::encode(message)
    );
    measure("committee HTR and branch", bind);
    measure("validate 512 keys, sum, match", install);
    measure("decode, check and sum 397", direct);
    measure("select absent, sum, subtract", by_absence);
    measure("compact SSZ paths and signing root", paths);
    measure("signature verify incl. subgroup checks", || {
        assert!(verify(&pk, &message))
    });
    measure("paths + direct + verify", || {
        assert!(verify(&direct(), &paths()))
    });
    measure("paths + by absence + verify", || {
        assert!(verify(&by_absence(), &paths()))
    });
}
