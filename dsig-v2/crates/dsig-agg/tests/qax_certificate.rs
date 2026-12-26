//! qAx certificates: one proof that the included voters' votes verify, with Votor's threshold
//! checked on the public roster. The parameters are `ax192` over Keccak-256 at a height-3 tree
//! (two slots of four keys, kinds 2 and 3 zero-bit), so every vote is a full Ax-shaped vote.

use dsig_agg::qax::{CertError, CertStatement, Hash, KeyPair, Kinds, Params, Roster, ax192, collect, prove_certificate, verify_certificate};
use dsig_binfield::{BinTarget, Destination};

const PARAMS: Params = Params { height: 3, epoch_slots: 2, keys_per_slot: 4, ..ax192(Hash::Keccak256) };
const KINDS: Kinds = Kinds { zero_bit: 0b1100 };
const SLOT: u64 = 1;
const TARGET: BinTarget = BinTarget::Qrom128;
const DEST: Destination = Destination::Offchain;

fn key_pair(i: u8) -> KeyPair {
    KeyPair { params: PARAMS, kinds: KINDS, sk: vec![i; PARAMS.n], seed: vec![i ^ 0x80; PARAMS.n] }
}

/// `voters` key pairs with whole trees, and their roster with `stakes`.
fn roster(stakes: &[u64]) -> (Vec<KeyPair>, Vec<Vec<Vec<Vec<u8>>>>, Roster) {
    let kps: Vec<KeyPair> = (0..stakes.len() as u8).map(key_pair).collect();
    let (keys, trees): (Vec<_>, Vec<_>) = kps.iter().map(KeyPair::key_and_tree).unzip();
    (kps, trees, Roster { keys, stakes: stakes.to_vec() })
}

fn vote(kp: &KeyPair, tree: &[Vec<Vec<u8>>], kind: u8, payload: &[u8]) -> Vec<u8> {
    let path = KeyPair::path_of(tree, PARAMS.leaf_of(SLOT, u64::from(kind)));
    kp.sign_with_path(&tree[PARAMS.height][0], &path, kind, SLOT, payload, 1 << 24).expect("a counter")
}

const BLOCK: [u8; 32] = [0x5a; 32];

#[test]
fn scaled_thresholds_compare_the_full_stake_product() {
    let n = u64::MAX - 1;
    for (left, right, passes) in [(n - 1, n + 1, false), (n, n, true), (n + 1, n - 1, true)] {
        let roster = Roster { keys: vec![vec![1], vec![2], vec![3]], stakes: vec![left, n, right] };
        for scale in [1, u64::MAX / 3] {
            let stmt = CertStatement {
                params: PARAMS, kinds: KINDS, slot: SLOT, kind: 0, payload: BLOCK.to_vec(),
                bits: vec![true, true, false], roster: roster.commitment(), num: 2 * scale, den: 3 * scale,
            };
            let (signed, total) = roster.tally(&stmt.bits);
            assert_eq!(stmt.check(&roster), if passes { Ok(()) } else { Err(CertError::Threshold { signed, total }) });
        }
    }
}

#[test]
fn statement_packs_bits_directly_in_the_canonical_wire_size() {
    for len in [0usize, 1, 7, 8, 9, 65_536] {
        let stmt = CertStatement {
            params: PARAMS, kinds: KINDS, slot: SLOT, kind: 0, payload: BLOCK.to_vec(),
            bits: (0..len).map(|i| i % 3 == 0).collect(), roster: [42; 32], num: 3, den: 5,
        };
        let wire = stmt.to_bytes();
        assert_eq!(wire.len(), 118 + BLOCK.len() + len.div_ceil(8));
        assert_eq!(wire.capacity(), wire.len());
        assert_eq!(CertStatement::from_bytes(&wire), Some(stmt));
    }
}

/// Every voter's notarisation, and every voter's zero-bit vote: each certificate proves and
/// verifies; the notarisation proof does not verify another block hash, another bitmap or a
/// changed hint.
#[test]
fn certificates_of_every_voter_verify() {
    let (kps, trees, roster) = roster(&[40, 30, 20, 10, 5, 5]);
    let votes: Vec<(usize, Vec<u8>)> = kps.iter().zip(&trees).enumerate().map(|(i, (kp, t))| (i, vote(kp, t, 0, &BLOCK))).collect();
    let (stmt, sigs) = collect(PARAMS, KINDS, &roster, SLOT, 0, &BLOCK, &votes, 4, 5).unwrap();
    assert_eq!(stmt.bits, vec![true; 6]);
    let proof = prove_certificate(&stmt, &roster, &sigs, TARGET, DEST).unwrap();
    verify_certificate(&stmt, &roster, &proof, TARGET, DEST).unwrap();
    assert_eq!(proof.hints.len(), 6);
    assert_eq!(proof.to_bytes().len(), proof.bytes().total() + 28 + proof.hints.len());

    let other = CertStatement { payload: vec![0x5b; 32], ..stmt.clone() };
    assert!(matches!(verify_certificate(&other, &roster, &proof, TARGET, DEST), Err(CertError::Proof(_))));
    let fewer = CertStatement { bits: vec![true, true, true, true, true, false], ..stmt.clone() };
    assert!(verify_certificate(&fewer, &roster, &proof, TARGET, DEST).is_err());
    let mut changed = proof.clone();
    changed.hints.swap(0, 1);
    assert!(verify_certificate(&stmt, &roster, &changed, TARGET, DEST).is_err());

    let skips: Vec<(usize, Vec<u8>)> = kps.iter().zip(&trees).enumerate().map(|(i, (kp, t))| (i, vote(kp, t, 3, &[]))).collect();
    let (stmt, sigs) = collect(PARAMS, KINDS, &roster, SLOT, 3, &[], &skips, 3, 5).unwrap();
    let proof = prove_certificate(&stmt, &roster, &sigs, TARGET, DEST).unwrap();
    assert!(proof.hints.iter().all(Option::is_none));
    assert_eq!(proof.to_bytes().len(), proof.bytes().total() + 28 + proof.hints.len());
    verify_certificate(&stmt, &roster, &proof, TARGET, DEST).unwrap();
}

/// TurboSHAKE256 votes certify over the 12-round permutation, and their proof does not verify
/// as a Keccak-256 statement.
#[test]
fn turboshake_votes_certify() {
    let params = Params { hash: Hash::TurboShake256, ..PARAMS };
    let kps: Vec<KeyPair> = (0..3u8).map(|i| KeyPair { params, ..key_pair(i) }).collect();
    let (keys, trees): (Vec<_>, Vec<_>) = kps.iter().map(KeyPair::key_and_tree).unzip();
    let roster = Roster { keys, stakes: vec![5, 3, 2] };
    let votes: Vec<(usize, Vec<u8>)> = kps
        .iter()
        .zip(&trees)
        .enumerate()
        .map(|(i, (kp, t))| {
            let path = KeyPair::path_of(t, params.leaf_of(SLOT, 0));
            (i, kp.sign_with_path(&t[params.height][0], &path, 0, SLOT, &BLOCK, 1 << 24).expect("a counter"))
        })
        .collect();
    let (stmt, sigs) = collect(params, KINDS, &roster, SLOT, 0, &BLOCK, &votes, 4, 5).unwrap();
    let proof = prove_certificate(&stmt, &roster, &sigs, TARGET, DEST).unwrap();
    verify_certificate(&stmt, &roster, &proof, TARGET, DEST).unwrap();
    let as_keccak = CertStatement { params: PARAMS, ..stmt.clone() };
    assert!(verify_certificate(&as_keccak, &roster, &proof, TARGET, DEST).is_err());
}

/// Two of ten voters send nothing and two send a vote with one changed byte: the aggregator
/// includes exactly the six valid votes, whose 60 of 100 stake meets `3 / 5` exactly, and the
/// certificate verifies; a statement that includes an invalid vote cannot be proved.
#[test]
fn absent_and_invalid_votes_are_left_out() {
    let stakes = [16, 14, 12, 11, 10, 9, 8, 8, 7, 5];
    let (kps, trees, roster) = roster(&stakes);
    let (absent, invalid) = ([1usize, 6], [3usize, 8]);
    let votes: Vec<(usize, Vec<u8>)> = (0..10)
        .filter(|i| !absent.contains(i))
        .map(|i| {
            let mut sig = vote(&kps[i], &trees[i], 0, &BLOCK);
            if invalid.contains(&i) {
                sig[40] ^= 1;
            }
            (i, sig)
        })
        .collect();
    let (stmt, sigs) = collect(PARAMS, KINDS, &roster, SLOT, 0, &BLOCK, &votes, 3, 5).unwrap();
    let want: Vec<bool> = (0..10).map(|i| !absent.contains(&i) && !invalid.contains(&i)).collect();
    assert_eq!(stmt.bits, want);
    assert_eq!(roster.tally(&stmt.bits), (60, 100));
    let proof = prove_certificate(&stmt, &roster, &sigs, TARGET, DEST).unwrap();
    verify_certificate(&stmt, &roster, &proof, TARGET, DEST).unwrap();

    // The same voters at the fast threshold: 60% is short of 80%.
    assert!(matches!(collect(PARAMS, KINDS, &roster, SLOT, 0, &BLOCK, &votes, 4, 5), Err(CertError::Threshold { signed: 60, total: 100 })));

    // Including voter 3's changed vote.
    let mut bits = stmt.bits.clone();
    bits[3] = true;
    let with_invalid = CertStatement { bits, ..stmt.clone() };
    let mut sigs3 = sigs.clone();
    sigs3.insert(2, votes.iter().find(|v| v.0 == 3).unwrap().1.clone());
    assert_eq!(prove_certificate(&with_invalid, &roster, &sigs3, TARGET, DEST).map(|_| ()), Err(CertError::InvalidSignature { rank: 3 }));
}

/// Signers holding exactly `3 / 5` of the stake certify; moving one unit of their stake to a
/// voter who did not sign leaves them one unit short, and the same bitmap and proof are refused.
#[test]
fn one_stake_unit_short_is_refused() {
    let (kps, trees, exact) = roster(&[30, 20, 10, 25, 15]);
    let votes: Vec<(usize, Vec<u8>)> = (0..3).map(|i| (i, vote(&kps[i], &trees[i], 0, &BLOCK))).collect();
    let (stmt, sigs) = collect(PARAMS, KINDS, &exact, SLOT, 0, &BLOCK, &votes, 3, 5).unwrap();
    assert_eq!(exact.tally(&stmt.bits), (60, 100));
    let proof = prove_certificate(&stmt, &exact, &sigs, TARGET, DEST).unwrap();
    verify_certificate(&stmt, &exact, &proof, TARGET, DEST).unwrap();

    let short = Roster { stakes: vec![30, 20, 9, 26, 15], ..exact.clone() };
    let refused = Err(CertError::Threshold { signed: 59, total: 100 });
    assert_eq!(collect(PARAMS, KINDS, &short, SLOT, 0, &BLOCK, &votes, 3, 5).map(|_| ()), refused);
    let stmt_short = CertStatement { roster: short.commitment(), ..stmt.clone() };
    assert_eq!(verify_certificate(&stmt_short, &short, &proof, TARGET, DEST), refused);
    assert_eq!(prove_certificate(&stmt_short, &short, &sigs, TARGET, DEST).map(|_| ()), refused);
    // The exact statement against the other roster: the commitment does not match.
    assert_eq!(verify_certificate(&stmt, &short, &proof, TARGET, DEST), Err(CertError::Roster));
}
