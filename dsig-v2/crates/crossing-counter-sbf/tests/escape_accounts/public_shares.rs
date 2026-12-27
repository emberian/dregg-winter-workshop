// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use item::public_share::{self as public, Share};

fn address(seed: &[u8], vault: &Address, root: &[u8; 32], key: &[u8; 32]) -> Address {
    Address::find_program_address(&[seed, vault.as_ref(), root, key], &PROGRAM).0
}

fn issue(n: &mut Net, vault: Address, root: [u8; 32], share: Share, opening: &[u8], who: &Keypair) -> Result<Address, Option<u32>> {
    let payer = n.payer.pubkey();
    n.salt += 1;
    let salt = n.salt;
    let receipt = Address::find_program_address(&[ACCOUNT_SEED, payer.as_ref(), &salt.to_le_bytes()], &PROGRAM).0;
    let taken = address(item::SHARE_SEED, &vault, &root, &share.id(&H).unwrap());
    let count = address(item::COUNT_SEED, &vault, &root, bytes(&share.holding));
    let buf = Address::find_program_address(&[item::BUFFER_SEED, payer.as_ref(), &salt.to_le_bytes()], &PROGRAM).0;
    let a = vec![signer(payer), rw(buf), ro(SYSTEM)];
    let len = opening.len() as u32;
    for (i, part) in opening.chunks(900).enumerate() {
        n.send(vec![], PROGRAM, a.clone(), item::buffer_data(salt, len, (i * 900) as u32, part), &[]).unwrap();
    }
    let mut accounts = vec![signer(payer), rw(receipt), ro(SYSTEM), ro(buf), AccountMeta::new_readonly(who.pubkey(), true), rw(taken), rw(count)];
    if share.op == public::CHANNEL && share.selector[0] == 1 {
        let first = Share { selector: [0; 32], ..share }.id(&H).unwrap();
        accounts.push(ro(address(item::SHARE_SEED, &vault, &root, &first)));
    }
    let result = n.send(vec![], PROGRAM, accounts, share.data(salt, vault.as_array(), &root, INBOX, &pins(), &item::buffered(len)), &[who]);
    n.send(vec![], PROGRAM, a, item::buffer_data(salt, 0, 0, &[]), &[]).unwrap();
    result.map(|units| {
        println!("public share {}: {units} units", share.op);
        receipt
    })
}

/// Valid receipts for a different vault or state must fail in the paying vault.
/// A second receipt for the same share replaces a lost receipt without using up more room,
/// and cannot redirect an already-recorded share to another recipient.
fn leaves(n: &mut Net, share: Share, body: &[u8], other_root: [u8; 32], other: &[u8], owner: &Keypair) {
    let (vault, root) = (n.vault, n.root);
    let id = share.id(&H).unwrap();
    let to = Address::new_from_array(share.to);
    let count = address(item::COUNT_SEED, &vault, &root, bytes(&share.holding));
    let before = n.data(&count);
    let used = if before.is_empty() { 0 } else { u64::from_le_bytes(before[8..16].try_into().unwrap()) };
    let elsewhere = issue(n, Address::new_from_array([33; 32]), root, share, body, owner).unwrap();
    assert_eq!(n.escape(elsewhere, &id, &to), Err(Some(711)));
    let stale = issue(n, vault, other_root, share, other, owner).unwrap();
    assert_eq!(n.escape(stale, &id, &to), Err(Some(713)));
    assert_eq!(issue(n, vault, root, Share { amount: share.amount + 1, ..share }, body, owner), Err(Some(1413)));
    assert_eq!(n.data(&count), before);
    let lost = issue(n, vault, root, share, body, owner).unwrap();
    n.close(lost);
    assert_eq!(issue(n, vault, root, Share { to: EVE.to_bytes(), ..share }, body, owner), Err(Some(1333)));
    let at = issue(n, vault, root, share, body, owner).unwrap();
    assert_eq!(&n.data(&count)[8..], &(used + share.amount).to_le_bytes());
    n.pays(at, &id, &to, share.amount);
    n.close(at);
    let again = issue(n, vault, root, share, body, owner).unwrap();
    assert_eq!(n.escape(again, &id, &to), Err(Some(22)));
    assert_eq!(&n.data(&count)[8..], &(used + share.amount).to_le_bytes());
}

#[test]
fn maker_slots_follow_current_signers_and_rounded_escrow() {
    let (alice, bob) = (holder(), Keypair::new_from_array([37; 32]));
    let ring = [wide(&[17; 4]), wide(&[18; 4])];
    let terms = [0, 0, 0, 0, 7];
    let program = [13; 48];
    let key = short(digest50_framed(b"solana-squared.vk.fissioned-orderbook/v1", &[&program, &le(&terms), ring.as_flattened()]));
    let mut blocks = [[0; 4]; 18];
    blocks[0] = [HELD, 12, 0, 0];
    blocks[1] = [2, 0, 0, u64::from_le_bytes(*b"lob-book")];
    // Slot 0 belongs to the second maker. The bid costs 3,000,000.5, the ask has earned the rest.
    blocks[2] = [2, 500_000, 6_000_001, 0];
    blocks[16] = [1, 1_000_000, 12, 3];
    blocks[17] = [1_999_999, 0, 0, 0];
    let signer_record = |i: usize, k: &Keypair| [dg(&ring[i][..32]), short(digest50_framed(b"solana-squared.vk.signer/v1", &[k.pubkey().as_ref()])), [5, 3, 0, 0], ZERO, [1, 0, 0, 0], ZERO];
    let mut records = [keyed(key, 5, chain_from(ZERO, &blocks)), signer_record(0, &alice), signer_record(1, &bob)];
    let mut n = Net::frozen(&records);
    records[0][2][1] += 1;
    let (other_root, other) = state_of(&records);
    let proof = |opens: &[Vec<u8>], i: usize| [opens[0].clone(), public::maker_body(&opens[i], &program, terms, &blocks, &ring)].concat();
    let (vault, root) = (n.vault, n.root);
    let request = |j, amount| Share { op: public::MAKER, holding: KEY, selector: *bytes(&[j, 0, 0, 0]), to: TO.to_bytes(), amount };
    let bid = request(0, 3_000_001);
    let body = proof(&n.opened, 2);
    assert_eq!(issue(&mut n, vault, root, bid, &body, &alice), Err(Some(1416)));
    let wrong = proof(&n.opened, 1);
    assert_eq!(issue(&mut n, vault, root, bid, &wrong, &alice), Err(Some(1426)));
    let mut changed = body.clone();
    changed[n.opened[0].len() + n.opened[2].len() + 88 + 80] ^= 1;
    assert_eq!(issue(&mut n, vault, root, bid, &changed, &bob), Err(Some(1423)));
    let mut changed = body.clone();
    *changed.last_mut().unwrap() ^= 1;
    assert_eq!(issue(&mut n, vault, root, bid, &changed, &bob), Err(Some(1422)));
    assert_eq!(issue(&mut n, vault, root, request(8, 1), &body, &bob), Err(Some(1424)));
    assert_eq!(issue(&mut n, vault, root, request(1, 1), &body, &bob), Err(Some(1425)));
    leaves(&mut n, bid, &body, other_root, &proof(&other, 2), &bob);
    leaves(&mut n, request(7, 1_999_999), &wrong, other_root, &proof(&other, 1), &alice);
    assert_eq!(n.lamports(&TO), HELD);
}

#[test]
fn range_principal_and_growth_round_separately() {
    let owner = holder();
    let terms = [0, 0, 0, 0, 7];
    let program = [44; 48];
    let key = short(digest50_framed(b"solana-squared.vk.fissioned-clmm/v1", &[&program, &le(&terms)]));
    let liq = 2_000_003;
    // [1,2) at 1.5. Growth in the range is .5, seen .25. The tick at 2 is excluded.
    let spot = [1 << 63, 1, liq, 1];
    let reserves = [1_000_002, 1_000_000, 500_006, 0];
    let ticks = [[1, 0, 0, 0], [0, 1, liq, 0], [0, 2, 0u64.wrapping_sub(liq), 0], [u64::MAX, u32::MAX as u64, 0, 0]];
    let growth = [ZERO, [1 << 63, 0, 0, 0], [0, 5, 0, 0], ZERO];
    let active = [dg(owner.pubkey().as_ref()), [4, liq, 5, 0], [0, 1, 0, 2], [1 << 62, 0, 1, 0]];
    let chain = |l: &[Dg]| chain_from(ZERO, l);
    let pool = compress(&compress(&compress(&reserves, &spot), &chain(&ticks)), &[u64::from_le_bytes(*b"clm-pool"), 0, 0, 0]);
    let ranges = compress(&compress(&chain(&active), &[5, 1, 0, 0]), &ZERO);
    let cm = compress(&compress(&compress(&pool, &chain(&growth)), &ranges), &[u64::from_le_bytes(*b"clm-rngs"), 0, 0, 0]);
    let mut record = keyed(key, 5, cm);
    let mut n = Net::frozen(&[record]);
    record[2][1] += 1;
    let (other_root, other) = state_of(&[record]);
    let proof = |o: &[u8]| [o.to_vec(), public::range_header(&program, terms, 0, 1, 0, 5, 4), le(&ZERO), le(&reserves), le(&spot), le(ticks.as_flattened()), le(growth.as_flattened()), le(active.as_flattened())].concat();
    let share = Share { op: public::RANGE, holding: KEY, selector: *bytes(&[4, 0, 0, 0]), to: TO.to_bytes(), amount: 1_500_006 };
    let body = proof(&n.opened[0]);
    let (vault, root) = (n.vault, n.root);
    assert_eq!(issue(&mut n, vault, root, share, &body, &Keypair::new_from_array([35; 32])), Err(Some(1438)));
    let mut changed = body.clone();
    changed[n.opened[0].len() + 224 + 32 * 5] ^= 1;
    assert_eq!(issue(&mut n, vault, root, share, &changed, &owner), Err(Some(1436)));
    leaves(&mut n, share, &body, other_root, &proof(&other[0]), &owner);
}

fn blake3_tag(tag: &[u8; 8], parts: &[&[u8]]) -> [u8; 32] {
    let mut slices = vec![&tag[..]];
    slices.extend_from_slice(parts);
    dsig_solana_wire::blake3::hash(&slices).unwrap()
}

/// Build a two-leaf BLAKE3 trie (`panzk_unimodular_clearing::Aside`) and return `(root, root_down_siblings)` for `k1`.
fn aside_pair(k1: &[u8; 32], e1: &[u8], k2: &[u8; 32], e2: &[u8]) -> ([u8; 32], Vec<[u8; 32]>) {
    let place = |k: &[u8; 32]| blake3_tag(b"SSQPLACE", &[k, &[0; 18]]);
    let leaf = |p: &[u8; 32], e: &[u8]| blake3_tag(b"SSQLEAF1", &[p, &blake3_tag(b"SSQVALUE", &[e])]);
    let (p1, p2) = (place(k1), place(k2));
    let (l1, l2) = (leaf(&p1, e1), leaf(&p2, e2));
    let bit = |p: &[u8; 32], i: usize| (p[i / 8] >> (7 - i % 8)) & 1 == 1;
    let mut d = 0;
    while bit(&p1, d) == bit(&p2, d) {
        d += 1;
    }
    let mut path = vec![[0u8; 32]; d];
    path.push(l2);
    let mut cur = l1;
    for (i, sib) in path.iter().enumerate().rev() {
        cur = if bit(&p1, i) { blake3_tag(b"SSQNODE1", &[sib, &cur]) } else { blake3_tag(b"SSQNODE1", &[&cur, sib]) };
    }
    (cur, path)
}

#[test]
fn closed_range_aside_leaves_with_multi_leaf_trie_path() {
    let (alice, bob) = (holder(), Keypair::new_from_array([38; 32]));
    let terms = [0, 0, 0, 0, 7];
    let program = [45; 48];
    let key = short(digest50_framed(b"solana-squared.vk.fissioned-clmm/v1", &[&program, &le(&terms)]));
    let r1 = [dg(alice.pubkey().as_ref()), [9, 0, 2_200_000, 0], [0, 1, 0, 2], [0, 0, 3, 0]];
    let r2 = [dg(bob.pubkey().as_ref()), [10, 0, 2_800_000, 0], [0, 2, 0, 3], [0, 0, 1, 0]];
    let (k1, k2) = (*bytes(&[9, 0, 0, 0]), *bytes(&[10, 0, 0, 0]));
    let (e1, e2) = (le(r1.as_flattened()), le(r2.as_flattened()));
    let (over_root, path1) = aside_pair(&k1, &e1, &k2, &e2);
    let (over_root2, path2) = aside_pair(&k2, &e2, &k1, &e1);
    assert_eq!(over_root, over_root2);
    assert!(!path1.is_empty());
    let folded = [77; 4];
    let base = [88; 4];
    let ranges = compress(&compress(&folded, &[11, 0, 0, 0]), &dg(&over_root));
    let cm = compress(&compress(&base, &ranges), &[u64::from_le_bytes(*b"clm-rngs"), 0, 0, 0]);
    let mut record = keyed(key, 5, cm);
    let mut n = Net::frozen(&[record]);
    record[2][1] += 1;
    let (other_root, other) = state_of(&[record]);
    let proof = |o: &[u8], entry: &[u8], path: &[[u8; 32]]| {
        let mut b = [o.to_vec(), public::range_header(&program, terms, 1, 0, 0, 11, 0), le(&folded), le(&base), le(&ZERO), entry.to_vec()].concat();
        b.extend(path.iter().flatten());
        b
    };
    let (vault, root) = (n.vault, n.root);
    let s1 = Share { op: public::RANGE, holding: KEY, selector: k1, to: TO.to_bytes(), amount: 2_200_000 };
    let s2 = Share { op: public::RANGE, holding: KEY, selector: k2, to: TO.to_bytes(), amount: 2_800_000 };
    let body1 = proof(&n.opened[0], &e1, &path1);
    let body2 = proof(&n.opened[0], &e2, &path2);
    assert_eq!(issue(&mut n, vault, root, s1, &body1, &bob), Err(Some(1438)));
    assert_eq!(issue(&mut n, vault, root, Share { selector: k2, ..s1 }, &body1, &alice), Err(Some(1436)));
    let mut bad_path = path1.clone();
    bad_path[0][0] ^= 1;
    let bad_body = proof(&n.opened[0], &e1, &bad_path);
    assert_eq!(issue(&mut n, vault, root, s1, &bad_body, &alice), Err(Some(1436)));
    leaves(&mut n, s1, &body1, other_root, &proof(&other[0], &e1, &path1), &alice);
    leaves(&mut n, s2, &body2, other_root, &proof(&other[0], &e2, &path2), &bob);
    assert_eq!(n.lamports(&TO), HELD);
}

#[test]
fn resolved_and_passed_deposits_pay_the_native_part() {
    let owner = holder();
    let other_owner = Keypair::new_from_array([35; 32]);
    let market = [14; 32];
    let key = short(digest50_framed(b"solana-squared.vk.basket-market/v1", &[&market, &[]]));
    let name = [42; 32];
    let peer = [99; 32];
    let peer_entry = [other_owner.pubkey().to_bytes().to_vec(), vec![4; 56], le(&[7, 0, 1, 500_000, 1, 0])].concat();
    for stage in [1u64, 2, 0, 3] {
        let owed: &[u64] = if stage >= 2 { &[7, 4_000, 0, 1_500_000] } else { &[] };
        let entry = [owner.pubkey().to_bytes().to_vec(), vec![3; 56], le(&[7, 0, 1, HELD, stage, (owed.len() / 2) as u64]), le(owed)].concat();
        let (root_trie, root_down_path) = aside_pair(&name, &entry, &peer, &peer_entry);
        let leaf_up_path: Vec<[u8; 32]> = root_down_path.iter().copied().rev().collect();
        let state = [le(&[1, 11, 22]), root_trie.to_vec()].concat();
        let cm = short(digest50_framed(b"solana-squared.basket-market/v1", &[&state]));
        let mut record = keyed(key, 5, cm);
        let mut n = Net::frozen(&[record]);
        record[2][1] += 1;
        let (other_root, other) = state_of(&[record]);
        let proof = |o: &[u8], path: &[[u8; 32]]| [o.to_vec(), public::basket_body(&market, &[], &state, &entry, path)].concat();
        let (vault, root) = (n.vault, n.root);
        let body = proof(&n.opened[0], &leaf_up_path);
        let share = Share { op: public::BASKET, holding: KEY, selector: name, to: TO.to_bytes(), amount: if stage == 2 { 1_500_000 } else { HELD } };
        if stage == 0 || stage == 3 {
            assert_eq!(issue(&mut n, vault, root, share, &body, &owner), Err(Some(1466)));
            continue;
        }
        assert_eq!(issue(&mut n, vault, root, Share { selector: [4; 32], ..share }, &body, &owner), Err(Some(1464)));
        let mut bad_path = leaf_up_path.clone();
        bad_path[0][0] ^= 1;
        let bad_body = proof(&n.opened[0], &bad_path);
        assert_eq!(issue(&mut n, vault, root, share, &bad_body, &owner), Err(Some(1464)));
        assert_eq!(issue(&mut n, vault, root, share, &body, &other_owner), Err(Some(1465)));
        leaves(&mut n, share, &body, other_root, &proof(&other[0], &leaf_up_path), &owner);
    }
}

#[test]
fn house_only_pays_the_free_balance() {
    let who = holder();
    let owner = [71; 4];
    let programs = [0x12; 50];
    let key = short(digest50_framed(b"solana-squared.vk.house/v1", &[&programs, &wide(&owner), &[]]));
    let mut cell = [0; 59];
    cell[7] = 3;
    cell[12] = HELD - 1_500_000;
    let state = [le(&[1]), wide(&owner).to_vec(), le(&[1]), le(&cell), le(&[1, 0, 1_500_000, 0])].concat();
    let cm = short(digest50_framed(b"solana-squared.house/v1", &[&state]));
    let mut records = [keyed(key, 5, cm), [owner, vk("solana-squared.vk.signer/v1", &[]), [5, 2, 0, 0], ZERO, ZERO, ZERO]];
    let mut n = Net::frozen(&records);
    records[0][2][1] += 1;
    let (other_root, other) = state_of(&records);
    let proof = |o: &[Vec<u8>]| [o[0].clone(), public::house_body(&o[1], &programs, &[], &state)].concat();
    let share = Share { op: public::HOUSE, holding: KEY, selector: [0; 32], to: TO.to_bytes(), amount: 1_500_000 };
    let body = proof(&n.opened);
    let (vault, root) = (n.vault, n.root);
    assert_eq!(issue(&mut n, vault, root, Share { amount: HELD, ..share }, &body, &who), Err(Some(1413)));
    assert_eq!(issue(&mut n, vault, root, share, &body, &Keypair::new_from_array([42; 32])), Err(Some(1416)));
    leaves(&mut n, share, &body, other_root, &proof(&other), &who);
}

#[test]
fn bounty_owner_has_the_remaining_balance() {
    let who = holder();
    let terms = [2, 10, 3, 4];
    let body = public::bounty_body(terms, &[4; 50], &[5; 50], &[6; 50]);
    let key = short(digest50_framed(b"solana-squared.vk.bounty/v1", &[who.pubkey().as_ref(), &le(&terms), &[4; 50], &[5; 50], &[6; 50]]));
    let mut record = keyed(key, 6, [12; 4]);
    let mut n = Net::frozen(&[record]);
    record[2][1] += 1;
    let (other_root, other) = state_of(&[record]);
    let proof = |o: &[Vec<u8>]| [o[0].clone(), body.clone()].concat();
    let share = Share { op: public::BOUNTY, holding: KEY, selector: [0; 32], to: TO.to_bytes(), amount: HELD };
    let proof0 = proof(&n.opened);
    let (vault, root) = (n.vault, n.root);
    assert_eq!(issue(&mut n, vault, root, share, &proof0, &Keypair::new_from_array([42; 32])), Err(Some(1482)));
    leaves(&mut n, share, &proof0, other_root, &proof(&other), &who);
}

#[test]
fn payword_payee_decides_the_last_word_before_the_refund() {
    let (a, b) = (holder(), Keypair::new_from_array([37; 32]));
    let (payer, payee) = (a.pubkey().to_bytes(), b.pubkey().to_bytes());
    let terms = [0, 1_000_000, 5, 99];
    let tag_bytes = [&b"solana-squared.payword/v1"[..], &wide(&KEY), &payer, &payee, &le(&terms)].concat();
    let mut tag = [0; 32];
    dsig_field::keccak::turboshake256(&tag_bytes, 0x1f, &mut tag);
    let word = [7; 4];
    let anchor = *bytes(&compress(&compress(&word, &dg(&tag)), &dg(&tag)));
    let pay = public::channel_body(&payer, &payee, terms, &anchor, 0, &anchor, Some((2, *bytes(&word))));
    let key = short(digest50_framed(b"solana-squared.vk.payword/v1", &[&pay[..128]]));
    let cm = short(digest50_framed(b"solana-squared.payword/v1", &[&pay[128..168]]));
    let mut record = keyed(key, 5, cm);
    let mut n = Net::frozen(&[record]);
    record[2][1] += 1;
    let (other_root, other) = state_of(&[record]);
    let share = Share { op: public::CHANNEL, holding: KEY, selector: [0; 32], to: TO.to_bytes(), amount: 2_000_000 };
    let back = Share { selector: *bytes(&[1, 0, 0, 0]), amount: 3_000_000, ..share };
    let proof = |o: &[Vec<u8>], len| [o[0].clone(), pay[..len].to_vec()].concat();
    let (vault, root) = (n.vault, n.root);
    let (body, refund) = (proof(&n.opened, 208), proof(&n.opened, 168));
    assert_eq!(issue(&mut n, vault, root, back, &refund, &a), Err(Some(1498)));
    let mut wrong = body.clone();
    *wrong.last_mut().unwrap() ^= 1;
    assert_eq!(issue(&mut n, vault, root, share, &wrong, &b), Err(Some(1497)));
    assert_eq!(issue(&mut n, vault, root, share, &body, &a), Err(Some(1495)));
    leaves(&mut n, share, &body, other_root, &proof(&other, 208), &b);
    assert_eq!(issue(&mut n, vault, root, back, &refund, &b), Err(Some(1495)));
    leaves(&mut n, back, &refund, other_root, &proof(&other, 168), &a);
    assert_eq!(n.lamports(&TO), HELD);
}

#[test]
fn payword_zero_finalization_releases_full_balance_to_payer() {
    let (a, b) = (holder(), Keypair::new_from_array([39; 32]));
    let (payer, payee) = (a.pubkey().to_bytes(), b.pubkey().to_bytes());
    let terms = [0, 1_000_000, 5, 99];
    let tag_bytes = [&b"solana-squared.payword/v1"[..], &wide(&KEY), &payer, &payee, &le(&terms)].concat();
    let mut tag = [0; 32];
    dsig_field::keccak::turboshake256(&tag_bytes, 0x1f, &mut tag);
    let anchor = [9; 4];
    let pay = public::channel_body(&payer, &payee, terms, bytes(&anchor), 0, bytes(&anchor), Some((0, *bytes(&anchor))));
    let key = short(digest50_framed(b"solana-squared.vk.payword/v1", &[&pay[..128]]));
    let cm = short(digest50_framed(b"solana-squared.payword/v1", &[&pay[128..168]]));
    let mut record = keyed(key, 5, cm);
    let mut n = Net::frozen(&[record]);
    record[2][1] += 1;
    let (other_root, other) = state_of(&[record]);
    let zero_share = Share { op: public::CHANNEL, holding: KEY, selector: [0; 32], to: TO.to_bytes(), amount: 0 };
    let full_back = Share { selector: *bytes(&[1, 0, 0, 0]), amount: HELD, ..zero_share };
    let proof = |o: &[Vec<u8>], len| [o[0].clone(), pay[..len].to_vec()].concat();
    let (vault, root) = (n.vault, n.root);
    let (body, refund) = (proof(&n.opened, 208), proof(&n.opened, 168));
    assert_eq!(issue(&mut n, vault, root, full_back, &refund, &a), Err(Some(1498)));
    leaves(&mut n, zero_share, &body, other_root, &proof(&other, 208), &b);
    leaves(&mut n, full_back, &refund, other_root, &proof(&other, 168), &a);
    assert_eq!(n.lamports(&TO), HELD);
}

fn issue_unsigned(n: &mut Net, vault: Address, root: [u8; 32], share: Share, opening: &[u8]) -> Result<Address, Option<u32>> {
    let payer = n.payer.pubkey();
    n.salt += 1;
    let salt = n.salt;
    let receipt = Address::find_program_address(&[ACCOUNT_SEED, payer.as_ref(), &salt.to_le_bytes()], &PROGRAM).0;
    let taken = address(item::SHARE_SEED, &vault, &root, &share.id(&H).unwrap());
    let count = address(item::COUNT_SEED, &vault, &root, bytes(&share.holding));
    let buf = Address::find_program_address(&[item::BUFFER_SEED, payer.as_ref(), &salt.to_le_bytes()], &PROGRAM).0;
    let a = vec![signer(payer), rw(buf), ro(SYSTEM)];
    let len = opening.len() as u32;
    for (i, part) in opening.chunks(900).enumerate() {
        n.send(vec![], PROGRAM, a.clone(), item::buffer_data(salt, len, (i * 900) as u32, part), &[]).unwrap();
    }
    let accounts = vec![signer(payer), rw(receipt), ro(SYSTEM), ro(buf), ro(SYSTEM), rw(taken), rw(count)];
    let result = n.send(vec![], PROGRAM, accounts, share.data(salt, vault.as_array(), &root, INBOX, &pins(), &item::buffered(len)), &[]);
    n.send(vec![], PROGRAM, a, item::buffer_data(salt, 0, 0, &[]), &[]).unwrap();
    result.map(|units| {
        println!("public share {}: {units} units", share.op);
        receipt
    })
}

#[test]
fn agent_episode_above_payments_leave_only_to_named_recipient() {
    let to1 = TO;
    let to2 = Address::new_from_array([0xC2; 32]);
    let pad50 = |addr: &[u8; 32]| {
        let mut k = [0u8; 50];
        k[..32].copy_from_slice(addr);
        k
    };
    let terms = le(&[10, 100_000, 5_000_000, 100, 0, 8, 4, 50, 20, 0, 0, 0]);
    let mut agent = Vec::new();
    // 1. mind = Reflex([Rule { tag: Some(7), odds: 256, times: 1, does: [Send(Lit, Lit), Soon(...), PayVec(Sender, [(9, Word(0))])] }])
    agent.extend(le(&[0, 1, 1, 7, 256, 1, 3]));
    agent.extend(le(&[1, 1])); agent.extend(pad50(to1.as_array())); agent.extend(le(&[0, 1]));
    agent.extend(le(&[5, 42, 0])); agent.extend([3u8; 50]); agent.extend([4u8; 32]); agent.extend(le(&[1, 9])); agent.extend([5u8; 32]); agent.extend([6u8; 32]);
    agent.extend(le(&[7, 0, 1, 9, 1, 0]));
    // 2. memory = [11, 22], 3. episode = 3
    agent.extend(le(&[2, 11, 22, 3]));
    // 4. inbox = [Letter { sender, words: [99], fee: 500 }]
    agent.extend(le(&[1])); agent.extend([8u8; 50]); agent.extend(le(&[1, 99, 500]));
    // 5. cut = Some(Cut { slot: 12, letters: [Letter { sender, words: [], fee: 100 }], woke: true, reward: 50, budget: 1000, places: 4, asset_spent: [(7, 1)], asset_budgets: [(7, 9)], asset_places: 2 })
    agent.extend(le(&[1, 12, 1])); agent.extend([9u8; 50]); agent.extend(le(&[0, 100, 1, 50, 1000, 4, 1, 7, 1, 1, 7, 9, 2]));
    // 6-8. treasury = 1_000_000, epoch = 1, spent = 2_000; 9. wake_at = Some(77)
    agent.extend(le(&[1_000_000, 1, 2_000, 1, 77]));
    // 10. dues = [0: Here(100), 1: Above(to1, 1_500_000), 2: Letter([5,6], 200), 3: Call(Ask{3,0}, 300), 4: Above(to2, 2_000_000)]
    agent.extend(le(&[5]));
    agent.extend(pad50(&[11; 32])); agent.extend(le(&[100, 0, 500]));
    agent.extend(pad50(to1.as_array())); agent.extend(le(&[1_500_000, 1, 500]));
    agent.extend(pad50(&[12; 32])); agent.extend(le(&[200, 2, 2, 5, 6, 500]));
    agent.extend([13u8; 50]); agent.extend(le(&[300, 3, 3, 0, 500]));
    agent.extend(pad50(to2.as_array())); agent.extend(le(&[2_000_000, 1, 500]));
    // 11. next = Some((mind, 999)), 12. asset_vaults = [(7, 50, 10)], 13. asset_dues = [AssetDue { to, deltas: [(7, 5)], last: 600 }]
    agent.extend(le(&[1])); agent.extend([14u8; 50]); agent.extend(le(&[999, 1, 7, 50, 10, 1]));
    agent.extend([15u8; 50]); agent.extend(le(&[1, 7, 5, 600]));

    let key = short(digest50_framed(b"solana-squared.vk.agent/v1", &[&terms]));
    let cm = short(digest50_framed(b"solana-squared.agent/v1", &[&agent]));
    let mut record = keyed(key, 5, cm);
    let mut n = Net::frozen(&[record]);
    record[2][1] += 1;
    let (other_root, other) = state_of(&[record]);
    let proof = |o: &[u8], t: &[u8], a: &[u8]| [o.to_vec(), public::agent_body(t, a)].concat();
    let (vault, root) = (n.vault, n.root);
    let body = proof(&n.opened[0], &terms, &agent);
    let req = |idx: u64, to: Address, amount: u64| Share { op: public::AGENT, holding: KEY, selector: *bytes(&[idx, 0, 0, 0]), to: to.to_bytes(), amount };

    assert_eq!(issue_unsigned(&mut n, vault, root, req(0, Address::new_from_array([11; 32]), 100), &body), Err(Some(1512)));
    assert_eq!(issue_unsigned(&mut n, vault, root, req(2, Address::new_from_array([12; 32]), 200), &body), Err(Some(1512)));
    assert_eq!(issue_unsigned(&mut n, vault, root, req(3, Address::new_from_array([13; 32]), 300), &body), Err(Some(1512)));
    assert_eq!(issue_unsigned(&mut n, vault, root, req(5, to1, 100), &body), Err(Some(1510)));
    assert_eq!(issue_unsigned(&mut n, vault, root, req(1, EVE, 1_500_000), &body), Err(Some(1513)));
    let mut bad_terms = terms.clone();
    bad_terms[0] ^= 1;
    let bad_terms_body = proof(&n.opened[0], &bad_terms, &agent);
    assert_eq!(issue_unsigned(&mut n, vault, root, req(1, to1, 1_500_000), &bad_terms_body), Err(Some(1501)));
    let mut bad_agent = agent.clone();
    *bad_agent.last_mut().unwrap() ^= 1;
    let bad_agent_body = proof(&n.opened[0], &terms, &bad_agent);
    assert_eq!(issue_unsigned(&mut n, vault, root, req(1, to1, 1_500_000), &bad_agent_body), Err(Some(1502)));

    let s1 = req(1, to1, 1_500_000);
    let s2 = req(4, to2, 2_000_000);
    let check_leaves = |n: &mut Net, share: Share| {
        let id = share.id(&H).unwrap();
        let to = Address::new_from_array(share.to);
        let count = address(item::COUNT_SEED, &vault, &root, bytes(&share.holding));
        let before = n.data(&count);
        let used = if before.is_empty() { 0 } else { u64::from_le_bytes(before[8..16].try_into().unwrap()) };
        let elsewhere = issue_unsigned(n, Address::new_from_array([33; 32]), root, share, &body).unwrap();
        assert_eq!(n.escape(elsewhere, &id, &to), Err(Some(711)));
        let stale = issue_unsigned(n, vault, other_root, share, &proof(&other[0], &terms, &agent)).unwrap();
        assert_eq!(n.escape(stale, &id, &to), Err(Some(713)));
        assert_eq!(issue_unsigned(n, vault, root, Share { amount: share.amount + 1, ..share }, &body), Err(Some(1413)));
        assert_eq!(n.data(&count), before);
        let lost = issue_unsigned(n, vault, root, share, &body).unwrap();
        n.close(lost);
        let at = issue_unsigned(n, vault, root, share, &body).unwrap();
        assert_eq!(&n.data(&count)[8..], &(used + share.amount).to_le_bytes());
        n.pays(at, &id, &to, share.amount);
        n.close(at);
        let again = issue_unsigned(n, vault, root, share, &body).unwrap();
        assert_eq!(n.escape(again, &id, &to), Err(Some(22)));
        assert_eq!(&n.data(&count)[8..], &(used + share.amount).to_le_bytes());
    };
    check_leaves(&mut n, s1);
    check_leaves(&mut n, s2);
    assert_eq!(n.lamports(&to1), 1_500_000);
    assert_eq!(n.lamports(&to2), 2_000_000);
}
