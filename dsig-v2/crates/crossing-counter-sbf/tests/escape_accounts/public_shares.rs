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
    let accounts = vec![signer(payer), rw(receipt), ro(SYSTEM), ro(buf), AccountMeta::new_readonly(who.pubkey(), true), rw(taken), rw(count)];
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
