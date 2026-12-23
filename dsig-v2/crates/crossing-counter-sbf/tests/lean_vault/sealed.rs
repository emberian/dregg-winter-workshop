// SPDX-License-Identifier: AGPL-3.0-or-later
//! Entries hidden until their place is fixed, and what each became (Lean `SolanaLift.Vault.SealedQueue`).
use super::*;
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::keccak::Keccak256Oracle;
use dsig_solana_wire::ledger_run::{CALL, ZERO, bytes, carried};
use dsig_solana_wire::sealed::{CLEAR, EXPIRED, NONE, OPENED, Outcome, RESOLVE, S_ENVELOPE, S_SIGNERS, SEAL, SEALED, commitment, holders_root, signers_digest};

/// `Ed25519SigVerify111111111111111111111111111` and `Sysvar1nstructions1111111111111111111111111`.
pub const ED25519: Address = Address::new_from_array([
    3, 125, 70, 214, 124, 147, 251, 190, 18, 249, 66, 143, 131, 141, 64, 255, 5, 112, 116, 73, 39, 244, 138, 100, 252, 202, 112, 68, 128, 0, 0, 0,
]);
pub const INSTRUCTIONS: Address = Address::new_from_array([
    6, 167, 213, 23, 24, 123, 209, 102, 53, 218, 212, 4, 85, 253, 194, 192, 193, 36, 198, 143, 33, 86, 117, 165, 219, 186, 203, 95, 8, 0, 0, 0,
]);
pub const LAMPORTS: u64 = 3_000_000;
pub const KEYS: u64 = 50;
const BACK: [u8; 32] = [44; 32];

pub fn holders() -> [Keypair; 3] {
    [11, 12, 13].map(|n| Keypair::new_from_array([n; 32]))
}
pub fn keys(of: &[Keypair]) -> Vec<u8> {
    of.iter().flat_map(|k| k.pubkey().to_bytes()).collect()
}
pub fn alice() -> Keypair {
    Keypair::new_from_array([1; 32])
}

/// A vault that takes sealed entries for `KEYS` slots, two of its three holders opening them.
pub fn new() -> Both {
    let mut b = Both::new();
    b.vault_put(v::V_KEYS, &KEYS.to_le_bytes());
    b.vault_put(v::V_HOLDERS, &holders_root(&H, &keys(&holders())));
    b.vault_put(v::V_HOLDERS_N, &[3, 2]);
    b.put(alice().pubkey(), SYSTEM, 1_000_000_000, vec![]);
    b
}

/// A message that `who` signs: one signature, the key, and some bytes.
pub fn message(who: &Address, rest: &[u8]) -> Vec<u8> {
    [&[1, 0, 0, 1][..], who.as_ref(), rest].concat()
}

pub fn entry(b: &Both, i: u64) -> Address {
    at(&[v::DEPOSIT_SEED, b.vault.as_ref(), &i.to_le_bytes()])
}
fn count(b: &Both, at: usize) -> u64 {
    word(&b.get(&b.vault).data, at)
}

pub fn post(b: &mut Both, key: &[u8; 32], m: &[u8]) -> Result<u64, Option<u64>> {
    let by_alice = signers_digest(&H, alice().pubkey().as_ref());
    let com = commitment(&H, b.vault.as_array(), &by_alice, key, m);
    let record = entry(b, count(b, v::V_DEPOSITS));
    let data = [&[SEAL][..], &LAMPORTS.to_le_bytes(), &BACK, &com, b"an envelope that nobody here opens"].concat();
    let accounts = vec![by(b.payer.pubkey()), rw(b.vault), rw(record), ro(SYSTEM), AccountMeta::new_readonly(alice().pubkey(), true)];
    b.send(&[], accounts, data, &[&alice()])
}

/// The program's own deposit is not this program's instruction here: an entry in the clear, as `DEPOSIT` would have left it behind one that waits.
pub fn clear(b: &mut Both, slot: u64) {
    let i = count(b, v::V_DEPOSITS);
    let mut r = vec![0; v::DEPOSIT_LEN];
    r[..8].copy_from_slice(v::DEPOSIT_SEED);
    r[v::D_INDEX..v::D_AMOUNT].copy_from_slice(&i.to_le_bytes());
    r[v::D_AMOUNT..v::D_TO].copy_from_slice(&7u64.to_le_bytes());
    r[v::D_TO..v::D_TO + 32].fill(9);
    r[v::D_BACK..v::D_PAYER].copy_from_slice(&BACK);
    r[v::D_DATA..v::D_SLOT].copy_from_slice(&bytes(&carried(&dg(&BACK), &ZERO)));
    r[v::D_SLOT..v::DEPOSIT_LEN].copy_from_slice(&slot.to_le_bytes());
    b.put(entry(b, i), PROGRAM, 10_000_000, r);
    b.vault_put(v::V_DEPOSITS, &(i + 1).to_le_bytes());
}

pub fn outcomes(l: &[Outcome<'_>]) -> Vec<u8> {
    let one = |x: &Outcome<'_>| match x {
        Outcome::Clear => vec![CLEAR],
        Outcome::Opened { key, message } => [&[OPENED][..], &key[..], &(message.len() as u16).to_le_bytes(), message].concat(),
        Outcome::None => vec![NONE],
        Outcome::Expired => vec![EXPIRED],
    };
    l.iter().flat_map(one).collect()
}

/// The runtime's instruction that checks the signatures of `by` over `m`, all in it.
pub fn signed(by: &[&Keypair], m: &[u8]) -> Instruction {
    let first = 2 + 14 * by.len();
    let (mut head, mut body) = (vec![by.len() as u8, 0], vec![]);
    for k in by {
        let at = first + body.len();
        for x in [at, 0xffff, at + 64, 0xffff, at + 96, m.len(), 0xffff] {
            head.extend_from_slice(&(x as u16).to_le_bytes());
        }
        body.extend_from_slice(&[k.sign_message(m).as_ref(), k.pubkey().as_ref(), m].concat());
    }
    Instruction { program_id: ED25519, accounts: vec![], data: [head, body].concat() }
}

fn resolve_with(b: &mut Both, before: &[Instruction], head: &[u8], out: &[u8], n: u64) -> Result<u64, Option<u64>> {
    let first = count(b, v::V_RESOLVED);
    let mut accounts = vec![rw(b.vault), ro(INSTRUCTIONS)];
    accounts.extend((first..first + n).map(|i| rw(entry(b, i))));
    b.send(before, accounts, [&[RESOLVE][..], head, out].concat(), &[])
}

/// What the first entries that wait became, on the word of `by`.
fn resolve(b: &mut Both, by: &[&Keypair], out: &[u8], n: u64) -> Result<u64, Option<u64>> {
    if by.is_empty() {
        return resolve_with(b, &[], &[0, 0], out, n);
    }
    let w = dsig_solana_wire::sealed::word(&H, b.vault.as_array(), count(b, v::V_RESOLVED), out);
    // The first instruction is the budget's.
    resolve_with(b, &[signed(by, &w)], &[&[1, 3][..], &keys(&holders())].concat(), out, n)
}

#[test]
fn the_first_that_wait_become_what_the_holders_say() {
    let mut b = new();
    let [x, y, z] = holders();
    let (k, m) = ([7; 32], message(&alice().pubkey(), &[1; 40]));
    post(&mut b, &k, &m).unwrap();
    let shown = b.get(&entry(&b, 0)).data;
    assert_eq!((word(&shown, v::D_KIND), &shown[v::D_CHAIN..v::D_SUM], count(&b, v::V_RESOLVED), count(&b, v::V_DEPOSITS)), (SEALED, &[0; 32][..], 0, 1));
    clear(&mut b, 100);
    post(&mut b, &[8; 32], &m).unwrap();
    // A message its signers may not send, a refused one, one that waits for nobody any more.
    post(&mut b, &k, &message(&Address::new_from_array([5; 32]), &[2; 300])).unwrap();
    let theirs = message(&Address::new_from_array([5; 32]), &[2; 300]);
    let all = outcomes(&[Outcome::Opened { key: &k, message: &m }, Outcome::Clear, Outcome::None, Outcome::Opened { key: &k, message: &theirs }]);
    // One signature is not two; one holder twice is one; a stranger is none.
    assert_eq!(resolve(&mut b, &[&x], &all, 4), Err(Some(131)));
    assert_eq!(resolve(&mut b, &[&x, &x], &all, 4), Err(Some(131)));
    assert_eq!(resolve(&mut b, &[&x, &alice()], &all, 4), Err(Some(130)));
    resolve(&mut b, &[&x, &z], &all, 4).unwrap();
    assert_eq!(count(&b, v::V_RESOLVED), 4);
    let salt = v::message_salt(&m);
    let became = |i: u64| {
        let r = b.get(&entry(&b, i)).data;
        (word(&r, v::D_KIND), r[v::D_DATA..v::D_SLOT].to_vec())
    };
    let call = |salt| (CALL, bytes(&carried(&dg(&BACK), &salt)).to_vec());
    assert_eq!((became(0), became(2), became(3)), (call(salt), call(ZERO), call(ZERO)));
    assert_eq!(b.get(&b.vault).data[v::V_CHAIN..v::V_DEPOSITED], b.get(&entry(&b, 3)).data[v::D_CHAIN..v::D_SUM]);
    // What was said of these entries is of no others, and there are none.
    assert_eq!(resolve(&mut b, &[&x, &y], &all, 1), Err(Some(114)));
}

#[test]
fn an_entry_opens_in_time_and_expires_after_it() {
    let mut b = new();
    let [x, y, _] = holders();
    let (k, m) = ([7; 32], message(&alice().pubkey(), &[1; 40]));
    post(&mut b, &k, &m).unwrap();
    post(&mut b, &k, &m).unwrap();
    let open = outcomes(&[Outcome::Opened { key: &k, message: &m }]);
    let over = outcomes(&[Outcome::Expired]);
    b.clock(100 + KEYS, 2_000);
    assert_eq!(resolve(&mut b, &[], &over, 1), Err(Some(154)));
    resolve(&mut b, &[&x, &y], &open, 1).unwrap();
    b.clock(101 + KEYS, 2_000);
    assert_eq!(resolve(&mut b, &[&x, &y], &open, 1), Err(Some(146)));
    // On nobody's word, and at a frozen vault too.
    b.vault_put(v::V_FROZEN, &[1]);
    resolve(&mut b, &[], &over, 1).unwrap();
    assert_eq!((count(&b, v::V_RESOLVED), word(&b.get(&entry(&b, 1)).data, v::D_KIND)), (2, CALL));
    assert_eq!(post(&mut b, &k, &m), Err(Some(13)));
}

#[test]
fn what_nobody_said_is_not_so() {
    let mut b = new();
    let [x, y, _] = holders();
    let (k, m) = ([7; 32], message(&alice().pubkey(), &[1; 40]));
    post(&mut b, &k, &m).unwrap();
    clear(&mut b, 100);
    let open = |key, message| outcomes(&[Outcome::Opened { key, message }]);
    // Theirs to say, and nobody said it.
    assert_eq!(resolve(&mut b, &[], &open(&k, &m), 1), Err(Some(147)));
    assert_eq!(resolve(&mut b, &[], &outcomes(&[Outcome::None]), 1), Err(Some(152)));
    // Another key, another message, no outcome of a hidden entry.
    assert_eq!(resolve(&mut b, &[&x, &y], &open(&[8; 32], &m), 1), Err(Some(150)));
    assert_eq!(resolve(&mut b, &[&x, &y], &open(&k, &m[..m.len() - 1]), 1), Err(Some(150)));
    assert_eq!(resolve(&mut b, &[&x, &y], &outcomes(&[Outcome::Clear]), 1), Err(Some(144)));
    // Fewer outcomes than entries, more, one that is cut short, and a tag that is none.
    let good = open(&k, &m);
    assert_eq!(resolve(&mut b, &[&x, &y], &good, 2), Err(Some(140)));
    assert_eq!(resolve(&mut b, &[&x, &y], &[&good[..], &[0]].concat(), 1), Err(Some(115)));
    assert_eq!(resolve(&mut b, &[&x, &y], &good[..good.len() - 1], 1), Err(Some(148)));
    assert_eq!(resolve(&mut b, &[&x, &y], &good[..20], 1), Err(Some(148)));
    assert_eq!(resolve(&mut b, &[&x, &y], &[4], 1), Err(Some(141)));
    // A signature over other outcomes, over another vault's, of another roster, and of no instruction that checked it.
    let w = |out: &[u8]| dsig_solana_wire::sealed::word(&H, b.vault.as_array(), 0, out);
    let head = [&[1, 3][..], &keys(&holders())].concat();
    let (other, own) = (signed(&[&x, &y], &w(&[2])), signed(&[&x, &y], &w(&good)));
    let elsewhere = signed(&[&x, &y], &dsig_solana_wire::sealed::word(&H, &[3; 32], 0, &good));
    assert_eq!(resolve_with(&mut b, &[other], &head, &good, 1), Err(Some(129)));
    assert_eq!(resolve_with(&mut b, &[elsewhere], &head, &good, 1), Err(Some(129)));
    let strangers = [&[1, 3][..], &keys(&[14, 15, 16].map(|n| Keypair::new_from_array([n; 32])))].concat();
    assert_eq!(resolve_with(&mut b, &[own.clone()], &strangers, &good, 1), Err(Some(121)));
    assert_eq!(resolve_with(&mut b, &[own.clone()], &[&[1, 2][..], &keys(&holders()[..2])].concat(), &good, 1), Err(Some(120)));
    assert_eq!(resolve_with(&mut b, &[own.clone()], &[&[0][..], &head[1..]].concat(), &good, 1), Err(Some(124)));
    assert_eq!(resolve_with(&mut b, &[own.clone()], &[&[9][..], &head[1..]].concat(), &good, 1), Err(Some(123)));
    // Another entry's record in the place of the first.
    let (vault, second) = (b.vault, entry(&b, 1));
    assert_eq!(b.send(&[own.clone()], vec![rw(vault), ro(INSTRUCTIONS), rw(second)], [&[RESOLVE][..], &head, &good].concat(), &[]), Err(Some(142)));
    assert_eq!(b.send(&[own.clone()], vec![rw(vault), ro(SYSTEM), rw(entry(&b, 0))], [&[RESOLVE][..], &head, &good].concat(), &[]), Err(Some(122)));
    resolve_with(&mut b, &[own], &head, &good, 1).unwrap();
}

#[test]
fn who_may_post() {
    let mut b = Both::new();
    // A vault without key holders takes none.
    b.put(alice().pubkey(), SYSTEM, 1_000_000_000, vec![]);
    assert_eq!(post(&mut b, &[7; 32], &[1; 50]), Err(Some(104)));
    let mut b = new();
    let (payer, vault, record) = (b.payer.pubkey(), b.vault, entry(&b, 0));
    let data = |lamports: u64, envelope: &[u8]| [&[SEAL][..], &lamports.to_le_bytes(), &BACK, &H.keccak256(b"c"), envelope].concat();
    let who = |k: AccountMeta| vec![by(payer), rw(vault), rw(record), ro(SYSTEM), k];
    assert_eq!(b.send(&[], who(ro(alice().pubkey())), data(1, b"e"), &[]), Err(Some(105)));
    let alices = AccountMeta::new_readonly(alice().pubkey(), true);
    assert_eq!(b.send(&[], who(alices.clone()), data(1, b""), &[&alice()]), Err(Some(100)));
    assert_eq!(b.send(&[], who(alices.clone()), data(0, b"e"), &[&alice()]), Err(Some(30)));
    assert_eq!(b.send(&[], who(alices.clone())[..4].to_vec(), data(1, b"e"), &[]), Err(Some(101)));
    // Two sign it, and the first pays for it below.
    let two = [who(alices.clone()), vec![by(payer)]].concat();
    b.send(&[], two, data(5, &[1; 700]), &[&alice()]).unwrap();
    let r = b.get(&record).data;
    assert_eq!(r[v::D_TO..v::D_TO + 32], alice().pubkey().to_bytes());
    assert_eq!(r[S_SIGNERS..S_ENVELOPE], signers_digest(&H, &[alice().pubkey().to_bytes(), payer.to_bytes()].concat()));
}
