// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stakers in both programs (Lean `SolanaLift.Vault.Stakers`): lives drawn at random of a few stakers who bond, stand behind each other, leave, sign two statements of one number and certify, over
//! epochs that go by. Each instruction is sent to both, those that neither may take too.
use super::*;
use dsig_solana_wire::claim_run::TOKEN;
use dsig_solana_wire::crossing::{MINT_LEN, TOKEN_LEN};
use dsig_solana_wire::finality::{self, Final};
use dsig_solana_wire::samasika::{self as s, Block, EPOCH_SLOTS, Preconf, Staker, Strip};
use super::sealed::{INSTRUCTIONS, signed};

const MINT: Address = Address::new_from_array([0x31; 32]);
const BONDS: Address = Address::new_from_array([0x35; 32]);
const BOUNTY: Address = Address::new_from_array([0x36; 32]);
const PROGRAM_OF_TOKENS: Address = Address::new_from_array(TOKEN);
pub const LEAST: u64 = 100;
const GENESIS: u64 = 100;
const N: usize = 5;

fn token_bytes(owner: &Address, amount: u64) -> Vec<u8> {
    let mut d = vec![0; TOKEN_LEN];
    d[..32].copy_from_slice(MINT.as_ref());
    d[32..64].copy_from_slice(owner.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    d
}

pub struct Call {
    pub before: Vec<Instruction>,
    pub accounts: Vec<AccountMeta>,
    pub data: Vec<u8>,
    pub signer: Option<Keypair>,
}

impl Call {
    fn again(&self) -> Call {
        Call { before: self.before.clone(), accounts: self.accounts.clone(), data: self.data.clone(), signer: self.signer.as_ref().map(|k| k.insecure_clone()) }
    }
    /// The same, with that account to be read only.
    fn reading(&self, key: Address) -> Call {
        let mut c = self.again();
        c.accounts.iter_mut().filter(|a| a.pubkey == key).for_each(|a| a.is_writable = false);
        c
    }
}

pub struct Stakers {
    pub b: Both,
    pub who: Vec<Keypair>,
    now: u64,
}

fn purse(k: &Keypair) -> Address {
    let mut a = k.pubkey().to_bytes();
    a[31] ^= 0x77;
    Address::new_from_array(a)
}

impl Stakers {
    pub fn new() -> Self {
        let mut b = Both::new();
        b.quiet = true;
        let mut vault = b.get(&b.vault);
        s::begin(&mut vault.data);
        vault.data[v::V_STATE] = 7;
        finality::begin(&mut vault.data, &H);
        b.put(b.vault, PROGRAM, 50_000_000, vault.data);
        for (at, x) in [(v::V_GENESIS, GENESIS), (v::V_SLOT_LEN, 1), (v::V_MIN_BOND, LEAST), (v::V_UNBOND_WINDOW, EPOCH_SLOTS / 2), (v::V_LEASE_SLOTS, 10)] {
            b.vault_put(at, &x.to_le_bytes());
        }
        b.vault_put(v::V_MINT, MINT.as_ref());
        b.vault_put(v::V_BOND_ACCOUNT, BONDS.as_ref());
        let mut mint = vec![0; MINT_LEN];
        mint[36..44].copy_from_slice(&1_000_000u64.to_le_bytes());
        mint[45] = 1;
        b.put(MINT, PROGRAM_OF_TOKENS, 10_000_000, mint);
        b.put(BONDS, PROGRAM_OF_TOKENS, 10_000_000, token_bytes(&b.vault, 0));
        b.put(BOUNTY, PROGRAM_OF_TOKENS, 10_000_000, token_bytes(&b.payer.pubkey(), 0));
        let mut who: Vec<Keypair> = (0..N as u8).map(|i| Keypair::new_from_array([90 + i; 32])).collect();
        who.sort_by_key(|k| k.pubkey());
        for k in &who {
            b.put(k.pubkey(), SYSTEM, 10_000_000_000, vec![]);
            b.put(purse(k), PROGRAM_OF_TOKENS, 10_000_000, token_bytes(&k.pubkey(), 100_000));
        }
        let mut t = Stakers { b, who, now: 0 };
        t.pass(GENESIS + 5);
        t
    }

    pub fn pass(&mut self, slots: u64) {
        self.now += slots;
        self.b.clock(self.now, 1_000);
    }

    fn record(&self, k: &[u8]) -> Address {
        at(&[s::STAKER_SEED, self.b.vault.as_ref(), k])
    }
    pub fn of(&self, i: usize) -> Option<Staker> {
        Staker::from_bytes(&self.b.get(&self.record(self.who[i].pubkey().as_ref())).data)
    }
    fn vault(&self) -> Vec<u8> {
        self.b.get(&self.b.vault).data
    }
    fn holder(&self, i: usize) -> Address {
        self.record(&self.of(i).map_or(self.who[i].pubkey().to_bytes(), |x| x.to))
    }
    fn pages(&self, i: usize) -> Vec<AccountMeta> {
        let place = self.of(i).map_or_else(|| s::next_place(&self.vault()).unwrap(), |x| x.place);
        (0..s::PAGES).map(|l| rw(at(&[s::PAGE_SEED, self.b.vault.as_ref(), &[l as u8], &s::page_of(place, l).to_le_bytes()]))).collect()
    }
    fn stood(&self, i: usize) -> Vec<AccountMeta> {
        self.of(i).map_or(vec![], |x| x.stood_behind().map(|b| ro(self.record(&b.to))).collect())
    }

    pub fn bond(&self, i: usize, amount: u64, j: usize) -> Call {
        let k = &self.who[i];
        let vrf = [i as u8 + 1; 32];
        let mut accounts = vec![
            by(k.pubkey()), rw(self.b.vault), rw(self.record(k.pubkey().as_ref())), rw(self.holder(i)), rw(self.record(self.who[j].pubkey().as_ref())), rw(purse(k)), rw(purse(k)), rw(BONDS),
            ro(PROGRAM_OF_TOKENS), ro(SYSTEM),
        ];
        accounts.extend(self.pages(i));
        accounts.extend(self.stood(i));
        Call { before: vec![], accounts, data: [&[v::STAKER_BOND][..], &amount.to_le_bytes(), &vrf, self.who[j].pubkey().as_ref()].concat(), signer: Some(k.insecure_clone()) }
    }
    pub fn unbond(&self, i: usize, amount: u64) -> Call {
        let k = &self.who[i];
        let mut accounts = vec![by(k.pubkey()), rw(self.b.vault), rw(self.record(k.pubkey().as_ref())), rw(self.holder(i))];
        accounts.extend(self.pages(i));
        accounts.extend(self.stood(i));
        Call { before: vec![], accounts, data: [&[v::STAKER_UNBOND][..], &amount.to_le_bytes()].concat(), signer: Some(k.insecure_clone()) }
    }
    pub fn release(&self, i: usize) -> Call {
        let k = &self.who[i];
        let mut accounts = vec![rw(k.pubkey()), rw(self.b.vault), rw(self.record(k.pubkey().as_ref())), rw(purse(k)), rw(BONDS), ro(PROGRAM_OF_TOKENS), self.pages(i).swap_remove(0)];
        accounts.extend(self.stood(i));
        Call { before: vec![], accounts, data: vec![v::STAKER_RELEASE], signer: None }
    }
    /// What `i` signed, shown.
    pub fn slash(&self, i: usize, said: &[Vec<u8>], shown: &[u8]) -> Call {
        let k = &self.who[i];
        let mut accounts = vec![rw(self.b.vault), rw(self.record(k.pubkey().as_ref())), rw(self.holder(i)), rw(BONDS), rw(MINT), rw(BOUNTY), ro(PROGRAM_OF_TOKENS), ro(INSTRUCTIONS)];
        accounts.extend(self.pages(i));
        Call { before: vec![signed_each(&said.iter().map(|m| (k, &m[..])).collect::<Vec<_>>())], accounts, data: [&[v::STAKER_SLASH, 1][..], shown].concat(), signer: None }
    }
    pub fn share(&self, i: usize, guilty: usize) -> Call {
        let of = |i: usize| self.record(self.who[i].pubkey().as_ref());
        let mut accounts = vec![rw(self.b.vault), rw(of(i)), ro(of(guilty)), rw(self.holder(i)), rw(BONDS), rw(MINT), rw(BOUNTY), ro(PROGRAM_OF_TOKENS)];
        accounts.extend(self.pages(i));
        Call { before: vec![], accounts, data: vec![v::STAKER_SHARE], signer: None }
    }
    /// The statement after the last, by those.
    pub fn certify(&self, by: &[usize], f: &Final) -> Call {
        let who: Vec<&Keypair> = by.iter().map(|i| &self.who[*i]).collect();
        let mut accounts = vec![rw(self.b.vault), ro(INSTRUCTIONS)];
        accounts.extend(who.iter().map(|k| ro(self.record(k.pubkey().as_ref()))));
        Call { before: vec![signed(&who, &f.to_bytes())], accounts, data: [&[v::CERTIFY, 1][..], &f.to_bytes()].concat(), signer: None }
    }
    pub fn anew(&self) -> Call {
        Call { before: vec![], accounts: vec![rw(self.b.vault)], data: vec![v::CERTIFY], signer: None }
    }
    /// The same, when the time of the table is over.
    pub fn anew_later(mut self) -> (Self, Call) {
        self.pass(EPOCH_SLOTS);
        let c = self.anew();
        (self, c)
    }
    pub fn last(&self) -> Final {
        finality::last(&self.vault(), self.b.vault.to_bytes())
    }
    pub fn next(&self, slot: u64, digest: u8) -> Option<Final> {
        self.last().then(&H, slot, [digest; 32])
    }
    fn slot(&self) -> u64 {
        self.now - GENESIS
    }

    pub fn send(&mut self, c: Call) -> bool {
        self.b.send(&c.before, c.accounts, c.data, &c.signer.iter().collect::<Vec<_>>()).is_ok()
    }
}

/// Several messages, each by its signer.
fn signed_each(said: &[(&Keypair, &[u8])]) -> Instruction {
    let (mut head, mut body) = (vec![said.len() as u8, 0], vec![]);
    for (k, m) in said {
        let at = 2 + 14 * said.len() + body.len();
        for x in [at, 0xffff, at + 64, 0xffff, at + 96, m.len(), 0xffff] {
            head.extend_from_slice(&(x as u16).to_le_bytes());
        }
        body.extend_from_slice(&[k.sign_message(m).as_ref(), k.pubkey().as_ref(), m].concat());
    }
    Instruction { program_id: Address::new_from_array(dsig_ed25519()), accounts: vec![], data: [head, body].concat() }
}
fn dsig_ed25519() -> [u8; 32] {
    signed(&[], &[]).program_id.to_bytes()
}

fn block(t: &Stakers, slot: u64, digest: u8) -> Vec<u8> {
    Block { instance: t.b.vault.to_bytes(), slot, digest: [digest; 32] }.to_bytes().to_vec()
}
fn promise(t: &Stakers, slot: u64, seq: u64, digest: u8) -> Vec<u8> {
    Preconf { instance: t.b.vault.to_bytes(), slot, seq, digest: [digest; 32] }.to_bytes().to_vec()
}

/// Three stakers, two of them behind the first, whose stakes are in the table of an epoch that began.
pub fn staked() -> Stakers {
    let mut t = Stakers::new();
    for (i, n, j) in [(0, 500, 0), (1, 300, 0), (2, 200, 0), (3, 900, 3)] {
        assert!(t.send(t.bond(i, n, j)), "{i}");
    }
    t.pass(2 * EPOCH_SLOTS);
    t
}

/// The second took all of its stake out, and it has waited.
pub fn left() -> Stakers {
    let mut t = staked();
    assert!(t.send(t.unbond(1, 300)) && !t.send(t.release(1)));
    t.pass(5 * EPOCH_SLOTS);
    t
}
/// A statement that the first and the fourth can make, in the time of a table that has them.
pub fn certifying() -> (Stakers, Call) {
    let mut t = staked();
    t.pass(EPOCH_SLOTS);
    assert!(t.send(t.anew()));
    let c = t.certify(&[0, 3], &t.next(3 * EPOCH_SLOTS - 1, 1).unwrap());
    (t, c)
}
/// The first signed that one, and another of its number.
pub fn twice() -> (Stakers, Call) {
    let (mut t, c) = certifying();
    let (before, f) = (t.last(), t.next(3 * EPOCH_SLOTS - 1, 1).unwrap());
    assert!(t.send(c));
    let two = [f, Final { digest: [9; 32], ..f }].map(|f| f.to_bytes().to_vec());
    let c = t.slash(0, &two, &[&before.to_bytes()[..], &2u64.to_le_bytes()].concat());
    (t, c)
}

#[test]
fn a_statement_by_more_than_two_thirds() {
    let mut t = staked();
    // The table of the first block is that of epoch 0, before anybody had staked.
    assert!(!t.send(t.certify(&[0, 3], &t.next(9, 1).unwrap())));
    t.pass(EPOCH_SLOTS);
    assert!(t.send(t.anew()) && !t.send(t.anew()));
    let f = t.next(3 * EPOCH_SLOTS - 1, 1).unwrap();
    assert!(!t.send(t.certify(&[3], &f)), "900 of 1900");
    assert!(!t.send(t.certify(&[0], &f)), "1000 of 1900");
    assert!(!t.send(t.certify(&[3, 0], &f)) && !t.send(t.certify(&[0, 0], &f)), "in the order of their keys, each once");
    assert!(t.send(t.certify(&[0, 3], &f)));
    assert_eq!(t.last(), f);
    assert!(!t.send(t.certify(&[0, 3], &f)), "once");
    // The first signs another of that number, and is found liable for the table; those behind it pay their share.
    let before = Final::genesis(t.b.vault.to_bytes(), finality::genesis_digest(&H, t.vault()[v::V_STATE..v::V_LAST_BATCH].try_into().unwrap()));
    let two = [f, Final { digest: [9; 32], ..f }].map(|f| f.to_bytes().to_vec());
    let shown = |e: u64| [&before.to_bytes()[..], &e.to_le_bytes()].concat();
    assert!(!t.send(t.slash(0, &two, &shown(1))), "no table that measured it");
    assert!(t.send(t.slash(0, &two, &shown(2))));
    assert!(!t.send(t.slash(0, &two, &shown(2))), "once");
    assert!(!t.send(t.unbond(1, 300)), "it owes");
    assert!(t.send(t.share(1, 0)) && !t.send(t.share(1, 0)) && t.send(t.share(2, 0)));
    // Without the convicted, the fourth has all that is left.
    let g = t.next(3 * EPOCH_SLOTS, 2).unwrap();
    assert!(t.send(t.certify(&[3], &g)));
}

/// Two thirds are not more than two thirds.
#[test]
fn just_two_thirds_are_none() {
    for (n, enough) in [(200, false), (201, true)] {
        let mut t = Stakers::new();
        assert!(t.send(t.bond(0, n, 0)) && t.send(t.bond(3, 100, 3)));
        t.pass(4 * EPOCH_SLOTS);
        assert!(t.send(t.anew()));
        assert_eq!(t.send(t.certify(&[0], &t.next(9, 1).unwrap())), enough);
    }
}

/// A page of the table that is not whole, or is not given to be written, is taken by none of the five that write one; nor is such an account of whom a stake stands behind, where nothing is counted either.
#[test]
fn what_is_written_is_whole_and_given_to_be_written() {
    let of = |t: Stakers, c: fn(&Stakers) -> Call| { let c = c(&t); (t, c) };
    let shared = || { let (mut t, c) = twice(); assert!(t.send(c)); t };
    let cases = [of(staked(), |t| t.bond(1, 300, 3)), of(staked(), |t| t.unbond(1, 300)), of(left(), |t| t.release(1)), twice(), of(shared(), |t| t.share(1, 0))];
    for ((mut t, c), n) in cases.into_iter().zip([4, 4, 1, 4, 4]) {
        let pages: Vec<Address> = c.accounts.iter().map(|a| a.pubkey).filter(|k| t.b.get(k).data.len() == s::PAGE_LEN).collect();
        assert_eq!(pages.len(), n);
        for k in pages {
            let was = t.b.get(&k);
            let [mut long, mut short, mut other] = [(); 3].map(|()| was.data.clone());
            long.push(0);
            short.pop();
            other[0] ^= 1;
            for data in [long, short, other] {
                t.b.put(k, was.owner, was.lamports, data);
                assert!(!t.send(c.again()), "{:?}", c.data[0]);
            }
            t.b.put(k, was.owner, was.lamports, was.data);
            assert!(!t.send(c.reading(k)), "{:?}", c.data[0]);
        }
        assert!(t.send(c));
    }
    let (mut t, c) = of(shared(), |t| t.share(1, 0));
    assert!(!t.send(c.reading(t.holder(1))) && t.send(c));
}

#[test]
fn evidence_of_each_kind() {
    let convicts = |said: fn(&Stakers) -> Vec<Vec<u8>>, shown: &[u8]| {
        let mut t = staked();
        t.b.vault_put(v::V_SEQ, &4u64.to_le_bytes());
        let said = said(&t);
        let c = t.slash(1, &said, shown);
        let r = t.send(c);
        assert_eq!(r, t.of(1).unwrap().convicted);
        r
    };
    assert!(convicts(|t| vec![block(t, 7, 1), block(t, 7, 2)], &[]));
    assert!(!convicts(|t| vec![block(t, 7, 1), block(t, 8, 2)], &[]) && !convicts(|t| vec![block(t, 7, 1), block(t, 7, 1)], &[]));
    assert!(convicts(|t| vec![promise(t, 7, 1, 1), promise(t, 7, 2, 2)], &[]) && convicts(|t| vec![promise(t, 7, 1, 1), promise(t, 8, 1, 2)], &[]));
    assert!(!convicts(|t| vec![promise(t, 7, 1, 1), promise(t, 8, 2, 2)], &[]) && !convicts(|t| vec![promise(t, 7, 1, 1), block(t, 7, 2)], &[]));
    assert!(convicts(|t| vec![promise(t, 7, 3, 1)], &[]), "the batch 3 is another");
    assert!(!convicts(|t| vec![promise(t, 7, 3, 0)], &[]) && !convicts(|t| vec![promise(t, 7, 4, 1)], &[]));
    // A strip that is not the header's, in a tree of eight leaves.
    use dsig_field::binmerkle::{DigestWidth, bin_root_from_path};
    let path: Vec<[u8; 48]> = (0..3).map(|i| [i + 40; 48]).collect();
    let shown = [&[[5; 48]][..], &path].concat().concat();
    for index in [0, 5, 7] {
        let root = bin_root_from_path(DigestWidth::W48, 2, index as usize, [5; 48], &path).unwrap();
        for (leaf, root, wrong) in [([6; 48], root, true), ([5; 48], root, false), ([6; 48], [1; 48], false)] {
            let mut t = staked();
            let said = Strip { instance: t.b.vault.to_bytes(), slot: 7, tree: 2, index, root, leaf }.to_bytes().to_vec();
            assert_eq!(t.send(t.slash(1, &[said], &shown)), wrong);
        }
    }
}

/// Lives at random. `seed` picks one.
fn life(seed: u64, steps: usize) -> [usize; 8] {
    let mut x = seed;
    let mut draw = move |n: u64| {
        x = x.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        (x >> 33) % n
    };
    let mut t = Stakers::new();
    let mut did = [0; 8];
    // Statements that were made after one, with the epoch of the table then.
    let mut made: Vec<(Final, Final, u64)> = vec![];
    for _ in 0..steps {
        let (i, j) = (draw(N as u64) as usize, draw(N as u64) as usize);
        let amount = [0, LEAST - 1, LEAST, 250, 1_000][draw(5) as usize];
        let what = draw(9) as usize;
        let call = match what {
            0 | 8 => t.bond(i, amount, if draw(2) == 0 { i } else { j }),
            1 if t.of(i).is_some() => t.unbond(i, if draw(2) == 0 { t.of(i).unwrap().bonded } else { amount }),
            2 if t.of(i).is_some() => t.release(i),
            3 if t.of(i).is_some() && draw(12) == 0 => {
                let (a, b) = (block(&t, 3, 1), block(&t, 3, 2));
                t.slash(i, &[a, b], &[])
            }
            3 | 4 if t.of(i).is_some() && !made.is_empty() => {
                // Mostly one behind whom another stood in the table of that statement, and has something at risk still: a share of the conviction is then taken.
                let behind = |g: usize, epoch: u64| {
                    let Some(by) = t.of(g).filter(|x| !x.convicted) else { return false };
                    (0..N).filter(|k| *k != g).filter_map(|k| t.of(k)).any(|x| x.at_risk() != Some(0) && x.stood_at(epoch).is_some_and(|b| b.stake != 0 && (b.to, b.since) == (by.key, by.since)))
                };
                let recent = made.len().saturating_sub(8)..made.len();
                let led: Vec<(usize, usize)> = recent.flat_map(|m| (0..N).map(move |g| (m, g))).filter(|(m, g)| behind(*g, made[*m].2)).collect();
                let (m, i) = if led.is_empty() || draw(4) == 0 { (made.len() - 1 - draw(made.len().min(3) as u64) as usize, i) } else { led[draw(led.len() as u64) as usize] };
                let (before, f, epoch) = made[m];
                let two = [f, Final { digest: [0xee; 32], ..f }].map(|f| f.to_bytes().to_vec());
                let c = t.slash(i, &two, &[&before.to_bytes()[..], &epoch.to_le_bytes()].concat());
                if draw(4) == 0 && t.send(c) {
                    did[4] += 1;
                    let shares = (0..N).filter(|k| t.of(*k).is_some()).collect::<Vec<_>>().into_iter().filter(|k| t.send(t.share(*k, i))).count();
                    assert!(shares != 0 || !led.contains(&(m, i)), "whoever stood behind it shares its conviction");
                    did[5] += shares;
                }
                continue;
            }
            5 if t.of(i).is_some() && t.of(j).is_some() => t.share(i, j),
            6 => {
                let Some(f) = t.next(t.slot().saturating_sub(draw(3)), draw(9) as u8) else { continue };
                let who: Vec<usize> = (0..N).filter(|i| t.of(*i).is_some_and(|x| !x.convicted) && draw(8) != 0).collect();
                if who.is_empty() {
                    continue;
                }
                let (c, was) = (t.certify(&who, &f), (t.last(), f, finality::table_epoch(&t.vault())));
                if t.send(c) {
                    made.push(was);
                    did[6] += 1;
                }
                continue;
            }
            7 => {
                t.pass([1, 1_000, EPOCH_SLOTS / 3, EPOCH_SLOTS, 3 * EPOCH_SLOTS][draw(5) as usize]);
                t.anew()
            }
            _ => continue,
        };
        did[what % 8] += usize::from(t.send(call));
    }
    println!("{seed}: bond {}, unbond {}, release {}, slash {}, twice {}, share {}, certify {}, anew {}", did[0], did[1], did[2], did[3], did[4], did[5], did[6], did[7]);
    did
}

macro_rules! lives {
    ($($name:ident $from:literal)*) => {$(
        #[test]
        fn $name() {
            let mut all = [0; 8];
            // Three, and on until each instruction went through in one of them.
            for seed in $from..$from + 10 {
                if seed >= $from + 3 && all.iter().all(|n| *n != 0) {
                    break;
                }
                all.iter_mut().zip(life(seed, 250)).for_each(|(a, b)| *a += b);
            }
            assert!(all.iter().all(|n| *n != 0), "{all:?}");
        }
    )*};
}
lives!(lives_a 1 lives_b 11 lives_c 21 lives_d 31 lives_e 41 lives_f 51);
