// SPDX-License-Identifier: AGPL-3.0-or-later
//! The instructions that only the node's program has (`SolanaLift.Vault.NodeProgram`, `artifacts/vault_node.so` or `LEAN_NODE_VAULT_SO`), beside the Rust program: accounts of written bytes, and the
//! run that reads a one-time signature, by which an account then leaves a frozen vault. Before each instruction that both take, both are given it with something changed.
use super::*;
use dsig_solana_wire::crossing::name_along;
use dsig_solana_wire::ledger_run::{Dg, EMPTY_DATA, GENERATION, KEY_DEPTH, KEY_PATH, RUN_SEED, SHOWN, SIG_CHAINS, SIG_SUM, ZERO, bytes, chain_from, compress, digit_sum, salted, start_of, walk};
use dsig_solana_wire::wind_out;
use dsig_solana_wire::wire::*;

/// The Rust program and the node's.
pub fn both() -> Both {
    let mut b = Both::new();
    let so = std::env::var("LEAN_NODE_VAULT_SO").unwrap_or_else(|_| format!("{}/artifacts/vault_node.so", env!("CARGO_MANIFEST_DIR")));
    b.lean.add_program(PROGRAM, &std::fs::read(so).unwrap()).unwrap();
    b
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) as usize) % n
    }
}

/// Give both `n` instructions that differ from this one in one thing, from the accounts as they are; and then this one, which both take.
fn sent(b: &mut Both, rng: &mut Rng, n: usize, accounts: Vec<AccountMeta>, data: Vec<u8>) -> u64 {
    let was: Vec<(Address, Account)> = accounts.iter().filter(|a| a.pubkey != SYSTEM).map(|a| (a.pubkey, b.get(&a.pubkey))).collect();
    let payer = b.payer.pubkey();
    for _ in 0..n {
        let (mut accounts, mut data, mut at) = (accounts.clone(), data.clone(), was.clone());
        match rng.below(7) {
            0 | 1 => {
                let k = rng.below(data.len().min(80));
                data[k] ^= 1 << rng.below(8);
            }
            2 => {
                let len = data.len();
                data.resize(if rng.below(2) == 0 { 1 + rng.below(len) } else { len + 1 + rng.below(40) }, 0);
            }
            3 => {
                let (x, y) = (rng.below(accounts.len()), rng.below(accounts.len()));
                accounts[x] = accounts[y].clone();
            }
            4 => {
                let x = rng.below(accounts.len());
                accounts[x].is_signer = false;
            }
            5 => {
                let a = &mut at[rng.below(was.len())];
                if a.0 != payer && !a.1.data.is_empty() {
                    let most = if rng.below(2) == 0 { 90 } else { usize::MAX };
                    let k = rng.below(a.1.data.len().min(most));
                    a.1.data[k] ^= 1 << rng.below(8);
                }
            }
            _ => {
                let a = &mut at[rng.below(was.len())];
                if a.0 != payer {
                    a.1.owner = SYSTEM;
                }
            }
        }
        at.into_iter().for_each(|(k, a)| b.put(k, a.owner, a.lamports, a.data));
        let _ = b.send(&[], accounts, data, &[]);
    }
    was.into_iter().for_each(|(k, a)| b.put(k, a.owner, a.lamports, a.data));
    b.send(&[], accounts, data, &[]).unwrap_or_else(|e| panic!("refused by the check {e:?}"))
}

/// `len` bytes that are sealed when `known`: a key's first words.
fn payload(len: usize, known: bool) -> Vec<u8> {
    let mut p: Vec<u8> = (0..len).map(|i| (i * 7 + i / 251) as u8).collect();
    if known {
        p[..4].fill(0xff);
        p[4..12].copy_from_slice(b"SSQROWS1");
    }
    p
}

#[test]
fn bytes_are_written_sealed_and_closed() {
    let (mut b, mut rng) = (both(), Rng(11));
    b.quiet = true;
    let me = b.payer.pubkey();
    // The fewest there may be; one that is not sealed; one that grows three times; and one whose digest takes both halves.
    for (salt, len, known, tries) in [(1u8, 44, true, 40), (2, 1_000, false, 40), (3, 24_004, true, 12), (4, 2_790_004, true, 0)] {
        let (salt, p) = ([salt; 32], payload(len, known));
        let it = at(&[VK_SEED, me.as_ref(), &salt]);
        let begin = |n: usize| [&[OP_INIT_VK][..], &salt, &(n as u32).to_le_bytes()].concat();
        assert!(b.send(&[], vec![by(me), rw(it), ro(SYSTEM)], begin(43), &[]).is_err());
        assert!(b.send(&[], vec![by(me), rw(it), ro(SYSTEM)], begin(MAX_VK_BYTES + 1), &[]).is_err());
        // What somebody sent to the address before counts towards its rent.
        b.put(it, SYSTEM, 5_000, vec![]);
        let begun = sent(&mut b, &mut rng, tries, vec![by(me), rw(it), ro(SYSTEM)], begin(len));
        let mut most = 0;
        // The long one is laid out as its pieces would leave it: there are three thousand.
        if len > 100_000 {
            let mut a = b.get(&it);
            a.data = [&a.data[..VK_WRITTEN], &(len as u32).to_le_bytes(), &p].concat();
            b.put(it, PROGRAM, a.lamports, a.data);
        }
        for (i, c) in p.chunks(900).take_while(|_| len <= 100_000).enumerate() {
            let data = [&[OP_WRITE_VK][..], &(900 * i as u32).to_le_bytes(), c].concat();
            most = most.max(sent(&mut b, &mut rng, if i < 3 { tries } else { 0 }, vec![by(me), rw(it)], data));
        }
        assert_eq!(&b.get(&it).data[VK_HEADER_BYTES..], p);
        let mut sealing = vec![];
        if known {
            while b.get(&it).data[VK_PHASE] != PHASE_FROZEN {
                sealing.push(sent(&mut b, &mut rng, tries, vec![by(me), rw(it)], vec![OP_FREEZE_VK]));
            }
            assert_eq!(b.get(&it).data[VK_DIGEST..VK_PHASE], dsig_solana_wire::keccak::sbf_vk_digest(&H, &p));
            assert!(b.send(&[], vec![by(me), rw(it)], [&[OP_WRITE_VK][..], &0u32.to_le_bytes(), &[1; 9]].concat(), &[]).is_err(), "sealed bytes stay");
        }
        assert!(b.send(&[], vec![by(me), rw(it)], vec![OP_FREEZE_VK], &[]).is_err());
        let closed = sent(&mut b, &mut rng, tries, vec![by(me), rw(it)], vec![OP_CLOSE_VK]);
        assert_eq!(b.get(&it).lamports, 0);
        println!("{len} bytes: begun for {begun} units, a piece for at most {most}, sealed for {sealing:?}, closed for {closed}");
    }
}

/// The generation that the account's key is of.
const OF: u64 = 5;

/// A one-time signature of `m(vk)` by the last key of an account whose other keys nobody made: the account's key, the signature's salt, the values and the path.
fn sign(m: impl Fn(&Dg) -> Dg) -> (Dg, u64, Vec<Dg>, Vec<Dg>) {
    let secrets: Vec<Dg> = (0..SIG_CHAINS as u64).map(|i| compress(&[7, i, 0, 0], &ZERO)).collect();
    let one = chain_from(start_of(OF * GENERATION), &secrets.iter().map(|s| walk(*s, 3)).collect::<Vec<_>>());
    let path: Vec<Dg> = (0..KEY_DEPTH as u64).map(|i| compress(&[9, i, 0, 0], &ZERO)).collect();
    let vk = path.iter().fold(one, |v, s| compress(s, &v));
    let m = m(&vk);
    let salt = (0..).find(|s| digit_sum(&salted(&m, *s)) == SIG_SUM).unwrap();
    let d = salted(&m, salt);
    let shown = secrets.iter().enumerate().map(|(i, s)| walk(*s, d[i / 32] >> (2 * (i % 32)) & 3)).collect();
    (vk, salt, shown, path)
}

/// The run that reads such a signature by the holder of `key`, from its beginning to its end: its account.
fn consenting(b: &mut Both, salt: u64, key: &Dg, vk: &Dg, to: &[u8; 32], (s, shown, path): (u64, &[Dg], &[Dg]), way: &[[u8; 32]]) -> Address {
    let (me, vault) = (b.payer.pubkey(), b.vault);
    let run = at(&[RUN_SEED, vault.as_ref(), me.as_ref(), &salt.to_le_bytes()]);
    let open = [&[v::ESCAPE_CONSENT][..], &salt.to_le_bytes(), &words(&[*key, *vk]), to, &s.to_le_bytes(), &OF.to_le_bytes(), way.as_flattened()].concat();
    b.send(&[], vec![by(me), ro(vault), rw(run), ro(SYSTEM)], open, &[]).unwrap();
    for some in shown.chunks(16) {
        b.send(&[], vec![by(me), rw(run)], [&[v::RUN_ITEMS, SHOWN, some.len() as u8][..], &words(some)].concat(), &[]).unwrap();
    }
    b.send(&[], vec![by(me), rw(run)], [&[v::RUN_ITEMS, KEY_PATH][..], &words(path)].concat(), &[]).unwrap();
    run
}

/// An account of a one-time key, or lamports that wait at the address of one, leave by the run that read their holder's signature, and by no other.
#[test]
fn an_account_of_a_one_time_key_leaves() {
    let (home, floor) = (*out::home().as_array(), None);
    for made in [true, false] {
        let mut rng = Rng(3);
        // The key is not of what it signs, so it is known before.
        let vk = sign(|_| ZERO).0;
        let of = wind_out::Unmade { vk, floor, commitment: [8; 4], number: 11 };
        let key = if made { out::KEY } else { of.address() };
        let record = if made { [key, vk, [5, 9, 0, 0], ZERO, [8; 4], [2, out::HELD, 0, 0]] } else { [key, EMPTY_DATA, [1, out::HELD, 0, 0], ZERO, ZERO, ZERO] };
        let (state, opening) = crossing::state_of(1, &[record]);
        let mut b = out::frozen(&state);
        b.quiet = true;
        let (me, vault, went) = (b.payer.pubkey(), b.vault, out::went(&b, &key));
        let (_, s, shown, path) = sign(|_| wind_out::consent(vault.as_array(), &key, &home));
        let run = consenting(&mut b, 1, &key, &vk, &home, (s, &shown, &path), &[]);
        let elsewhere = [1; 32];
        let (_, s, shown, path) = sign(|_| wind_out::consent(vault.as_array(), &key, &elsewhere));
        let other = consenting(&mut b, 2, &key, &vk, &elsewhere, (s, &shown, &path), &[]);
        let call = |run| if made {
            (vec![by(me), rw(vault), rw(went), rw(out::home()), ro(SYSTEM), ro(run)], [&[v::ESCAPE, wind_out::ONE_TIME][..], &opening[0]].concat())
        } else {
            (vec![by(me), rw(vault), rw(out::places(vault.as_ref(), &key)), rw(went), rw(out::home()), ro(SYSTEM), ro(run)], [&[v::ESCAPE_UNMADE, wind_out::ONE_TIME][..], &opening[0], &of.bytes()].concat())
        };
        let (a, d) = call(other);
        assert!(b.send(&[], a, d, &[]).is_err(), "a consent to another address");
        let (a, d) = call(run);
        let units = sent(&mut b, &mut rng, 60, a.clone(), d.clone());
        assert_eq!(out::has(&b), out::HELD);
        assert!(b.send(&[], a, d, &[]).is_err(), "once");
        println!("an account of a one-time key, {}: {units} units", if made { "made" } else { "not made" });
    }
}

fn words(l: &[Dg]) -> Vec<u8> {
    l.iter().flat_map(|x| bytes(x)).collect()
}

#[test]
fn a_one_time_key_consents() {
    for (way, tries) in [(&[][..], 30), (&[[0x3C; 32]], 10), (&[[0x3C; 32], [0x3D; 32], [0x3E; 32]], 10)] {
        let (mut b, mut rng) = (both(), Rng(5));
        b.quiet = true;
        let (me, vault) = (b.payer.pubkey(), b.vault);
        let (key, to, salt): (Dg, [u8; 32], u64) = ([3, 1, 4, 1], [0xE5; 32], 77);
        let name = name_along(vault.as_array(), way);
        let (vk, s, shown, path) = sign(|_| wind_out::consent(&name, &key, &to));
        let run = at(&[RUN_SEED, vault.as_ref(), me.as_ref(), &salt.to_le_bytes()]);
        let open = |s: u64| [&[v::ESCAPE_CONSENT][..], &salt.to_le_bytes(), &words(&[key, vk]), &to, &s.to_le_bytes(), &OF.to_le_bytes(), way.as_flattened()].concat();
        let opening = vec![by(me), ro(vault), rw(run), ro(SYSTEM)];
        assert!(b.send(&[], opening.clone(), open(s), &[]).is_err(), "the vault lives");
        b.vault_put(v::V_FROZEN, &[1]);
        let opened = sent(&mut b, &mut rng, tries, opening.clone(), open(s));
        assert!(b.send(&[], opening.clone(), open(s), &[]).is_err(), "it is there");
        let values = |l: &[Dg]| [&[v::RUN_ITEMS, SHOWN, l.len() as u8][..], &words(l)].concat();
        let last = [&[v::RUN_ITEMS, KEY_PATH][..], &words(&path)].concat();
        assert!(b.send(&[], vec![by(me), rw(run)], last.clone(), &[]).is_err(), "no value was read");
        let mut most = 0;
        for some in shown.chunks(16) {
            most = most.max(sent(&mut b, &mut rng, tries, vec![by(me), rw(run)], values(some)));
        }
        assert!(b.send(&[], vec![by(me), rw(run)], values(&shown[..1]), &[]).is_err(), "all of them were");
        assert!(b.send(&[], vec![by(me), rw(run)], [&last[..last.len() - 32], &[0; 32]].concat(), &[]).is_err());
        let done = sent(&mut b, &mut rng, tries, vec![by(me), rw(run)], last.clone());
        let r = dsig_solana_wire::ledger_run::Run::read(b.get(&run).data[..].try_into().unwrap()).unwrap();
        let m = wind_out::consent(&name, &key, &to);
        assert!(r.consents(vault.as_array(), &m, &vk) && !r.consents(vault.as_array(), &wind_out::consent(&name, &key, &[1; 32]), &vk));
        assert!(b.send(&[], vec![by(me), rw(run)], last, &[]).is_err());
        let closed = sent(&mut b, &mut rng, tries, vec![by(me), rw(run)], vec![v::RUN_CLOSE]);

        // Values of a signature with another salt: read all the same, and refused at the end.
        b.send(&[], opening, open(s + 1), &[]).unwrap();
        let read = shown.chunks(16).all(|some| b.send(&[], vec![by(me), rw(run)], values(some), &[]).is_ok());
        assert!(read && b.send(&[], vec![by(me), rw(run)], [&[v::RUN_ITEMS, KEY_PATH][..], &words(&path)].concat(), &[]).is_err());
        println!("a consent: opened for {opened} units, sixteen values for at most {most}, the path for {done}, closed for {closed}");
    }
}
