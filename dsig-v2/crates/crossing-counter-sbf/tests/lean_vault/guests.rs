// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a program does that runs inside the claims' interpreter and asks the runtime for something: it invokes the System program and the ledger's bridge, by either of the two calls that there are and with
//! the signature of an address of its own, looks for its addresses, moves bytes. And a message in question that stops. Both programs carry each one out, call by call.
//!
//! The interpreter gives a program its accounts in one buffer, as Solana did before `virtual_address_space_adjustments`.
use super::claims::{CLAIMS, Ledger, ROOM, SEALED, Was, bytes, ix, ledger, ledger_at, message, mine, payer, record_of, sealed_as};
use super::*;
use dsig_solana_wire::claim_run::{self as run, dg};
use dsig_solana_wire::ledger_run::{Dg, ZERO, chain_from, compress};

const HEAP: u64 = 3 << 32;
const INPUT: u64 = 4 << 32;
/// What each call is named by.
const INVOKE_C: u32 = 0xa22b_9c85;
const INVOKE_RUST: u32 = 0xd744_9092;
const CREATE_ADDRESS: u32 = 0x9377_323c;
const FIND_ADDRESS: u32 = 0x4850_4a38;
/// Bytes of the data of the program's own account.
const DATA: usize = 256;

/// A program, word by word.
#[derive(Clone, Default)]
struct Code(Vec<u64>);
impl Code {
    fn set(&mut self, r: u8, x: u64) -> &mut Self {
        self.0.extend([ix(0x18, r, 0, 0, x as i32), ix(0, 0, 0, 0, (x >> 32) as i32)]);
        self
    }
    /// `x` at the address `at`, and what is there into `r`; `r` to the address `at`.
    fn put(&mut self, at: u64, x: u64) -> &mut Self {
        self.set(7, x).store(at, 7)
    }
    fn store(&mut self, at: u64, r: u8) -> &mut Self {
        self.set(6, at);
        self.0.push(ix(0x7b, 6, r, 0, 0));
        self
    }
    fn load(&mut self, r: u8, at: u64) -> &mut Self {
        self.set(6, at);
        self.0.push(ix(0x79, r, 6, 0, 0));
        self
    }
    fn call(&mut self, name: u32, args: &[u64]) -> &mut Self {
        for (x, r) in args.iter().zip(1..) {
            self.set(r, *x);
        }
        self.0.push(ix(0x85, 0, 0, 0, name as i32));
        self
    }
    fn end(&self) -> Vec<u64> {
        [&self.0[..], &[ix(0xb7, 0, 0, 0, 0), ix(0x95, 0, 0, 0, 0)]].concat()
    }
}

/// Where account `i` of the instruction begins in its input, by the lengths of their data.
fn account(lens: &[usize], i: usize) -> u64 {
    INPUT + 8 + lens[..i].iter().map(|n| 96 + n.next_multiple_of(8) as u64 + 10_240).sum::<u64>()
}

/// An instruction of another program: which account it is, what it is given (which, whether written, whether it signs), its data, and seeds that sign.
#[derive(Clone)]
struct Invocation {
    to: usize,
    metas: Vec<(usize, bool, bool)>,
    data: Vec<u8>,
    seeds: Vec<Vec<u8>>,
    /// The accounts that the program tells of.
    infos: Vec<usize>,
}

/// Words laid out in the heap, one block after another.
struct Heap(Vec<(u64, u64)>, u64);
impl Heap {
    fn words(&mut self, w: &[u64]) -> u64 {
        let at = self.1;
        self.0.extend(w.iter().zip(0..).map(|(x, i)| (at + 8 * i, *x)));
        self.1 += 8 * w.len() as u64;
        at
    }
    fn bytes(&mut self, b: &[u8]) -> u64 {
        let w: Vec<u64> = b.chunks(8).map(|c| c.iter().rev().fold(0, |w, x| w << 8 | u64::from(*x))).collect();
        self.words(&w)
    }
}

impl Invocation {
    /// What the call finds in the heap and is given, as C lays it out or as Rust does.
    fn laid(&self, rust: bool, lens: &[usize], keys: &[[u8; 32]]) -> (Vec<(u64, u64)>, [u64; 5]) {
        let mut h = Heap(vec![], HEAP);
        let of = |i: usize| account(lens, i);
        let data = h.bytes(&self.data);
        let parts: Vec<u64> = self.seeds.iter().map(|s| h.bytes(s)).collect();
        let list = h.words(&parts.iter().zip(&self.seeds).flat_map(|(at, s)| [*at, s.len() as u64]).collect::<Vec<_>>());
        let signers = h.words(&[list, self.seeds.len() as u64]);
        let n = self.metas.len() as u64;
        let (instruction, infos) = if rust {
            let metas = h.bytes(&self.metas.iter().flat_map(|(i, w, s)| [&keys[*i][..], &[*s as u8, *w as u8][..]].concat()).collect::<Vec<_>>());
            let key: Vec<u64> = keys[self.to].chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
            let instruction = h.words(&[&[metas, n, n, data, self.data.len() as u64, self.data.len() as u64][..], &key].concat());
            let cells: Vec<[u64; 2]> = self.infos.iter().map(|i| [h.words(&[1, 1, 0, of(*i) + 72]), h.words(&[1, 1, 0, of(*i) + 88, lens[*i] as u64])]).collect();
            let infos = self.infos.iter().zip(&cells).flat_map(|(i, c)| [of(*i) + 8, c[0], c[1], of(*i) + 40, u64::MAX, 0x0101]).collect::<Vec<_>>();
            (instruction, h.words(&infos))
        } else {
            let metas = h.words(&self.metas.iter().flat_map(|(i, w, s)| [of(*i) + 8, u64::from(*w) | u64::from(*s) << 8]).collect::<Vec<_>>());
            let instruction = h.words(&[of(self.to) + 8, metas, n, data, self.data.len() as u64]);
            let infos = self.infos.iter().flat_map(|i| [of(*i) + 8, of(*i) + 72, lens[*i] as u64, of(*i) + 88, of(*i) + 40, u64::MAX, 0x0101]).collect::<Vec<_>>();
            (instruction, h.words(&infos))
        };
        assert!(h.1 <= HEAP + ROOM.1 as u64, "the heap is too small");
        (h.0, [instruction, infos, self.infos.len() as u64, signers, u64::from(!self.seeds.is_empty())])
    }
}

/// The address that the seeds give the ledger's program, with the bump that makes it one.
fn own_address(program: &[u8; 32]) -> ([u8; 32], Vec<Vec<u8>>) {
    let (k, bump) = Address::find_program_address(&[b"seed of it", &[7; 32]], &Address::new_from_array(*program));
    (k.to_bytes(), vec![b"seed of it".to_vec(), vec![7; 32], vec![bump]])
}
fn transfer(n: u64) -> Vec<u8> {
    [&2u32.to_le_bytes()[..], &n.to_le_bytes()].concat()
}
/// The ledger's program in [`ledger`].
const PROGRAM_OF_IT: [u8; 32] = [88; 32];

/// The keys of the message: who pays, the program's own account at an address of its seeds, the System program, the bridge and the program.
fn keys() -> [[u8; 32]; 5] {
    [payer().pubkey().to_bytes(), own_address(&PROGRAM_OF_IT).0, [0; 32], run::BRIDGE, PROGRAM_OF_IT]
}
const LENS: [usize; 4] = [0, DATA, 0, 0];

/// Run the program in a message that gives it the first four accounts.
fn ran(version: u64, code: &[u64], units: u32, quiet: bool) -> Option<usize> {
    let mut l = ledger(version, 0, code, b"");
    l.b.quiet = quiet;
    let m = message(&l.chain, 1, 3, &keys(), &[(4, vec![0, 1, 2, 3], vec![1, 2, 3])]);
    assert_eq!(l.program, PROGRAM_OF_IT);
    l.show(&m, &[Was::purse(10_000_000), Was::of(l.program, 5_000_000, vec![9; DATA])], &[&payer()], false, units)
}

/// The invocation, then what the program finds of its two accounts, written into its own.
fn invoking(i: &Invocation, rust: bool, change: impl FnOnce(&mut Vec<(u64, u64)>, &mut [u64; 5])) -> Vec<u64> {
    let (mut words, mut args) = i.laid(rust, &LENS, &keys());
    change(&mut words, &mut args);
    let mut c = Code::default();
    for (at, x) in &words {
        c.put(*at, *x);
    }
    c.call(if rust { INVOKE_RUST } else { INVOKE_C }, &args);
    let own = account(&LENS, 1);
    c.store(own + 88, 0).load(4, account(&LENS, 0) + 72).store(own + 96, 4).load(4, own + 72).store(own + 104, 4);
    c.end()
}

fn invocations() -> Vec<(Invocation, bool)> {
    let seeds = own_address(&PROGRAM_OF_IT).1;
    let base = Invocation { to: 2, metas: vec![(0, true, true), (1, true, false)], data: transfer(12_345), seeds: vec![], infos: vec![0, 1, 2] };
    let exit = [&[1][..], &700u64.to_le_bytes(), &[9; 32]].concat();
    vec![
        (base.clone(), true),
        // Its own address signs beside.
        (Invocation { metas: vec![(0, true, true), (1, true, true)], seeds: seeds.clone(), ..base.clone() }, true),
        (Invocation { data: transfer(0), infos: vec![1, 0], ..base.clone() }, true),
        // Lamports leave the ledger by an instruction of the message and not by a program's: the bridge takes accounts from programs, and nothing else.
        (Invocation { to: 3, metas: vec![(0, true, true)], data: exit, infos: vec![0], ..base.clone() }, false),
        // Its address, which nobody signs for; other seeds; more than there is; an account that it does not tell of; one that no transfer goes out of; no instruction of either.
        (Invocation { metas: vec![(0, true, true), (1, true, true)], ..base.clone() }, false),
        (Invocation { metas: vec![(0, true, true), (1, true, true)], seeds: seeds[..2].to_vec(), ..base.clone() }, false),
        (Invocation { data: transfer(20_000_000), ..base.clone() }, false),
        (Invocation { infos: vec![0], ..base.clone() }, false),
        (Invocation { metas: vec![(1, true, true), (0, true, false)], seeds, ..base.clone() }, false),
        (Invocation { data: vec![200; 12], ..base.clone() }, false),
        (Invocation { to: 0, ..base }, false),
    ]
}

#[test]
fn a_program_invokes_another() {
    for (n, (i, goes)) in invocations().iter().enumerate() {
        for rust in [false, true] {
            for version in [0, 3] {
                let r = ran(version, &invoking(i, rust, |_, _| ()), 1_300_000, false);
                assert_eq!(r.is_some(), *goes, "invocation {n}, rust {rust}, version {version}");
            }
        }
    }
}

/// A program gives its account to the bridge, to go home: it came down, and the address that the program signs with for this says so.
#[test]
fn a_program_sends_its_account_away() {
    use dsig_solana_wire::crossing::{SIGNER_SEED, TAKE};
    let (signer, bump) = Address::find_program_address(&[SIGNER_SEED], &Address::new_from_array(PROGRAM_OF_IT));
    let keys = [payer().pubkey().to_bytes(), own_address(&PROGRAM_OF_IT).0, signer.to_bytes(), run::BRIDGE, PROGRAM_OF_IT];
    // As the instruction has them: its account, who signs, the bridge.
    let (given, lens) = ([keys[1], keys[2], keys[3]], [DATA, 0, 0]);
    let sends = Invocation {
        to: 2,
        metas: vec![(0, true, false), (1, false, true), (2, false, false), (2, false, false), (2, false, false)],
        data: vec![TAKE, bump],
        seeds: vec![SIGNER_SEED.to_vec(), vec![bump]],
        infos: vec![0, 1],
    };
    let down = Was { mark: 8, room: DATA + 64, ..Was::of(PROGRAM_OF_IT, 5_000_000, vec![9; DATA]) };
    for rust in [false, true] {
        for (name, i, own, asks, goes) in [
            ("it goes", sends.clone(), down.clone(), bump, true),
            ("it is of this ledger", sends.clone(), Was { mark: 0, ..down.clone() }, bump, false),
            ("nobody signs", Invocation { metas: vec![(0, true, false), (1, false, false), (2, false, false), (2, false, false), (2, false, false)], ..sends.clone() }, down.clone(), bump, false),
            ("another bump", Invocation { data: vec![TAKE, bump ^ 1], ..sends.clone() }, down.clone(), bump, false),
            ("the message names another signer", sends.clone(), down.clone(), bump ^ 1, false),
            // Fewer lamports than the rent asks for, but those that it came with.
            ("it came with few lamports", sends.clone(), Was { lamports: 900_000, ..down.clone() }, bump, true),
        ] {
            let (words, args) = i.laid(rust, &lens, &given);
            let mut c = Code::default();
            for (at, x) in &words {
                c.put(*at, *x);
            }
            c.call(if rust { INVOKE_RUST } else { INVOKE_C }, &args);
            let mut l = ledger(3, 0, &c.end(), b"");
            let m = message(&l.chain, 1, 3, &keys, &[(4, vec![1, 2, 3], [&b"SSQcross\0"[..], &[asks]].concat())]);
            assert_eq!(l.show(&m, &[Was::purse(10_000_000), own, Was::nobody()], &[&payer()], false, 1_300_000).is_some(), goes, "{name}, rust {rust}");
        }
    }
}

/// One bit of what is laid out for the call, or of what it is given, is another.
#[test]
fn an_invocation_with_a_change() {
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut below = move |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed >> 20) as usize % n
    };
    let all: Vec<Invocation> = invocations().into_iter().filter(|x| x.1).map(|x| x.0).collect();
    let (mut done, mut stopped) = (0, 0);
    for round in 0..160 {
        let code = invoking(&all[round % all.len()], round & 1 == 1, |words, args| {
            let bit = 1u64 << [0, 1, 3, 4, 8, 32, 33, below(64)][below(8)];
            if below(5) == 0 { args[below(5)] ^= bit } else { let k = below(words.len()); words[k].1 ^= bit }
        });
        if ran([0, 3][round / 2 % 2], &code, 1_300_000, true).is_some() { done += 1 } else { stopped += 1 }
    }
    println!("{done} came to their end, {stopped} did not");
    assert!(done > 0 && stopped > 0);
}

#[test]
fn a_program_looks_for_its_address() {
    let own = account(&LENS, 1) + 88;
    let seeds = own_address(&PROGRAM_OF_IT).1;
    // By how many of the seeds, and by which call; and where there is no address of these.
    for (name, n, long) in [(FIND_ADDRESS, 2, false), (FIND_ADDRESS, 0, false), (CREATE_ADDRESS, 3, false), (CREATE_ADDRESS, 2, false), (CREATE_ADDRESS, 1, false), (FIND_ADDRESS, 2, true)] {
        let mut h = Heap(vec![], HEAP);
        let parts: Vec<u64> = seeds[..n].iter().map(|s| h.bytes(s)).collect();
        let list = h.words(&parts.iter().zip(&seeds).flat_map(|(at, s)| [*at, if long { 33 } else { s.len() as u64 }]).collect::<Vec<_>>());
        let program = h.bytes(&PROGRAM_OF_IT);
        let mut c = Code::default();
        for (at, x) in &h.0 {
            c.put(*at, *x);
        }
        c.call(name, &[list, n as u64, program, own + 8, own + 48]).store(own, 0);
        // Its last piece of work, the digests of two accounts, is one of 92,400 units: with fewer a call it does not end.
        for units in [1_300_000, 160_000, 110_000] {
            assert_eq!(ran(3, &c.end(), units, units != 1_300_000).is_some(), !long, "{name:x} {n} {units}");
        }
    }
}

#[test]
fn a_program_moves_bytes() {
    let own = account(&LENS, 1) + 88;
    let (copy, slide, fill, compare) = (0x717c_c4a3, 0x4343_71f8, 0x3770_fb22, 0x5fdc_de31);
    let calls: Vec<(u32, Vec<u64>, bool)> = vec![
        (copy, vec![own + 8, HEAP, 61], true),
        (copy, vec![own + 8, own + 40, 32], true),
        (copy, vec![own + 8, own + 39, 32], false),
        (slide, vec![own + 11, own + 8, 45], true),
        (slide, vec![own + 8, own + 11, 45], true),
        (fill, vec![own + 8, 0x1ab, 45], true),
        (fill, vec![own + 8, 1, 0], true),
        // Past the room of its account is the next one, in the same buffer; and past them all is nothing.
        (fill, vec![own + DATA as u64 + 10_240, 1, 9], true),
        (fill, vec![own + (1 << 20), 1, 9], false),
        (compare, vec![HEAP, HEAP + 8, 24, own + 8], true),
        (compare, vec![HEAP, HEAP, 24, own + 8], true),
        (compare, vec![HEAP, HEAP + 8, 24, own + 9], false),
        // The rent, all of it and a part; how deep the call is; how many units are left.
        (0xbf71_88f6, vec![own + 8], true),
        (0xbf71_88f6, vec![own + 9], false),
        (0x8553_2d94, vec![], true),
        (0x5c2a_3178, vec![1, 2, 3, 4, 5], true),
        // Not among those that the ledger has.
        (0x11f4_9d86, vec![HEAP, 1, own + 8], false),
    ];
    for (name, args, goes) in calls {
        let mut c = Code::default();
        for i in 0..16u64 {
            c.put(HEAP + 8 * i, 0x0101_0101_0101_0101 * (i + 1) ^ i << 40);
        }
        c.call(name, &args).store(own, 0);
        assert_eq!(ran(3, &c.end(), 1_300_000, false).is_some(), goes, "{name:x} {args:x?}");
    }
}

/// A message in question is carried out on the accounts that paths open, and stops; and one that does not stop is no such entry. The program ends well or with an error, or the message asks the bridge for lamports, more than
/// there are or a few.
#[test]
fn a_message_stops() {
    use dsig_solana_wire::claim_run::stuck::STOPS;
    use dsig_solana_wire::places::{climb, digit, place};
    let me = payer().pubkey().to_bytes();
    let (sent, siblings) = (9_000_000u64, (0..32u64).map(|l| [l + 3; 4]).collect::<Vec<Dg>>());
    // Nobody has an account at the payer's place.
    let accounts = climb::<()>(digit(&place(&dg(&me)), 0), ZERO, |l| Ok(siblings[l])).unwrap();
    let [done, registry]: [Dg; 2] = [[5, 6, 7, 8], [9, 10, 11, 12]];
    let counters = [100u64, 200, 3, 42, 5];
    let root = chain_from(ZERO, &[chain_from(ZERO, &[accounts, done, [counters[1], counters[2], 0, 0]]), registry, [counters[0], counters[3], counters[4], 0]]);
    let stops: Vec<u64> = vec![ix(0xb7, 0, 0, 0, 1), ix(0x95, 0, 0, 0, 0)];
    let goes: Vec<u64> = vec![ix(0xb7, 0, 0, 0, 0), ix(0x95, 0, 0, 0, 0)];
    for (code, amount, stuck) in [(&stops, 0u64, true), (&goes, 0, false), (&goes, 50_000_000, true), (&goes, 1_000, false)] {
        let mut l: Ledger = ledger(3, 0, code, b"");
        let ixs = if amount == 0 { (2, vec![0], vec![1, 2, 3]) } else { (1, vec![0], [&[1][..], &amount.to_le_bytes(), &[9; 32]].concat()) };
        let m = message(&l.chain, 1, 2, &[me, run::BRIDGE, l.program], &[ixs]);
        // The payer's image: there is none.
        let image = bytes(&[0; 9]);
        for (at, part) in [(0, &m), (run::data_at(ROOM.0, ROOM.1), &image)] {
            l.b.send(&[], mine(&l.b), [&[v::CLAIMS_WRITE][..], &(at as u32).to_le_bytes(), part].concat(), &[]).unwrap();
        }
        let salt = v::message_salt(&m);
        let begin = [&(m.len() as u16).to_le_bytes()[..], &(image.len() as u32).to_le_bytes(), &counters[3].to_le_bytes()].concat();
        let state = [&bytes(&[accounts, done, registry].concat())[..], &bytes(&counters)].concat();
        let ask = |slot_ok: bool| {
            let mut s = state.clone();
            s[96 + 24] ^= !slot_ok as u8;
            [&[v::CLAIMS_STUCK][..], &s, &me, &sent.to_le_bytes(), &bytes(&salt), &[STOPS], &begin].concat()
        };
        assert!(l.b.send(&[], mine(&l.b), ask(false), &[]).is_err());
        l.b.send(&[], mine(&l.b), ask(true), &[]).unwrap();
        // Before its accounts are opened there is nothing to go on with, and only their own paths open them.
        let was = l.b.get(&CLAIMS);
        l.b.send(&[], mine(&l.b), [&[v::CLAIMS_GO][..], &1_300_000u32.to_le_bytes()].concat(), &[]).unwrap();
        assert!(l.b.get(&CLAIMS) == was, "it was carried out on accounts that nobody opened");
        let path = |s: &[Dg]| [&[v::CLAIMS_OPENED, 0][..], &1u64.to_le_bytes(), &bytes(&s.concat())].concat();
        let mut other = siblings.clone();
        other[17][2] ^= 1;
        assert!(l.b.send(&[], mine(&l.b), path(&other), &[]).is_err());
        l.b.send(&[], mine(&l.b), path(&siblings), &[]).unwrap();
        let before = dg(&l.b.get(&CLAIMS).data[13 * 8..13 * 8 + 32]);
        assert_eq!(l.go(1_300_000).is_some(), stuck, "{amount}");
        let after = dg(&l.b.get(&CLAIMS).data[13 * 8..13 * 8 + 32]);
        let claim = chain_from(ZERO, &[root, dg(&me), salt, [11, sent, 1, 0]]);
        assert_eq!(after, if stuck { compress(&before, &claim) } else { before });
    }
}

/// Both kinds of occupied leaf use the whole address. A completed transaction is a set
/// element, whereas an account commits to six blocks. The deepest siblings come first.
#[test]
fn a_stuck_entry_opens_both_trees() {
    use dsig_solana_wire::claim_run::stuck::{BLOCKED, DONE, TAKEN};
    use dsig_solana_wire::places::{element, found, place};
    let mut l = ledger(3, 0, &[ix(0xb7, 0, 0, 0, 0), ix(0x95, 0, 0, 0, 0)], b"");
    let me = payer().pubkey().to_bytes();
    let m = message(&l.chain, 1, 2, &[me, run::BRIDGE, l.program], &[(2, vec![0], vec![1, 2, 3])]);
    l.b.send(&[], mine(&l.b), [&[v::CLAIMS_WRITE][..], &[0; 4], &m].concat(), &[]).unwrap();
    let salt = v::message_salt(&m);
    // No exits, and the payer is the only writable account.
    let tx = compress(&compress(&ZERO, &compress(&salt, &ZERO)), &dg(&me));
    let rec = [dg(&me), [7; 4], [5, 0, 0, 0], ZERO, [8; 4], ZERO];
    let siblings: Vec<Dg> = (0..64).map(|i| [i + 1; 4]).collect();
    let root = |key: Dg, leaf| {
        let mut it = siblings.iter();
        found::<()>(&place(&key), leaf, 2, || Ok(*it.next().unwrap())).unwrap()
    };
    let state = bytes(&[root(dg(&me), chain_from(ZERO, &rec)), root(tx, element(&tx)), ZERO].concat());
    let len = (m.len() as u16).to_le_bytes();
    for why in [TAKEN, BLOCKED, DONE] {
        let mut d = [&[v::CLAIMS_STUCK][..], &state, &bytes(&[100, 200, 3, 42, 5]), &me, &9u64.to_le_bytes(), &bytes(&salt), &[why]].concat();
        if why != TAKEN {
            d.extend(len);
        }
        if why == BLOCKED {
            d.push(0);
        }
        if why != DONE {
            d.extend(bytes(&rec.concat()));
        }
        let count = d.len();
        d.extend(2u64.to_le_bytes());
        d.extend(bytes(&siblings.concat()));
        for at in [count, count + 8, count + 8 + 1024] {
            let mut bad = d.clone();
            bad[at] ^= 1;
            assert!(l.b.send(&[], mine(&l.b), bad, &[]).is_err());
        }
        l.b.send(&[], mine(&l.b), d, &[]).unwrap();
    }
}

/// Build a valid deployable sBPF v0 ELF whose `.text` begins at `sh_addr = sh_offset = 0x120`
/// (matching `spl_token.so`, so `text_vaddr = 0x1_0000_0120`) and executes an indirect `callx`
/// (`0x8d`) to `0x1_0000_0120 + 8 * 8 = 0x1_0000_0160` (slot 8). Slot 8 adds the instruction's
/// amount byte (`ix_data[1]`, 42) from `src` (account 0) to `dst` (account 1) and returns `0`,
/// while slot `8 + 0x120 / 8 = 44` (where hardcoded `0x1_0000_0000` lands) is a decoy returning `42`.
fn build_v0_callx_offset_elf() -> (Vec<u8>, Vec<u64>, Vec<u8>) {
    let lddw = |dst: u8, v: u64| [ix(0x18, dst, 0, 0, v as u32 as i32), ix(0, 0, 0, 0, (v >> 32) as i32)];
    let [lddw_lo, lddw_hi] = lddw(4, 0x1_0000_0120 + 8 * 8);
    // Input buffer with 2 accounts of 165-byte data each (legacy layout, 10240-byte padding):
    //   acc 0 (SRC): header at +8, data at +96, amount u64 at +160 (96 + 64)
    //   acc 1 (DST): header at +8 + (88 + 168 + 10240 + 8) = +10512, data at +10600, amount at +10664
    //   ix_data len at +8 + 2 * 10504 = +21016, ix_data[0] at +21024, ix_data[1] at +21025
    let mut slots: Vec<u64> = vec![
        ix(0xbf, 2, 1, 0, 0),       // 0: r2 = input
        ix(0x07, 2, 0, 0, 21025),   // 1: r2 = &ix_data[1] (amount byte = 42)
        ix(0x71, 3, 2, 0, 0),       // 2: r3 = *(u8*)r2
        lddw_lo,                    // 3: r4 = 0x1_0000_0160 (slot 8 under text_vaddr=0x1_0000_0120)
        lddw_hi,                    // 4
        ix(0x8d, 0, 0, 0, 4),       // 5: v0 callx imm=4 (r4) -> slot 8 (or decoy slot 44 at 0x1_0000_0000)
        ix(0x95, 0, 0, 0, 0),       // 6: exit
        ix(0xb7, 0, 0, 0, 99),      // 7: filler
        // Slot 8..17: honest target at 0x1_0000_0160
        ix(0x79, 5, 1, 160, 0),     // 8: r5 = SRC.amount
        ix(0x1f, 5, 3, 0, 0),       // 9: r5 -= r3
        ix(0x7b, 1, 5, 160, 0),     // 10: SRC.amount = r5
        ix(0xbf, 2, 1, 0, 0),       // 11: r2 = input
        ix(0x07, 2, 0, 0, 10664),   // 12: r2 = &DST.amount
        ix(0x79, 5, 2, 0, 0),       // 13: r5 = DST.amount
        ix(0x0f, 5, 3, 0, 0),       // 14: r5 += r3
        ix(0x7b, 2, 5, 0, 0),       // 15: DST.amount = r5
        ix(0xb7, 0, 0, 0, 0),       // 16: r0 = 0
        ix(0x95, 0, 0, 0, 0),       // 17: return to slot 6
    ];
    while slots.len() < 44 {
        slots.push(ix(0xb7, 0, 0, 0, 99));
    }
    // Slot 44..45: decoy at pc = 8 + 0x120 / 8 = 44 (reached if text_vaddr were hardcoded 0x1_0000_0000).
    slots.push(ix(0xb7, 0, 0, 0, 42));
    slots.push(ix(0x95, 0, 0, 0, 0));
    assert_eq!(slots.len(), 46);

    let text_off: u64 = 0x120;
    let text_len: u64 = (slots.len() * 8) as u64;
    let shstrtab: &[u8] = b"\0.text\0.shstrtab\0";
    let shstr_off = text_off + text_len;
    let shoff = (shstr_off + shstrtab.len() as u64).next_multiple_of(8);

    let mut elf = vec![0u8; 64];
    elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&247u16.to_le_bytes()); // EM_BPF
    elf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    elf[24..32].copy_from_slice(&text_off.to_le_bytes()); // e_entry = 0x120
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    elf[40..48].copy_from_slice(&shoff.to_le_bytes()); // e_shoff
    elf[48..52].copy_from_slice(&0u32.to_le_bytes()); // e_flags = SBPF v0
    elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    elf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum
    elf[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
    elf[60..62].copy_from_slice(&3u16.to_le_bytes()); // e_shnum
    elf[62..64].copy_from_slice(&2u16.to_le_bytes()); // e_shstrndx

    // Program header 0: PT_LOAD (PF_R | PF_X) at 0x120
    elf.extend_from_slice(&1u32.to_le_bytes());
    elf.extend_from_slice(&5u32.to_le_bytes());
    elf.extend_from_slice(&text_off.to_le_bytes());
    elf.extend_from_slice(&text_off.to_le_bytes());
    elf.extend_from_slice(&text_off.to_le_bytes());
    elf.extend_from_slice(&text_len.to_le_bytes());
    elf.extend_from_slice(&text_len.to_le_bytes());
    elf.extend_from_slice(&4096u64.to_le_bytes());
    assert_eq!(elf.len(), 120);
    elf.resize(text_off as usize, 0);
    for &w in &slots {
        elf.extend_from_slice(&w.to_le_bytes());
    }
    let ro = elf[..(text_off + text_len) as usize].to_vec();
    elf.extend_from_slice(shstrtab);
    elf.resize(shoff as usize, 0);

    // Section 0: SHT_NULL
    elf.extend_from_slice(&[0u8; 64]);
    // Section 1: .text (sh_addr = sh_offset = 0x120)
    elf.extend_from_slice(&1u32.to_le_bytes());
    elf.extend_from_slice(&1u32.to_le_bytes());
    elf.extend_from_slice(&6u64.to_le_bytes());
    elf.extend_from_slice(&text_off.to_le_bytes());
    elf.extend_from_slice(&text_off.to_le_bytes());
    elf.extend_from_slice(&text_len.to_le_bytes());
    elf.extend_from_slice(&0u32.to_le_bytes());
    elf.extend_from_slice(&0u32.to_le_bytes());
    elf.extend_from_slice(&8u64.to_le_bytes());
    elf.extend_from_slice(&0u64.to_le_bytes());
    // Section 2: .shstrtab
    elf.extend_from_slice(&7u32.to_le_bytes());
    elf.extend_from_slice(&3u32.to_le_bytes());
    elf.extend_from_slice(&0u64.to_le_bytes());
    elf.extend_from_slice(&0u64.to_le_bytes());
    elf.extend_from_slice(&shstr_off.to_le_bytes());
    elf.extend_from_slice(&(shstrtab.len() as u64).to_le_bytes());
    elf.extend_from_slice(&0u32.to_le_bytes());
    elf.extend_from_slice(&0u32.to_le_bytes());
    elf.extend_from_slice(&1u64.to_le_bytes());
    elf.extend_from_slice(&0u64.to_le_bytes());
    (elf, slots, ro)
}

/// A v0 program whose `.text` begins at `0x1_0000_0120` executes `callx` to slot 8 on Agave LiteSVM,
/// in Rust `solana_squared_sbf.so`, and in Lean `vault_handlers.so` — producing identical writes,
/// refusing invalid `text_vaddr` headers, failing when sealed with the old `0x1_0000_0000` constant
/// (jumping into decoy slot 44), and refusing to prove `STOPS` on a posted call that runs on Solana.
#[test]
fn v0_callx_with_nonzero_text_offset_matches_solana_and_is_not_stuck() {
    use dsig_solana_wire::claim_run::stuck::STOPS;
    use dsig_solana_wire::places::{climb, digit, place};

    let (elf_bytes, code, ro) = build_v0_callx_offset_elf();
    let prog_pk = Address::new_from_array(PROGRAM_OF_IT);
    let src_key = [0x55u8; 32];
    let dst_key = [0x66u8; 32];
    let src_pk = Address::new_from_array(src_key);
    let dst_pk = Address::new_from_array(dst_key);
    let me_kp = payer();
    let me = me_kp.pubkey().to_bytes();

    let make_data = |amount: u64| {
        let mut d = vec![0u8; 165];
        d[64..72].copy_from_slice(&amount.to_le_bytes());
        d[108] = 1;
        d
    };
    let ix_data = vec![12u8, 42u8];

    // 1. Real Solana runtime (Agave LiteSVM, legacy buffer layout): callx lands at slot 8 (1000->958, 0->42).
    let mut features = LiteSVM::mainnet_feature_set();
    LAYOUT.iter().for_each(|f| features.deactivate(f));
    let mut svm = LiteSVM::new().with_feature_set(features).with_builtins().with_sigverify(true);
    svm.add_program(prog_pk, &elf_bytes).expect("Agave loads v0 0x120 callx ELF");
    svm.airdrop(&me_kp.pubkey(), 10_000_000_000).unwrap();
    for (pk, amt) in [(src_pk, 1000u64), (dst_pk, 0u64)] {
        svm.set_account(pk, Account { lamports: 5_000_000, data: make_data(amt), owner: prog_pk, executable: false, rent_epoch: u64::MAX }).unwrap();
    }
    let svm_ix = Instruction {
        program_id: prog_pk,
        accounts: vec![AccountMeta::new(src_pk, false), AccountMeta::new(dst_pk, false)],
        data: ix_data.clone(),
    };
    svm.send_transaction(Transaction::new_signed_with_payer(&[svm_ix], Some(&me_kp.pubkey()), &[&me_kp], svm.latest_blockhash()))
        .expect("Agave executes slot 8");
    let svm_src = svm.get_account(&src_pk).unwrap().data;
    let svm_dst = svm.get_account(&dst_pk).unwrap().data;
    assert_eq!(&svm_src[64..72], &958u64.to_le_bytes());
    assert_eq!(&svm_dst[64..72], &42u64.to_le_bytes());

    // 2. Both Rust `solana_squared_sbf.so` and Lean `vault_handlers.so` execute slot 8 identically with `text_vaddr = 0x1_0000_0120`.
    let text_vaddr = 0x1_0000_0120u64;
    let mut l = ledger_at(0, 0, text_vaddr, &code, &ro);
    let m = message(&l.chain, 1, 1, &[me, src_key, dst_key, l.program], &[(3, vec![1, 2], ix_data.clone())]);
    let was = [
        Was::purse(10_000_000),
        Was::of(l.program, 5_000_000, make_data(1000)),
        Was::of(l.program, 5_000_000, make_data(0)),
    ];
    let calls = l.show(&m, &was, &[&me_kp], false, 1_300_000).expect("both SBF programs succeed at slot 8");
    assert!(calls >= 1);
    // Verify the exact post-execution bytes of SRC and DST inside the claims account's memory match Agave bit-for-bit.
    let claims_data = l.b.get(&CLAIMS).data;
    let mem = &claims_data[run::HEAD..];
    let img_base = run::data_at(ROOM.0, ROOM.1);
    let src_off = img_base + run::IMAGE_HEAD + run::IMAGE_HEAD;
    let dst_off = src_off + 168 + run::IMAGE_HEAD;
    assert_eq!(&mem[src_off..src_off + 165], &svm_src[..]);
    assert_eq!(&mem[dst_off..dst_off + 165], &svm_dst[..]);

    // 3. Control: sealing with the old hardcoded `0x1_0000_0000` jumps 36 slots too far into decoy slot 44 (exit 42 -> fails).
    let mut wrong = ledger_at(0, 0, run::TEXT_BASE, &code, &ro);
    let m_wrong = message(&wrong.chain, 1, 1, &[me, src_key, dst_key, wrong.program], &[(3, vec![1, 2], ix_data.clone())]);
    assert!(wrong.show(&m_wrong, &was, &[&me_kp], false, 1_300_000).is_none(), "old 0x1_0000_0000 must hit decoy slot 44 and fail");
    assert_ne!(l.chain, wrong.chain, "text_vaddr must change the ledger chain digest");

    // 4. Header bounds checks on `text_vaddr` in both Rust and Lean (`CLAIMS_PROGRAM` rejects invalid headers).
    for (ver, bad_vaddr) in [
        (3u64, 0x1_0000_0120u64),              // v3 requires exact 0x1_0000_0000
        (0u64, 0x0_ffff_fff8u64),              // below TEXT_BASE
        (0u64, 0x1_0000_0121u64),              // off + 8 * slots > ro.len() by 1 byte
        (0u64, u64::MAX),                      // overflow guard
    ] {
        let mut b = Both::new();
        let s_dig = sealed_as(&mut b, SEALED, &PROGRAM_OF_IT, ver, 0, bad_vaddr, &code, &ro);
        let rec = record_of(&s_dig);
        let accts = vec![by(b.payer.pubkey()), AccountMeta::new_readonly(SEALED, false), rw(rec), AccountMeta::new_readonly(SYSTEM, false)];
        assert!(b.send(&[], accts, [&[v::CLAIMS_PROGRAM][..], &1_300_000u32.to_le_bytes()].concat(), &[]).is_err(), "ver={ver} vaddr={bad_vaddr:#x}");
    }

    // 5. STOPS control: a posted call executing this good 0x120 v0+callx message MUST NOT be provable as STOPS!
    // Build a 1-account test (SRC = payer's own program account or single-program call that succeeds at slot 8) through CLAIMS_STUCK(STOPS).
    let single_src_code: Vec<u64> = {
        let [lo, hi] = [ix(0x18, 4, 0, 0, (0x1_0000_0120u64 + 8 * 8) as u32 as i32), ix(0, 0, 0, 0, ((0x1_0000_0120u64 + 8 * 8) >> 32) as i32)];
        let mut c = vec![
            lo, hi,
            ix(0x8d, 0, 0, 0, 4), // callx r4 -> slot 8 (or decoy slot 44 under old 0x1_0000_0000)
            ix(0x95, 0, 0, 0, 0),
            ix(0xb7, 0, 0, 0, 99), ix(0xb7, 0, 0, 0, 99), ix(0xb7, 0, 0, 0, 99), ix(0xb7, 0, 0, 0, 99),
            // Slot 8: honest target returns 0
            ix(0xb7, 0, 0, 0, 0),
            ix(0x95, 0, 0, 0, 0),
        ];
        while c.len() < 44 {
            c.push(ix(0xb7, 0, 0, 0, 99));
        }
        // Slot 44: decoy returns 42 (stuck!)
        c.push(ix(0xb7, 0, 0, 0, 42));
        c.push(ix(0x95, 0, 0, 0, 0));
        c
    };
    let mut single_ro = vec![0u8; 0x120];
    for &w in &single_src_code {
        single_ro.extend_from_slice(&w.to_le_bytes());
    }
    let siblings: Vec<Dg> = (0..32u64).map(|k| [k + 3; 4]).collect();
    let accounts_root = climb::<()>(digit(&place(&dg(&me)), 0), ZERO, |k| Ok(siblings[k])).unwrap();
    let [done, registry]: [Dg; 2] = [[5, 6, 7, 8], [9, 10, 11, 12]];
    let counters = [100u64, 200, 3, 42, 5];
    let root = chain_from(ZERO, &[chain_from(ZERO, &[accounts_root, done, [counters[1], counters[2], 0, 0]]), registry, [counters[0], counters[3], counters[4], 0]]);
    let sent = 9_000_000u64;
    for (vaddr, expect_stuck) in [(0x1_0000_0120u64, false), (run::TEXT_BASE, true)] {
        let mut ls = ledger_at(0, 0, vaddr, &single_src_code, &single_ro);
        let ms = message(&ls.chain, 1, 2, &[me, run::BRIDGE, ls.program], &[(2, vec![0], vec![1, 2, 3])]);
        let img = bytes(&[0; 9]);
        for (at_off, part) in [(0, &ms), (run::data_at(ROOM.0, ROOM.1), &img)] {
            ls.b.send(&[], mine(&ls.b), [&[v::CLAIMS_WRITE][..], &(at_off as u32).to_le_bytes(), part].concat(), &[]).unwrap();
        }
        let salt = v::message_salt(&ms);
        let begin = [&(ms.len() as u16).to_le_bytes()[..], &(img.len() as u32).to_le_bytes(), &counters[3].to_le_bytes()].concat();
        let state = [&bytes(&[accounts_root, done, registry].concat())[..], &bytes(&counters)].concat();
        let ask = [&[v::CLAIMS_STUCK][..], &state, &me, &sent.to_le_bytes(), &bytes(&salt), &[STOPS], &begin].concat();
        ls.b.send(&[], mine(&ls.b), ask, &[]).unwrap();
        let path = [&[v::CLAIMS_OPENED, 0][..], &1u64.to_le_bytes(), &bytes(&siblings.concat())].concat();
        ls.b.send(&[], mine(&ls.b), path, &[]).unwrap();
        let before = dg(&ls.b.get(&CLAIMS).data[13 * 8..13 * 8 + 32]);
        assert_eq!(ls.go(1_300_000).is_some(), expect_stuck, "vaddr={vaddr:#x}");
        let after = dg(&ls.b.get(&CLAIMS).data[13 * 8..13 * 8 + 32]);
        let claim = chain_from(ZERO, &[root, dg(&me), salt, [11, sent, 1, 0]]);
        assert_eq!(after, if expect_stuck { compress(&before, &claim) } else { before }, "vaddr={vaddr:#x}");
    }
}

/// Real v0 `spl_token.so` (12,826 instructions, `.text` at `0x1_0000_0120`) seals identically
/// through Rust `solana_squared_sbf.so`, Lean `vault_handlers.so`, and host `claim_run::Record::hash`
/// over multi-transaction `CLAIMS_PROGRAM` calls.
#[test]
fn spl_token_seals_identically_in_rust_and_lean() {
    let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../solana-lift/programs/spl_token.so"));
    let elf = std::fs::read(path).expect("read spl_token.so");
    let e_entry = u64::from_le_bytes(elf[24..32].try_into().unwrap());
    let e_shoff = u64::from_le_bytes(elf[40..48].try_into().unwrap()) as usize;
    let e_flags = u32::from_le_bytes(elf[48..52].try_into().unwrap()) as u64;
    let e_shentsize = u16::from_le_bytes(elf[58..60].try_into().unwrap()) as usize;
    let e_shnum = u16::from_le_bytes(elf[60..62].try_into().unwrap()) as usize;
    let e_shstrndx = u16::from_le_bytes(elf[62..64].try_into().unwrap()) as usize;
    let shstr_off = u64::from_le_bytes(elf[e_shoff + e_shstrndx * e_shentsize + 24..e_shoff + e_shstrndx * e_shentsize + 32].try_into().unwrap()) as usize;
    let mut text_range = None;
    for i in 0..e_shnum {
        let off = e_shoff + i * e_shentsize;
        let sh_name = u32::from_le_bytes(elf[off..off + 4].try_into().unwrap()) as usize;
        let name_end = elf[shstr_off + sh_name..].iter().position(|&b| b == 0).unwrap();
        if &elf[shstr_off + sh_name..shstr_off + sh_name + name_end] == b".text" {
            let sh_addr = u64::from_le_bytes(elf[off + 16..off + 24].try_into().unwrap());
            let sh_offset = u64::from_le_bytes(elf[off + 24..off + 32].try_into().unwrap()) as usize;
            let sh_size = u64::from_le_bytes(elf[off + 32..off + 40].try_into().unwrap()) as usize;
            text_range = Some((sh_addr, sh_offset, sh_size));
            break;
        }
    }
    let (sh_addr, sh_offset, sh_size) = text_range.expect(".text section");
    assert_eq!(e_flags, 0);
    assert_eq!(sh_addr, 0x120);
    let text_vaddr = run::TEXT_BASE + sh_addr;
    let entry = ((e_entry - sh_addr) / 8) as usize;
    let code: Vec<u64> = elf[sh_offset..sh_offset + sh_size].chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
    assert_eq!(code.len(), 12_826);
    let ro = &elf[..];

    let mut b = Both::new();
    b.quiet = true;
    let s_dig = sealed_as(&mut b, SEALED, &PROGRAM_OF_IT, e_flags, entry, text_vaddr, &code, ro);
    let rec_addr = record_of(&s_dig);
    let accts = vec![by(b.payer.pubkey()), AccountMeta::new_readonly(SEALED, false), rw(rec_addr), AccountMeta::new_readonly(SYSTEM, false)];
    let mut calls = 0usize;
    loop {
        calls += 1;
        assert!(calls <= 60, "spl_token.so sealing took too many transactions");
        b.send(&[], accts.clone(), [&[v::CLAIMS_PROGRAM][..], &1_300_000u32.to_le_bytes()].concat(), &[]).unwrap();
        let data = b.get(&rec_addr).data;
        if u64::from_le_bytes(data[134 * 8..135 * 8].try_into().unwrap()) == 1 {
            break;
        }
    }
    println!("spl_token.so sealed identically in Rust + Lean SBF in {calls} txs");
    let rec_data = b.get(&rec_addr).data;
    let mut aligned = vec![0u64; run::RECORD / 8];
    for (w, c) in aligned.iter_mut().zip(rec_data.chunks_exact(8)) {
        *w = u64::from_le_bytes(c.try_into().unwrap());
    }
    // SAFETY: aligned u64 buffer has exact size run::RECORD.
    let onchain_rec = run::record(unsafe { core::slice::from_raw_parts(aligned.as_ptr().cast(), run::RECORD) }).unwrap();
    let (_, _, onchain_digest) = onchain_rec.hashed().expect("sealed record done");

    // Host reference `claim_run::Record::hash` must match byte-for-bit.
    let words = run::program_words(&PROGRAM_OF_IT, e_flags, entry, text_vaddr, &code, ro);
    let prog = run::Prog::read(&words).expect("Prog::read spl_token.so");
    let mut host_buf = vec![0u64; run::RECORD / 8];
    // SAFETY: aligned u64 buffer has exact size run::RECORD.
    let host_rec = run::record_mut(unsafe { core::slice::from_raw_parts_mut(host_buf.as_mut_ptr().cast(), run::RECORD) }).unwrap();
    host_rec.begin(dg(&s_dig), &prog);
    while !host_rec.hash(&prog, 1_300_000).unwrap() {}
    let (_, _, host_digest) = host_rec.hashed().expect("host record done");
    assert_eq!(onchain_digest, host_digest, "Rust/Lean SBF digest != host Record::hash");
}
