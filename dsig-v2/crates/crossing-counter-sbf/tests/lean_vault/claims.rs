// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the proof of a batch leaves to be claimed, shown to both programs (`SolanaLift.Shown`, `dsig_solana_wire::claim_run`).
use super::*;
use dsig_solana_wire::claim_run::{self as run, dg, space};
use dsig_solana_wire::ledger_run::{Dg, ZERO, chain_from};
use dsig_solana_wire::semvm::machine::{CHECK_MAGIC, DONE, c};
use dsig_solana_wire::vault_floor::{Checker, Circuit, Terms};

pub const CLAIMS: Address = Address::new_from_array([77; 32]);
pub const CHECK: Address = Address::new_from_array([78; 32]);

pub fn holder() -> Keypair {
    Keypair::new_from_array([31; 32])
}
pub fn checker() -> Checker {
    Checker { key: [5, 6, 7, 8], env: [11, 12, 13, 14, 15, 0x30c], ids: core::array::from_fn(|i| 100 + i as u64) }
}
/// What `open` reads of a ledger without programs.
pub fn plain(floors: bool) -> Vec<u8> {
    let mut d = [&[v::CLAIMS_OPEN][..], &4096u32.to_le_bytes(), &1024u32.to_le_bytes(), &[9; 48], &[0, floors as u8]].concat();
    if floors {
        d.extend(checker().to_bytes());
    }
    d
}
pub fn opening(b: &Both) -> Vec<AccountMeta> {
    vec![by(b.payer.pubkey()), ro(b.vault), rw(CLAIMS)]
}
/// The account that its payer made, with something in it past its first word.
pub fn unopened() -> Both {
    let mut b = Both::new();
    let mut d = vec![0x5a; space(4096, 1024, 2_000, 1_000)];
    d[..8].fill(0);
    b.put(CLAIMS, PROGRAM, 100_000_000, d);
    b
}
pub fn opened(floors: bool) -> Both {
    let mut b = unopened();
    b.send(&[], opening(&b), plain(floors), &[]).unwrap();
    b
}
pub fn mine(b: &Both) -> Vec<AccountMeta> {
    vec![by(b.payer.pubkey()), rw(CLAIMS)]
}
fn head<T>(b: &Both, f: impl FnOnce(&run::Head) -> T) -> T {
    let d = b.get(&CLAIMS).data;
    let words: Vec<u64> = d.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
    // SAFETY: words are bytes.
    f(run::head(unsafe { core::slice::from_raw_parts(words.as_ptr().cast(), 8 * words.len()) }).unwrap())
}
pub fn bytes(l: &[u64]) -> Vec<u8> {
    l.iter().flat_map(|w| w.to_le_bytes()).collect()
}
fn wide(d: &Dg) -> [u8; 50] {
    let mut w = [0; 50];
    w[..32].copy_from_slice(run::bytes(d));
    w
}
fn framed(label: &[u8], parts: &[&[u8]]) -> [u8; 50] {
    dsig_field::keccak::digest50_framed(label, parts)
}
fn short(d: [u8; 50]) -> Dg {
    dg(&d[..32])
}

/// The key, and what comes after the front of a leg under it: from the state 10 to 13.
#[derive(Clone, Copy, Debug)]
pub enum Kind {
    Signer,
    /// `x + 3`, by way of every command there is.
    Program,
    /// `inp = 3 + out` with a wire of its own that is 7 times 6.
    Treasury,
}
fn code() -> Vec<u8> {
    let n = |x: u64| [&[1][..], &x.to_le_bytes()].concat();
    let r = |i: u8| vec![0, i];
    let two = |op: u8, a: Vec<u8>, b: Vec<u8>| [vec![op], a, b].concat();
    let set = |i: u8, e: Vec<u8>| [vec![1, i], e].concat();
    let seq = |a: Vec<u8>, b: Vec<u8>| two(2, a, b);
    // r1 := 0; three times r1 := r1 + 1; if r1 <= 2 then r0 := 0 else r2 := (r1 * 5) - 14; assert r2 <= 1; r0 + r1 * r2
    let body = seq(
        set(1, n(0)),
        seq(
            [vec![5], n(3), set(1, two(2, r(1), n(1)))].concat(),
            seq([vec![3], r(1), n(2), set(0, n(0)), set(2, two(4, two(3, r(1), n(5)), n(14)))].concat(), [vec![4], r(2), n(1)].concat()),
        ),
    );
    [body, two(2, r(0), two(3, r(1), r(2)))].concat()
}
fn wire(kind: u8, x: u64) -> Vec<u8> {
    [&[kind][..], &x.to_le_bytes()].concat()
}
pub fn circuit() -> Vec<u8> {
    let gate = |mul: u8, w: [Vec<u8>; 3]| [vec![mul], w.concat()].concat();
    [2u64.to_le_bytes().to_vec(), gate(0, [wire(1, 0), wire(3, 3), wire(0, 0)]), gate(1, [wire(3, 7), wire(3, 6), wire(2, 1)])].concat()
}
/// The state before and after under the key, and the data past the leg's front.
fn shown(kind: Kind) -> (Dg, Dg, Dg, u64, Vec<u8>) {
    let owner = holder().pubkey();
    let cell = |v: u64| short(framed(b"solana-squared.cell/v1", &[&v.to_le_bytes()]));
    match kind {
        Kind::Signer => ([1, 2, 3, 4], [5, 6, 7, 8], short(framed(b"solana-squared.vk.signer/v1", &[owner.as_ref()])), 9, bytes(&[1, 2, 3, 4])),
        Kind::Program => {
            let vk = framed(b"solana-squared.vk.program/v1", &[&framed(b"panzk.vk-refine.program", &[&code()]), &[4; 50], owner.as_ref()]);
            (cell(10), cell(13), short(vk), 9, [&[4; 50][..], &bytes(&[10, 13]), &code()].concat())
        }
        Kind::Treasury => {
            let vk = framed(b"solana-squared.vk.vault/v1", &[&[6; 50], &framed(b"panzk.vk-refine.circuit", &[&circuit()]), owner.as_ref()]);
            let wires = [&[2][..], &bytes(&[0, 42, 7, 1, 42, 4])].concat();
            (cell(10), cell(4), short(vk), 6, [&[6; 50][..], &bytes(&[10, 4]), &(circuit().len() as u16).to_le_bytes(), &circuit(), &wires].concat())
        }
    }
}
pub fn leg(b: &Both, kind: Kind) -> (Vec<Instruction>, Vec<AccountMeta>, Vec<u8>) {
    let (before, com, vk, _, rest) = shown(kind);
    let (tx, key): (Dg, Dg) = ([21, 22, 23, 24], [31, 32, 33, 34]);
    let moves = match kind {
        Kind::Treasury => [6, 0, 0, 0],
        _ => [u64::MAX - 5, 3, 4, 0],
    };
    let blocks = [tx, key, com, moves, before, vk, head(b, |h| h.inst), [1, 41, 42, 0]];
    let data = [&[v::CLAIMS_LEG, 1, kind as u8][..], holder().pubkey().as_ref(), &bytes(&[tx, key, com].concat()), &bytes(&moves[..3]), &bytes(&[41, 42]), &rest].concat();
    // Another signature stands before the one that counts.
    let signed = sealed::signed(&[&holder()], &wide(&chain_from(ZERO, &blocks)));
    (vec![signed], [mine(b), vec![ro(sealed::INSTRUCTIONS)]].concat(), data)
}
pub fn consent(b: &Both, kind: Kind) -> (Vec<Instruction>, Vec<AccountMeta>, Vec<u8>) {
    let (key, next): (Dg, Dg) = ([21, 22, 23, 24], [31, 32, 33, 34]);
    let to = chain_from(ZERO, &[key, next, [3, 17, 0, 0]]);
    let word = framed(b"solana-squared.step-consent/v1", &[&wide(&head(b, |h| h.inst)), &wide(&to)]);
    let rest = if let Kind::Signer = kind { vec![] } else { [[4; 50], [5; 50]].concat() };
    let data = [&[v::CLAIMS_CONSENT, 1, kind as u8][..], holder().pubkey().as_ref(), &bytes(&[key, next].concat()), &17u64.to_le_bytes(), &rest].concat();
    (vec![sealed::signed(&[&holder()], &word)], [mine(b), vec![ro(sealed::INSTRUCTIONS)]].concat(), data)
}
/// An account in which a check under `key` came to its end, of a statement with these roots.
pub fn finished(b: &mut Both, key: &[u64; 4], pre: &Dg, post: &Dg) {
    let mut w = vec![0u64; c::LEN + 32 + 62];
    (w[c::MAGIC], w[c::PHASE]) = (CHECK_MAGIC, DONE);
    w[c::KEY..c::PHASE].copy_from_slice(key);
    w[c::LEN + 4..c::LEN + 8].copy_from_slice(pre);
    w[c::LEN + 11..c::LEN + 15].copy_from_slice(post);
    b.put(CHECK, PROGRAM, 10_000_000, bytes(&w));
}
pub fn proved(b: &mut Both) -> (Vec<AccountMeta>, Vec<u8>) {
    let key = [51, 52, 53, 54];
    let vk = run::book_vk(run::bytes(&key));
    let words = [[21, 22, 23, 24], [31, 32, 33, 34], [1, 2, 3, 4]].concat();
    let (moves, before) = ([7, 8, 9], [61, 62, 63, 64]);
    let blocks = [[21, 22, 23, 24], [31, 32, 33, 34], [1, 2, 3, 4], [7, 8, 9, 0], before, vk, head(b, |h| h.inst), [1, 41, 42, 0]];
    finished(b, &key, &chain_from(ZERO, &blocks), &ZERO);
    let data = [&[v::CLAIMS_PROVED][..], &bytes(&words), &bytes(&moves), &bytes(&before), &bytes(&vk), &bytes(&[41, 42])].concat();
    ([mine(b), vec![ro(CHECK)]].concat(), data)
}
pub fn admitted(b: &mut Both, unit: u64, count: u64) -> (Vec<AccountMeta>, Vec<u8>) {
    let code = circuit();
    let mut t = Terms::EMPTY;
    t.begin(&checker());
    let (pre, post) = checker().roots(&mut t, unit, count, &Circuit::read(&code).unwrap()).unwrap();
    finished(b, &checker().key, &pre, &post);
    let data = [&[v::CLAIMS_ADMITTED][..], holder().pubkey().as_ref(), &bytes(&[unit, count]), &code].concat();
    ([mine(b), vec![ro(CHECK)]].concat(), data)
}

// --- Transactions ---

/// A ledger that runs one program, and what a transaction for it is made of.
pub struct Ledger {
    pub b: Both,
    pub program: [u8; 32],
    pub chain: [u8; 32],
}
pub const SEALED: Address = Address::new_from_array([79; 32]);
/// Room for the accounts' data and the input of a run.
const DATA: usize = 40_000;
const INPUT: usize = 80_000;
pub const ROOM: (usize, usize) = (3 * 4096, 1024);

/// The words of a sealed program (`claim_run::Prog`).
fn program_words(key: &[u8; 32], version: u64, entry: usize, text_vaddr: u64, code: &[u64], ro: &[u8]) -> Vec<u64> {
    let mut w = vec![run::PROGRAM_MAGIC];
    w.extend(dg(key));
    w.extend([version, entry as u64, code.len() as u64, ro.len() as u64, text_vaddr]);
    w.extend(code);
    w.extend(ro.chunks(8).map(|c| {
        let mut b = [0; 8];
        b[..c.len()].copy_from_slice(c);
        u64::from_le_bytes(b)
    }));
    w
}

/// The account in which the program is sealed: `wire::VK_*`, and its words after four bytes.
pub fn sealed_as(b: &mut Both, at: Address, key: &[u8; 32], version: u64, entry: usize, text_vaddr: u64, code: &[u64], ro: &[u8]) -> [u8; 32] {
    let payload = [&[0xFF; 4][..], &bytes(&program_words(key, version, entry, text_vaddr, code, ro))].concat();
    let digest = dsig_solana_wire::keccak::Keccak256Oracle::keccak256(&H, &payload);
    let head = [&b"WPRGVK01"[..], b.payer.pubkey().as_ref(), &digest, &[1, 0, 0, 0], &(payload.len() as u32).to_le_bytes(), &(payload.len() as u32).to_le_bytes()].concat();
    b.put(at, PROGRAM, 50_000_000, [head, payload].concat());
    digest
}
pub fn record_of(sealed: &[u8; 32]) -> Address {
    at(&[run::RECORD_SEED, sealed])
}
pub fn ledger(version: u64, entry: usize, code: &[u64], ro: &[u8]) -> Ledger {
    let mut ro_buf = ro.to_vec();
    if version != 3 && ro_buf.len() < 8 * code.len() {
        ro_buf.resize(8 * code.len(), 0);
    }
    ledger_at(version, entry, run::TEXT_BASE, code, &ro_buf)
}
pub fn ledger_at(version: u64, entry: usize, text_vaddr: u64, code: &[u64], ro: &[u8]) -> Ledger {
    let mut b = Both::new();
    let program = [88; 32];
    let sealed = sealed_as(&mut b, SEALED, &program, version, entry, text_vaddr, code, ro);
    let record = record_of(&sealed);
    let accounts = vec![by(b.payer.pubkey()), ro_(SEALED), rw(record), ro_(SYSTEM)];
    // A few blocks a call, then full-budget calls until hashed, and once more after its end.
    for units in [2 * 6_600u32, 6_600] {
        b.send(&[], accounts.clone(), [&[v::CLAIMS_PROGRAM][..], &units.to_le_bytes()].concat(), &[]).unwrap();
    }
    for _ in 0..80 {
        b.send(&[], accounts.clone(), [&[v::CLAIMS_PROGRAM][..], &1_300_000u32.to_le_bytes()].concat(), &[]).unwrap();
        let rec = b.get(&record).data;
        if u64::from_le_bytes(rec[134 * 8..135 * 8].try_into().unwrap()) == 1 {
            break;
        }
    }
    // Idempotent once done.
    b.send(&[], accounts, [&[v::CLAIMS_PROGRAM][..], &1_300_000u32.to_le_bytes()].concat(), &[]).unwrap();
    b.put(CLAIMS, PROGRAM, 1_000_000_000, vec![0; space(ROOM.0, ROOM.1, DATA, INPUT)]);
    let rent = run::RENT;
    let d = [
        &[v::CLAIMS_OPEN][..], &(ROOM.0 as u32).to_le_bytes(), &(ROOM.1 as u32).to_le_bytes(), &[9; 48], &[1], &3u32.to_le_bytes(), &[1, 2, 3], &2u32.to_le_bytes(), &[4, 5], &[6; 32], &[7], &rent, &[0],
    ]
    .concat();
    b.send(&[], vec![by(b.payer.pubkey()), ro_(b.vault), rw(CLAIMS), ro_(record)], d, &[]).unwrap();
    let chain = b.get(&CLAIMS).data[39 * 8..39 * 8 + 32].try_into().unwrap();
    Ledger { b, program, chain }
}
fn ro_(k: Address) -> AccountMeta {
    AccountMeta::new_readonly(k, false)
}

/// An account as it was: whether it is there, lamports, owner, data, room, and one more than the number it came down under.
#[derive(Clone)]
pub struct Was {
    pub there: u64,
    pub lamports: u64,
    pub owner: [u8; 32],
    pub data: Vec<u8>,
    pub room: usize,
    pub mark: u64,
}
impl Was {
    pub fn purse(lamports: u64) -> Self {
        Was { there: 1, lamports, owner: [0; 32], data: vec![], room: 0, mark: 0 }
    }
    pub fn of(owner: [u8; 32], lamports: u64, data: Vec<u8>) -> Self {
        Was { there: 1, lamports, owner, room: data.len().next_multiple_of(8), data, mark: 0 }
    }
    /// Nobody has the address.
    pub fn nobody() -> Self {
        Was { there: 0, ..Was::purse(0) }
    }
    fn image(&self) -> Vec<u8> {
        let mut data = self.data.clone();
        data.resize(self.room, 0);
        [&bytes(&[self.there, self.lamports])[..], &self.owner, &bytes(&[self.data.len() as u64, self.room as u64, self.mark]), &data].concat()
    }
}
pub fn short_len(n: usize) -> Vec<u8> {
    if n < 128 { vec![n as u8] } else { vec![n as u8 | 128, (n >> 7) as u8] }
}
/// `(program, accounts, data)` for each instruction, by the places of the keys. The first `signers` sign and all are written but the last `readonly`.
pub fn message(chain: &[u8; 32], signers: u8, readonly: u8, keys: &[[u8; 32]], ixs: &[(u8, Vec<u8>, Vec<u8>)]) -> Vec<u8> {
    let mut m = vec![signers, 0, readonly];
    m.extend(short_len(keys.len()));
    m.extend(keys.concat());
    m.extend(chain);
    m.extend(short_len(ixs.len()));
    for (p, a, d) in ixs {
        m.push(*p);
        m.extend(short_len(a.len()));
        m.extend(a);
        m.extend(short_len(d.len()));
        m.extend(d);
    }
    m
}
impl Ledger {
    /// Write the message and the accounts as they were, begin, and go on until it is done. How many calls that took, or none where both refuse.
    pub fn show(&mut self, m: &[u8], was: &[Was], signers: &[&Keypair], ordered: bool, units: u32) -> Option<usize> {
        let images: Vec<u8> = was.iter().flat_map(Was::image).collect();
        for (at, part) in [(0, m), (run::data_at(ROOM.0, ROOM.1), &images[..])] {
            for (i, c) in part.chunks(900).enumerate() {
                self.b.send(&[], mine(&self.b), [&[v::CLAIMS_WRITE][..], &((at + 900 * i) as u32).to_le_bytes(), c].concat(), &[]).unwrap();
            }
        }
        let data = [&[v::CLAIMS_BEGIN, if ordered { 255 } else { 1 }][..], &(m.len() as u16).to_le_bytes(), &(images.len() as u32).to_le_bytes(), &42u64.to_le_bytes()].concat();
        let before = if ordered { vec![] } else { vec![sealed::signed(signers, m)] };
        self.b.send(&before, [mine(&self.b), vec![ro_(sealed::INSTRUCTIONS)]].concat(), data, &[]).ok()?;
        self.go(units)
    }
    pub fn go(&mut self, units: u32) -> Option<usize> {
        let mut n = 0;
        while head(&self.b, |h| h.phase) != run::IDLE {
            n += 1;
            assert!(n < 400, "it does not end");
            let data = [&[v::CLAIMS_GO][..], &units.to_le_bytes()].concat();
            self.b.send(&[], [mine(&self.b), vec![ro_(SEALED)]].concat(), data, &[]).ok()?;
        }
        Some(n)
    }
}

pub fn payer() -> Keypair {
    Keypair::new_from_array([41; 32])
}
/// `mov r0, 0; exit`.
const NOTHING: [u64; 2] = [0xb7, 0x95];

#[test]
fn lamports_move_and_leave() {
    let mut l = ledger(3, 0, &NOTHING, b"");
    let me = payer().pubkey().to_bytes();
    let system = |n: u64| [&2u32.to_le_bytes()[..], &n.to_le_bytes()].concat();
    let exit = |n: u64| [&[1][..], &n.to_le_bytes(), &[9; 32]].concat();
    let call = |n: u64, len: usize| [&[2][..], &n.to_le_bytes(), &[9; 32], &[8; 32], &[1, 1], &[7; 32], &[1], &vec![5; len]].concat();
    let budget = |units: u32, price: u64| [(3u8, vec![], [&[2][..], &units.to_le_bytes()].concat()), (3, vec![], [&[3][..], &price.to_le_bytes()].concat())];
    let keys = [me, [2; 32], [0; 32], solana_budget(), run::BRIDGE];
    for ordered in [false, true] {
        let ixs = [budget(200_000, 1_234_567).to_vec(), vec![(2, vec![0, 1], system(5_000)), (4, vec![0], exit(700)), (4, vec![0], call(300, 200)), (4, vec![0], exit(1))]].concat();
        let m = message(&l.chain, 1, 3, &keys, &ixs);
        assert!(l.show(&m, &[Was::purse(10_000_000), Was::of([5; 32], 77, vec![3; 200])], &[&payer()], ordered, 1_300_000).is_some());
        // Too little for the fee, too much moved, and an account that nobody may pay from.
        assert!(l.show(&m, &[Was::purse(5_200), Was::purse(0)], &[&payer()], ordered, 1_300_000).is_none());
        l = ledger(3, 0, &NOTHING, b"");
    }
}
fn solana_budget() -> [u8; 32] {
    COMPUTE_BUDGET.to_bytes()
}

/// A program's bytes, a word for each instruction.
pub fn ix(op: u8, dst: u8, src: u8, off: i16, imm: i32) -> u64 {
    op as u64 | (dst as u64) << 8 | (src as u64) << 12 | (off as u16 as u64) << 16 | (imm as u32 as u64) << 32
}

/// Every operation of the two arithmetic classes on numbers of every kind, by a program that writes each result into its account.
#[test]
fn a_program_computes() {
    let mut rng = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = move || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        let edge = [0, 1, 2, 31, 32, 63, 64, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff, 1 << 32, i64::MAX as u64, i64::MIN as u64, u64::MAX];
        if rng % 3 == 0 { edge[(rng >> 8) as usize % edge.len()] } else { rng >> (rng >> 58) }
    };
    for round in 0..40 {
        // `r1` is the input: the first account's data begins at 96. `r6` counts the places written.
        let mut code = vec![ix(0xbf, 6, 1, 0, 0), ix(0x07, 6, 0, 0, 96)];
        for k in 0..60 {
            for (r, x) in [(2u8, next()), (3, next())] {
                code.extend([ix(0x18, r, 0, 0, x as i32), ix(0, 0, 0, 0, (x >> 32) as i32)]);
            }
            let kind = [0u8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13][(next() % 14) as usize];
            let (class, by) = ([4u8, 7][(next() & 1) as usize], (next() & 1) as u8 * 8);
            let imm = match kind {
                13 => [16, 32, 64][(next() % 3) as usize],
                3 | 9 => (next() as i32).max(1),
                _ => next() as i32,
            };
            let (class, by) = if kind == 13 { (4, by) } else if kind == 8 { (class, 0) } else { (class, by) };
            if by == 8 && matches!(kind, 3 | 9) {
                code.extend([ix(0x47, 3, 0, 0, 1)]);
            }
            code.push(ix(kind << 4 | by | class, 2, 3, 0, imm));
            // A jump over one instruction, on each test there is.
            let test = [1u8, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13][(next() % 11) as usize];
            code.push(ix(test << 4 | [5, 6][(next() & 1) as usize] | (next() & 1) as u8 * 8, 2, 3, 1, next() as i32));
            code.push(ix(0x07, 2, 0, 0, 1));
            // Stores and loads of each width.
            let width = [0x7b, 0x63, 0x6b, 0x73][k % 4];
            code.push(ix(width, 6, 2, 8 * (k % 16) as i16, 0));
            code.push(ix(width & 0xf8 | 1, 4, 6, 8 * (k % 16) as i16, 0));
            code.push(ix(0x7b, 6, 4, 8 * (k % 16) as i16 + 128, 0));
        }
        code.extend([ix(0xb7, 0, 0, 0, 0), ix(0x95, 0, 0, 0, 0)]);
        let mut l = ledger(3, 0, &code, b"");
        let m = message(&l.chain, 1, 1, &[payer().pubkey().to_bytes(), [2; 32], l.program], &[(2, vec![1, 0, 1], vec![1, 2, 3])]);
        let was = [Was::purse(10_000_000), Was::of(l.program, 5_000_000, vec![round as u8; 256])];
        l.b.quiet = round != 0;
        assert!(l.show(&m, &was, &[&payer()], false, 1_300_000).is_some(), "{round}");
    }
}

/// Random words as a program: most stop at once, and both programs say so of the same.
#[test]
fn a_program_of_noise() {
    let mut rng = 0x1234_5678_9abc_def1u64;
    let mut next = move || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    let ops = [0x18u8, 0x61, 0x69, 0x71, 0x79, 0x62, 0x6a, 0x72, 0x7a, 0x63, 0x6b, 0x73, 0x7b, 0x05, 0x85, 0x8d, 0x95, 0x15, 0x1d, 0x55, 0x5d, 0xb7, 0xbf, 0x07, 0x0f, 0x36, 0xc7, 0xdc, 0xd4, 0x87, 0x3f, 0x9f];
    let names = [0x2075_59bdu32, 0x5c2a_3178, 0x52ba_5096, 0x717c_c4a3, 0x4343_71f8, 0x3770_fb22, 0x5fdc_de31, 0x8553_2d94, 0xa22b_9c85, 0xd744_9092, 0xbf71_88f6, 0x13c1_b505, 0x9377_323c, 0x4850_4a38, 7];
    let (mut done, mut stopped) = (0, 0);
    for round in 0..150 {
        let version = [0, 1, 3][round % 3];
        let mut code: Vec<u64> = vec![];
        for i in 0..24 {
            let op = if next() % 12 == 0 { next() as u8 } else { ops[(next() % ops.len() as u64) as usize] };
            let imm = if op == 0x85 { names[(next() % names.len() as u64) as usize] as i32 } else { (next() % 200) as i32 - 20 };
            code.push(ix(op, (next() % 11) as u8, if op == 0x85 { (next() % 3 / 2) as u8 } else { (next() % 11) as u8 }, (next() % 24) as i16 - i, imm));
            if op == 0x18 {
                code.push((next() % 6) << 32);
            }
        }
        code.extend([ix(0xb7, 0, 0, 0, 0), ix(0x95, 0, 0, 0, 0)]);
        let mut l = ledger(version, 0, &code, b"read only data, of some bytes");
        l.b.quiet = true;
        let m = message(&l.chain, 1, 1, &[payer().pubkey().to_bytes(), [2; 32], l.program], &[(2, vec![1, 0], vec![9; 30])]);
        let was = [Was::purse(10_000_000), Was::of(l.program, 5_000_000, vec![7; 64])];
        if l.show(&m, &was, &[&payer()], false, 1_300_000).is_some() { done += 1 } else { stopped += 1 }
    }
    println!("{done} came to their end, {stopped} did not");
    assert!(done > 0 && stopped > 0);
}

/// An entry of the queue that does not stay, for each reason that asks for no run.
#[test]
fn an_entry_does_not_stay() {
    use dsig_solana_wire::claim_run::stuck::{NO_ACCOUNTS, NO_MESSAGE, NO_PROGRAMS, NOT_OURS, TAKEN};
    let state = [&bytes(&[[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12]].concat())[..], &bytes(&[100, 200, 3, 42, 5])].concat();
    let say = |to: [u8; 32], n: u64, salt: Dg, why: u8, rest: &[u8]| [&[v::CLAIMS_STUCK][..], &state, &to, &n.to_le_bytes(), &bytes(&salt), &[why], rest].concat();
    let mut b = opened(false);
    b.send(&[], mine(&b), say([4; 32], 9, ZERO, NO_MESSAGE, &[]), &[]).unwrap();
    assert!(b.send(&[], mine(&b), say([4; 32], 9, [1, 0, 0, 0], NO_MESSAGE, &[]), &[]).is_err());
    b.send(&[], mine(&b), say([4; 32], 9, [1, 0, 0, 0], NO_PROGRAMS, &[]), &[]).unwrap();
    // An account, whatever it is.
    assert!(b.send(&[], mine(&b), say([4; 32], 9, [1, 0, 0, 0], NO_ACCOUNTS, &[0]), &[]).is_err());
    b.send(&[], mine(&b), say([4; 32], 9, [1, 0, 0, 0], NO_ACCOUNTS, &[]), &[]).unwrap();
    assert!(b.send(&[], mine(&b), say([4; 32], 9, [1, 0, 0, 0], NO_ACCOUNTS + 1, &[]), &[]).is_err());
    assert!(head(&b, run::of_the_queue));

    let mut l = ledger(3, 0, &NOTHING, b"");
    assert!(l.b.send(&[], mine(&l.b), say([4; 32], 9, [1, 0, 0, 0], NO_ACCOUNTS, &[]), &[]).is_err());
    assert!(l.b.send(&[], mine(&l.b), say([4; 32], 9, [1, 0, 0, 0], NO_PROGRAMS, &[]), &[]).is_err());
    // A message for another ledger, and one for this.
    let keys = [payer().pubkey().to_bytes(), [2; 32], [0; 32]];
    let ixs = [(2, vec![0, 1], [&2u32.to_le_bytes()[..], &5u64.to_le_bytes()].concat())];
    for (chain, ours) in [([3; 32], false), (l.chain, true)] {
        let m = message(&chain, 1, 1, &keys, &ixs);
        l.b.send(&[], mine(&l.b), [&[v::CLAIMS_WRITE][..], &[0; 4], &m].concat(), &[]).unwrap();
        let salt = v::message_salt(&m);
        let r = l.b.send(&[], mine(&l.b), say(keys[0], 9, salt, NOT_OURS, &(m.len() as u16).to_le_bytes()), &[]);
        assert_eq!(r.is_ok(), !ours, "{r:?}");
    }
    let rest = [&[3; 32 * 6][..], &1u64.to_le_bytes(), &[5; 32 * 32]].concat();
    assert!(l.b.send(&[], mine(&l.b), say([4; 32], 9, ZERO, TAKEN, &rest), &[]).is_err());
}

#[test]
fn claims_are_opened_once_and_closed() {
    for floors in [false, true] {
        let mut b = opened(floors);
        assert!(b.send(&[], opening(&b), plain(floors), &[]).is_err());
        let write = |at: u32, n: usize| [&[v::CLAIMS_WRITE][..], &at.to_le_bytes(), &vec![3; n]].concat();
        let all = b.get(&CLAIMS).data.len() - run::HEAD;
        for (at, n, ok) in [(0, 900, true), (all as u32 - 9, 9, true), (all as u32 - 9, 10, false), (u32::MAX, 1, false), (5, 0, false)] {
            assert_eq!(b.send(&[], mine(&b), write(at, n), &[]).is_ok(), ok, "{at} {n}");
        }
        b.send(&[], mine(&b), vec![v::CLAIMS_CLOSE], &[]).unwrap();
        assert!(b.lean.get_account(&CLAIMS).is_none_or(|a| a.lamports == 0));
    }
}

/// Assert both programs refuse the instruction: `solana_squared_sbf.so` at the target instruction index with `want_rust`, and Lean's handler with check `want_lean`.
fn refuses_both(b: &mut Both, before: &[Instruction], accounts: Vec<AccountMeta>, data: Vec<u8>, want_lean: u64, want_rust: run::Refused) {
    let limit = Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data: [&[2][..], &1_400_000u32.to_le_bytes()].concat() };
    let ixs = [&[limit], before, &[Instruction { program_id: PROGRAM, accounts: accounts.clone(), data: data.clone() }]].concat();
    b.rust.expire_blockhash();
    let tx = Transaction::new_signed_with_payer(&ixs, Some(&b.payer.pubkey()), &[&b.payer], b.rust.latest_blockhash());
    let sim = format!("{:?}", b.rust.simulate_transaction(tx).unwrap_err().err);
    let want = format!("InstructionError({}, Custom({}))", before.len() + 1, want_rust as u32);
    assert_eq!(sim, want, "expected Rust {want_rust:?} at ix {}", before.len() + 1);
    assert_eq!(b.send(before, accounts, data, &[]), Err(Some(want_lean)));
}

#[test]
fn keys_say_what_they_sign() {
    let mut b = opened(true);
    let mut n = 0;
    for kind in [Kind::Signer, Kind::Program, Kind::Treasury] {
        for (before, accounts, data) in [leg(&b, kind), consent(&b, kind)] {
            let was = head(&b, |h| (h.claims, h.count, h.foreign));
            refuses_both(&mut b, &[sealed::signed(&[&holder()], &[1; 50])], accounts.clone(), data.clone(), 746, run::Refused::Signature);
            assert_eq!(head(&b, |h| (h.claims, h.count, h.foreign)), was);
            b.send(&before, accounts, data, &[]).unwrap_or_else(|e| panic!("{kind:?}: {e:?}"));
            n += 1;
            assert_eq!(head(&b, |h| (h.count, h.foreign)), (n, n));
            assert_ne!(head(&b, |h| h.claims), was.0);
        }
    }
    let floor = [&[v::CLAIMS_FLOOR][..], &[4; 50], &[5; 50], &[6; 32]].concat();
    b.send(&[], mine(&b), floor, &[]).unwrap();
    assert!(!head(&b, run::of_the_queue));
}

#[test]
fn a_finished_check_shows_a_leg_and_a_floor() {
    let mut b = opened(true);
    let (accounts, data) = proved(&mut b);
    b.send(&[], accounts, data, &[]).unwrap();
    for (unit, count) in [(1_000, 20), (u64::MAX, 0), (1 << 40, 1 << 62)] {
        // Large numbers are made before the statement that has them, a call each.
        for x in [unit, count] {
            b.send(&[], mine(&b), [&[v::CLAIMS_NUMBER][..], &x.to_le_bytes()].concat(), &[]).unwrap();
        }
        let (accounts, data) = admitted(&mut b, unit, count);
        b.send(&[], accounts, data, &[]).unwrap();
    }
    for n in [0u64, 1, 2, 3, 1 << 63, 1] {
        b.send(&[], mine(&b), [&[v::CLAIMS_NUMBER][..], &n.to_le_bytes()[..]].concat(), &[]).unwrap();
    }
}

#[test]
fn what_was_not_shown_is_not_claimed() {
    let mut b = opened(false);
    // This ledger has no checker.
    let (accounts, data) = admitted(&mut b, 1, 1);
    refuses_both(&mut b, &[], accounts, data, 794, run::Refused::Floor);
    let own = mine(&b);
    refuses_both(&mut b, &[], own, [&[v::CLAIMS_NUMBER][..], &[7; 8]].concat(), 794, run::Refused::Floor);

    // `CLAIMS_PROVED`: wrong statement, unfinished check, and wrong book key are refused with `Signature`; the unaltered check is taken.
    let mut b = opened(true);
    let (accounts, data) = proved(&mut b);
    let good_check = b.get(&CHECK);
    let was = head(&b, |h| (h.claims, h.count, h.foreign));
    for (byte_at, xor, want_lean) in [
        (8 * (c::LEN + 4), 1u8, 786u64), // statement mismatch
        (8 * c::PHASE, 3u8, 783),        // phase DONE (4) -> 7 (unfinished)
        (8 * c::KEY, 1u8, 787),          // wrong book key
    ] {
        let mut bad = good_check.data.clone();
        bad[byte_at] ^= xor;
        b.put(CHECK, good_check.owner, good_check.lamports, bad);
        refuses_both(&mut b, &[], accounts.clone(), data.clone(), want_lean, run::Refused::Signature);
        assert_eq!(head(&b, |h| (h.claims, h.count, h.foreign)), was);
    }
    b.put(CHECK, good_check.owner, good_check.lamports, good_check.data);
    b.send(&[], accounts, data, &[]).unwrap();
    let after_proved = head(&b, |h| (h.claims, h.count, h.foreign));
    assert_eq!((after_proved.1, after_proved.2), (1, 1));
    assert_ne!(after_proved.0, was.0);

    // `CLAIMS_ADMITTED`: mismatched pre-root alone, mismatched post-root alone, wrong checker key, and unfinished check are refused with `Floor`; the unaltered check is taken.
    let (accounts, data) = admitted(&mut b, 1_000, 20);
    let good_check = b.get(&CHECK);
    for (byte_at, xor, want_lean) in [
        (8 * (c::LEN + 4), 1u8, 798u64),  // pre-root mismatch only (post intact)
        (8 * (c::LEN + 11), 1u8, 799u64), // post-root mismatch only (pre intact)
        (8 * c::KEY, 1u8, 797u64),        // wrong checker key
        (8 * c::PHASE, 3u8, 783u64),      // unfinished check
    ] {
        let mut bad = good_check.data.clone();
        bad[byte_at] ^= xor;
        b.put(CHECK, good_check.owner, good_check.lamports, bad);
        refuses_both(&mut b, &[], accounts.clone(), data.clone(), want_lean, run::Refused::Floor);
        assert_eq!(head(&b, |h| (h.claims, h.count, h.foreign)), after_proved);
    }
    b.put(CHECK, good_check.owner, good_check.lamports, good_check.data);
    b.send(&[], accounts, data, &[]).unwrap();
    let after_admitted = head(&b, |h| (h.claims, h.count, h.foreign));
    assert_eq!((after_admitted.1, after_admitted.2), (2, 2));
    assert_ne!(after_admitted.0, after_proved.0);
}

/// Each instruction with one thing about it changed: a bit of its data, its length, one account in the place of another, or a bit of the claims' head or of the check. The programs agree on
/// all of them.
#[test]
fn a_change_is_taken_by_both_or_by_neither() {
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut below = move |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed >> 20) as usize % n
    };
    let mut b = opened(true);
    let mut calls: Vec<(Vec<Instruction>, Vec<AccountMeta>, Vec<u8>)> = vec![];
    for kind in [Kind::Signer, Kind::Program, Kind::Treasury] {
        calls.extend([leg(&b, kind), consent(&b, kind)]);
    }
    calls.push((vec![], mine(&b), [&[v::CLAIMS_FLOOR][..], &[4; 132]].concat()));
    calls.push((vec![], mine(&b), [&[v::CLAIMS_NUMBER][..], &1_000u64.to_le_bytes()].concat()));
    calls.push((vec![], mine(&b), [&[v::CLAIMS_WRITE][..], &40u32.to_le_bytes(), &[7; 300]].concat()));
    for which in 0..2 {
        let (accounts, data) = if which == 0 { proved(&mut b) } else { admitted(&mut b, 1_000, 20) };
        calls.push((vec![], accounts, data));
    }
    b.quiet = true;
    let claims = b.get(&CLAIMS);
    let (mut taken, mut refused) = (0, 0);
    for (i, (before, accounts, data)) in calls.iter().enumerate() {
        // The account as it was opened; and the check is of the last two only, each its own.
        b.put(CLAIMS, claims.owner, claims.lamports, claims.data.clone());
        if i == calls.len() - 2 {
            proved(&mut b);
        } else if i == calls.len() - 1 {
            admitted(&mut b, 1_000, 20);
        }
        let was: Vec<(Address, Account)> = [CLAIMS, CHECK].into_iter().map(|k| (k, b.get(&k))).collect();
        for n in 0..150 {
            for (k, a) in &was {
                b.put(*k, a.owner, a.lamports, a.data.clone());
            }
            let (mut accounts, mut data) = (accounts.clone(), data.clone());
            match if n == 0 { 9 } else { below(5) } {
                0 | 1 => {
                    let k = below(data.len());
                    data[k] ^= 1 << below(8);
                }
                2 => {
                    let len = data.len();
                    data.resize(if below(2) == 0 { 1 + below(len) } else { len + 1 + below(40) }, 0);
                }
                3 => {
                    let (x, y) = (below(accounts.len()), below(accounts.len()));
                    accounts[x] = accounts[y].clone();
                }
                4 => {
                    let (k, a) = &was[below(2)];
                    let mut d = a.data.clone();
                    if !d.is_empty() {
                        let at = below(d.len().min(430 * 8));
                        d[at] ^= 1 << below(8);
                        b.put(*k, a.owner, a.lamports, d);
                    }
                }
                _ => {}
            }
            let r = b.send(before, accounts, data, &[]);
            assert!(n != 0 || r.is_ok(), "{i}: as it was: {r:?}");
            if r.is_ok() { taken += 1 } else { refused += 1 }
        }
    }
    println!("{taken} taken by both, {refused} by neither");
    assert!(taken > calls.len() && refused > 0);
}
