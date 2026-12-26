// SPDX-License-Identifier: AGPL-3.0-or-later
//! The check of a binary proof (`SolanaLift.Crank`, `dsig_solana_wire::semvm::machine`) by both programs, call by call: a check is the same bytes after each of them.
//!
//! The keys here are made by hand. One has an operation, or some, of any kind on any registers; a check under it starts with registers of random values, and calls of every size go on with it until the
//! program waits for a word of the proof that is not there ([`wait`]), or both refuse it. `whole_proofs` checks real ones, which `SSQ_PROOFS` has: `<n>.key` and `<n>.book`, sealed accounts, and `<n>.proof`.
use super::*;
use dsig_solana_wire::semvm::machine::{self, BOOK_MAGIC, CHECK_MAGIC, CONST, DONE, FACTORS, KEY_MAGIC, LAID_TURN, NONE, PROGRAM, c, k, op, state_words};
use dsig_solana_wire::semvm::{key, pieces};

const PROGRAM_ID: Address = super::PROGRAM;
const KEY: Address = Address::new_from_array([81; 32]);
const BOOK: Address = Address::new_from_array([82; 32]);
const CHECK: Address = Address::new_from_array([83; 32]);
const DIGEST: [u8; 32] = [7; 32];
const BOOK_DIGEST: [u8; 32] = [8; 32];
/// Registers of the keys made here.
const REGS: usize = 200;
const HEADER: usize = 40;

/// Compare the Rust checker with the standalone Lean checker (opcodes 45–47 and 105).
fn checker_programs() -> Both {
    let mut b = Both::new();
    let so = std::env::var("LEAN_VAULT_CRANK_SO").unwrap_or_else(|_| format!("{}/artifacts/vault_crank.so", env!("CARGO_MANIFEST_DIR")));
    b.lean_is(&std::fs::read(so).unwrap());
    b
}
struct Rng(u64);
impl Rng {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ z >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
    fn below(&mut self, n: usize) -> usize {
        (self.word() % n as u64) as usize
    }
    /// A word with few limbs, or none, as often as one of any.
    fn sparse(&mut self) -> u64 {
        let w = self.word();
        match self.below(6) {
            0 => 0,
            1 => w & 0xffff,
            2 => w & 0xffff_0000_0000_ffff,
            3 => 1,
            _ => w,
        }
    }
}

fn bytes(w: &[u64]) -> Vec<u8> {
    machine::bytes(w).to_vec()
}
fn words(b: &[u8]) -> Vec<u64> {
    b.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect()
}
/// The account of sealed words.
fn sealed(w: &[u64], digest: &[u8; 32]) -> Vec<u8> {
    let len = (4 + 8 * w.len() as u32).to_le_bytes();
    [&b"WPRGVK01"[..], &[9; 32], digest, &[1, 0, 0, 0], &len, &len, &[0xff; 4], &bytes(w)].concat()
}
fn packed(u: &[u16]) -> Vec<u64> {
    u.chunks(4).map(|c| c.iter().rev().fold(0, |w, u| w << 16 | *u as u64)).collect()
}

/// A key's program and what it has beside it.
#[derive(Clone, Default)]
struct Program {
    ops: Vec<u16>,
    lists: Vec<u16>,
    turns: Vec<u64>,
    consts: Vec<u64>,
    scalars: Vec<u64>,
}
/// A key of proofs of `absorbed` words that draw `draws`: of a header of 40 words, the statement's 15 after the first 20, then the root's four; three stages, seven queries, a final polynomial of two variables.
fn key_of(p: &Program, draws: usize, absorbed: usize, rng: &mut Rng) -> Vec<u64> {
    let mut key = vec![0u64; k::LEN];
    (key[k::MAGIC], key[k::ABSORBED], key[k::DRAWS], key[k::REGS]) = (KEY_MAGIC, absorbed as u64, draws as u64, REGS as u64);
    (key[k::HEADER], key[k::STATEMENT], key[k::STATEMENT_LEN], key[k::ROOT]) = (HEADER as u64, 15, 15, 32);
    (key[k::DOMAIN], key[k::STAGES], key[k::QUERIES], key[k::FINAL_VARS]) = (12, 3, 7, 2);
    (key[k::QUERY_DRAWS], key[k::FINAL_AT]) = (2, absorbed as u64 - 15);
    for (i, (vars, root)) in [(4, 32), (3, 40), (2, 44)].into_iter().enumerate() {
        (key[k::STAGE_VARS + i], key[k::STAGE_ROOTS + i]) = (vars, root);
    }
    key[k::BOOK..k::BOOK + 4].copy_from_slice(&words(&BOOK_DIGEST));
    let mut table = |at: usize, w: Vec<u64>| {
        key[at] = key.len() as u64;
        key.extend(w);
    };
    // The units, then the lists, whose places the operations have.
    let units = [&p.ops[..], &p.lists].concat();
    let (x, y) = key::ring_tables();
    table(k::OPS, packed(&units));
    table(k::TURNS, p.turns.clone());
    table(k::CONSTS, p.consts.clone());
    table(k::SCALARS, p.scalars.clone());
    table(k::FROB_X, x);
    table(k::FROB_Y, y);
    table(k::HEADER_AT, (0..HEADER).map(|_| rng.word()).collect());
    table(k::STEPS, (0..12 * 13 / 2).map(|_| rng.word()).collect());
    table(k::FOLDS, (0..9).map(|i| (i * 5) % (draws as u64 - 6)).collect());
    (key[k::OPS + 1], key[k::TURNS + 1], key[k::CONSTS + 1], key[k::SCALARS + 1]) = (units.len() as u64, p.turns.len() as u64, p.consts.len() as u64 / 3, p.scalars.len() as u64);
    key
}
/// The book of the entries.
fn book_of(entries: &[Vec<u16>]) -> Vec<u64> {
    let ends = entries.iter().scan(0, |s, e| {
        *s += e.len() as u64;
        Some(*s)
    });
    [BOOK_MAGIC, entries.len() as u64, 0].into_iter().chain(ends).chain(packed(&entries.concat())).collect()
}

/// A check of `key` in the program, with all words of `proof` there but those that never come, whatever its other words are.
fn check_of(b: &Both, key: &[u64], proof: &[u64], rng: &mut Rng) -> Vec<u64> {
    let n = state_words(key).unwrap();
    let mut w: Vec<u64> = (0..n).map(|_| rng.sparse()).collect();
    w[..c::LEN].fill(0);
    (w[c::MAGIC], w[c::PHASE], w[c::PROOF], w[c::FROM]) = (CHECK_MAGIC, PROGRAM, proof.len() as u64, proof.len().min(if proof.len() == PROOF + NEVER { PROOF } else { usize::MAX }) as u64);
    w[c::PAYER..c::KEY].copy_from_slice(&words(b.payer.pubkey().as_ref()));
    w[c::KEY..c::PHASE].copy_from_slice(&words(&DIGEST));
    w.extend(proof);
    w
}

fn of_check(b: &Both) -> Vec<AccountMeta> {
    vec![by(b.payer.pubkey()), ro(KEY), ro(BOOK), rw(CHECK)]
}
fn go_on(b: &mut Both, units: u32) -> Result<u64, Option<u64>> {
    let data = [&[v::CHECK_CRANK][..], &units.to_le_bytes(), &[0; 4]].concat();
    b.send(&[], of_check(b), data, &[])
}
fn lay(b: &mut Both, key: &[u64], book: &[u64], check: &[u64]) {
    b.put(KEY, PROGRAM_ID, 1 << 40, sealed(key, &DIGEST));
    b.put(BOOK, PROGRAM_ID, 1 << 40, sealed(book, &BOOK_DIGEST));
    b.put(CHECK, PROGRAM_ID, 1 << 40, bytes(check));
}
fn phase(b: &Both) -> u64 {
    word(&b.get(&CHECK).data, 8 * c::PHASE)
}

/// The words that never come, the last of a proof made here, and the operation that waits for them. A program that ended would go on to the openings in the same call, and nothing of a call is seen that ends
/// refused.
const NEVER: usize = 8;
fn wait() -> Vec<u16> {
    vec![op::WORD as u16, (PROOF + NEVER - 1) as u16, 0, 0, 0, 0]
}

/// Calls of `units` until the program is at the unit `end`: how many both took, or `None` when both refused.
fn run(b: &mut Both, end: usize, mut units: u32) -> Option<usize> {
    for calls in 1..=400 {
        let was = b.get(&CHECK).data;
        match go_on(b, units) {
            Err(_) => return None,
            // What the machine charges is what it may cost, with a little for the walk of the accounts.
            Ok(n) => assert!(n <= u64::from(units) + 1_000, "{n} units of {units}"),
        }
        let d = b.get(&CHECK).data;
        if word(&d, 8 * (c::AT + 5)) == end as u64 {
            return Some(calls);
        }
        if d == was {
            // The units do not suffice for the next piece.
            assert!(units < 1_380_000, "it waits for nothing");
            units = 1_380_000.min(2 * units);
        }
    }
    panic!("a program that does not end")
}

/// An operand: a register, or a constant.
fn any(r: &mut Rng) -> u16 {
    if r.below(5) == 0 { CONST + r.below(6) as u16 } else { r.below(REGS) as u16 }
}
/// `n` registers in a row.
fn some(r: &mut Rng, n: usize) -> u16 {
    r.below(REGS + 1 - n) as u16
}
/// Where a value goes: nowhere now and then, and then it is refused unless it is zero.
fn to(r: &mut Rng) -> u16 {
    if r.below(40) == 0 { NONE } else { some(r, 1) }
}

/// One operation of the kind `kind` that a key may have; its lists go to `lists`, of which the first is unit `at`.
fn operation(r: &mut Rng, kind: u8, at: usize, lists: &mut Vec<u16>) -> Vec<u16> {
    let o = |n: usize| kind as u16 | (n as u16) << 8;
    let here = |lists: &[u16]| (at + lists.len()) as u16;
    match kind {
        op::ABSORBED | op::WRITTEN => {
            let n = r.below(6);
            vec![o(n), some(r, n), (HEADER + r.below(100)) as u16]
        }
        op::DRAWN => {
            let n = r.below(6);
            vec![o(n), some(r, n), r.below(40) as u16]
        }
        op::SUM => {
            let (terms, products, scaled) = (r.below(6), r.below(4), r.below(4));
            let mut u = vec![o(terms), (products | scaled << 8) as u16, to(r)];
            u.extend((0..terms).map(|_| any(r)));
            for _ in 0..products {
                let (l, m) = (r.below(4), r.below(4));
                u.push((l | m << 8) as u16);
                u.extend((0..l + m).map(|_| any(r)));
            }
            (0..scaled).for_each(|_| u.extend([r.below(8) as u16, any(r)]));
            u
        }
        op::SELECT => {
            let n = r.below(9);
            let mut u = vec![o(n), to(r), r.below(100) as u16];
            (0..n).for_each(|_| u.extend([r.below(64) as u16, any(r)]));
            u
        }
        op::WORD => vec![o(0), r.below(100) as u16, 0, 0, 0, 0],
        op::SAME => {
            let i = r.below(100) as u16;
            vec![o(0), i, i]
        }
        op::RING => vec![o(0), to(r), any(r), r.below(60) as u16],
        op::FROB => {
            let n = r.below(5);
            [vec![o(n), to(r), any(r)], (0..2 * n).map(|_| any(r)).collect()].concat()
        }
        op::GRIND => vec![o(0), r.below(40) as u16, 0],
        op::MUL | op::ADD => vec![o(0), to(r), any(r), any(r)],
        op::MUL_ADD => vec![o(0), to(r), any(r), any(r), any(r)],
        op::TABLE => {
            let n = 1 + r.below(6);
            let len = 1 + r.below(1 << n);
            vec![o(n), some(r, len), len as u16, some(r, n)]
        }
        op::HALVE => {
            let n = r.below(80);
            vec![o(0), some(r, n), n as u16, some(r, 2 * n)]
        }
        op::ROUNDS => {
            let (d, n) = (1 + r.below(5), r.below(5));
            vec![o(d), some(r, n + 1), n as u16, any(r), (HEADER + r.below(20)) as u16, r.below(30) as u16, r.below(4) as u16]
        }
        op::QUADS => {
            let n = r.below(8);
            vec![o(0), some(r, n + 1), n as u16, any(r), (HEADER + r.below(20)) as u16, r.below(20) as u16]
        }
        op::CONSTANTS => vec![o(0), some(r, 2), 0, some(r, 70), some(r, 64), any(r), any(r)],
        op::ROWS => vec![o(0), some(r, 3), 1, some(r, 70), some(r, 70), some(r, 8), any(r), any(r)],
        op::COPY => {
            let n = r.below(9);
            [vec![o(0), some(r, n), n as u16], (0..n).map(|_| any(r)).collect()].concat()
        }
        op::MOVE => {
            let n = r.below(30);
            vec![o(0), some(r, n), n as u16, some(r, n)]
        }
        op::PROD => {
            let n = r.below(4);
            let mut u = vec![o(n), to(r)];
            for _ in 0..n {
                let run = r.below(8);
                u.extend([some(r, 8) | (run as u16) << 13, if r.below(3) == 0 { CONST + 1 } else { some(r, 8) }]);
            }
            u
        }
        op::DOT => {
            let (n, terms) = (r.below(5), r.below(5));
            [vec![o(n), terms as u16, to(r)], (0..terms + 2 * n).map(|_| any(r)).collect()].concat()
        }
        op::BITS => {
            let n = [0, 1, 7, 63, 64, 70][r.below(6)];
            vec![o(n), to(r), r.below(100) as u16, some(r, n)]
        }
        op::GATHER => {
            let n = r.below(6);
            [vec![o(n), to(r), some(r, n), if r.below(2) == 0 { NONE } else { any(r) }], (0..n).map(|_| any(r)).collect()].concat()
        }
        op::LAY => {
            let runs: Vec<usize> = (0..r.below(6)).map(|_| r.below(9)).collect();
            let mut u = vec![o(runs.len()), some(r, runs.iter().sum::<usize>().max(6))];
            for n in runs {
                u.extend(if n == 1 { [any(r), 1] } else { [some(r, n), n as u16] });
            }
            u
        }
        op::INDEX => {
            let (n, low, i) = (r.below(30), r.below(4), here(lists));
            lists.extend((0..n).map(|_| r.below(64) as u16));
            vec![o(low), some(r, n), n as u16, i, some(r, 8), some(r, 64)]
        }
        op::SELECTORS => {
            let (n, vars, i) = (r.below(12), 5 + r.below(18), here(lists));
            for _ in 0..n {
                let depth = r.below(vars + 1);
                let place = r.word() & ((1 << depth) - 1);
                // Often a block beside the one before.
                lists.extend([depth as u16 | (place >> 16 << 5) as u16, if r.below(2) == 0 { place as u16 } else { place as u16 & 3 }]);
            }
            vec![o(vars), some(r, n + 1 + vars), n as u16, i, some(r, vars)]
        }
        op::TILING => {
            let (a, m, b, n, i) = (r.below(9), 1 + r.below(4), r.below(12), r.below(6), here(lists));
            lists.extend([a, m, b, n].map(|x| x as u16));
            for (vars, covers) in [(a, m), (b, n)] {
                for j in 0..covers {
                    let free = r.below(vars + 2);
                    lists.extend([(free | usize::from(j + 1 == covers && r.below(2) == 0) << 8) as u16, r.below(1 << (vars - free.min(vars))) as u16]);
                }
            }
            lists.extend((0..m * n).map(|_| r.below(20) as u16));
            vec![o(6 + a + b), some(r, 2 + m + n + a), i, some(r, 6 + a + b), some(r, 6 + a + b), some(r, 20)]
        }
        op::HORNER | op::SCALE => {
            let n = r.below(40);
            vec![o(0), some(r, if kind == op::SCALE { n } else { 1 }), n as u16, some(r, n), any(r)]
        }
        op::INNER => {
            let n = r.below(40);
            vec![o(0), some(r, 1), n as u16, some(r, n), some(r, n)]
        }
        op::RUNS => {
            let vars = 1 + r.below(9);
            let most = r.below(vars.min(4) + 1);
            let squares = most.max(1) + r.below(3);
            let (more, places, steps, outs, i) = (r.below(4), r.below(9), r.below(12), 1 + r.below(3), here(lists));
            lists.extend([vars, most, squares, more, places, steps, outs].map(|x| x as u16));
            (0..more).for_each(|j| lists.extend([r.below(squares + j) as u16, r.below(squares + j) as u16]));
            for _ in 0..places {
                let top = 1 + r.below(vars);
                let top = if r.below(3) == 0 { top } else { vars };
                let free = r.below(top);
                lists.extend([(free | top << 8) as u16, r.below(1 << (top - free)) as u16]);
            }
            for j in 0..steps {
                let mut value = || if r.below(6) == 0 { NONE } else { r.below(squares + more + most + places + j) as u16 };
                let (u, v, w) = (value(), value(), Some(value()).filter(|w| *w != NONE).unwrap_or(0));
                lists.extend([u, v, if r.below(2) == 0 { w } else { 1 << 15 | r.below(6) as u16 }]);
            }
            lists.extend((0..outs).map(|_| r.below(squares + more + most + places + steps) as u16));
            vec![o(0), some(r, outs + vars + squares + more + most + places + steps), i, some(r, vars), any(r), some(r, 6)]
        }
        _ => vec![o(0)],
    }
}

/// The two entries of a book: constants of rows below 70, and terms.
fn entries(r: &mut Rng) -> Vec<Vec<u16>> {
    let mut constants = Vec::new();
    for _ in 0..r.below(7) {
        let n = r.below(6);
        constants.push((r.below(3) << 8 | r.below(2) << 11) as u16);
        constants.extend((0..4).map(|_| r.word() as u16));
        constants.push(n as u16);
        constants.extend((0..n).map(|_| r.below(70) as u16));
    }
    let mut terms = Vec::new();
    for _ in 0..r.below(12) {
        let n = r.below(6);
        terms.extend([(r.below(8) | r.below(3) << 8 | r.below(8) << 10) as u16, r.below(70) as u16, n as u16]);
        terms.extend((0..n).map(|_| r.below(70) as u16));
    }
    vec![constants, terms]
}

fn constants(r: &mut Rng) -> (Vec<u64>, Vec<u64>) {
    ([vec![0, 0, 0, 1, 0, 0], (0..12).map(|_| r.sparse()).collect()].concat(), (0..24).map(|_| r.sparse()).collect())
}

const PROOF: usize = 300;
const DRAWS: usize = 60;
const BUDGETS: [u32; 5] = [14_000, 30_000, 100_000, 400_000, 1_380_000];

/// `n` keys of one operation of the kind, each in calls of some size.
fn each(kind: u8, n: usize) {
    let mut b = checker_programs();
    b.quiet = true;
    let mut r = Rng(u64::from(kind) << 32 | 1);
    let (mut done, mut calls) = (0, 0);
    for _ in 0..n {
        let (consts, scalars) = constants(&mut r);
        let mut p = Program { consts, scalars, ..Program::default() };
        // The lists come after the operation and the one that waits, wherever that is.
        let was = Rng(r.0);
        let ops = operation(&mut r, kind, 0, &mut vec![]);
        r = was;
        p.ops = [operation(&mut r, kind, ops.len() + wait().len(), &mut p.lists), wait()].concat();
        p.turns = vec![NEVER as u64 | 1 << 32];
        let key = key_of(&p, DRAWS, PROOF + NEVER, &mut r);
        let proof: Vec<u64> = (0..PROOF + NEVER).map(|_| if kind == op::WORD { 0 } else { r.sparse() }).collect();
        let mut check = check_of(&b, &key, &proof, &mut r);
        (check[c::AT + 2], check[c::AT + 3]) = (PROOF as u64, DRAWS as u64);
        let book = book_of(&entries(&mut r));
        lay(&mut b, &key, &book, &check);
        let units = BUDGETS[r.below(BUDGETS.len())];
        if let Some(n) = run(&mut b, ops.len(), units) {
            (done, calls) = (done + 1, calls + n);
        }
    }
    println!("operation {kind}: {n} keys, {done} done, {calls} calls");
    assert!(4 * done > 3 * n);
}

macro_rules! operations {
    ($($name:ident $kind:ident $n:literal;)*) => { $(#[test] fn $name() { each(op::$kind, $n) })* };
}
operations! {
    absorbed ABSORBED 60; drawn DRAWN 60; written WRITTEN 60; sum SUM 200; select SELECT 100; a_word WORD 20; same SAME 20; ring RING 20; frob FROB 40; grind GRIND 20; mul MUL 100; add ADD 100;
    mul_add MUL_ADD 100; table TABLE 80; halve HALVE 60; rounds ROUNDS 80; quads QUADS 60; rows_constants CONSTANTS 80; rows ROWS 100; copy COPY 40; move_ MOVE 40; prod PROD 100; dot DOT 100; bits BITS 80;
    gather GATHER 100; lay_ LAY 80; index INDEX 60; selectors SELECTORS 100; tiling TILING 100; horner HORNER 60; scale SCALE 60; inner INNER 60; runs RUNS 200;
}

/// Programs of many operations beside a transcript that they have go on, with bodies that they call, in calls of any size and over a proof that arrives a word at a time.
#[test]
fn programs_beside_their_transcripts() {
    let mut b = checker_programs();
    b.quiet = true;
    let mut r = Rng(99);
    let turn = |absorb: usize, draw: usize, times: usize| absorb as u64 | (draw as u64) << 16 | (times as u64) << 32;
    let (mut done, mut calls) = (0, 0);
    for i in 0..60 {
        let (consts, scalars) = constants(&mut r);
        let mut p = Program { consts, scalars, ..Program::default() };
        let lays = 1 + r.below(3);
        let word = r.word();
        // 45 words absorbed in one turn, then 3 six times over, a turn with laid words, one that draws nothing, and the rest.
        p.turns = vec![turn(45, 3, 1), turn(3, 3, 6), turn(5, 20, 1) | LAID_TURN, word, turn(7, 0, 1), turn(PROOF - 45 - 18 - 5 - 7, 19, 1), turn(NEVER, 0, 1)];
        let read = |o: u8, n: u16, dst: u16, at: u16| vec![o as u16 | n << 8, dst, at];
        // A unit that is never run, for a check whose next unit is zero is at its program's start. Then a body: the next absorbed value by the next drawn, and back.
        let body = [vec![0], read(op::ABSORBED, 1, 4, 0), read(op::DRAWN, 1, 5, 0), vec![op::MUL_ADD as u16, 0, 0, 4, 5, op::RET as u16]].concat();
        let start = body.len();
        let mut ops = [body, read(op::ABSORBED, 1, 10, 42)].concat();
        for j in 0..6u16 {
            ops.extend([op::CALL as u16 | 2 << 8, 0, 1, 45 + 3 * j, 3 + 3 * j, 10, 3, CONST + 2, 1]);
            ops.extend(vec![op::LAY as u16 | 1 << 8, 20 + 2 * j, 0, 2]);
        }
        ops.extend(read(op::WRITTEN, 1, 60, 64));
        ops.extend([op::LAID as u16, 70, lays as u16]);
        ops.extend((0..lays).map(|_| any(&mut r)));
        ops.extend(read(op::DRAWN, 5, 80, 22));
        // Now the operations that read nothing, and some that read what is there.
        for _ in 0..4 {
            let kind = [op::SUM, op::MUL, op::PROD, op::DOT, op::GATHER, op::COPY, op::SCALE, op::ABSORBED, op::QUADS, op::BITS][r.below(10)];
            ops.extend(operation(&mut r, kind, 0, &mut vec![]).into_iter().map(|u| if u == NONE && kind != op::GATHER { 3 } else { u }));
        }
        let end = ops.len();
        ops.extend(wait());
        p.ops = ops;
        let mut key = key_of(&p, 60, PROOF + NEVER, &mut r);
        key[k::START] = start as u64;
        assert_eq!(p.turns.iter().enumerate().filter(|(i, _)| *i != 3).map(|(_, t)| (t & 0xffff) * (*t << 1 >> 33)).sum::<u64>(), (PROOF + NEVER) as u64);
        let proof: Vec<u64> = (0..PROOF + NEVER).map(|_| r.sparse()).collect();
        let mut check = check_of(&b, &key, &proof, &mut r);
        let slowly = i % 3 == 0;
        // Without a piece marked what is there is the words before the payer's own.
        if slowly {
            check[c::FROM] = 20;
        }
        lay(&mut b, &key, &book_of(&entries(&mut r)), &check);
        let units = BUDGETS[r.below(BUDGETS.len())];
        while slowly && check[c::FROM] < PROOF as u64 {
            if go_on(&mut b, units).is_err() {
                break;
            }
            check = words(&b.get(&CHECK).data);
            check[c::FROM] = (check[c::FROM] + r.below(40) as u64).min(PROOF as u64);
            b.put(CHECK, PROGRAM_ID, 1 << 40, bytes(&check));
        }
        if let Some(n) = run(&mut b, end, units) {
            (done, calls) = (done + 1, calls + n);
        }
    }
    println!("{done} of 60 programs to their end, {calls} calls");
    assert!(done > 50);
}

/// Programs of a thousand small operations of one kind: a call costs no more than it charges, however little each of them is.
#[test]
fn what_small_operations_cost() {
    let mut b = checker_programs();
    b.quiet = true;
    let mut r = Rng(21);
    for kind in [op::ABSORBED, op::DRAWN, op::SUM, op::SELECT, op::SAME, op::GRIND, op::MUL, op::ADD, op::MUL_ADD, op::HALVE, op::COPY, op::MOVE, op::PROD, op::DOT, op::BITS, op::GATHER, op::LAY] {
        let (consts, scalars) = constants(&mut r);
        let mut p = Program { consts, scalars, turns: vec![NEVER as u64 | 1 << 32], ..Program::default() };
        for _ in 0..1_000 {
            let mut o = operation(&mut r, kind, 0, &mut vec![]);
            let to = if matches!(kind, op::SUM | op::DOT) { 2 } else { 1 };
            o[to] = if o[to] == NONE { 3 } else { o[to] };
            p.ops.extend(o);
        }
        let end = p.ops.len();
        p.ops.extend(wait());
        let key = key_of(&p, DRAWS, PROOF + NEVER, &mut r);
        let mut proof: Vec<u64> = (0..PROOF + NEVER).map(|_| r.sparse()).collect();
        proof[0] |= 1;
        let mut check = check_of(&b, &key, &proof, &mut r);
        (check[c::AT + 2], check[c::AT + 3]) = (PROOF as u64, DRAWS as u64);
        lay(&mut b, &key, &book_of(&[]), &check);
        let calls = run(&mut b, end, 1_330_000);
        println!("a thousand of operation {kind}: {calls:?} calls");
        assert!(calls.is_some());
    }
}

/// Whatever the key, the program and the book are, both go on with a check alike or both refuse it.
#[test]
fn any_key_and_book() {
    let mut b = checker_programs();
    b.quiet = true;
    let mut r = Rng(7);
    let mut ends = [0; 3];
    for _ in 0..1_500 {
        let unit = |r: &mut Rng| match r.below(8) {
            0 => r.word() as u16,
            1 => CONST + r.below(6) as u16,
            2 => NONE,
            3 => 190 + r.below(12) as u16,
            4 => r.below(24) as u16,
            _ => r.below(6) as u16,
        };
        let mut ops: Vec<u16> = (0..60).map(|_| unit(&mut r)).collect();
        let mut at = 0;
        while at < 40 {
            ops[at] = r.below(38) as u16 | [0u16, 1, 2, 3, 8, 255][r.below(6)] << 8;
            at += 3 + r.below(6);
        }
        let rows: Vec<Vec<u16>> = [13, 27].map(|n| (0..n).map(|_| unit(&mut r)).collect()).to_vec();
        let (consts, scalars) = constants(&mut r);
        let p = Program { ops, consts, scalars, turns: vec![], lists: vec![] };
        let mut key = key_of(&p, 24, PROOF, &mut r);
        let proof = vec![5; PROOF];
        let mut check = check_of(&b, &key, &proof, &mut r);
        (check[c::AT + 2], check[c::AT + 3]) = (PROOF as u64, 24);
        let mut book = book_of(&rows);
        if r.below(4) == 0 {
            let at = r.below(k::LEN);
            key[at] = [0, 1, 2, 7, 40, 64, key.len() as u64, u64::MAX - r.below(4) as u64][r.below(8)];
        }
        if r.below(8) == 0 {
            let at = r.below(book.len());
            book[at] = [0, 5, 1 << 20, u64::MAX - r.below(4) as u64][r.below(4)];
        }
        lay(&mut b, &key, &book, &check);
        let units = [16_000, 60_000, 1_380_000][r.below(3)];
        let mut end = 0;
        for _ in 0..6 {
            match go_on(&mut b, units) {
                Err(_) => {
                    end = 1;
                    break;
                }
                Ok(_) if phase(&b) != PROGRAM => {
                    end = 2;
                    break;
                }
                Ok(_) => {}
            }
        }
        ends[end] += 1;
    }
    println!("under way, refused, over: {ends:?}");
    assert!(ends.iter().all(|n| *n > 20));
}

/// The openings on words that are no proof: the queries in order, the factors, and the fibers and the tree of the first stage, whose root is not the transcript's.
#[test]
fn openings_of_any_words() {
    let mut b = checker_programs();
    b.quiet = true;
    let mut r = Rng(5);
    for i in 0..60 {
        let p = Program { ops: vec![op::END as u16], ..Program::default() };
        let key = key_of(&p, DRAWS, PROOF, &mut r);
        let proof: Vec<u64> = (0..PROOF + 7 * 16 + 7 * 4 * 8 + 500).map(|_| r.sparse()).collect();
        let mut check = check_of(&b, &key, &proof, &mut r);
        check[c::PHASE] = FACTORS;
        if i % 2 == 0 {
            // Some of the queries are one.
            (0..7).for_each(|j| check[c::LEN + 2 + j] = r.below(9) as u64);
        }
        lay(&mut b, &key, &book_of(&entries(&mut r)), &check);
        let mut units = BUDGETS[r.below(3)];
        loop {
            let was = b.get(&CHECK).data;
            if go_on(&mut b, units).is_err() {
                break;
            }
            if b.get(&CHECK).data == was {
                assert!(units < 1_380_000, "it waits for nothing");
                units = 1_380_000.min(2 * units);
            }
        }
        // The root of its first tree is not the proof's, which the call finds that comes to it.
        assert!(phase(&b) >= machine::LEAVES);
    }
}

fn opening(b: &Both) -> Vec<AccountMeta> {
    vec![by(b.payer.pubkey()), ro(KEY), rw(CHECK)]
}
fn write(id: u64, i: u32, piece: &[u8]) -> Vec<u8> {
    [&[v::CHECK_WRITE][..], &id.to_le_bytes(), &i.to_le_bytes(), piece].concat()
}

/// A check is opened, and its proof written in any order, some of it twice; what is no piece of it neither program writes.
#[test]
fn a_proof_arrives() {
    let mut b = checker_programs();
    b.quiet = true;
    let mut r = Rng(3);
    let p = Program { ops: vec![op::END as u16], ..Program::default() };
    let key = key_of(&p, DRAWS, PROOF, &mut r);
    let (state, from) = (state_words(&key).unwrap(), machine::written_from(&key));
    let own: Vec<u8> = (0..3 * pieces::PIECE + 80).map(|_| r.word() as u8).collect();
    let open = |id: u64| [&[v::CHECK_OPEN][..], &id.to_le_bytes()].concat();
    b.put(KEY, PROGRAM_ID, 1 << 40, sealed(&key, &DIGEST));
    // One without a word of its own, and one with something in it.
    for (len, was) in [(8 * (state + from), 0), (8 * (state + from) + 64, 1)] {
        let mut d = vec![0; len];
        d[8 * c::LEN - 1] = was;
        b.put(CHECK, PROGRAM_ID, 1 << 40, d);
        assert!(b.send(&[], opening(&b), open(5), &[]).is_err());
    }
    // The words after the first forty may be anything.
    let mut d = vec![0x5a; 8 * (state + from) + own.len()];
    d[..8 * c::LEN].fill(0);
    b.put(CHECK, PROGRAM_ID, 1 << 40, d);
    b.quiet = false;
    b.send(&[], opening(&b), open(5), &[]).unwrap();
    assert!(b.send(&[], opening(&b), open(5), &[]).is_err());
    let to = vec![by(b.payer.pubkey()), rw(CHECK)];
    for i in [3, 1, 1, 0, 2, 3] {
        b.send(&[], to.clone(), write(5, i, &own[pieces::range(i as usize, own.len()).unwrap()]), &[]).unwrap();
    }
    let d = b.get(&CHECK).data;
    assert_eq!(&d[8 * (state + from)..], own);
    assert_eq!(machine::there(&words(&d)), (from + own.len() / 8) as u64);
    // One that is there stays; others are none of this proof.
    b.send(&[], to.clone(), write(5, 0, &[1; pieces::PIECE]), &[]).unwrap();
    assert_eq!(b.get(&CHECK).data, d);
    for (id, i, n) in [(6, 0, pieces::PIECE), (5, 0, pieces::PIECE - 1), (5, 3, 81), (5, 3, 79), (5, 4, 80), (5, u32::MAX, 80), (5, 3, 0)] {
        assert!(b.send(&[], to.clone(), write(id, i, &vec![1; n]), &[]).is_err(), "{id} {i} {n}");
    }
}

fn again(id: u64, words: usize) -> Vec<u8> {
    [&[v::CHECK_AGAIN][..], &id.to_le_bytes(), &(words as u32).to_le_bytes()].concat()
}

/// The account of a check that ended is that of the next: whatever the first left there, the second is a check in a new account, longer or shorter than the first by what an instruction may.
#[test]
fn a_check_begins_again() {
    let (mut b, accounts, data) = to_open();
    b.send(&[], accounts, data, &[]).unwrap();
    let to = vec![by(b.payer.pubkey()), rw(CHECK)];
    let (first, new) = (u64::from_le_bytes([1; 8]), b.get(&CHECK));
    let (proof, from) = (word(&new.data, 8 * c::PROOF) as usize, word(&new.data, 8 * c::FROM) as usize);
    let state = new.data.len() / 8 - proof;
    // What a check leaves that came to its end: anything after its own words, and the phase.
    let used = {
        let mut r = Rng(17);
        let mut w = words(&new.data);
        w[c::MARKS..].iter_mut().for_each(|x| *x = r.word());
        w[c::PHASE] = DONE;
        w[c::PHASE + 2..c::ABSORBED].iter_mut().for_each(|x| *x = r.word());
        bytes(&w)
    };
    let most = 64 * (c::LEN - c::MARKS) * pieces::PIECE / 8;
    for (id, n, goes) in [
        (first + 1, proof, true),
        (first + 5, proof - 7, true),
        (first + 1, from + 1, true),
        (u64::MAX, proof + 1_280, true),
        (first + 1, proof + 1_281, false),
        (first + 1, from, false),
        (first + 1, 0, false),
        (first + 1, from + most + 1, false),
        (first - 1, proof, false),
    ] {
        b.put(CHECK, PROGRAM_ID, 1 << 40, used.clone());
        assert_eq!(b.send(&[], to.clone(), again(id, n), &[]).is_ok(), goes, "{id} {n}");
        if goes {
            let d = words(&b.get(&CHECK).data);
            assert_eq!(d.len(), state + n);
            assert_eq!((d[c::ID], d[c::PROOF], d[c::PHASE]), (id, n as u64, machine::UPLOAD));
            assert!(d[c::MARKS..state].iter().all(|x| *x == 0) && d[c::PAYER..c::PHASE] == words(&new.data)[c::PAYER..c::PHASE]);
            // Its first piece is written as in a new one, and the transaction that begins it again does nothing more.
            let piece = vec![7; pieces::PIECE.min(8 * (n - from))];
            b.send(&[], to.clone(), write(id, 0, &piece), &[]).unwrap();
            let there = b.get(&CHECK).data;
            b.send(&[], to.clone(), again(id, n), &[]).unwrap();
            b.send(&[], to.clone(), again(id, 1), &[]).unwrap();
            assert_eq!(b.get(&CHECK).data, there);
        }
    }
}

/// A check about to be opened, one about to have the second piece of its proof, and one about to go on: the transaction, for `mutants`.
pub fn to_open() -> (Both, Vec<AccountMeta>, Vec<u8>) {
    let (mut b, mut r) = (checker_programs(), Rng(11));
    let p = Program { ops: vec![op::END as u16], ..Program::default() };
    let key = key_of(&p, DRAWS, PROOF, &mut r);
    let n = state_words(&key).unwrap() + machine::written_from(&key);
    b.put(KEY, PROGRAM_ID, 1 << 40, sealed(&key, &DIGEST));
    b.put(CHECK, PROGRAM_ID, 1 << 40, vec![0; 8 * n + 2 * pieces::PIECE + 80]);
    let accounts = opening(&b);
    (b, accounts, [&[v::CHECK_OPEN][..], &[1; 8]].concat())
}
pub fn to_write() -> (Both, Vec<AccountMeta>, Vec<u8>) {
    let (mut b, accounts, data) = to_open();
    b.send(&[], accounts, data, &[]).unwrap();
    let accounts = vec![by(b.payer.pubkey()), rw(CHECK)];
    (b, accounts, write(u64::from_le_bytes([1; 8]), 2, &[9; 80]))
}
pub fn to_begin_again() -> (Both, Vec<AccountMeta>, Vec<u8>) {
    let (mut b, accounts, data) = to_write();
    b.send(&[], accounts, data, &[]).unwrap();
    let n = word(&b.get(&CHECK).data, 8 * c::PROOF) as usize;
    let accounts = vec![by(b.payer.pubkey()), rw(CHECK)];
    (b, accounts, again(u64::from_le_bytes([2; 8]), n + 40))
}
pub fn to_go_on() -> (Both, Vec<AccountMeta>, Vec<u8>) {
    let (mut b, mut r) = (checker_programs(), Rng(12));
    let (consts, scalars) = constants(&mut r);
    let mut p = Program { consts, scalars, turns: vec![45 | 3 << 16 | 1 << 32, 255 | 57 << 16 | 1 << 32, NEVER as u64 | 1 << 32], ..Program::default() };
    p.ops = [vec![op::ABSORBED as u16 | 2 << 8, 1, 39, op::DRAWN as u16 | 1 << 8, 3, 0], vec![op::MUL as u16, 4, 1, 3, op::TABLE as u16 | 3 << 8, 10, 8, 1], wait()].concat();
    let key = key_of(&p, DRAWS, PROOF + NEVER, &mut r);
    let proof: Vec<u64> = (0..PROOF + NEVER).map(|_| r.sparse()).collect();
    let check = check_of(&b, &key, &proof, &mut r);
    lay(&mut b, &key, &book_of(&entries(&mut r)), &check);
    let accounts = of_check(&b);
    (b, accounts, [&[v::CHECK_CRANK][..], &1_300_000u32.to_le_bytes(), &[0; 4]].concat())
}

/// Real proofs, checked to the end with what each program says it cost.
#[test]
#[ignore = "SSQ_PROOFS says where keys, books and proofs are"]
fn whole_proofs() {
    let dir = std::env::var("SSQ_PROOFS").unwrap();
    for n in 0.. {
        let read = |x: &str| std::fs::read(format!("{dir}/{n}.{x}"));
        let Ok(sealed_key) = read("key") else { break };
        let (book, proof) = (read("book").unwrap(), read("proof").unwrap());
        let key = words(&sealed_key[88..]);
        let own = &proof[8 * machine::written_from(&key)..];
        let mut b = checker_programs();
        b.quiet = true;
        b.put(KEY, PROGRAM_ID, 1 << 40, sealed_key.clone());
        b.put(BOOK, PROGRAM_ID, 1 << 40, book);
        b.put(CHECK, PROGRAM_ID, 1 << 40, vec![0; 8 * state_words(&key).unwrap() + proof.len()]);
        b.send(&[], opening(&b), [&[v::CHECK_OPEN][..], &[1; 8]].concat(), &[]).unwrap();
        let mut spent = Vec::new();
        let mut rest = own.chunks(pieces::PIECE).enumerate();
        while phase(&b) != DONE {
            if let Some((i, piece)) = rest.next() {
                b.send(&[], vec![by(b.payer.pubkey()), rw(CHECK)], write(u64::from_le_bytes([1; 8]), i as u32, piece), &[]).unwrap();
            }
            let was = phase(&b);
            let (rust, lean) = b.both(of_check(&b), [&[v::CHECK_CRANK][..], &1_330_000u32.to_le_bytes(), &[0; 4]].concat());
            assert!(lean <= 1_331_000, "call {} in phase {was}: {lean}", spent.len());
            spent.push((was, rust, lean));
        }
        let sum = |f: fn(&(u64, u64, u64)) -> u64| spent.iter().map(f).sum::<u64>();
        println!("proof {n}: {} calls, rust {} units, lean {}; by call (phase, rust, lean): {spent:?}", spent.len(), sum(|s| s.1), sum(|s| s.2));
    }
}

impl Both {
    /// A transaction that both take, and what each says it cost.
    fn both(&mut self, accounts: Vec<AccountMeta>, data: Vec<u8>) -> (u64, u64) {
        let limit = Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data: [&[2][..], &1_400_000u32.to_le_bytes()].concat() };
        let ixs = [limit, Instruction { program_id: PROGRAM_ID, accounts: accounts.clone(), data: data.clone() }];
        self.rust.expire_blockhash();
        let tx = Transaction::new_signed_with_payer(&ixs, Some(&self.payer.pubkey()), &[&self.payer], self.rust.latest_blockhash());
        let rust = self.rust.simulate_transaction(tx).unwrap().meta.compute_units_consumed;
        (rust, self.send(&[], accounts, data, &[]).unwrap())
    }
}
