// SPDX-License-Identifier: AGPL-3.0-or-later
//! A treasury's floor and circuit as L1 reads them.
//!
//! A treasury's key names a floor (`unit * count` lamports an update at most), a circuit and an owner. That the circuit keeps the floor
//! and is never stuck is a Lean statement, `VaultAdmits (Claim.mk floor circuit)` (`PanZk.ZkLean.VaultFloor`), and what shows it is a
//! proof that the kernel accepts a proof of it: a run of the `.zolean` book, whose statement is two roots made of an environment and of the
//! statement's own digest. L1 checks such a proof as it checks a batch's ([`crate::semvm`]), under a key the instance names. This
//! module says which roots: it writes the claim about the floor and the circuit it is *given* as the kernel's term, and hashes that
//! ([`Checker::roots`]). A proof of a weaker floor, of another circuit or in another environment has other roots.
//!
//! An update of a treasury is shown to L1 by the circuit's wires: L1 evaluates the gates ([`satisfied`], Lean `CircuitSat`).
//!
//! A number is written by its bits (Lean `num`), an application a bit and one more, whatever its size; the index of a private wire is a
//! numeral of the kernel's. An application is two compressions, and a gate five applications besides its numbers. [`Terms`] keeps the
//! digests of the constants. A statement of large numbers is more than a call's units, so numbers may be made before it, a call each
//! ([`Terms::make`]); [`Terms::first`] says which.

use crate::claim_run::{Reader, Refused};
use crate::ledger_run::{Dg, ZERO, compress};
use dsig_field::keccak::digest50_framed;

type Res<T = ()> = Result<T, Refused>;
type D50 = [u8; 50];

// `PanZk.ZkLean.SemVmBook`'s domains, as `panzk_zkvm::zolean` has them.
const LEVEL: u64 = 0x5A4C_4C56_4C4E_4431;
const EXPR: u64 = 0x5A4C_4558_504E_4431;
const PRE: u64 = 0x5A4F_4C4E_5052_4531;
const GOAL: u64 = 0x5A4F_4C4E_474F_414C;
/// Tags of a constant and of an application, both closed and without parameters.
const CONST: u64 = 3;
const APP: u64 = 4;

/// The kernel's ids of the constants a claim is written with, in the order of [`Checker::ids`].
pub mod id {
    pub const HEAD: usize = 0;
    pub const CLAIM: usize = 1;
    pub const FLOOR: usize = 2;
    pub const ZERO: usize = 3;
    pub const SUCC: usize = 4;
    pub const INP: usize = 5;
    pub const OUT: usize = 6;
    pub const WIT: usize = 7;
    pub const LIT: usize = 8;
    pub const MUL: usize = 9;
    pub const ADD: usize = 10;
    pub const NIL: usize = 11;
    pub const CONS: usize = 12;
    pub const CIRCUIT: usize = 13;
    /// What a number is of its bits, and the bits: none, a zero and the rest, a one and the rest.
    pub const NUM: usize = 14;
    pub const BITS: usize = 15;
    pub const B0: usize = 16;
    pub const B1: usize = 17;
    pub const COUNT: usize = 18;
}

/// Bytes of a [`Checker`] as an instance's configuration has it.
pub const CHECKER: usize = 32 + 48 + 8 * id::COUNT;
/// The entry's arguments and mode of a run about a closed theorem are the key's constants; its mode is hashed too.
const THEOREM: u64 = 0;

/// How an instance has treasuries' floors established: the digest of the key under which L1 checks proofs of the `.zolean` book, the root of
/// the environment the statement is in, and the ids there.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C)]
pub struct Checker {
    pub key: Dg,
    pub env: [u64; 6],
    pub ids: [u64; id::COUNT],
}

fn word(b: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes"))
}

impl Checker {
    pub fn from_bytes(b: &[u8; CHECKER]) -> Self {
        Checker { key: core::array::from_fn(|i| word(b, i)), env: core::array::from_fn(|i| word(b, 4 + i)), ids: core::array::from_fn(|i| word(b, 10 + i)) }
    }

    pub fn to_bytes(&self) -> [u8; CHECKER] {
        let mut b = [0; CHECKER];
        let words = self.key.iter().chain(&self.env).chain(&self.ids);
        b.chunks_exact_mut(8).zip(words).for_each(|(b, w)| b.copy_from_slice(&w.to_le_bytes()));
        b
    }

    /// What the numbers of a floor mean: the environment and the ids, without the key.
    pub fn interface(&self) -> D50 {
        digest50_framed(b"solana-squared.vault-floor.interface/v3", &[&self.to_bytes()[32..]])
    }

    /// The digest an account's floor goes by.
    pub fn floor(&self, unit: u64, count: u64) -> D50 {
        floor_digest(&self.interface(), unit, count)
    }

    /// The digest an instance's name has it by.
    pub fn digest(&self) -> D50 {
        digest50_framed(b"solana-squared.floor-checker/v1", &[&self.to_bytes()])
    }

    /// The digest of `VaultAdmits (Claim.mk (FloorSpec.mk unit count) circuit)` as the kernel hashes terms.
    fn goal(t: &mut Terms, unit: u64, count: u64, circuit: &Circuit) -> Res<Dg> {
        let of = t.constants;
        let mut seen = Seen::default();
        let two = |f: usize, a: &Dg, b: &Dg| app(&app(&of[f], a), b);
        let mut gates = of[id::NIL];
        for g in circuit.gates().rev() {
            let mut x = of[if g.mul { id::MUL } else { id::ADD }];
            for w in g.wires {
                let w = match w {
                    Wire::Inp => of[id::INP],
                    Wire::Out => of[id::OUT],
                    Wire::Wit(i) => app(&of[id::WIT], &t.index(i)?),
                    Wire::Lit(n) => app(&of[id::LIT], &t.number(n, &mut seen)),
                };
                x = app(&x, &w);
            }
            gates = two(id::CONS, &x, &gates);
        }
        let floor = two(id::FLOOR, &t.number(unit, &mut seen), &t.number(count, &mut seen));
        let circuit = two(id::CIRCUIT, &t.number(circuit.rows, &mut seen), &gates);
        Ok(app(&of[id::HEAD], &two(id::CLAIM, &floor, &circuit)))
    }

    /// The roots before and after of a run of the `.zolean` book that accepts a closed proof that the circuit is admitted for the floor.
    pub fn roots(&self, t: &mut Terms, unit: u64, count: u64, circuit: &Circuit) -> Res<(Dg, Dg)> {
        let g = Self::goal(t, unit, count, circuit)?;
        let more = compress(&[GOAL ^ 1, g[0], g[1], g[2]], &[g[3], 0, 0, 0]);
        let (e, depth) = (&self.env, self.env[5] & 0xFF);
        // A theorem that imports nothing: the digest of its ports is zero.
        let p = compress(&[PRE, e[0], e[1], e[2]], &[e[3], e[4], e[5], depth]);
        let pre = compress(&compress(&p, &ZERO), &[0, 0, depth, 0]);
        let goal = compress(&[GOAL, g[0], g[1], g[2]], &[g[3], more[0], more[1], THEOREM]);
        Ok((pre, compress(&pre, &goal)))
    }
}

/// [`Checker::floor`] of an interface's digest.
pub fn floor_digest(interface: &D50, unit: u64, count: u64) -> D50 {
    digest50_framed(b"solana-squared.vault-floor/v1", &[interface, &unit.to_le_bytes(), &count.to_le_bytes()])
}

fn app(f: &Dg, a: &Dg) -> Dg {
    let p = compress(f, a);
    compress(&[EXPR, APP, p[0], p[1]], &[p[2], p[3], 0, 0])
}

/// Numbers kept.
pub const KEPT: usize = 4;
/// The largest index of a private wire in a statement.
const INDEX: usize = 64;
/// Applications for which one call has units, with the rest of what it does.
pub const APPS: u32 = 80;

/// The digests of the constants, of the wires' indices up to the largest one met, and of some numbers.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Terms {
    constants: [Dg; id::COUNT],
    index: [Dg; INDEX + 1],
    /// How many of the indices are made, zero's among them.
    indices: u64,
    kept: [(u64, Dg); KEPT],
    /// How many numbers were kept. The next takes the place of the oldest.
    count: u64,
}

/// The numbers one statement has written last: a floor's unit is a wire of its circuit too.
#[derive(Default)]
struct Seen {
    last: [(u64, Dg); 4],
    count: usize,
}

/// Applications in a number: one a bit, and the number of them.
pub fn apps(n: u64) -> u32 {
    65 - n.leading_zeros()
}

impl Terms {
    pub const EMPTY: Self = Terms { constants: [ZERO; id::COUNT], index: [ZERO; INDEX + 1], indices: 0, kept: [(0, ZERO); KEPT], count: 0 };

    /// Begin with the constants of `c`.
    pub fn begin(&mut self, c: &Checker) {
        *self = Self::EMPTY;
        let nil = compress(&[LEVEL, 5, 0, 0], &ZERO);
        for (d, i) in self.constants.iter_mut().zip(&c.ids) {
            *d = compress(&[EXPR, CONST, *i, 0], &nil);
        }
        (self.index[0], self.indices) = (self.constants[id::ZERO], 1);
    }

    /// The digest of the index `n`, a numeral.
    fn index(&mut self, n: u64) -> Res<Dg> {
        if n > INDEX as u64 {
            return Err(Refused::Numeral);
        }
        while self.indices <= n {
            let i = self.indices as usize;
            self.index[i] = app(&self.constants[id::SUCC], &self.index[i - 1]);
            self.indices += 1;
        }
        Ok(self.index[n as usize])
    }

    /// The digest of the number `n`, by its bits from the highest (Lean `numE`).
    fn by_bits(&self, n: u64) -> Dg {
        let of = &self.constants;
        let bits = (0..64 - n.leading_zeros()).rev().fold(of[id::BITS], |x, i| app(&of[if n >> i & 1 == 1 { id::B1 } else { id::B0 }], &x));
        app(&of[id::NUM], &bits)
    }

    fn number(&self, n: u64, seen: &mut Seen) -> Dg {
        let kept = self.kept.iter().take(self.count as usize);
        if let Some(k) = kept.chain(seen.last.iter().take(seen.count)).find(|k| k.0 == n) {
            return k.1;
        }
        let d = self.by_bits(n);
        seen.last[seen.count % seen.last.len()] = (n, d);
        seen.count += 1;
        d
    }

    /// Whether the number `n` is kept.
    pub fn has(&self, n: u64) -> bool {
        self.kept.iter().take(self.count as usize).any(|k| k.0 == n)
    }

    /// Keep the number `n`.
    pub fn make(&mut self, n: u64) {
        if !self.has(n) {
            self.kept[self.count as usize % KEPT] = (n, self.by_bits(n));
            self.count += 1;
        }
    }

    /// The numbers to make before a statement so that the rest of it is at most [`APPS`] applications, the largest first; as many as
    /// are kept, at most.
    #[cfg(feature = "std")]
    pub fn first(unit: u64, count: u64, circuit: &Circuit) -> alloc::vec::Vec<u64> {
        let of = |f: fn(Wire) -> Option<u64>| circuit.gates().flat_map(|g| g.wires).filter_map(f).collect::<alloc::vec::Vec<u64>>();
        let mut numbers = of(|w| if let Wire::Lit(n) = w { Some(n) } else { None });
        let wits = of(|w| if let Wire::Wit(i) = w { Some(i) } else { None });
        let shape = 7 + 5 * circuit.gates().count() + numbers.len() + wits.len() + wits.iter().max().map_or(0, |i| *i as usize);
        numbers.extend([unit, count, circuit.rows]);
        numbers.sort_unstable_by(|a, b| b.cmp(a));
        numbers.dedup();
        let mut left = shape as u32 + numbers.iter().map(|n| apps(*n)).sum::<u32>();
        numbers.into_iter().take(KEPT).take_while(|n| left > APPS && { left -= apps(*n); true }).collect()
    }
}

// --- The circuit ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Wire {
    Inp,
    Out,
    Wit(u64),
    Lit(u64),
}

struct Gate {
    mul: bool,
    wires: [Wire; 3],
}

const GATE: usize = 1 + 3 * 9;

/// A circuit by its code (`CircuitDesc::code`): its rows, then each gate, a multiplication or not, and its three wires.
pub struct Circuit<'a> {
    pub rows: u64,
    code: &'a [u8],
}

impl<'a> Circuit<'a> {
    pub fn read(code: &'a [u8]) -> Res<Self> {
        let (rows, gates) = code.split_at_checked(8).ok_or(Refused::Shape)?;
        let c = Circuit { rows: word(rows, 0), code };
        let good = |g: &[u8]| g[0] <= 1 && g[1..].chunks_exact(9).all(|w| w[0] >= 2 && w[0] <= 3 || w[0] <= 1 && w[1..] == [0; 8]);
        if gates.len() % GATE != 0 || !gates.chunks_exact(GATE).all(good) {
            return Err(Refused::Shape);
        }
        Ok(c)
    }

    pub fn digest(&self) -> D50 {
        digest50_framed(b"panzk.vk-refine.circuit", &[self.code])
    }

    fn gates(&self) -> impl DoubleEndedIterator<Item = Gate> + '_ {
        self.code[8..].chunks_exact(GATE).map(|g| Gate {
            mul: g[0] == 1,
            wires: core::array::from_fn(|i| {
                let w = &g[1 + 9 * i..10 + 9 * i];
                match w[0] {
                    0 => Wire::Inp,
                    1 => Wire::Out,
                    2 => Wire::Wit(word(&w[1..], 0)),
                    _ => Wire::Lit(word(&w[1..], 0)),
                }
            }),
        })
    }
}

/// Whether the circuit takes `before` to `after` (Lean `CircuitSat`), by the wires `r` holds: how many private wires a row has, then row
/// by row those and the row's output. A value past 64 bits is refused.
pub fn satisfied(c: &Circuit, before: u64, after: u64, r: &mut Reader<'_>) -> Res {
    let m = r.u8()? as usize;
    let mut pin = before;
    for _ in 0..c.rows {
        let (wits, out) = (r.take(8 * m)?, r.u64()?);
        for g in c.gates() {
            let mut v = [0; 3];
            for (v, w) in v.iter_mut().zip(g.wires) {
                *v = match w {
                    Wire::Inp => pin,
                    Wire::Out => out,
                    Wire::Wit(i) if i < m as u64 => word(wits, i as usize),
                    Wire::Wit(_) => return Err(Refused::Shape),
                    Wire::Lit(n) => n,
                };
            }
            let z = if g.mul { v[0].checked_mul(v[1]) } else { v[0].checked_add(v[1]) };
            if z != Some(v[2]) {
                return Err(Refused::Program);
            }
        }
        pin = out;
    }
    if pin == after { Ok(()) } else { Err(Refused::Program) }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;

    fn checker(seed: u64) -> Checker {
        Checker {
            key: [seed; 4],
            env: [seed + 1, seed + 2, seed + 3, seed + 4, seed + 5, 12],
            ids: core::array::from_fn(|i| seed * 100 + i as u64 + 1),
        }
    }

    /// One row, one gate: `inp + n = out`.
    fn adds(n: u64) -> alloc::vec::Vec<u8> {
        let mut code = alloc::vec![0u8; 8 + GATE];
        code[..8].copy_from_slice(&1u64.to_le_bytes());
        code[18] = 3; // Lit
        code[19..27].copy_from_slice(&n.to_le_bytes());
        code[27] = 1; // Out
        code
    }

    /// Making numbers first changes no digest, whichever are kept and however many came after, and those of another checker are not kept.
    #[test]
    fn numbers_made_first_are_the_same_numbers() {
        let (c1, c2) = (checker(1), checker(2));
        let code = adds(u64::MAX);
        let circuit = Circuit::read(&code).unwrap();
        let mut fresh = Terms::EMPTY;
        fresh.begin(&c2);
        let want = c2.roots(&mut fresh, 1 << 40, 1_000, &circuit).unwrap();

        let mut t = Terms::EMPTY;
        t.begin(&c1);
        t.make(1 << 40);
        assert!(t.has(1 << 40) && !t.has(1_000));
        assert_ne!(c1.roots(&mut t, 1 << 40, 1_000, &circuit).unwrap(), want);
        t.begin(&c2);
        assert!(!t.has(1 << 40));
        for n in [0, 1, u64::MAX, 1 << 40, 7, 1_000, 8, 9] {
            t.make(n);
            assert!(t.has(n));
            assert_eq!(c2.roots(&mut t, 1 << 40, 1_000, &circuit).unwrap(), want, "after {n}");
        }
        assert!(!t.has(0) && !t.has(1), "the oldest make place");
    }

    /// Every bit of a number is in its digest, and its length.
    #[test]
    fn numbers_differ() {
        let mut t = Terms::EMPTY;
        t.begin(&checker(3));
        let all: alloc::collections::BTreeSet<Dg> = (0..64).flat_map(|i| [(1 << i) - 1, 1 << i, (1 << i) + 2]).chain([u64::MAX]).map(|n| t.by_bits(n)).collect();
        let numbers: alloc::collections::BTreeSet<u64> = (0..64).flat_map(|i| [(1 << i) - 1, 1 << i, (1 << i) + 2]).chain([u64::MAX]).collect();
        assert_eq!(all.len(), numbers.len());
        assert_eq!([0, 1, 1_000, u64::MAX].map(apps), [1, 2, 11, 65]);
    }

    /// What is left of a statement after the numbers made first fits a call, and one of small numbers needs none.
    #[test]
    fn a_statement_fits_a_call() {
        let small = adds(10);
        assert!(Terms::first(1_000, 20, &Circuit::read(&small).unwrap()).is_empty());
        let large = adds(u64::MAX);
        assert_eq!(Terms::first(u64::MAX - 1, 1 << 62, &Circuit::read(&large).unwrap()), [u64::MAX, u64::MAX - 1]);
    }
}
