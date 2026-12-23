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
//! The kernel's numerals are unary. [`Terms`] keeps the digests of the constants and of the numerals, the long ones made over as many calls as
//! they take, so that the statement itself is written in one: two compressions an application, five applications a gate.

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
    pub const COUNT: usize = 14;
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
        digest50_framed(b"solana-squared.vault-floor.interface/v2", &[&self.to_bytes()[32..]])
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
        let two = |f: usize, a: &Dg, b: &Dg| app(&app(&of[f], a), b);
        let mut gates = of[id::NIL];
        for g in circuit.gates().rev() {
            let mut x = of[if g.mul { id::MUL } else { id::ADD }];
            for w in g.wires {
                let w = match w {
                    Wire::Inp => of[id::INP],
                    Wire::Out => of[id::OUT],
                    Wire::Wit(i) => app(&of[id::WIT], &t.numeral(i)?),
                    Wire::Lit(n) => app(&of[id::LIT], &t.numeral(n)?),
                };
                x = app(&x, &w);
            }
            gates = two(id::CONS, &x, &gates);
        }
        let floor = two(id::FLOOR, &t.numeral(unit)?, &t.numeral(count)?);
        let circuit = two(id::CIRCUIT, &t.numeral(circuit.rows)?, &gates);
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

/// Long numerals kept, and the last of those that are made as they are met.
pub const KEPT: usize = 4;
const SHORT: usize = 64;
/// The longest numeral L1 makes.
pub const LONGEST: u64 = 1 << 16;

/// The digests of the constants, of the numerals up to the longest one met of the short, and of some long ones, ascending; and of one
/// being made.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Terms {
    constants: [Dg; id::COUNT],
    short: [Dg; SHORT + 1],
    /// How many of the short ones are made, zero's among them.
    shorts: u64,
    kept: [(u64, Dg); KEPT],
    count: u64,
    at: u64,
    made: Dg,
}

impl Terms {
    pub const EMPTY: Self = Terms { constants: [ZERO; id::COUNT], short: [ZERO; SHORT + 1], shorts: 0, kept: [(0, ZERO); KEPT], count: 0, at: 0, made: ZERO };

    /// Begin with the constants of `c`.
    pub fn begin(&mut self, c: &Checker) {
        *self = Self::EMPTY;
        let nil = compress(&[LEVEL, 5, 0, 0], &ZERO);
        for (d, i) in self.constants.iter_mut().zip(&c.ids) {
            *d = compress(&[EXPR, CONST, *i, 0], &nil);
        }
        (self.short[0], self.shorts, self.made) = (self.constants[id::ZERO], 1, self.constants[id::ZERO]);
    }

    /// The digest of the numeral `n`: a short one, or one kept.
    fn numeral(&mut self, n: u64) -> Res<Dg> {
        if n > SHORT as u64 {
            return self.kept[..self.count as usize].iter().find(|k| k.0 == n).map(|k| k.1).ok_or(Refused::Numeral);
        }
        while self.shorts <= n {
            let i = self.shorts as usize;
            self.short[i] = app(&self.constants[id::SUCC], &self.short[i - 1]);
            self.shorts += 1;
        }
        Ok(self.short[n as usize])
    }

    /// Whether the long numeral `n` is kept.
    pub fn has(&self, n: u64) -> bool {
        self.kept[..self.count as usize].iter().any(|k| k.0 == n)
    }

    /// Go on towards the long numeral `n` for `steps`, and keep it once it is made; whether it is. They are made in ascending order.
    pub fn make(&mut self, n: u64, steps: u64) -> Res<bool> {
        let i = self.count as usize;
        if self.has(n) {
            return Ok(true);
        }
        if i == KEPT || n > LONGEST || n <= SHORT as u64 || n < self.at {
            return Err(Refused::Numeral);
        }
        let to = n.min(self.at.saturating_add(steps));
        let succ = self.constants[id::SUCC];
        self.made = (self.at..to).fold(self.made, |x, _| app(&succ, &x));
        self.at = to;
        if to == n {
            self.kept[i] = (n, self.made);
            self.count += 1;
        }
        Ok(to == n)
    }

    /// The numerals of a claim that have to be made first, ascending.
    #[cfg(feature = "std")]
    pub fn long(unit: u64, count: u64, circuit: &Circuit) -> alloc::vec::Vec<u64> {
        let wires = circuit.gates().flat_map(|g| g.wires).filter_map(|w| match w {
            Wire::Wit(n) | Wire::Lit(n) => Some(n),
            _ => None,
        });
        let mut all: alloc::vec::Vec<u64> = wires.chain([unit, count, circuit.rows]).filter(|n| *n > SHORT as u64).collect();
        all.sort_unstable();
        all.dedup();
        all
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

    #[test]
    fn begin_resets_kept_long_numerals_and_progress() {
        let (c1, c2) = (checker(1), checker(2));
        // 1 row, 1 add gate: Inp + Lit(10) = Out.
        let mut code = [0u8; 8 + GATE];
        code[..8].copy_from_slice(&1u64.to_le_bytes());
        code[8] = 0; // add
        code[9] = 0; // Inp
        code[18] = 3; // Lit
        code[19..27].copy_from_slice(&10u64.to_le_bytes());
        code[27] = 1; // Out
        let circuit = Circuit::read(&code).unwrap();

        let mut reused = Terms::EMPTY;
        reused.begin(&c1);
        assert_eq!(reused.make(900, 1_000), Ok(true));
        assert!(reused.has(900));

        // Re-beginning under another checker must wipe kept numerals, `count`, and `at`.
        reused.begin(&c2);
        assert!(!reused.has(900));
        assert_eq!(reused.make(500, 1_000), Ok(true));
        assert_eq!(reused.make(1_000, 1_000), Ok(true));

        let mut fresh = Terms::EMPTY;
        fresh.begin(&c2);
        assert_eq!(fresh.make(500, 1_000), Ok(true));
        assert_eq!(fresh.make(1_000, 1_000), Ok(true));

        assert_eq!(
            c2.roots(&mut reused, 500, 1_000, &circuit).unwrap(),
            c2.roots(&mut fresh, 500, 1_000, &circuit).unwrap(),
        );
    }
}
