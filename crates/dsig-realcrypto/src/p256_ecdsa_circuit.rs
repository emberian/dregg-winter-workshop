//! HVZK proof of an ECDSA P-256 signature: for a public digest `e` and public key `Q` the prover
//! knows `(r, s)` that FIPS 186-5 verification accepts.
//!
//! The constraint systems are `Dsig.Emit.P256.p256EcdsaDescriptor` and `p256ModmulDescriptor`,
//! loaded under their pins ([`crate::pinned`]). This module only fills columns by name:
//!
//! * `ec` (512 rows): one affine point addition per row. Row `0` is `G + Q`; row `2k + 1` adds
//!   the table entry for scalar bit `255 - k`; row `2k` (`k >= 1`) doubles. Coordinates, slopes,
//!   inverses and quotients are numbers of 13-bit limbs committed as bits.
//! * `fin`: `s w = 1`, `e w = u1`, `xc w = u2 (mod n)`, `u1, u2 < n`.
//! * `key`: the canonical abscissa `xc < p` of the result, `xc != 0, n`, and `Q` on the curve.
//!
//! Carry bits are not computed from a second copy of the equations: [`Fill::solve_carries`]
//! evaluates each descriptor gate `<slot>_g<k>` with its own carry at zero and reads the carry
//! off the result.

use std::collections::HashMap;
use std::sync::OnceLock;

use crate::p256_ecdsa::{B as CURVE_B, GX, GY, Modulus, N, P, PublicKey, U256, divrem_wide, inv_mod, verify_prehash};
use crate::pinned::Pinned;
use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_piop::ir::ColumnKind;
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, ZkPiopProof, ZkVerifyError, prove_zk, verify_zk};

pub const PROTOCOL: &[u8] = b"dsig-realcrypto/p256-ecdsa";
pub const MODMUL_PROTOCOL: &[u8] = b"dsig-realcrypto/p256-modmul";

/// Bits per limb.
pub const W: usize = 13;
/// Limbs of a field element or scalar.
pub const L: usize = 20;
/// Limbs of a quotient.
pub const LQ: usize = 21;
/// Limbs per carry group.
pub const GROUP: usize = 3;
/// Scalar bits.
pub const K: usize = 256;
/// Bits per limb of the scalar accumulators.
pub const UW: usize = 52;
/// Offset of the small quotients `kx`, `ky`.
pub const OFF_L: u64 = 20;
const KBITS: usize = 6;

/// Unsigned integers of any size, little-endian 32-bit words, no trailing zero word.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Big(Vec<u32>);

impl Big {
    pub fn zero() -> Big {
        Big(Vec::new())
    }

    pub fn from_u64(x: u64) -> Big {
        Big(vec![x as u32, (x >> 32) as u32]).norm()
    }

    pub fn from_u256(x: &U256) -> Big {
        Big(x.0.iter().flat_map(|w| [*w as u32, (*w >> 32) as u32]).collect()).norm()
    }

    /// The low 256 bits.
    pub fn to_u256(&self) -> U256 {
        let w = |i: usize| self.0.get(i).copied().unwrap_or(0) as u64;
        U256(core::array::from_fn(|i| w(2 * i) | (w(2 * i + 1) << 32)))
    }

    pub fn pow2(k: usize) -> Big {
        let mut v = vec![0u32; k / 32 + 1];
        v[k / 32] = 1 << (k % 32);
        Big(v)
    }

    fn norm(mut self) -> Big {
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
        self
    }

    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    pub fn bits(&self) -> usize {
        self.0.last().map_or(0, |t| 32 * self.0.len() - t.leading_zeros() as usize)
    }

    pub fn bit(&self, i: usize) -> bool {
        self.0.get(i / 32).is_some_and(|w| (w >> (i % 32)) & 1 == 1)
    }

    /// Bits `[lo, lo + n)` as an integer, `n <= 64`.
    pub fn window(&self, lo: usize, n: usize) -> u64 {
        (0..n).fold(0, |acc, j| acc | ((self.bit(lo + j) as u64) << j))
    }

    pub fn add(&self, o: &Big) -> Big {
        let mut out = Vec::with_capacity(self.0.len().max(o.0.len()) + 1);
        let mut carry = 0u64;
        for i in 0..self.0.len().max(o.0.len()) {
            let s = self.0.get(i).copied().unwrap_or(0) as u64 + o.0.get(i).copied().unwrap_or(0) as u64 + carry;
            out.push(s as u32);
            carry = s >> 32;
        }
        out.push(carry as u32);
        Big(out).norm()
    }

    /// `self - o`, or `None` when negative.
    pub fn checked_sub(&self, o: &Big) -> Option<Big> {
        if self.lt(o) {
            return None;
        }
        let mut out = Vec::with_capacity(self.0.len());
        let mut borrow = 0i64;
        for i in 0..self.0.len() {
            let d = self.0[i] as i64 - o.0.get(i).copied().unwrap_or(0) as i64 - borrow;
            out.push(d.rem_euclid(1 << 32) as u32);
            borrow = (d < 0) as i64;
        }
        Some(Big(out).norm())
    }

    pub fn mul(&self, o: &Big) -> Big {
        let mut out = vec![0u32; self.0.len() + o.0.len() + 1];
        for (i, &a) in self.0.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &b) in o.0.iter().enumerate() {
                let t = a as u64 * b as u64 + out[i + j] as u64 + carry;
                out[i + j] = t as u32;
                carry = t >> 32;
            }
            out[i + o.0.len()] = carry as u32;
        }
        Big(out).norm()
    }

    pub fn lt(&self, o: &Big) -> bool {
        if self.0.len() != o.0.len() {
            return self.0.len() < o.0.len();
        }
        for i in (0..self.0.len()).rev() {
            if self.0[i] != o.0[i] {
                return self.0[i] < o.0[i];
            }
        }
        false
    }

    /// `(self / m, self % m)` by binary long division; `m != 0`.
    pub fn divrem(&self, m: &Big) -> (Big, Big) {
        assert!(!m.is_zero(), "division by zero");
        let n = self.bits();
        let mut q = vec![0u32; n / 32 + 1];
        let mut r = Big::zero();
        for i in (0..n).rev() {
            r = r.add(&r);
            if self.bit(i) {
                r = r.add(&Big::from_u64(1));
            }
            if let Some(d) = r.checked_sub(m) {
                r = d;
                q[i / 32] |= 1 << (i % 32);
            }
        }
        (Big(q).norm(), r)
    }
}

fn big(x: &U256) -> Big {
    Big::from_u256(x)
}

fn mulm(a: &U256, b: &U256, m: &U256) -> U256 {
    divrem_wide(&a.mul_wide(b), m).1
}

fn addm(a: &U256, b: &U256, m: &U256) -> U256 {
    let (s, c) = a.adc(b);
    if c || s >= *m { s.sbb(m).0 } else { s }
}

fn subm(a: &U256, b: &U256, m: &U256) -> U256 {
    let (d, borrow) = a.sbb(b);
    if borrow { d.adc(m).0 } else { d }
}

/// `(inf, x, y)`; the coordinates of an infinite point are carried along but mean nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pt {
    pub inf: bool,
    pub x: U256,
    pub y: U256,
}

impl Pt {
    pub const O: Pt = Pt { inf: true, x: U256::ZERO, y: U256::ZERO };

    pub fn affine(x: U256, y: U256) -> Pt {
        Pt { inf: false, x, y }
    }
}

/// Which case of the group law a row uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Case {
    /// `P1 = O`.
    A,
    /// `P2 = O`.
    B,
    /// Opposite points.
    C,
    /// Tangent.
    D,
    /// Chord.
    E,
}

/// One affine addition with the witnesses of its case.
#[derive(Clone, Copy, Debug)]
pub struct AddStep {
    pub case: Case,
    pub lam: U256,
    pub inv: U256,
    pub out: Pt,
}

/// The affine group law on canonical coordinates, in the case split of the specification.
pub fn point_add(p1: &Pt, p2: &Pt) -> AddStep {
    let none = |case, out| AddStep { case, lam: U256::ZERO, inv: U256::ZERO, out };
    if p1.inf {
        return none(Case::A, *p2);
    }
    if p2.inf {
        return none(Case::B, *p1);
    }
    let (den, num, case) = if p1.x == p2.x {
        if addm(&p1.y, &p2.y, &P).is_zero() {
            return none(Case::C, Pt::O);
        }
        let xx = mulm(&p1.x, &p1.x, &P);
        let three = addm(&addm(&xx, &xx, &P), &xx, &P);
        (addm(&p1.y, &p1.y, &P), subm(&three, &U256([3, 0, 0, 0]), &P), Case::D)
    } else {
        (subm(&p2.x, &p1.x, &P), subm(&p2.y, &p1.y, &P), Case::E)
    };
    let inv = inv_mod(den, Modulus::P);
    let lam = mulm(&num, &inv, &P);
    let x3 = subm(&subm(&mulm(&lam, &lam, &P), &p1.x, &P), &p2.x, &P);
    let y3 = subm(&mulm(&lam, &subm(&p1.x, &x3, &P), &P), &p1.y, &P);
    AddStep { case, lam, inv, out: Pt::affine(x3, y3) }
}

/// Every column of one table, by name. Preprocessed columns come from the descriptor.
#[derive(Clone, Debug)]
pub struct Fill {
    table: usize,
    rows: usize,
    index: HashMap<String, usize>,
    cols: Vec<Vec<Fp>>,
}

impl Fill {
    fn new(desc: &PiopDescriptor, name: &str) -> Fill {
        let (table, t) = desc.table(name).expect("table");
        let rows = t.rows();
        let index = t.columns().iter().enumerate().map(|(i, c)| (c.name().to_string(), i)).collect();
        let cols = (0..t.columns().len()).map(|c| t.preprocessed_values(c).unwrap_or_else(|| vec![Fp::ZERO; rows])).collect();
        Fill { table, rows, index, cols }
    }

    pub fn rows(&self) -> usize {
        self.rows
    }

    fn col(&self, name: &str) -> usize {
        *self.index.get(name).unwrap_or_else(|| panic!("column {name}"))
    }

    pub fn has(&self, name: &str) -> bool {
        self.index.contains_key(name)
    }

    pub fn get(&self, name: &str, row: usize) -> Fp {
        self.cols[self.col(name)][row]
    }

    pub fn set(&mut self, name: &str, row: usize, v: Fp) {
        let c = self.col(name);
        self.cols[c][row] = v;
    }

    pub fn set_u64(&mut self, name: &str, row: usize, v: u64) {
        self.set(name, row, Fp::new(v));
    }

    /// The limb columns `<nm>_l*` of `v`.
    pub fn set_limbs(&mut self, nm: &str, row: usize, v: &Big, limbs: usize) {
        assert!(v.bits() <= W * limbs, "{nm} does not fit {limbs} limbs");
        for i in 0..limbs {
            self.set_u64(&format!("{nm}_l{i}"), row, v.window(W * i, W));
        }
    }

    /// The limb columns and the bit columns `<nm>_b*` of `v`.
    pub fn set_num(&mut self, nm: &str, row: usize, v: &Big, limbs: usize, bits: usize) {
        assert!(v.bits() <= bits, "{nm} does not fit {bits} bits");
        self.set_limbs(nm, row, v, limbs);
        for j in 0..bits {
            self.set_u64(&format!("{nm}_b{j}"), row, v.bit(j) as u64);
        }
    }

    /// Set the carry bits `<slot>_c<k>_*` of every slot of this table on every row, from the
    /// descriptor's gates `<slot>_g<k>`. Returns whether every slot closes: each carry is an
    /// integer in range and the last equation of each slot holds.
    pub fn solve_carries(&mut self, desc: &PiopDescriptor) -> bool {
        let b3 = 1u64 << (W * GROUP);
        let mut ok = true;
        for g in desc.poly_gates().iter().filter(|g| g.table() == self.table) {
            let Some((slot, k)) = g.name().rsplit_once("_g").and_then(|(s, k)| Some((s, k.parse::<usize>().ok()?))) else {
                continue;
            };
            let bit_cols: Vec<usize> = (0..).map_while(|j| self.index.get(&format!("{slot}_c{k}_{j}")).copied()).collect();
            for row in 0..self.rows {
                for &c in &bit_cols {
                    self.cols[c][row] = Fp::ZERO;
                }
                let v = g.expr().eval(|c| self.cols[c][row]).value();
                if bit_cols.is_empty() {
                    ok &= v == 0;
                    continue;
                }
                let carry = v / b3;
                ok &= v % b3 == 0 && carry >> bit_cols.len() == 0;
                for (j, &c) in bit_cols.iter().enumerate() {
                    self.cols[c][row] = Fp::new((carry >> j) & 1);
                }
            }
        }
        ok
    }

    /// The first gate of this table that does not vanish on some row, as `(gate, row)`.
    pub fn first_violation(&self, desc: &PiopDescriptor) -> Option<(String, usize)> {
        desc.poly_gates().iter().filter(|g| g.table() == self.table).find_map(|g| {
            (0..self.rows).find(|&row| g.expr().eval(|c| self.cols[c][row]) != Fp::ZERO).map(|row| (g.name().to_string(), row))
        })
    }

    /// Every gate of this table that does not vanish on some row.
    pub fn violations(&self, desc: &PiopDescriptor) -> Vec<String> {
        desc.poly_gates()
            .iter()
            .filter(|g| g.table() == self.table)
            .filter(|g| (0..self.rows).any(|row| g.expr().eval(|c| self.cols[c][row]) != Fp::ZERO))
            .map(|g| g.name().to_string())
            .collect()
    }

    fn fill_witness(&self, desc: &PiopDescriptor, wit: &mut Witness<'_>) {
        let t = &desc.tables()[self.table];
        for (i, c) in t.columns().iter().enumerate() {
            if matches!(c.kind(), ColumnKind::Committed | ColumnKind::Public) {
                wit.set(t.name(), c.name(), self.cols[i].clone()).expect("column");
            }
        }
    }

    fn fill_public(&self, desc: &PiopDescriptor, p: &mut PublicInputs<'_>) {
        let t = &desc.tables()[self.table];
        for (i, c) in t.columns().iter().enumerate() {
            if c.kind() == ColumnKind::Public {
                p.set(t.name(), c.name(), self.cols[i].clone()).expect("public column");
            }
        }
    }
}

/// What the prover chooses beyond the statement. An honest prover takes `w = s^-1`,
/// `u1 = e w mod n`, `u2 = r w mod n` and `gq = G + Q`.
#[derive(Clone, Copy, Debug)]
pub struct Choices {
    pub s: U256,
    pub w: U256,
    pub u1: U256,
    pub u2: U256,
    pub gq: Pt,
    /// Carry the result's abscissa as `x + p` from the last ladder row on (`xr`, `xc`): every
    /// equation of the ladder and of `fin` still holds, and only `xc < p` in `key` fails.
    pub lift: bool,
    /// The first input of row `0`, whose output is `gq`. Honest: `G`.
    pub g1: Pt,
    /// An addition row whose digits are both `0` and whose four selectors are all `0` instead of
    /// `so = 1`: its second input is then the affine point `(0, 0)`, not `O`.
    pub blank: Option<usize>,
}

impl Choices {
    pub fn honest(q: &Pt, e: &U256, r: &U256, s: &U256) -> Choices {
        let w = inv_mod(*s, Modulus::N);
        let g = Pt::affine(GX, GY);
        Choices { s: *s, w, u1: mulm(e, &w, &N), u2: mulm(r, &w, &N), gq: point_add(&g, q).out, lift: false, g1: g, blank: None }
    }
}

/// A full assignment of the three tables.
#[derive(Clone, Debug)]
pub struct Assignment {
    pub ec: Fill,
    pub fin: Fill,
    pub key: Fill,
    /// Every quotient the builder computed was an exact division, every carry fit its bits, row
    /// `0` produced `gq` and the ladder ended at a finite point. For honest choices the gates then
    /// hold; mutated choices (`g1`, `blank`) can close and still violate gates, which
    /// [`EcdsaCircuit::violations`] lists.
    pub closes: bool,
    /// The accumulator after the last row.
    pub result: Pt,
}

/// The pinned ECDSA descriptor.
pub struct EcdsaCircuit {
    desc: PiopDescriptor,
}

/// `(num + off * m - sub) / m`, with whether it is a natural number.
fn quotient(num: &Big, sub: &Big, off: &Big, m: &Big) -> (Big, bool) {
    match num.add(&off.mul(m)).checked_sub(sub) {
        Some(d) => {
            let (q, r) = d.divrem(m);
            (q, r.is_zero())
        }
        None => (Big::zero(), false),
    }
}

/// `m - 1 - x`, with whether it is a natural number.
fn slack(x: &Big, m: &Big) -> (Big, bool) {
    match m.checked_sub(&x.add(&Big::from_u64(1))) {
        Some(z) => (z, true),
        None => (Big::zero(), false),
    }
}

impl EcdsaCircuit {
    pub fn get() -> &'static Self {
        static CIRCUIT: OnceLock<EcdsaCircuit> = OnceLock::new();
        CIRCUIT.get_or_init(|| {
            let desc = Pinned::P256Ecdsa.load();
            let (_, ec) = desc.table("ec").expect("ec table");
            assert_eq!(ec.rows(), 2 * K, "two rows per scalar bit");
            assert!(ec.column(&format!("lam_b{}", W * L - 1)).is_some() && ec.column(&format!("q3_l{}", LQ - 1)).is_some());
            Self { desc }
        })
    }

    pub fn descriptor(&self) -> &PiopDescriptor {
        &self.desc
    }

    /// Committed cells: committed columns times rows, summed over the tables.
    pub fn committed_cells(&self) -> usize {
        self.desc.tables().iter().map(|t| t.rows() * t.columns().iter().filter(|c| c.kind() == ColumnKind::Committed).count()).sum()
    }

    /// Fill row `row` with `P1 + P2`; with `lift` the output abscissa is written as `x3 + p`.
    fn ec_row(&self, f: &mut Fill, row: usize, p1: &Pt, p2: &Pt, lift: bool, ok: &mut bool) -> Pt {
        let (pb, nb, qb) = (big(&P), W * L, W * LQ);
        let off_q = Big::pow2(qb - 1);
        let st = point_add(p1, p2);
        f.set_limbs("x1", row, &big(&p1.x), L);
        f.set_limbs("y1", row, &big(&p1.y), L);
        f.set_limbs("x2", row, &big(&p2.x), L);
        f.set_limbs("y2", row, &big(&p2.y), L);
        f.set_u64("inf1", row, p1.inf as u64);
        f.set_u64("inf2", row, p2.inf as u64);
        f.set_u64("inf3", row, st.out.inf as u64);
        for (name, case) in [("fa", Case::A), ("fb", Case::B), ("fc", Case::C), ("fd", Case::D), ("fe", Case::E)] {
            f.set_u64(name, row, (st.case == case) as u64);
        }
        let (x1, y1, x2, y2) = (big(&p1.x), big(&p1.y), big(&p2.x), big(&p2.y));
        let (lam, inv, y3) = (big(&st.lam), big(&st.inv), big(&st.out.y));
        let x3 = if lift { big(&st.out.x).add(&pb) } else { big(&st.out.x) };
        f.set_num("lam", row, &lam, L, nb);
        f.set_num("inv", row, &inv, L, nb);
        f.set_num("x3", row, &x3, L, nb);
        f.set_num("y3", row, &y3, L, nb);
        let (one, two, three) = (Big::from_u64(1), Big::from_u64(2), Big::from_u64(3));
        let zero = Big::zero();
        // (left side, right side without the quotient) of s0 .. s3.
        let sides: [(Big, Big); 4] = match st.case {
            Case::E => [
                (inv.mul(&x2), inv.mul(&x1).add(&one)),
                (lam.mul(&x2).add(&y1), lam.mul(&x1).add(&y2)),
                (lam.mul(&lam), x1.add(&x2).add(&x3)),
                (lam.mul(&x1), lam.mul(&x3).add(&y1).add(&y3)),
            ],
            Case::D => [
                (two.mul(&inv).mul(&y1), one.clone()),
                (two.mul(&lam).mul(&y1), three.mul(&x1).mul(&x1).add(&pb.checked_sub(&three).expect("p > 3"))),
                (lam.mul(&lam), x1.add(&x2).add(&x3)),
                (lam.mul(&x1), lam.mul(&x3).add(&y1).add(&y3)),
            ],
            _ => core::array::from_fn(|_| (zero.clone(), zero.clone())),
        };
        for (i, (lhs, rhs)) in sides.iter().enumerate() {
            let (q, exact) = quotient(lhs, rhs, &off_q, &pb);
            *ok &= exact;
            f.set_num(&format!("q{i}"), row, &q, LQ, qb);
        }
        let ky = match st.case {
            Case::C => OFF_L + (!y1.add(&y2).is_zero()) as u64,
            _ => OFF_L,
        };
        f.set_num("kx", row, &Big::from_u64(OFF_L), 1, KBITS);
        f.set_num("ky", row, &Big::from_u64(ky), 1, KBITS);
        st.out
    }

    /// The assignment for statement `(q, e)` and the prover's `ch`, with the equations that have no
    /// solution left unsatisfied (then `closes` is false). Whether every gate holds is
    /// [`EcdsaCircuit::violations`]; the buses are checked only by the verifier.
    pub fn assign(&self, q: &Pt, e: &U256, ch: &Choices) -> Assignment {
        let mut ok = true;
        let (pb, nbig, nb, qb) = (big(&P), big(&N), W * L, W * LQ);
        let g = Pt::affine(GX, GY);
        let mut ec = Fill::new(&self.desc, "ec");
        let rows = ec.rows();
        for row in 0..rows {
            ec.set_limbs("qx", row, &big(&q.x), L);
            ec.set_limbs("qy", row, &big(&q.y), L);
        }
        let gq = self.ec_row(&mut ec, 0, &ch.g1, q, false, &mut ok);
        ec.set_u64("gqm", 0, K as u64);
        let mut acc = Pt::O;
        let (mut ua, mut ub) = ([0u64; 5], [0u64; 5]);
        for row in 1..rows {
            let bit = K - 1 - (row - 1) / 2;
            let (b1, b2) = (row % 2 == 1 && ch.u1.bit(bit), row % 2 == 1 && ch.u2.bit(bit));
            let p2 = if row % 2 == 0 {
                acc
            } else if ch.blank == Some(row) {
                assert!(!b1 && !b2, "a blank row has digits (0, 0)");
                for name in ["so", "sg", "sq", "sgq"] {
                    ec.set_u64(name, row, 0);
                }
                Pt::affine(U256::ZERO, U256::ZERO)
            } else {
                for (name, on) in [("so", !b1 && !b2), ("sg", b1 && !b2), ("sq", !b1 && b2), ("sgq", b1 && b2)] {
                    ec.set_u64(name, row, on as u64);
                }
                match (b1, b2) {
                    (false, false) => Pt::O,
                    (true, false) => g,
                    (false, true) => *q,
                    (true, true) => ch.gq,
                }
            };
            ec.set_limbs("gqx", row, &big(&ch.gq.x), L);
            ec.set_limbs("gqy", row, &big(&ch.gq.y), L);
            ec.set_u64("gqinf", row, ch.gq.inf as u64);
            for j in 0..5 {
                ec.set_u64(&format!("ua{j}"), row, ua[j]);
                ec.set_u64(&format!("ub{j}"), row, ub[j]);
            }
            if row % 2 == 1 {
                ua[bit / UW] |= (b1 as u64) << (bit % UW);
                ub[bit / UW] |= (b2 as u64) << (bit % UW);
            }
            for j in 0..5 {
                ec.set_u64(&format!("uan{j}"), row, ua[j]);
                ec.set_u64(&format!("ubn{j}"), row, ub[j]);
            }
            acc = self.ec_row(&mut ec, row, &acc, &p2, ch.lift && row == rows - 1, &mut ok);
        }
        ok &= gq == ch.gq && !acc.inf;

        let mut fin = Fill::new(&self.desc, "fin");
        let mut key = Fill::new(&self.desc, "key");
        let xcb = if ch.lift { big(&acc.x).add(&pb) } else { big(&acc.x) };
        let (sb, wb, u1b, u2b, eb) = (big(&ch.s), big(&ch.w), big(&ch.u1), big(&ch.u2), big(e));
        let (qxb, qyb) = (big(&q.x), big(&q.y));
        let zero = Big::zero();
        let one = Big::from_u64(1);
        let t = big(&mulm(&q.x, &q.x, &P));
        let nz_limb = |v: &Big, m: &Big| (0..L).find(|&i| v.window(W * i, W) != m.window(W * i, W));
        for row in 0..2 {
            fin.set_limbs("e", row, &eb, L);
            fin.set_num("s", row, &sb, L, nb);
            fin.set_num("w", row, &wb, L, nb);
            fin.set_num("u1", row, &u1b, L, nb);
            fin.set_num("u2", row, &u2b, L, nb);
            fin.set_limbs("xr", row, &xcb, L);
            fin.set_limbs("yr", row, &big(&acc.y), L);
            fin.set_limbs("xc", row, &xcb, L);
            fin.set_num("kf", row, &zero, 1, KBITS);
            for (name, lhs, rhs) in [("qa", sb.mul(&wb), one.clone()), ("qb", eb.mul(&wb), u1b.clone()), ("qc", xcb.mul(&wb), u2b.clone())] {
                let (qv, exact) = quotient(&lhs, &rhs, &zero, &nbig);
                ok &= exact;
                fin.set_num(name, row, &qv, LQ, qb);
            }
            for (name, v) in [("zu1", &u1b), ("zu2", &u2b)] {
                let (z, exact) = slack(v, &nbig);
                ok &= exact;
                fin.set_num(name, row, &z, L, nb);
            }

            key.set_limbs("qx", row, &qxb, L);
            key.set_limbs("qy", row, &qyb, L);
            key.set_num("xc", row, &xcb, L, nb);
            key.set_num("t", row, &t, L, nb);
            for (name, v) in [("zxc", &xcb), ("zqx", &qxb), ("zqy", &qyb)] {
                let (z, exact) = slack(v, &pb);
                ok &= exact;
                key.set_num(name, row, &z, L, nb);
            }
            let (qd, exact) = quotient(&qxb.mul(&qxb), &t, &zero, &pb);
            ok &= exact;
            key.set_num("qd", row, &qd, LQ, qb);
            let a = pb.checked_sub(&Big::from_u64(3)).expect("p > 3");
            let rhs = t.mul(&qxb).add(&a.mul(&qxb)).add(&big(&CURVE_B));
            let (qe, exact) = quotient(&qyb.mul(&qyb), &rhs, &Big::pow2(qb - 1), &pb);
            ok &= exact;
            key.set_num("qe", row, &qe, LQ, qb);
            for (wit, m) in [("nz", &zero), ("nn", &nbig)] {
                match nz_limb(&xcb, m) {
                    Some(i) => {
                        let d = Fp::new(xcb.window(W * i, W)) - Fp::new(m.window(W * i, W));
                        key.set(&format!("{wit}_l{i}"), row, d.inverse());
                    }
                    None => ok = false,
                }
            }
        }
        ok &= ec.solve_carries(&self.desc);
        ok &= fin.solve_carries(&self.desc);
        ok &= key.solve_carries(&self.desc);
        Assignment { ec, fin, key, closes: ok, result: acc }
    }

    /// The first violated gate of `a`, as `(table, gate, row)`. Buses are not checked here.
    pub fn first_violation(&self, a: &Assignment) -> Option<(&'static str, String, usize)> {
        [("ec", &a.ec), ("fin", &a.fin), ("key", &a.key)]
            .into_iter()
            .find_map(|(t, f)| f.first_violation(&self.desc).map(|(g, row)| (t, g, row)))
    }

    /// The signature `a` carries, read from its cells as the Lean soundness theorem reads it
    /// (`ECfg.sigR`, `ECfg.sigS`): `r` is the limbs of `xc` on `key` row `0`, and `s` the limbs
    /// of `s` on `fin` row `0`, each reduced mod `n`.
    pub fn signature(&self, a: &Assignment) -> (U256, U256) {
        let read = |f: &Fill, nm: &str| {
            (0..L).rev().fold(Big::zero(), |acc, i| acc.mul(&Big::pow2(W)).add(&Big::from_u64(f.get(&format!("{nm}_l{i}"), 0).value())))
        };
        let n = big(&N);
        (read(&a.key, "xc").divrem(&n).1.to_u256(), read(&a.fin, "s").divrem(&n).1.to_u256())
    }

    /// Every violated gate of `a`, as `(table, gate)`. Buses are not checked here.
    pub fn violations(&self, a: &Assignment) -> Vec<(&'static str, String)> {
        [("ec", &a.ec), ("fin", &a.fin), ("key", &a.key)]
            .into_iter()
            .flat_map(|(t, f)| f.violations(&self.desc).into_iter().map(move |g| (t, g)))
            .collect()
    }

    /// Recompute every carry of `a` after its columns were edited, and return whether every carry
    /// fits. `closes` keeps what the builder found.
    pub fn resolve_carries(&self, a: &mut Assignment) -> bool {
        let fits = [&mut a.ec, &mut a.fin, &mut a.key].map(|f| f.solve_carries(&self.desc));
        fits.iter().all(|&c| c)
    }

    pub fn witness(&self, a: &Assignment) -> Witness<'_> {
        let mut wit = Witness::new(&self.desc);
        for f in [&a.ec, &a.fin, &a.key] {
            f.fill_witness(&self.desc, &mut wit);
        }
        wit
    }

    /// The statement `(q, e)` as the verifier's public columns.
    pub fn public_inputs(&self, qx: &U256, qy: &U256, e: &U256) -> PublicInputs<'_> {
        let mut p = PublicInputs::new(&self.desc);
        let mut ec = Fill::new(&self.desc, "ec");
        let mut fin = Fill::new(&self.desc, "fin");
        let mut key = Fill::new(&self.desc, "key");
        for row in 0..ec.rows() {
            ec.set_limbs("qx", row, &big(qx), L);
            ec.set_limbs("qy", row, &big(qy), L);
        }
        for row in 0..2 {
            fin.set_limbs("e", row, &big(e), L);
            key.set_limbs("qx", row, &big(qx), L);
            key.set_limbs("qy", row, &big(qy), L);
        }
        for f in [&ec, &fin, &key] {
            f.fill_public(&self.desc, &mut p);
        }
        p
    }

    /// Prove an arbitrary (possibly dishonest) assignment.
    pub fn prove_assignment(&self, a: &Assignment, rng: &mut XofRng) -> ZkPiopProof {
        let (proof, keccak) = prove_zk(&self.witness(a), rng, &mut Transcript::new(PROTOCOL)).expect("complete witness");
        debug_assert!(keccak.is_empty());
        proof
    }

    pub fn verify(&self, qx: &U256, qy: &U256, e: &U256, proof: &ZkPiopProof) -> Result<(), ZkVerifyError> {
        verify_zk(&self.public_inputs(qx, qy, e), proof, &mut Transcript::new(PROTOCOL)).map(|_| ())
    }
}

/// HVZK proof of knowledge of a signature on digest `e` under `(qx, qy)`, from the signature
/// `(r, s)`. `None` unless FIPS 186-5 verification accepts `(r, s)`. The circuit itself only
/// reduces `s` modulo `n` (the statement is that some valid signature exists, and `(r, s mod n)`
/// is one), so out-of-range inputs are refused here rather than proved for their reduction.
pub fn prove(qx: &U256, qy: &U256, e: &U256, r: &U256, s: &U256, rng: &mut XofRng) -> Option<ZkPiopProof> {
    let pk = PublicKey::from_affine(*qx, *qy)?;
    if !verify_prehash(&pk, &e.to_be_bytes(), &r.to_be_bytes(), &s.to_be_bytes()) {
        return None;
    }
    let c = EcdsaCircuit::get();
    let q = Pt::affine(*qx, *qy);
    let a = c.assign(&q, e, &Choices::honest(&q, e, r, s));
    a.closes.then(|| c.prove_assignment(&a, rng))
}

/// Check a proof that some signature on digest `e` verifies under `(qx, qy)`.
pub fn verify(qx: &U256, qy: &U256, e: &U256, proof: &ZkPiopProof) -> Result<(), ZkVerifyError> {
    EcdsaCircuit::get().verify(qx, qy, e, proof)
}

/// The pinned `p256_modmul` descriptor: row `0` is `r = a b mod p`, row `1` is `r = a b mod n`.
pub struct ModmulCircuit {
    desc: PiopDescriptor,
}

/// The public operands and result of both rows, and the prover's quotients.
#[derive(Clone, Debug)]
pub struct ModmulAssignment {
    pub mm: Fill,
    pub closes: bool,
}

impl ModmulCircuit {
    pub fn get() -> &'static Self {
        static CIRCUIT: OnceLock<ModmulCircuit> = OnceLock::new();
        CIRCUIT.get_or_init(|| Self { desc: Pinned::P256Modmul.load() })
    }

    pub fn descriptor(&self) -> &PiopDescriptor {
        &self.desc
    }

    fn set_public(f: &mut Fill, rows: &[(Big, Big, Big); 2]) {
        for (row, (a, b, r)) in rows.iter().enumerate() {
            f.set_limbs("a", row, a, L);
            f.set_limbs("b", row, b, L);
            f.set_limbs("r", row, r, L);
        }
    }

    /// The assignment claiming `rows[i] = (a, b, r)` with `r = a b mod m_i`, using quotient
    /// `(a b - r) / m_i` and slack `m_i - 1 - r`.
    pub fn assign(&self, rows: &[(Big, Big, Big); 2]) -> ModmulAssignment {
        let mut f = Fill::new(&self.desc, "mm");
        Self::set_public(&mut f, rows);
        let mut ok = true;
        for (row, (a, b, r)) in rows.iter().enumerate() {
            let m = big(&[P, N][row]);
            let (q, exact) = quotient(&a.mul(b), r, &Big::zero(), &m);
            let (z, in_range) = slack(r, &m);
            ok &= exact && in_range;
            f.set_num("q", row, &q, LQ, W * LQ);
            f.set_num("z", row, &z, L, W * L);
        }
        ok &= f.solve_carries(&self.desc);
        ModmulAssignment { mm: f, closes: ok }
    }

    pub fn prove_assignment(&self, a: &ModmulAssignment, rng: &mut XofRng) -> ZkPiopProof {
        let mut wit = Witness::new(&self.desc);
        a.mm.fill_witness(&self.desc, &mut wit);
        prove_zk(&wit, rng, &mut Transcript::new(MODMUL_PROTOCOL)).expect("complete witness").0
    }

    pub fn verify(&self, rows: &[(Big, Big, Big); 2], proof: &ZkPiopProof) -> Result<(), ZkVerifyError> {
        let mut f = Fill::new(&self.desc, "mm");
        Self::set_public(&mut f, rows);
        let mut p = PublicInputs::new(&self.desc);
        f.fill_public(&self.desc, &mut p);
        verify_zk(&p, proof, &mut Transcript::new(MODMUL_PROTOCOL)).map(|_| ())
    }
}
