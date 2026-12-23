//! FIPS 186-5 ECDSA signature verification over NIST P-256 (`secp256r1`), with an
//! exact-integer witness trace.
//!
//! Curve parameters are those of NIST SP 800-186 section 3.2.1.3 (identical to SEC 2 v2
//! section 2.4.2): `y^2 = x^3 - 3x + b` over `F_p`, `p = 2^256 - 2^224 + 2^192 + 2^96 - 1`,
//! base point `G` of prime order `n`, cofactor 1.
//!
//! # Arithmetic
//!
//! [`U256`] is a little-endian `[u64; 4]` integer. Every reduction is a schoolbook 512-by-256
//! bit-serial long division, so every modular product comes with its exact quotient.
//!
//! Point arithmetic uses homogeneous projective coordinates `(X : Y : Z)`, `x = X/Z`,
//! `y = Y/Z`, with the identity `(0 : 1 : 0)`, and a single formula for every addition and
//! doubling: Renes, Costello and Batina, "Complete addition formulas for prime order elliptic
//! curves" (EUROCRYPT 2016, ePrint 2015/1060), Algorithm 4 (complete addition for `a = -3`,
//! 12M + 2m_b + 29a). Being complete, it handles `P + O`, `O + O`, `P + P` and `P + (-P)`
//! without case distinction, so the trace has a fixed shape per point operation. The formula
//! is the table [`POINT_ADD`]; the prover and [`EcdsaTrace::check`] both interpret it.
//!
//! # Trace record types
//!
//! With `m` the modulus (`p` or `n`) and all values non-negative integers:
//!
//! * [`MulModRecord`]: `x * y = q * m + r`, `0 <= r < m`, `y < m` (so `q < 2^256`).
//! * [`AddModRecord`]: `x + y = c * m + r`, `c in {0, 1}`, `x, y, r < m`.
//! * [`SubModRecord`]: `x - y + c * m = r`, `c in {0, 1}`, `x, y, r < m`.
//!
//! A modular inverse `w = a^-1` is witnessed by the single record `a * w = q * m + 1`, and the
//! reduction of the affine `x` coordinate (in `[0, p)`) modulo `n` by `x * 1 = q * n + r`.

use std::cmp::Ordering;

/// A 256-bit unsigned integer, little-endian 64-bit limbs.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct U256(pub [u64; 4]);

impl std::fmt::Debug for U256 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "0x{:016x}{:016x}{:016x}{:016x}",
            self.0[3], self.0[2], self.0[1], self.0[0]
        )
    }
}

impl Ord for U256 {
    fn cmp(&self, other: &Self) -> Ordering {
        for i in (0..4).rev() {
            match self.0[i].cmp(&other.0[i]) {
                Ordering::Equal => continue,
                o => return o,
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for U256 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl U256 {
    pub const ZERO: U256 = U256([0; 4]);
    pub const ONE: U256 = U256([1, 0, 0, 0]);

    /// Parse exactly 64 big-endian hex digits (usable in `const` context).
    pub const fn from_be_hex(s: &str) -> U256 {
        let b = s.as_bytes();
        assert!(b.len() == 64, "U256::from_be_hex needs 64 hex digits");
        let mut limbs = [0u64; 4];
        let mut i = 0;
        while i < 64 {
            let c = b[i];
            let v = match c {
                b'0'..=b'9' => c - b'0',
                b'a'..=b'f' => c - b'a' + 10,
                b'A'..=b'F' => c - b'A' + 10,
                _ => panic!("bad hex digit"),
            } as u64;
            let limb = 3 - i / 16;
            limbs[limb] = (limbs[limb] << 4) | v;
            i += 1;
        }
        U256(limbs)
    }

    /// Big-endian 32-byte decoding (SEC 1 section 2.3.8, Octet-String-to-Integer).
    pub fn from_be_bytes(b: &[u8; 32]) -> U256 {
        let mut limbs = [0u64; 4];
        for (i, limb) in limbs.iter_mut().enumerate() {
            let off = 32 - 8 * (i + 1);
            *limb = u64::from_be_bytes(b[off..off + 8].try_into().unwrap());
        }
        U256(limbs)
    }

    /// Big-endian 32-byte encoding (SEC 1 section 2.3.7, Integer-to-Octet-String).
    pub fn to_be_bytes(&self) -> [u8; 32] {
        let mut out = [0u8; 32];
        for i in 0..4 {
            let off = 32 - 8 * (i + 1);
            out[off..off + 8].copy_from_slice(&self.0[i].to_be_bytes());
        }
        out
    }

    pub fn is_zero(&self) -> bool {
        self.0 == [0; 4]
    }

    /// Bit `i` (0 = least significant).
    pub fn bit(&self, i: usize) -> bool {
        (self.0[i / 64] >> (i % 64)) & 1 == 1
    }

    /// `self + o` with carry-out.
    pub fn adc(&self, o: &U256) -> (U256, bool) {
        let mut out = [0u64; 4];
        let mut carry = false;
        for i in 0..4 {
            let (s1, c1) = self.0[i].overflowing_add(o.0[i]);
            let (s2, c2) = s1.overflowing_add(carry as u64);
            out[i] = s2;
            carry = c1 | c2;
        }
        (U256(out), carry)
    }

    /// `self - o` with borrow-out (wrapping mod `2^256`).
    pub fn sbb(&self, o: &U256) -> (U256, bool) {
        let mut out = [0u64; 4];
        let mut borrow = false;
        for i in 0..4 {
            let (d1, b1) = self.0[i].overflowing_sub(o.0[i]);
            let (d2, b2) = d1.overflowing_sub(borrow as u64);
            out[i] = d2;
            borrow = b1 | b2;
        }
        (U256(out), borrow)
    }

    /// Full 512-bit product, little-endian limbs.
    pub fn mul_wide(&self, o: &U256) -> [u64; 8] {
        let mut out = [0u64; 8];
        for i in 0..4 {
            let mut carry = 0u128;
            for j in 0..4 {
                let t = (self.0[i] as u128) * (o.0[j] as u128) + out[i + j] as u128 + carry;
                out[i + j] = t as u64;
                carry = t >> 64;
            }
            out[i + 4] = carry as u64;
        }
        out
    }

    fn shl1(&self) -> (U256, bool) {
        let mut out = [0u64; 4];
        let mut carry = 0u64;
        for i in 0..4 {
            out[i] = (self.0[i] << 1) | carry;
            carry = self.0[i] >> 63;
        }
        (U256(out), carry == 1)
    }
}

/// Long division of a 512-bit value by a nonzero 256-bit modulus: `(q, r)` with
/// `wide = q * m + r`, `r < m`. The quotient is returned as 512 bits.
pub fn divrem_wide(wide: &[u64; 8], m: &U256) -> ([u64; 8], U256) {
    assert!(!m.is_zero(), "division by zero");
    let mut q = [0u64; 8];
    let mut r = U256::ZERO;
    for i in (0..512).rev() {
        let (mut s, carry) = r.shl1();
        s.0[0] |= (wide[i / 64] >> (i % 64)) & 1;
        if carry || s >= *m {
            s = s.sbb(m).0;
            q[i / 64] |= 1 << (i % 64);
        }
        r = s;
    }
    (q, r)
}

/// `p = 2^256 - 2^224 + 2^192 + 2^96 - 1` (SP 800-186 section 3.2.1.3).
pub const P: U256 =
    U256::from_be_hex("ffffffff00000001000000000000000000000000ffffffffffffffffffffffff");
/// Order of `G`.
pub const N: U256 =
    U256::from_be_hex("ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551");
/// Curve coefficient `b`; `a = -3`.
pub const B: U256 =
    U256::from_be_hex("5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b");
/// Base point `x` coordinate.
pub const GX: U256 =
    U256::from_be_hex("6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296");
/// Base point `y` coordinate.
pub const GY: U256 =
    U256::from_be_hex("4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5");

/// Which modulus a record is taken over.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Modulus {
    /// The base field prime `p`.
    P,
    /// The group order `n`.
    N,
}

impl Modulus {
    pub fn value(self) -> U256 {
        match self {
            Modulus::P => P,
            Modulus::N => N,
        }
    }
}

/// `x * y = q * m + r` over the integers, `0 <= r < m`, `y < m`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MulModRecord {
    pub x: U256,
    pub y: U256,
    pub q: U256,
    pub r: U256,
    pub modulus: Modulus,
}

/// `x + y = c * m + r` over the integers, `c in {0, 1}`, `x, y, r < m`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AddModRecord {
    pub x: U256,
    pub y: U256,
    pub c: bool,
    pub r: U256,
    pub modulus: Modulus,
}

/// `x - y + c * m = r` over the integers, `c in {0, 1}`, `x, y, r < m`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SubModRecord {
    pub x: U256,
    pub y: U256,
    pub c: bool,
    pub r: U256,
    pub modulus: Modulus,
}

/// One modular operation of the trace.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Record {
    Mul(MulModRecord),
    Add(AddModRecord),
    Sub(SubModRecord),
}

impl Record {
    pub fn r(&self) -> U256 {
        match self {
            Record::Mul(m) => m.r,
            Record::Add(a) => a.r,
            Record::Sub(s) => s.r,
        }
    }

    pub fn r_mut(&mut self) -> &mut U256 {
        match self {
            Record::Mul(m) => &mut m.r,
            Record::Add(a) => &mut a.r,
            Record::Sub(s) => &mut s.r,
        }
    }

    /// Check the record's integer equation and range conditions.
    pub fn holds(&self) -> bool {
        match self {
            Record::Mul(m) => m.holds(),
            Record::Add(a) => a.holds(),
            Record::Sub(s) => s.holds(),
        }
    }
}

// Independent schoolbook integer arithmetic on 32-bit limbs, used only by the trace checker.
mod zcheck {
    use super::U256;

    pub type Z = [u32; 18];

    pub fn from(a: &U256) -> Z {
        let mut z = [0u32; 18];
        for i in 0..4 {
            z[2 * i] = a.0[i] as u32;
            z[2 * i + 1] = (a.0[i] >> 32) as u32;
        }
        z
    }

    pub fn mul(a: &Z, b: &Z) -> Z {
        let mut out = [0u32; 36];
        for i in 0..18 {
            let mut carry = 0u64;
            for j in 0..18 {
                let t = out[i + j] as u64 + a[i] as u64 * b[j] as u64 + carry;
                out[i + j] = t as u32;
                carry = t >> 32;
            }
            out[i + 18] = carry as u32;
        }
        assert!(out[18..] == [0; 18], "product exceeds checker width");
        out[..18].try_into().unwrap()
    }

    pub fn add(a: &Z, b: &Z) -> Z {
        let mut z = [0u32; 18];
        let mut carry = 0u64;
        for k in 0..18 {
            let t = a[k] as u64 + b[k] as u64 + carry;
            z[k] = t as u32;
            carry = t >> 32;
        }
        assert!(carry == 0, "sum exceeds checker width");
        z
    }

    pub fn lt(a: &Z, b: &Z) -> bool {
        for k in (0..18).rev() {
            if a[k] != b[k] {
                return a[k] < b[k];
            }
        }
        false
    }
}

impl MulModRecord {
    pub fn holds(&self) -> bool {
        use zcheck::*;
        let m = from(&self.modulus.value());
        let (x, y, q, r) = (from(&self.x), from(&self.y), from(&self.q), from(&self.r));
        lt(&r, &m) && lt(&y, &m) && mul(&x, &y) == add(&mul(&q, &m), &r)
    }
}

impl AddModRecord {
    pub fn holds(&self) -> bool {
        use zcheck::*;
        let m = from(&self.modulus.value());
        let (x, y, r) = (from(&self.x), from(&self.y), from(&self.r));
        let cm = if self.c { m } else { [0; 18] };
        lt(&x, &m) && lt(&y, &m) && lt(&r, &m) && add(&x, &y) == add(&cm, &r)
    }
}

impl SubModRecord {
    pub fn holds(&self) -> bool {
        use zcheck::*;
        let m = from(&self.modulus.value());
        let (x, y, r) = (from(&self.x), from(&self.y), from(&self.r));
        let cm = if self.c { m } else { [0; 18] };
        lt(&x, &m) && lt(&y, &m) && lt(&r, &m) && add(&x, &cm) == add(&r, &y)
    }
}

/// Modular arithmetic engine; records every operation when tracing.
struct Ctx {
    rec: Option<Vec<Record>>,
}

impl Ctx {
    fn new(trace: bool) -> Ctx {
        Ctx {
            rec: if trace { Some(Vec::new()) } else { None },
        }
    }

    fn take(&mut self) -> Vec<Record> {
        self.rec.as_mut().map(std::mem::take).unwrap_or_default()
    }

    fn push(&mut self, r: Record) {
        if let Some(v) = self.rec.as_mut() {
            v.push(r);
        }
    }

    fn mul_record(x: U256, y: U256, modulus: Modulus) -> MulModRecord {
        let m = modulus.value();
        assert!(y < m, "MulModRecord requires y < m");
        let (q, r) = divrem_wide(&x.mul_wide(&y), &m);
        debug_assert!(q[4..] == [0; 4]);
        MulModRecord {
            x,
            y,
            q: U256([q[0], q[1], q[2], q[3]]),
            r,
            modulus,
        }
    }

    fn mul(&mut self, x: U256, y: U256, modulus: Modulus) -> U256 {
        let rec = Self::mul_record(x, y, modulus);
        self.push(Record::Mul(rec));
        rec.r
    }

    fn add(&mut self, x: U256, y: U256, modulus: Modulus) -> U256 {
        let m = modulus.value();
        let (s, carry) = x.adc(&y);
        let c = carry || s >= m;
        let r = if c { s.sbb(&m).0 } else { s };
        self.push(Record::Add(AddModRecord {
            x,
            y,
            c,
            r,
            modulus,
        }));
        r
    }

    fn sub(&mut self, x: U256, y: U256, modulus: Modulus) -> U256 {
        let m = modulus.value();
        let (d, borrow) = x.sbb(&y);
        let r = if borrow { d.adc(&m).0 } else { d };
        self.push(Record::Sub(SubModRecord {
            x,
            y,
            c: borrow,
            r,
            modulus,
        }));
        r
    }
}

/// `a^e mod m` by square-and-multiply, unrecorded.
fn pow_mod(a: U256, e: &U256, modulus: Modulus) -> U256 {
    let mut acc = U256::ONE;
    let base = Ctx::mul_record(a, U256::ONE, modulus).r;
    for i in (0..256).rev() {
        acc = Ctx::mul_record(acc, acc, modulus).r;
        if e.bit(i) {
            acc = Ctx::mul_record(acc, base, modulus).r;
        }
    }
    acc
}

/// `a^-1 mod m` by Fermat's little theorem (`m` prime); zero maps to zero.
pub fn inv_mod(a: U256, modulus: Modulus) -> U256 {
    let e = modulus.value().sbb(&U256([2, 0, 0, 0])).0;
    pow_mod(a, &e, modulus)
}

/// Kind of a straight-line modular operation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OpKind {
    Mul,
    Add,
    Sub,
}

/// `reg[dst] <- reg[a] (op) reg[b]`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Op {
    pub kind: OpKind,
    pub dst: u8,
    pub a: u8,
    pub b: u8,
}

const fn mul(dst: u8, a: u8, b: u8) -> Op {
    Op {
        kind: OpKind::Mul,
        dst,
        a,
        b,
    }
}
const fn add(dst: u8, a: u8, b: u8) -> Op {
    Op {
        kind: OpKind::Add,
        dst,
        a,
        b,
    }
}
const fn sub(dst: u8, a: u8, b: u8) -> Op {
    Op {
        kind: OpKind::Sub,
        dst,
        a,
        b,
    }
}

/// Register file layout for [`POINT_ADD`].
pub mod reg {
    pub const X1: u8 = 0;
    pub const Y1: u8 = 1;
    pub const Z1: u8 = 2;
    pub const X2: u8 = 3;
    pub const Y2: u8 = 4;
    pub const Z2: u8 = 5;
    pub const B: u8 = 6;
    pub const T0: u8 = 7;
    pub const T1: u8 = 8;
    pub const T2: u8 = 9;
    pub const T3: u8 = 10;
    pub const T4: u8 = 11;
    pub const X3: u8 = 12;
    pub const Y3: u8 = 13;
    pub const Z3: u8 = 14;
    pub const COUNT: usize = 15;
}

/// Renes-Costello-Batina 2016, Algorithm 4: complete projective addition on
/// `Y^2 Z = X^3 - 3 X Z^2 + b Z^3`, `(X3:Y3:Z3) = (X1:Y1:Z1) + (X2:Y2:Z2)`, all mod `p`.
/// Line `i` of the algorithm is entry `i - 1`.
pub const POINT_ADD: [Op; 43] = {
    use reg::*;
    [
        mul(T0, X1, X2),
        mul(T1, Y1, Y2),
        mul(T2, Z1, Z2),
        add(T3, X1, Y1),
        add(T4, X2, Y2),
        mul(T3, T3, T4),
        add(T4, T0, T1),
        sub(T3, T3, T4),
        add(T4, Y1, Z1),
        add(X3, Y2, Z2),
        mul(T4, T4, X3),
        add(X3, T1, T2),
        sub(T4, T4, X3),
        add(X3, X1, Z1),
        add(Y3, X2, Z2),
        mul(X3, X3, Y3),
        add(Y3, T0, T2),
        sub(Y3, X3, Y3),
        mul(Z3, B, T2),
        sub(X3, Y3, Z3),
        add(Z3, X3, X3),
        add(X3, X3, Z3),
        sub(Z3, T1, X3),
        add(X3, T1, X3),
        mul(Y3, B, Y3),
        add(T1, T2, T2),
        add(T2, T1, T2),
        sub(Y3, Y3, T2),
        sub(Y3, Y3, T0),
        add(T1, Y3, Y3),
        add(Y3, T1, Y3),
        add(T1, T0, T0),
        add(T0, T1, T0),
        sub(T0, T0, T2),
        mul(T1, T4, Y3),
        mul(T2, T0, Y3),
        mul(Y3, X3, Z3),
        add(Y3, Y3, T2),
        mul(X3, X3, T3),
        sub(X3, X3, T1),
        mul(Z3, Z3, T4),
        mul(T1, T3, T0),
        add(Z3, Z3, T1),
    ]
};

/// Register layout for [`ON_CURVE`]: inputs `x = 0`, `y = 1`, `b = 2`; outputs
/// `lhs = y^2` in register 3 and `rhs = x^3 - 3x + b` in register 4.
pub const ON_CURVE_REGS: usize = 6;

/// SEC 1 section 3.2.2.1 step 3: `y^2 = x^3 - 3x + b (mod p)`.
pub const ON_CURVE: [Op; 7] = [
    mul(3, 1, 1),
    mul(4, 0, 0),
    mul(4, 4, 0),
    add(5, 0, 0),
    add(5, 5, 0),
    sub(4, 4, 5),
    add(4, 4, 2),
];

fn run(ctx: &mut Ctx, prog: &[Op], regs: &mut [U256], modulus: Modulus) {
    for op in prog {
        let (a, b) = (regs[op.a as usize], regs[op.b as usize]);
        regs[op.dst as usize] = match op.kind {
            OpKind::Mul => ctx.mul(a, b, modulus),
            OpKind::Add => ctx.add(a, b, modulus),
            OpKind::Sub => ctx.sub(a, b, modulus),
        };
    }
}

/// Replay `prog` against witnessed records: each record must hold, match the op's kind and
/// modulus, and take its inputs from the current registers; its `r` becomes the destination.
fn replay(prog: &[Op], regs: &mut [U256], records: &[Record], modulus: Modulus) -> bool {
    if records.len() != prog.len() {
        return false;
    }
    for (op, rec) in prog.iter().zip(records) {
        let (a, b) = (regs[op.a as usize], regs[op.b as usize]);
        let ok = match (op.kind, rec) {
            (OpKind::Mul, Record::Mul(m)) => m.x == a && m.y == b && m.modulus == modulus,
            (OpKind::Add, Record::Add(s)) => s.x == a && s.y == b && s.modulus == modulus,
            (OpKind::Sub, Record::Sub(s)) => s.x == a && s.y == b && s.modulus == modulus,
            _ => false,
        };
        if !ok || !rec.holds() {
            return false;
        }
        regs[op.dst as usize] = rec.r();
    }
    true
}

/// A projective point `(X : Y : Z)`; `Z = 0` is the identity.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ProjectivePoint {
    pub x: U256,
    pub y: U256,
    pub z: U256,
}

impl ProjectivePoint {
    pub const IDENTITY: ProjectivePoint = ProjectivePoint {
        x: U256::ZERO,
        y: U256::ONE,
        z: U256::ZERO,
    };
    pub const GENERATOR: ProjectivePoint = ProjectivePoint {
        x: GX,
        y: GY,
        z: U256::ONE,
    };

    pub fn from_affine(x: U256, y: U256) -> ProjectivePoint {
        ProjectivePoint { x, y, z: U256::ONE }
    }

    pub fn is_identity(&self) -> bool {
        self.z.is_zero()
    }

    /// Affine `(x, y)`, or `None` for the identity.
    pub fn to_affine(&self) -> Option<(U256, U256)> {
        if self.is_identity() {
            return None;
        }
        let zi = inv_mod(self.z, Modulus::P);
        let mut c = Ctx::new(false);
        Some((c.mul(self.x, zi, Modulus::P), c.mul(self.y, zi, Modulus::P)))
    }

    /// Complete addition ([`POINT_ADD`]); valid for all inputs including doubling.
    pub fn add(&self, other: &ProjectivePoint) -> ProjectivePoint {
        point_add(&mut Ctx::new(false), self, other)
    }

    /// `k * self`, double-and-add from the top bit.
    pub fn mul_scalar(&self, k: &U256) -> ProjectivePoint {
        let mut acc = ProjectivePoint::IDENTITY;
        for i in (0..256).rev() {
            acc = acc.add(&acc);
            if k.bit(i) {
                acc = acc.add(self);
            }
        }
        acc
    }

    pub fn neg(&self) -> ProjectivePoint {
        let y = Ctx::new(false).sub(U256::ZERO, self.y, Modulus::P);
        ProjectivePoint { y, ..*self }
    }
}

fn point_regs(p1: &ProjectivePoint, p2: &ProjectivePoint) -> [U256; reg::COUNT] {
    let mut regs = [U256::ZERO; reg::COUNT];
    regs[reg::X1 as usize] = p1.x;
    regs[reg::Y1 as usize] = p1.y;
    regs[reg::Z1 as usize] = p1.z;
    regs[reg::X2 as usize] = p2.x;
    regs[reg::Y2 as usize] = p2.y;
    regs[reg::Z2 as usize] = p2.z;
    regs[reg::B as usize] = B;
    regs
}

fn point_out(regs: &[U256; reg::COUNT]) -> ProjectivePoint {
    ProjectivePoint {
        x: regs[reg::X3 as usize],
        y: regs[reg::Y3 as usize],
        z: regs[reg::Z3 as usize],
    }
}

fn point_add(ctx: &mut Ctx, p1: &ProjectivePoint, p2: &ProjectivePoint) -> ProjectivePoint {
    let mut regs = point_regs(p1, p2);
    run(ctx, &POINT_ADD, &mut regs, Modulus::P);
    point_out(&regs)
}

fn point_replay(
    p1: &ProjectivePoint,
    p2: &ProjectivePoint,
    records: &[Record],
) -> Option<ProjectivePoint> {
    let mut regs = point_regs(p1, p2);
    replay(&POINT_ADD, &mut regs, records, Modulus::P).then(|| point_out(&regs))
}

/// `x^3 - 3x + b mod p`.
fn curve_rhs(x: U256) -> U256 {
    let mut regs = [x, U256::ZERO, B, U256::ZERO, U256::ZERO, U256::ZERO];
    run(&mut Ctx::new(false), &ON_CURVE, &mut regs, Modulus::P);
    regs[4]
}

/// An ECDSA P-256 public key: an affine point validated per SEC 1 section 3.2.2.1
/// (coordinates in `[0, p)`, on the curve, not the identity; cofactor 1 makes the
/// subgroup check `n Q = O` automatic).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PublicKey {
    x: U256,
    y: U256,
}

impl PublicKey {
    /// SEC 1 section 2.3.4 Octet-String-to-Elliptic-Curve-Point: `0x04 || X || Y` (65 bytes)
    /// or `0x02/0x03 || X` (33 bytes; `y = rhs^((p+1)/4)` since `p = 3 mod 4`). The identity
    /// encoding `0x00` is rejected.
    pub fn from_sec1(bytes: &[u8]) -> Option<Self> {
        match (bytes.first()?, bytes.len()) {
            (0x04, 65) => {
                let x = U256::from_be_bytes(bytes[1..33].try_into().unwrap());
                let y = U256::from_be_bytes(bytes[33..65].try_into().unwrap());
                Self::from_affine(x, y)
            }
            (tag @ (0x02 | 0x03), 33) => {
                let x = U256::from_be_bytes(bytes[1..33].try_into().unwrap());
                if x >= P {
                    return None;
                }
                let rhs = curve_rhs(x);
                let e = P.adc(&U256::ONE).0; // p + 1 < 2^256
                let e = U256([
                    (e.0[0] >> 2) | (e.0[1] << 62),
                    (e.0[1] >> 2) | (e.0[2] << 62),
                    (e.0[2] >> 2) | (e.0[3] << 62),
                    e.0[3] >> 2,
                ]);
                let mut y = pow_mod(rhs, &e, Modulus::P);
                if Ctx::mul_record(y, y, Modulus::P).r != rhs {
                    return None;
                }
                if y.bit(0) != (*tag == 0x03) {
                    y = Ctx::new(false).sub(U256::ZERO, y, Modulus::P);
                }
                Self::from_affine(x, y)
            }
            _ => None,
        }
    }

    /// Validate an affine point (SEC 1 section 3.2.2.1 steps 2-3).
    pub fn from_affine(x: U256, y: U256) -> Option<Self> {
        if x >= P || y >= P {
            return None;
        }
        (Ctx::mul_record(y, y, Modulus::P).r == curve_rhs(x)).then_some(PublicKey { x, y })
    }

    /// Uncompressed SEC 1 encoding.
    pub fn to_sec1_uncompressed(&self) -> [u8; 65] {
        let mut out = [0u8; 65];
        out[0] = 0x04;
        out[1..33].copy_from_slice(&self.x.to_be_bytes());
        out[33..].copy_from_slice(&self.y.to_be_bytes());
        out
    }

    pub fn x(&self) -> U256 {
        self.x
    }

    pub fn y(&self) -> U256 {
        self.y
    }
}

/// Witness trace of one FIPS 186-5 section 6.4.2 verification.
///
/// Execution order, all values recorded:
/// 1. `on_curve`: [`ON_CURVE`] on `(qx, qy)` mod `p`; registers 3 and 4 must agree.
/// 2. `w`: `s * w = q n + 1`; `u1`: `e * w mod n`; `u2`: `r * w mod n`.
/// 3. `u1_bits`, `u2_bits`: 256 bits each, least significant first, recomposing `u1`, `u2`.
/// 4. `g_plus_q`: [`POINT_ADD`] of `G` and `(qx : qy : 1)`.
/// 5. `ladder`: Shamir/Straus from bit 255 down to 0, starting at `(0 : 1 : 0)`: each bit is
///    one doubling `R + R`, then, when `(u1_i, u2_i) != (0, 0)`, one addition of `G`, `Q` or
///    `G + Q` for `(1,0)`, `(0,1)`, `(1,1)`. Each entry is one [`POINT_ADD`] run.
/// 6. With `R = (X : Y : Z)` the result: `z_inv` (`Z * zinv = q p + 1`), `x_affine`
///    (`X * zinv mod p`) and `x_mod_n` (`x_affine * 1 = q n + v`), all absent when `Z = 0`.
/// 7. `verdict`: `Z != 0` and `v == r`.
#[derive(Clone, Debug)]
pub struct EcdsaTrace {
    pub qx: U256,
    pub qy: U256,
    pub e: U256,
    pub r: U256,
    pub s: U256,
    pub on_curve: Vec<Record>,
    pub w: MulModRecord,
    pub u1: MulModRecord,
    pub u2: MulModRecord,
    pub u1_bits: Vec<bool>,
    pub u2_bits: Vec<bool>,
    pub g_plus_q: Vec<Record>,
    pub ladder: Vec<Vec<Record>>,
    pub z_inv: Option<MulModRecord>,
    pub x_affine: Option<MulModRecord>,
    pub x_mod_n: Option<MulModRecord>,
    pub verdict: bool,
}

impl EcdsaTrace {
    /// Every record in execution order.
    pub fn records(&self) -> Vec<Record> {
        let mut v = self.on_curve.clone();
        v.extend([
            Record::Mul(self.w),
            Record::Mul(self.u1),
            Record::Mul(self.u2),
        ]);
        v.extend(self.g_plus_q.iter().copied());
        for step in &self.ladder {
            v.extend(step.iter().copied());
        }
        for m in [self.z_inv, self.x_affine, self.x_mod_n]
            .into_iter()
            .flatten()
        {
            v.push(Record::Mul(m));
        }
        v
    }

    /// Mutable access to the [`Record`]s of `on_curve`, `g_plus_q` and `ladder`, in order.
    pub fn records_mut(&mut self) -> Vec<&mut Record> {
        let mut v: Vec<&mut Record> = self.on_curve.iter_mut().collect();
        v.extend(self.g_plus_q.iter_mut());
        for step in &mut self.ladder {
            v.extend(step.iter_mut());
        }
        v
    }

    /// Re-verify the whole trace over the integers: every record's equation and ranges (with
    /// an independent 32-bit-limb schoolbook multiplier), the wiring of every record to the
    /// values it consumes, the scalar bit decompositions and the final verdict.
    pub fn check(&self) -> bool {
        let one = U256::ONE;
        if self.qx >= P || self.qy >= P {
            return false;
        }
        if self.r.is_zero() || self.r >= N || self.s.is_zero() || self.s >= N {
            return false;
        }
        let mut regs = [self.qx, self.qy, B, U256::ZERO, U256::ZERO, U256::ZERO];
        if !replay(&ON_CURVE, &mut regs, &self.on_curve, Modulus::P) || regs[3] != regs[4] {
            return false;
        }
        let w = self.w;
        if !(w.holds() && w.modulus == Modulus::N && w.x == self.s && w.r == one) {
            return false;
        }
        for (rec, x) in [(&self.u1, self.e), (&self.u2, self.r)] {
            if !(rec.holds() && rec.modulus == Modulus::N && rec.x == x && rec.y == w.y) {
                return false;
            }
        }
        for (bits, u) in [(&self.u1_bits, self.u1.r), (&self.u2_bits, self.u2.r)] {
            if bits.len() != 256 {
                return false;
            }
            let mut acc = U256::ZERO;
            for (i, &b) in bits.iter().enumerate() {
                if b {
                    acc.0[i / 64] |= 1 << (i % 64);
                }
            }
            if acc != u {
                return false;
            }
        }
        let g = ProjectivePoint::GENERATOR;
        let q = ProjectivePoint::from_affine(self.qx, self.qy);
        let Some(gq) = point_replay(&g, &q, &self.g_plus_q) else {
            return false;
        };
        let table = [None, Some(g), Some(q), Some(gq)];
        let mut steps = self.ladder.iter();
        let mut acc = ProjectivePoint::IDENTITY;
        for i in (0..256).rev() {
            let Some(next) = steps.next().and_then(|s| point_replay(&acc, &acc, s)) else {
                return false;
            };
            acc = next;
            let sel = self.u1_bits[i] as usize | ((self.u2_bits[i] as usize) << 1);
            if let Some(t) = table[sel] {
                let Some(next) = steps.next().and_then(|s| point_replay(&acc, &t, s)) else {
                    return false;
                };
                acc = next;
            }
        }
        if steps.next().is_some() {
            return false;
        }
        match (self.z_inv, self.x_affine, self.x_mod_n) {
            (None, None, None) => acc.z.is_zero() && !self.verdict,
            (Some(zi), Some(xa), Some(xn)) => {
                zi.holds()
                    && zi.modulus == Modulus::P
                    && zi.x == acc.z
                    && zi.r == one
                    && xa.holds()
                    && xa.modulus == Modulus::P
                    && xa.x == acc.x
                    && xa.y == zi.y
                    && xn.holds()
                    && xn.modulus == Modulus::N
                    && xn.x == xa.r
                    && xn.y == one
                    && self.verdict == (xn.r == self.r)
            }
            _ => false,
        }
    }
}

fn scalar_in_range(v: &U256) -> bool {
    !v.is_zero() && *v < N
}

/// The single verification routine; records when `trace` is set.
fn verify_core(
    pk: &PublicKey,
    digest: &[u8; 32],
    r: &[u8; 32],
    s: &[u8; 32],
    trace: bool,
) -> Option<EcdsaTrace> {
    let (r, s) = (U256::from_be_bytes(r), U256::from_be_bytes(s));
    // FIPS 186-5 section 6.4.2 step 2: r, s in [1, n-1].
    if !scalar_in_range(&r) || !scalar_in_range(&s) {
        return None;
    }
    // Step 3-4: e = leftmost 256 bits of the digest, as an integer (no reduction needed:
    // the record e * w = q n + u1 takes e < 2^256 directly).
    let e = U256::from_be_bytes(digest);
    let mut ctx = Ctx::new(trace);

    let mut regs = [pk.x, pk.y, B, U256::ZERO, U256::ZERO, U256::ZERO];
    run(&mut ctx, &ON_CURVE, &mut regs, Modulus::P);
    if regs[3] != regs[4] {
        return None;
    }
    let on_curve = ctx.take();

    // Step 5: w = s^-1 mod n, u1 = e w mod n, u2 = r w mod n.
    let w = Ctx::mul_record(s, inv_mod(s, Modulus::N), Modulus::N);
    let u1 = Ctx::mul_record(e, w.y, Modulus::N);
    let u2 = Ctx::mul_record(r, w.y, Modulus::N);
    let u1_bits: Vec<bool> = (0..256).map(|i| u1.r.bit(i)).collect();
    let u2_bits: Vec<bool> = (0..256).map(|i| u2.r.bit(i)).collect();

    // Step 6: R = u1 G + u2 Q (Shamir/Straus).
    let g = ProjectivePoint::GENERATOR;
    let q = ProjectivePoint::from_affine(pk.x, pk.y);
    let gq = point_add(&mut ctx, &g, &q);
    let g_plus_q = ctx.take();
    let table = [None, Some(g), Some(q), Some(gq)];
    let mut ladder = Vec::new();
    let mut acc = ProjectivePoint::IDENTITY;
    for i in (0..256).rev() {
        acc = point_add(&mut ctx, &acc, &acc);
        ladder.push(ctx.take());
        let sel = u1_bits[i] as usize | ((u2_bits[i] as usize) << 1);
        if let Some(t) = table[sel] {
            acc = point_add(&mut ctx, &acc, &t);
            ladder.push(ctx.take());
        }
    }

    // Steps 7-8: reject R = O; v = x_R mod n; accept iff v = r.
    let (z_inv, x_affine, x_mod_n, verdict) = if acc.is_identity() {
        (None, None, None, false)
    } else {
        let zi = Ctx::mul_record(acc.z, inv_mod(acc.z, Modulus::P), Modulus::P);
        let xa = Ctx::mul_record(acc.x, zi.y, Modulus::P);
        let xn = Ctx::mul_record(xa.r, U256::ONE, Modulus::N);
        let v = xn.r == r;
        (Some(zi), Some(xa), Some(xn), v)
    };

    Some(EcdsaTrace {
        qx: pk.x,
        qy: pk.y,
        e,
        r,
        s,
        on_curve,
        w,
        u1,
        u2,
        u1_bits,
        u2_bits,
        g_plus_q,
        ladder,
        z_inv,
        x_affine,
        x_mod_n,
        verdict,
    })
}

/// FIPS 186-5 section 6.4.2 verification of `(r, s)` against a 32-byte digest, `e` being the
/// digest read as a big-endian integer.
pub fn verify_prehash(pk: &PublicKey, digest: &[u8; 32], r: &[u8; 32], s: &[u8; 32]) -> bool {
    verify_core(pk, digest, r, s, false).is_some_and(|t| t.verdict)
}

/// [`verify_prehash`] with the SHA-256 (FIPS 180-4) digest of `msg`.
pub fn verify(pk: &PublicKey, msg: &[u8], r: &[u8; 32], s: &[u8; 32]) -> bool {
    verify_prehash(pk, &crate::sha256::sha256(msg), r, s)
}

/// [`verify_prehash`] additionally requiring `s <= (n - 1) / 2`. Plain ECDSA accepts both
/// `(r, s)` and `(r, n - s)`; this variant admits exactly one of the pair.
pub fn verify_prehash_low_s(pk: &PublicKey, digest: &[u8; 32], r: &[u8; 32], s: &[u8; 32]) -> bool {
    U256::from_be_bytes(s) <= HALF_N && verify_prehash(pk, digest, r, s)
}

/// [`verify`] with the low-`s` rule of [`verify_prehash_low_s`].
pub fn verify_low_s(pk: &PublicKey, msg: &[u8], r: &[u8; 32], s: &[u8; 32]) -> bool {
    verify_prehash_low_s(pk, &crate::sha256::sha256(msg), r, s)
}

/// `(n - 1) / 2`.
pub const HALF_N: U256 =
    U256::from_be_hex("7fffffff800000007fffffffffffffffde737d56d38bcf4279dce5617e3192a8");

/// Witness trace of [`verify_prehash`]. `None` when `r` or `s` is outside `[1, n-1]`;
/// otherwise the trace, whose `verdict` equals the result of [`verify_prehash`].
pub fn verify_trace(
    pk: &PublicKey,
    digest: &[u8; 32],
    r: &[u8; 32],
    s: &[u8; 32],
) -> Option<EcdsaTrace> {
    verify_core(pk, digest, r, s, true)
}

/// Strict DER `ECDSA-Sig-Value ::= SEQUENCE { r INTEGER, s INTEGER }` (SEC 1 appendix C.8,
/// X.690 DER): short-form lengths only, minimal non-negative integers of at most 32
/// significant bytes, no trailing data.
pub fn parse_der_signature(der: &[u8]) -> Option<([u8; 32], [u8; 32])> {
    fn integer(b: &[u8]) -> Option<([u8; 32], &[u8])> {
        let (&tag, b) = b.split_first()?;
        let (&len, b) = b.split_first()?;
        let len = len as usize;
        if tag != 0x02 || len == 0 || len > 33 || b.len() < len {
            return None;
        }
        let (v, rest) = b.split_at(len);
        if v[0] & 0x80 != 0 {
            return None;
        }
        if len > 1 && v[0] == 0 && v[1] & 0x80 == 0 {
            return None;
        }
        let v = if v[0] == 0 && len > 1 { &v[1..] } else { v };
        if v.len() > 32 {
            return None;
        }
        let mut out = [0u8; 32];
        out[32 - v.len()..].copy_from_slice(v);
        Some((out, rest))
    }
    let (&tag, b) = der.split_first()?;
    let (&len, b) = b.split_first()?;
    if tag != 0x30 || len & 0x80 != 0 || b.len() != len as usize {
        return None;
    }
    let (r, b) = integer(b)?;
    let (s, b) = integer(b)?;
    b.is_empty().then_some((r, s))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn p256_constants() {
        // `2^256 - 2^224 + 2^192 + 2^96 - 1`, modulo `2^256`.
        let pow2 = |k: usize| U256(core::array::from_fn(|i| if i == k / 64 { 1 << (k % 64) } else { 0 }));
        let p = U256::ZERO.sbb(&pow2(224)).0.adc(&pow2(192)).0.adc(&pow2(96)).0.sbb(&U256::ONE).0;
        assert_eq!(p, P);
        let n1 = N.sbb(&U256::ONE).0;
        assert_eq!(
            U256([
                (n1.0[0] >> 1) | (n1.0[1] << 63),
                (n1.0[1] >> 1) | (n1.0[2] << 63),
                (n1.0[2] >> 1) | (n1.0[3] << 63),
                n1.0[3] >> 1
            ]),
            HALF_N
        );
    }

    #[test]
    fn p256_generator_on_curve_and_order() {
        assert!(PublicKey::from_affine(GX, GY).is_some());
        let g = ProjectivePoint::GENERATOR;
        assert!(g.mul_scalar(&N).is_identity());
        let n1 = N.sbb(&U256::ONE).0;
        assert_eq!(g.mul_scalar(&n1).to_affine(), g.neg().to_affine());
    }

    #[test]
    fn p256_complete_addition_cases() {
        let g = ProjectivePoint::GENERATOR;
        let o = ProjectivePoint::IDENTITY;
        let g2 = g.add(&g);
        assert!(o.add(&o).is_identity());
        assert_eq!(g.add(&o).to_affine(), g.to_affine());
        assert_eq!(o.add(&g).to_affine(), g.to_affine());
        assert!(g.add(&g.neg()).is_identity());
        // 2G + G == G + 2G == 3G by scalar
        let g3 = g.mul_scalar(&U256([3, 0, 0, 0]));
        assert_eq!(g2.add(&g).to_affine(), g3.to_affine());
        assert_eq!(g.add(&g2).to_affine(), g3.to_affine());
        // affine chord-tangent cross-check for 2G
        let mut c = Ctx::new(false);
        let p = Modulus::P;
        let (x, y) = (GX, GY);
        let xx = c.mul(x, x, p);
        let two_xx = c.add(xx, xx, p);
        let three_xx = c.add(two_xx, xx, p);
        let num = c.sub(three_xx, U256([3, 0, 0, 0]), p);
        let den = c.add(y, y, p);
        let lam = c.mul(num, inv_mod(den, p), p);
        let l2 = c.mul(lam, lam, p);
        let t = c.sub(l2, x, p);
        let x2 = c.sub(t, x, p);
        let dx = c.sub(x, x2, p);
        let ldx = c.mul(lam, dx, p);
        let y2 = c.sub(ldx, y, p);
        assert_eq!(g2.to_affine(), Some((x2, y2)));
    }

    #[test]
    fn p256_divrem_and_inverse() {
        let a =
            U256::from_be_hex("0123456789abcdeffedcba98765432100f1e2d3c4b5a69788796a5b4c3d2e1f0");
        for m in [Modulus::P, Modulus::N] {
            let rec = Ctx::mul_record(a, inv_mod(a, m), m);
            assert_eq!(rec.r, U256::ONE);
            assert!(rec.holds());
        }
    }

    #[test]
    fn p256_compressed_roundtrip() {
        let g = PublicKey::from_affine(GX, GY).unwrap();
        let mut c = [0u8; 33];
        c[0] = if GY.bit(0) { 0x03 } else { 0x02 };
        c[1..].copy_from_slice(&GX.to_be_bytes());
        assert_eq!(PublicKey::from_sec1(&c), Some(g));
        c[0] ^= 1;
        assert_eq!(PublicKey::from_sec1(&c).unwrap().y(), g.y().neg_mod_p());
    }

    impl U256 {
        fn neg_mod_p(&self) -> U256 {
            Ctx::new(false).sub(U256::ZERO, *self, Modulus::P)
        }
    }
}
