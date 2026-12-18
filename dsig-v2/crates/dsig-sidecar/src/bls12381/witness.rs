//! The pairing copy's input vector (`Dsig.Sidecar.Bls.PairingCircuit`, 12,553 slots), computed
//! here per aggregate from the signature bytes, `H` and `apk`: the slots
//! `Dsig.Sidecar.Bls.PairingWitness.witness` writes, value for value. The prover trusts none of
//! it (the circuit's checks and the receiver's public bits do), so this only has to be right; the
//! tests compare it with the Lean vectors.
//!
//! The values: the public bits; `H`, `apk` and the decoded signature `S`; per Miller step `t < 63`
//! both loops' doubling (and at a set bit of `|x|` addition) witnesses — slope, inverse, point,
//! `l x`, `x_P l` — and the accumulator's products `F²`, `F² ℓ_A`, `F² ℓ_A ℓ_B` (and at a set bit
//! two more); the residue witness `c = f^s`, `c' = f^((h-1) s)`, `W` from `z = f^((h-1) t)` of
//! `f = conj(F_63)` (`Dsig.Bls12381.residueWitness`), and the square-and-multiply chain of
//! `c^|x|`; then the signature's decoding and `[r] S = O` witnesses (`Dsig.Sidecar.Bls.Sig.fill`).
//! Inverses, square roots and the decoded point are unique, so any correct arithmetic gives
//! Lean's values; the residue witness is a choice, made with Lean's exponents
//! ([`super::witness_consts`]).

use super::witness_consts::{BEZ_S, H1_BEZ_S, H1_BEZ_T};
use super::{G1Coords, G2Coords, pairing_public_bits};
use crate::field::PrimeField;
use crate::fields::FpBls381;
use std::sync::OnceLock;

type F = FpBls381;
const Z: F = <F as PrimeField>::ZERO;
const O: F = <F as PrimeField>::ONE;

fn inv(a: F) -> F {
    <F as PrimeField>::inverse(a)
}

/// `Fp2 = Fp[u]/(u² + 1)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct F2(F, F);
/// `Fp6 = Fp2[v]/(v³ - ξ)`, `ξ = 1 + u`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct F6(F2, F2, F2);
/// `Fp12 = Fp6[w]/(w² - v)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct F12(F6, F6);

impl F2 {
    const ZERO: F2 = F2(Z, Z);
    const ONE: F2 = F2(O, Z);
    fn add(self, b: F2) -> F2 {
        F2(self.0 + b.0, self.1 + b.1)
    }
    fn sub(self, b: F2) -> F2 {
        F2(self.0 - b.0, self.1 - b.1)
    }
    fn neg(self) -> F2 {
        F2(-self.0, -self.1)
    }
    fn mul(self, b: F2) -> F2 {
        F2(self.0 * b.0 - self.1 * b.1, self.0 * b.1 + self.1 * b.0)
    }
    fn scale(self, k: F) -> F2 {
        F2(self.0 * k, self.1 * k)
    }
    /// `x ξ = x (1 + u)`.
    fn mul_xi(self) -> F2 {
        F2(self.0 - self.1, self.0 + self.1)
    }
    fn inv(self) -> F2 {
        let n = inv(self.0 * self.0 + self.1 * self.1);
        F2(self.0 * n, -self.1 * n)
    }
}

impl F6 {
    const ONE: F6 = F6(F2::ONE, F2::ZERO, F2::ZERO);
    fn mul(self, b: F6) -> F6 {
        let (a0, a1, a2) = (self.0, self.1, self.2);
        let (b0, b1, b2) = (b.0, b.1, b.2);
        F6(
            a0.mul(b0).add(a1.mul(b2).add(a2.mul(b1)).mul_xi()),
            a0.mul(b1).add(a1.mul(b0)).add(a2.mul(b2).mul_xi()),
            a0.mul(b2).add(a1.mul(b1)).add(a2.mul(b0)),
        )
    }
    fn add(self, b: F6) -> F6 {
        F6(self.0.add(b.0), self.1.add(b.1), self.2.add(b.2))
    }
    fn sub(self, b: F6) -> F6 {
        F6(self.0.sub(b.0), self.1.sub(b.1), self.2.sub(b.2))
    }
    fn neg(self) -> F6 {
        F6(self.0.neg(), self.1.neg(), self.2.neg())
    }
    /// `x v`: `(c0, c1, c2) -> (ξ c2, c0, c1)`.
    fn mul_v(self) -> F6 {
        F6(self.2.mul_xi(), self.0, self.1)
    }
}

impl F12 {
    const ONE: F12 = F12(F6::ONE, F6(F2::ZERO, F2::ZERO, F2::ZERO));
    fn mul(self, b: F12) -> F12 {
        F12(self.0.mul(b.0).add(self.1.mul(b.1).mul_v()), self.0.mul(b.1).add(self.1.mul(b.0)))
    }
    fn conj(self) -> F12 {
        F12(self.0, self.1.neg())
    }
    /// `self^e`, `e` big-endian hex.
    fn pow_hex(self, e: &[&str]) -> F12 {
        let mut acc = F12::ONE;
        let mut started = false;
        for c in e.iter().flat_map(|s| s.chars()) {
            let d = c.to_digit(16).expect("hex exponent");
            for t in (0..4).rev() {
                if started {
                    acc = acc.mul(acc);
                }
                if (d >> t) & 1 == 1 {
                    acc = acc.mul(self);
                    started = true;
                }
            }
        }
        acc
    }
}

/// The canonical little-endian bytes of `x`.
fn le(x: F) -> [u8; 48] {
    let mut out = [0u8; 48];
    x.write_le(&mut out);
    out
}

fn le_bit(x: &[u8], t: usize) -> bool {
    t / 8 < x.len() && (x[t / 8] >> (t % 8)) & 1 == 1
}

/// `p` and `(p - 1) / 2`, little-endian.
fn moduli() -> &'static ([u8; 48], [u8; 48]) {
    static M: OnceLock<([u8; 48], [u8; 48])> = OnceLock::new();
    M.get_or_init(|| {
        // p - 1 = -1 canonically; p = that + 1.
        let pm1 = le(-O);
        let mut p = pm1;
        for b in p.iter_mut() {
            let (v, c) = b.overflowing_add(1);
            *b = v;
            if !c {
                break;
            }
        }
        (p, shr(&pm1, 1))
    })
}

fn shr(x: &[u8; 48], k: u32) -> [u8; 48] {
    let mut out = [0u8; 48];
    for i in 0..48 {
        let hi = if i + 1 < 48 { x[i + 1] } else { 0 };
        out[i] = (x[i] >> k) | ((hi as u16) << (8 - k)) as u8;
    }
    out
}

/// `a < b` for little-endian byte strings of one length.
fn lt(a: &[u8], b: &[u8]) -> bool {
    for i in (0..a.len()).rev() {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
    }
    false
}

/// `Fp.lexLarge`: `(p - 1) / 2 < x`.
fn lex_large(x: F) -> bool {
    lt(&moduli().1, &le(x))
}

fn pow_le(x: F, e: &[u8]) -> F {
    let mut acc = O;
    for &b in e.iter().rev() {
        for t in (0..8).rev() {
            acc = <F as PrimeField>::square(acc);
            if (b >> t) & 1 == 1 {
                acc *= x;
            }
        }
    }
    acc
}

/// A square root in `Fp` (`p ≡ 3 mod 4`), if `a` is a square.
fn sqrt(a: F) -> Option<F> {
    // (p + 1) / 4 = ((p - 1) / 2 + 1) / 2.
    let mut e = moduli().1;
    for b in e.iter_mut() {
        let (v, c) = b.overflowing_add(1);
        *b = v;
        if !c {
            break;
        }
    }
    let s = pow_le(a, &shr(&e, 1));
    (s * s == a).then_some(s)
}

/// A square root in `Fp2`, if `a` is a square: with `n = √(a0² + a1²)`, `x0² = (a0 ± n) / 2`,
/// `x1 = a1 / (2 x0)`; when `a1 = 0`, `√a0` or `√(-a0) u`.
fn sqrt2(a: F2) -> Option<F2> {
    let check = |x: F2| (x.mul(x) == a).then_some(x);
    let half = inv(F::from_u64(2));
    if a.1 == Z {
        return match sqrt(a.0) {
            Some(s) => check(F2(s, Z)),
            None => sqrt(-a.0).and_then(|s| check(F2(Z, s))),
        };
    }
    let n = sqrt(a.0 * a.0 + a.1 * a.1)?;
    let x0 = sqrt((a.0 + n) * half).or_else(|| sqrt((a.0 - n) * half))?;
    check(F2(x0, a.1 * inv(x0 + x0)))
}

/// A big-endian 48-byte coordinate below `p`.
fn fe_be(b: &[u8]) -> Option<F> {
    let mut l = [0u8; 48];
    for (i, &x) in b.iter().rev().enumerate() {
        l[i] = x;
    }
    F::read_le(&l)
}

/// ZCash-compressed `G2` decoding to an affine point (`Dsig.Bls12381.decodeG2`), or `None`.
pub fn decode_g2(sig: &[u8; 96]) -> Option<G2Coords> {
    let (c, i, s) = (sig[0] & 0x80 != 0, sig[0] & 0x40 != 0, sig[0] & 0x20 != 0);
    if !c || i {
        return None;
    }
    let mut hi = [0u8; 48];
    hi.copy_from_slice(&sig[..48]);
    hi[0] &= 0x1f;
    let x = F2(fe_be(&sig[48..])?, fe_be(&hi)?);
    let b2 = F2(F::from_u64(4), F::from_u64(4));
    let y = sqrt2(x.mul(x).mul(x).add(b2))?;
    let large = if y.1 == Z { lex_large(y.0) } else { lex_large(y.1) };
    let y = if large == s { y } else { y.neg() };
    Some([x.0, x.1, y.0, y.1])
}

struct Vec12 {
    a: Vec<F>,
}

impl Vec12 {
    fn put2(&mut self, s: usize, x: F2) {
        self.a[s] = x.0;
        self.a[s + 1] = x.1;
    }
    fn put6(&mut self, s: usize, x: F6) {
        self.put2(s, x.0);
        self.put2(s + 2, x.1);
        self.put2(s + 4, x.2);
    }
    fn put12(&mut self, s: usize, x: F12) {
        self.put6(s, x.0);
        self.put6(s + 6, x.1);
    }
    /// Slope, inverse, point, `u`, `v` (`PairingWitness.putLw`).
    fn put_lw(&mut self, b: usize, w: &Lw) {
        self.put2(b, w.l);
        self.put2(b + 2, w.i);
        self.put2(b + 4, w.x3);
        self.put2(b + 6, w.y3);
        self.put2(b + 8, w.u);
        self.put2(b + 10, w.v);
    }
}

struct Lw {
    l: F2,
    i: F2,
    x3: F2,
    y3: F2,
    u: F2,
    v: F2,
}

fn dbl_val(x: F2, y: F2, xp: F) -> Lw {
    let i = y.add(y).inv();
    let xx = x.mul(x);
    let l = xx.add(xx).add(xx).mul(i);
    let x3 = l.mul(l).sub(x).sub(x);
    Lw { l, i, x3, y3: l.mul(x.sub(x3)).sub(y), u: l.mul(x), v: l.scale(xp) }
}

fn add_val(x1: F2, y1: F2, x2: F2, y2: F2, xp: F) -> Lw {
    let i = x2.sub(x1).inv();
    let l = y2.sub(y1).mul(i);
    let x3 = l.mul(l).sub(x1).sub(x2);
    Lw { l, i, x3, y3: l.mul(x1.sub(x3)).sub(y1), u: l.mul(x1), v: l.scale(xp) }
}

/// `Dsig.Bls12381.lineAt`: `⟨⟨l x_T - y_T, -(l x_P), 0⟩, ⟨0, y_P, 0⟩⟩`.
fn line_at(xt: F2, yt: F2, l: F2, xp: F, yp: F) -> F12 {
    F12(F6(l.mul(xt).sub(yt), l.scale(xp).neg(), F2::ZERO), F6(F2::ZERO, F2(yp, Z), F2::ZERO))
}

/// `|x| = 0xd201000000010000`, its 63 bits below the top, most significant first.
const X_ABS: u64 = 0xd201_0000_0001_0000;
fn bit_at(t: usize) -> bool {
    (X_ABS >> (62 - t)) & 1 == 1
}
fn adds_before(t: usize) -> usize {
    (0..t).filter(|&j| bit_at(j)).count()
}
const MILLER_BASE: usize = 3065;
fn blk(t: usize) -> usize {
    MILLER_BASE + 60 * t + 48 * adds_before(t)
}
fn pb(t: usize) -> usize {
    blk(63) + 30 + 12 * t + 12 * adds_before(t)
}

/// `-g1 = (g1x, -g1y)`.
fn neg_g1() -> (F, F) {
    let x = fe_be(&hex48("17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb")).unwrap();
    let y = fe_be(&hex48("08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1")).unwrap();
    (x, -y)
}

fn hex48(h: &str) -> [u8; 48] {
    core::array::from_fn(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap())
}

/// `r`, the order of `G1` and `G2`, little-endian.
fn r_le() -> [u8; 32] {
    let h = "73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001";
    core::array::from_fn(|i| u8::from_str_radix(&h[62 - 2 * i..64 - 2 * i], 16).unwrap())
}

/// `Sig.hasAdd j`: bit `253 - j` of `r`, except at the last step.
fn has_add(r: &[u8; 32], j: usize) -> bool {
    le_bit(r, 253 - j) && j + 1 < 254
}

/// `Bits.putLt`: the bits of `c - 1 - v` and the carries of `v + (c - 1 - v)` at each 128-bit chunk
/// boundary, for `v < c`, both little-endian.
fn put_lt(a: &mut [F], base: usize, width: usize, v: &[u8; 48], c: &[u8; 48]) {
    // zv = c - 1 - v
    let mut zv = [0u8; 48];
    let mut borrow = 1i32;
    for i in 0..48 {
        let d = c[i] as i32 - v[i] as i32 - borrow;
        borrow = (d < 0) as i32;
        zv[i] = d.rem_euclid(256) as u8;
    }
    for t in 0..width {
        a[base + t] = if le_bit(&zv, t) { O } else { Z };
    }
    let nch = width.div_ceil(128);
    let mut cy = 0u32;
    for j in 0..nch - 1 {
        let mut carry = cy;
        for i in 16 * j..16 * (j + 1) {
            carry = (v[i] as u32 + zv[i] as u32 + carry) >> 8;
        }
        cy = carry;
        a[base + width + j] = F::from_u64(cy as u64);
    }
}

/// **The pairing copy's input vector** (slots `1 .. 12,553`, as [`super::parse_witnesses`] gives
/// them) for the 96-byte signature, `H` and `apk`; `None` when the signature does not decode to
/// an affine point.
pub fn pairing_copy(sig: &[u8; 96], h: &G2Coords, apk: &G1Coords) -> Option<Vec<F>> {
    let s = decode_g2(sig)?;
    let size = pb(63) + SIG_SIZE;
    let mut w = Vec12 { a: vec![Z; size] };
    w.a[0] = O;
    for (t, b) in pairing_public_bits(sig, h, apk).into_iter().enumerate() {
        w.a[1 + t] = if b { O } else { Z };
    }
    let (hx, hy) = (F2(h[0], h[1]), F2(h[2], h[3]));
    let (sx, sy) = (F2(s[0], s[1]), F2(s[2], s[3]));
    let (ax, ay) = (apk[0], apk[1]);
    w.put2(3055, hx);
    w.put2(3057, hy);
    w.a[3059] = ax;
    w.a[3060] = ay;
    w.put2(3061, sx);
    w.put2(3063, sy);
    let (gx, gy) = neg_g1();
    let (mut xa, mut ya, mut xb, mut yb, mut f) = (hx, hy, sx, sy, F12::ONE);
    for t in 0..63 {
        let b = blk(t);
        let da = dbl_val(xa, ya, ax);
        let db = dbl_val(xb, yb, gx);
        let sq = f.mul(f);
        let g = sq.mul(line_at(xa, ya, da.l, ax, ay));
        let fm = g.mul(line_at(xb, yb, db.l, gx, gy));
        w.put_lw(b, &da);
        w.put_lw(b + 12, &db);
        w.put12(b + 24, sq);
        w.put12(b + 36, g);
        w.put12(b + 48, fm);
        if bit_at(t) {
            let aa = add_val(da.x3, da.y3, hx, hy, ax);
            let ab = add_val(db.x3, db.y3, sx, sy, gx);
            let g2 = fm.mul(line_at(da.x3, da.y3, aa.l, ax, ay));
            let f2 = g2.mul(line_at(db.x3, db.y3, ab.l, gx, gy));
            w.put_lw(b + 60, &aa);
            w.put_lw(b + 72, &ab);
            w.put12(b + 84, g2);
            w.put12(b + 96, f2);
            (xa, ya, xb, yb, f) = (aa.x3, aa.y3, ab.x3, ab.y3, f2);
        } else {
            (xa, ya, xb, yb, f) = (da.x3, da.y3, db.x3, db.y3, fm);
        }
    }
    // The residue witness of f = conj(F_63).
    let f = f.conj();
    let c = f.pow_hex(BEZ_S);
    let c1 = f.pow_hex(H1_BEZ_S);
    let z = f.pow_hex(H1_BEZ_T);
    let wv = z.0.mul(z.0).sub(z.1.mul(z.1).mul_v());
    let res = blk(63);
    w.put12(res, c);
    w.put12(res + 12, c1);
    w.put6(res + 24, wv);
    let mut acc = c;
    for t in 0..63 {
        let sq = acc.mul(acc);
        w.put12(pb(t), sq);
        if bit_at(t) {
            acc = sq.mul(c);
            w.put12(pb(t) + 12, acc);
        } else {
            acc = sq;
        }
    }
    sig_fill(&mut w, pb(63), sx, sy);
    w.a.remove(0);
    Some(w.a)
}

/// The signature's private slots (`Sig.size`).
const SIG_SIZE: usize = {
    let r: [u8; 32] = [
        0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0xfe, 0x5b, 0xfe, 0xff, 0x02, 0xa4, 0xbd, 0x53, 0x05, 0xd8, 0xa1,
        0x09, 0x08, 0xd8, 0x39, 0x33, 0x48, 0x7d, 0x9d, 0x29, 0x53, 0xa7, 0xed, 0x73,
    ];
    let mut adds = 0;
    let mut j = 0;
    while j < 254 {
        let t = 253 - j;
        if (r[t / 8] >> (t % 8)) & 1 == 1 && j + 1 < 254 {
            adds += 1;
        }
        j += 1;
    }
    1534 + 8 * 254 + 8 * adds
};

/// `Dsig.Sidecar.Bls.Sig.fill` at base `base`, with `S` at slot 3061 (`sF`).
fn sig_fill(w: &mut Vec12, base: usize, x: F2, y: F2) {
    let (z, wv, m) = if y.1 == Z { (O, Z, y.0) } else { (Z, inv(y.1), y.1) };
    let t = if lex_large(m) { -m } else { m };
    w.put2(base, x.mul(x));
    w.a[base + 2] = z;
    w.a[base + 3] = wv;
    w.a[base + 4] = m;
    w.a[base + 5] = t;
    let tl = le(t);
    for k in 0..380 {
        w.a[base + 6 + k] = if le_bit(&tl, k) { O } else { Z };
    }
    let (p, half) = *moduli();
    put_lt(&mut w.a, base + 386, 381, &le(x.0), &p);
    put_lt(&mut w.a, base + 769, 381, &le(x.1), &p);
    // (p + 1) / 2 = (p - 1) / 2 + 1
    let mut ph = half;
    for b in ph.iter_mut() {
        let (v, c) = b.overflowing_add(1);
        *b = v;
        if !c {
            break;
        }
    }
    put_lt(&mut w.a, base + 1152, 380, &tl, &ph);
    // [r] S, from the top bit of r.
    let r = r_le();
    let (mut xq, mut yq) = (x, y);
    let mut adds = 0;
    for j in 0..254 {
        let b = base + 1534 + 8 * j + 8 * adds;
        let i = yq.add(yq).inv();
        let xx = xq.mul(xq);
        let l = xx.add(xx).add(xx).mul(i);
        let xd = l.mul(l).sub(xq).sub(xq);
        let yd = l.mul(xq.sub(xd)).sub(yq);
        w.put2(b, l);
        w.put2(b + 2, i);
        w.put2(b + 4, xd);
        w.put2(b + 6, yd);
        if has_add(&r, j) {
            let i = x.sub(xd).inv();
            let l = y.sub(yd).mul(i);
            let x3 = l.mul(l).sub(xd).sub(x);
            let y3 = l.mul(xd.sub(x3)).sub(yd);
            w.put2(b + 8, l);
            w.put2(b + 10, i);
            w.put2(b + 12, x3);
            w.put2(b + 14, y3);
            (xq, yq) = (x3, y3);
            adds += 1;
        } else {
            (xq, yq) = (xd, yd);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bls12381::{pairing_public_of_bits, parse_witnesses, PAIRING_PUBLIC_BITS};

    /// The pairing copy is the Lean vector, element for element: the Sepolia aggregate
    /// (`bls_pairing_sepolia.wit`) and, when emitted, the mainnet certificates of slots
    /// 482,658,308 and 482,658,395 (`alpenglow-cert-emit`); signature, `H` and `apk` read back
    /// from the vectors' public bits.
    #[test]
    fn pairing_copy_is_the_lean_vector() {
        assert_eq!(pb(63) + SIG_SIZE, 12_553);
        let check = |bytes: &[u8]| {
            let lean = parse_witnesses(bytes, 12_553).unwrap().remove(0);
            let bits: Vec<bool> = lean[..PAIRING_PUBLIC_BITS].iter().map(|x| *x == O).collect();
            let (sig, h, apk) = pairing_public_of_bits(&bits).unwrap();
            let ours = pairing_copy(&sig, &h, &apk).unwrap();
            assert_eq!(ours.len(), lean.len());
            for (i, (a, b)) in ours.iter().zip(&lean).enumerate() {
                assert_eq!(a, b, "slot {}", i + 1);
            }
        };
        check(include_bytes!("../../circuits/bls_pairing_sepolia.wit"));
        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/circuits");
        for slot in [482_658_308u64, 482_658_395] {
            if let Ok(b) = std::fs::read(format!("{dir}/alpenglow_pairing_{slot}_notarize.wit")) {
                check(&b);
            }
        }
    }
}
