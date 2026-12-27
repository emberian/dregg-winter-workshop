// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whether 32 bytes are a point of the curve of Ed25519, shown by a root and not by an exponentiation.
//!
//! With `t = (y² - 1)(d y² + 1)`, a digest that is a point has a root of `t`, and one that is none a root of `2 t`, since 2 is no square (Lean
//! `Ed25519Square.shows_sound`).

/// A number below 2^256, the least word first.
type N = [u64; 4];

/// `2^255 - 19`.
const P: N = [u64::MAX - 18, u64::MAX, u64::MAX, u64::MAX >> 1];
/// `-121665 / 121666`.
const D: N = [0x75eb_4dca_1359_78a3, 0x0070_0a4d_4141_d8ab, 0x8cc7_4079_7779_e898, 0x5203_6cee_2b6f_fe73];

fn sub(a: &N, b: &N) -> (N, bool) {
    let mut borrow = false;
    let r = core::array::from_fn(|i| {
        let (x, c) = a[i].overflowing_sub(b[i]);
        let (x, e) = x.overflowing_sub(borrow as u64);
        borrow = c || e;
        x
    });
    (r, borrow)
}

/// The least number that is `a` modulo `P`.
fn least(mut a: N) -> N {
    // `a` is less than three of `P`.
    while let (r, false) = sub(&a, &P) {
        a = r;
    }
    a
}

/// `a b + c` modulo `P`.
fn mul_add(a: &N, b: &N, c: u64) -> N {
    let mut w = [0u64; 8];
    for i in 0..4 {
        let mut carry = 0u128;
        for j in 0..4 {
            carry += w[i + j] as u128 + a[i] as u128 * b[j] as u128;
            w[i + j] = carry as u64;
            carry >>= 64;
        }
        w[i + 4] = carry as u64;
    }
    // 2^256 is 38. What is over the first four words is below 2^64 after one round, and nothing after three.
    let (mut r, mut high): (N, N) = (core::array::from_fn(|i| w[i]), core::array::from_fn(|i| w[4 + i]));
    let mut more = c as u128;
    for _ in 0..3 {
        for i in 0..4 {
            more += r[i] as u128 + 38 * high[i] as u128;
            r[i] = more as u64;
            more >>= 64;
        }
        (high, more) = ([more as u64, 0, 0, 0], 0);
        if high[0] == 0 {
            break;
        }
    }
    least(r)
}

/// `(y² - 1)(d y² + 1)`, which is a square when there is a point with this `y` (Lean `side`).
fn side(mut y: N) -> N {
    y[3] &= u64::MAX >> 1;
    let y2 = mul_add(&y, &y, 0);
    let less = if y2 == [0; 4] { sub(&P, &[1, 0, 0, 0]).0 } else { sub(&y2, &[1, 0, 0, 0]).0 };
    mul_add(&less, &mul_add(&D, &y2, 1), 0)
}

fn twice(t: &N) -> N {
    mul_add(t, &[2, 0, 0, 0], 0)
}

/// `a` to the power `2^k - m`, the exponents that the roots need.
fn pow(a: &N, k: u32, m: u64) -> N {
    let e = sub(&core::array::from_fn(|i| if i as u32 == k / 64 { 1 << (k % 64) } else { 0 }), &[m, 0, 0, 0]).0;
    (0..256).rev().fold([1, 0, 0, 0], |r, i| {
        let r = mul_add(&r, &r, 0);
        if e[i / 64] >> (i % 64) & 1 == 1 { mul_add(&r, a, 0) } else { r }
    })
}

/// A root of `a`, if it has one: `a^((P + 3) / 8)`, or that by a root of -1.
fn root(a: &N) -> Option<N> {
    let r = pow(a, 252, 2);
    let i = pow(&[2, 0, 0, 0], 253, 5);
    [r, mul_add(&r, &i, 0)].into_iter().find(|r| mul_add(r, r, 0) == *a)
}

/// What shows whether the digest `h` is a point, `on` saying which.
pub fn shown_by(h: &N, on: bool) -> Option<N> {
    let t = side(*h);
    root(&if on { t } else { twice(&t) })
}

/// Whether `h` is a point, as `r` shows (Lean `shows`); `None` when it shows nothing.
pub fn shows(h: &N, r: &N) -> Option<bool> {
    let t = side(*h);
    let s = mul_add(r, r, 0);
    if s == t {
        Some(true)
    } else if s == twice(&t) {
        Some(false)
    } else {
        None
    }
}
