//! Integer-only witness predicates for the portable 5120-wide RMSNorm.
//! Floating point is used by the fixture oracle and negative controls.
//! rustc --edition=2021 -O -C overflow-checks=yes rms_bracket.rs
//! ./rms_bracket rms.bin > rows.csv
use std::{
    cmp::Ordering,
    fs::File,
    io::{BufReader, Read},
};
const WIDTH: usize = 5120;
const TOP: u128 = 1 << 52;

// Nonnegative m * 2^e. Binary64 nonzero results here are normal by the
// finite binary32 input domain and epsilon bounds. Final f32 can be subnormal.
#[derive(Clone, Copy, Debug)]
struct Dy {
    m: u128,
    e: i32,
}
const ONE: Dy = Dy { m: 1, e: 0 };
fn round_shift(m: u128, k: i32) -> u128 {
    if k <= 0 {
        return m << (-k);
    }
    if k >= 128 {
        return 0;
    } // callers have strictly fewer than 128 significant bits
    let high = m >> k;
    let low = m - (high << k);
    let half = 1u128 << (k - 1);
    high + u128::from(low > half || (low == half && high & 1 == 1))
}
impl Dy {
    fn abs32(bits: u32) -> Self {
        let exp = ((bits >> 23) & 255) as i32;
        assert_ne!(exp, 255);
        let m = u128::from(bits & 0x7fffff) + if exp == 0 { 0 } else { 1 << 23 };
        Self {
            m,
            e: exp.max(1) - 127 - 23,
        }
    }
    fn pos64(bits: u64) -> Option<Self> {
        if !(1 << 52..0x7ff0000000000000).contains(&bits) {
            return None;
        }
        Some(Self {
            m: TOP + u128::from(bits & ((1 << 52) - 1)),
            e: ((bits >> 52) as i32) - 1023 - 52,
        })
    }
    fn bits64(self) -> u64 {
        if self.m == 0 {
            return 0;
        }
        assert!((TOP..TOP * 2).contains(&self.m) && (-1074..=971).contains(&self.e));
        ((self.e + 1075) as u64) << 52 | (self.m - TOP) as u64
    }
    fn product(self, b: Self) -> Self {
        Self {
            m: self.m * b.m,
            e: self.e + b.e,
        }
    }
    fn rn64(self) -> Self {
        if self.m == 0 {
            return self;
        }
        let k = self.m.ilog2() as i32 - 52;
        let m = round_shift(self.m, k);
        if m == TOP * 2 {
            Self {
                m: TOP,
                e: self.e + k + 1,
            }
        } else {
            Self { m, e: self.e + k }
        }
    }
    fn bits32(self) -> u32 {
        if self.m == 0 {
            return 0;
        }
        assert!((TOP..TOP * 2).contains(&self.m));
        let k = 29.max(-149 - self.e);
        let m = round_shift(self.m, k);
        if m < 1 << 23 {
            return m as u32;
        }
        let exp = self.e + k + 150;
        if exp >= 255 {
            return 255 << 23;
        }
        (((exp - 1) as u32) << 23) + m as u32
    }
    fn plus64(self, b: Self) -> Self {
        if self.m == 0 {
            return b;
        }
        if b.m == 0 {
            return self;
        }
        let (l, r) = if self.e >= b.e { (self, b) } else { (b, self) };
        let gap = l.e - r.e;
        if gap > 53 {
            return l;
        }
        Self {
            m: (l.m << gap) + r.m,
            e: r.e,
        }
        .rn64()
    }
    fn mean(self) -> Self {
        if self.m == 0 {
            return self;
        }
        let d = WIDTH as u128;
        let k = if (self.m << 12) >= d * TOP { 12 } else { 13 };
        let n = self.m << k;
        let (q, r) = (n / d, n % d);
        Self {
            m: q + u128::from(2 * r > d || (2 * r == d && q & 1 == 1)),
            e: self.e - k,
        }
        .rn64()
    }
    fn compare(self, b: Self) -> Ordering {
        let ln = self.m.ilog2() as i32;
        let rn = b.m.ilog2() as i32;
        (ln + self.e)
            .cmp(&(rn + b.e))
            .then_with(|| (self.m << (127 - ln)).cmp(&(b.m << (127 - rn))))
    }
    fn bounds(self) -> (Self, Self) {
        // The predecessor of a power of two has half the spacing.
        let lo = if self.m == TOP {
            Self {
                m: self.m * 4 - 1,
                e: self.e - 2,
            }
        } else {
            Self {
                m: self.m * 2 - 1,
                e: self.e - 1,
            }
        };
        (
            lo,
            Self {
                m: self.m * 2 + 1,
                e: self.e - 1,
            },
        )
    }
    fn encloses(self, target: Self, map: impl Fn(Self) -> Self) -> bool {
        let (l, r) = self.bounds();
        let (left, right) = (map(l).compare(target), map(r).compare(target));
        (left.is_lt() || (left.is_eq() && self.m & 1 == 0))
            && (right.is_gt() || (right.is_eq() && self.m & 1 == 0))
    }
}
fn argument(x: &[f32], eps: u64) -> Dy {
    assert_eq!(x.len(), WIDTH);
    let eps = Dy::pos64(eps).unwrap();
    assert!((-201..=75).contains(&eps.e)); // positive binary32 exponent range
    let mut sum = Dy { m: 0, e: 0 };
    for v in x {
        let a = Dy::abs32(v.to_bits());
        sum = sum.plus64(a.product(a).rn64());
    }
    sum.mean().plus64(eps)
}
fn element(v: u32, b: Dy, g: u32) -> u32 {
    let mag = Dy::abs32(v).product(b).rn64().product(Dy::abs32(g)).rn64();
    ((v ^ g) & (1 << 31)) | mag.bits32()
}
fn two(a: Dy, s: u64, b: u64) -> bool {
    let (Some(s), Some(b)) = (Dy::pos64(s), Dy::pos64(b)) else {
        return false;
    };
    // Restrict to a conservative range for these finite f32 activations.
    if !(-210..=104).contains(&s.e) || !(-210..=104).contains(&b.e) {
        return false;
    }
    s.encloses(a, |v| v.product(v)) && b.encloses(ONE, |v| v.product(s))
}
fn one(a: Dy, bits: u64) -> (bool, u128) {
    let Some(b) = Dy::pos64(bits) else {
        return (false, 0);
    };
    let (lo, hi) = b.bounds();
    let e = (a.e + 52).div_euclid(2) - 52;
    let (j, k) = (-e - hi.e, -e - lo.e);
    if !(0..=127).contains(&j) || !(0..=127).contains(&k) {
        return (false, 0);
    }
    let lower = (1u128 << j).div_ceil(hi.m).max(TOP);
    let upper = ((1u128 << k) / lo.m).min(TOP * 2);
    if lower > upper {
        return (false, 0);
    }
    assert!(upper - lower <= 2);
    let ok = (lower..=upper).any(|m| two(a, Dy { m, e }.rn64().bits64(), bits));
    (ok, 1 + upper - lower)
}
fn read<const M: usize>(r: &mut impl Read) -> [u8; M] {
    let mut b = [0; M];
    r.read_exact(&mut b).unwrap();
    b
}
fn main() {
    let mut f = BufReader::new(File::open(std::env::args().nth(1).unwrap()).unwrap());
    println!("site,row,eps,sum,arg,root,inv,candidates,reverse_sum,reverse_inv,eps_decimal_inv,fp32_inv,reverse_words,fp32_words,ulp_plus_words");
    for i in 0..129 {
        assert_eq!(u32::from_le_bytes(read(&mut f)), i);
        let eps = f64::from_le_bytes(read(&mut f));
        let mut values = |n| {
            (0..n)
                .map(|_| f32::from_le_bytes(read(&mut f)))
                .collect::<Vec<_>>()
        };
        let weights = values(WIDTH);
        let x = values(WIDTH * 9);
        let y = values(WIDTH * 9);
        for (row, (x, y)) in x.chunks_exact(WIDTH).zip(y.chunks_exact(WIDTH)).enumerate() {
            let sum = x.iter().map(|&v| (v as f64).powi(2)).sum::<f64>();
            let mean = sum / WIDTH as f64;
            let a = argument(x, eps.to_bits());
            assert_eq!(a.bits64(), (mean + eps).to_bits());
            let s = (mean + eps).sqrt();
            let inv = 1. / s;
            let (sb, b) = (s.to_bits(), inv.to_bits());
            let (ok, n) = one(a, b);
            assert!(ok && two(a, sb, b));
            for v in [
                b - 1,
                b + 1,
                0,
                1,
                1 << 63,
                0x7ff0000000000000,
                0x7ff8000000000000,
            ] {
                assert!(!one(a, v).0 && !two(a, sb, v));
            }
            assert!(!two(a, sb - 1, b) && !two(a, sb + 1, b));
            let rev = x.iter().rev().map(|&v| (v as f64).powi(2)).sum::<f64>();
            let rev_inv = 1. / (rev / WIDTH as f64 + eps).sqrt();
            let dec_inv = 1. / (mean + 1e-6).sqrt();
            let low = (1f32
                / (x.iter().map(|&v| v * v).sum::<f32>() / WIDTH as f32 + eps as f32).sqrt())
                as f64;
            let scale = Dy::pos64(b).unwrap();
            let mut changes = [0; 3];
            for ((&x, &g), &out) in x.iter().zip(&weights).zip(y) {
                let actual = element(x.to_bits(), scale, g.to_bits());
                assert_eq!(actual, out.to_bits());
                for (j, t) in [rev_inv, low, f64::from_bits(b + 1)].iter().enumerate() {
                    changes[j] +=
                        usize::from(((x as f64 * t * g as f64) as f32).to_bits() != actual);
                }
            }
            println!(
                "{i},{row},{},{},{},{sb},{b},{n},{},{},{},{},{},{},{}",
                eps.to_bits(),
                sum.to_bits(),
                a.bits64(),
                rev.to_bits(),
                rev_inv.to_bits(),
                dec_inv.to_bits(),
                low.to_bits(),
                changes[0],
                changes[1],
                changes[2]
            );
        }
    }
    assert_eq!(f.read(&mut [0]).unwrap(), 0);
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn powers_edges_and_random() {
        let mut seed = 0xa7d6_4379_0913_1467u64;
        let mut draw = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            seed
        };
        for exp in -149i32..=257 {
            let base = ((exp + 1023) as u64) << 52;
            for j in 0..256 {
                let bits = base
                    + match j {
                        0 => 0,
                        1 => 1,
                        2 => (1 << 52) - 1,
                        _ => draw() & ((1 << 52) - 1),
                    };
                let arg = Dy::pos64(bits).unwrap();
                let s = f64::from_bits(bits).sqrt();
                let b = (1. / s).to_bits();
                assert!(one(arg, b).0 && two(arg, s.to_bits(), b));
                assert!(!one(arg, b + 1).0 && !one(arg, b - 1).0);
                let x = draw() as u32;
                let g = draw() as u32;
                if f32::from_bits(x).is_finite() && f32::from_bits(g).is_finite() {
                    let want = ((f32::from_bits(x) as f64 * (1. / s) * f32::from_bits(g) as f64)
                        as f32)
                        .to_bits();
                    assert_eq!(element(x, Dy::pos64(b).unwrap(), g), want);
                }
            }
        }
        let mut x = vec![0.; WIDTH];
        let eps = 1e-6f32 as f64;
        for _ in 0..64 {
            for v in &mut x {
                let f = f32::from_bits(draw() as u32);
                *v = if f.is_finite() { f } else { 0. };
            }
            let sum = x.iter().map(|&a| (a as f64).powi(2)).sum::<f64>();
            assert_eq!(
                argument(&x, eps.to_bits()).bits64(),
                (sum / WIDTH as f64 + eps).to_bits()
            );
        }
    }
    #[test]
    fn reversal_can_survive_f32_cast() {
        let mut x = vec![2f32.powi(-27); WIDTH];
        x[0] = 1.;
        let eps = 1e-6f32 as f64;
        let forward = argument(&x, eps.to_bits());
        x.reverse();
        let reverse = argument(&x, eps.to_bits());
        let b = (1. / f64::from_bits(forward.bits64()).sqrt()).to_bits();
        let c = (1. / f64::from_bits(reverse.bits64()).sqrt()).to_bits();
        for bits in 0x3f800000..0x40000000 {
            let a = element(1f32.to_bits(), Dy::pos64(b).unwrap(), bits);
            let z = element(1f32.to_bits(), Dy::pos64(c).unwrap(), bits);
            if a != z {
                println!("reversal_gain_bits={bits:#010x} ordered_output={a:#010x} reversed_output={z:#010x}");
                return;
            }
        }
        panic!("expected crossed f32 midpoint");
    }
}
