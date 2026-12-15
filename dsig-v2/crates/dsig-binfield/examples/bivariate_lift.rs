//! Arithmetic experiment only. See docs/notes/bivariate-lift.md.
use dsig_binfield::{BinExt, GF2_64, ext::dot_gf64};
use dsig_field::{Fp, rng::SplitMix64};
use std::{array::from_fn, hint::black_box, time::Instant};

const M: usize = 16;
const N: usize = 576;
const MX: [usize; 5] = [0, 1, 3, 4, 64];
const MY: [usize; 3] = [0, 2, 5];
const MAX_Z: i32 = 3072 * 5 * (M * N) as i32;
const BIAS: i32 = 4;
const LIMIT: i32 = 1 << 27;
const _: () =
    assert!(MAX_Z / 2 + BIAS < LIMIT && MAX_Z as u64 + 2 * LIMIT as u64 + 16 < dsig_field::fp::P);

struct Input {
    lambda: [BinExt; M],
    f: [[GF2_64; N]; M],
    w: [BinExt; N],
}

type Poly<const X: usize, const Y: usize> = [[i32; X]; Y];
#[derive(Clone)]
struct Witness {
    qx: Poly<126, 9>,
    qy: Poly<64, 4>,
    biased: Poly<190, 9>,
}

fn bits(word: GF2_64) -> [i32; 64] {
    from_fn(|i| ((word.0 >> i) & 1) as i32)
}

// Multiply by a binary word over the integers and accumulate. Data dependent.
fn mac(dst: &mut [i32], a: &[i32], GF2_64(mut word): GF2_64) {
    while word != 0 {
        let k = word.trailing_zeros() as usize;
        for (d, v) in dst[k..k + a.len()].iter_mut().zip(a) {
            *d += v;
        }
        word &= word - 1;
    }
}

impl Input {
    fn random(seed: u64) -> Self {
        let mut rng = SplitMix64::new(seed);
        let mut word = || GF2_64(rng.next_u64());
        Self {
            lambda: from_fn(|_| BinExt(from_fn(|_| word()))),
            f: from_fn(|_| from_fn(|_| word())),
            w: from_fn(|_| BinExt(from_fn(|_| word()))),
        }
    }

    fn native(&self) -> BinExt {
        self.lambda
            .iter()
            .zip(&self.f)
            .map(|(&l, row)| l * dot_gf64(&self.w, row))
            .sum()
    }

    fn lift(&self) -> (BinExt, Witness) {
        let mut z = [[0; 190]; 9];
        for (l, row) in self.lambda.iter().zip(&self.f) {
            let mut fw = [[0; 127]; 5];
            for (&f, w) in row.iter().zip(&self.w) {
                let a = bits(f);
                for (out, &b) in fw.iter_mut().zip(&w.0) {
                    mac(out, &a, b);
                }
            }
            for (j, a) in fw.iter().enumerate() {
                for (i, &b) in l.0.iter().enumerate() {
                    mac(&mut z[i + j], a, b);
                }
            }
        }
        // At each pivot subtract the *binary* quotient times the positive
        // integer lift of the modulus. Keep the even residual at the pivot.
        let mut qx = [[0; 126]; 9];
        for (row, q) in z.iter_mut().zip(&mut qx) {
            for x in (0..126).rev() {
                q[x] = row[x + 64] & 1;
                for i in MX {
                    row[x + i] -= q[x];
                }
            }
        }
        let mut qy = [[0; 64]; 4];
        for y in (0..4).rev() {
            for x in 0..64 {
                qy[y][x] = z[y + 5][x] & 1;
                for j in MY {
                    z[y + j][x] -= qy[y][x];
                }
            }
        }
        let sigma = BinExt(from_fn(|y| {
            let mut word = 0;
            for x in 0..64 {
                let bit = z[y][x] & 1;
                z[y][x] -= bit;
                word |= (bit as u64) << x;
            }
            GF2_64(word)
        }));
        let biased = z.map(|row| {
            row.map(|v| {
                assert_eq!(v & 1, 0);
                assert!((-2 * BIAS..=MAX_Z).contains(&v));
                v / 2 + BIAS
            })
        });
        (sigma, Witness { qx, qy, biased })
    }

    fn check(&self, sigma: BinExt, t: &Witness, x: Fp, y: Fp) -> bool {
        if !t
            .qx
            .iter()
            .flatten()
            .chain(t.qy.iter().flatten())
            .all(|v| (0..2).contains(v))
            || !t.biased.iter().flatten().all(|v| (0..LIMIT).contains(v))
        {
            return false;
        }
        let xp = powers::<190>(x);
        let yp = powers::<9>(y);
        let word =
            |GF2_64(v): GF2_64| -> Fp { (0..64).map(|i| xp[i] * Fp::new((v >> i) & 1)).sum() };
        let ext = |v: BinExt| -> Fp { v.0.iter().zip(yp).map(|(&a, b)| word(a) * b).sum() };
        let w = self.w.map(ext);
        let lhs: Fp = self
            .lambda
            .iter()
            .zip(&self.f)
            .map(|(&a, row)| ext(a) * row.iter().zip(&w).map(|(&b, &c)| word(b) * c).sum::<Fp>())
            .sum();
        let mx: Fp = MX.map(|i| xp[i]).into_iter().sum();
        let my: Fp = MY.map(|j| yp[j]).into_iter().sum();
        lhs == ext(sigma)
            + mx * eval(&t.qx, x, y, 0)
            + my * eval(&t.qy, x, y, 0)
            + Fp::TWO * eval(&t.biased, x, y, BIAS)
    }
}

fn powers<const N: usize>(x: Fp) -> [Fp; N] {
    let mut p = Fp::ONE;
    from_fn(|_| {
        let v = p;
        p *= x;
        v
    })
}

fn eval<const X: usize, const Y: usize>(a: &Poly<X, Y>, x: Fp, y: Fp, bias: i32) -> Fp {
    a.iter().rev().fold(Fp::ZERO, |s, row| {
        s * y
            + row
                .iter()
                .rev()
                .fold(Fp::ZERO, |t, &v| t * x + Fp::from_i64((v - bias) as i64))
    })
}

fn main() {
    let a = Input::random(42);
    let (sigma, t) = a.lift();
    assert_eq!(sigma, a.native());
    let mut rng = SplitMix64::new(43);
    let (x, y) = (rng.fp(), rng.fp());
    assert!(a.check(sigma, &t, x, y));
    let time = |f: &mut dyn FnMut()| {
        let start = Instant::now();
        for _ in 0..100 {
            f();
        }
        start.elapsed() / 100
    };
    println!(
        "native {:?}, lift {:?}, prime check {:?}",
        time(&mut || {
            black_box(black_box(&a).native());
        }),
        time(&mut || {
            black_box(black_box(&a).lift());
        }),
        time(&mut || {
            assert!(black_box(&a).check(sigma, black_box(&t), x, y));
        })
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extremes_and_random() {
        let mut rng = SplitMix64::new(9);
        for word in [Some(0), Some(u64::MAX), Some(1 << 63), None] {
            let mut a = Input::random(1);
            if let Some(v) = word {
                a.lambda.fill(BinExt([GF2_64(v); 5]));
                a.f.fill([GF2_64(v); N]);
                a.w.fill(BinExt([GF2_64(v); 5]));
            }
            let (sigma, t) = a.lift();
            assert_eq!(sigma, a.native());
            if word == Some(u64::MAX) {
                assert_eq!(t.biased[4][94], MAX_Z / 2 + BIAS);
            }
            for _ in 0..4 {
                assert!(a.check(sigma, &t, rng.fp(), rng.fp()));
            }
        }
    }

    #[test]
    fn corruptions() {
        let mut a = Input::random(42);
        let (sigma, t) = a.lift();
        let check = |s, t: &Witness| a.check(s, t, Fp::new(17), Fp::new(23));
        assert!(check(sigma, &t));
        let mut bad = sigma;
        bad.0[4].0 ^= 1 << 63;
        assert!(!check(bad, &t));
        let mut u = t.clone();
        u.qx[8][125] ^= 1;
        assert!(!check(sigma, &u));
        let mut u = t.clone();
        u.qy[3][63] ^= 1;
        assert!(!check(sigma, &u));
        let mut u = t.clone();
        u.biased[8][189] ^= 1;
        assert!(!check(sigma, &u));
        // Even a point where the changed monomials vanish must reject bad ranges.
        for v in [-1, LIMIT] {
            let mut u = t.clone();
            u.biased[8][189] = v;
            assert!(!a.check(sigma, &u, Fp::ZERO, Fp::ZERO));
            let mut u = t.clone();
            u.qx[8][125] = v;
            assert!(!a.check(sigma, &u, Fp::ZERO, Fp::ZERO));
        }
        a.f[0][0].0 ^= 1;
        assert!(!a.check(sigma, &t, Fp::new(17), Fp::new(23)));
    }
}
