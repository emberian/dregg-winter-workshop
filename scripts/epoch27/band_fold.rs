//! Direct-oracle, transparent arithmetic test for the band relation.
//! Compile via band_head.rs. No transcript or private scores are exported.
//! In a hiding implementation every witness-dependent message here needs masking.
use super::{K, V};
use dsig_field::{fp::P, Fp};
use std::ops::Add;

const DEPTH: usize = 18;
const SIZE: usize = 1 << DEPTH;
const LIMBS: usize = 5;
const TABLE: usize = 4096;
// Base runs are diagnostics. The default draws each challenge uniformly
// in the degree-five extension, including the lookup denominator.
#[cfg(not(base_only))]
use dsig_field::Ext5 as F;
#[cfg(base_only)]
use dsig_field::Fp as F;
const ZERO: F = F::ZERO;
const ONE: F = F::ONE;
#[cfg(base_only)]
const DEGREE: usize = 1;
#[cfg(not(base_only))]
const DEGREE: usize = 5;

fn limbs(x: F) -> [Fp; DEGREE] {
    #[cfg(base_only)]
    {
        [x]
    }
    #[cfg(not(base_only))]
    {
        x.0
    }
}
fn element(x: [Fp; DEGREE]) -> F {
    #[cfg(base_only)]
    {
        x[0]
    }
    #[cfg(not(base_only))]
    {
        dsig_field::Ext5(x)
    }
}
fn embed(x: Fp) -> F {
    #[cfg(base_only)]
    {
        x
    }
    #[cfg(not(base_only))]
    {
        F::from_base(x)
    }
}
fn base(x: u64) -> F {
    embed(Fp::new(x))
}
fn scalar(x: F) -> Option<u64> {
    let cs = limbs(x);
    cs[1..]
        .iter()
        .all(|v| *v == Fp::ZERO)
        .then_some(cs[0].value())
}
fn coin(src: &mut impl std::io::Read) -> F {
    element(std::array::from_fn(|_| loop {
        let w = u64::from_le_bytes(super::read(src)) & ((1 << 61) - 1);
        if let Some(a) = Fp::from_canonical(w) {
            break a;
        }
    }))
}
fn signed(x: i64) -> F {
    embed(Fp::from_i64(x))
}
type Point = [F; DEPTH];
fn eq(r: &Point, index: usize) -> F {
    r.iter().enumerate().fold(ONE, |v, (i, &a)| {
        v * if index >> i & 1 != 0 { a } else { ONE - a }
    })
}
fn equality(r: &Point, q: &Point) -> F {
    r.iter()
        .zip(q)
        .fold(ONE, |v, (&a, &b)| v * (a * b + (ONE - a) * (ONE - b)))
}
// Unsigned comparison, bit 0 first. Works also at an empty prefix.
fn prefix(r: &Point, limit: usize) -> F {
    assert!(limit < SIZE);
    let mut lt = ZERO;
    for (i, &a) in r.iter().enumerate() {
        lt = if limit >> i & 1 == 1 {
            ONE - a * (ONE - lt)
        } else {
            lt * (ONE - a)
        };
    }
    lt
}
fn basis(r: &Point) -> Vec<F> {
    let mut out = vec![ONE; SIZE];
    for (i, &a) in r.iter().enumerate() {
        let stride = 1 << i;
        for j in 0..stride {
            let hi = out[j] * a;
            out[j + stride] = hi;
            out[j] = out[j] - hi;
        }
    }
    out
}
struct Mix {
    pole: F,
    inverse: [F; LIMBS],
    gap: F,
    candidate: F,
    rho: Point,
    id: usize,
    low: F,
    high: F,
}
impl Mix {
    fn weights(&self, w: F, at_sentinel: F, at_candidate: F) -> [F; 2] {
        [
            w,
            self.gap * (w - eq(&self.rho, V) * at_sentinel)
                + self.candidate * (at_sentinel + at_candidate),
        ]
    }
    fn target(&self, hist: &[u64], inv: &[F]) -> F {
        let sum = hist
            .iter()
            .zip(inv)
            .fold(ZERO, |z, (&n, &v)| z + base(n) * v);
        let upper = self.high * prefix(&self.rho, V)
            + (self.low - ONE - self.high) * prefix(&self.rho, self.id);
        sum + self.gap * upper + self.candidate * (self.high - self.low)
    }
}
#[derive(Default, Clone, Copy)]
struct Row {
    limbs: [F; LIMBS],
    inv: [F; LIMBS],
    score: F,
    weights: [F; 2],
}
impl Row {
    fn lerp(self, rhs: Self, t: F) -> Self {
        let mix = |a: F, b: F| a + t * (b - a);
        Self {
            limbs: std::array::from_fn(|i| mix(self.limbs[i], rhs.limbs[i])),
            inv: std::array::from_fn(|i| mix(self.inv[i], rhs.inv[i])),
            score: mix(self.score, rhs.score),
            weights: std::array::from_fn(|i| mix(self.weights[i], rhs.weights[i])),
        }
    }
    fn eval(self, m: &Mix) -> F {
        let mut inv_sum = ZERO;
        let mut checks = m.gap * self.score;
        let mut d = ZERO;
        for i in (0..LIMBS).rev() {
            inv_sum = inv_sum + self.inv[i];
            checks = checks + m.inverse[i] * ((m.pole - self.limbs[i]) * self.inv[i] - ONE);
            d = d * base(TABLE as u64) + self.limbs[i];
        }
        inv_sum + self.weights[0] * checks + self.weights[1] * d
    }
}

fn cubic([a, b, c, d]: [F; 4], t: F) -> F {
    let dd = c - b - b + a;
    let ddd = d - c - c + b - dd;
    let pair = t * (t - ONE) * base(P.div_ceil(2));
    a + t * (b - a) + pair * dd + pair * (t - base(2)) * base(3).inverse() * ddd
}

// All batch statements share a verifier point fixed independently of the
// witnesses. The direct oracle receives one common weighted sum of W's rows.
// Expose each coordinate only after fixing all corresponding round messages
// in a real lockstep protocol. This local oracle experiment has no interaction.
pub(super) struct Fold {
    r: Point,
    image: Vec<F>,
}
impl Fold {
    pub(super) fn new(cols: &[i8], scales: &[f32], rng: &mut impl std::io::Read) -> Self {
        let r = std::array::from_fn(|_| coin(rng));
        let weight = basis(&r);
        assert_eq!(cols.len(), V * K);
        // Accumulate each coordinate of the extension point in base
        // arithmetic. V*127*2^31 < 2^56 fits a signed accumulator.
        let mut high = vec![[0i64; K]; DEGREE];
        let mut low = vec![[0i64; K]; DEGREE];
        for (j, col) in cols.chunks_exact(K).enumerate() {
            let step = base((scales[j] as f64 * super::Q as f64) as u64);
            for (d, v) in limbs(weight[j] * step).iter().enumerate() {
                let a = (v.value() >> 31) as i64;
                let b = (v.value() & 0x7fffffff) as i64;
                for ((h, l), &x) in high[d].iter_mut().zip(&mut low[d]).zip(col) {
                    *h += a * x as i64;
                    *l += b * x as i64;
                }
            }
        }
        let image = (0..K)
            .map(|j| {
                element(std::array::from_fn(|d| {
                    Fp::from_i64(high[d][j]) * Fp::new(1 << 31) + Fp::from_i64(low[d][j])
                }))
            })
            .collect();
        eprintln!("field_modulus={P} degree={DEGREE}");
        Self { r, image }
    }

    pub(super) fn check(
        &self,
        q: &super::Query,
        raw: &[i64],
        low: i64,
        high: i64,
        rng: &mut impl std::io::Read,
    ) {
        assert!(self.test(q, raw, low, high, Case::Honest, rng));
    }

    pub(super) fn controls(
        &self,
        q: &super::Query,
        raw: &[i64],
        low: i64,
        high: i64,
        runner: usize,
        rng: &mut impl std::io::Read,
    ) {
        // A true rounding band placed strictly above all realized scores
        // satisfies every upper inequality for the wrong winner as well.
        let ceiling = super::M;
        let floor = q.bound(q.score(ceiling), false);
        assert!(raw.iter().all(|&v| v < floor));
        assert!(self.test(q, raw, floor, ceiling, Case::Unlinked(runner), rng));
        assert!(!self.test(q, raw, floor, ceiling, Case::FalseClaim(runner), rng));
        assert!(!self.test(q, raw, low, high, Case::IllegalDigit, rng));
    }

    fn test(
        &self,
        q: &super::Query,
        raw: &[i64],
        low: i64,
        high: i64,
        case: Case,
        rng: &mut impl std::io::Read,
    ) -> bool {
        let id = match case {
            Case::FalseClaim(id) | Case::Unlinked(id) => id,
            _ => q.id,
        };
        let mut data = vec![Row::default(); SIZE];
        let mut hist = vec![0; TABLE];
        for (j, row) in data.iter_mut().enumerate() {
            let d = if j < V {
                row.score = signed(raw[j]);
                (if j < id { low - 1 } else { high }) - raw[j]
            } else if j == V {
                (raw[id] - low).max(0)
            } else {
                0
            };
            assert!((0..1i64 << 60).contains(&d));
            for (i, limb) in row.limbs.iter_mut().enumerate() {
                let digit = ((d >> (12 * i)) & 4095) as usize;
                *limb = base(digit as u64);
                hist[digit] += 1;
            }
        }
        assert_eq!(hist.iter().sum::<u64>(), (SIZE * LIMBS) as u64);
        if let Case::IllegalDigit = case {
            // Keep the radix reconstruction fixed but use a digit outside
            // the table. Leave the histogram equal to the honest one.
            let row = data.iter_mut().find(|x| x.limbs[1] != ZERO).unwrap();
            row.limbs[0] = row.limbs[0] + base(TABLE as u64);
            row.limbs[1] = row.limbs[1] - ONE;
        }
        let mut pole = coin(rng);
        while scalar(pole).is_some_and(|v| v < TABLE as u64)
            || (matches!(case, Case::IllegalDigit)
                && scalar(pole).is_some_and(|v| v < 2 * TABLE as u64))
        {
            pole = coin(rng);
        }
        let inv: Vec<_> = (0..TABLE)
            .map(|i| (pole - base(i as u64)).inverse())
            .collect();
        // The digit tables and histogram would bind before pole. The
        // inverse tables would bind before the remaining mixing coins.
        for row in &mut data {
            row.inv = row.limbs.map(|v| {
                inv.get(scalar(v).unwrap() as usize)
                    .copied()
                    .unwrap_or_else(|| (pole - v).inverse())
            });
        }
        let m = Mix {
            pole,
            inverse: std::array::from_fn(|_| coin(rng)),
            gap: coin(rng),
            candidate: if let Case::Unlinked(_) = case {
                ZERO
            } else {
                coin(rng)
            },
            rho: std::array::from_fn(|_| coin(rng)),
            id,
            low: signed(low),
            high: signed(high),
        };
        let rho = basis(&m.rho);
        for k in [0, 1, q.id, V, SIZE - 1] {
            assert_eq!(
                prefix(&m.rho, k),
                rho[..k].iter().copied().fold(ZERO, F::add)
            );
        }
        let sentinel = m.gap * eq(&m.rho, V);
        for (i, row) in data.iter_mut().enumerate() {
            let mut w = m.gap * rho[i];
            if i == V {
                w = w - sentinel + m.candidate
            }
            if i == id {
                w = w + m.candidate
            }
            row.weights = [rho[i], w];
        }
        let mut claim = m.target(&hist, &inv);
        for &r in &self.r {
            let mut values = [ZERO; 4];
            for i in 0..data.len() / 2 {
                let a = data[2 * i];
                let b = data[2 * i + 1];
                values[0] = values[0] + a.eval(&m);
                values[2] = values[2] + a.lerp(b, base(2)).eval(&m);
                values[3] = values[3] + a.lerp(b, base(3)).eval(&m);
                data[i] = a.lerp(b, r);
            }
            values[1] = claim - values[0];
            claim = cubic(values, r);
            data.truncate(data.len() / 2);
        }
        // Terminal recomputation from the hidden-state input and W image.
        // Direct access to folded digits and inverses stands in for ten
        // authenticated evaluations. No hidden commitment is assumed here.
        let score = self.image.iter().enumerate().fold(ZERO, |sum, (j, &s)| {
            let x = i64::from(q.bytes[j]) + 256 * i64::from(q.bytes[K + j]) - 512;
            sum + s * signed(x)
        });
        let final_weights = m.weights(equality(&m.rho, &self.r), eq(&self.r, V), eq(&self.r, id));
        let mut terminal = data[0];
        assert_eq!(score, terminal.score);
        assert_eq!(terminal.weights, final_weights);
        terminal.score = score;
        terminal.weights = final_weights;
        let accepted = terminal.eval(&m) == claim;
        if !matches!(case, Case::Honest) {
            return accepted;
        }
        terminal.limbs[0] = terminal.limbs[0] + ONE;
        assert_ne!(terminal.eval(&m), claim);
        accepted
    }
}

#[derive(Clone, Copy)]
enum Case {
    Honest,
    Unlinked(usize),
    FalseClaim(usize),
    IllegalDigit,
}
