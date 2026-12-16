//! One score-band sumcheck per answer, using the same direct-oracle model
//! as band_fold. The 18 vocabulary variables precede the time variables.
//! Padding in time is identically zero, including the verifier weights.
use super::super::Query;
use super::*;

pub(super) fn compress(data: &mut Vec<Row>, m: &Mix, claim: &mut F, r: F) {
    assert_eq!(data.len() % 2, 0);
    let mut values = [ZERO; 4];
    for i in 0..data.len() / 2 {
        let a = data[2 * i];
        let b = data[2 * i + 1];
        values[0] = values[0] + a.eval(m);
        values[2] = values[2] + a.lerp(b, base(2)).eval(m);
        values[3] = values[3] + a.lerp(b, base(3)).eval(m);
        data[i] = a.lerp(b, r);
    }
    values[1] = *claim - values[0];
    *claim = cubic(values, r);
    data.truncate(data.len() / 2);
}

#[derive(PartialEq, Clone, Copy)]
enum Control {
    True,
    OppositeFixed,
    OppositeRandom,
}

impl Fold {
    pub(in super::super) fn trajectory(
        &self,
        qs: &[Query],
        ticks: &[Vec<i64>],
        controls: bool,
        rng: &mut impl std::io::Read,
    ) -> f64 {
        let now = std::time::Instant::now();
        assert!(self.block_test(qs, ticks, Control::True, rng));
        let elapsed = now.elapsed().as_secs_f64();
        if controls {
            // Both changes are to legal losing gaps. Their histogram is
            // regenerated, so only the time-sensitive relation can see them.
            let pair = (&qs[..2], &ticks[..2]);
            assert!(self.block_test(pair.0, pair.1, Control::OppositeFixed, rng));
            assert!(!self.block_test(pair.0, pair.1, Control::OppositeRandom, rng));
        }
        elapsed
    }

    fn block_test(
        &self,
        qs: &[Query],
        ticks: &[Vec<i64>],
        case: Control,
        rng: &mut impl std::io::Read,
    ) -> bool {
        let n = qs.len();
        assert!(n > 0 && n == ticks.len());
        let size = n.next_power_of_two();
        let bits = size.trailing_zeros() as usize;
        let bounds: Vec<_> = qs
            .iter()
            .map(|q| {
                let y = q.logit[q.id];
                (q.bound(y, false), q.bound(y, true) - 1)
            })
            .collect();
        let upper = |i: usize, j: usize| {
            if j < qs[i].id {
                bounds[i].0 - 1
            } else {
                bounds[i].1
            }
        };
        let altered = if case != Control::True {
            assert_eq!(n, 2);
            (0..V)
                .find(|&j| (0..2).all(|i| qs[i].id != j && upper(i, j) > ticks[i][j]))
                .unwrap()
        } else {
            SIZE
        };

        let mut data = vec![Row::default(); n * SIZE];
        let mut hist = vec![0u64; TABLE];
        for (i, slice) in data.chunks_exact_mut(SIZE).enumerate() {
            let raw = &ticks[i];
            for (j, row) in slice.iter_mut().enumerate() {
                let mut d = if j < V {
                    row.score = signed(raw[j]);
                    upper(i, j) - raw[j]
                } else if j == V {
                    raw[qs[i].id] - bounds[i].0
                } else {
                    0
                };
                if j == altered {
                    d += if i == 0 { 1 } else { -1 };
                }
                assert!((0..1i64 << 60).contains(&d));
                for (k, limb) in row.limbs.iter_mut().enumerate() {
                    let digit = ((d >> (12 * k)) & 4095) as usize;
                    *limb = base(digit as u64);
                    hist[digit] += 1;
                }
            }
        }
        assert_eq!(hist.iter().sum::<u64>(), (n * SIZE * LIMBS) as u64);
        let mut pole = coin(rng);
        while scalar(pole).is_some_and(|v| v < TABLE as u64) {
            pole = coin(rng);
        }
        let inv: Vec<_> = (0..TABLE)
            .map(|i| (pole - base(i as u64)).inverse())
            .collect();
        for row in &mut data {
            row.inv = row.limbs.map(|v| inv[scalar(v).unwrap() as usize]);
        }
        // A real transcript binds digits and counts before pole, then
        // inverses before rho, u and the independent identity challenges.
        let m = Mix {
            pole,
            inverse: std::array::from_fn(|_| coin(rng)),
            gap: coin(rng),
            candidate: coin(rng),
            rho: std::array::from_fn(|_| coin(rng)),
            id: 0,
            low: ZERO,
            high: ZERO,
        };
        let u: Vec<_> = (0..n)
            .map(|_| {
                if case == Control::OppositeFixed {
                    ONE
                } else {
                    coin(rng)
                }
            })
            .collect();
        let rho = basis(&m.rho);
        let mut claim = hist
            .iter()
            .zip(&inv)
            .fold(ZERO, |a, (&h, &z)| a + base(h) * z);
        let pv = prefix(&m.rho, V);
        for (i, slice) in data.chunks_exact_mut(SIZE).enumerate() {
            let c = qs[i].id;
            let (low, high) = (signed(bounds[i].0), signed(bounds[i].1));
            claim = claim
                + u[i]
                    * (m.gap * (high * pv + (low - ONE - high) * prefix(&m.rho, c))
                        + m.candidate * (high - low));
            for (row, &w) in slice.iter_mut().zip(&rho) {
                let z = u[i] * w;
                row.weights = [z, m.gap * z];
            }
            slice[V].weights[1] = m.candidate * u[i];
            slice[c].weights[1] = slice[c].weights[1] + m.candidate * u[i];
        }
        // All real times contribute to the same cubic on each round.
        // Unused times contribute the zero polynomial throughout these rounds.
        for &r in &self.r {
            compress(&mut data, &m, &mut claim, r);
        }
        assert_eq!(data.len(), n);
        data.resize(size, Row::default());
        let mut tau = vec![ONE; size];
        for i in 0..bits {
            let r = coin(rng);
            compress(&mut data, &m, &mut claim, r);
            let stride = 1 << i;
            for j in 0..stride {
                tau[j + stride] = tau[j] * r;
                tau[j] = tau[j] - tau[j + stride];
            }
        }
        // Independent terminal calculation. Keep each time's weight paired
        // with its own candidate indicator before taking the extension.
        let mut weight = ZERO;
        let mut selected = ZERO;
        let mut x = vec![ZERO; K];
        for (i, q) in qs.iter().enumerate() {
            let a = tau[i] * u[i];
            weight = weight + a;
            selected = selected + a * eq(&self.r, q.id);
            for (j, z) in x.iter_mut().enumerate() {
                let v = i64::from(q.bytes[j]) + 256 * i64::from(q.bytes[K + j]) - 512;
                *z = *z + tau[i] * signed(v);
            }
        }
        let score = self.image.iter().zip(x).fold(ZERO, |a, (&b, v)| a + b * v);
        let [e, d] = m.weights(equality(&m.rho, &self.r), eq(&self.r, V), ZERO);
        let weights = [weight * e, weight * d + m.candidate * selected];
        let mut terminal = data[0];
        assert_eq!(score, terminal.score);
        assert_eq!(weights, terminal.weights);
        terminal.score = score;
        terminal.weights = weights;
        terminal.eval(&m) == claim
    }
}
