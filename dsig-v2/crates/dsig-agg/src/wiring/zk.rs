//! Low-coordinate-first Libra sumcheck for the descriptor's factored wiring weights.
//! For each family g, contract the packed table T against X_g along its high
//! coordinates. The first eleven rounds then operate on pairs of 2048-entry tables.
//! At their final point r, the remaining product is T(r, hi) times Σ_g Y_g(r) X_g(hi).

use super::*;
use dsig_binfield::poly::fold;
use dsig_binfield::zk_sumcheck::RoundOracle;
use dsig_field::Field;

pub(crate) struct Weights {
    layout: Layout,
    tab: Tables,
    instances: usize,
}

impl Weights {
    pub(crate) fn bind(
        calls: &[Call],
        instances: usize,
        t: &mut BinTranscript,
    ) -> Result<(Self, BinExt), WiringError> {
        let rel = wots_merkle_relation();
        let s = bind_statement(t, rel, calls, instances);
        let tab = Tables::new(&s, false);
        let (layout, constant) = analyze(
            rel,
            calls,
            instances,
            Some((ConstLut::Nibble(&tab.nibble_lut), &tab.eq_hi)),
        )?;
        Ok((
            Self {
                layout,
                tab,
                instances,
            },
            constant,
        ))
    }

    pub(crate) fn evaluate(&self, r: &[BinExt]) -> BinExt {
        let (lo, hi) = r.split_at(ROW_VARS);
        dot(
            &eval_x(&self.layout, &self.tab, &eq_table(hi), self.instances),
            &eval_y(&self.layout, &self.tab, lo),
        )
    }

    pub(crate) fn oracle<'a>(&'a self, words: &'a [u64], mask: [BinExt; 2]) -> Oracle<'a> {
        let pairs = dense_y(&self.layout, &self.tab)
            .into_iter()
            .enumerate()
            .map(|(g, y)| {
                let mut x = vec![BinExt::ZERO; 2 * self.instances];
                visit_x(&self.layout, &self.tab, self.instances, g, |hi, c| {
                    x[hi] ^= c
                });
                (table_at_hi(words, &x), y)
            })
            .collect();
        Oracle {
            weights: self,
            words,
            mask,
            pairs,
            lo: Vec::new(),
            eval: BinExt::ZERO,
        }
    }
}

pub(crate) struct Oracle<'a> {
    words: &'a [u64],
    mask: [BinExt; 2],
    weights: &'a Weights,
    pairs: Vec<(Vec<BinExt>, Vec<BinExt>)>,
    lo: Vec<BinExt>,
    eval: BinExt,
}

impl Oracle<'_> {
    pub(crate) fn table_eval_masked(&self) -> BinExt {
        self.eval
    }

    fn mask_at(&self, r: BinExt) -> BinExt {
        r * (r ^ BinExt::ONE) * (self.mask[0] ^ self.lo[0] * self.mask[1])
    }

    fn start_high_rounds(&mut self) {
        let y: Vec<_> = self.pairs.iter().map(|(_, y)| y[0]).collect();
        let eq = eq_table(&self.lo);
        let bytes: Vec<[BinExt; 256]> = eq.chunks_exact(8).map(subset_lut).collect();
        let rows = self.words.len() / WORDS_PER_STATE;
        let m = par::map_range(rows, 256, |hi| {
            (0..WORDS_PER_STATE * 8).fold(BinExt::ZERO, |sum, c| {
                sum ^ bytes[c][state_byte(self.words, hi, c)]
            })
        });
        let mut w = vec![BinExt::ZERO; rows];
        for (g, yg) in y.into_iter().enumerate() {
            visit_x(
                &self.weights.layout,
                &self.weights.tab,
                self.weights.instances,
                g,
                |hi, c| w[hi] ^= c * yg,
            );
        }
        self.pairs = vec![(m, w)];
    }
}

impl RoundOracle for Oracle<'_> {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        let mut out = vec![BinExt::ZERO; degree + 1];
        for (m, w) in &self.pairs {
            let evals = par::fold_range(
                m.len() / 2,
                1024,
                || [BinExt::ZERO; 4],
                |mut sums, j| {
                    let (m0, w0) = (m[2 * j], w[2 * j]);
                    let (dm, dw) = (m0 ^ m[2 * j + 1], w0 ^ w[2 * j + 1]);
                    for (k, sum) in sums.iter_mut().enumerate().take(degree + 1) {
                        let x = BinExt::domain_node(k as u64);
                        let mut mx = m0 ^ x * dm;
                        if degree == 3 {
                            mx ^= self.mask_at(x);
                        }
                        *sum ^= mx * (w0 ^ x * dw);
                    }
                    sums
                },
                |a, b| core::array::from_fn(|i| a[i] ^ b[i]),
            );
            out.iter_mut().zip(evals).for_each(|(a, b)| *a ^= b);
        }
        out
    }

    fn bind(&mut self, r: BinExt) {
        for (m, w) in &mut self.pairs {
            *m = fold(m, r);
            *w = fold(w, r);
        }
        if self.lo.len() < ROW_VARS {
            self.lo.push(r);
            if self.lo.len() == ROW_VARS {
                self.start_high_rounds();
            }
        } else if self.pairs[0].0.len() == 1 {
            self.eval = self.pairs[0].0[0] ^ self.mask_at(r);
        }
    }
}
