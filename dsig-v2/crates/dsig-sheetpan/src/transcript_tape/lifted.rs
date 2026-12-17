//! Public transcript queries at independent binary powers.
//!
//! At a fresh leaf Z[j] = zeta^(2^j). After interpolation, each Z[j]
//! is independent. Every monomial therefore uses the bits of its *whole*
//! stream offset. Factoring Z[a+b] as Z[a] Z[b] across a binary carry
//! would give the wrong polynomial, even when it agrees at both leaves.
//! These methods operate on registered schedules and points of the
//! specified width. The caller binds fresh ladders and checks lengths.

use super::{
    BLOCK_WORDS, BinExt as E, DOMAIN_DUPLEX, GF2_64, Layout, PAD_TOP_WORD, SqueezeCheckSpec,
    TranscriptCheckSpec, WitnessElemKind, eq_at_index, eq_table, tilde_beta_gf64,
};

/// Split both address equalities and power monomials into small products.
/// Two lookups and one multiplication suffice at the 27-bit verifier width.
/// Bound the allocation even for larger layouts.
struct Products {
    tables: Vec<Vec<E>>,
    bits: usize,
}

impl Products {
    fn new(point: &[E], tabulate: impl Fn(&[E]) -> Vec<E>) -> Self {
        let bits = point.len().div_ceil(2).clamp(1, 12);
        Self {
            tables: point.chunks(bits).map(tabulate).collect(),
            bits,
        }
    }

    fn powers(ladder: &[E], width: usize) -> Self {
        Self::new(&ladder[..width], |xs| {
            let mut table = vec![E::ONE; 1 << xs.len()];
            for (bit, &x) in xs.iter().enumerate() {
                let (lo, hi) = table[..2 << bit].split_at_mut(1 << bit);
                for (a, b) in lo.iter().zip(hi) {
                    *b = *a * x;
                }
            }
            table
        })
    }

    #[inline]
    fn at(&self, mut index: usize) -> E {
        let Some((lo, rest)) = self.tables.split_first() else {
            debug_assert_eq!(index, 0);
            return E::ONE;
        };
        let mask = (1 << self.bits) - 1;
        let mut v = lo[index & mask];
        for t in rest {
            index >>= self.bits;
            v *= t[index & mask];
        }
        debug_assert_eq!(index >> self.bits, 0);
        v
    }
}

fn bits(last: usize) -> usize {
    usize::BITS as usize - last.leading_zeros() as usize
}

impl TranscriptCheckSpec {
    /// Required number of binary powers including zeta. The regular
    /// recorder always fits in 16 * t_calls words. Also cover explicit
    /// user spans whose stream indices reach farther.
    pub fn lift_width(&self) -> usize {
        let mut end = self.t_calls.saturating_mul(BLOCK_WORDS);
        for (base, words) in &self.const_runs {
            end = end.max(base.saturating_add(words.len()));
        }
        let mut include = |base: usize, stride: usize, count: usize, len: usize| {
            let extent = count.saturating_sub(1).saturating_mul(stride);
            end = end.max(base.saturating_add(extent).saturating_add(len));
        };
        for s in &self.witness_spans {
            include(
                s.stream_word_offset,
                s.stream_word_stride,
                s.count,
                s.words_per_lane(),
            );
        }
        if let Some(table) = &self.const_words_table {
            for e in &table.entries {
                for &(base, stride, count) in &e.occurrences {
                    include(base, stride, count, e.word_len);
                }
            }
        }
        bits(end.saturating_sub(1))
    }

    /// Total degree at most lift_width() + 1 (eta).
    pub fn eval_public_target_lifted(&self, ladder: &[E], eta: E) -> E {
        let z = Products::powers(ladder, self.lift_width());
        let mut value = E::ZERO;
        for (base, words) in &self.const_runs {
            for (j, &w) in words.iter().enumerate() {
                if w != 0 {
                    value ^= z.at(base + j).mul_gf64(GF2_64(w));
                }
            }
        }
        let mut top = E::ZERO;
        for p in 0..self.t_calls {
            top ^= z.at(p * BLOCK_WORDS);
        }
        let mut domain = E::ZERO;
        for r in &self.pad_runs {
            for i in 0..r.count {
                let base = (r.p_start + i * r.p_stride) * BLOCK_WORDS;
                domain ^= if r.k_words == BLOCK_WORDS {
                    eta * z.at(base)
                } else {
                    z.at(base + r.k_words)
                };
            }
        }
        value
            ^ (top * eta).mul_gf64(GF2_64(PAD_TOP_WORD))
            ^ domain.mul_gf64(GF2_64(DOMAIN_DUPLEX as u64))
    }

    /// Total degree, excluding scale, at most rho.len() + lift_width() + 1.
    pub fn eval_weight_lifted(
        &self,
        layout: &Layout,
        scale: E,
        ladder: &[E],
        eta: E,
        rho: &[E],
    ) -> E {
        if scale == E::ZERO {
            return E::ZERO;
        }
        let z = Products::powers(ladder, self.lift_width());
        let eq = Products::new(&rho[6..], eq_table);
        let mut acc = E::ZERO;
        if self.t_calls > 0 {
            // Data offsets 16*p + w (w < 16) have disjoint bit ranges.
            // Word 16 is special: it carries eta and offset 16*p.
            let rate = rho[6..10]
                .iter()
                .zip(ladder)
                .fold(E::ONE ^ rho[10], |a, (&r, &x)| a * (E::ONE ^ r ^ (r * x)))
                ^ eta * eq_at_index(&rho[6..11], BLOCK_WORDS);
            let k = layout.segment(self.keccak_seg);
            let half = 1usize << (k.vars - 12);
            let first = k.offset >> 11;
            let lane = Products::new(&rho[11..], eq_table);
            let mut taps = E::ZERO;
            for p in 0..self.t_calls {
                let mut e = lane.at(first + p);
                if !self.starts_fresh(p) {
                    e ^= lane.at(first + half + p - 1);
                }
                taps ^= z.at(BLOCK_WORDS * p) * e;
            }
            acc = rate * taps;
        }
        for s in &self.witness_spans {
            let base = layout.word_range(s.seg).start + s.base_word;
            for i in 0..s.count {
                let word = base + i * s.stride_words;
                let offset = s.stream_word_offset + i * s.stream_word_stride;
                for j in 0..s.words_per_lane() {
                    let address = match s.elem_kind {
                        WitnessElemKind::RawWords { .. } => word + j,
                        WitnessElemKind::BinExtSlots { .. } => word + (j / 5) * 8 + j % 5,
                    };
                    acc ^= z.at(offset + j) * eq.at(address);
                }
            }
        }
        if let Some(table) = &self.const_words_table {
            let base = layout.word_range(table.seg).start + table.base_word;
            for e in &table.entries {
                for j in 0..e.word_len {
                    let mut occurrences = E::ZERO;
                    for &(start, stride, count) in &e.occurrences {
                        for i in 0..count {
                            occurrences ^= z.at(start + i * stride + j);
                        }
                    }
                    acc ^= occurrences * eq.at(base + e.word_offset + j);
                }
            }
        }
        scale * tilde_beta_gf64(0, &rho[..6]) * acc
    }
}

impl SqueezeCheckSpec {
    /// Valid runs and destinations both partition this exact prefix.
    pub fn lift_width(&self) -> usize {
        bits(self.total_squeezed_words().saturating_sub(1))
    }

    /// Total degree, excluding scale, at most rho.len() + lift_width().
    pub fn eval_weight_lifted(&self, layout: &Layout, scale: E, ladder: &[E], rho: &[E]) -> E {
        if scale == E::ZERO {
            return E::ZERO;
        }
        let z = Products::powers(ladder, self.lift_width());
        let eq = Products::new(&rho[6..], eq_table);
        let k = layout.word_range(self.keccak_seg);
        let output = k.start + k.len() / 2;
        let mut acc = E::ZERO;
        for r in &self.call_runs {
            for i in 0..r.count {
                let word = output + 32 * (r.p_start + i * r.p_stride);
                let off = r.sqz_word_offset + i * r.used_words;
                for w in 0..r.used_words {
                    acc ^= eq.at(word + w) * z.at(off + w);
                }
            }
        }
        for s in &self.dst_spans {
            let start = layout.word_range(s.seg).start + s.base_word;
            for i in 0..s.count {
                let word = start + i * s.stride_words;
                let off = s.sqz_word_offset + i * s.sqz_word_stride;
                for w in 0..s.elem_words {
                    acc ^= eq.at(word + w) * z.at(off + w);
                }
            }
        }
        scale * tilde_beta_gf64(0, &rho[..6]) * acc
    }
}

#[cfg(test)]
mod tests {
    use super::super::{ConstWordsTable, SqueezeDstSpan, WitnessSpan};
    use super::*;
    use dsig_binfield::{BinTranscript, poly::interpolate_coeffs};
    use dsig_field::Field;

    // Recover the *original* univariate coefficients without examining
    // the schedule, then evaluate the resulting squarefree polynomial.
    fn reference(ladder: &[E], native: impl Fn(E) -> E) -> E {
        let values: Vec<_> = (0..1u64 << ladder.len())
            .map(|i| native(E::domain_node(i)))
            .collect();
        interpolate_coeffs(&values)
            .into_iter()
            .enumerate()
            .fold(E::ZERO, |acc, (i, c)| {
                acc ^ ladder.iter().enumerate().fold(
                    c,
                    |v, (bit, &z)| {
                        if i >> bit & 1 == 1 { v * z } else { v }
                    },
                )
            })
    }

    #[test]
    fn lifted_transcript_matches_native_coefficients() {
        let layout = Layout::new(&[("wit", 15), ("k", 14), ("const", 12)]).unwrap();
        let k = layout.id("k").unwrap();
        let wit = layout.id("wit").unwrap();
        let runs = vec![(13, vec![251, 23]), (15, vec![33]), (29, vec![251, 23])];
        let (table, _) = ConstWordsTable::from_const_runs(layout.id("const").unwrap(), 0, 5, &runs);
        let single = TranscriptCheckSpec {
            keccak_seg: k,
            t_calls: 4,
            pad_runs: TranscriptCheckSpec::coalesce_pad_runs(&[16, 15, 0, 16]),
            witness_spans: vec![
                WitnessSpan {
                    seg: wit,
                    base_word: 0,
                    count: 2,
                    stride_words: 4,
                    stream_word_offset: 0,
                    stream_word_stride: 16,
                    elem_kind: WitnessElemKind::RawWords { num_words: 3 },
                },
                WitnessSpan {
                    seg: wit,
                    base_word: 9,
                    count: 2,
                    stride_words: 16,
                    stream_word_offset: 3,
                    stream_word_stride: 16,
                    elem_kind: WitnessElemKind::BinExtSlots { num_exts: 2 },
                },
                WitnessSpan {
                    seg: wit,
                    base_word: 48,
                    count: 1,
                    stride_words: 0,
                    stream_word_offset: 48,
                    stream_word_stride: 0,
                    elem_kind: WitnessElemKind::RawWords { num_words: 16 },
                },
            ],
            const_runs: runs,
            const_words_table: None,
            restarts: vec![],
        };
        let sq = SqueezeCheckSpec {
            keccak_seg: k,
            call_runs: SqueezeCheckSpec::coalesce_call_used(&[15, 17, 15, 17]),
            dst_spans: vec![
                SqueezeDstSpan {
                    sqz_word_offset: 0,
                    sqz_word_stride: 5,
                    seg: wit,
                    base_word: 64,
                    stride_words: 8,
                    count: 4,
                    elem_words: 5,
                },
                SqueezeDstSpan {
                    sqz_word_offset: 20,
                    sqz_word_stride: 1,
                    seg: wit,
                    base_word: 100,
                    stride_words: 2,
                    count: 44,
                    elem_words: 1,
                },
            ],
        };
        assert!(sq.validate(&layout));
        assert_eq!(sq.lift_width(), 6);
        let mut t = BinTranscript::new(b"lifted-tape");
        let rho = t.challenge_exts(layout.bit_vars());
        let eta = t.challenge_ext();
        let scale = t.challenge_ext();
        let mixed = t.challenge_exts(6);
        assert_ne!(mixed[1], mixed[0].square());
        let mut ladders = vec![];
        for leaf in [E::ZERO, E::ONE, t.challenge_ext()] {
            let ladder: Vec<_> = std::iter::successors(Some(leaf), |x| Some(x.square()))
                .take(6)
                .collect();
            assert_eq!(
                sq.eval_weight_lifted(&layout, scale, &ladder, &rho),
                sq.eval_weight(&layout, scale, leaf, &rho)
            );
            ladders.push(ladder);
        }
        let lifted = sq.eval_weight_lifted(&layout, scale, &mixed, &rho);
        assert_eq!(
            lifted,
            reference(&mixed, |z| sq.eval_weight(&layout, scale, z, &rho))
        );
        assert_ne!(lifted, sq.eval_weight(&layout, scale, mixed[0], &rho));

        let mut weights = vec![];
        for (restarts, pinned) in [
            (vec![], false),
            (vec![], true),
            (vec![2], false),
            (vec![1, 3], true),
        ] {
            let mut tr = TranscriptCheckSpec {
                restarts,
                ..single.clone()
            };
            if pinned {
                tr.const_words_table = Some(table.clone());
                tr.const_runs.clear();
                tr.witness_spans[1].base_word = 8;
            }
            assert!(tr.validate(&layout));
            assert_eq!(tr.lift_width(), 6);
            for z in &ladders {
                assert_eq!(
                    tr.eval_public_target_lifted(z, eta),
                    tr.eval_public_target(z[0], eta)
                );
                assert_eq!(
                    tr.eval_weight_lifted(&layout, scale, z, eta, &rho),
                    tr.eval_weight(&layout, scale, z[0], eta, &rho)
                );
            }
            assert_eq!(
                tr.eval_public_target_lifted(&mixed, eta),
                reference(&mixed, |z| tr.eval_public_target(z, eta))
            );
            let lifted = tr.eval_weight_lifted(&layout, scale, &mixed, eta, &rho);
            assert_eq!(
                lifted,
                reference(&mixed, |z| tr.eval_weight(&layout, scale, z, eta, &rho))
            );
            assert_ne!(lifted, tr.eval_weight(&layout, scale, mixed[0], eta, &rho));
            weights.push(lifted);
        }
        // A restart removes the chaining of the output before it.
        assert_ne!(weights[0], weights[2]);
        assert_ne!(weights[1], weights[3]);
    }
}
