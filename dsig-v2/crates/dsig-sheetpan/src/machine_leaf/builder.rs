// SPDX-License-Identifier: AGPL-3.0-or-later
//! Scalar slots for the Common128 child. A T is three **slot addresses**.
//! Every scalar copied from a tape word has four constrained zero high limbs.
//! Arithmetic on these inputs in the parent field stays in its GF64 subfield.
use super::*;
use std::collections::BTreeMap;

pub(super) type T = [usize; 3];

// [0,2048) transcript, public copies and carry. [2048,26624) paths.
// [98304,131072) SIMD Frobenius lanes. Only the middle is allocated here.
const START: usize = 26624;
const END: usize = 98304;

pub(super) struct Builder<'a> {
    pub(super) shape: &'a machine::Shape,
    pub(super) layout: &'a Layout,
    pub(super) seg: SegId,
    pub(super) words: &'a mut [u64],
    pub(super) spec: &'a mut UnifiedStepSpec,
    pub(super) next: usize,
    scalars: BTreeMap<usize, usize>,
    constants: BTreeMap<u64, usize>,
    rows: RowBinExtRegion,
    bits: StructWordRegion,
}

impl<'a> Builder<'a> {
    pub(super) fn new(
        shape: &'a machine::Shape,
        layout: &'a Layout,
        seg: SegId,
        words: &'a mut [u64],
        spec: &'a mut UnifiedStepSpec,
    ) -> Self {
        let mut rows = RowBinExtRegion::new(seg, 0, VARS - 9);
        // Arithmetic reads only limbs 0..5. The three unused words are
        // independent of the field value and may hold packed path data.
        rows.tail_lane_end = 0;
        Self {
            shape,
            layout,
            seg,
            words,
            spec,
            next: START,
            scalars: BTreeMap::new(),
            constants: BTreeMap::new(),
            rows,
            bits: StructWordRegion::new(seg, 0, VARS - 6),
        }
    }

    // All requests have receiver-fixed sizes. On excess keep counting the
    // requested slots for the diagnostic, and refuse the entire installation.
    pub(super) fn alloc(&mut self, n: usize) -> usize {
        let start = self.next;
        self.next = start.saturating_add(n);
        if self.next > END { 0 } else { start }
    }

    pub(super) fn finish(self) -> Result<(), String> {
        if self.next > END {
            return Err(format!(
                "Machine scalar slots: need {}, have {}",
                self.next - START,
                END - START
            ));
        }
        if std::env::var_os("DSIG_SLAB_TRACE").is_some() {
            eprintln!(
                "Machine scalar slots {}/{}, field rows {}, word rows {}",
                self.next - START,
                END - START,
                self.rows.rows.len(),
                self.bits.rows.len()
            );
        }
        self.spec.binext_regions.push(self.rows);
        self.spec.word_regions.push(self.bits);
        Ok(())
    }

    pub(super) fn read(&self, s: usize) -> E {
        RowBinExtRegion::read_slot(self.words, 0, s, 0)
    }

    pub(super) fn write(&mut self, s: usize, x: E) {
        RowBinExtRegion::write_slot(self.words, 0, s, 0, x);
    }

    pub(super) fn public(&self, i: usize) -> usize {
        assert!(i < PUBLIC);
        PUBLIC_SLOT + i
    }

    pub(super) fn scalar(&mut self, word: usize) -> usize {
        if let Some(&s) = self.scalars.get(&word) {
            return s;
        }
        let s = self.alloc(1);
        self.write(s, E::from_gf64(GF2_64(self.words[word])));
        self.bits
            .push_xor(0, 1, Word::same(word as u32).xor_with(&Word::same((8 * s) as u32)));
        for j in 1..5 {
            self.bits.push_xor(0, 1, Word::same((8 * s + j) as u32));
        }
        self.scalars.insert(word, s);
        s
    }

    pub(super) fn msg(&mut self, i: usize) -> T {
        std::array::from_fn(|j| self.scalar(message(i + j)))
    }

    pub(super) fn draw(&mut self, block: usize, j: usize) -> T {
        std::array::from_fn(|i| {
            let k = j + i;
            self.scalar(draw(block + k / DUPLEX_RATE, k % DUPLEX_RATE))
        })
    }

    pub(super) fn const_t(&mut self, words: [u64; 3]) -> T {
        words.map(|word| {
            if let Some(&s) = self.constants.get(&word) {
                return s;
            }
            let x = E::from_gf64(GF2_64(word));
            let s = self.alloc(1);
            self.write(s, x);
            self.rows.push_lin(0, 1, Lin::same(s as u32).with_const(x));
            self.constants.insert(word, s);
            s
        })
    }

    fn sum(&mut self, slots: &[usize]) -> usize {
        let s = self.alloc(1);
        self.write(s, slots.iter().fold(E::ZERO, |x, &i| x ^ self.read(i)));
        self.rows.push_lin(
            0,
            1,
            slots.iter().fold(Lin::same(s as u32), |l, &i| l.with_same(i as u32)),
        );
        s
    }

    pub(super) fn xor(&mut self, a: usize, b: usize) -> usize {
        self.sum(&[a, b])
    }

    pub(super) fn add(&mut self, a: T, b: T) -> T {
        std::array::from_fn(|i| self.xor(a[i], b[i]))
    }

    pub(super) fn eq(&mut self, a: T, b: T) {
        for (x, y) in a.into_iter().zip(b) {
            self.rows.push_lin(0, 1, Lin::same(x as u32).with_same(y as u32));
        }
    }

    pub(super) fn mul(&mut self, a: T, b: T) -> T {
        let p = products(a.map(|s| self.read(s)), [E::ZERO; 3], b.map(|s| self.read(s)));
        let start = self.alloc(6);
        for (i, js) in [&[0][..], &[1], &[2], &[0, 1], &[0, 2], &[1, 2]]
            .into_iter()
            .enumerate()
        {
            let operand = |t: T| js.iter().fold(Lin::zero(), |l, &j| l.with_same(t[j] as u32));
            self.write(start + i, p[i]);
            self.rows
                .push_mul(0, 1, operand(a), operand(b), Lin::same((start + i) as u32));
        }
        let [x, y, z, xy, xz, yz] = std::array::from_fn(|i| start + i);
        [self.sum(&[x, y, z, yz]), self.sum(&[x, xy, yz]), self.sum(&[x, y, xz])]
    }
}
