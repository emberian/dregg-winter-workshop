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

// Each call remembers its position relative to the other field operations.
// The template takes an ordered list of pointers into typed argument tables.
// Only the operands and allocation bases cross this interface. In particular,
// there is one entry per cubic multiplication, including for a square.
type Calls<const N: usize> = Vec<(usize, [u64; N])>;

#[derive(Default)]
struct Addresses {
    copies: Vec<[u64; 2]>,
    pins: Calls<2>,
    sums: Calls<3>,
    adds: Calls<7>,
    checks: Calls<6>,
    products: Calls<7>,
}

impl Addresses {
    fn len(&self) -> usize {
        self.pins.len() + self.sums.len() + self.adds.len() + self.checks.len() + self.products.len()
    }

    fn parameters(self) -> Vec<u64> {
        const TABLES: usize = 6;
        fn append<const N: usize>(ps: &mut Vec<u64>, table: usize, calls: Calls<N>) {
            ps[table] = ps.len() as u64;
            for (i, args) in calls {
                ps[TABLES + i] = ps.len() as u64;
                ps.extend(args);
            }
        }

        let mut ps = vec![0; TABLES + self.len()];
        ps[0] = ps.len() as u64;
        ps.extend(self.copies.into_iter().flatten());
        append(&mut ps, 1, self.pins);
        append(&mut ps, 2, self.sums);
        append(&mut ps, 3, self.adds);
        append(&mut ps, 4, self.checks);
        append(&mut ps, 5, self.products);
        ps
    }
}

fn binary(a: T, b: T, base: usize) -> [u64; 7] {
    [a[0], a[1], a[2], b[0], b[1], b[2], base].map(|s| s as u64)
}

pub(super) struct Builder<'a> {
    pub(super) shape: &'a machine::Shape,
    pub(super) layout: &'a Layout,
    pub(super) seg: SegId,
    pub(super) words: &'a mut [u64],
    pub(super) spec: &'a mut UnifiedStepSpec,
    pub(super) next: usize,
    scalars: BTreeMap<usize, usize>,
    constants: BTreeMap<u64, usize>,
    ports: Addresses,
}

impl<'a> Builder<'a> {
    pub(super) fn new(
        shape: &'a machine::Shape,
        layout: &'a Layout,
        seg: SegId,
        words: &'a mut [u64],
        spec: &'a mut UnifiedStepSpec,
    ) -> Self {
        Self {
            shape,
            layout,
            seg,
            words,
            spec,
            next: START,
            scalars: BTreeMap::new(),
            constants: BTreeMap::new(),
            ports: Addresses::default(),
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
        // Install last, in the same two regions for the entire receiver.
        // No assignments run here: the child computations already read the
        // intermediate values while building their own witnesses.
        let field = self.spec.binext_regions.len();
        let word = self.spec.word_regions.len();
        crate::lean_piece::Template::decode(include_bytes!("../../descriptors/machine_scalar.spg"))?
            .piece(&self.ports.parameters())?
            .install_constraints(self.layout, &[self.seg], self.spec)?;
        if self.spec.binext_regions.len() != field + 1 || self.spec.word_regions.len() != word + 1 {
            return Err("Machine scalar region count".into());
        }
        if std::env::var_os("DSIG_SLAB_TRACE").is_some() {
            eprintln!(
                "Machine scalar slots {}/{}, field rows {}, word rows {}",
                self.next - START,
                END - START,
                self.spec.binext_regions[field].rows.len(),
                self.spec.word_regions[word].rows.len()
            );
        }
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
        self.ports.copies.push([word as u64, s as u64]);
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
            let i = self.ports.len();
            self.ports.pins.push((i, [s as u64, word]));
            self.constants.insert(word, s);
            s
        })
    }

    pub(super) fn xor(&mut self, a: usize, b: usize) -> usize {
        let dst = self.alloc(1);
        self.write(dst, self.read(a) ^ self.read(b));
        let i = self.ports.len();
        self.ports.sums.push((i, [a as u64, b as u64, dst as u64]));
        dst
    }

    pub(super) fn add(&mut self, a: T, b: T) -> T {
        let base = self.alloc(3);
        let i = self.ports.len();
        self.ports.adds.push((i, binary(a, b, base)));
        std::array::from_fn(|j| {
            self.write(base + j, self.read(a[j]) ^ self.read(b[j]));
            base + j
        })
    }

    pub(super) fn eq(&mut self, a: T, b: T) {
        let i = self.ports.len();
        let slots = [a[0], a[1], a[2], b[0], b[1], b[2]];
        self.ports.checks.push((i, slots.map(|s| s as u64)));
    }

    pub(super) fn mul(&mut self, a: T, b: T) -> T {
        let base = self.alloc(9);
        let i = self.ports.len();
        self.ports.products.push((i, binary(a, b, base)));
        let p = products(a.map(|s| self.read(s)), [E::ZERO; 3], b.map(|s| self.read(s)));
        for (j, x) in p.into_iter().chain(result([E::ZERO; 3], p)).enumerate() {
            self.write(base + j, x);
        }
        std::array::from_fn(|j| base + 6 + j)
    }
}
