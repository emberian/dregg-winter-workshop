// SPDX-License-Identifier: AGPL-3.0-or-later
//! Explicit device commitments and openings. The fixed circuit key and
//! transcript are shared with the CPU prover.
use super::{Clock, E, FIXED, Key, Round, Tree, WORDS, prove_with};
use crate::prover::Wire;
use dsig_vulkan::{Device, Error, lastproof::LastTree};

struct Gpu<'a> {
    dev: &'a Device,
    tree: LastTree<'a>,
    which: Vec<usize>,
}

fn coordinates(es: &[E]) -> Vec<u32> {
    es.iter().flat_map(|e| e.0).collect()
}

impl Tree for Gpu<'_> {
    type Error = Error;

    fn root(&self) -> Vec<u8> { self.tree.cap().to_vec() }

    fn next(&self, table: &[E], vars: usize, r: &Round) -> Result<Self, Error> {
        let tree = self.dev.last_words(&coordinates(table), vars - r.k, r.d, r.cap)?;
        Ok(Self { dev: self.dev, tree, which: (0..6 << r.k).collect() })
    }

    fn report(&self, _: &mut Clock) {}

    fn along(&self, _: &[u8], by: &[E]) -> Result<Vec<E>, Error> {
        let sums = self.tree.along_rows(&coordinates(by))?;
        Ok((0..2048).map(|i| E(std::array::from_fn(|j| sums[j * 2048 + i]))).collect())
    }

    fn blocks(&self, table: &[u8], betas: &[E]) -> Result<Vec<E>, Error> {
        // Computing blocks_at directly from host RAM avoids a 192 MiB PCIe readback
        // and leaves the words cache-warm for the rows and reads checks.
        Ok(super::blocks_at(table, betas))
    }

    fn cell_table(&self, _: &[u8], _: &[E], tau: &[E], first: &[E], mut bind: impl FnMut([E; 5]) -> E) -> Result<Vec<E>, Error> {
        use crate::{lanes::factor, prover::eq_table};
        let scaled = |point: &[E]| -> Vec<u32> { eq_table(point).into_iter().flat_map(|e| factor(e).0).collect() };
        let equality = |bits: usize| {
            let (lo, hi) = tau[tau.len() - bits..].split_at(bits / 2);
            (coordinates(&eq_table(lo)), scaled(hi))
        };
        let values = self.tree.reduce_cells(&scaled(first).try_into().unwrap(), equality, |coeffs| {
            let terms = coeffs.as_chunks::<6>().0;
            factor(bind(std::array::from_fn(|i| E(terms[i])))).0
        })?;
        Ok(values.as_chunks::<6>().0.iter().copied().map(E).collect())
    }

    fn hashed(&self, _: &[u8], k: usize, _: bool, wire: &mut Wire, told: &mut dyn FnMut(&str, f64)) -> Result<crate::hashed::Ended, Error> {
        crate::hashed::check_gpu(&self.tree, k, wire, told)
    }

    fn reveal(&self, read: &[usize], rows: &mut [Vec<u32>], siblings: &[(usize, usize)]) -> Result<Vec<[u8; 32]>, Error> {
        let (values, nodes) = self.tree.open(read, siblings)?;
        for (row, made) in rows.iter_mut().zip(values.chunks_exact(self.which.len())) {
            for (&w, &v) in self.which.iter().zip(made) { row[w] = v; }
        }
        Ok(nodes)
    }
}

/// Produce the same transcript as [super::prove] with every variable code
/// and tree on this device. A failed dispatch is returned to the caller.
pub fn prove_gpu(dev: &Device, key: &Key, table: &[u8], statement: &[u64; WORDS]) -> Result<Vec<u8>, Error> {
    prove_gpu_in(dev, key, table, statement, &mut |_, _| ())
}

/// [prove_gpu] with the same outer phase timings as [super::prove_in].
pub fn prove_gpu_in(dev: &Device, key: &Key, table: &[u8], statement: &[u64; WORDS], told: &mut dyn FnMut(&str, f64)) -> Result<Vec<u8>, Error> {
    const { assert!(FIXED == 27); }
    if table.len() != 1 << (key.plan.k + crate::circuit::ROW) {
        return Err(Error::Shape("last-proof table length".into()));
    }
    prove_with(key, table, statement, told, &|drawn| drawn.sort(), |which, _, r| {
        Ok(Gpu { dev, tree: dev.last_digits(table, r.d, r.cap)?, which })
    })
}
