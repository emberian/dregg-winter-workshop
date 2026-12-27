// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reed-Solomon unique decoding over any field (syndromes + Berlekamp-Massey).
//!
//! Ported self-contained from `pqtr-arith/src/rs.rs` (`no_std`/`alloc`-only, `#![forbid(unsafe_code)]`).

use super::alloc::vec;
use super::alloc::vec::Vec;

pub trait Field {
    type Element: Copy + PartialEq;
    fn zero(&self) -> Self::Element;
    fn one(&self) -> Self::Element;
    fn add(&self, a: Self::Element, b: Self::Element) -> Self::Element;
    fn sub(&self, a: Self::Element, b: Self::Element) -> Self::Element;
    fn mul(&self, a: Self::Element, b: Self::Element) -> Self::Element;
    fn inv(&self, a: Self::Element) -> Self::Element;
}

pub trait Symbols {
    type Points: Field;
    type Values: Field;
    fn points(&self) -> &Self::Points;
    fn values(&self) -> &Self::Values;
    fn scale(&self, v: Value<Self>, x: Point<Self>) -> Value<Self>;
}

pub type Point<S> = <<S as Symbols>::Points as Field>::Element;
pub type Value<S> = <<S as Symbols>::Values as Field>::Element;

impl<F: Field> Symbols for F {
    type Points = F;
    type Values = F;
    fn points(&self) -> &F {
        self
    }
    fn values(&self) -> &F {
        self
    }
    fn scale(&self, v: F::Element, x: F::Element) -> F::Element {
        self.mul(v, x)
    }
}

pub struct Points<S: Symbols> {
    symbols: S,
    xs: Vec<Point<S>>,
    weights: Vec<Point<S>>,
}

impl<S: Symbols> Points<S> {
    pub fn new(symbols: S, xs: Vec<Point<S>>) -> Option<Self> {
        let f = symbols.points();
        let mut weights = vec![f.one(); xs.len()];
        for (i, w) in weights.iter_mut().enumerate() {
            for (j, &y) in xs.iter().enumerate() {
                if i != j {
                    *w = f.mul(*w, f.sub(xs[i], y));
                }
            }
        }
        let mut running = Vec::with_capacity(xs.len());
        let mut product = f.one();
        for &w in &weights {
            running.push(product);
            product = f.mul(product, w);
        }
        if product == f.zero() {
            return None;
        }
        let mut inverse = f.inv(product);
        for (w, before) in weights.iter_mut().zip(running).rev() {
            (*w, inverse) = (f.mul(inverse, before), f.mul(inverse, *w));
        }
        Some(Points {
            symbols,
            xs,
            weights,
        })
    }

    fn syndromes(&self, k: usize, word: &[Value<S>]) -> Vec<Value<S>> {
        assert_eq!(word.len(), self.xs.len(), "one value per point");
        let (s, f) = (&self.symbols, self.symbols.values());
        let mut terms: Vec<_> = word.to_vec();
        let mut by = &self.weights;
        (k..self.xs.len())
            .map(|_| {
                let mut sum = f.zero();
                for (t, &x) in terms.iter_mut().zip(by) {
                    *t = s.scale(*t, x);
                    sum = f.add(sum, *t);
                }
                by = &self.xs;
                sum
            })
            .collect()
    }

    /// Positions at which `word` differs from the unique degree-`< k` codeword within `(m - k) / 2` errors.
    pub fn errors(&self, k: usize, word: &[Value<S>]) -> Option<Vec<usize>> {
        if self.xs.len() < k {
            return None;
        }
        let (s, f) = (&self.symbols, self.symbols.values());
        let syndromes = self.syndromes(k, word);
        if syndromes.iter().all(|&s| s == f.zero()) {
            return Some(Vec::new());
        }
        let locator = shortest_recurrence(f, &syndromes);
        let count = locator.len() - 1;
        if count > syndromes.len() / 2 {
            return None;
        }
        let bad: Vec<usize> = (0..self.xs.len())
            .filter(|&i| {
                let x = self.xs[i];
                let at = |v, &c| f.add(s.scale(v, x), c);
                locator.iter().fold(f.zero(), at) == f.zero()
            })
            .collect();
        (bad.len() == count).then_some(bad)
    }
}

fn shortest_recurrence<F: Field>(f: &F, s: &[F::Element]) -> Vec<F::Element> {
    let mut c = vec![f.zero(); s.len() + 1];
    c[0] = f.one();
    let mut old = c.clone();
    let (mut len, mut shift, mut last) = (0, 1, f.one());
    for i in 0..s.len() {
        let mut gap = f.zero();
        for j in 0..=len {
            gap = f.add(gap, f.mul(c[j], s[i - j]));
        }
        if gap == f.zero() {
            shift += 1;
            continue;
        }
        let before = (2 * len <= i).then(|| c.clone());
        let by = f.mul(gap, f.inv(last));
        for j in shift..c.len() {
            c[j] = f.sub(c[j], f.mul(by, old[j - shift]));
        }
        if let Some(before) = before {
            (old, last, len, shift) = (before, gap, i + 1 - len, 1);
        } else {
            shift += 1;
        }
    }
    c.truncate(len + 1);
    c
}
