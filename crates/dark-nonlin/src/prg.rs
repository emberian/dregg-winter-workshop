//! Counter-reserved correlated-randomness source for the trusted dealer.
//!
//! Every draw is keyed by `(seed, label, counter)` where `counter = base + k` and `[base, base + len)` is a
//! range handed out by [`DealerPrg::reserve`] from one monotone `AtomicU64`. Ranges are disjoint, so two
//! calls of the same protocol on one context never share a stream, whichever index they restart from.
//! The seed is private: no caller can rebuild a stream from a raw `(seed, label, index)` triple.

use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

use crate::turboshake::{ts256_domain_bytes, ts256_domain_words, ts256_fp61_vec};

/// Every `(label, counter)` pair requested from a logging [`DealerPrg`], in request order.
pub type DrawLog = Arc<Mutex<Vec<(&'static [u8], u64)>>>;

#[derive(Debug)]
pub struct DealerPrg {
    seed: [u8; 16],
    next: AtomicU64,
    log: Option<DrawLog>,
}

impl DealerPrg {
    pub fn new(seed: [u8; 16]) -> Self {
        Self { seed, next: AtomicU64::new(0), log: None }
    }

    /// Same streams as [`DealerPrg::new`], and additionally records every `(label, counter)` drawn.
    pub fn with_draw_log(seed: [u8; 16]) -> Self {
        Self { seed, next: AtomicU64::new(0), log: Some(Arc::new(Mutex::new(Vec::new()))) }
    }

    /// Reserve `n` fresh counters. Safe under concurrent callers.
    pub fn reserve(&self, n: u64) -> DrawRange {
        assert!(n > 0, "empty reservation");
        let base = self.next.fetch_add(n, Ordering::Relaxed);
        assert!(base <= u64::MAX - n, "dealer PRG counter exhausted");
        DrawRange { seed: self.seed, base, len: n, log: self.log.clone() }
    }

    /// Total counters reserved so far.
    pub fn reserved(&self) -> u64 {
        self.next.load(Ordering::Relaxed)
    }

    pub fn draw_log(&self) -> Option<Vec<(&'static [u8], u64)>> {
        self.log.as_ref().map(|l| l.lock().unwrap().clone())
    }
}

/// First `(label, counter)` pair that occurs twice in a draw log.
pub fn first_repeated_draw(log: &[(&'static [u8], u64)]) -> Option<(&'static [u8], u64)> {
    let mut seen = std::collections::HashSet::with_capacity(log.len());
    log.iter().copied().find(|e| !seen.insert(*e))
}

/// A reserved counter range `[base, base + len)`. Index `k` must be `< len`.
#[derive(Clone, Debug)]
pub struct DrawRange {
    seed: [u8; 16],
    base: u64,
    len: u64,
    log: Option<DrawLog>,
}

impl DrawRange {
    #[inline]
    fn counter(&self, label: &'static [u8], k: u64) -> u64 {
        assert!(k < self.len, "draw index {k} outside reserved range of {}", self.len);
        let c = self.base + k;
        if let Some(l) = &self.log {
            l.lock().unwrap().push((label, c));
        }
        c
    }

    #[inline]
    pub fn base(&self) -> u64 { self.base }

    #[inline]
    pub fn len(&self) -> u64 { self.len }

    #[inline]
    pub fn is_empty(&self) -> bool { self.len == 0 }

    #[inline]
    pub fn words<const N: usize>(&self, label: &'static [u8], k: u64) -> [u64; N] {
        ts256_domain_words::<N>(&self.seed, label, self.counter(label, k))
    }

    #[inline]
    pub fn bytes<const N: usize>(&self, label: &'static [u8], k: u64) -> [u8; N] {
        ts256_domain_bytes::<N>(&self.seed, label, self.counter(label, k))
    }

    /// `N` exactly uniform `Fp61` elements.
    #[inline]
    pub fn fp61<const N: usize>(&self, label: &'static [u8], k: u64) -> [u64; N] {
        ts256_fp61_vec::<N>(&self.seed, label, self.counter(label, k))
    }

    /// `N` uniform `Fp61` elements of sub-draw `j < 2^16` at index `k`: the label absorbed is `label || j` (4 bytes);
    /// the hash input length-prefixes the label, so this differs from `label` itself and from any label of other length. Logged as `(label, (base + k) * 2^16 + j)`.
    #[inline]
    pub fn fp61_at<const N: usize>(&self, label: &'static [u8], k: u64, j: u32) -> [u64; N] {
        assert!(j < 1 << 16, "sub-draw index {j} too large");
        assert!(k < self.len, "draw index {k} outside reserved range of {}", self.len);
        let c = self.base + k;
        if let Some(l) = &self.log {
            l.lock().unwrap().push((label, (c << 16) | j as u64));
        }
        let mut lab = [0u8; 96];
        assert!(label.len() + 4 <= lab.len());
        lab[..label.len()].copy_from_slice(label);
        lab[label.len()..label.len() + 4].copy_from_slice(&j.to_le_bytes());
        ts256_fp61_vec::<N>(&self.seed, &lab[..label.len() + 4], c)
    }
}
