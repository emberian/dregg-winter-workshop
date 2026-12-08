// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Client view of the chain slot with monotonic local extrapolation.
//!
//! Workers sign `issued_slot` at the live chain slot and the client accepts a receipt only within
//! `max_skew` slots of the slot it observes. A client that reads the slot once at startup rejects
//! every honest receipt after `max_skew` slots (64 slots is about 25 s). [`SlotClock`] keeps the
//! observed slot moving: it extrapolates `SLOT_MS` per slot from the latest trusted observation
//! (startup slot, caller hint, or RPC refresh). Caller hints and wall-clock extrapolation never move
//! it backward, but a fresh RPC answer re-anchors both the projection and its floor, including when
//! the chain reports a lower slot. One future-dated RPC answer therefore cannot poison later tokens.
//!
//! Wall-clock extrapolation runs ahead of the chain when slots are slow. Each refresh re-anchors
//! the estimate on the RPC slot, so the drift is bounded by what accumulates between two refreshes.

use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// Nominal Solana slot time.
pub const SLOT_MS: u64 = 400;

/// Default interval between opportunistic RPC refreshes ([`SlotClock::maybe_refresh`]).
pub const DEFAULT_REFRESH_EVERY: Duration = Duration::from_secs(10);

type SlotSource = Box<dyn Fn() -> Option<u64> + Send + Sync>;

struct Anchor {
    slot: u64,
    at: Instant,
}

struct Inner {
    /// `None`: a manual clock that moves only by [`SlotClock::observe`].
    anchor: Option<Mutex<Anchor>>,
    /// Lower bound for local estimates. An authoritative RPC refresh may lower it.
    floor: AtomicU64,
    source: Option<SlotSource>,
    refresh_every: Duration,
    last_refresh: Mutex<Option<Instant>>,
}

/// Shared, cheaply cloned slot clock. Local observations are monotonic; RPC refreshes may re-anchor
/// the clock downward.
#[derive(Clone)]
pub struct SlotClock(Arc<Inner>);

impl std::fmt::Debug for SlotClock {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SlotClock")
            .field("floor", &self.0.floor.load(Ordering::Acquire))
            .field("wall", &self.0.anchor.is_some())
            .field("rpc", &self.0.source.is_some())
            .finish()
    }
}

impl SlotClock {
    /// Advance by wall clock from `slot` observed now.
    pub fn wall(slot: u64) -> Self {
        Self::build(slot, true, None, DEFAULT_REFRESH_EVERY)
    }

    /// Advance by wall clock from `slot`, and re-anchor on `source` (an RPC `getSlot`) at most every
    /// `refresh_every` in [`Self::maybe_refresh`] and on every [`Self::refresh`].
    pub fn wall_with_source(
        slot: u64,
        refresh_every: Duration,
        source: impl Fn() -> Option<u64> + Send + Sync + 'static,
    ) -> Self {
        Self::build(slot, true, Some(Box::new(source)), refresh_every)
    }

    /// A clock that moves only through [`Self::observe`] (tests, replay, an external slot feed).
    pub fn manual(slot: u64) -> Self {
        Self::build(slot, false, None, DEFAULT_REFRESH_EVERY)
    }

    /// No wall-clock extrapolation: moves only through `source` (refreshed as in
    /// [`Self::wall_with_source`]) and [`Self::observe`].
    pub fn sourced(
        slot: u64,
        refresh_every: Duration,
        source: impl Fn() -> Option<u64> + Send + Sync + 'static,
    ) -> Self {
        Self::build(slot, false, Some(Box::new(source)), refresh_every)
    }

    fn build(slot: u64, wall: bool, source: Option<SlotSource>, refresh_every: Duration) -> Self {
        Self(Arc::new(Inner {
            anchor: wall.then(|| Mutex::new(Anchor { slot, at: Instant::now() })),
            floor: AtomicU64::new(slot),
            source,
            refresh_every,
            last_refresh: Mutex::new(None),
        }))
    }

    /// The current slot: the wall-clock estimate from the latest anchor, never below the local floor.
    /// A concurrent RPC refresh can replace that floor with a lower authoritative observation.
    pub fn now(&self) -> u64 {
        let Some(anchor) = &self.0.anchor else {
            return self.0.floor.load(Ordering::Acquire);
        };
        // Keep the anchor locked through the floor update so a concurrent RPC re-anchor cannot install
        // a lower floor and then have an old wall estimate raise it again.
        let a = anchor.lock().unwrap_or_else(|e| e.into_inner());
        let elapsed = u64::try_from(a.at.elapsed().as_millis()).unwrap_or(u64::MAX);
        let estimate = a.slot.saturating_add(elapsed / SLOT_MS);
        let prev = self.0.floor.fetch_max(estimate, Ordering::AcqRel);
        prev.max(estimate)
    }

    /// Raise the clock to at least `slot`. A slot ahead of the current estimate re-anchors the
    /// wall-clock projection on it; an older one changes nothing (a stale caller hint cannot freeze
    /// the clock or undo a later RPC re-anchor).
    pub fn observe(&self, slot: u64) {
        if slot <= self.now() {
            return;
        }
        if let Some(a) = &self.0.anchor {
            let mut a = a.lock().unwrap_or_else(|e| e.into_inner());
            self.0.floor.fetch_max(slot, Ordering::AcqRel);
            *a = Anchor { slot, at: Instant::now() };
        } else {
            self.0.floor.fetch_max(slot, Ordering::AcqRel);
        }
    }

    /// Re-anchor both the projection and its floor on an authoritative RPC answer. In particular, a
    /// lower answer clamps an earlier wall-clock or RPC outlier instead of leaving it sticky.
    fn reanchor_rpc(&self, slot: u64) {
        if let Some(a) = &self.0.anchor {
            let mut a = a.lock().unwrap_or_else(|e| e.into_inner());
            *a = Anchor { slot, at: Instant::now() };
            self.0.floor.store(slot, Ordering::Release);
        } else {
            self.0.floor.store(slot, Ordering::Release);
        }
    }

    /// Query the slot source now (if any), observe its answer, and return [`Self::now`].
    pub fn refresh(&self) -> u64 {
        if let Some(src) = &self.0.source {
            *self.0.last_refresh.lock().unwrap_or_else(|e| e.into_inner()) = Some(Instant::now());
            if let Some(s) = src() {
                self.reanchor_rpc(s);
            }
        }
        self.now()
    }

    /// [`Self::refresh`] if the last refresh is older than the configured interval, else [`Self::now`].
    pub fn maybe_refresh(&self) -> u64 {
        if self.0.source.is_none() {
            return self.now();
        }
        let due = self
            .0
            .last_refresh
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .is_none_or(|t| t.elapsed() >= self.0.refresh_every);
        if due {
            self.refresh()
        } else {
            self.now()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicU64;

    #[test]
    fn manual_clock_is_monotonic() {
        let c = SlotClock::manual(100);
        assert_eq!(c.now(), 100);
        c.observe(150);
        assert_eq!(c.now(), 150);
        c.observe(120);
        assert_eq!(c.now(), 150, "an older observation never moves the clock back");
    }

    #[test]
    fn rpc_refresh_clamps_local_extrapolation_then_follows_chain_progress() {
        let chain = Arc::new(AtomicU64::new(1_000));
        let src = Arc::clone(&chain);
        let c = SlotClock::wall_with_source(1_000, Duration::ZERO, move || Some(src.load(Ordering::Acquire)));
        c.observe(1_200);
        assert!(c.now() >= 1_200);
        // A fresh RPC answer is authoritative in both directions; a stale caller hint is not.
        assert_eq!(c.refresh(), 1_000);
        c.observe(900);
        assert!(c.now() >= 1_000);
        chain.store(1_500, Ordering::Release);
        assert!(c.maybe_refresh() >= 1_500);
        assert!(c.clone().now() >= 1_500, "clones share one clock");
    }

    #[test]
    fn extreme_future_rpc_slot_is_recoverable_without_overflow() {
        let chain = Arc::new(AtomicU64::new(1_000));
        let src = Arc::clone(&chain);
        let c = SlotClock::wall_with_source(1_000, Duration::ZERO, move || Some(src.load(Ordering::Acquire)));

        chain.store(u64::MAX, Ordering::Release);
        assert_eq!(c.refresh(), u64::MAX, "wall-clock addition saturates at the extreme");
        chain.store(1_040, Ordering::Release);
        assert_eq!(c.refresh(), 1_040, "the normal RPC answer replaces the poisoned floor");
        let now = c.now();
        assert!((1_040..=1_042).contains(&now), "clock stayed near the normal chain slot: {now}");
        c.observe(900);
        assert!(c.now() >= now, "a stale local sample cannot move the re-anchored clock backward");
    }
}
