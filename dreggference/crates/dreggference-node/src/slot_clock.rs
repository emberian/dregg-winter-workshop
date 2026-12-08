// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Monotonic client view of the chain slot.
//!
//! Workers sign `issued_slot` at the live chain slot and the client accepts a receipt only within
//! `max_skew` slots of the slot it observes. A client that reads the slot once at startup rejects
//! every honest receipt after `max_skew` slots (64 slots is about 25 s). [`SlotClock`] keeps the
//! observed slot moving: it extrapolates `SLOT_MS` per slot from the latest trusted observation
//! (startup slot or RPC refresh) and never returns a smaller slot than it returned before.
//!
//! Wall-clock extrapolation runs ahead of the chain when slots are slow. Each refresh re-anchors
//! the estimate on the RPC slot; while the chain is behind the clock holds its last value instead
//! of moving backward, so the drift is bounded by what accumulates between two refreshes.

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
    /// Greatest slot ever returned or observed.
    floor: AtomicU64,
    source: Option<SlotSource>,
    refresh_every: Duration,
    last_refresh: Mutex<Option<Instant>>,
}

/// Shared, cheaply cloned, monotonic slot clock.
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

    /// The current slot: the wall-clock estimate from the latest anchor, never below any slot this
    /// clock returned or observed before.
    pub fn now(&self) -> u64 {
        let estimate = self.0.anchor.as_ref().map_or(0, |a| {
            let a = a.lock().unwrap_or_else(|e| e.into_inner());
            let elapsed = u64::try_from(a.at.elapsed().as_millis()).unwrap_or(u64::MAX);
            a.slot.saturating_add(elapsed / SLOT_MS)
        });
        let prev = self.0.floor.fetch_max(estimate, Ordering::AcqRel);
        prev.max(estimate)
    }

    /// Raise the clock to at least `slot`. A slot ahead of the current estimate re-anchors the
    /// wall-clock projection on it; an older one changes nothing (a stale caller hint cannot freeze
    /// the clock).
    pub fn observe(&self, slot: u64) {
        if slot <= self.now() {
            return;
        }
        self.reanchor(slot);
    }

    /// Re-anchor the wall-clock projection on an authoritative slot (an RPC answer), even when it is
    /// behind the current estimate. The floor still keeps every returned slot monotonic.
    fn reanchor(&self, slot: u64) {
        self.0.floor.fetch_max(slot, Ordering::AcqRel);
        if let Some(a) = &self.0.anchor {
            let mut a = a.lock().unwrap_or_else(|e| e.into_inner());
            *a = Anchor { slot, at: Instant::now() };
        }
    }

    /// Query the slot source now (if any), observe its answer, and return [`Self::now`].
    pub fn refresh(&self) -> u64 {
        if let Some(src) = &self.0.source {
            *self.0.last_refresh.lock().unwrap_or_else(|e| e.into_inner()) = Some(Instant::now());
            if let Some(s) = src() {
                self.reanchor(s);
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
    fn wall_clock_holds_while_rpc_lags_then_follows_it() {
        let chain = Arc::new(AtomicU64::new(1_000));
        let src = Arc::clone(&chain);
        let c = SlotClock::wall_with_source(1_000, Duration::ZERO, move || Some(src.load(Ordering::Acquire)));
        c.observe(1_200);
        assert!(c.now() >= 1_200);
        // RPC reports an older slot: the clock keeps its value.
        assert!(c.refresh() >= 1_200);
        chain.store(1_500, Ordering::Release);
        assert!(c.maybe_refresh() >= 1_500);
        assert!(c.clone().now() >= 1_500, "clones share one clock");
    }
}
