// SPDX-License-Identifier: AGPL-3.0-or-later
//! How long L1 settles nothing while a network of producers is used. Such a network makes a batch at every block that the draw gives it, whether anybody wants something or not, and no fault that is dealt
//! takes a quorum away: so it goes on, all the time. The checker knows only what is owed and by when, which is twenty minutes on a slow machine, and a network that stands still for less is good to it.

use super::*;

/// The most that it may stand still, since the last batch, or since a node went or came back on purpose after that: five minutes, and more where the slots are longer. Blocks are drawn, and there is none in
/// nine times what one takes once in some thousand times.
pub(in crate::rehearse) fn most(a_batch_takes: u64) -> Duration {
    Duration::from_secs((9 * a_batch_takes).max(300))
}

/// How often it is looked at.
const EVERY: Duration = Duration::from_secs(2);

/// A time in which nothing was settled.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub(in crate::rehearse) struct Gap {
    pub seconds: u64,
    pub after_batches: u64,
    pub began_s: u64,
    /// Who was down on purpose at any time in it.
    pub down: BTreeSet<String>,
}

#[derive(Default)]
pub(in crate::rehearse) struct Still {
    now: Gap,
    /// Whoever is down now, and since when the bound counts.
    down: BTreeSet<String>,
    counts: Duration,
    said: bool,
    most: Duration,
    longest: Gap,
    undisturbed: Gap,
}

impl Still {
    pub fn new(most: Duration) -> Self {
        Still { most, ..Still::default() }
    }

    /// Take in what L1 had settled `at` this time, as anybody says it, and who is `down` on purpose. A standstill that is too long is said once.
    pub fn look(&mut self, at: Duration, settled: Option<u64>, down: &BTreeSet<String>) -> Option<String> {
        if *down != self.down {
            (self.down, self.counts) = (down.clone(), at);
        }
        // One that is behind says fewer than were said already.
        if let Some(b) = settled.filter(|b| *b > self.now.after_batches) {
            self.now = Gap { seconds: 0, after_batches: b, began_s: at.as_secs(), down: down.clone() };
            (self.counts, self.said) = (at, false);
            return None;
        }
        self.now.down.extend(down.iter().cloned());
        self.now.seconds = at.as_secs() - self.now.began_s;
        if self.now.seconds > self.longest.seconds {
            self.longest = self.now.clone();
        }
        if self.now.down.is_empty() && self.now.seconds > self.undisturbed.seconds {
            self.undisturbed = self.now.clone();
        }
        if self.said || at.saturating_sub(self.counts) <= self.most {
            return None;
        }
        self.said = true;
        let who = if down.is_empty() { "nobody is down on purpose".into() } else { format!("down on purpose: {}", down.iter().cloned().collect::<Vec<_>>().join(", ")) };
        Some(format!("the network stands still: L1 has settled no batch for {} s, after {}; {who}", self.now.seconds, self.now.after_batches))
    }

    pub fn said(&self) -> Value {
        json!({ "longest": self.longest, "longest_with_nobody_down": self.undisturbed, "most_s": self.most.as_secs() })
    }
}

/// Look until `done`.
pub(super) fn watch(r: &Running<'_>, done: &AtomicBool) -> Still {
    let (mut still, begun) = (Still::new(most(a_batch_takes(r.p))), Instant::now());
    while !done.load(Ordering::SeqCst) {
        let settled = r.settled().ok();
        let down = r.down.lock().unwrap_or_else(|e| e.into_inner()).clone();
        if let Some(w) = still.look(begun.elapsed(), settled, &down) {
            r.fails(w);
        }
        std::thread::sleep(EVERY);
    }
    still
}
