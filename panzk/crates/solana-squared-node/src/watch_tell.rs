// SPDX-License-Identifier: AGPL-3.0-or-later
//! What of a watch reaches a person (`solana-squared watch --tell`): a command is run with one plain message on its standard input when something breaks, when the network is whole again, and when the
//! watch ends without being told to.
//!
//! * **A flood is one message.** Of each [`Kind`] there is a message at most every ten minutes. What came meanwhile is in the next one, if it is still so, or in the one that says that all is whole.
//! * **Nothing is lost with a message.** One whose command fails or hangs is not told: it is made again a minute later, of how the network stands then. The watch goes on meanwhile.
//! * **A new watch knows what an old one told** by a small file ([`Record`]). It says that all is whole only when it has looked for as long as it takes to see that something is not.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write as _;
use std::os::unix::process::CommandExt as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};

use super::{Kind, Trouble, Watch};

/// Between two messages of one kind.
const APART_MS: u64 = 600_000;
/// What breaks together is told together: so long after the first of it. And so long the network is whole before that is told.
const GATHER_MS: u64 = 5_000;
/// Between two tries of a command that failed.
const AGAIN_MS: u64 = 60_000;
/// What a command may take.
const PATIENCE: Duration = Duration::from_secs(30);
/// How often the record says when the network was last looked at.
const LOOKED_MS: u64 = 60_000;
/// Troubles that one message has in full.
const IN_FULL: usize = 5;

pub(super) fn unix_ms() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_millis() as u64)
}

/// `2026-12-26 14:02 UTC`.
fn date(unix_ms: u64) -> String {
    let minutes = unix_ms / 60_000;
    // The day in years that begin in March, whose months have lengths by a rule.
    let z = minutes / 1_440 + 719_468;
    let of_era = z % 146_097;
    let year = (of_era - of_era / 1_460 + of_era / 36_524 - of_era / 146_096) / 365;
    let day = of_era - (365 * year + year / 4 - year / 100);
    let m = (5 * day + 2) / 153;
    let month = if m < 10 { m + 3 } else { m - 9 };
    format!("{}-{month:02}-{:02} {:02}:{:02} UTC", z / 146_097 * 400 + year + u64::from(month <= 2), day - (153 * m + 2) / 5 + 1, minutes / 60 % 24, minutes % 60)
}

fn long(ms: u64) -> String {
    let some = |n: u64, what: &str| format!("{n} {what}{}", if n == 1 { "" } else { "s" });
    match ms / 1_000 {
        s @ 0..120 => some(s, "second"),
        s @ 120..7_200 => some(s / 60, "minute"),
        s @ 7_200..172_800 => some(s / 3_600, "hour"),
        s => some(s / 86_400, "day"),
    }
}

/// What was told, for the next watch over the same network. Times are Unix milliseconds.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default)]
struct Record {
    /// The last message of each kind.
    told: BTreeMap<String, u64>,
    /// Somebody was told of something bad, and not yet that it is over.
    open: bool,
    /// When a watch last looked, and the batch that Solana was to settle next.
    looked: u64,
    batch: Option<u64>,
}

/// A message, and what is told with it.
#[derive(Clone, Debug)]
struct Message {
    text: String,
    kinds: BTreeSet<Kind>,
    /// Of the troubles, by their numbers.
    troubles: BTreeSet<u64>,
}

/// What was told and what is to be. Times are Unix milliseconds that the caller gives.
#[derive(Debug)]
pub(super) struct Teller {
    network: String,
    command: String,
    patience: Duration,
    file: Option<PathBuf>,
    record: Record,
    /// What is open was told by this watch, and not by one before it.
    ours: bool,
    told: BTreeSet<u64>,
    /// Not before then: the command failed.
    again: u64,
}

impl Teller {
    pub(super) fn new(network: &str, command: &str, file: Option<&Path>) -> Teller {
        let mut t = Teller {
            network: network.into(), command: command.into(), patience: PATIENCE, file: file.map(Path::to_path_buf), record: Record::default(), ours: false, told: BTreeSet::new(), again: 0,
        };
        t.record = t.kept();
        t
    }

    pub(super) fn name(&mut self, network: &str) {
        self.network = network.into();
    }

    /// The record as the file has it, where another watch may have written since.
    fn kept(&self) -> Record {
        let Some(f) = &self.file else { return self.record.clone() };
        match std::fs::read(f) {
            Ok(b) => serde_json::from_slice(&b).unwrap_or_else(|e| {
                eprintln!("tell: {} is no record of what was told, and a new one is begun: {e}", f.display());
                self.record.clone()
            }),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => self.record.clone(),
            Err(e) => {
                eprintln!("tell: {}: {e}", f.display());
                self.record.clone()
            }
        }
    }

    /// Change the record. Where it cannot be kept, this watch knows it nevertheless.
    fn keep(&mut self, change: impl FnOnce(&mut Record)) {
        self.record = self.kept();
        change(&mut self.record);
        let Some(f) = &self.file else { return };
        let mut new = f.clone().into_os_string();
        new.push(".new");
        let bytes = serde_json::to_vec(&self.record).expect("a record is JSON");
        if let Err(e) = crate::durable::replace(f, Path::new(&new), &bytes) {
            eprintln!("tell: {}: {e}", f.display());
        }
    }

    /// Whether ten minutes are over since the last message of a kind. A clock that was set back does not keep anybody waiting.
    fn due(&self, now: u64, kind: Kind) -> bool {
        self.record.told.get(&kind.to_string()).is_none_or(|&then| now < then || now - then >= APART_MS)
    }

    /// What is to be told at `now`, by a watch that began at `begun`. `last`: the watch ends, and what broke is not gathered any more.
    fn next(&self, now: u64, begun: u64, w: &Watch, last: bool) -> Option<Message> {
        let at = |ms: u64| begun + ms;
        let old = |ms: u64| last || now.saturating_sub(at(ms)) >= GATHER_MS;
        let stands: Vec<&Trouble> = w.troubles.iter().filter(|t| t.over_ms.is_none()).collect();
        let fresh: Vec<&Trouble> = stands.iter().copied().filter(|t| !self.told.contains(&t.id) && self.due(now, t.kind)).collect();
        if fresh.iter().any(|t| old(t.seen_ms)) {
            let mut plain: Vec<&str> = vec![];
            fresh.iter().for_each(|t| if !plain.contains(&&t.plain[..]) { plain.push(&t.plain) });
            let more = if plain.len() > 1 { format!(" And {} more.", plain.len() - 1) } else { String::new() };
            let mut text = format!("{} is in trouble. {}{more}\n", self.network, plain[0]);
            for t in fresh.iter().take(IN_FULL) {
                let since = at(t.since_ms);
                let batch = t.batch.map_or("Solana was not seen yet".into(), |b| format!("batch {b} was the next for Solana to settle"));
                text += &format!("\n* {}\n  Since {}, {} ago. When it was seen, {batch}.\n  In detail: {}\n", t.plain, date(since), long(now.saturating_sub(since)), t.said);
            }
            if fresh.len() > IN_FULL {
                text += &format!("\n* {} more are in the watch's log.\n", fresh.len() - IN_FULL);
            }
            text += if last { "\nThis watch ends now." } else { "\nYou are told when it is over." };
            text += " What to do is in docs/guide/runbook.md.\n";
            return Some(Message { text, kinds: fresh.iter().map(|t| t.kind).collect(), troubles: fresh.iter().map(|t| t.id).collect() });
        }
        // What is over, or was told before this watch began. What nothing can mend stays as it is, and does not keep the rest from being whole.
        let over: Vec<(&Trouble, u64)> = w.troubles.iter().filter_map(|t| Some((t, t.over_ms?))).collect();
        let old_one = self.record.open && !self.ours;
        let sure = w.well() && (!old_one || w.has_looked());
        let quiet = over.iter().all(|(_, ms)| old(*ms)) && stands.iter().all(|t| t.for_good() && self.told.contains(&t.id));
        if last || !(sure && quiet) || (over.is_empty() && !old_one) || !self.due(now, Kind::Whole) {
            return None;
        }
        let batch = w.settled().map_or(String::new(), |b| format!(" Solana has settled {b} batches."));
        let mut text = format!("{} is whole again, at {}.{batch}\n", self.network, date(now));
        if old_one {
            text += "\nWhat you were told by an earlier watch does not hold any more, and a watch looks at the network.\n";
        }
        for (t, ms) in over.iter().take(IN_FULL) {
            text += &format!("\n* Over: {}\n  From {} to {}, {}.\n", t.plain, date(at(t.since_ms)), date(at(*ms)), long(ms.saturating_sub(t.since_ms)));
        }
        if over.len() > IN_FULL {
            text += &format!("\n* {} more are in the watch's log.\n", over.len() - IN_FULL);
        }
        for t in stands.iter().take(IN_FULL) {
            text += &format!("\n* This does not mend by itself, and somebody has to look at it: {}\n  In detail: {}\n", t.plain, t.said);
        }
        Some(Message { text, kinds: [Kind::Whole].into(), troubles: over.iter().map(|o| o.0.id).collect() })
    }

    /// `m` reached somebody at `now`.
    fn was_told(&mut self, now: u64, m: &Message) {
        let bad = !m.kinds.contains(&Kind::Whole);
        self.ours |= bad;
        self.told.extend(&m.troubles);
        self.keep(|r| {
            r.told.extend(m.kinds.iter().map(|k| (k.to_string(), now)));
            r.open = bad;
        });
    }

    /// Run the command with `text`, and say what became of it.
    fn run(&self, text: &str) -> Result<(), String> {
        let mut c = Command::new("sh").args(["-c", &self.command]).stdin(Stdio::piped()).process_group(0).spawn().map_err(|e| format!("sh: {e}"))?;
        let group = i32::try_from(c.id()).map_err(|e| e.to_string())?;
        let mut stdin = c.stdin.take().expect("it is piped");
        let text = text.to_owned();
        // A command need not read it, and one that hangs does not hold this up either.
        std::thread::spawn(move || drop(stdin.write_all(text.as_bytes())));
        let begun = Instant::now();
        loop {
            match c.try_wait().map_err(|e| e.to_string())? {
                Some(s) if s.success() => return Ok(()),
                Some(s) => return Err(format!("it ended with {s}")),
                None if begun.elapsed() >= self.patience => {
                    // SAFETY: a signal to the group that this process made for the command, whose leader is not waited for yet, so that the number is still its own.
                    unsafe { libc::kill(-group, libc::SIGKILL) };
                    let _ = c.wait();
                    return Err(format!("it had not ended after {:?}, and was stopped", self.patience));
                }
                None => std::thread::sleep(Duration::from_millis(20)),
            }
        }
    }

    /// Tell somebody `m`. Whether it was told.
    fn tell(&mut self, m: &Message) -> bool {
        println!("tell:\n{}", m.text.trim_end());
        match self.run(&m.text) {
            Ok(()) => {
                self.was_told(unix_ms(), m);
                true
            }
            Err(e) => {
                eprintln!("tell: NOBODY WAS TOLD: the command of --tell failed, and is run again: {e}");
                self.again = unix_ms() + AGAIN_MS;
                false
            }
        }
    }

    /// One look at the watch that began at `begun`: tell what is to be told. The watch is not held up while the command runs.
    pub(super) fn look(&mut self, watch: &std::sync::Mutex<Watch>, begun: u64, last: bool) {
        let now = unix_ms();
        let m = {
            let w = watch.lock().unwrap_or_else(|e| e.into_inner());
            if now.saturating_sub(self.record.looked) >= LOOKED_MS {
                let batch = w.settled();
                self.keep(|r| (r.looked, r.batch) = (now, batch));
            }
            if now >= self.again || last { self.next(now, begun, &w, last) } else { None }
        };
        let Some(m) = m else { return };
        if self.tell(&m) && m.kinds.contains(&Kind::Whole) {
            // What is over and told is not remembered any more.
            watch.lock().unwrap_or_else(|e| e.into_inner()).troubles.retain(|t| !m.troubles.contains(&t.id));
        }
    }

    /// The watch is over, and nobody told it to end. A few tries, since nothing comes after this.
    pub(super) fn ended(&mut self, why: &str) -> Result<(), String> {
        let now = unix_ms();
        self.record = self.kept();
        if !self.due(now, Kind::Ended) {
            println!("tell: somebody was told less than ten minutes ago that the watch had ended");
            return Ok(());
        }
        let mut text = format!("Nobody watches {} any more. Its watch has ended, and was not told to.\n\n* Why: {why}\n", self.network);
        if self.record.looked > 0 {
            let batch = self.record.batch.map_or(String::new(), |b| format!(" Batch {b} was the next for Solana to settle then."));
            text += &format!("* It last looked at the network at {}, {} ago.{batch}\n", date(self.record.looked), long(now.saturating_sub(self.record.looked)));
        }
        text += "\nThe network itself may be well: `solana-squared status` says. Until a watch runs again you hear of nothing that breaks. You are told when one runs and has seen that all is whole.\n";
        let m = Message { text, kinds: [Kind::Ended].into(), troubles: BTreeSet::new() };
        for wait in [2, 5, 0] {
            if self.tell(&m) {
                return Ok(());
            }
            std::thread::sleep(Duration::from_secs(wait));
        }
        Err("nobody could be told that the watch ended".into())
    }
}

#[cfg(test)]
#[path = "watch_tell_tests.rs"]
mod tests;
