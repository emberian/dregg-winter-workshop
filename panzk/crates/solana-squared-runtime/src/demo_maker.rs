// SPDX-License-Identifier: AGPL-3.0-or-later
//! The seeded maker, kept standing (`seed-demo --keep`): a private order rests in the window, and when it was filled or ran out the next one takes its place.
//!
//! * **One order at a time, marked public.** The committee requires at least three non-public orders (`LEAST_PRIVATE_ORDERS = 3`) before opening a sum, and the standing maker's order is bound as `public_maker` so it is never counted toward that threshold unless every non-public order in the batch explicitly signed `trade_now`. Two of the maker's own, one of each side, would still match each other with no visitor there, so it keeps one resting at a time.
//! * **Both sides, one after the other.** A sum of buyers alone or of sellers alone gives nobody anything, and no order is in two sums: the visitor's is gone from the window with the maker's, and each has
//!   all of its own back. So an order that got nothing says on which side the visitor was, and the maker's next is on the other. The visitor offers again and is met. After an order that was filled it sells,
//!   for most who come buy.
//! * **It collects.** What an order cleared at waits beside its escrow until its owner settles it (`crate::flow_claim`). The maker does that once its next order stands, so nobody waits for it.
//! * **By the note.** An order is looked for by the escrow note that it makes, and its end by the change that it leaves, never by how many orders wait.
//! * **It keeps the vault alive.** Where batches are made on demand a network without visitors makes none, and after the lease and the wind time anybody may freeze its vault for good. A resting order asks
//!   for no batch. So when Solana has settled none for half of the lease, and nothing is on its way there, the maker has the shielded faucet pay it once.
//! * **Once.** What is sent is written down before it is sent ([`Kept`]), and a maker that starts again waits for what the one before it sent. Two makers of one directory exclude each other.

use std::fs::File;
use std::path::{Path, PathBuf};
use std::time::Duration;

use serde::{Deserialize, Serialize};
use serde_json::Value;

use super::{SeedDemoArgs, Seeder, json_u64};
use crate::l1::L1Adapter as _;
use crate::watch::Vault;
use panzk_zkvm::solana_squared::flow_curve::FlowSide;

const DAY: u64 = 86_400;
/// So long an order that was sent may be on its way before it counts as lost.
pub(super) const ON_ITS_WAY_S: u64 = 180;
/// The state is read when there is another batch, and otherwise so often: a network where nothing happens has none, and an order runs out all the same.
const LOOK_S: u64 = 60;
const EVERY: Duration = Duration::from_secs(2);
/// After something failed.
const LEAST_PAUSE: Duration = Duration::from_secs(5);
const MOST_PAUSE: Duration = Duration::from_secs(120);

pub(super) fn unix_s() -> u64 {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_secs())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Side {
    SellTusd,
    BuyTusd,
}

impl Side {
    pub(super) fn of(side: FlowSide) -> Side {
        if side == FlowSide::Sell { Side::SellTusd } else { Side::BuyTusd }
    }

    pub(super) fn flow(self) -> FlowSide {
        if self == Side::SellTusd { FlowSide::Sell } else { FlowSide::Buy }
    }

    fn other(self) -> Side {
        if self == Side::SellTusd { Side::BuyTusd } else { Side::SellTusd }
    }

    pub(super) fn name(self) -> &'static str {
        if self == Side::SellTusd { "sell_tusd" } else { "buy_tusd" }
    }
}

/// The maker's last order. `intent` is its escrow note, by which the window names it, and `change` the note that its spend leaves.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct Order {
    pub(super) side: Side,
    pub(super) limit: u8,
    pub(super) intent: String,
    pub(super) change: String,
    /// The last slot of the ledger's that it is good in.
    pub(super) until: u64,
    /// When it was sent, in Unix seconds.
    pub(super) sent: u64,
    /// Whether the network has said that it waits.
    pub(super) waited: bool,
    /// Its end was seen, and what it was paid is in [`Kept::owed`] or was collected.
    pub(super) over: bool,
    /// What opens it (`KeeperFillCap`), in hex, and the record by which its two notes are found: with them its owner settles it. They are why the file is its owner's alone.
    pub(super) cap: String,
    pub(super) payout: Value,
}

/// How an order stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Stands {
    /// It waits, with so many orders in all.
    Rests(usize),
    /// Its note is spent: a batch cleared it, and it got something.
    Cleared,
    /// The same, and it got nothing: nobody was on the other side.
    Nothing,
    /// It was in a sum that paid nobody, and its note is not spent.
    Unmet,
    /// Too few members opened its sum, it ran out, or the network never had it.
    Gone,
    /// It was sent a moment ago, and nothing is seen of it yet.
    Sent,
}

impl Order {
    /// By what `GET /state` says, at the ledger's slot `slot`.
    pub(super) fn stands(&self, state: &Value, slot: u64, now: u64) -> Result<Stands, String> {
        let window = state["window"].as_array().ok_or("missing /state window")?;
        let leaves = state["of"]["leaves"].as_array().ok_or("missing /state leaves")?;
        if leaves.iter().any(|l| l.as_str() == Some(&self.change)) {
            let escrow = crate::config::decode_hex_exact("an order's escrow", &self.intent)?;
            let nothing = crate::flow_claim::cleared_at(state, &escrow).is_some_and(|c| c.share(self.side.flow(), self.limit) == 0);
            return Ok(if nothing { Stands::Nothing } else { Stands::Cleared });
        }
        let slot = slot.max(json_u64(&state["slot"])?);
        Ok(match window.iter().find(|o| o["intent"].as_str() == Some(&self.intent)) {
            Some(o) if !o["shut"].is_null() => Stands::Gone,
            // Until its last slot is over it can still be summed, and with another of the maker's.
            _ if slot > self.until => Stands::Gone,
            Some(_) => Stands::Rests(window.len()),
            None if self.waited => Stands::Unmet,
            None if now.saturating_sub(self.sent) < ON_ITS_WAY_S => Stands::Sent,
            None => Stands::Gone,
        })
    }
}

/// What the maker of a network's directory did, on its disk.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default)]
pub(super) struct Kept {
    pub(super) order: Option<Order>,
    /// Orders that were cleared and that it has not collected yet.
    pub(super) owed: Vec<Order>,
    /// The day that is counted, in days since 1970, what it took out of the payer's purse on it, and how many orders it placed.
    day: u64,
    pub(super) lamports: u64,
    pub(super) orders: u64,
    /// The batch that it last had itself paid for so that there is one, by how many Solana had settled, and when, in Unix seconds.
    pub(super) batch_asked: Option<(u64, u64)>,
}

impl Kept {
    fn file(dir: &Path) -> PathBuf {
        dir.join("demo-maker.json")
    }

    pub(super) fn load(dir: &Path) -> Result<Kept, String> {
        let file = Self::file(dir);
        match std::fs::read(&file) {
            // One that cannot be read may name an order that waits: another must not be sent.
            Ok(b) => serde_json::from_slice(&b).map_err(|e| format!("{}: {e}", file.display())),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(Kept::default()),
            Err(e) => Err(format!("{}: {e}", file.display())),
        }
    }

    pub(super) fn save(&self, dir: &Path) -> Result<(), String> {
        use std::os::unix::fs::OpenOptionsExt as _;
        let (file, new) = (Self::file(dir), dir.join("demo-maker.json.new"));
        let bytes = serde_json::to_vec_pretty(self).map_err(|e| e.to_string())?;
        // Made with its mode before anything is in it.
        File::options().create(true).truncate(false).write(true).mode(0o600).open(&new)
            .and_then(|_| crate::durable::replace(&file, &new, &bytes))
            .map_err(|e| format!("{}: {e}", file.display()))
    }

    /// The last order is over. What it was paid is to be collected, if its note was spent.
    pub(super) fn ended(&mut self, stands: Stands) {
        if matches!(stands, Stands::Cleared | Stands::Nothing)
            && let Some(o) = self.order.as_mut().filter(|o| !o.over)
        {
            o.over = true;
            self.owed.push(Order { sent: 0, ..o.clone() });
        }
    }

    /// Begin a new day's count, if it is one.
    pub(super) fn on(&mut self, now: u64) {
        if self.day != now / DAY {
            (self.day, self.lamports, self.orders) = (now / DAY, 0, 0);
        }
    }

    /// Whether it is to have a batch made now. `unsettled`: how many batches are certified and wait for Solana, as the network says. Those, and whatever is in the vault's queue, are batches enough.
    pub(super) fn wants_a_batch(&self, l1: &Vault, unsettled: Option<u64>, now: u64) -> bool {
        let rests = unsettled == Some(0) && l1.waiting.is_empty() && !l1.frozen && l1.freezes_after.is_some();
        rests && l1.slot.saturating_sub(l1.last_settled_slot) >= l1.lease / 2 && !self.batch_asked.is_some_and(|(seq, at)| seq == l1.seq && now.saturating_sub(at) < ON_ITS_WAY_S)
    }

    /// On which side the next order is, by how the last one ended.
    fn next_side(&self, stands: Option<Stands>) -> Side {
        match (&self.order, stands) {
            (Some(o), Some(Stands::Unmet | Stands::Nothing)) => o.side.other(),
            (Some(o), Some(Stands::Gone)) => o.side,
            _ => Side::SellTusd,
        }
    }
}

/// Whoever has this places the orders of the maker in `dir`; `None` while somebody else has it. The system gives it back when the process ends.
pub(super) fn alone(dir: &Path) -> Result<Option<File>, String> {
    let path = dir.join("demo-maker.lock");
    let f = File::options().create(true).truncate(false).write(true).open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    match f.try_lock() {
        Ok(()) => Ok(Some(f)),
        Err(std::fs::TryLockError::WouldBlock) => Ok(None),
        Err(std::fs::TryLockError::Error(e)) => Err(format!("{}: {e}", path.display())),
    }
}

/// What an order may take, of the payer's purse and of the day.
#[derive(Clone, Copy, Debug)]
pub(super) struct Limits {
    pub(super) lamports: u64,
    pub(super) orders: u64,
}

struct Keeper<'a> {
    args: &'a SeedDemoArgs,
    seeder: Seeder,
    limits: Limits,
    network: Value,
    /// The number of batches at the last look, and when that was.
    looked: Option<(u64, u64)>,
    /// What was said last, which is not said again.
    said: String,
}

impl Keeper<'_> {
    fn say(&mut self, what: String) {
        if self.said != what {
            self.seeder.say(format_args!("maker: {what}"));
            self.said = what;
        }
    }

    fn collect(&mut self, kept: &mut Kept) -> Result<(), String> {
        let done = self.seeder.collect(&self.args.dir, kept)?;
        if done > 0 {
            self.say(format!("it collected what {done} of its orders were paid"));
        }
        Ok(())
    }

    /// Have a batch made, if there was none for half of the vault's lease.
    fn keep_the_vault(&mut self, kept: &mut Kept, now: u64) -> Result<(), String> {
        let l1 = Vault::from(&self.seeder.l1.observe_vault()?);
        if !kept.wants_a_batch(&l1, self.seeder.ask("/status", None)?["certified_unsettled"].as_u64(), now) {
            return Ok(());
        }
        kept.batch_asked = Some((l1.seq, now));
        kept.save(&self.args.dir)?;
        self.seeder.faucet_pays_maker(&self.args.dir)?;
        self.say(format!("Solana had settled no batch for {} slots, and it asked for one: the vault's lease is {}", l1.slot.saturating_sub(l1.last_settled_slot), l1.lease));
        Ok(())
    }

    /// One look, and an order if there is none.
    fn turn(&mut self) -> Result<(), String> {
        let next = self.seeder.ask("/next", None)?;
        let (seq, slot, now) = (json_u64(&next["seq"])?, json_u64(&next["slot"])?, unix_s());
        if self.looked.is_some_and(|(s, at)| s == seq && now.saturating_sub(at) < LOOK_S) {
            return Ok(());
        }
        let dir = &self.args.dir;
        let state = self.seeder.ask("/state", None)?;
        let mut kept = Kept::load(dir)?;
        kept.on(now);
        // Before anything that a bound or a missing token can stop, and it stops nothing of that.
        if let Err(e) = self.keep_the_vault(&mut kept, now) {
            self.say(format!("a batch that keeps the vault alive may be due, and it is tried again: {e}"));
        }
        let stands = kept.order.as_ref().map(|o| o.stands(&state, slot, now)).transpose()?;
        match (stands, &mut kept.order) {
            (Some(Stands::Rests(all)), Some(o)) => {
                if !o.waited {
                    o.waited = true;
                    kept.save(dir)?;
                }
                self.looked = Some((seq, now));
                let side = kept.order.as_ref().map_or("", |o| o.side.name());
                self.say(format!("its order rests ({side}), {all} in the window"));
                return self.collect(&mut kept);
            }
            (Some(Stands::Sent), _) => return Ok(()),
            _ => {}
        }
        if let Some(s) = stands {
            kept.ended(s);
        }
        if kept.orders >= self.limits.orders {
            self.looked = Some((seq, now));
            kept.save(dir)?;
            self.collect(&mut kept)?;
            self.say(format!("BOUND REACHED: it placed {} orders today, as many as --most-orders-a-day allows, and places the next after midnight UTC. A visitor's private order waits for another visitor's until then", kept.orders));
            return Ok(());
        }
        let side = kept.next_side(stands);
        if let (Some(s), Some(o)) = (stands, &kept.order) {
            let how = match s {
                Stands::Cleared => "was cleared by a batch",
                Stands::Unmet | Stands::Nothing => "was in a sum that paid nobody, so whoever came was on its side",
                _ => "ran out, or was not opened",
            };
            let how = format!("its order ({}) {how}", o.side.name());
            self.say(how);
        }
        let holder = if self.seeder.m.genesis_credentials.as_ref().is_some_and(|c| c.gated_pool) { self.seeder.seed_credentials(dir, &self.network)?.1 } else { None };
        // A purchase takes SOL. Where the day has no more of it, a sale takes what the faucet gives.
        for side in [side, Side::SellTusd] {
            if let Some(p) = self.seeder.place(dir, &self.network, holder.as_ref(), &mut kept, Some(side), self.args.maker_lamports, self.limits)? {
                self.say(format!("placed order {} of today ({}): {}. The day took {} lamports of the payer's", kept.orders, p.side.name(), p.status, kept.lamports));
                self.looked = None;
                return Ok(());
            }
            self.say(format!("BOUND REACHED: a purchase needs more SOL than --most-lamports-a-day leaves: {} of {} lamports are taken today", kept.lamports, self.limits.lamports));
        }
        self.looked = Some((seq, now));
        Ok(())
    }
}

/// Keep the maker standing until the process is stopped. A network that takes no private orders is told so, and that is the end.
pub(super) fn keep(args: &SeedDemoArgs) -> Result<(), String> {
    let _alone = alone(&args.dir)?.ok_or("another process keeps the maker of this directory")?;
    let manifest = args.manifest.clone().unwrap_or_else(|| args.dir.join("network.toml"));
    let seeder = Seeder::open(&manifest, &args.payer_key, Duration::from_secs(args.patience_s))?;
    let limits = Limits { lamports: args.most_lamports_a_day, orders: args.most_orders_a_day };
    let mut k = Keeper { args, seeder, limits, network: Value::Null, looked: None, said: String::new() };
    let mut pause = LEAST_PAUSE;
    loop {
        let done = if k.network.is_null() {
            k.seeder.ask("/network", None).and_then(|n| {
                let state = k.seeder.ask("/state", None)?;
                Ok((super::no_flow(&n, &state), n))
            })
            .map(|(no, n)| {
                k.network = n;
                no
            })
        } else {
            k.turn().map(|()| None)
        };
        match done {
            Ok(Some(why)) => {
                k.say(format!("there is nothing to keep: {why}. No private order can be placed here, and this ends"));
                return Ok(());
            }
            Ok(None) => {
                pause = LEAST_PAUSE;
                std::thread::sleep(EVERY);
            }
            Err(e) => {
                k.say(format!("it is tried again: {e}"));
                std::thread::sleep(pause);
                pause = (pause * 2).min(MOST_PAUSE);
            }
        }
    }
}

#[cfg(test)]
#[path = "demo_maker_tests.rs"]
mod tests;
