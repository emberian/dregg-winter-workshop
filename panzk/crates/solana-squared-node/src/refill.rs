// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared refill`: the purses of those who settle, brought back to what `bootstrap` gave them.
//!
//! A payer, a producer and a prover each have the rent that a settlement lends to Solana, which comes back, and fees, which do not. This looks at each and pays it from the funder's key what its fees lack.
//! Rent that Solana has of it at the moment counts as its own. It is made to be run by a timer:
//!
//! * **In any 24 hours no more leaves the funder than `--most-lamports-a-day`**, whatever empties the purses. A payment has a line in the ledger, on the disk, before it is made. One that Solana refused
//!   gets its place in the day back by a second line; one that may have landed does not.
//! * **Where that or the funder is short**, first as many as possible get what settling and some hours of fees take ([`WORKS`]), those that lack least before the others, for a purse with less than the rent settles
//!   nothing. What is left then goes to whose fees end first.
//! * **The key that pays may do nothing else.** It is on a machine that runs, so one that may replace a program of the network is refused: whoever takes it would take the vault.
//! * **Whoever cannot settle for long is no secret**: the command of `--tell` gets one message about it a day, and this ends with an error.

use std::fmt;
use std::fs::{File, OpenOptions};
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use solana_address::Address as Pubkey;
use solana_keypair::Keypair;
use solana_signer::Signer as _;
use solana_system_interface::instruction::transfer;

use crate::bill::{hours, settler_fees};
use crate::config::{NetworkManifest, load_solana_keypair};
use crate::l1::{HttpRpc, L1Rpc, Unlanded, VaultClient, rpc_url, signed_tx};

const DAY: u64 = 86_400;
/// Hours of fees with which a settler is taken to work, or a third of a full purse if that is less.
const WORKS: u32 = 6;
/// Less than this is not worth a transaction.
const LEAST: u64 = 10_000_000;
/// The fee of a payment, and more.
const FEE: u64 = 10_000;
const UNITS: u32 = 1_000;
const PATIENCE: Duration = Duration::from_secs(30);

#[derive(Debug, clap::Args)]
pub struct Options {
    /// The directory `keygen` wrote: `network.toml` and `keys/`.
    #[arg(long)]
    pub dir: PathBuf,
    /// Pays for it: a key in hex or as the Solana CLI writes it, with no more on it than you would lose. A key that may replace one of the network's programs is refused.
    #[arg(long)]
    pub funder_key: PathBuf,
    /// Lamports that may leave the funder by this in any 24 hours.
    #[arg(long)]
    pub most_lamports_a_day: u64,
    /// Lamports that stay with the funder whatever happens.
    #[arg(long, default_value_t = 100_000_000)]
    pub leave_lamports: u64,
    /// Busy hours of fees that a purse has when it is full: the number that `bootstrap` was given.
    #[arg(long, default_value_t = crate::bill::PRODUCER_HOURS, value_parser = clap::value_parser!(u32).range(1..))]
    pub producer_hours: u32,
    /// What was paid, line by line (default: `refilled.txt` in the directory of the network). The day's limit goes by it, so it has to stay.
    #[arg(long)]
    pub ledger: Option<PathBuf>,
    /// Run this shell command with a message for a person on its standard input when a settler lacks what it takes to work: at most once a day.
    #[arg(long, value_name = "COMMAND")]
    pub tell: Option<String>,
    /// Pay. Without this it says what it would pay.
    #[arg(long)]
    pub execute: bool,
}

/// Somebody who settles, in lamports.
#[derive(Clone, Debug)]
struct Settler {
    name: String,
    to: Pubkey,
    /// With what Solana has of it as rent now.
    has: u64,
    /// The rent that it has to be able to lend.
    lent: u64,
    /// Its fees when its purse is full, and what a busy day takes of them.
    fees: u64,
    daily: u64,
}

impl Settler {
    fn full(&self) -> u64 {
        self.lent.saturating_add(self.fees)
    }

    /// What it has to have to work.
    fn works(&self) -> u64 {
        let some = u64::try_from(u128::from(self.daily) * u128::from(WORKS) / 24).unwrap_or(u64::MAX);
        self.lent.saturating_add(some.min(self.fees / 3))
    }

    fn lasts(&self, has: u64) -> u64 {
        hours(has.saturating_sub(self.lent), self.daily.max(1))
    }
}

/// What each is paid out of `can`, from which a fee for each payment goes too.
fn plan(all: &[Settler], mut can: u64) -> Vec<u64> {
    let mut pays = vec![0u64; all.len()];
    let mut give = |pays: &mut Vec<u64>, i: usize, wants: u64, whole: bool| {
        // One payment has one fee, whichever round it grows in.
        let fee = if pays[i] == 0 { FEE } else { 0 };
        let n = wants.min(can.saturating_sub(fee));
        if n > 0 && (n == wants || !whole && (n >= LEAST || pays[i] > 0)) {
            pays[i] += n;
            can -= n + fee;
        }
    };
    let mut stopped: Vec<(u64, usize)> = all.iter().enumerate().filter(|(_, s)| s.has < s.works()).map(|(i, s)| (s.works() - s.has, i)).collect();
    stopped.sort_unstable();
    for (lacks, i) in stopped {
        give(&mut pays, i, lacks, true);
    }
    // Who still does not work gets no part of it: with less than the rent it settles nothing.
    let mut work: Vec<(u64, usize)> = all.iter().enumerate().filter(|(i, s)| s.has + pays[*i] >= s.works()).map(|(i, s)| (s.lasts(s.has + pays[i]), i)).collect();
    work.sort_unstable();
    for (_, i) in work {
        let lacks = all[i].full().saturating_sub(all[i].has + pays[i]);
        if pays[i] > 0 || lacks >= LEAST {
            give(&mut pays, i, lacks, false);
        }
    }
    pays
}

fn now() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs())
}

/// What was paid: a line each with its Unix time, `paid`, the lamports and the address, `back` and the same for one that Solana refused, and `told`.
struct Ledger {
    file: File,
    path: PathBuf,
    /// Of the last 24 hours. `back` is less than nothing.
    paid: i128,
    told: Option<u64>,
}

impl Ledger {
    /// Whoever has it open is alone with it.
    fn open(path: &Path, at: u64) -> Result<Self, String> {
        let no = |e: std::io::Error| format!("{}: {e}", path.display());
        let mut file = OpenOptions::new().read(true).append(true).create(true).open(path).map_err(no)?;
        file.try_lock().map_err(|e| format!("{}: another refill has it: {e}", path.display()))?;
        let mut text = String::new();
        file.read_to_string(&mut text).map_err(no)?;
        // A payment is made when its line is whole and on the disk. A line without its end was being written when the machine stopped, and it is ended, so that the next one is not a part of it.
        let whole = text.rfind('\n').map_or(0, |i| i + 1);
        if whole < text.len() {
            file.write_all(b" torn\n").and_then(|()| file.sync_all()).map_err(no)?;
        }
        let (mut paid, mut told) = (0i128, None);
        for (n, line) in text[..whole].lines().enumerate() {
            let words: Vec<&str> = line.split(' ').collect();
            let unknown = || format!("{}: line {} is not one of its own, and the day's limit goes by them: {line:?}", path.display(), n + 1);
            if words.last() == Some(&"torn") {
                continue;
            }
            let when: u64 = words[0].parse().map_err(|_| unknown())?;
            // A line from later than now is of a clock that was set back, and counts.
            let lately = when.saturating_add(DAY) > at;
            match words[1..] {
                [what @ ("paid" | "back"), lamports, _] => {
                    let lamports: u64 = lamports.parse().map_err(|_| unknown())?;
                    paid += if !lately { 0 } else if what == "paid" { i128::from(lamports) } else { -i128::from(lamports) };
                }
                ["told"] => told = Some(when),
                _ => return Err(unknown()),
            }
        }
        Ok(Self { file, path: path.into(), paid, told })
    }

    fn line(&mut self, what: impl fmt::Display) -> Result<(), String> {
        self.file.write_all(format!("{} {what}\n", now()).as_bytes()).and_then(|()| self.file.sync_all()).map_err(|e| format!("{}: {e}", self.path.display()))
    }

    fn pays(&mut self, lamports: u64, to: &Pubkey) -> Result<(), String> {
        self.paid += i128::from(lamports);
        self.line(format_args!("paid {lamports} {to}"))
    }

    fn has_back(&mut self, lamports: u64, to: &Pubkey) -> Result<(), String> {
        self.paid -= i128::from(lamports);
        self.line(format_args!("back {lamports} {to}"))
    }

    fn left(&self, a_day: u64) -> u64 {
        u64::try_from((i128::from(a_day) - self.paid.max(0)).max(0)).unwrap_or(0)
    }
}

fn sol(lamports: u64) -> String {
    format!("{}.{:03}", lamports / 1_000_000_000, lamports % 1_000_000_000 / 1_000_000)
}

/// Refuse a key that may replace a program of the network.
fn holds_no_program<R: L1Rpc>(l1: &VaultClient<R>, m: &NetworkManifest, key: &Pubkey) -> Result<(), String> {
    let mut ids = vec![m.program_id()?];
    ids.extend(m.trampoline_program_id()?);
    ids.extend(crate::vault_program::beside(m)?.iter().map(|b| b.id));
    ids.extend(crate::vault_program::notes_verifier(m)?);
    for id in ids.into_iter().map(Pubkey::new_from_array) {
        if l1.account(&id)?.is_some() && l1.replaced_by(&id)? == Some(*key) {
            return Err(format!("{key} may replace the network's program {id}, and with it take everything in the vault. Such a key is on no machine that runs: give refill one of its own, with a few SOL on it"));
        }
    }
    Ok(())
}

/// Those of the network in `dir` who settle, and what each has.
fn settlers<R: L1Rpc>(rpc: &Arc<R>, m: &NetworkManifest, dir: &Path, full: u32) -> Result<Vec<Settler>, String> {
    let keys = dir.join("keys");
    let mut names: Vec<(String, String, Option<usize>)> = vec![("payer".into(), "payer.key".into(), Some(0))];
    names.extend((1..m.producers.as_ref().map_or(0, |p| p.list.len())).map(|i| (format!("producer {i}"), format!("producer-{i}.key"), Some(i))));
    names.extend((0..).map(|j| (format!("prover {j}"), format!("prover-{j}.key"), None)).take_while(|n| keys.join(&n.1).exists()));
    names
        .into_iter()
        .map(|(name, file, place)| {
            let key = Arc::new(load_solana_keypair(keys.join(file))?);
            let to = key.pubkey();
            let l1 = VaultClient::new(rpc.clone(), m, Some(key), None)?;
            let (liquid, held) = l1.settler_funds()?;
            let (fees, daily) = settler_fees(m, place, full);
            Ok(Settler { name, to, has: liquid.saturating_add(held), lent: l1.needs_to_settle(&m.execution)?, fees, daily })
        })
        .collect()
}

pub fn run(o: &Options) -> Result<(), String> {
    let m = NetworkManifest::load(o.dir.join("network.toml"))?;
    refill(&Arc::new(HttpRpc::new(rpc_url(&m))), &m, o, &mut |line| println!("{line}"))
}

/// The whole of it, on the L1 of `rpc`.
fn refill<R: L1Rpc>(rpc: &Arc<R>, m: &NetworkManifest, o: &Options, say: &mut dyn FnMut(String)) -> Result<(), String> {
    let mut ledger = Ledger::open(o.ledger.as_ref().unwrap_or(&o.dir.join("refilled.txt")), now())?;
    let funder = load_solana_keypair(&o.funder_key)?;
    holds_no_program(&VaultClient::new(rpc.clone(), m, None, None)?, m, &funder.pubkey())?;
    let mut all = settlers(rpc, m, &o.dir, o.producer_hours)?;
    if let Some(s) = all.iter().find(|s| s.to == funder.pubkey()) {
        return Err(format!("the funder is the network's own {}: it cannot fill the others", s.name));
    }
    let has = || Ok::<u64, String>(rpc.accounts(&[funder.pubkey()])?.pop().flatten().map_or(0, |a| a.lamports));
    let (mut funds, today) = (has()?.saturating_sub(o.leave_lamports), ledger.left(o.most_lamports_a_day));
    let pays = plan(&all, funds.min(today));
    let mut failed = vec![];
    for (s, &n) in all.iter_mut().zip(&pays) {
        say(format!("{:<12} {} has {} SOL of {}, {} hours of fees{}", s.name, s.to, sol(s.has), sol(s.full()), s.lasts(s.has), if n > 0 { format!(": gets {}", sol(n)) } else { String::new() }));
        if n == 0 || !o.execute {
            continue;
        }
        ledger.pays(n + FEE, &s.to)?;
        let sent = rpc.latest_blockhash().map_err(Unlanded::Expired).and_then(|b| rpc.submit(&signed_tx(&[transfer(&funder.pubkey(), &s.to, n)], &[&funder], UNITS, b).map_err(Unlanded::Refused)?));
        match sent {
            Ok(_) => s.has += n,
            Err(Unlanded::Refused(e) | Unlanded::Expired(e)) => {
                ledger.has_back(n + FEE, &s.to)?;
                failed.push(format!("{} was not paid: {e}", s.name));
            }
            Err(Unlanded::Unanswered(e)) => failed.push(format!("{} may have been paid, or may yet be, and it counts for the day: {e}", s.name)),
        }
    }
    if !o.execute {
        say(format!("together {} SOL. The funder {} can give {}, and {} are left of today's limit. Nothing was paid: --execute pays", sol(pays.iter().sum()), funder.pubkey(), sol(funds), sol(today)));
        return Ok(());
    }
    funds = has()?.saturating_sub(o.leave_lamports);
    let stopped: Vec<&Settler> = all.iter().filter(|s| s.has < s.works()).collect();
    let lacks: u64 = all.iter().map(|s| s.full().saturating_sub(s.has)).sum();
    say(format!("paid {} SOL. The funder {} can give {} more, and all purses together lack {}", sol(all.iter().zip(&pays).map(|(_, n)| n).sum()), funder.pubkey(), sol(funds), sol(lacks)));
    if stopped.is_empty() && failed.is_empty() {
        return Ok(());
    }
    let why = if stopped.is_empty() {
        "Solana did not take a payment to a settler.".into()
    } else if lacks > funds {
        format!("{} of {} settlers are short of fees or of the rent that they lend, and the funder is short: it can give {} SOL and {} are lacking.", stopped.len(), all.len(), sol(funds), sol(lacks))
    } else {
        // A limit may also be less than what the first of them needs, and then waiting for tomorrow does not help.
        let (least, left) = (stopped.iter().map(|s| s.works() - s.has).min().unwrap_or(0), ledger.left(o.most_lamports_a_day));
        let never = if least + FEE > o.most_lamports_a_day { " That is more than a whole day's limit: raise it, or pay by hand." } else { "" };
        format!("{} of {} settlers are short of fees or of the rent that they lend. The least that one of them needs is {} SOL, and {} are left of today's limit.{never}", stopped.len(), all.len(), sol(least), sol(left))
    };
    let mut text = format!("{} is in trouble. {why}\n", m.name);
    text += &format!("In detail: the funder is {}. ", funder.pubkey());
    text += &stopped.iter().map(|s| format!("{} {} has {} SOL of {}", s.name, s.to, sol(s.has), sol(s.full()))).chain(failed).collect::<Vec<_>>().join(". ");
    text.push('\n');
    if let Some(c) = &o.tell
        && ledger.told.is_none_or(|t| t.saturating_add(DAY) <= now())
    {
        match crate::watch::told_by(c, &text, PATIENCE) {
            Ok(()) => ledger.line("told")?,
            Err(e) => say(format!("NOBODY WAS TOLD: the command of --tell failed: {e}")),
        }
    }
    Err(text)
}

#[cfg(test)]
#[path = "refill_tests.rs"]
mod tests;
