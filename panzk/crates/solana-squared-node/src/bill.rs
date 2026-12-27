// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a network costs on the cluster it is for, before anybody pays: `solana-squared bootstrap --dry-run`.
//!
//! [`crate::bootstrap`] pays by this list and by no other, so what is printed is what is paid. Most of it is rent, which Solana gives back for an account that is closed.

use std::fmt;
use std::path::Path;

use solana_address::Address as Pubkey;
use solana_keypair::Keypair;
use solana_signer::Signer as _;

use crate::cli::{KEY_FILES, ROOT_FILES};
use crate::config::{NetworkManifest, load_solana_keypair};
use crate::l1::{L1Adapter as _, L1Rpc, VaultClient};

/// What the operator, the authority, the watchtower and whoever settles have for fees, the token's accounts, the vault's and a stake's, and the rent of a batch's record or an answer to a lapsed lease.
const FEES_OF_ONE: u64 = 200_000_000;
/// What the payer has for the fees of the batches that it settles. They are some 0.33 SOL a day at the most that strangers can make it settle for nothing.
const FEES_OF_THE_PAYER: u64 = 1_000_000_000;
/// What the funder pays Solana for the transactions that fill the purses, and more.
pub(crate) const FEES: u64 = 5_000_000;
/// Bytes of a program's two accounts beside its own: the one at its address, and what is before it in the other.
const PROGRAM_LEN: usize = 36;
const CIRCUITS: &str = "sealed circuits of private notes";
const PROGRAM_DATA_HEAD: usize = 45;

/// Budget for a busy day, without relying on idle savings. The observed
/// high end was 1.083 million lamports per proof. Allow for the stake
/// certificate too. A fast L1 slot is 200 ms, one draw in forty wins.
/// Contention, priority fees and settling for a missing peer can cost more.
fn share_per_day(stakes: &[u64], i: usize, slot_len: u64) -> Option<u64> {
    let stake = u128::from(*stakes.get(i)?);
    let total = stakes.iter().map(|&s| u128::from(s)).sum::<u128>();
    if stake == 0 || slot_len == 0 {
        return None;
    }
    let blocks = 432_000u128.div_ceil(40 * u128::from(slot_len));
    Some((blocks * 1_125_000 * stake).div_ceil(total) as u64)
}

pub(crate) fn fees_per_day(m: &NetworkManifest, i: usize) -> Option<u64> {
    if m.custody.is_some() || !matches!(m.execution, crate::config::L1ExecutionKind::L1ZkProof { .. }) {
        return None;
    }
    share_per_day(&m.stakes(), i, m.slot_len)
}

pub(crate) const PRODUCER_HOURS: u32 = 36;

/// The fees that `bootstrap` gives a settler for so many busy hours, and what it is taken to spend of them in a day: the producer at `place`, or a prover without one.
pub(crate) fn settler_fees(m: &NetworkManifest, place: Option<usize>, hours: u32) -> (u64, u64) {
    match place.map(|i| (i, fees_per_day(m, i))) {
        Some((_, Some(daily))) => (fee_budget(daily, hours), daily),
        Some((0, None)) => (FEES_OF_THE_PAYER, FEES_OF_THE_PAYER / 3),
        _ => (FEES_OF_ONE, FEES_OF_ONE),
    }
}

fn fee_budget(daily: u64, hours: u32) -> u64 {
    // At most 10,800 draws per day for the whole network at slot_len = 1.
    ((u128::from(daily) * u128::from(hours)).div_ceil(24) as u64).max(FEES_OF_ONE)
}

pub(crate) fn hours(fees: u64, daily: u64) -> u64 {
    (u128::from(fees) * 24 / u128::from(daily)).min(u128::from(u64::MAX)) as u64
}

#[test]
fn idle_purses_cover_a_busy_day_by_stake() {
    let stakes = [30, 25, 20, 15, 10];
    let daily = |i| share_per_day(&stakes, i, 2).unwrap();
    assert_eq!((0..5).map(daily).sum::<u64>(), 5_400 * 1_125_000);
    assert_eq!(daily(0), daily(4) * 3);
    assert_eq!(hours(fee_budget(daily(1), PRODUCER_HOURS), daily(1)), 36);
    assert_eq!(hours(fee_budget(daily(1), 12), daily(1)), 12);
    assert_eq!(fee_budget(1, 1), FEES_OF_ONE);
    assert_eq!(hours(daily(1), daily(1)), 24);
    assert_eq!(hours(daily(1) / 4, daily(1)), 6);
    assert_eq!(hours(0, daily(4)), 0);
    assert_eq!(share_per_day(&stakes, 1, 4), Some(daily(1) / 2));
    assert_eq!(share_per_day(&[u64::MAX], 0, 1), Some(10_800 * 1_125_000));
}

/// A part of what a key is given: what for, and how it comes back when the network ends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Part {
    pub what: String,
    pub lamports: u64,
    pub back: &'static str,
}

/// A key that is brought up to the sum of its parts.
#[derive(Clone, Debug)]
pub struct Purse {
    pub whose: String,
    pub to: Pubkey,
    pub has: u64,
    pub parts: Vec<Part>,
    /// What it has only until the circuits are sealed, and gives back to the funder then.
    pub lent: u64,
}

impl Purse {
    pub fn lamports(&self) -> Result<u64, String> {
        sum(self.parts.iter().map(|p| p.lamports))
    }

    pub fn lacks(&self) -> Result<u64, String> {
        Ok(self.lamports()?.saturating_sub(self.has))
    }
}

/// A program that the network needs on its cluster, which is deployed before the vault is opened.
#[derive(Clone, Debug)]
pub struct Program {
    pub name: String,
    pub id: Pubkey,
    /// The rent it is still to be given: nothing for one that is there, and why it is not known.
    pub lacks: Result<u64, String>,
    pub there: bool,
    /// What is there is not the file that this release would deploy.
    pub other: bool,
}

#[derive(Clone, Debug)]
pub struct Bill {
    pub programs: Vec<Program>,
    pub purses: Vec<Purse>,
    /// The circuits of private notes that are sealed already: which, where, and who may close the account. `None` is nobody.
    pub sealed: Vec<(&'static str, Pubkey, Option<Pubkey>)>,
    /// The rent of a million bytes more.
    pub megabyte: u64,
}

fn sum(all: impl IntoIterator<Item = u64>) -> Result<u64, String> {
    all.into_iter().try_fold(0u64, u64::checked_add).ok_or_else(|| "more lamports than there are".into())
}

fn part(what: impl Into<String>, lamports: u64, back: &'static str) -> Part {
    Part { what: what.into(), lamports, back }
}

pub(crate) fn words(path: &Path) -> Result<Vec<u64>, String> {
    let b = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let (w, rest) = b.as_chunks::<8>();
    if rest.is_empty() { Ok(w.iter().map(|w| u64::from_le_bytes(*w)).collect()) } else { Err(format!("{}: not whole words", path.display())) }
}

/// What the pool, the genesis markets and an agent begin with, which the payer deposits.
pub(crate) fn begins(m: &NetworkManifest) -> Result<Vec<([u8; 50], u64)>, String> {
    let mut all = m.genesis_pool.as_ref().map(|p| p.deposits()).transpose()?.unwrap_or_default();
    for (to, lamports) in m.genesis_markets.as_ref().map(crate::markets::MarketsConfig::deposits).transpose()?.into_iter().flatten() {
        all.push((panzk_zkvm::solana_squared::solana_key(&to), lamports));
    }
    if let Some((to, lamports)) = m.genesis_agent.as_ref().map(|a| a.deposit()).transpose()? {
        all.push((panzk_zkvm::solana_squared::solana_key(&to), lamports));
    }
    Ok(all)
}

/// The network's programs, and the file of each that is not there yet, whose length its rent goes by.
fn programs<R: L1Rpc>(l1: &VaultClient<R>, m: &NetworkManifest) -> Result<Vec<Program>, String> {
    type File = Result<Option<Vec<u8>>, String>;
    let named = |var: &str| -> File { std::env::var_os(var).filter(|s| !s.is_empty()).map(|p| std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))).transpose() };
    let mut all: Vec<(String, [u8; 32], File, &str)> = vec![];
    let vault = "SOLANA_SQUARED_SBF_SO";
    if m.custody.is_some() {
        all.push(("the vault".into(), m.program_id()?, Ok(Some(crate::vault_program::LEAN.to_vec())), vault));
        all.extend(crate::vault_program::beside(m)?.into_iter().map(|b| (b.name().to_string(), b.id, b.load().map(Some), b.var)));
    } else {
        all.push(("the vault".into(), m.program_id()?, named(vault), vault));
        if let Some(id) = m.trampoline_program_id()? {
            all.push(("the trampoline".into(), id, crate::vault_program::trampoline_of(None), crate::vault_program::TRAMPOLINE_SO_ENV));
        }
    }
    if let Some(id) = crate::vault_program::notes_verifier(m)? {
        all.push(("the verifier of private notes".into(), id, named("DSIG_SOLANA_SBF_SO"), "DSIG_SOLANA_SBF_SO"));
    }
    all.into_iter()
        .map(|(name, id, file, var)| {
            let id = Pubkey::new_from_array(id);
            let there = l1.account(&id)?.is_some_and(|a| a.executable);
            let other = there && file.as_ref().is_ok_and(|f| f.is_some()) && !l1.program_bytes(&id)?.starts_with(file.as_ref().ok().and_then(|f| f.as_deref()).unwrap_or_default());
            let of = |so: Vec<u8>| Ok(l1.rpc.rent_exempt_minimum(PROGRAM_LEN)? + l1.rpc.rent_exempt_minimum(PROGRAM_DATA_HEAD + so.len())?);
            let lacks = if there { Ok(0) } else { file.and_then(|f| f.ok_or_else(|| format!("its size is not known: name its file in ${var}"))).and_then(of) };
            Ok(Program { name, id, lacks, there, other })
        })
        .collect()
}

impl Bill {
    /// Of the network in `dir`, for a client `l1` of its payer. `sealer` is the key of the manifest's sealer, which seals what is not there yet; without it the payer and the
    /// authority do. `at_least` is what the payer is brought up to beside what it deposits, if its parts come to less, and `faucet` what the faucet's key is.
    pub fn of<R: L1Rpc>(l1: &VaultClient<R>, m: &NetworkManifest, dir: &Path, sealer: Option<&Keypair>, at_least: u64, faucet: u64) -> Result<Self, String> {
        Self::for_hours(l1, m, dir, sealer, at_least, faucet, PRODUCER_HOURS)
    }

    pub(crate) fn for_hours<R: L1Rpc>(l1: &VaultClient<R>, m: &NetworkManifest, dir: &Path, sealer: Option<&Keypair>, at_least: u64, faucet: u64, target: u32) -> Result<Self, String> {
        const SWEPT: &str = "what is left of it, by `solana-squared sweep`";
        const LENT: &str = "within the minute of each settlement, to the same key, and from there by a transfer";
        const CLOSED: &str = "when the key that sealed them closes their accounts, after the network has ended";
        if let Some(k) = sealer.filter(|k| m.sealer().ok().flatten() != Some(k.pubkey().to_bytes())) {
            return Err(format!("{} is not the sealer that the manifest names", k.pubkey()));
        }
        let keys = dir.join("keys");
        let key = |name: &str| load_solana_keypair(keys.join(name));
        let has = |to: &Pubkey| l1.balance(&to.to_bytes());
        let purse = |whose: &str, to: Pubkey, parts: Vec<Part>| Ok::<_, String>(Purse { whose: whose.into(), to, has: has(&to)?, parts, lent: 0 });
        let fees = || part("fees and small accounts", FEES_OF_ONE, SWEPT);
        // A prover settles when the sequencer is gone, and a producer its own batches.
        let lent = l1.needs_to_settle(&m.execution)?;
        let settles = || vec![fees(), part("lent to Solana while it settles a batch", lent, LENT)];

        let producer = |i: usize, fallback: Part| {
            let Some(daily) = fees_per_day(m, i) else { return fallback };
            let budget = fee_budget(daily, target);
            part(format!("producer {i} fees at {} SOL per busy day, about {} hours", sol(daily), hours(budget, daily)), budget, SWEPT)
        };
        let mut of_payer = vec![producer(0, part("fees of the batches it settles", FEES_OF_THE_PAYER, SWEPT)), part("lent to Solana while it settles a batch", lent, LENT)];
        let (mut of_sealer, mut of_authority) = (vec![], vec![fees()]);
        if m.custody.is_none() {
            let (mut rent, mut bytes) = (0, 0);
            for (_, files) in m.execution.keys()?.into_iter().zip([KEY_FILES, ROOT_FILES]) {
                for f in files {
                    let w = words(&dir.join(f))?;
                    let cost = l1.key_cost(&w)?;
                    (rent, bytes) = (rent + cost, bytes + if cost > 0 { 8 * w.len() } else { 0 });
                }
            }
            if rent > 0 {
                let by = if sealer.is_some() { &mut of_sealer } else { &mut of_payer };
                by.push(part(format!("sealed keys of the batches' proofs, {bytes} bytes"), rent, CLOSED));
            }
            let (circuits, lent) = l1.circuits_cost(m)?;
            let by = if sealer.is_some() { &mut of_sealer } else { &mut of_authority };
            if circuits > 0 {
                by.push(part(CIRCUITS, circuits, CLOSED));
                by.push(part("lent to Solana while they are sealed, one after another", lent, "when the last is sealed: `bootstrap` gives it back to the funder before it pays those who settle"));
            }
        }
        let short = at_least.saturating_sub(sum(of_payer.iter().map(|p| p.lamports))?);
        if short > 0 {
            of_payer.push(part("more, by --payer-lamports", short, SWEPT));
        }
        // The queue of a vault that is open has some of them already.
        let taken = l1.observe_vault().ok().map_or(0, |s| s.deposits_total_count);
        let first = sum(begins(m)?.iter().skip(taken as usize).map(|d| d.1))?;
        if first > 0 {
            of_payer.push(part("what the ledger's pool and accounts begin with", first, "not by itself: it is the ledger's"));
        }

        let of_sealing = |mut p: Purse| {
            p.lent = p.parts.iter().filter(|x| x.what.starts_with("lent to Solana while they are sealed")).map(|x| x.lamports).sum();
            p
        };
        let mut purses = vec![
            purse("payer", key("payer.key")?.pubkey(), of_payer)?,
            purse("operator", key("operator.key")?.pubkey(), vec![fees()])?,
            of_sealing(purse("authority", key("authority.key")?.pubkey(), of_authority)?),
            purse("watchtower", Pubkey::new_from_array(m.finder_pubkey()?), vec![fees()])?,
        ];
        if let Some(k) = sealer.filter(|_| !of_sealer.is_empty()) {
            of_sealer.push(part("fees", FEES_OF_ONE, SWEPT));
            purses.push(of_sealing(purse("sealer", k.pubkey(), of_sealer)?));
        }
        for j in 0.. {
            let name = format!("prover-{j}.key");
            if !keys.join(&name).exists() {
                break;
            }
            purses.push(purse(&format!("prover {j}"), key(&name)?.pubkey(), settles())?);
        }
        for i in 1..m.producers.as_ref().map_or(0, |p| p.list.len()) {
            let mut parts = settles();
            parts[0] = producer(i, fees());
            purses.push(purse(&format!("producer {i}"), key(&format!("producer-{i}.key"))?.pubkey(), parts)?);
        }
        purses.push(purse("faucet", key("faucet.key")?.pubkey(), vec![part("what `solana-squared faucet` gives away", faucet, SWEPT)])?);
        let rent = |n| l1.rpc.rent_exempt_minimum(n);
        let sealed = if m.custody.is_none() { l1.circuits_there(m)? } else { vec![] };
        Ok(Self { programs: programs(l1, m)?, purses, sealed, megabyte: rent(1_000_000)?.saturating_sub(rent(0)?) })
    }

    /// What `bootstrap` takes from the funder, and what of it the funder has to have for the sealing alone and has back after it. The keys that seal are paid first, so where all the others take more than
    /// the sealing lends, nothing is asked for it.
    pub fn takes(&self) -> Result<(u64, u64), String> {
        let (mut stays, mut others, mut lent) = (FEES, 0, 0);
        for p in &self.purses {
            // What a key has already it is not given, nor asked to give back.
            let (lacks, gives) = (p.lacks()?, p.lent.min(p.lacks()?));
            stays = sum([stays, lacks - gives])?;
            lent = sum([lent, gives])?;
            others = sum([others, if p.lent == 0 { lacks } else { 0 }])?;
        }
        Ok((stays, lent.saturating_sub(others)))
    }

    /// What the funder has to have.
    pub fn lacks(&self) -> Result<u64, String> {
        let (stays, more) = self.takes()?;
        sum([stays, more])
    }

    /// The same with the rent of the programs that are not there, as far as that is known.
    pub fn with_programs(&self) -> Result<u64, String> {
        sum(self.programs.iter().filter_map(|p| p.lacks.as_ref().ok().copied()).chain([self.lacks()?]))
    }

    /// An error where the funder cannot pay all of it. One that runs dry in between leaves some purses full and no vault.
    pub fn is_paid_by(&self, funder: &Keypair, has: u64) -> Result<(), String> {
        let lacks = self.lacks()?;
        if has < lacks { Err(format!("the funder {} has {has} lamports and this network's purses lack {lacks}: nobody was paid. `--dry-run` says what for", funder.pubkey())) } else { Ok(()) }
    }
}

/// Lamports as SOL, rounded up, so that no sum that is printed is too little.
fn sol(lamports: u64) -> String {
    let n = lamports.div_ceil(10_000);
    format!("{}.{:05}", n / 100_000, n % 100_000)
}

impl fmt::Display for Bill {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let bad = |_| fmt::Error;
        writeln!(f, "a megabyte of accounts is {} SOL on this cluster", sol(self.megabyte))?;
        writeln!(f, "\nprograms, before `bootstrap`; `solana program close` gives their rent back to who may replace them, when their vault owes nobody any more")?;
        for p in &self.programs {
            match &p.lacks {
                Ok(_) if p.there => writeln!(f, "{:>12}  {} {} is there{}", sol(0), p.name, p.id, if p.other { ", and is not the file that is named here for it" } else { "" })?,
                Ok(n) => writeln!(f, "{:>12}  {} {}", sol(*n), p.name, p.id)?,
                Err(e) => writeln!(f, "{:>12}  {} {}: {e}", "?", p.name, p.id)?,
            }
        }
        for (what, at, by) in &self.sealed {
            let by = by.map_or("nobody can close it".to_string(), |k| format!("{k} can close it, and then nobody settles a batch with {what} until it is sealed again"));
            writeln!(f, "{:>12}  the circuit of {what} is there, at {at}: {by}", sol(0))?;
        }
        for p in &self.purses {
            writeln!(f, "\n{} {} is to have {}, has {} and gets {}", p.whose, p.to, sol(p.lamports().map_err(bad)?), sol(p.has), sol(p.lacks().map_err(bad)?))?;
            for x in p.parts.iter().filter(|x| x.lamports > 0) {
                writeln!(f, "{:>12}  {}\n{:14}comes back: {}", sol(x.lamports), x.what, "", x.back)?;
            }
        }
        let (stays, more) = self.takes().map_err(bad)?;
        writeln!(f, "\n{:>12}  `bootstrap` takes this from the funder", sol(stays))?;
        if more > 0 {
            writeln!(f, "{:>12}  and this until the circuits are sealed", sol(more))?;
        }
        let unknown = if self.programs.iter().any(|p| p.lacks.is_err()) { ", and the programs whose size is not known" } else { "" };
        write!(f, "{:>12}  with the programs that are not there yet{unknown}", sol(self.with_programs().map_err(bad)?))
    }
}
