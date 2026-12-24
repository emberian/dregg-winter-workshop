// SPDX-License-Identifier: AGPL-3.0-or-later
//! The network a registered-inference market process runs on.
//!
//! One description selects the deployment identity (the Pool5 scope and the
//! quote asset), the clock, the schedule, the operator roster and the ledger
//! directory. The buyer, the operator, the funding peer and the payout host all
//! read the same description, so another network is other values and no other
//! code. The one network that this market runs on today is a workstation: the
//! Pool5 programs that `settlement` on a cluster needs were closed on Devnet on
//! 2026-12-22 (`docs/notes/devnet-reclaim-2026-12-22.md`), and `devnet.json`
//! beside it describes Solana² and has no `market`.
//!
//! The description is the `market` object of the JSON file named by
//! `DREGG_NETWORK` (see `dreggference/web/ops/network/local.json`),
//! read through [`crate::network::Description`], which also owns the `${NAME}`
//! references of its path values and the `market.model` key.
//! Without that variable the process runs [`Deployment::workshop`], the local
//! workshop network. There is no other default: a description that cannot be
//! read or does not validate is an error.
//!
//! # Time
//!
//! Every slot a market record carries comes from [`MarketClock`]:
//!
//! * `{"manual": N}` stays at slot `N` until the host is told a later slot
//!   ([`MarketClock::tell`], which `market-node timeout ORDER .. SLOT ..` does).
//! * `{"solana": {"refresh_ms": M}}` follows the confirmed slot of the cluster in
//!   the top-level `solana.rpc`, after checking that cluster's genesis hash
//!   against `solana.genesis`.
//!
//! [`Schedule`] turns one clock reading into the slots the signed records carry.
//! An operator's offer is `ready_at` its own current slot; a buyer accepts it
//! within `skew_slots` of the buyer's clock. The reservation must reach the
//! operator before `ready_at + activation_slots`. The tender `deadline`, which is
//! also the channel `expiry_slot`, is `now + horizon_slots` read once by the buyer
//! when it writes the tender. Later checks compare against the value in the
//! signed tender or terms and never recompute it from a later clock reading.
//!
//! Two parties that read the same cluster through different RPC nodes can
//! disagree by a few slots. `skew_slots` is the stated bound on that
//! disagreement, and [`Schedule`] is the only place that applies it.

use crate::chain::{ChainClient, RpcChainClient};
use crate::network::Description;
use crate::slot_clock::SlotClock;
use dreggference_wire::pool5::pool5_scope;
use serde::Deserialize;
use solana_address::Address;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::Duration;

/// The ordered local ledger directory. A description supplies it; the built-in
/// workshop network reads it from the environment as the workshop scripts set it.
pub const LEDGER_ENV: &str = "DREGG_MARKET_ROOT";
/// Longest lease a tender can ask for (`POOL5_PAYWORD_DEFAULT_MAX_STEPS`).
const MAX_TICKS: u64 = dreggference_wire::pool5_payword::POOL5_PAYWORD_DEFAULT_MAX_STEPS as u64;

type Word = [u8; 32];

/// Slots between the events of one purchase.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Schedule {
    /// The accepted reservation must reach the operator, funded, fewer than this
    /// many slots after the offer's `ready_at`.
    pub activation_slots: u64,
    /// Slots an operator allows per verified step.
    pub slots_per_tick: u64,
    /// The tender deadline and channel expiry lie this many slots after the
    /// buyer's clock at tender time.
    pub horizon_slots: u64,
    /// Largest disagreement tolerated between two parties' clocks.
    pub skew_slots: u64,
}

impl Schedule {
    fn validate(&self) -> Result<(), String> {
        let service = MAX_TICKS
            .checked_mul(self.slots_per_tick)
            .and_then(|s| s.checked_add(self.activation_slots))
            .and_then(|s| s.checked_add(self.skew_slots));
        if self.activation_slots == 0
            || self.slots_per_tick == 0
            || self.skew_slots >= self.activation_slots
            || service.is_none_or(|needed| needed >= self.horizon_slots)
        {
            return Err(
                "market schedule: need skew < activation and activation + skew + 16 ticks < horizon"
                    .into(),
            );
        }
        Ok(())
    }

    /// The tender deadline and channel expiry for a tender written at `now`.
    pub fn deadline(&self, now: u64) -> Result<u64, String> {
        now.checked_add(self.horizon_slots)
            .ok_or_else(|| "market deadline overflows the slot range".into())
    }

    /// The buyer's slot when it wrote a tender with this `deadline`. The buyer's
    /// own order authority starts at this slot, so a reopened order rebuilds it
    /// from the signed terms alone.
    pub fn tender_slot(&self, deadline: u64) -> Result<u64, String> {
        deadline
            .checked_sub(self.horizon_slots)
            .ok_or_else(|| "deadline precedes this network's horizon".into())
    }

    /// Whether a tender with this `deadline` is open for offers at slot `at`:
    /// written no later than `at`, up to the stated skew, and fewer than an
    /// activation window before it. An operator applies this to its clock when
    /// it quotes. Its offer's `ready_at` is that reading, so the same test on
    /// the signed offer holds at any later time.
    pub fn tender_is_open(&self, deadline: u64, at: u64) -> bool {
        self.tender_slot(deadline).is_ok_and(|written| {
            written <= at.saturating_add(self.skew_slots)
                && at
                    < written
                        .saturating_add(self.activation_slots)
                        .saturating_add(self.skew_slots)
        })
    }

    /// Whether an offer made at the operator's `ready_at` is current at `now`.
    pub fn offer_is_current(&self, ready_at: u64, now: u64) -> bool {
        ready_at.abs_diff(now) <= self.skew_slots
    }

    /// Exclusive slot by which the funded reservation must reach the operator.
    pub fn activate_before(&self, ready_at: u64) -> Result<u64, String> {
        ready_at
            .checked_add(self.activation_slots)
            .ok_or_else(|| "activation window overflows the slot range".into())
    }

    /// The last slot at which service under an offer may begin. The buyer awards
    /// at this slot, so the lease's `finish_by` covers the whole activation window.
    pub fn service_start(&self, ready_at: u64) -> Result<u64, String> {
        Ok(self.activate_before(ready_at)? - 1)
    }

    /// `finish_by` of a single lease of `ticks` steps under an offer.
    pub fn finish_by(&self, ready_at: u64, ticks: u32) -> Result<u64, String> {
        u64::from(ticks)
            .checked_mul(self.slots_per_tick)
            .and_then(|d| self.service_start(ready_at).ok()?.checked_add(d))
            .ok_or_else(|| "lease schedule overflows the slot range".into())
    }

    /// The slot against which a retained reservation is rechecked after its
    /// activation window: the earliest slot at which either party, within the
    /// stated skew, can have accepted it. It is a function of the signed offer.
    pub fn accepted_at(&self, ready_at: u64) -> u64 {
        ready_at.saturating_sub(self.skew_slots)
    }

    /// The slot at which to evaluate a peer's statement issued at `issued`, read
    /// at our `now`. A statement dated further ahead than the stated skew is refused.
    pub fn receive(&self, now: u64, issued: u64) -> Result<u64, String> {
        if issued > now.saturating_add(self.skew_slots) {
            return Err("peer clock is ahead of this network's stated skew".into());
        }
        Ok(now.max(issued))
    }

    /// Accept a slot named by a peer when it is within the stated skew of `now`.
    pub fn peer_slot(&self, now: u64, peer: u64) -> Result<u64, String> {
        if now.abs_diff(peer) > self.skew_slots {
            return Err("peer slot is outside this network's stated skew".into());
        }
        Ok(peer)
    }

    /// Lower bound, in any clock within the stated skew, of an observation made
    /// at `slot`.
    pub fn earliest(&self, slot: u64) -> u64 {
        slot.saturating_sub(self.skew_slots)
    }
}

/// The Pool5 deployment a market's channels belong to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Domain {
    pub program: Word,
    pub genesis: Word,
    pub pool_id: Word,
}

impl Domain {
    pub fn scope(&self) -> Word {
        pool5_scope(&self.program, &self.genesis, &self.pool_id)
    }
}

/// Where the operator roster comes from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Roster {
    /// A trusted directory file. `None` is the built-in workshop network, whose
    /// directory is named on the command line.
    Trusted(Option<PathBuf>),
    /// The program's on-chain operator registry: every operator it admits with
    /// at least `min_bond`, reached at the iroh route of its endpoint record
    /// (`DRGOPEP1`). Its bids name its payee and count only when the registry
    /// accepts their signed offer.
    Registry { min_bond: u64 },
}

/// The Solana cluster a chain clock and a registry roster read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Solana {
    pub rpc: String,
    /// Base58 genesis hash the cluster must report.
    pub genesis: String,
    pub program: Address,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ClockSpec {
    Manual(u64),
    Solana { refresh: Duration },
}

/// The market's view of the network slot. Readings never decrease within a
/// process: a record signed at one reading stays in the past of every later one.
pub struct MarketClock {
    clock: SlotClock,
    high: AtomicU64,
    /// Present for a chain clock: the error of the latest read, if it failed.
    fault: Option<Arc<Mutex<Option<String>>>>,
}

impl MarketClock {
    /// A clock that moves only through [`Self::tell`].
    pub fn manual(slot: u64) -> Self {
        Self {
            clock: SlotClock::manual(slot),
            high: AtomicU64::new(slot),
            fault: None,
        }
    }

    /// A clock that follows `slot`, reread at most every `refresh`. `genesis`
    /// must report `expected_genesis` before the first slot is trusted.
    pub fn observed(
        expected_genesis: &str,
        genesis: impl FnOnce() -> Result<String, String>,
        slot: impl Fn() -> Result<u64, String> + Send + Sync + 'static,
        refresh: Duration,
    ) -> Result<Self, String> {
        let reported = genesis()?;
        if reported != expected_genesis {
            return Err(format!(
                "cluster genesis {reported} differs from the network description ({expected_genesis})"
            ));
        }
        let first = slot()?;
        let fault = Arc::new(Mutex::new(None));
        let record = fault.clone();
        let source = move || {
            let read = slot();
            let mut fault = record.lock().unwrap_or_else(|e| e.into_inner());
            match read {
                Ok(slot) => {
                    *fault = None;
                    Some(slot)
                }
                Err(e) => {
                    *fault = Some(e);
                    None
                }
            }
        };
        Ok(Self {
            clock: SlotClock::sourced(first, refresh, source),
            high: AtomicU64::new(first),
            fault: Some(fault),
        })
    }

    fn raise(&self, slot: u64) -> u64 {
        self.high.fetch_max(slot, Ordering::AcqRel).max(slot)
    }

    /// The current slot. A chain clock rereads its cluster when the last read is
    /// older than the refresh interval and otherwise keeps the last reading.
    pub fn now(&self) -> u64 {
        self.raise(self.clock.maybe_refresh())
    }

    /// Read the cluster now. Use before a decision that follows a long
    /// computation or that depends on a deadline having passed. A chain clock
    /// that cannot be read is an error here, never a stale answer.
    pub fn fresh(&self) -> Result<u64, String> {
        let slot = self.clock.refresh();
        if let Some(fault) = &self.fault {
            if let Some(e) = fault.lock().unwrap_or_else(|e| e.into_inner()).take() {
                return Err(format!("cluster slot unavailable: {e}"));
            }
        }
        Ok(self.raise(slot))
    }

    /// Record that this process read the cluster's own state at bank `slot` (an account read,
    /// a confirmed transaction): later readings are no earlier, even when the clock's last
    /// slot read is older than that bank.
    pub fn witness(&self, slot: u64) -> u64 {
        self.raise(slot)
    }

    /// Tell a manual clock that the network has reached `slot`. A chain clock
    /// is never told: it accepts `slot` only when the cluster has reached it.
    pub fn tell(&self, slot: u64) -> Result<u64, String> {
        if self.fault.is_none() {
            self.clock.observe(slot);
            return Ok(self.raise(self.clock.now()));
        }
        let now = self.fresh()?;
        if slot > now {
            return Err(format!("slot {slot} is ahead of the cluster at {now}"));
        }
        Ok(now)
    }

    pub fn is_manual(&self) -> bool {
        self.fault.is_none()
    }
}

/// One market network. See the module documentation.
pub struct Deployment {
    pub network: String,
    /// The description file, or `None` for the built-in workshop network.
    pub source: Option<PathBuf>,
    pub domain: Domain,
    /// The quote asset of every channel.
    pub asset: Word,
    pub schedule: Schedule,
    pub roster: Roster,
    /// The ordered local ledger directory named by the description.
    pub ledger: Option<PathBuf>,
    pub solana: Option<Solana>,
    /// The Pool5 pool channels are funded in and settled on (`solana_pool5`): the
    /// pool of the top-level `solana` section. The domain and asset are its own.
    pub pool5: Option<crate::inference_funding::Deployment>,
    /// The description's `authority.serve_root`: the pin of the principal whose Authmesh grant
    /// lets an operator serve a model (`market_authority::serving`). A buyer takes no bid
    /// without such a grant.
    pub serve_root: Option<dregg_authmesh::PrincipalPin>,
    clock_spec: ClockSpec,
    clock: OnceLock<Result<MarketClock, String>>,
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum LedgerFile {
    OrderedLocal { root: String },
    SolanaPool5 {},
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum ClockFile {
    Manual(u64),
    Solana { refresh_ms: u64 },
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum RosterFile {
    File(String),
    Registry { min_bond: u64 },
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ScopeFile {
    program: String,
    genesis: String,
    pool_id: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct MarketFile {
    ledger: LedgerFile,
    /// The fixture deployment of an ordered local ledger; a Pool5 ledger names its own.
    scope: Option<ScopeFile>,
    asset: Option<String>,
    clock: ClockFile,
    schedule: Schedule,
    roster: RosterFile,
    /// Read by [`Description::model`].
    #[serde(default, rename = "model")]
    _model: Option<serde::de::IgnoredAny>,
}

/// Other roles own the remaining keys of the `solana` object.
#[derive(Deserialize)]
struct SolanaFile {
    rpc: String,
    genesis: String,
    program: String,
}

fn hex32(field: &str, text: &str) -> Result<Word, String> {
    let bad = || format!("market {field}: expected 64 hex digits");
    if text.len() != 64 || !text.is_ascii() {
        return Err(bad());
    }
    let mut out = [0; 32];
    for (byte, pair) in out.iter_mut().zip(text.as_bytes().chunks_exact(2)) {
        let pair = std::str::from_utf8(pair).map_err(|_| bad())?;
        *byte = u8::from_str_radix(pair, 16).map_err(|_| bad())?;
    }
    Ok(out)
}

fn absolute(field: &str, path: String) -> Result<PathBuf, String> {
    let path = PathBuf::from(path);
    if !path.is_absolute() {
        return Err(format!("market {field}: expected an absolute path"));
    }
    Ok(path)
}

impl Deployment {
    /// The local workshop network: the fixture Pool5 deployment of the ordered
    /// local D12 ledger, a manual clock at slot 20 and a 480-slot horizon. Its
    /// ledger directory comes from `DREGG_MARKET_ROOT` and its trusted directory
    /// from the command line, as the workshop scripts supply them.
    pub fn workshop() -> Self {
        Self {
            network: "local".into(),
            source: None,
            domain: Domain {
                program: [1; 32],
                genesis: [2; 32],
                pool_id: [3; 32],
            },
            asset: [9; 32],
            schedule: Schedule {
                activation_slots: 1,
                slots_per_tick: 1,
                horizon_slots: 480,
                skew_slots: 0,
            },
            roster: Roster::Trusted(None),
            ledger: None,
            solana: None,
            pool5: None,
            serve_root: Some(crate::market_authority::pin(crate::market_authority::workshop_serve_root().pk())),
            clock_spec: ClockSpec::Manual(20),
            clock: OnceLock::new(),
        }
    }

    /// The market of a network description. Reading the `market` section
    /// resolves its `${NAME}` references; one with no value is an error.
    pub fn describe(description: &Description) -> Result<Self, String> {
        let market = description
            .section("market")?
            .ok_or("network description has no market section")?;
        let mut deployment = Self::parse(
            description.name(),
            Some(description.path()),
            market,
            description.section("solana")?,
        )?;
        deployment.serve_root = description
            .section("authority")?
            .map(|a| -> Result<_, String> {
                let pin = hex32("authority serve_root", a["serve_root"].as_str().ok_or("authority.serve_root missing")?)?;
                Ok(pin)
            })
            .transpose()?;
        Ok(deployment)
    }

    fn parse(
        network: &str,
        source: Option<&Path>,
        market: serde_json::Value,
        solana: Option<serde_json::Value>,
    ) -> Result<Self, String> {
        if network.is_empty() || network.len() > 64 {
            return Err("network description: invalid network name".into());
        }
        let section = solana.clone();
        let solana = solana
            .map(|value| -> Result<Solana, String> {
                let s: SolanaFile =
                    serde_json::from_value(value).map_err(|e| format!("solana: {e}"))?;
                let mut program = [0; 32];
                if s.rpc.is_empty()
                    || s.genesis.is_empty()
                    || s.program.len() > 44
                    || bs58::decode(&s.program).onto(&mut program[..]).ok() != Some(32)
                {
                    return Err("network description: invalid solana cluster".into());
                }
                Ok(Solana {
                    rpc: s.rpc,
                    genesis: s.genesis,
                    program: Address::new_from_array(program),
                })
            })
            .transpose()?;
        let m: MarketFile = serde_json::from_value(market).map_err(|e| format!("market: {e}"))?;
        m.schedule.validate()?;
        let needs_cluster =
            |what: &str| format!("market {what} needs the top-level solana cluster");
        let clock_spec = match m.clock {
            ClockFile::Manual(slot) => ClockSpec::Manual(slot),
            ClockFile::Solana { refresh_ms } => {
                if solana.is_none() {
                    return Err(needs_cluster("clock"));
                }
                if refresh_ms == 0 {
                    return Err("market clock: refresh_ms must be positive".into());
                }
                ClockSpec::Solana {
                    refresh: Duration::from_millis(refresh_ms),
                }
            }
        };
        let roster = match m.roster {
            RosterFile::File(file) => Roster::Trusted(Some(absolute("roster", file)?)),
            RosterFile::Registry { min_bond } => {
                if solana.is_none() {
                    return Err(needs_cluster("roster"));
                }
                Roster::Registry { min_bond }
            }
        };
        let (domain, asset, ledger, pool5) = match (m.ledger, m.scope, m.asset) {
            (LedgerFile::OrderedLocal { root }, Some(scope), Some(asset)) => (
                Domain {
                    program: hex32("scope program", &scope.program)?,
                    genesis: hex32("scope genesis", &scope.genesis)?,
                    pool_id: hex32("scope pool_id", &scope.pool_id)?,
                },
                hex32("asset", &asset)?,
                Some(absolute("ledger root", root)?),
                None,
            ),
            (LedgerFile::OrderedLocal { .. }, ..) => {
                return Err("market: an ordered local ledger needs its scope and asset".into())
            }
            (LedgerFile::SolanaPool5 {}, None, None) => {
                let pool = crate::inference_funding::Deployment::from_section(
                    section.ok_or_else(|| needs_cluster("ledger"))?,
                )?;
                if matches!(clock_spec, ClockSpec::Manual(_)) {
                    return Err("market: a Pool5 ledger reads the cluster's clock".into());
                }
                (
                    Domain {
                        program: pool.pool.program.to_bytes(),
                        genesis: pool.genesis.to_bytes(),
                        pool_id: pool.pool.pool_id,
                    },
                    pool.pool.asset,
                    None,
                    Some(pool),
                )
            }
            (LedgerFile::SolanaPool5 {}, ..) => {
                return Err("market: a Pool5 ledger takes its scope and asset from its pool".into())
            }
        };
        if domain.scope() == [0; 32] {
            return Err("market scope: invalid deployment".into());
        }
        Ok(Self {
            network: network.to_owned(),
            source: source.map(Path::to_owned),
            domain,
            asset,
            schedule: m.schedule,
            roster,
            ledger,
            solana,
            pool5,
            serve_root: None,
            clock_spec,
            clock: OnceLock::new(),
        })
    }

    /// The Pool5 scope of every channel on this network.
    pub fn scope(&self) -> Word {
        self.domain.scope()
    }

    /// The network clock, opened on first use. A chain clock checks the
    /// cluster's genesis hash before it trusts a slot.
    pub fn clock(&self) -> Result<&MarketClock, String> {
        self.clock
            .get_or_init(|| match self.clock_spec {
                ClockSpec::Manual(slot) => Ok(MarketClock::manual(slot)),
                ClockSpec::Solana { refresh } => {
                    let solana = self
                        .solana
                        .as_ref()
                        .ok_or("market clock needs the solana cluster")?;
                    let mut client =
                        RpcChainClient::new(solana.rpc.as_str()).map_err(|e| e.to_string())?;
                    let genesis = client.verify_not_mainnet().map_err(|e| e.to_string());
                    let client = Mutex::new(client);
                    MarketClock::observed(
                        &solana.genesis,
                        || genesis,
                        move || {
                            client
                                .lock()
                                .unwrap_or_else(|e| e.into_inner())
                                .get_slot()
                                .map_err(|e| e.to_string())
                        },
                        refresh,
                    )
                }
            })
            .as_ref()
            .map_err(Clone::clone)
    }

    /// [`MarketClock::now`] of this network.
    pub fn now(&self) -> Result<u64, String> {
        Ok(self.clock()?.now())
    }

    /// [`MarketClock::fresh`] of this network.
    pub fn fresh(&self) -> Result<u64, String> {
        self.clock()?.fresh()
    }

    /// A client of the described cluster whose genesis hash has been checked
    /// against the description.
    pub fn chain(&self) -> Result<RpcChainClient, String> {
        let solana = self
            .solana
            .as_ref()
            .ok_or("this network describes no solana cluster")?;
        let mut client = RpcChainClient::new(solana.rpc.as_str()).map_err(|e| e.to_string())?;
        let reported = client.verify_not_mainnet().map_err(|e| e.to_string())?;
        if reported != solana.genesis {
            return Err(format!(
                "cluster genesis {reported} differs from the network description ({})",
                solana.genesis
            ));
        }
        Ok(client)
    }

    /// The ordered local ledger directory: the description's, or for the
    /// built-in workshop network the `DREGG_MARKET_ROOT` of the environment.
    pub fn ledger_root(&self) -> Option<PathBuf> {
        self.ledger
            .clone()
            .or_else(|| std::env::var_os(LEDGER_ENV).map(PathBuf::from))
    }
}

static CURRENT: OnceLock<Deployment> = OnceLock::new();

fn from_environment() -> Result<Deployment, String> {
    match Description::from_env()? {
        None => Ok(Deployment::workshop()),
        Some(description) => Deployment::describe(&description)
            .map_err(|e| format!("{}: {e}", description.path().display())),
    }
}

/// Select this process's network from `DREGG_NETWORK` and say which on stderr.
/// Call once from `main`, before any thread starts: a description's ledger
/// directory becomes this process's `DREGG_MARKET_ROOT`, which the settlement
/// helpers it launches inherit. A different value already in the environment is
/// an error.
pub fn select() -> Result<&'static Deployment, String> {
    if let Some(selected) = CURRENT.get() {
        return Ok(selected);
    }
    let deployment = from_environment()?;
    if let Some(root) = &deployment.ledger {
        match std::env::var_os(LEDGER_ENV) {
            None => std::env::set_var(LEDGER_ENV, root),
            Some(set) if Path::new(&set) == root.as_path() => {}
            Some(set) => {
                return Err(format!(
                    "{LEDGER_ENV}={} differs from the ledger of network {} ({})",
                    Path::new(&set).display(),
                    deployment.network,
                    root.display()
                ))
            }
        }
    }
    match &deployment.source {
        Some(file) => eprintln!(
            "market network: {} ({})",
            deployment.network,
            file.display()
        ),
        None => eprintln!(
            "market network: {} (built-in workshop network; {} is unset)",
            deployment.network,
            crate::network::ENV
        ),
    }
    Ok(CURRENT.get_or_init(|| deployment))
}

/// The selected network. A process that never called [`select`] selects here,
/// without changing its environment.
pub fn current() -> Result<&'static Deployment, String> {
    if let Some(selected) = CURRENT.get() {
        return Ok(selected);
    }
    let deployment = from_environment()?;
    Ok(CURRENT.get_or_init(|| deployment))
}

#[cfg(test)]
mod tests {
    use super::*;

    const SHIPPED: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../web/ops/network");

    fn shipped(name: &str, run: Option<&str>) -> Result<Deployment, String> {
        let file = Path::new(SHIPPED).join(name);
        Deployment::describe(&Description::read(&file, run.map(Path::new))?)
    }

    #[test]
    fn shipped_local_description_is_the_built_in_workshop_network() {
        // local.json takes its serving root from the launcher; the workshop's is a fixture.
        let workshop = Deployment::workshop();
        std::env::set_var("SERVE_ROOT", hex::encode(workshop.serve_root.unwrap()));
        let local = shipped("local.json", Some("/run/fi")).unwrap();
        assert_eq!(local.serve_root, workshop.serve_root);
        assert_eq!(local.network, workshop.network);
        assert_eq!(local.domain, workshop.domain);
        assert_eq!(local.asset, workshop.asset);
        assert_eq!(local.schedule, workshop.schedule);
        assert_eq!(local.clock_spec, workshop.clock_spec);
        assert_eq!(local.ledger, Some(PathBuf::from("/run/fi/ledger")));
        assert_eq!(
            local.roster,
            Roster::Trusted(Some(PathBuf::from("/run/fi/directory")))
        );
        assert_eq!(workshop.roster, Roster::Trusted(None));
        assert_eq!(
            workshop.scope(),
            pool5_scope(&[1; 32], &[2; 32], &[3; 32]),
            "the workshop ledger's fixture deployment"
        );
        assert_eq!(local.now().unwrap(), 20);
        assert_eq!(local.schedule.deadline(20).unwrap(), 500);
    }

    #[test]
    fn a_pool5_description_selects_the_chain_clock_and_registry() {
        let devnet = shipped("../../../fixtures/network/pool5-devnet.json", Some("/run/fi")).unwrap();
        assert_eq!(devnet.network, "devnet");
        assert!(
            matches!(devnet.clock_spec, ClockSpec::Solana { refresh } if refresh == Duration::from_millis(2000))
        );
        assert_eq!(
            devnet.roster,
            Roster::Registry { min_bond: 1 }
        );
        let solana = devnet.solana.as_ref().unwrap();
        // Channels are funded in and settled on the described pool, whose
        // scope and asset are the market's.
        let pool = devnet.pool5.as_ref().unwrap();
        assert_eq!((devnet.ledger.as_ref(), devnet.scope()), (None, pool.pool.scope));
        assert_eq!(devnet.asset, pool.pool.asset);
        assert_eq!(pool.genesis.to_string(), solana.genesis);
        assert_eq!(solana.rpc, "https://api.devnet.solana.com");
        assert_eq!(solana.genesis, "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG");
        assert_eq!(
            solana.program.to_string(),
            "4wrNLFWSEBbQPbPRT6rJYJnd7aULW8V62YgtTBh9UW4a"
        );
    }

    #[test]
    fn a_reference_with_no_value_is_an_error() {
        let error = shipped("local.json", None).err().unwrap();
        assert!(error.contains("${RUN}"), "{error}");
    }

    #[test]
    fn a_description_must_be_complete_and_consistent() {
        let local: serde_json::Value = serde_json::from_str(
            &std::fs::read_to_string(Path::new(SHIPPED).join("local.json")).unwrap(),
        )
        .unwrap();
        let parse = |edit: &dyn Fn(&mut serde_json::Value)| {
            let mut market = local["market"].clone();
            market["ledger"] = serde_json::json!({"ordered_local": {"root": "/run/ledger"}});
            market["roster"] = serde_json::json!({"file": "/run/directory"});
            edit(&mut market);
            Deployment::parse("local", None, market, None).map(|_| ())
        };
        parse(&|_| ()).unwrap();
        assert!(parse(&|m| m["asset"] = "09".into()).is_err());
        assert!(parse(&|m| m["surprise"] = 1.into()).is_err());
        assert!(parse(&|m| m["ledger"] = serde_json::json!({"solana": {}})).is_err());
        // An ordered ledger names its fixture deployment; a Pool5 ledger reads its own.
        assert!(parse(&|m| {
            m.as_object_mut().unwrap().remove("scope");
        })
        .is_err());
        assert!(parse(&|m| m["ledger"] = serde_json::json!({"solana_pool5": {}})).is_err());
        assert!(parse(&|m| m["roster"] = serde_json::json!({"file": "relative"})).is_err());
        // A chain clock or a registry roster without a cluster to read.
        assert!(parse(&|m| m["clock"] = serde_json::json!({"solana": {"refresh_ms": 2000}})).is_err());
        assert!(parse(&|m| {
            m["roster"] = serde_json::json!({"registry": {"min_bond": 1}})
        })
        .is_err());
        // Activation must outlast the stated skew, and a full lease must fit the horizon.
        assert!(parse(&|m| m["schedule"]["skew_slots"] = 1.into()).is_err());
        assert!(parse(&|m| m["schedule"]["horizon_slots"] = 17.into()).is_err());
        assert!(parse(&|m| m["schedule"]["slots_per_tick"] = 0.into()).is_err());
    }

    #[test]
    fn a_chain_clock_checks_genesis_then_follows_the_cluster() {
        let chain = Arc::new(AtomicU64::new(1_000));
        let read = chain.clone();
        let slot = move || match read.load(Ordering::Acquire) {
            0 => Err("unreachable cluster".to_string()),
            slot => Ok(slot),
        };
        let wrong = MarketClock::observed(
            "expected",
            || Ok("another".into()),
            slot.clone(),
            Duration::ZERO,
        );
        assert!(wrong.err().unwrap().contains("differs"));
        assert!(MarketClock::observed(
            "expected",
            || Err("no answer".into()),
            slot.clone(),
            Duration::ZERO
        )
        .is_err());

        let clock =
            MarketClock::observed("expected", || Ok("expected".into()), slot, Duration::ZERO)
                .unwrap();
        assert_eq!(clock.now(), 1_000);
        chain.store(1_040, Ordering::Release);
        assert_eq!(clock.now(), 1_040);
        // A lower answer from another RPC node never moves a signed record into the future.
        chain.store(1_010, Ordering::Release);
        assert_eq!(clock.now(), 1_040);
        assert_eq!(clock.fresh().unwrap(), 1_040);
        // An unreadable cluster keeps the last reading but cannot support a fresh decision.
        chain.store(0, Ordering::Release);
        assert_eq!(clock.now(), 1_040);
        assert!(clock.fresh().is_err());
        chain.store(1_100, Ordering::Release);
        assert_eq!(clock.fresh().unwrap(), 1_100);
        // A chain clock is not told the slot. A claim ahead of the cluster is refused.
        assert!(clock.tell(1_101).is_err());
        assert_eq!(clock.tell(1_100).unwrap(), 1_100);
        assert!(!clock.is_manual());
    }

    #[test]
    fn a_manual_clock_moves_only_when_told() {
        let clock = MarketClock::manual(20);
        assert_eq!((clock.now(), clock.fresh().unwrap()), (20, 20));
        assert_eq!(clock.tell(500).unwrap(), 500);
        assert_eq!(clock.tell(450).unwrap(), 500);
        assert_eq!(clock.now(), 500);
        assert!(clock.is_manual());
    }

    #[test]
    fn schedule_derives_every_slot_from_one_reading() {
        let workshop = Deployment::workshop().schedule;
        // The values the workshop flows have always signed.
        assert_eq!(workshop.deadline(20).unwrap(), 500);
        assert_eq!(workshop.tender_slot(500).unwrap(), 20);
        assert_eq!(workshop.activate_before(20).unwrap(), 21);
        assert_eq!(workshop.service_start(20).unwrap(), 20);
        assert_eq!(workshop.finish_by(20, 3).unwrap(), 23);
        assert_eq!(workshop.accepted_at(20), 20);
        assert!(workshop.offer_is_current(20, 20));
        assert!(!workshop.offer_is_current(20, 21) && !workshop.offer_is_current(21, 20));
        assert_eq!(workshop.receive(20, 20).unwrap(), 20);
        assert!(workshop.receive(20, 21).is_err());
        assert!(workshop.peer_slot(20, 21).is_err());

        let devnet = Schedule {
            activation_slots: 150,
            slots_per_tick: 75,
            horizon_slots: 9000,
            skew_slots: 32,
        };
        devnet.validate().unwrap();
        assert_eq!(devnet.deadline(1_000).unwrap(), 10_000);
        assert_eq!(devnet.activate_before(1_000).unwrap(), 1_150);
        assert_eq!(devnet.finish_by(1_000, 4).unwrap(), 1_149 + 300);
        assert!(devnet.offer_is_current(1_000, 1_032) && devnet.offer_is_current(1_032, 1_000));
        assert!(!devnet.offer_is_current(1_000, 1_033));
        assert_eq!(devnet.accepted_at(1_000), 968);
        assert_eq!(devnet.receive(1_000, 1_032).unwrap(), 1_032);
        assert_eq!(devnet.receive(1_000, 990).unwrap(), 1_000);
        assert!(devnet.receive(1_000, 1_033).is_err());
        assert_eq!(devnet.peer_slot(1_000, 970).unwrap(), 970);
        assert!(devnet.peer_slot(1_000, 967).is_err());
        assert_eq!(devnet.earliest(1_000), 968);
        assert!(devnet.deadline(u64::MAX).is_err());
        assert!(devnet.tender_slot(10).is_err());
    }
}
