// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared seed-demo`: idempotent live demo-network seeding so a freshly booted
//! Solana² network (localnet or Devnet) is alive, liquid, and interactive for incognito visitors
//! across every surface:
//!
//! 1. **Credentials & Doors** (`/credentials`, `/credentials/tree`, `/credentials/sets`):
//!    waits for the test issuer's initial signed word and enrolls one deterministic demo holder
//!    so the issuer tree is non-empty and anonymity sets start > 1.
//! 2. **Funded Keyless `SovereignAgent`** (`/agents`):
//!    idempotently creates and funds the deterministic `Brain::letters()` agent (`Soonvar` ×
//!    `FutamuraWordMembrane`), topping up ONLY any treasury deficit on repeat runs.
//! 3. **Venue Liquidity & Resting `FlowCurveOrder` Maker** (`/state`, `/markets`, `/swap`):
//!    checks reserves and places a funded order with a Flow admission proof. A gated pool
//!    also requires a credential presentation. A resting order does not guarantee a match.
//! 4. **Pareto / `SkewRatchet` Bounty Contracts** (`/state` `contracts`):
//!    when contract offers (`offers.json` + `.zolean` certificates) are provided and no open
//!    funded contract exists yet, creates and funds one idempotently.

#[path = "cohort_seed.rs"]
pub mod cohort;

#[path = "demo_maker.rs"]
mod maker;

#[path = "market_seed.rs"]
pub(crate) mod market_seed;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use clap::Args;
use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, SparsePool5Tree, pool5_nullifier, pool5_pk_prf};
use dsig_binfield::BinZkProfile;
use dsig_field::keccak::digest50_framed;
use dsig_realcrypto::mlkem_diversified::{Address as Payee, Wallet};
use ed25519_dalek::SigningKey;
use panzk_zkvm::pool5_joinsplit_poi::{BadDepositGapTree, CleanAssociationTree};
use panzk_zkvm::solana_squared::agent::{Agent, Beacon, Brain, Mind, Move, Terms};
use panzk_zkvm::solana_squared::bounty::{Contract, Ratchets, Terms as BountyTerms, circuit_name};
use panzk_zkvm::solana_squared::credentials::{
    Credential, CredentialPolicy, admission_for_spend,
};
use panzk_zkvm::solana_squared::evidence::VkDesc;
use panzk_zkvm::solana_squared::flow_admit::{AdmitStatement, FLOW_ADMIT_MAX_LOTS, prove_flow_admission};
use panzk_zkvm::solana_squared::flow_curve::{FlowEpochKey, FlowOrderSpec, FlowSide, encrypt_flow_limit_order};
use panzk_zkvm::solana_squared::flow_keeper::{FlowLadder, FlowPayee, KeeperFillCap};
use panzk_zkvm::solana_squared::self_upgrade::interface;
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, Hash, NoteRecord, Owned};
use panzk_zkvm::solana_squared::shielded_note::{FlowOrderCrowd, Spending, flow_order_binding_with};
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of, vk_of};
use panzk_zkvm::solana_squared::step::{Moves, Root, home_of, narrow, short, tx_of, wide};
use panzk_zkvm::solana_squared::vault::FloorSpec;
use panzk_zkvm::solana_squared::{Account, NATIVE, net};
use panzk_zkvm::tab::{PqSignature, PqVerifierKey};
use panzk_zkvm::uniform_blind_vc::{
    IssuerRootAttestation, QuadMerkleTree, UNIFORM_CRED_DEPTH, issuer_pk_digest, vc_held_leaf,
    vc_hold,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use solana_address::Address as Pubkey;
use solana_signer::Signer as _;

use crate::book::{PLAIN as COMMITMENT, address_of, unhex};
use crate::cli::fresh_secret;
use crate::config::{
    NetworkManifest, decode_hex_exact, load_secret_32, load_solana_keypair, write_secret_0600,
};
use crate::doors::SETS_DEPTH;
use crate::holder::Holder;
use crate::l1::{L1Adapter as _, SolanaRpcL1Client};
use crate::wire::{
    AgentAct, AgentParty, BinWriter, MempoolAction,
    write_bounty_terms,
};

/// Default treasury funding for the live keyless `SovereignAgent` (2 SOL).
pub const DEFAULT_AGENT_LAMPORTS: u64 = 2_000_000_000;
/// Default shielded collateral for the resting counterparty `FlowCurveOrder` maker (1 SOL).
pub const DEFAULT_MAKER_LAMPORTS: u64 = 1_000_000_000;
/// Fee reserved when shielding a maker note or funding a bounty contract.
const ACTION_FEE: u64 = 5_000;
/// Horizon in ledger slots for the seeded resting counterparty `FlowCurveOrder`.
const MAKER_HORIZON_SLOTS: u64 = 4_000;

#[derive(Debug, Clone, Args)]
pub struct SeedDemoArgs {
    /// The directory `keygen` wrote (holds `network.toml` and `keys/`).
    #[arg(long)]
    pub dir: PathBuf,
    /// Optional explicit manifest path or node URL (`https://<host>/node` or `http://127.0.0.1:18847/node`).
    /// Defaults to `<dir>/network.toml`.
    #[arg(long)]
    pub manifest: Option<PathBuf>,
    /// Pays for L1 deposits when seeding accounts (`<dir>/keys/payer.key`).
    #[arg(long)]
    pub payer_key: PathBuf,
    /// Target treasury balance (lamports) for the live keyless `SovereignAgent`.
    #[arg(long, default_value_t = DEFAULT_AGENT_LAMPORTS)]
    pub agent_lamports: u64,
    /// Do not create or fund a `SovereignAgent`.
    #[arg(long)]
    pub no_agent: bool,
    /// Optional directory containing bounty `offers.json` and `.zolean` certificates (from `bounty offers`).
    #[arg(long)]
    pub offers: Option<PathBuf>,
    /// Optional directory containing `zklean_vaultfloor.zlface` / `zklean_ratchet.zlface` statements.
    /// Defaults to `$SSQ_FLOOR_DIR` or the crate's built-in `artifacts/` directory.
    #[arg(long)]
    pub artifacts: Option<PathBuf>,
    /// Bounty reward per constraint row saved (lamports).
    #[arg(long, default_value_t = 100_000)]
    pub bounty_reward: u64,
    /// Bounty principal (lamports; must satisfy the floor contract's payment unit multiple).
    #[arg(long, default_value_t = 20_000_000)]
    pub bounty_principal: u64,
    /// Bounty prize pool (lamports).
    #[arg(long, default_value_t = 900_000)]
    pub bounty_pool: u64,
    /// Offer a resting counterparty order for the browser demo.
    #[arg(long, default_value_t = true, action = clap::ArgAction::Set)]
    pub seed_flow_maker: bool,
    /// Shielded collateral (lamports) for the resting `FlowCurveOrder` maker when funding via L1 `Shield`.
    #[arg(long, default_value_t = DEFAULT_MAKER_LAMPORTS)]
    pub maker_lamports: u64,
    /// Seed nothing else and do not end: keep the maker's order standing. When it was filled or ran out the next one is placed, on the other side if whoever came was on its own.
    #[arg(long)]
    pub keep: bool,
    /// With `--keep`: lamports that it takes out of the payer's purse in a day (UTC), at most. Its sales take test tokens of the faucet and none of these.
    #[arg(long, default_value_t = 500_000_000)]
    pub most_lamports_a_day: u64,
    /// With `--keep`: orders that it places in a day (UTC), at most.
    #[arg(long, default_value_t = 200)]
    pub most_orders_a_day: u64,
    /// Maximum seconds to wait for each step.
    #[arg(long, default_value_t = 300)]
    pub patience_s: u64,
}

impl SeedDemoArgs {
    /// Defaults for seeding a freshly started localnet in `dir`.
    pub fn for_localnet(dir: impl Into<PathBuf>) -> Self {
        let dir = dir.into();
        let payer_key = dir.join("keys/payer.key");
        SeedDemoArgs {
            dir,
            manifest: None,
            payer_key,
            agent_lamports: DEFAULT_AGENT_LAMPORTS,
            no_agent: false,
            offers: None,
            artifacts: None,
            bounty_reward: 100_000,
            bounty_principal: 20_000_000,
            bounty_pool: 900_000,
            seed_flow_maker: true,
            maker_lamports: DEFAULT_MAKER_LAMPORTS,
            keep: false,
            most_lamports_a_day: 500_000_000,
            most_orders_a_day: 200,
            patience_s: 300,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SeedReport {
    pub vault: String,
    pub settled_by: String,
    pub batches: u64,
    pub credentials: CredentialsSeedReport,
    pub agent: AgentSeedReport,
    pub markets: MarketsSeedReport,
    pub flow_maker: FlowMakerSeedReport,
    pub bounty: BountySeedReport,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CredentialsSeedReport {
    pub status: String,
    pub enabled: bool,
    pub gated_pool: bool,
    pub era: Option<u64>,
    pub enrolled: usize,
    pub faucet_lamports: Option<String>,
    pub poll_options: usize,
    pub seeded_holder_slot: Option<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AgentSeedReport {
    pub status: String,
    pub address: Option<String>,
    pub treasury: u64,
    pub reserve: u64,
    pub epoch_cap: u64,
    pub reason: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MarketsSeedReport {
    pub status: String,
    pub pool_lamports: u64,
    pub pool_tokens: u64,
    pub proved_pool_lamports: Option<u64>,
    pub markets_enabled: bool,
    pub books: usize,
    pub claims_markets: usize,
    pub scoring_dealers: usize,
    pub dark_ladder_bins: usize,
    pub autopoietic_venues: usize,
    pub polytope_covers: usize,
    pub hall_goods: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FlowMakerSeedReport {
    pub status: String,
    pub window_len: usize,
    pub maker_side: Option<String>,
    pub reason: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BountySeedReport {
    pub status: String,
    pub contracts_total: usize,
    pub contract_address: Option<String>,
    pub bounty_lamports: u64,
    pub reason: Option<String>,
}

/// Deterministic terms for the default demo keyless `SovereignAgent` (`Brain::letters()`).
/// Matches `journey::seed_agent` so `localnet up`, `agent seed`, and `seed-demo` converge on the
/// exact same keyless agent address.
pub fn demo_agent_terms(lamports: u64, beacon: Beacon) -> Terms {
    Terms {
        least: 5_000,
        reserve: lamports / 2,
        epoch_cap: lamports / 20,
        epoch_slots: 1_800,
        bounty: 5_000,
        room: 8,
        words: 16,
        lapse: 3_600,
        delay: 1_800,
        asset_caps: vec![],
        soon_vks: vec![],
        asks: None,
        beacon,
    }
}

/// Compute the remaining funding deficit so repeated seeding runs are strictly idempotent.
pub fn funding_deficit(current: u64, target: u64) -> u64 {
    target.saturating_sub(current)
}

/// Deterministically derive a demo holder's blinding factor and serial number from `secret` + `vault`.
fn derive_holder_identity(secret: &[u8; 32], vault: &[u8; 32]) -> ([u64; 3], u64) {
    let b = digest50_framed(b"solana-squared.demo-holder-blind/v1", &[secret, vault]);
    let blind = [
        u64::from_le_bytes(b[0..8].try_into().expect("8 bytes")),
        u64::from_le_bytes(b[8..16].try_into().expect("8 bytes")),
        u64::from_le_bytes(b[16..24].try_into().expect("8 bytes")),
    ];
    let s = digest50_framed(b"solana-squared.demo-holder-serial/v1", &[secret, vault]);
    let serial = u64::from_le_bytes(s[0..8].try_into().expect("8 bytes"));
    (blind, serial)
}

#[derive(Clone, Debug)]
struct EnrolledHolder {
    slot: u64,
    attrs: [u64; 6],
    blind: [u64; 3],
}

fn json_u64(v: &Value) -> Result<u64, String> {
    v.as_u64()
        .or_else(|| v.as_str()?.parse().ok())
        .ok_or_else(|| format!("expected integer, got {v}"))
}

fn json_hash(v: &Value) -> Result<Hash, String> {
    decode_hex_exact("hash", v.as_str().ok_or("expected hex string")?)
}

fn load_or_create_key(path: &Path) -> Result<[u8; 32], String> {
    if !path.exists() {
        write_secret_0600(path, &fresh_secret()?)?;
    }
    load_secret_32(path)
}

/// The wallet field flowAdmit is decoded as FlowCurveOrder.flow_admit_hex.
/// Both the maker and the CLI journey prove the exact ciphertext sent to /swap.
pub fn admitted_order(
    pool: &crate::book::PoolEnv,
    key: &FlowEpochKey,
    cap: &KeeperFillCap,
    profile: BinZkProfile,
) -> Result<(Vec<u8>, String), String> {
    let statement = AdmitStatement {
        venue: amm::flow_venue(&pool.shielded),
        money: amm::note_asset(NATIVE),
        goods: amm::note_asset(pool.shielded.asset),
        ladder: pool.ladder,
        most: FLOW_ADMIT_MAX_LOTS,
    };
    let escrow = cap.escrow(&statement.money, &statement.goods);
    let (ct, witness) = encrypt_flow_limit_order(
        key, statement.venue, cap.spec, cap.collateral_per_lot, escrow, cap.to, &fresh_secret()?,
    ).map_err(|e| format!("encrypt demo order: {e:?}"))?;
    let proof = prove_flow_admission(&statement, cap, key, &ct, &witness.r_o[..], profile, fresh_secret()?)
        .map_err(|e| format!("prove demo order admission: {e}"))?;
    Ok((ct.to_bytes(), hex::encode(proof.to_bytes())))
}

/// Why a network takes no private orders, if it takes none.
fn no_flow(network: &Value, state: &Value) -> Option<&'static str> {
    if !network["flow"].is_object() {
        Some("network advertises flow=null")
    } else if !state["of"].is_object() {
        Some("network has no shielded notes account")
    } else {
        None
    }
}

/// An order of the maker's that the network has.
struct Placed {
    status: &'static str,
    window_len: usize,
    side: maker::Side,
}

struct User {
    keys: Holder,
}

impl User {
    fn account(&self) -> Root {
        self.keys.account
    }
}

struct Seeder {
    m: NetworkManifest,
    l1: SolanaRpcL1Client,
    node: String,
    patience: Duration,
    begun: Instant,
    /// The payer is one of the network's keys that settle.
    settles: bool,
}

/// Whether `payer` is a key by which somebody settles the network whose keys are in `keys`: the first producer's or the sequencer's, another producer's, a prover's.
fn is_settlers(keys: &Path, payer: &Pubkey) -> bool {
    let settles = |name: &str| name == "payer.key" || name.ends_with(".key") && (name.starts_with("producer-") || name.starts_with("prover-"));
    let named = fs::read_dir(keys).into_iter().flatten().flatten().filter(|f| f.file_name().to_str().is_some_and(settles));
    named.filter_map(|f| load_solana_keypair(f.path()).ok()).any(|k| k.pubkey() == *payer)
}

/// Whether a demo may take `takes` lamports from a settler that has `has`, with what its settlements hold: what they ask for (`needs`) and six busy hours of their fees (`daily`) stay.
fn spares(has: u64, takes: u64, needs: u64, daily: u64) -> Result<(), String> {
    let stays = needs.saturating_add(daily / 4);
    if has.saturating_sub(takes) >= stays {
        return Ok(());
    }
    Err(format!("the payer settles this network's batches and has {has} lamports: a demo that takes {takes} would leave it less than the {stays} that it settles with. Pay it more, or name a key of the demo's own (--payer-key)"))
}

#[test]
fn a_demo_leaves_a_settler_what_it_settles_with() {
    assert!(spares(1_140, 100, 1_000, 160).is_ok() && spares(1_139, 100, 1_000, 160).unwrap_err().contains("1040"));
    assert!(spares(50, 100, 0, 160).is_err());
    let dir = tempfile::tempdir().unwrap();
    let key = |name: &str| {
        let k = solana_keypair::Keypair::new();
        fs::write(dir.path().join(name), serde_json::to_vec(&k.to_bytes().to_vec()).unwrap()).unwrap();
        k.pubkey()
    };
    let [payer, producer, prover, faucet, own] = ["payer.key", "producer-2.key", "prover-0.key", "faucet.key", "producer-1.ed25519"].map(key);
    assert!([payer, producer, prover].iter().all(|k| is_settlers(dir.path(), k)) && ![faucet, own].iter().any(|k| is_settlers(dir.path(), k)));
}

impl Seeder {
    fn open(manifest_path: &Path, payer_key: &Path, patience: Duration) -> Result<Self, String> {
        let m = NetworkManifest::load(manifest_path)?;
        let node = m.light_client_url.trim_end_matches('/').to_string();
        let l1 = SolanaRpcL1Client::from_manifest(&m, Some(payer_key), None)?;
        let settles = is_settlers(&manifest_path.parent().unwrap_or(Path::new(".")).join("keys"), &load_solana_keypair(payer_key)?.pubkey());
        Ok(Seeder { m, l1, node, patience, begun: Instant::now(), settles })
    }

    /// Whether the payer may spend `lamports` on a demo ([`spares`]).
    fn may_take(&self, lamports: u64) -> Result<(), String> {
        if !self.settles {
            return Ok(());
        }
        let (liquid, held) = self.l1.settler_funds()?;
        spares(liquid.saturating_add(held), lamports, self.l1.needs_to_settle(&self.m.execution)?, crate::bill::fees_per_day(&self.m, 0).unwrap_or(0))
    }

    fn say(&self, what: std::fmt::Arguments<'_>) {
        eprintln!("[seed-demo {:>4}s] {what}", self.begun.elapsed().as_secs());
    }

    fn ask(&self, path: &str, body: Option<&Value>) -> Result<Value, String> {
        let url = format!("{}{path}", self.node);
        let req = ureq::request(if body.is_some() { "POST" } else { "GET" }, &url)
            .timeout(Duration::from_secs(120));
        let sent = match body {
            Some(b) => req.set("Content-Type", "application/json").send_string(&b.to_string()),
            None => req.call(),
        };
        let (status, mut v): (u16, Value) = match sent {
            Ok(r) | Err(ureq::Error::Status(_, r)) => {
                let status = r.status();
                (status, r.into_json().map_err(|e| format!("{path}: HTTP {status}: {e}"))?)
            }
            Err(e) => return Err(format!("{url}: {e}")),
        };
        if (200..300).contains(&status) && let Some(ok) = v.get_mut("ok") {
            return Ok(ok.take());
        }
        Err(format!("{path}: HTTP {status}: {}", v["error"].as_str().unwrap_or("missing ok/error")))
    }

    fn until<T>(
        &self,
        what: &str,
        mut f: impl FnMut() -> Result<Option<T>, String>,
    ) -> Result<T, String> {
        let begun = Instant::now();
        let mut last = String::new();
        loop {
            match f() {
                Ok(Some(x)) => return Ok(x),
                Ok(None) => {}
                Err(e) if e == last => {}
                Err(e) => {
                    self.say(format_args!("{what}: {e}"));
                    last = e;
                }
            }
            if begun.elapsed() > self.patience {
                return Err(format!("{what}: timed out after {:?}. {last}", self.patience));
            }
            std::thread::sleep(Duration::from_millis(500));
        }
    }

    fn certified(&self) -> Result<(u64, u64), String> {
        self.until("batches to be certified", || {
            let next = self.ask("/next", None)?;
            let seen = json_u64(&self.ask("/status", None)?["batches"])?;
            let seq = json_u64(&next["seq"])?;
            let slot = json_u64(&next["slot"])?;
            Ok((seen == seq && seen > 0).then_some((seq, slot)))
        })
    }

    fn account_raw(&self, key: &Root) -> Result<Option<(Account, u64)>, String> {
        let addr = hex::encode(address_of(key));
        let v = match self.ask(&format!("/light/account/{addr}"), None) {
            Ok(Value::Null) => return Ok(None),
            Ok(v) => v,
            Err(e) if e.contains("no certified batch yet") => return Ok(None),
            Err(e) => return Err(e),
        };
        let bytes = unhex("account_hex", v["account_hex"].as_str().ok_or("no account_hex")?)?;
        let mut rest = &bytes[..];
        let acct = Account::read(&mut rest)
            .filter(|_| rest.is_empty())
            .ok_or("malformed account bytes")?;
        let lamports = net(&acct.holds(), NATIVE).max(0) as u64;
        Ok(Some((acct, lamports)))
    }

    fn holds(&self, user: &User) -> Result<u64, String> {
        Ok(self.account_raw(&user.account())?.map_or(0, |(_, n)| n))
    }

    fn made(
        &self,
        make: &MempoolAction,
        there: impl Fn() -> Result<bool, String>,
    ) -> Result<bool, String> {
        let body = serde_json::to_value(make).map_err(|e| e.to_string())?;
        let mut asked = false;
        self.until("action to be applied", || {
            self.certified()?;
            if there()? {
                return Ok(Some(asked));
            }
            asked = true;
            match self.ask("/submit", Some(&body)) {
                Ok(_) => Ok(None),
                Err(_e) if there().unwrap_or(false) => Ok(Some(asked)),
                Err(e) => Err(e),
            }
        })
    }

    fn user(&self, dir: &Path, name: &str) -> Result<User, String> {
        let path = dir.join("keys").join(format!("user-{name}.key"));
        load_or_create_key(&path)?;
        let keys = Holder::load(&path, &self.m.step_chain()?.instance())?;
        let u = User { keys };
        let make = MempoolAction::CreateAccount {
            vk: u.keys.first,
            commitment: COMMITMENT,
            number: 0,
            signer_pubkey_hex: None,
        };
        if self.made(&make, || Ok(self.account_raw(&u.account())?.is_some()))? {
            u.keys.opened()?;
            self.say(format_args!("opened account for {name}"));
        }
        Ok(u)
    }

    /// Idempotently top up `user` via L1 deposit so it holds at least `target_lamports`.
    fn ensure_balance(&self, user: &User, target_lamports: u64) -> Result<u64, String> {
        self.certified()?;
        let had = self.holds(user)?;
        let deficit = funding_deficit(had, target_lamports);
        if deficit == 0 {
            return Ok(had);
        }
        self.may_take(deficit)?;
        self.l1.deposit(deficit, &wide(&user.account()), None)?;
        self.until("L1 deposit to credit account", || {
            let now = self.holds(user)?;
            Ok((now >= target_lamports).then_some(now))
        })
    }

    fn act(&self, make: impl Fn(u64) -> Result<MempoolAction, String>) -> Result<u64, String> {
        self.until("mempool action to be accepted", || {
            let (_, slot) = self.certified()?;
            let body = serde_json::to_value(make(slot)?).map_err(|e| e.to_string())?;
            Ok(Some(json_u64(&self.ask("/submit", Some(&body))?["seq"])?))
        })
    }

    /// Wait for the test credential issuer and enroll one deterministic demo holder if none exists.
    fn seed_credentials(
        &self,
        dir: &Path,
        network: &Value,
    ) -> Result<(CredentialsSeedReport, Option<EnrolledHolder>), String> {
        if network["credentials"] != Value::Bool(true) {
            return Ok((
                CredentialsSeedReport {
                    status: "skipped_disabled".into(),
                    enabled: false,
                    gated_pool: false,
                    era: None,
                    enrolled: 0,
                    faucet_lamports: None,
                    poll_options: 0,
                    seeded_holder_slot: None,
                },
                None,
            ));
        }

        // Wait until `issuer_speaks` has posted at least Word 0 so `/credentials/tree` is live.
        let (desk, tree) = self.until("credential issuer word to land", || {
            let d = self.ask("/credentials", None)?;
            if d.is_null() {
                return Ok(None);
            }
            Ok(Some((d, self.ask("/credentials/tree", None)?)))
        })?;

        let era = json_u64(&desk["era"])?;
        let vault = self.m.vault_address()?;
        let secret = load_or_create_key(&dir.join("keys/demo-holder.key"))?;
        let (blind, serial) = derive_holder_identity(&secret, &vault);
        let region = desk["venues"]["pool"]["shown"][1]
            .as_str()
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(756);
        let attrs = [34, region, 1, 1, era, serial];
        let hold = vc_hold(&blind);
        let issuer_bytes = unhex("issuer", desk["issuer"].as_str().ok_or("no issuer")?)?;
        let issuer_vk = PqVerifierKey::MlDsa44 { public_key: issuer_bytes };
        let expected_leaf = vc_held_leaf(
            crate::doors::SCHEMA,
            era,
            &issuer_pk_digest(&issuer_vk),
            &attrs,
            &hold,
        );
        let expected_leaf_hex = hex::encode(expected_leaf);

        let existing_slot = tree["leaves"].as_array().and_then(|leaves| {
            leaves
                .iter()
                .position(|l| l.as_str().is_some_and(|s| s.eq_ignore_ascii_case(&expected_leaf_hex)))
                .map(|i| i as u64)
        });

        let (status, holder_slot) = if let Some(slot) = existing_slot {
            ("already_seeded".to_string(), Some(slot))
        } else {
            let body = json!({
                "attrs": attrs.map(|n| n.to_string()),
                "hold": hex::encode(hold),
            });
            let reply = self.ask("/credentials/enroll", Some(&body))?;
            let slot = json_u64(&reply["slot"])?;
            self.until("demo credential leaf in /credentials/tree", || {
                let t = self.ask("/credentials/tree", None)?;
                let ok = t["leaves"]
                    .as_array()
                    .and_then(|l| l.get(slot as usize))
                    .and_then(Value::as_str)
                    .is_some_and(|h| h.eq_ignore_ascii_case(&expected_leaf_hex));
                Ok(ok.then_some(()))
            })?;
            self.say(format_args!("enrolled demo test credential in slot {slot} (era {era}, region {region})"));
            ("seeded".to_string(), Some(slot))
        };

        let desk_after = self.ask("/credentials", None)?;
        let gated_pool = desk_after["venues"]["pool"].is_object();
        if gated_pool {
            let sets = self.ask("/credentials/sets", None)?;
            if sets["clean_root"].as_str().is_none() || sets["bad_gap_root"].as_str().is_none() {
                return Err("/credentials/sets returned incomplete association set roots".into());
            }
        }

        let enrolled = desk_after["enrolled"].as_u64().unwrap_or(0) as usize;
        let poll_options = desk_after["poll"]["options"].as_array().map_or(0, Vec::len);
        let faucet_lamports = desk_after["faucet"]["lamports"].as_str().map(str::to_owned);
        let holder = holder_slot.map(|slot| EnrolledHolder { slot, attrs, blind });

        Ok((
            CredentialsSeedReport {
                status,
                enabled: true,
                gated_pool,
                era: Some(era),
                enrolled,
                faucet_lamports,
                poll_options,
                seeded_holder_slot: holder_slot,
            },
            holder,
        ))
    }

    /// Idempotently create and fund the default keyless `SovereignAgent` (`Brain::letters()`).
    fn seed_agent(
        &self,
        dir: &Path,
        network: &Value,
        lamports: u64,
        skip: bool,
    ) -> Result<AgentSeedReport, String> {
        if skip {
            return Ok(AgentSeedReport {
                status: "skipped_disabled".into(),
                address: None,
                treasury: 0,
                reserve: 0,
                epoch_cap: 0,
                reason: Some("--no-agent passed".into()),
            });
        }
        if network["agents"] != Value::Bool(true) {
            return Ok(AgentSeedReport {
                status: "skipped_unsupported".into(),
                address: None,
                treasury: 0,
                reserve: 0,
                epoch_cap: 0,
                reason: Some("network does not advertise agents (it names no beacon, or no proof of agents' moves)".into()),
            });
        }

        let (beacon, shape) = crate::agent::network_names(&network)?;
        let terms = demo_agent_terms(lamports, beacon);
        // Where proofs show an agent's moves its mind is a reflex ([`panzk_zkvm::solana_squared::agent::book::provable`]).
        let mind = if shape.is_some() { crate::agent::answers(256, u64::MAX) } else { Mind::Vk(Brain::letters().digest()) };
        let key = crate::agent::home(&terms, &mind, 0, shape);
        let address = hex::encode(address_of(&key));

        let find_agent = || -> Result<Option<Value>, String> {
            let list = self.ask("/agents", None)?;
            Ok(list
                .as_array()
                .and_then(|arr| arr.iter().find(|a| a["address"] == address).cloned()))
        };

        let mut created = false;
        if find_agent()?.is_none() {
            let make = MempoolAction::AgentCreate {
                terms_hex: hex::encode(terms.to_bytes()),
                mind_hex: hex::encode(mind.to_bytes()),
                number: 0,
                brain: None,
            };
            self.made(&make, || Ok(find_agent()?.is_some()))?;
            created = true;
            self.say(format_args!(
                "created keyless SovereignAgent {} (Brain::letters)",
                Pubkey::new_from_array(address_of(&key))
            ));
        }

        let current_val = find_agent()?.ok_or("SovereignAgent missing after create")?;
        let current_treasury = json_u64(&current_val["treasury"])?;
        let deficit = funding_deficit(current_treasury, lamports);

        if deficit == 0 {
            return Ok(AgentSeedReport {
                status: if created { "seeded" } else { "already_seeded" }.into(),
                address: Some(address),
                treasury: current_treasury,
                reserve: terms.reserve,
                epoch_cap: terms.epoch_cap,
                reason: None,
            });
        }

        let patron = self.user(dir, "patron")?;
        self.ensure_balance(&patron, deficit)?;
        let before = Agent::from_bytes(&unhex(
            "agent_hex",
            current_val["agent_hex"].as_str().ok_or("no agent_hex")?,
        )?)
        .ok_or("malformed agent_hex")?;
        let from = wide(&patron.account());
        let inst = self.m.step_chain()?.instance();
        let number = u64::from_le_bytes(fresh_secret()?[..8].try_into().expect("8 bytes"));

        let seq = patron.keys.send(|choice| {
            self.act(|slot| {
                let (account, _) = self.account_raw(&patron.account())?.ok_or("no patron account")?;
                let a = account.as_vk().ok_or("patron is not a VkAccount")?;
                let turn = patron.keys.turn(a, choice)?;
                let at = (narrow(&a.commitment).ok_or("patron commitment")?, turn.nonce, slot);
                let msg = crate::agent::word(
                    &inst,
                    &key,
                    &before,
                    &Move::Fund { from, lamports: deficit },
                    number,
                    &patron.account(),
                    -(deficit as i64),
                    at,
                    turn.vk(),
                )?;
                let auth_hex = turn.sign(&msg)?;
                let with = Some(AgentParty {
                    account: patron.account(),
                    new_commitment: COMMITMENT,
                    auth_hex,
                    signer_pubkey_hex: None,
                });
                Ok(turn.then(MempoolAction::AgentMove {
                    address_hex: address.clone(),
                    what: AgentAct::Fund { lamports: deficit },
                    number,
                    with,
                }))
            })
        })?;
        self.certified()?;

        let after_treasury = self.until("agent treasury funded", || {
            let a = find_agent()?.ok_or("agent vanished")?;
            let t = json_u64(&a["treasury"])?;
            Ok((t >= lamports).then_some(t))
        })?;
        self.say(format_args!(
            "funded keyless SovereignAgent {} +{deficit} lamports (treasury={after_treasury}, reserve={}, batch {seq})",
            Pubkey::new_from_array(address_of(&key)),
            terms.reserve
        ));

        Ok(AgentSeedReport {
            status: "seeded".into(),
            address: Some(address),
            treasury: after_treasury,
            reserve: terms.reserve,
            epoch_cap: terms.epoch_cap,
            reason: None,
        })
    }

    /// Proof genesis opens its concentrated pool and house book with no
    /// spendable demo purse. Rich rehearsals still fund the house.
    fn takers_only(&self) -> bool {
        self.m.genesis_markets.as_ref().is_some_and(|m| m.proof_shapes.is_some() && m.house_lamports == 0)
    }

    /// Inspect live pool and secondary market reserves.
    fn verify_markets(&self, network: &Value) -> Result<MarketsSeedReport, String> {
        let state = self.ask("/state", None)?;
        let pool_lamports = state["pool"]["lamports"]
            .as_str()
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(0);
        let pool_tokens = state["pool"]["tokens"]
            .as_str()
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(0);
        let proved_pool_lamports = state["provedPool"]["lamports"]
            .as_str()
            .and_then(|s| s.parse::<u64>().ok());

        let markets_enabled = network["markets"] == Value::Bool(true);
        let (mut books, mut claims_markets, mut scoring_dealers, mut dark_ladder_bins, mut hall_goods) = (0, 0, 0, 0, 0);
        let (mut autopoietic_venues, mut polytope_covers) = (0, 0);
        if self.takers_only() && !markets_enabled {
            return Err("the network does not advertise its proof markets".into());
        }
        if markets_enabled {
            let m = self.ask("/markets", None)?;
            if self.takers_only() {
                let proved = |v: &Value| v["takersOnly"] == true && v["proofMode"] == "l1_proof";
                let house = m["books"].as_array().and_then(|books| books.iter().find(|b| b["house"] == true));
                if !proved(&m["clmm"]) || !house.is_some_and(proved) {
                    return Err("expected a proof-settled concentrated pool and house book for takers".into());
                }
            }
            if !m.is_null() {
                books = m["books"].as_array().map_or(0, Vec::len);
                if let Some(claims) = m["claims"].as_array() {
                    claims_markets = claims.len();
                    scoring_dealers = claims.iter().filter(|c| c["dealer"].is_object()).count();
                }
                dark_ladder_bins = m["darkLadder"]["bins"].as_array().map_or(0, Vec::len);
                autopoietic_venues = m["autopoieticVenues"].as_array().ok_or("no venue list")?.len();
                polytope_covers = m["polytopeCovers"].as_array().ok_or("no portfolio covers field")?.len();
                if !self.takers_only() && (autopoietic_venues == 0 || dark_ladder_bins == 0 || !m["claims"].as_array().is_some_and(|cs|
                    cs.iter().any(|c| c["dealer"]["nurbsDensity"].as_array().is_some_and(|a| !a.is_empty())))) {
                    return Err("expected a funded venue, ladder depth and Q62 spline dealer on the demo network".into());
                }
                hall_goods = m["hall"]["market"]["goods"].as_array().map_or(0, Vec::len);
            }
        }

        let status = if pool_lamports > 0 && pool_tokens > 0 {
            "ready"
        } else {
            "unfunded"
        };
        Ok(MarketsSeedReport {
            status: status.into(),
            pool_lamports,
            pool_tokens,
            proved_pool_lamports,
            markets_enabled,
            books,
            claims_markets,
            scoring_dealers,
            dark_ladder_bins,
            autopoietic_venues,
            polytope_covers,
            hall_goods,
        })
    }

    /// Place the maker's order, unless the one before is still there: it is known by its escrow note, however busy the network is.
    fn seed_flow_maker(
        &self,
        dir: &Path,
        network: &Value,
        holder: Option<&EnrolledHolder>,
        enabled: bool,
        maker_lamports: u64,
    ) -> Result<FlowMakerSeedReport, String> {
        let report = |status: &str, window_len: usize, side: Option<maker::Side>, reason: Option<&str>| FlowMakerSeedReport {
            status: status.into(),
            window_len,
            maker_side: side.map(|s| s.name().into()),
            reason: reason.map(Into::into),
        };
        if !enabled {
            return Ok(report("skipped_disabled", 0, None, Some("--seed-flow-maker=false")));
        }
        if let Some(why) = no_flow(network, &self.ask("/state", None)?) {
            return Ok(report("skipped_unsupported", 0, None, Some(why)));
        }
        let Some(_alone) = maker::alone(dir)? else {
            return Ok(report("kept", 0, None, Some("`seed-demo --keep` keeps the maker of this directory")));
        };
        let mut kept = maker::Kept::load(dir)?;
        if let Some(o) = &kept.order {
            let stands = self.until("the maker's last order to arrive", || {
                let slot = json_u64(&self.ask("/next", None)?["slot"])?;
                let s = o.stands(&self.ask("/state", None)?, slot, maker::unix_s())?;
                Ok((s != maker::Stands::Sent).then_some(s))
            })?;
            if let maker::Stands::Rests(n) = stands {
                return Ok(report("already_seeded", n, Some(o.side), None));
            }
            kept.ended(stands);
        }
        // Whoever runs this once has said what it may take.
        let limits = maker::Limits { lamports: u64::MAX, orders: u64::MAX };
        let p = self.place(dir, network, holder, &mut kept, None, maker_lamports, limits)?.ok_or("no bound was given, and one was reached")?;
        self.collect(dir, &mut kept)?;
        Ok(report(p.status, p.window_len, Some(p.side), None))
    }

    /// Settle what the maker's orders cleared at: nobody else can open them, and what each was paid waits beside its escrow until its owner asks for it. One that was asked for a moment ago is looked at again
    /// later. How many are done with.
    fn collect(&self, dir: &Path, kept: &mut maker::Kept) -> Result<usize, String> {
        if kept.owed.is_empty() {
            return Ok(0);
        }
        let (state, now, all) = (self.ask("/state", None)?, maker::unix_s(), kept.owed.len());
        let escrow = |o: &maker::Order| decode_hex_exact::<32>("an order's escrow", &o.intent);
        let mut waits = vec![];
        for o in std::mem::take(&mut kept.owed) {
            // Settled, or paid in its block where Solana follows every leg.
            if crate::flow_claim::cleared_at(&state, &escrow(&o)?).is_some() {
                waits.push(o);
            }
        }
        kept.owed = waits;
        kept.save(dir)?;
        for i in 0..kept.owed.len() {
            let o = &kept.owed[i];
            if now.saturating_sub(o.sent) < maker::ON_ITS_WAY_S {
                continue;
            }
            let clear = crate::flow_claim::cleared_at(&state, &escrow(o)?).ok_or("it waited a moment ago")?;
            let pool = crate::book::PoolEnv::of(&self.m)?.ok_or("manifest missing genesis_pool")?;
            let cap = unhex("cap", &o.cap)?;
            let cap = KeeperFillCap::from_bytes(&cap).map_err(|e| format!("what opens the maker's order is not in its file as it was: {e:?}"))?;
            let scope = panzk_zkvm::solana_squared::shielded_note::scope(&self.m.step_chain()?.instance(), &pool.notes);
            let body = crate::flow_claim::settlement(&pool, &scope, &cap, &o.payout, &clear, self.m.bin_profile())?;
            self.ask("/flow-settle", Some(&body))?;
            kept.owed[i].sent = now;
            kept.save(dir)?;
        }
        Ok(all - kept.owed.len())
    }

    /// The maker's private wallet, by its key in the network's directory.
    fn maker_wallet(&self, dir: &Path) -> Result<([u8; 32], Wallet), String> {
        let maker_seed = load_or_create_key(&dir.join("keys/demo-maker.key"))?;
        let part = |label: &[u8]| -> [u8; 32] { digest50_framed(label, &[&maker_seed])[..32].try_into().expect("32 bytes") };
        let sk = part(b"solana-squared.demo-maker-sk/v1");
        Ok((sk, Wallet::from_seed(&part(b"solana-squared.demo-maker-wallet/v1"), &pool5_pk_prf(&sk))))
    }

    /// Have the shielded faucet pay the maker once. `/faucet` on a public front funds a public account, so this names the shielded one, on proof networks too.
    fn faucet_pays_maker(&self, dir: &Path) -> Result<(), String> {
        let (_, wallet) = self.maker_wallet(dir)?;
        let to = wallet.address(&wallet.index(&1u64.to_le_bytes()));
        let request = MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(to.0) };
        self.ask("/submit", Some(&serde_json::to_value(request).map_err(|e| e.to_string())?)).map(drop)
    }

    /// Make an order of the maker's, prove it and send it. `want`: its side, or whichever the maker has a note for. `None`: what it needs is more than `limits` leave of the day.
    #[allow(clippy::too_many_arguments)]
    fn place(
        &self,
        dir: &Path,
        network: &Value,
        holder: Option<&EnrolledHolder>,
        kept: &mut maker::Kept,
        want: Option<maker::Side>,
        maker_lamports: u64,
        limits: maker::Limits,
    ) -> Result<Option<Placed>, String> {
        kept.on(maker::unix_s());
        let flow_obj = network["flow"].as_object().ok_or("network advertises flow=null")?;
        let state = self.ask("/state", None)?;
        let epoch_key_hex = flow_obj.get("epochKey")
            .and_then(Value::as_str)
            .ok_or("network.flow missing epochKey")?;
        let flow_key = panzk_zkvm::solana_squared::flow_curve::FlowEpochKey::from_bytes(
            &unhex("flow.epochKey", epoch_key_hex)?,
        )
        .map_err(|e| format!("invalid network.flow.epochKey: {e:?}"))?;

        let pool_env = crate::book::PoolEnv::of(&self.m)?
            .ok_or("manifest missing genesis_pool while network advertises flow")?;
        let usd_asset = pool_env.shielded.asset;
        let venue_id = amm::flow_venue(&pool_env.shielded);
        let ladder = FlowLadder {
            base: json_u64(&network["flow"]["base"])?,
            step: json_u64(&network["flow"]["step"])?,
            size: json_u64(&network["flow"]["size"])?,
        };
        if pool_env.flow_key.as_ref() != Some(&flow_key) || pool_env.ladder != ladder {
            return Err("network Flow key or ladder differs from the manifest".into());
        }

        let (sk, wallet) = self.maker_wallet(dir)?;
        let payee_at = |nonce: u64| -> Payee { wallet.address(&wallet.index(&nonce.to_le_bytes())) };

        let wallet_rec = |r: &NoteRecord| {
            json!({
                "commitment": hex::encode(r.cm),
                "leafIndex": "0",
                "ciphertext": hex::encode(&r.kem[..]),
                "body": hex::encode(r.body),
            })
        };
        // Its unspent notes, and those of them that were in a sum that paid nobody: such a note is offered again only once it is a new one.
        let scan_owned = |state: &Value| -> Result<[Vec<(Owned, usize)>; 2], String> {
            let in_a_sum: BTreeSet<Hash> = state["openedNotes"].as_array().ok_or("missing /state openedNotes")?.iter().map(json_hash).collect::<Result<_, _>>()?;
            let of_val = &state["of"];
            let leaves: BTreeMap<Hash, usize> = of_val["leaves"]
                .as_array()
                .ok_or("state.of.leaves missing")?
                .iter()
                .enumerate()
                .map(|(i, cm)| Ok::<_, String>((json_hash(cm)?, i)))
                .collect::<Result<_, _>>()?;
            let spent: BTreeSet<Hash> = of_val["spent"]
                .as_array()
                .ok_or("state.of.spent missing")?
                .iter()
                .map(json_hash)
                .collect::<Result<_, _>>()?;
            let scope = panzk_zkvm::solana_squared::shielded_note::scope(
                &self.m.step_chain()?.instance(),
                &pool_env.notes,
            );
            let mut out = [vec![], vec![]];
            for rec in of_val["records"].as_array().ok_or("state.of.records missing")? {
                let cm = json_hash(&rec["commitment"])?;
                let kem_bytes = unhex("ciphertext", rec["ciphertext"].as_str().unwrap_or(""))?;
                let Ok(kem) = kem_bytes.try_into() else { continue };
                let Ok(body) = decode_hex_exact("body", rec["body"].as_str().unwrap_or("")) else {
                    continue;
                };
                let nr = NoteRecord { kem: Box::new(kem), body, cm };
                let opened: Vec<Owned> = match rec["sealed"].as_str() {
                    None => nr.open(&wallet, &sk).into_iter().collect(),
                    Some(s) => match hex::decode(s) {
                        Ok(b) => nr.open_payout(&wallet, &sk, &b, [NATIVE, usd_asset]),
                        Err(_) => vec![],
                    },
                };
                for owned in opened {
                    if let Some(&leaf_idx) = leaves.get(&owned.note.commitment())
                    {
                        let nf = pool5_nullifier(
                            &owned.key,
                            &owned.note.commitment(),
                            leaf_idx as u64,
                            &scope,
                        );
                        if !spent.contains(&nf) {
                            out[usize::from(in_a_sum.contains(&nf))].push((owned, leaf_idx));
                        }
                    }
                }
            }
            Ok(out)
        };

        let [owned_notes, in_a_sum] = scan_owned(&state)?;
        let min_sol = maker_lamports.max(50_000_000);
        let min_usd = ladder.collateral(FlowSide::Sell, 32).ok_or("invalid sale lot")?;

        // The largest note of an asset, if it has so much.
        let largest = |notes: &[(Owned, usize)], asset: u64, least: u64| {
            notes.iter().filter(|(o, _)| o.note.asset_id == amm::note_asset(asset) && o.note.amount >= least).max_by_key(|(o, _)| o.note.amount).copied()
        };
        // A purchase that is asked for by name takes a smaller note too: what it had of its sales.
        let least_buy = ladder.collateral(FlowSide::Buy, 96).and_then(|n| n.checked_add(crate::book::CLEARING_FEE)).ok_or("invalid purchase lot")?;
        // With no side asked for, prefer selling tUSD, so that a visitor buying tUSD with SOL crosses directly, and
        // when the token faucet exists, do not turn its spare SOL into another buy.
        let sells = match want {
            Some(side) => side.flow() == FlowSide::Sell,
            None => pool_env.pays[1] >= min_usd || largest(&owned_notes, usd_asset, min_usd).is_some(),
        };
        if sells && pool_env.pays[1] < min_usd && largest(&owned_notes, usd_asset, min_usd).is_none() {
            return Err("the maker has no test tokens to sell, and this network's faucet gives none".into());
        }
        let pick_note = |notes: &[(Owned, usize)]| -> Option<(Owned, usize, bool)> {
            let (asset, least) = if sells { (usd_asset, min_usd) } else { (NATIVE, if want.is_some() { least_buy } else { min_sol }) };
            largest(notes, asset, least).map(|(o, i)| (o, i, sells))
        };

        if pick_note(&owned_notes).is_none() {
            if let Some((owned, at, _)) = pick_note(&in_a_sum) {
                let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).ok_or("SparsePool5Tree::new failed")?;
                for cm in state["of"]["leaves"].as_array().ok_or("state.of.leaves")? {
                    tree.insert(json_hash(cm)?).ok_or("SparsePool5Tree::insert failed")?;
                }
                let scope = panzk_zkvm::solana_squared::shielded_note::scope(&self.m.step_chain()?.instance(), &pool_env.notes);
                let asset = if sells { usd_asset } else { NATIVE };
                let (spending, record) = crate::flow_claim::renewal(&scope, (&owned, at as u32), asset, &tree, &payee_at(4))?;
                let seed = fresh_secret()?;
                let spend = spending.prove_for(self.m.bin_profile(), seed, pool_env.shielded.on_l1()).map_err(|e| format!("a renewal: {e:?}"))?;
                let mut body = json!({ "spend": hex::encode(spend.to_bytes()), "kept": wallet_rec(&record) });
                if self.m.genesis_credentials.as_ref().is_some_and(|c| c.gated_pool) {
                    let h = holder.ok_or("gated_pool enabled but no enrolled demo credential available for maker admission")?;
                    body["admission"] = Value::String(self.build_pool_admission(h, &spending, seed)?);
                }
                self.ask("/renew", Some(&body))?;
                self.say(format_args!("maker: made a new note of one that was in a sum which paid nobody"));
            } else if sells {
                self.faucet_pays_maker(dir)?;
            } else {
                let maker_acct = self.user(dir, "flow-maker")?;
                let need = min_sol.checked_add(ACTION_FEE).ok_or("maker_lamports overflow")?;
                let takes = funding_deficit(self.holds(&maker_acct)?, need);
                let taken = kept.lamports.checked_add(takes).ok_or("lamports of a day")?;
                if taken > limits.lamports {
                    return Ok(None);
                }
                // It counts before it is gone: a maker that is stopped here takes less today, and never more.
                kept.lamports = taken;
                kept.save(dir)?;
                self.ensure_balance(&maker_acct, need)?;
                let to = payee_at(1);
                let salt_seed = fresh_secret()?;
                let (note, rec) = amm::pay_to(&to, NATIVE, min_sol, &salt_seed)?;
                let inst = self.m.step_chain()?.instance();
                maker_acct.keys.send(|choice| {
                    self.act(|slot| {
                        let (acct, _) = self
                            .account_raw(&maker_acct.account())?
                            .ok_or("missing flow-maker account")?;
                        let v = acct.as_vk().ok_or("flow-maker not VkAccount")?;
                        maker_acct.keys.turn(v, choice)?.shields(&inst, pool_env.notes, (&note, &rec), ACTION_FEE, slot)
                    })
                })?;
                self.certified()?;
                self.say(format_args!("shielded {min_sol} lamports into DRGPOOL5 note for demo FlowCurve maker"));
            }
        }
        let ((owned, leaf_idx, sell), latest_state) = self.until("unspent maker collateral in /state", || {
            let state = self.ask("/state", None)?;
            Ok(pick_note(&scan_owned(&state)?[0]).map(|note| (note, state)))
        })?;
        let slot = json_u64(&latest_state["slot"])?;
        let until = slot.saturating_add(MAKER_HORIZON_SLOTS);
        let side = if sell { FlowSide::Sell } else { FlowSide::Buy };
        // Choose a generous crossing limit tick (sell down to tick 32, buy up to tick 96) so the
        // first stranger's swap crosses cleanly against the maker + AMM pool.
        let limit_tick: u8 = if sell { 32 } else { 96 };
        let gives = if sell { usd_asset } else { NATIVE };
        let collateral_per_lot = ladder
            .collateral(side, limit_tick)
            .ok_or("flow ladder collateral out of range")?;
        let max_spend = if sell {
            owned.note.amount.min(100_000_000)
        } else {
            owned.note.amount.min(min_sol)
        };
        let rate = if side == FlowSide::Buy { crate::book::CLEARING_FEE } else { 0 };
        let unit = collateral_per_lot.checked_add(rate).ok_or("flow lot overflow")?;
        let lot_qty = (max_spend / unit).max(1);
        let amount = lot_qty
            .checked_mul(collateral_per_lot)
            .filter(|a| *a <= owned.note.amount)
            .ok_or("maker note too small for one flow lot")?;

        let spec = FlowOrderSpec { side, lot_qty, limit_tick };
        let to = payee_at(2);
        let back = payee_at(3);
        let s1 = fresh_secret()?;
        let s2 = fresh_secret()?;
        let s3 = fresh_secret()?;

        let (paid, mut payout_rec) = amm::pay_to(&to, gives, amount, &s1)?;
        let payee = FlowPayee {
            money_owner: paid.owner_root,
            goods_owner: paid.owner_root,
            salt: paid.salt,
        };
        let cap = KeeperFillCap {
            venue_id,
            spec,
            collateral_per_lot,
            amount,
            owner: paid.owner_root,
            salt: s2[..24].try_into().expect("24 bytes"),
            to: payee,
        };
        let escrow = cap.escrow(&amm::note_asset(NATIVE), &amm::note_asset(usd_asset));
        payout_rec.cm = escrow.commitment();

        let third = cap.third_output(&escrow, pool_env.shielded.on_l1()).ok_or("flow fee overflow")?;
        let (change, kept_rec) = amm::pay_to(&back, gives, owned.note.amount.checked_sub(amount).and_then(|n| n.checked_sub(third.amount)).ok_or("flow budget including fee")?, &s3)?;
        let made = [escrow, change, third];

        let (ct_bytes, flow_admit_hex) = admitted_order(&pool_env, &flow_key, &cap, self.m.bin_profile())?;

        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH)
            .ok_or("SparsePool5Tree::new failed")?;
        for cm_val in latest_state["of"]["leaves"].as_array().ok_or("state.of.leaves")? {
            tree.insert(json_hash(cm_val)?)
                .ok_or("SparsePool5Tree::insert failed")?;
        }
        let scope = panzk_zkvm::solana_squared::shielded_note::scope(
            &self.m.step_chain()?.instance(),
            &pool_env.notes,
        );
        let binding = flow_order_binding_with(&scope, &venue_id, until, &ct_bytes, FlowOrderCrowd::PublicMaker);
        let spending = Spending::new(scope, binding, &owned, leaf_idx as u32, &tree, made, 0)
            .ok_or("Spending::new failed for maker note")?;
        let proof_seed = fresh_secret()?;
        let profile = self.m.bin_profile();
        let spend = spending
            .prove_for(profile, proof_seed, pool_env.shielded.on_l1())
            .map_err(|e| format!("Spending::prove_for: {e:?}"))?;


        let mut body = json!({
            "venueId": hex::encode(venue_id),
            "until": until.to_string(),
            "spend": hex::encode(spend.to_bytes()),
            "flowCiphertext": hex::encode(&ct_bytes),
            "flowAdmit": flow_admit_hex,
            "payout": wallet_rec(&payout_rec),
            "change": wallet_rec(&kept_rec),
            "epochKey": epoch_key_hex,
            "crowd": FlowOrderCrowd::PublicMaker.as_str(),
        });

        if pool_env.shielded.on_l1() {
            body["keeperCap"] = json!(hex::encode(cap.to_bytes()));
        }
        // If the shielded pool is credential-gated, attach a real zero-knowledge Admission proof.
        if self.m.genesis_credentials.as_ref().is_some_and(|c| c.gated_pool) {
            let h = holder.ok_or("gated_pool enabled but no enrolled demo credential available for maker admission")?;
            let admission_hex = self.build_pool_admission(h, &spending, proof_seed)?;
            body["admission"] = Value::String(admission_hex);
        }

        let side = maker::Side::of(side);
        let intent = hex::encode(payout_rec.cm);
        // Kept before the POST, so that a lost response or a restart finds this order and does not send another.
        kept.orders = kept.orders.saturating_add(1);
        kept.order = Some(maker::Order {
            side,
            limit: limit_tick,
            intent,
            change: hex::encode(kept_rec.cm),
            until,
            sent: maker::unix_s(),
            waited: false,
            over: false,
            cap: hex::encode(cap.to_bytes()),
            payout: wallet_rec(&payout_rec),
        });
        kept.save(dir)?;
        let reply = self.ask("/swap", Some(&body))?;
        let mut order = kept.order.clone().expect("it was put there");
        let placed = if reply["waits"] == false && reply["met"] == false {
            // Somebody waited, and on the same side.
            (maker::Stands::Unmet, 0)
        } else if reply["waits"] != true && reply["pendingSelfSettle"] != true && !reply["money"].is_string() {
            return Err("maker was not admitted to the window and did not clear".into());
        } else {
            self.until("maker escrow in window or its change in certified leaves", || {
                let state = self.ask("/state", None)?;
                let s = order.stands(&state, 0, maker::unix_s())?;
                Ok((s != maker::Stands::Sent).then(|| (s, state["window"].as_array().map_or(0, Vec::len))))
            })?
        };
        let (status, window_len) = match placed {
            (maker::Stands::Rests(n), _) => ("seeded", n),
            (maker::Stands::Cleared, n) => ("cleared", n),
            (maker::Stands::Nothing, n) => ("cleared_with_nothing", n),
            (maker::Stands::Unmet, n) => ("unmet", n),
            (_, n) => ("gone", n),
        };
        // Once it was seen to wait, or in a sum, that it is not there any more says something.
        order.waited = matches!(status, "seeded" | "unmet");
        kept.order = Some(order);
        kept.save(dir)?;
        self.say(format_args!("maker {status} ({}, lots={lot_qty}, tick={limit_tick}, window={window_len})", side.name()));
        Ok(Some(Placed { status, window_len, side }))
    }

    fn build_pool_admission(
        &self,
        h: &EnrolledHolder,
        spending: &Spending,
        spend_seed: [u8; 32],
    ) -> Result<String, String> {
        let desk = self.ask("/credentials", None)?;
        let tree_val = self.ask("/credentials/tree", None)?;
        let sets_val = self.ask("/credentials/sets", None)?;

        let p = &desk["venues"]["pool"];
        let issuer_bytes = unhex("issuer", desk["issuer"].as_str().ok_or("no issuer")?)?;
        let policy = CredentialPolicy {
            venue: json_hash(&p["venue"])?,
            issuer: PqVerifierKey::MlDsa44 { public_key: issuer_bytes.clone() },
            schema_id: json_u64(&p["schema"])?,
            must_show: json_u64(&p["must_show"])?,
            shown: [
                json_u64(&p["shown"][0])?,
                json_u64(&p["shown"][1])?,
                json_u64(&p["shown"][2])?,
                json_u64(&p["shown"][3])?,
                json_u64(&p["shown"][4])?,
                json_u64(&p["shown"][5])?,
            ],
            range: (json_u64(&p["range"][0])?, json_u64(&p["range"][1])?),
            association: p["association"].as_u64().map(|d| d as usize),
            profile: match p["profile"].as_str() {
                Some("everyday80") => BinZkProfile::Everyday80,
                Some("standard128") | None => crate::doors::PROFILE,
                Some(other) => return Err(format!("unknown pool credential profile: {other}")),
            },
        };

        let mut cred_tree = QuadMerkleTree::new(UNIFORM_CRED_DEPTH);
        for (i, l) in tree_val["leaves"].as_array().ok_or("no leaves")?.iter().enumerate() {
            let leaf = json_hash(l)?;
            if leaf != [0; 32] {
                cred_tree.set_leaf(i, leaf).map_err(|e| format!("set_leaf: {e:?}"))?;
            }
        }
        let att_val = &tree_val["attestation"];
        let attestation = IssuerRootAttestation {
            issuer_vk: PqVerifierKey::MlDsa44 { public_key: issuer_bytes },
            issuer_epoch: json_u64(&att_val["issuer_epoch"])?,
            cred_root: json_hash(&att_val["cred_root"])?,
            signature: PqSignature::MlDsa44(unhex(
                "attestation.signature",
                att_val["signature"].as_str().ok_or("no signature")?,
            )?),
        };
        let cred = Credential {
            schema_id: json_u64(&desk["schema"])?,
            attrs: h.attrs,
            blind: h.blind,
            slot: h.slot,
            path: cred_tree.path(h.slot as usize).map_err(|e| format!("cred path: {e:?}"))?,
            attestation,
        };

        let mut clean = CleanAssociationTree::new(SETS_DEPTH).map_err(|e| format!("{e:?}"))?;
        for pair in sets_val["clean"].as_array().ok_or("no clean set")? {
            clean
                .insert_clean(json_u64(&pair[0])?, json_hash(&pair[1])?)
                .map_err(|e| format!("insert_clean: {e:?}"))?;
        }
        let mut bad = BadDepositGapTree::new(SETS_DEPTH).map_err(|e| format!("{e:?}"))?;
        for place in sets_val["bad"].as_array().ok_or("no bad set")? {
            bad.sanction_deposit(json_u64(place)?)
                .map_err(|e| format!("sanction_deposit: {e:?}"))?;
        }

        let era = json_u64(&desk["era"])?;
        let admission = admission_for_spend(
            &policy,
            &cred,
            era,
            spending,
            spend_seed,
            Some((&clean, &bad)),
            fresh_secret()?,
        )?;
        Ok(hex::encode(admission.to_bytes().map_err(|e| format!("{e:?}"))?))
    }

    /// Idempotently seed a funded Pareto bounty contract where the network supports contracts and offers exist.
    fn seed_bounty(
        &self,
        args: &SeedDemoArgs,
        network: &Value,
    ) -> Result<BountySeedReport, String> {
        let state = self.ask("/state", None)?;
        let contracts = state["contracts"].as_array().cloned().unwrap_or_default();
        if let Some(open) = contracts
            .iter()
            .find(|c| json_u64(&c["bounty"]).is_ok_and(|b| b > 0))
        {
            return Ok(BountySeedReport {
                status: "already_seeded".into(),
                contracts_total: contracts.len(),
                contract_address: open["address"].as_str().map(str::to_owned),
                bounty_lamports: json_u64(&open["bounty"]).unwrap_or(0),
                reason: None,
            });
        }
        if network["contracts"] != true {
            return Ok(BountySeedReport {
                status: "skipped_unsupported".into(),
                contracts_total: contracts.len(),
                contract_address: None,
                bounty_lamports: 0,
                reason: Some("network does not advertise contracts".into()),
            });
        }

        let offers_dir = args.offers.clone().or_else(|| {
            let candidate = args.dir.join("offers");
            candidate.join("offers.json").is_file().then_some(candidate)
        });
        let Some(offers_dir) = offers_dir else {
            return Ok(BountySeedReport {
                status: "skipped_no_offers".into(),
                contracts_total: contracts.len(),
                contract_address: None,
                bounty_lamports: 0,
                reason: Some("pass --offers <dir> (generated by `solana-squared bounty offers`) to seed an on-chain bounty contract".into()),
            });
        };

        let artifacts_dir = args
            .artifacts
            .clone()
            .or_else(|| std::env::var_os("SSQ_FLOOR_DIR").map(PathBuf::from))
            .unwrap_or_else(crate::book::statements_dir);

        let o: Value = serde_json::from_slice(
            &fs::read(offers_dir.join("offers.json"))
                .map_err(|e| format!("{}/offers.json: {e}", offers_dir.display()))?,
        )
        .map_err(|e| format!("offers.json: {e}"))?;

        let first_circuit_hex = o["genesis"]["circuit"]
            .as_str()
            .ok_or("offers.json missing genesis.circuit")?;
        let circuit = crate::book::circuit("genesis circuit", first_circuit_hex)?;
        let floor = FloorSpec {
            unit: json_u64(&o["unit"])?,
            count: json_u64(&o["count"])?,
        };
        crate::bounty::may_fund(
            &floor,
            args.bounty_reward,
            &Contract::new(circuit.clone()),
            args.bounty_principal,
            args.bounty_pool,
        )?;

        let owner_secret = load_or_create_key(&args.dir.join("keys/user-bob.key"))?;
        let owner_key = SigningKey::from_bytes(&owner_secret);
        let owner_hex = hex::encode(owner_key.verifying_key().to_bytes());

        // Reuse an unfunded contract for this owner + genesis circuit if a previous run stopped midway.
        let address = if let Some(unfunded) = contracts
            .iter()
            .find(|c| c["owner"] == owner_hex && c["circuit"] == first_circuit_hex)
        {
            unfunded["address"]
                .as_str()
                .ok_or("contract missing address")?
                .to_string()
        } else {
            let number = contracts
                .iter()
                .filter(|c| c["owner"] == owner_hex)
                .count() as u64;
            let terms = BountyTerms {
                owner: owner_key.verifying_key().to_bytes(),
                floor,
                reward: args.bounty_reward,
                genesis: circuit_name(&circuit),
                admits: interface(&artifacts_dir)?.digest(),
                ratchets: Ratchets::read(&artifacts_dir)?.digest(),
                number,
            };
            let mut w = BinWriter::new();
            write_bounty_terms(&mut w, &terms);
            let cert_name = o["genesis"]["certificate"]
                .as_str()
                .ok_or("offers.json missing genesis.certificate")?;
            let cert_bytes = fs::read(offers_dir.join(cert_name))
                .map_err(|e| format!("{}/{cert_name}: {e}", offers_dir.display()))?;
            let action = MempoolAction::BountyCreate {
                terms_hex: hex::encode(w.finish()),
                circuit_code_hex: hex::encode(circuit.code()),
                statement_words: serde_json::from_value(o["genesis"]["statement"].clone())
                    .map_err(|e| format!("genesis.statement: {e}"))?,
                zolean_cert_hex: hex::encode(cert_bytes),
            };
            let key = home_of(
                &vk_of(&VkDesc::Bounty(terms)),
                Some(&short(&terms.floor_digest())),
                &short(&terms.first()),
                0,
            );
            let addr = hex::encode(address_of(&key));
            self.made(&action, || {
                let s = self.ask("/state", None)?;
                Ok(s["contracts"]
                    .as_array()
                    .is_some_and(|l| l.iter().any(|c| c["address"] == addr)))
            })?;
            addr
        };

        let sponsor = self.user(&args.dir, "alice")?;
        let total = args
            .bounty_principal
            .checked_add(args.bounty_pool)
            .ok_or("bounty total overflow")?;
        self.ensure_balance(&sponsor, total)?;
        let to = key_of(&decode_hex_exact("contract address", &address)?);
        let salt = crate::bounty::salt()?;
        let inst = self.m.step_chain()?.instance();

        sponsor.keys.send(|choice| {
            self.act(|slot| {
                let (acct, _) = self
                    .account_raw(&sponsor.account())?
                    .ok_or("missing sponsor account")?;
                let v = acct.as_vk().ok_or("sponsor not VkAccount")?;
                let before = narrow(&v.commitment).ok_or("sponsor commitment")?;
                let turn = sponsor.keys.turn(v, choice)?;
                let tx = tx_of(&salt, &[], [sponsor.account(), to].into_iter());
                let leg = Claim::Leg {
                    tx,
                    key: sponsor.account(),
                    commitment: COMMITMENT,
                    moves: Moves::lamports(-(total as i64)),
                    before,
                    vk: turn.vk(),
                    nonce: turn.nonce,
                    slot,
                };
                let auth_hex = turn.sign(&leg.digest(&inst).ok_or("bounty fund leg")?)?;
                Ok(turn.then(MempoolAction::BountyFund {
                    address_hex: address.clone(),
                    salt,
                    principal: args.bounty_principal,
                    bounty: args.bounty_pool,
                    fee: 0,
                    from: sponsor.account(),
                    from_new_commitment: COMMITMENT,
                    auth_hex,
                    signer_pubkey_hex: None,
                }))
            })
        })?;
        self.certified()?;

        let after_state = self.ask("/state", None)?;
        let contracts_after = after_state["contracts"].as_array().cloned().unwrap_or_default();
        self.say(format_args!(
            "seeded funded bounty contract {address} (principal={}, bounty={})",
            args.bounty_principal, args.bounty_pool
        ));

        Ok(BountySeedReport {
            status: "seeded".into(),
            contracts_total: contracts_after.len(),
            contract_address: Some(address),
            bounty_lamports: args.bounty_pool,
            reason: None,
        })
    }
}

/// A local demo cohort can run the markets alone, without the credential and order demos.
pub(crate) fn seed_local_markets(dir: &Path) -> Result<MarketsSeedReport, String> {
    let args = SeedDemoArgs::for_localnet(dir);
    let seeder = Seeder::open(&dir.join("network.toml"), &args.payer_key, Duration::from_secs(args.patience_s))?;
    seeder.certified()?;
    seeder.seed_markets(dir)?;
    seeder.verify_markets(&seeder.ask("/network", None)?)
}

/// Idempotently seed a live Solana² network so every visitor surface is populated.
pub fn seed_demo(args: &SeedDemoArgs) -> Result<SeedReport, String> {
    let manifest_path = args
        .manifest
        .clone()
        .unwrap_or_else(|| args.dir.join("network.toml"));
    let seeder = Seeder::open(&manifest_path, &args.payer_key, Duration::from_secs(args.patience_s))?;
    let (batches, _) = seeder.certified()?;
    let network = seeder.ask("/network", None)?;
    let vault = network["vault"]
        .as_str()
        .map(str::to_owned)
        .unwrap_or_else(|| seeder.m.vault_address_hex.clone());
    let settled_by = network["settledBy"]
        .as_str()
        .unwrap_or("unknown")
        .to_string();

    seeder.seed_markets(&args.dir)?;
    let markets = seeder.verify_markets(&network)?;
    let (credentials, holder) = seeder.seed_credentials(&args.dir, &network)?;
    let agent = seeder.seed_agent(&args.dir, &network, args.agent_lamports, args.no_agent)?;
    let flow_maker = seeder.seed_flow_maker(
        &args.dir,
        &network,
        holder.as_ref(),
        args.seed_flow_maker,
        args.maker_lamports,
    )?;
    let bounty = seeder.seed_bounty(args, &network)?;

    Ok(SeedReport {
        vault,
        settled_by,
        batches,
        credentials,
        agent,
        markets,
        flow_maker,
        bounty,
    })
}

/// CLI entrypoint for `solana-squared seed-demo`.
pub fn run(args: &SeedDemoArgs) -> Result<(), String> {
    if args.keep {
        return maker::keep(args);
    }
    let report = seed_demo(args)?;
    println!(
        "{}",
        serde_json::to_string_pretty(&report).expect("SeedReport serializes to JSON")
    );
    Ok(())
}

/// Idempotently create and fund the default demo `SovereignAgent` (`Brain::letters()`).
/// Used by both `solana-squared agent seed` and `localnet up`.
pub fn seed_agent_idempotent(
    manifest: &Path,
    dir: &Path,
    payer_key: &Path,
    lamports: u64,
    patience: Duration,
) -> Result<String, String> {
    let seeder = Seeder::open(manifest, payer_key, patience)?;
    seeder.certified()?;
    let network = seeder.ask("/network", None)?;
    let rep = seeder.seed_agent(dir, &network, lamports, false)?;
    rep.address
        .ok_or_else(|| rep.reason.unwrap_or_else(|| "agent seeding skipped".into()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::Parser as _;

    #[derive(Debug, clap::Parser)]
    struct Wrap {
        #[command(flatten)]
        args: SeedDemoArgs,
    }

    #[test]
    fn demo_agent_terms_fit_and_suit_letters_brain() {
        let beacon = Beacon { depth: 9, roots: vec![[1, 2, 3, 4]] };
        let terms = demo_agent_terms(DEFAULT_AGENT_LAMPORTS, beacon.clone());
        assert!(terms.fits());
        let mind = Mind::Vk(Brain::letters().digest());
        assert!(terms.suits(&mind));
        assert_eq!(terms.reserve, DEFAULT_AGENT_LAMPORTS / 2);
        assert_eq!(terms.epoch_cap, DEFAULT_AGENT_LAMPORTS / 20);
        // Deterministic address matches journey::seed_agent's key derivation.
        let addr_a = crate::agent::home(&terms, &mind, 0, None);
        let addr_b = crate::agent::home(&demo_agent_terms(DEFAULT_AGENT_LAMPORTS, beacon), &mind, 0, None);
        assert_eq!(addr_a, addr_b);
    }

    #[test]
    fn funding_deficit_is_idempotent() {
        assert_eq!(funding_deficit(0, 2_000_000_000), 2_000_000_000);
        assert_eq!(funding_deficit(500_000_000, 2_000_000_000), 1_500_000_000);
        assert_eq!(funding_deficit(2_000_000_000, 2_000_000_000), 0);
        assert_eq!(funding_deficit(3_000_000_000, 2_000_000_000), 0);
    }

    #[test]
    fn holder_identity_is_deterministic_per_vault() {
        let secret = [0x42; 32];
        let vault_a = [0x11; 32];
        let vault_b = [0x22; 32];
        assert_eq!(
            derive_holder_identity(&secret, &vault_a),
            derive_holder_identity(&secret, &vault_a)
        );
        assert_ne!(
            derive_holder_identity(&secret, &vault_a),
            derive_holder_identity(&secret, &vault_b)
        );
    }

    #[test]
    fn seed_demo_args_parse_defaults_and_overrides() {
        let parsed = Wrap::try_parse_from([
            "seed-demo",
            "--dir",
            "/tmp/net",
            "--payer-key",
            "/tmp/net/keys/payer.key",
        ])
        .unwrap()
        .args;
        assert_eq!(parsed.agent_lamports, DEFAULT_AGENT_LAMPORTS);
        assert!(parsed.seed_flow_maker);
        assert!(!parsed.no_agent);
        assert_eq!(parsed.patience_s, 300);

        let custom = Wrap::try_parse_from([
            "seed-demo",
            "--dir",
            "/tmp/net",
            "--manifest",
            "http://127.0.0.1:18847/node",
            "--payer-key",
            "/tmp/net/keys/payer.key",
            "--no-agent",
            "--seed-flow-maker",
            "false",
            "--agent-lamports",
            "500000000",
        ])
        .unwrap()
        .args;
        assert!(custom.no_agent);
        assert!(!custom.seed_flow_maker);
        assert_eq!(custom.agent_lamports, 500_000_000);
        assert_eq!(
            custom.manifest.as_deref(),
            Some(Path::new("http://127.0.0.1:18847/node"))
        );
    }
}
