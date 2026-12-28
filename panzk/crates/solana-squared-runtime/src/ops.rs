// SPDX-License-Identifier: AGPL-3.0-or-later
//! What an operator, and a user without a wallet, does by hand: look over a node's configuration before it is started ([`check`]), ask the nodes and the vault
//! how they stand, read a log, and make the calls on L1 that anybody may make, which are the ones by which everybody is paid out.

use std::collections::{BTreeMap, BTreeSet};
use std::net::{SocketAddr, TcpListener};
use std::path::{Path, PathBuf};
use std::time::Duration;

use clap::Subcommand;
use dsig_solana_wire::bridge_vault::{Header, SETTLER};
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::crossing::{S_DATA, S_KEY, S_OWNER, SHELL_SEED, is_token as is_token_program, name_along};
use dsig_solana_wire::ledger_run::{ACCOUNT, BACK, CALL, VALUE, bytes, is_token};
use dsig_solana_wire::samasika::Staker;
use dsig_solana_wire::wind_out;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::blind_seq::Committee;
use panzk_zkvm::solana_squared::evidence::{Exit, VkDesc};
use panzk_zkvm::solana_squared::step::claims::{key_of, vk_of};
use panzk_zkvm::solana_squared::step::l1_claims::escape_message;
use panzk_zkvm::solana_squared::step::settle::Opening;
use panzk_zkvm::solana_squared::step::{Keys, Root, home_of, narrow, seed_in, wide};
use panzk_zkvm::solana_squared::{Account, NATIVE, net, solana_key};
use serde_json::{Value, json};
use sha2::{Digest as _, Sha256, Sha512};
use solana_address::Address as Pubkey;
use solana_signer::Signer as _;

use crate::book::{Held, PLAIN, PoolEnv, accounts_of, flows_of};
use crate::note_history::{self, History, Told};
use crate::config::{NetworkManifest, RoleConfig, RoleKind, decode_hex_exact, load_ed25519_signing_key, load_secret_32, load_solana_keypair};
use crate::l1::{L1Action, L1Adapter as _, L1Rpc, L1VaultSnapshot, MOST_ACCOUNTS, NoteOut, PreparedPayout, SolanaRpcL1Client, VaultClient, execution_name, is_opened_for};
use crate::wal::{Wal, WalRecord};

#[path = "ops_bond.rs"]
mod bond;
#[path = "ops_hash_tick.rs"]
pub mod hash_tick;
#[path = "ops_shares.rs"]
pub(crate) mod shares;
#[path = "ops_leaving.rs"]
pub(crate) mod leaving;
#[path = "ops_program_escape.rs"]
mod program_escape;
#[path = "ops_escape_door.rs"]
pub mod escape_door;

#[derive(Debug, Subcommand)]
pub enum Ops {
    /// Look over a node's configuration, keys, log and L1 without starting it or changing anything.
    Check {
        #[arg(long)]
        config: PathBuf,
        /// Do not ask L1.
        #[arg(long)]
        offline: bool,
    },
    /// The keys of a deployment: what each can do, and whether its file and what has to be with it are as they have to be.
    Keys {
        #[command(subcommand)]
        what: crate::keys::KeysCmd,
    },
    /// Whether the nodes of a network, or the one at a URL, can do their work, and how they stand. Fails when one cannot.
    Status {
        #[arg(long, required_unless_present = "url", conflicts_with = "url")]
        manifest: Option<PathBuf>,
        #[arg(long)]
        url: Option<String>,
        /// The whole of what each says, as JSON.
        #[arg(long)]
        json: bool,
    },
    /// Stand over a network while it runs, and fail when something is not as it has to be at every moment: one history, batches that go on, promises that are kept, a vault that holds what it
    /// owes, nodes that are ready when they say so.
    Watch(crate::watch::Options),
    /// What is in a node's write-ahead log. It is only read, so the node may be running.
    Wal {
        #[arg(long)]
        dir: PathBuf,
        /// Every record, and not only how many there are.
        #[arg(long)]
        records: bool,
    },
    /// Write what strangers are shown of a network to a file. Keep one of a network that you have something on: with it the calls below work when nobody serves the network any more.
    Manifest {
        /// A network's manifest, or the address of its front (`https://<host>/node`), as in every command that takes one.
        #[arg(long)]
        manifest: PathBuf,
        #[arg(long)]
        out: PathBuf,
    },
    /// The vault as L1 has it now, and who may replace each of its programs.
    Vault {
        #[arg(long)]
        manifest: PathBuf,
    },
    /// Send an action (`MempoolAction` in JSON) to the network and print the receipt.
    Submit {
        #[arg(long)]
        manifest: PathBuf,
        #[arg(long)]
        action: PathBuf,
    },
    /// When a network is over: print what each of its keys has on Solana, and with `--execute` send all of it to one address. Refuses while the vault holds anybody's lamports or nodes answer.
    Sweep(crate::sweep::Options),
    /// Bring the purse of everybody who settles back to what `bootstrap` gave it, out of the funder's key, and never more than so much in 24 hours. For a timer.
    Refill(crate::refill::Options),
    /// An account as a certified batch has it, with what proves it. Keep what this prints: `escape --kept` takes the account out of a frozen vault by it, as long as no later batch has settled.
    Account {
        #[arg(long)]
        manifest: PathBuf,
        #[arg(long, value_parser = address)]
        address: Pubkey,
        /// Ask this server in place of the network's: a follower (`solana-squared follow`).
        #[arg(long)]
        from: Option<String>,
    },
    /// Pay lamports into the vault for an account of the network.
    Deposit {
        #[command(flatten)]
        by: Payer,
        #[arg(long, value_parser = address)]
        to: Pubkey,
        #[arg(long)]
        lamports: u64,
        /// Who has them back if no batch takes them (default: the payer).
        #[arg(long, value_parser = address)]
        refund_to: Option<Pubkey>,
    },
    /// Have L1 pay everything that a settled batch pays and nobody has claimed: lamports to their addresses, and accounts home.
    Claim {
        #[command(flatten)]
        by: Payer,
        #[arg(long)]
        seq: u64,
        /// Ask this server for the batch in place of the network's: a follower (`solana-squared follow`).
        #[arg(long)]
        from: Option<String>,
    },
    /// End the epoch of a member of the committee, whose node is down, and sign that the committee of the entry comes after it. The member's seed is written over first:
    /// it votes on nothing more of the epoch and opens no order of it. A quorum's signatures make the hand-over on L1. Asked again, it signs the same entry again.
    HandOver {
        #[arg(long)]
        config: PathBuf,
        /// The next committee's entry (`Handoff::to_bytes`), in hex.
        #[arg(long)]
        entry_hex: String,
    },
    /// Freeze a vault whose committee is gone, for good, once L1 allows it.
    WindOut {
        #[command(flatten)]
        by: Payer,
    },
    /// Give back the entries of a frozen vault's queue that no batch took.
    Reclaim {
        #[command(flatten)]
        by: Payer,
        /// One entry (default: all of them).
        #[arg(long)]
        index: Option<u64>,
    },
    /// Take an account out of a frozen vault: a Solana account to its address, or lamports to where their holder says. Lamports that came to a key's address before its account was made
    /// go the same way. With `--notes`, the private notes of lamports of a wallet, one after another.
    Escape {
        #[command(flatten)]
        by: Payer,
        /// A StepExit custody bundle for a cover, ladder bin, venue share or dealer leg.
        /// Supply --signer-key for a public cell. A note includes its proof.
        #[arg(long, requires_all = ["address", "to"], conflicts_with_all = ["notes", "below", "one_time_key", "recovery_code", "kept", "from", "below_state"])]
        right: Option<PathBuf>,
        /// The account's address in the network.
        #[arg(long, value_parser = address, required_unless_present_any = ["notes", "flow_order", "link", "bundle"])]
        address: Option<Pubkey>,
        /// Rescue SOL and bridged tokens from an un-opened payment link (file path, '-' for stdin, 64-hex seed, or /take/<seed> URL) to `--to`.
        #[arg(long, requires = "to", conflicts_with_all = ["address", "notes", "flow_order", "bundle", "below", "signer_key", "one_time_key", "recovery_code", "right", "partition", "share"])]
        link: Option<String>,
        /// Submit a signed frozen-escape bundle JSON exported from the web wallet (works for passkey and recovery-code wallets without exporting any secret key).
        #[arg(long, conflicts_with_all = ["address", "notes", "flow_order", "link", "below", "signer_key", "one_time_key", "recovery_code", "right", "partition", "share"])]
        bundle: Option<PathBuf>,
        /// Explicit bridged SPL / Token-2022 mint pubkey when escaping a token registered dynamically after genesis.
        #[arg(long, value_parser = address)]
        mint: Option<Pubkey>,
        /// Withdraw the bridged-token goods leg of `--flow-order` instead of the SOL money leg.
        #[arg(long, requires = "flow_order")]
        goods: bool,
        /// A public share of this account, e.g. maker:0 for the first order book slot.
        #[arg(long, requires_all = ["address", "to"], conflicts_with_all = ["notes", "partition", "right", "below", "one_time_key", "recovery_code"])]
        share: Option<String>,
        /// The private notes of the wallet whose recovery code it is, all of them, to `--to`. Each is paid by a transaction that names neither the note nor the wallet; that they go to one address in
        /// one hour, everybody sees.
        #[arg(long, requires_all = ["to", "recovery_code"], conflicts_with_all = ["address", "below", "kept"])]
        notes: bool,
        /// Fetch certified coded rows directly from these seats (repeatable, defaults to manifest members on a frozen custody vault).
        #[arg(long, conflicts_with_all = ["kept", "from", "below_state", "right", "partition", "share"])]
        stripe_peer: Vec<String>,
        /// Withdraw a cleared order's pending SOL leg. Local binary file containing the 32-byte money key, 32-byte guard, then KeeperFillCap.
        #[arg(long, requires = "to", conflicts_with_all = ["address", "notes", "below", "kept"])]
        flow_order: Option<PathBuf>,
        /// Take this wallet's positive leg notes out of the claims market at --address.
        #[arg(long, requires_all = ["address", "to", "recovery_code"], conflicts_with_all = ["notes", "below", "kept"])]
        partition: bool,
        /// Where its lamports go (default: the same address on L1, which signs for that, with `--signer-key`; out of a vault beside a verifier it may name another).
        #[arg(long, value_parser = address)]
        to: Option<Pubkey>,
        /// The Ed25519 key of an account that a key signs for; for a Solana address, that address's own key.
        #[arg(long, conflicts_with = "one_time_key")]
        signer_key: Option<PathBuf>,
        /// The seed of the one-time keys of an account that has those. Their last key signs this, and may sign it for one address alone.
        #[arg(long)]
        one_time_key: Option<PathBuf>,
        /// A file with the recovery code of a wallet of the web app, whose account this is. The wallet's one-time keys are made of it.
        #[arg(long, conflicts_with_all = ["signer_key", "one_time_key", "below"])]
        recovery_code: Option<PathBuf>,
        /// The program key's JSON descriptor. Supply its owner's --signer-key and the --to address.
        #[arg(long, requires_all = ["address", "to", "signer_key"], conflicts_with_all = ["one_time_key", "recovery_code", "notes", "partition", "right", "share", "treasury", "legs", "home_below", "spl_account"])]
        program_key: Option<PathBuf>,
        /// Raw 165 bytes of a classic SPL account created here. Its owner signs and receives the lamports.
        #[arg(long, requires_all = ["address", "signer_key"], conflicts_with_all = ["one_time_key", "recovery_code", "notes", "partition", "right", "share", "treasury", "legs", "home_below"])]
        spl_account: Option<PathBuf>,
        /// Saved departure records and final program bytes for an account that crossed from Solana into a child.
        #[arg(long, requires_all = ["address", "below"], conflicts_with_all = ["signer_key", "one_time_key", "recovery_code", "notes", "partition", "right", "share", "treasury", "legs"])]
        home_below: Option<PathBuf>,
        /// Out of a vault beside a verifier, a treasury: a JSON file with its `floor` (50 bytes in hex), the code of its `circuit` in hex and the count that it had `released` in the settled state. Its owner,
        /// `--signer-key`, signs one update after another.
        #[arg(long, requires_all = ["address", "to", "signer_key"], conflicts_with_all = ["one_time_key", "recovery_code", "notes", "partition", "right", "share", "legs"])]
        treasury: Option<PathBuf>,
        /// Out of a vault beside a verifier, an account under a book's key: a JSON file with its legs in order, each `{"after": <commitment>, "lamports": n, "slot": <Solana's slot it is for>, "checked":
        /// <the account of the finished check>}`. For legs without `checked` it says what a proof has to be of, and does no more.
        #[arg(long, requires_all = ["address", "to"], conflicts_with_all = ["signer_key", "one_time_key", "recovery_code", "notes", "partition", "right", "share"])]
        legs: Option<PathBuf>,
        /// Universal frozen-vault escape for any `boundKey` program, venue, hall, contract, agent,
        /// or LP-tracked pool: a JSON descriptor pointing to a finished `BoundLegStatement`
        /// receipt of one of the vault's batch verifiers (`bound_receipt`, optional `nonce` for voucher crash-recovery), `names_hex`, `terms_hex`,
        /// `asset`, optional bridged SPL `(mint, decimals, reg_opening_hex)`, `l1_slot`, `tx_salt_hex`,
        /// optional `vk_path`, and optional `holder_address` (Mode 1 `--signer-key` or Mode 2
        /// `--one-time-key` / `--recovery-code`). Note: no standalone CLI prover for `BoundLegBook` is wired yet.
        #[arg(long, requires_all = ["address", "to"], conflicts_with_all = ["notes", "partition", "right", "share", "treasury", "legs", "program_key", "spl_account", "home_below", "below", "below_state", "flow_order", "number", "step", "leaves"])]
        program: Option<PathBuf>,
        /// The lamports that a treasury releases in all (default: what it has). The vault pays an account once: the rest stays in it for good.
        #[arg(long, requires = "treasury")]
        lamports: Option<u64>,
        /// The most that one update of the treasury releases, where its circuit does not release all at once.
        #[arg(long, requires = "treasury")]
        step: Option<u64>,
        /// The lamports that stay in the vault for good after the last step of a treasury or of the legs, said to go on without being asked.
        #[arg(long)]
        leaves: Option<u64>,
        /// Where the account was not made: the number that its address is of.
        #[arg(long, default_value_t = 0)]
        number: u64,
        /// For an account of a ledger inside the network: the ledger, by the accounts that lead to it, as `<account>/<account>`.
        #[arg(long, default_value = "")]
        below: String,
        /// What a node answered to `GET /ledger/<the first of those>`, which has the state of every ledger inside it, in a file. A node is asked when none is named.
        #[arg(long, requires = "below")]
        below_state: Option<PathBuf>,
        /// Ask this server for the account in place of the network's: a follower (`solana-squared follow`).
        #[arg(long)]
        from: Option<String>,
        /// Go by what `solana-squared account` printed, or a wallet kept, and ask nobody.
        #[arg(long, conflicts_with_all = ["from", "below"])]
        kept: Option<PathBuf>,
    },
    /// On the voter machine, write a short-lived approval for one stake.so bond.
    StakeApprove {
        #[arg(long)]
        manifest: PathBuf,
        #[arg(long, value_parser = address)]
        funder: Pubkey,
        #[arg(long)]
        signer_key: PathBuf,
        #[arg(long)]
        amount: Option<u64>,
        /// Replace a fully unbonded voter after its release slot, in the same transaction.
        #[arg(long, value_parser = address)]
        replace: Option<Pubkey>,
        #[arg(long)]
        out: PathBuf,
    },
    /// On the funding machine, verify the voter's approval and submit the bond.
    StakeSubmit {
        #[arg(long)]
        manifest: PathBuf,
        #[arg(long, visible_alias = "cold-authority-key")]
        funder_key: PathBuf,
        #[arg(long, value_parser = address)]
        staker: Pubkey,
        #[arg(long)]
        amount: Option<u64>,
        /// Replace a fully unbonded voter after its release slot, in the same transaction.
        #[arg(long, value_parser = address)]
        replace: Option<Pubkey>,
        #[arg(long)]
        approval: PathBuf,
    },
    /// Put up a stake, add to one that is there, or have it stand behind another staker. With separate funding and voting keys, the funder pays and controls withdrawal.
    /// A bond outside the producer roster has no voting weight.
    Stake {
        #[command(flatten)]
        by: StakeKey,
        /// Voter approving its stake.so registration on the funding machine.
        #[arg(long, requires = "funder_key", conflicts_with = "behind", required_unless_present = "staker_key")]
        signer_key: Option<PathBuf>,
        /// Amount in the token's least units. A producer defaults to its outstanding manifest stake.
        #[arg(long)]
        amount: Option<u64>,
        /// Legacy delegation target, independent of stake.so registration.
        #[arg(long, value_parser = address)]
        behind: Option<Pubkey>,
    },
    /// Start the withdrawal window. With --funder-key name the voter by public address.
    Unstake {
        #[command(flatten)]
        by: StakeKey,
        #[arg(long, value_parser = address, requires = "funder_key", required_unless_present = "staker_key")]
        staker: Option<Pubkey>,
        /// In the token's least units (default: all of it).
        #[arg(long)]
        amount: Option<u64>,
    },
    /// Collect an unbonded stake. On stake.so only the original funder can do this.
    Release {
        #[arg(long)]
        manifest: PathBuf,
        #[arg(long, visible_aliases = ["funder-key", "cold-authority-key"])]
        payer_key: PathBuf,
        /// Wallet whose existing associated token account receives the bond (stake.so only). Defaults to the funder.
        #[arg(long, value_parser = address)]
        payee: Option<Pubkey>,
        /// Voter's public address.
        #[arg(long, value_parser = address)]
        staker: Pubkey,
    },
}

#[derive(Debug, clap::Args)]
pub struct StakeKey {
    #[arg(long)]
    manifest: PathBuf,
    /// Single-key stake with the same voter and withdrawal authority.
    #[arg(long, required_unless_present = "funder_key", conflicts_with = "funder_key")]
    staker_key: Option<PathBuf>,
    /// Separate stake.so withdrawal authority. Pays the fees and supplies the tokens.
    #[arg(long, visible_alias = "cold-authority-key")]
    funder_key: Option<PathBuf>,
}

impl StakeKey {
    fn open_with(&self, m: &NetworkManifest) -> Result<(SolanaRpcL1Client, [u8; 32]), String> {
        let path = self.staker_key.as_deref().or(self.funder_key.as_deref()).ok_or("missing stake authority")?;
        Ok((SolanaRpcL1Client::from_manifest(m, Some(path), Some(path))?, load_solana_keypair(path)?.pubkey().to_bytes()))
    }
}

/// Who pays for a call on L1.
#[derive(Debug, clap::Args)]
pub struct Payer {
    #[arg(long)]
    manifest: PathBuf,
    /// The key that pays the fees, in hex or as the Solana CLI writes it.
    #[arg(long)]
    payer_key: PathBuf,
}

impl Payer {
    fn open(&self) -> Result<(NetworkManifest, SolanaRpcL1Client), String> {
        let m = NetworkManifest::load(&self.manifest)?;
        let l1 = SolanaRpcL1Client::from_manifest(&m, Some(&self.payer_key), None)?;
        Ok((m, l1))
    }
}

/// An address, as Solana writes it or in hex.
pub(crate) fn address(s: &str) -> Result<Pubkey, String> {
    s.parse().or_else(|_| decode_hex_exact::<32>("an address", s).map(Pubkey::new_from_array))
}

#[path = "ops_partition_escape.rs"]
mod partition_escape;

// --- HTTP ---

/// `GET` a node, or `POST` it `body`: what is under `ok`.
fn ask(url: &str, body: Option<&[u8]>, within: Duration) -> Result<Value, String> {
    let agent = ureq::AgentBuilder::new().timeout_connect(Duration::from_secs(3)).timeout(within).build();
    let sent = match body {
        Some(b) => agent.post(url).set("Content-Type", "application/json").send_bytes(b),
        None => agent.get(url).call(),
    };
    match sent {
        Ok(r) | Err(ureq::Error::Status(_, r)) => {
            let status = r.status();
            let mut v: Value = r.into_json().map_err(|e| format!("{url}: HTTP {status}, not JSON: {e}"))?;
            match v.get_mut("ok").map(Value::take) {
                Some(ok) if status == 200 => Ok(ok),
                _ => Err(v["error"].as_str().map_or_else(|| format!("{url}: HTTP {status}"), str::to_owned)),
            }
        }
        Err(e) => Err(e.to_string()),
    }
}

/// A look at a node: longer than a state machine that checks a batch may take to answer.
pub(crate) const LOOK: Duration = Duration::from_secs(12);

fn base(url: &str) -> &str {
    url.trim_end_matches('/')
}

#[path = "doctor.rs"]
pub(crate) mod doctor;

fn report(found: &[(Found, String)]) -> Result<(), String> {
    found.iter().for_each(|f| println!("{:<5} {}", f.0.word(), f.1));
    match found.iter().filter(|f| f.0 == Found::Bad).count() {
        0 => Ok(()),
        n => Err(format!("{n} of {} checks failed", found.len())),
    }
}

pub fn run(ops: Ops) -> Result<(), String> {
    match ops {
        Ops::Check { config, offline } => report(&check(&config, offline)),
        Ops::Keys { what } => crate::keys::run(&what),
        Ops::Status { manifest, url, json } => status(manifest.as_deref(), url, json),
        Ops::Watch(o) => crate::watch::run(&o),
        Ops::Sweep(o) => crate::sweep::run(&o),
        Ops::Refill(o) => crate::refill::run(&o),
        Ops::Wal { dir, records } => {
            let (all, torn) = Wal::read(&dir).map_err(|e| e.to_string())?;
            wal_lines(&all, records).iter().for_each(|l| println!("{l}"));
            if torn > 0 {
                println!("{torn} bytes of a record that is not whole at the end: being written now, or cut off when the node starts");
            }
            Ok(())
        }
        Ops::Manifest { manifest, out } => {
            let m = NetworkManifest::load(manifest)?.for_strangers();
            m.save(&out)?;
            println!("{}: the network {:?} of the vault {}", out.display(), m.name, Pubkey::new_from_array(m.vault_address()?));
            Ok(())
        }
        Ops::Vault { manifest } => {
            let m = NetworkManifest::load(manifest)?;
            let l1 = SolanaRpcL1Client::from_manifest(&m, None, None)?;
            let s = l1.observe_vault()?;
            let waiting: u64 = s.pending_deposits.iter().map(|d| d.lamports()).sum();
            print_json(&json!({
                "vault": Pubkey::new_from_array(m.vault_address()?).to_string(), "slot": s.slot, "next_batch": s.seq, "state_hex": hex::encode(&s.state),
                "trail_hex": hex::encode(s.trail), "frozen": s.frozen, "lamports": s.vault_lamports, "rent": s.rent_exempt_minimum,
                "staked": s.staked, "operator": Pubkey::new_from_array(m.operator_pubkey()?).to_string(), "bonded": s.bonded, "unbonding": s.unbonding, "released_at": (s.unbonding != 0).then_some(s.release_slot),
                "convicted": s.convicted,
                "last_settled_slot": s.last_settled_slot, "may_be_frozen_after": s.freezes_after(),
                "last_inbox_progress_slot": (s.force_slots != 0).then_some(s.last_inbox_progress_slot), "anybody_may_settle_after": s.forced_after(),
                "allow_forced_public_tx": s.allow_forced_public_tx,
                "entries": s.deposits_total_count, "entries_taken_in": s.inbox, "entries_waiting": s.pending_deposits.len(), "lamports_waiting": waiting,
                "escaped": s.escaped, "reclaimed": s.reclaimed, "programs": programs(&m, &l1)?,
            }))
        }
        Ops::Submit { manifest, action } => {
            let m = NetworkManifest::load(manifest)?;
            let text = std::fs::read(&action).map_err(|e| format!("{}: {e}", action.display()))?;
            let a: crate::wire::MempoolAction = serde_json::from_slice(&text).map_err(|e| format!("{}: {e}", action.display()))?;
            let body = serde_json::to_vec(&a).map_err(|e| e.to_string())?;
            print_json(&ask(&format!("{}/submit", base(&m.light_client_url)), Some(&body), crate::net::ANSWER_TIMEOUT)?)
        }
        Ops::Account { manifest, address, from } => print_json(&account(&asked_at(NetworkManifest::load(manifest)?, from), &address.to_bytes())?),
        Ops::Deposit { by, to, lamports, refund_to } => {
            let (_, l1) = by.open()?;
            let units = l1.deposit(lamports, &solana_key(&to.to_bytes()), refund_to.map(|k| k.to_bytes()))?;
            println!("{lamports} lamports for {to} are in the vault's queue ({units} units)");
            Ok(())
        }
        Ops::Claim { by, seq, from } => claim(&by, seq, from),
        Ops::HandOver { config, entry_hex } => {
            let c = RoleConfig::load(&config)?;
            let m = NetworkManifest::load(&c.network_manifest)?;
            let next = crate::handover::entry(&crate::book::unhex("entry_hex", &entry_hex)?).ok_or("entry_hex: not a committee's entry")?;
            let l1 = SolanaRpcL1Client::from_manifest(&m, None, None)?.observe_vault()?;
            println!("{}", hex::encode(crate::handover::close(&c, &m, &next, &l1)?));
            Ok(())
        }
        Ops::WindOut { by } => {
            let (_, l1) = by.open()?;
            l1.execute_action(&L1Action::WindOut)?;
            println!("the vault is frozen in its state before batch {}", l1.observe_vault()?.seq);
            Ok(())
        }
        Ops::Reclaim { by, index } => reclaim(&by, index),
        Ops::Escape { by, right: Some(path), address, to, signer_key, .. } => {
            let owner = key_of(&address.ok_or("--address")?.to_bytes());
            let recipient = to.ok_or("--to")?.to_bytes();
            let raw = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
            let key = signer_key.map(load_ed25519_signing_key).transpose()?.map(|k| solana_keypair::Keypair::new_from_array(k.to_bytes()));
            let (m, l1) = by.open()?;
            let units = l1.escape_right(&m, owner, recipient, key.as_ref(), &raw)?;
            println!("right paid to {} ({units} compute units)", Pubkey::new_from_array(recipient));
            Ok(())
        }
        Ops::Escape { by, partition: true, address: at, to, recovery_code, from, .. } =>
            partition_escape::escape(&by, at.ok_or("--address")?, to.ok_or("--to")?, &recovery_code.ok_or("--recovery-code")?, from),
        Ops::Escape { by, share: Some(which), address, to, signer_key, from, kept, .. } => {
            shares::take(&by, address.ok_or("--address")?, to.ok_or("--to")?, signer_key.as_deref(), &which, from, kept.as_deref())
        }
        Ops::Escape { by, link: Some(seed_or_url), to, from, kept, stripe_peer, mint, .. } => {
            escape_door::escape_link(&by, &seed_or_url, to.ok_or("--to")?, from, kept.as_deref(), &stripe_peer, mint)
        }
        Ops::Escape { by, bundle: Some(path), from, stripe_peer, .. } => {
            escape_door::escape_bundle(&by, &path, from, &stripe_peer)
        }
        Ops::Escape { by, to, from, stripe_peer, flow_order: Some(file), goods, .. } => {
            let (m, l1) = by.open()?;
            let vault = l1.observe_vault()?;
            if !vault.frozen {
                return Err("the vault is not frozen: collect the order in a batch".into());
            }
            let pool = PoolEnv::of(&m)?.ok_or("no shielded pool")?;
            let (notes, record, tier, custody, bridged) = if m.custody.is_some() {
                let pins = crate::l1::way_out::escape_pins(&m)?;
                if from.is_some() && stripe_peer.is_empty() {
                    let (_, notes, record, bridged) = light_notes(&asked_at(m.clone(), from), &pool)?;
                    (notes, record, pins.tier, Some(pins), bridged)
                } else {
                    let state = recovered(&m, &vault, &stripe_peer)?;
                    let (_, notes) = state.shielded(&pool, pins.instance)?;
                    let opening = state.ledger.escape(&pool.notes, 0).ok_or("no notes account")?;
                    let bridged = state.ledger.get(&pool.notes).and_then(|a| escape_door::OwnedBridgedToken::from_ledger(&state.ledger, a, &m.bridged_mints, None, None));
                    (notes, opening[1..].to_vec(), pins.tier, Some(pins), bridged)
                }
            } else {
                if !stripe_peer.is_empty() {
                    return Err("use --from for a vault that reads the account itself".into());
                }
                if goods {
                    return Err("bridged-token goods legs require a custody proof vault".into());
                }
                let out = pool.shielded.out.ok_or("notes that have no way out of this frozen vault")?;
                let (_, notes, record, _) = light_notes(&asked_at(m.clone(), from), &pool)?;
                (notes, record, out.tier, None, None)
            };
            // No server receives the file or a request identifying this order.
            let data = zeroize::Zeroizing::new(std::fs::read(file).map_err(|e| e.to_string())?);
            let (key, data) = data.split_first_chunk::<32>().ok_or("missing order key")?;
            let (guard, data) = data.split_first_chunk::<32>().ok_or("missing guard")?;
            let cap = panzk_zkvm::solana_squared::flow_keeper::KeeperFillCap::from_bytes(data).map_err(|e| format!("order: {e:?}"))?;
            let to = to.ok_or("--to")?.to_bytes();
            if goods {
                let pins = custody.ok_or("bridged-token goods legs require a custody proof vault")?;
                let bt = bridged.ok_or("no bridged mint registry opening found for this shielded pool")?;
                let item = notes.escape_goods_leg(&cap, (key, guard), &bt.mint, bt.decimals, &to, tier, crate::cli::fresh_secret()?)?;
                let amount = item.amount;
                l1.pay_frozen_token_item(&pins, &notes, &record, &bt.bridge_opening, item, None)?;
                println!("{amount} bridged token units paid from the cleared order");
            } else {
                let item = notes.escape_leg(&cap, (key, guard), &to, tier, crate::cli::fresh_secret()?)?;
                has_room(&l1, &to, item.amount)?;
                let amount = item.amount;
                if let Some(pins) = custody {
                    l1.pay_frozen_item(&pins, &notes, &record, item)?;
                } else {
                    l1.pay_flow_leg(&m, &vault, &notes, &record, item)?;
                }
                println!("{amount} lamports paid from the cleared order");
            }
            Ok(())
        }
        Ops::Escape { by, address: at, to, program: Some(spec), signer_key, one_time_key, recovery_code, from, kept, .. } => {
            program_escape::escape(
                &by,
                at.ok_or("--address")?,
                to.ok_or("--to")?,
                &spec,
                signer_key.as_deref(),
                one_time_key.as_deref(),
                recovery_code.as_deref(),
                from,
                kept.as_deref(),
            )
        }
        Ops::Escape { by, notes: true, to, recovery_code, from, stripe_peer, .. } => escape_notes(&by, to.ok_or("--to")?, &recovery_code.ok_or("--recovery-code")?, from, &stripe_peer),
        Ops::Escape { by, address: at, to, signer_key, one_time_key, recovery_code, number, mint, below, below_state, from, kept, program_key, spl_account, home_below, treasury, legs, lamports, step, leaves, notes: false, stripe_peer, flow_order: None, link: None, bundle: None, .. } => {
            let at = at.ok_or("--address")?;
            let way = below.split('/').filter(|_| !below.is_empty()).map(|p| address(p).map(|k| k.to_bytes())).collect::<Result<Vec<_>, _>>()?;
            escape(&by, at, to, leaving::By { signer_key: signer_key.as_deref(), one_time_key: one_time_key.as_deref(), recovery_code: recovery_code.as_deref(), number, mint, bridge_ledger: None, program_key: program_key.as_deref(), spl_account: spl_account.as_deref(), home_below: home_below.as_deref(), treasury: treasury.as_deref(), legs: legs.as_deref(), lamports, step, leaves }, &way, below_state.as_deref(), from, kept.as_deref(), &stripe_peer)
        }
        Ops::StakeApprove { manifest, funder, signer_key, amount, replace, out } => said(bond::approve(&manifest, funder, &signer_key, amount, replace, &out)?),
        Ops::StakeSubmit { manifest, funder_key, staker, amount, replace, approval } => said(bond::submit(&manifest, &funder_key, staker, amount, replace, &approval)?),
        Ops::Stake { by, signer_key: Some(key), amount, .. } => said(bond::register(&by, &key, amount)?),
        Ops::Stake { by, signer_key: None, amount, behind } => {
            let m = NetworkManifest::load(&by.manifest)?;
            let (l1, me) = by.open_with(&m)?;
            let behind = behind.map(|k| k.to_bytes());
            if l1.staker(&me)?.is_none() {
                not_a_vote(&m)?;
                if l1.balance(&me)? == 0 {
                    return Err(format!("{} has no SOL at {}: a first stake takes some 0.01 for rent and fees", Pubkey::new_from_array(me), m.l1_rpc_url));
                }
                println!("{}", to_leave(&l1.observe_vault()?, m.unbond_slots));
                has_tokens(&l1, &m, &me, amount.unwrap_or(m.min_bond))?;
                return said(first_stake(&l1, &m, &me, amount, behind)?);
            }
            said(stake(&l1, &me, amount.ok_or("--amount: how much is added, or 0")?, behind)?)
        }
        Ops::Unstake { by, staker, amount } => said(bond::unbond(&by, staker, amount)?),
        Ops::Release { manifest, payer_key, staker, payee } => said(bond::collect(&manifest, &payer_key, staker, payee)?),
    }
}

/// The programs that the network's money goes by, and whose word replaces each: whoever that is can change every rule of it.
fn programs<R: L1Rpc>(m: &NetworkManifest, l1: &VaultClient<R>) -> Result<Vec<Value>, String> {
    let mut all = vec![("vault", m.program_id()?)];
    all.extend(crate::vault_program::beside(m)?.iter().map(|b| (b.name(), b.id)));
    if m.custody.is_none() {
        all.extend(m.trampoline_program_id()?.map(|id| ("trampoline", id)));
        let shown = m.genesis_pool.as_ref().filter(|p| p.shown_to_l1);
        all.extend(shown.map(|p| decode_hex_exact("exit_verifier_hex", &p.exit_verifier_hex)).transpose()?.map(|id| ("private notes' verifier", id)));
    }
    Ok(all.into_iter().map(|(name, id)| {
        let id = Pubkey::new_from_array(id);
        match l1.replaced_by(&id) {
            Ok(by) => json!({ "program": name, "address": id.to_string(), "replaced_by": by.map_or("nobody".to_string(), |k| k.to_string()) }),
            Err(e) => json!({ "program": name, "address": id.to_string(), "replaced_by": null, "why": e }),
        }
    }).collect())
}

fn print_json(v: &Value) -> Result<(), String> {
    println!("{}", serde_json::to_string_pretty(v).map_err(|e| e.to_string())?);
    Ok(())
}

fn said(what: String) -> Result<(), String> {
    println!("{what}");
    Ok(())
}

/// Every part is tried; an error when one failed.
fn each<T>(all: impl IntoIterator<Item = T>, mut f: impl FnMut(T) -> Result<String, String>) -> Result<(), String> {
    let mut failed = 0;
    for x in all {
        match f(x) {
            Ok(done) => println!("{done}"),
            Err(e) => {
                failed += 1;
                eprintln!("{e}");
            }
        }
    }
    if failed == 0 { Ok(()) } else { Err(format!("{failed} failed: run it again for those")) }
}

// --- Looking ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Found {
    Good,
    /// It runs so, and probably should not.
    Odd,
    Bad,
}

impl Found {
    pub(crate) fn word(self) -> &'static str {
        match self {
            Found::Good => "ok",
            Found::Odd => "warn",
            Found::Bad => "FAIL",
        }
    }
}

/// What there is to say of a node's configuration. It goes on after a failure as far as it can.
pub fn check(config: &Path, offline: bool) -> Vec<(Found, String)> {
    let mut out = Vec::new();
    let mut say = |r: Result<String, String>| match r {
        Ok(s) => out.push((Found::Good, s)),
        Err(s) => out.push((Found::Bad, s)),
    };
    let c = match RoleConfig::load(config) {
        Ok(c) => c,
        Err(e) => return vec![(Found::Bad, e)],
    };
    say(Ok(format!("{}: a {}", config.display(), c.role.as_str())));
    let m = match NetworkManifest::load(&c.network_manifest) {
        Ok(m) => m,
        Err(e) => {
            say(Err(e));
            return out;
        }
    };
    say(network(&m));
    // As it does when it starts.
    if matches!(c.role, RoleKind::Prover | RoleKind::Sequencer) {
        say(crate::core::proves_for(&m, c.gpu).map(|()| "it has what the vault's proofs are made with and checked by, if the vault takes proofs".into()));
    }
    if c.role == RoleKind::Prover && m.execution.takes_roots() {
        out.extend(crate::core::folds_slowly().map(|s| (Found::Odd, s)));
    }
    let mut say = |r: Result<String, String>| out.push(r.map_or_else(|e| (Found::Bad, e), |s| (Found::Good, s)));
    say(keys(&c, &m));
    // What `keys inspect` finds beside that: a key without the record of what it signed, a secret whose epoch is over.
    match crate::keys::of_node(&c, &m) {
        Err(e) => say(Err(e)),
        Ok(rows) => {
            let said: BTreeSet<String> = out.iter().map(|f| f.1.clone()).collect();
            out.extend(rows.into_iter().flat_map(|r| r.found).filter(|f| f.0 == Found::Bad && !said.contains(&f.1)));
        }
    }
    let mut say = |r: Result<String, String>| out.push(r.map_or_else(|e| (Found::Bad, e), |s| (Found::Good, s)));
    say(c.can_write(&m).map(|()| "it can write where it has to".into()));
    say(log(&c));
    let addr = c.bind_addr.parse::<SocketAddr>().map_err(|_| format!("bind_addr {:?} is not <ip>:<port>", c.bind_addr));
    match addr {
        Err(e) => say(Err(e)),
        Ok(a) => {
            match TcpListener::bind(a) {
                Ok(_) => say(Ok(format!("{a} is free"))),
                Err(e) if e.kind() == std::io::ErrorKind::AddrInUse => out.push((Found::Odd, format!("{a} is taken: by this node, if it runs"))),
                Err(e) => out.push((Found::Bad, format!("{a}: {e}"))),
            }
            if !a.ip().is_loopback() && c.auth_token.is_none() && !c.outside {
                out.push((Found::Odd, format!("{a} is open to others and there is no auth_token: anybody who reaches it speaks for peers")));
            }
        }
    }
    if c.onion_bind_addr.is_some() != c.onion_key_file.is_some() {
        out.push((Found::Bad, "onion_bind_addr and onion_key_file go together".into()));
    }
    if !offline {
        out.extend(on_l1(&c, &m));
    }
    out
}

/// The manifest is of one network: its committee, its ledger's name and its genesis are each other's.
fn network(m: &NetworkManifest) -> Result<String, String> {
    let h = m.handoff()?;
    Committee::staked(h, &m.member_pubkeys()?, &m.stakes(), m.ticket_bits, &m.member_registrations()?).map_err(|e| format!("the committee: {e:?}"))?;
    m.step_chain()?;
    m.has_our_studio()?;
    if h.instance != m.vault_address()? {
        return Err("the committee's handoff is for another vault".into());
    }
    m.genesis_ledger()?;
    execution_name(m)?;
    Ok(format!("network {:?}: {} members, {} sign a batch, {} may be corrupt", m.name, h.committee_size, h.quorum, h.fault_bound))
}

/// The keys the role needs are there, nobody else reads them, and they are the ones the manifest names.
fn keys(c: &RoleConfig, m: &NetworkManifest) -> Result<String, String> {
    // A member erased its seed when its first epoch ended, and goes on without it.
    let erased = c.role == RoleKind::Committee && !crate::handover::needs_seed(&c.wal_dir, &m.handoff()?);
    let seed = c.member_master_seed_file.as_ref().filter(|f| !erased || f.exists());
    let files: Vec<&PathBuf> = [c.secret_key_file.as_ref(), c.payer_key_file.as_ref(), seed, c.onion_key_file.as_ref()].into_iter().flatten().collect();
    for f in &files {
        load_secret_32(f)?;
        crate::keys::is_private(f)?;
    }
    let is = |want: [u8; 32], whose: &str| {
        let f = c.secret_key_file.as_ref().ok_or(format!("secret_key_file is missing: {whose} key"))?;
        if load_ed25519_signing_key(f)?.verifying_key().to_bytes() == want { Ok(()) } else { Err(format!("{} is not {whose} key", f.display())) }
    };
    match c.role {
        RoleKind::Sequencer => {
            match (&m.producers, c.producer_index) {
                (Some(p), Some(i)) => is(*p.keys()?.get(i as usize).ok_or(format!("no producer {i} in this network"))?, &format!("producer {i}'s"))?,
                (Some(_), None) => return Err("producer_index is missing".into()),
                (None, _) => is(m.operator_pubkey()?, "the operator's")?,
            }
            c.payer_key_file.as_ref().ok_or("payer_key_file is missing: a sequencer settles on L1")?;
        }
        RoleKind::Committee => {
            let i = c.member_index.ok_or("member_index is missing")?;
            let e = m.members.iter().find(|e| e.index == i).ok_or(format!("no member {i} in this network"))?;
            if c.outside {
                // Who has the seat in which epoch is the ledger's to say: `solana-squared seat show`.
                load_ed25519_signing_key(c.secret_key_file.as_ref().ok_or("secret_key_file is missing")?)?;
                return Ok(format!("{} key files, for this role and for its owner alone", files.len()));
            }
            is(decode_hex_exact("ed25519_pubkey_hex", &e.ed25519_pubkey_hex)?, &format!("member {i}'s"))?;
            c.member_master_seed_file.as_ref().ok_or("member_master_seed_file is missing")?;
        }
        RoleKind::Watchtower => {
            c.payer_key_file.as_ref().ok_or("payer_key_file is missing: a watchtower that cannot send a transaction watches in vain")?;
        }
        RoleKind::Prover | RoleKind::LightClient => {}
    }
    let over = if erased { "; its first epoch is over, and that seed is not needed" } else { "" };
    Ok(format!("{} key files, for this role and for its owner alone{over}", files.len()))
}

fn log(c: &RoleConfig) -> Result<String, String> {
    if !c.wal_dir.join(crate::wal::WAL_FILENAME).exists() {
        return Ok(format!("{}: no log yet: this node has not run", c.wal_dir.display()));
    }
    let (all, torn) = Wal::read(&c.wal_dir).map_err(|e| e.to_string())?;
    let torn = if torn > 0 { format!(", and {torn} bytes of one that is not whole") } else { String::new() };
    Ok(format!("{}: {} records{torn}", c.wal_dir.display(), all.len()))
}

/// What the payer of this client has, and what it has to have. One that settles keeps an account on L1 for its next proof, whose rent is its own.
pub(crate) fn purse<R: L1Rpc>(l1: &VaultClient<R>, execution: &crate::config::L1ExecutionKind, settles: bool) -> Result<(u64, u64), String> {
    let (liquid, held) = l1.settler_funds()?;
    Ok(if settles { (liquid.saturating_add(held), l1.needs_to_settle(execution)?) } else { (liquid, 1) })
}

/// L1 answers, has this network's vault, and the node can pay there.
fn on_l1(c: &RoleConfig, m: &NetworkManifest) -> Vec<(Found, String)> {
    let look = || {
        let l1 = SolanaRpcL1Client::from_manifest(m, None, None)?;
        Ok::<_, String>((l1.observe_vault()?, l1))
    };
    let (s, l1) = match look() {
        Ok(x) => x,
        Err(e) => return vec![(Found::Bad, format!("L1 at {}: {e}", m.l1_rpc_url))],
    };
    let mut out = vec![(Found::Good, format!("L1 at {}: slot {}, the vault is at batch {}", m.l1_rpc_url, s.slot, s.seq))];
    if let Err(e) = execution_name(m).and_then(|name| is_opened_for(&name, &s)) {
        out.push((Found::Bad, e));
    }
    if !s.roster.to_handoff().is_ok_and(|h| m.is_with(&h)) {
        out.push((Found::Bad, "the vault is with another committee than the manifest's".into()));
    }
    let programs = m.program_id().map(|p| ("the vault's", p)).into_iter().chain(
        m.genesis_pool.as_ref().filter(|p| p.shown_to_l1).and_then(|p| Some(("the proofs'", decode_hex_exact("exit_verifier_hex", &p.exit_verifier_hex).ok()?))),
    );
    for (whose, id) in programs {
        match l1.program_bytes(&Pubkey::new_from_array(id)) {
            Ok(so) => out.extend(crate::vault_program::of_other_sources(&so).map(|e| (Found::Odd, format!("{whose} program {} {e}", Pubkey::new_from_array(id))))),
            Err(e) => out.push((Found::Bad, format!("{whose} program: {e}"))),
        }
    }
    if s.frozen {
        out.push((Found::Bad, "the vault is frozen: this network has ended".into()));
    } else if s.bonded == 0 {
        out.push((Found::Odd, "the operator has no stake: batches settle, and nothing is promised".into()));
    }
    if let Some(p) = &c.payer_key_file {
        // A prover settles only when the sequencer does not, and it has to be able to then.
        let settles = matches!(c.role, RoleKind::Sequencer | RoleKind::Prover);
        let look = || Ok::<_, String>((load_solana_keypair(p)?.pubkey(), purse(&SolanaRpcL1Client::from_manifest(m, Some(p), None)?, &m.execution, settles)?));
        match look() {
            Ok((k, (n, needs))) if n < needs => out.push((Found::Bad, format!("{k} pays for this node's transactions and has {n} lamports: it needs {needs}"))),
            Ok((k, (n, _))) => out.push((Found::Good, format!("{k} pays for this node's transactions and has {n} lamports"))),
            Err(e) => out.push((Found::Bad, e)),
        }
    }
    out
}

/// The node endpoints of the operator's network manifest. Producer zero also
/// answers as the sequencer. An assigned prover has a URL only in cluster.toml.
fn node_urls(m: &NetworkManifest) -> Vec<(String, String)> {
    let mut nodes = vec![("sequencer".into(), m.sequencer_url.clone()), ("light-client".into(), m.light_client_url.clone())];
    if let Some(p) = &m.producers {
        for (i, e) in p.list.iter().enumerate() {
            if i != 0 || base(&e.endpoint) != base(&m.sequencer_url) {
                nodes.push((format!("producer-{i}"), e.endpoint.clone()));
            }
        }
    }
    nodes.extend(m.members.iter().map(|e| (format!("committee-{}", e.index), e.endpoint.clone())));
    nodes.extend(m.watchtower_urls.iter().enumerate().map(|(i, u)| (format!("watchtower-{i}"), u.clone())));
    nodes
}

fn status(manifest: Option<&Path>, url: Option<String>, whole: bool) -> Result<(), String> {
    let nodes: Vec<(String, String)> = match (manifest, url) {
        (_, Some(u)) => vec![("node".into(), u)],
        (Some(p), None) => node_urls(&NetworkManifest::load(p)?),
        (None, None) => return Err("--manifest or --url".into()),
    };
    type Look = (Result<Value, String>, Result<Value, String>);
    let looks: Vec<Look> = std::thread::scope(|s| {
        let all: Vec<_> = nodes.iter().map(|(_, u)| s.spawn(move || (ask(&format!("{}/ready", base(u)), None, LOOK), ask(&format!("{}/status", base(u)), None, LOOK)))).collect();
        all.into_iter().map(|t| t.join().unwrap_or_else(|_| (Err("no answer".into()), Err("no answer".into())))).collect()
    });
    let mut json_out = BTreeMap::new();
    for ((name, url), (ready, says)) in nodes.iter().zip(&looks) {
        if whole {
            json_out.insert(name, json!({ "url": url, "ready": ready.is_ok(), "why": ready.as_ref().err(), "status": says.as_ref().ok() }));
            continue;
        }
        let what = match ready {
            Ok(_) => "ready".to_string(),
            Err(e) => format!("NOT READY: {e}"),
        };
        let at = says.as_ref().map_or(String::new(), |v| {
            let n = |p: &str| v.pointer(p).map_or("-".into(), |x| x.as_str().map_or_else(|| x.to_string(), str::to_owned));
            format!("L1 at batch {}, certified {}, log {} records", n("/vault/seq"), n("/certified_seq"), n("/wal_records"))
        });
        println!("{name:<14} {url:<28} {what}  {at}");
    }
    if whole {
        print_json(&json!(json_out))?;
    }
    match looks.iter().filter(|l| l.0.is_err()).count() {
        0 => Ok(()),
        n => Err(format!("{n} of {} nodes are not ready", nodes.len())),
    }
}

fn wal_lines(all: &[WalRecord], each: bool) -> Vec<String> {
    let line = |r: &WalRecord| match r {
        WalRecord::SequencerPreconf { seq, digest, value_at_risk, promised, .. } => {
            ("promise", format!("batch {seq}: header {}, {value_at_risk} lamports at risk{}", hex::encode(digest), if *promised { "" } else { ", not promised" }))
        }
        WalRecord::SequencerProposal { lane_bytes, blind_root, .. } => {
            let seq = u64::from_le_bytes(lane_bytes[40..48].try_into().expect("8 bytes"));
            ("proposal", format!("batch {seq}, round {}: {}", lane_bytes[48], hex::encode(blind_root)))
        }
        WalRecord::SequencerSettled { seq, post_state, released_var } => ("settled", format!("batch {seq}: state {}, {released_var} lamports no longer at risk", hex::encode(post_state))),
        WalRecord::CommitteeBallot { seq, round, phase, batch_root, .. } => ("vote", format!("batch {seq}, round {round}, {phase:?}: {}", hex::encode(batch_root))),
        WalRecord::RoundRelease { seq, round, batch_root, layer } => ("layer", format!("batch {seq}, round {round}: {}, {} bytes", hex::encode(batch_root), layer.len())),
        WalRecord::CommitteeRelease { seq, round, batch_root, .. } => ("release", format!("batch {seq}, round {round}: {}", hex::encode(batch_root))),
        WalRecord::CommitteeHeaderSig { seq, header_bytes, .. } => ("signature", format!("batch {seq}: state {}", hex::encode(Header::from_bytes(header_bytes).post_state))),
        WalRecord::WatchtowerPreconf { preconf, .. } => ("shown", format!("a promise of batch {}: header {}", preconf.seq, hex::encode(preconf.digest))),
        WalRecord::LedgerBase { seq, whole, .. } => ("base", format!("the state before batch {seq}: {} bytes in a file", whole.bytes)),
        WalRecord::LedgerStep { seq, script, .. } => ("step", format!("batch {seq}, by a script of {} bytes", script.len())),
        WalRecord::CommitteeFloor { seq, .. } => ("floor", format!("nothing is said of the batches before {seq} any more")),
        WalRecord::WitnessAnchorSeal { log_seq, inputs_root, zoda_da_root, .. } => (
            "anchor",
            format!("log {log_seq}: inputs {}, da {}", hex::encode(inputs_root), hex::encode(zoda_da_root)),
        ),
        WalRecord::FlowShareRelease { log_seq, venue_id, batch_digest, .. } => (
            "flow-share",
            format!("log {log_seq}, venue {}: {}", hex::encode(venue_id), hex::encode(batch_digest)),
        ),
        WalRecord::GgmTicketRelease { log_seq, batch_digest, .. } => (
            "ggm-key",
            format!("log {log_seq}: {}", hex::encode(batch_digest)),
        ),
        WalRecord::WindowRelease { epoch, window, .. } => ("window-key", format!("epoch {epoch}, window {window}")),
        WalRecord::FlowOrdersOpened { orders } => ("flow-opened", format!("{} orders", orders.len())),
        WalRecord::TicketsReserved { seq, by } => ("reserved", format!("{} tickets of batch {}", by.len(), seq + 1)),
        WalRecord::FlowOrderTaken { order } => ("flow-taken", format!("{} bytes", order.len())),
        WalRecord::GgmTicketsUsed { runs } => ("ggm-used", format!("{} tickets", runs.iter().map(|r| u64::from(r.2.saturating_sub(r.1)) + 1).sum::<u64>())),
        WalRecord::GgmTicketOwners { owners } => ("ggm-owners", format!("{} tickets", owners.len())),
        WalRecord::TibeLock { epoch, seq, pool, batch_id } => (
            "tibe-lock",
            format!("epoch {epoch} seq {seq} pool {pool}: {}", hex::encode(batch_id)),
        ),
        WalRecord::TibeEcho { pool, w_digest } => (
            "tibe-echo",
            format!("pool {pool}: {}", hex::encode(w_digest)),
        ),
        WalRecord::TibeZeta { seq, pool, w_digest, .. } => (
            "tibe-zeta",
            format!("seq {seq} pool {pool}: {}", hex::encode(w_digest)),
        ),
        WalRecord::ViewStatement(w) => (
            "view",
            format!("batch {}, view {}, member {}{}", w.number, w.view, w.member, if w.report.is_some() { ", report" } else { "" }),
        ),
        WalRecord::ViewCertificate { number, round, phase, cert } => (
            "view-cert",
            format!("batch {number}, round {round}, {phase:?}: {} bytes", cert.len()),
        ),
    };
    if each {
        return all.iter().enumerate().map(|(i, r)| { let (kind, what) = line(r); format!("{i:>6} {kind:<10} {what}") }).collect();
    }
    let mut kinds: BTreeMap<&str, (usize, String)> = BTreeMap::new();
    for r in all {
        let (kind, what) = line(r);
        let e = kinds.entry(kind).or_default();
        *e = (e.0 + 1, what);
    }
    kinds.into_iter().map(|(k, (n, last))| format!("{n:>6} {k:<10} last: {last}")).collect()
}

/// The same network, asked at `from`.
fn asked_at(m: NetworkManifest, from: Option<String>) -> NetworkManifest {
    match from {
        Some(light_client_url) => NetworkManifest { light_client_url, ..m },
        None => m,
    }
}

/// The account at `address` as the file `kept` has it under the state `state` that the vault ended in: what [`Ops::Account`] printed, or the file that a wallet of the web app saves
/// (`wallet-ext/src/wayout.ts`), which has the account after each of the last batches that the wallet saw.
fn account_kept(kept: &Path, address: &[u8; 32], state: &[u8]) -> Result<Value, String> {
    let text = std::fs::read_to_string(kept).map_err(|e| format!("{}: {e}", kept.display()))?;
    let v: Value = serde_json::from_str(&text).map_err(|e| format!("{}: {e}", kept.display()))?;
    let one = [v.clone()];
    let all = v["kept"].as_array().map_or(&one[..], Vec::as_slice);
    let root = |v: &Value| {
        let (opening, account) = (hex::decode(v["opening_hex"].as_str()?).ok()?, hex::decode(v["account_hex"].as_str()?).ok()?);
        let mut rest = &account[..];
        let a = Account::read(&mut rest).filter(|_| rest.is_empty())?;
        Opening::from_bytes(&opening)?.root(&key_of(address), &a)
    };
    if let Some(v) = all.iter().find(|v| root(v).is_some_and(|r| wide(&r)[..] == *state)) {
        return Ok(v.clone());
    }
    if all.iter().all(|v| root(v).is_none()) {
        return Err(format!("{}: not the account {} with what shows it", kept.display(), Pubkey::new_from_array(*address)));
    }
    Err(format!(
        "{}: the account as it was after batch {}, and the vault ended in another state. A follower that has the batches since shows it as it is there: --from <url>",
        kept.display(),
        all[0]["seq"].as_str().unwrap_or("?")
    ))
}

/// Wait until the follower that is asked has seen that the vault is frozen. It has batches that Solana never settled, and answers by the last of them until it has looked. One that does not say so in time is
/// asked all the same: what it shows opens in the vault's state, or it does not.
pub(crate) fn sees_the_end(m: &NetworkManifest) {
    for _ in 0..40 {
        let waits = ask(&format!("{}/status", base(&m.light_client_url)), None, LOOK).is_ok_and(|v| v["role"] == "follower" && v["vault"]["frozen"] != true);
        if !waits {
            return;
        }
        std::thread::sleep(Duration::from_secs(1));
    }
}

fn account(m: &NetworkManifest, address: &[u8; 32]) -> Result<Value, String> {
    let key = hex::encode(&wide(&key_of(address))[..32]);
    ask(&format!("{}/light/account/{key}", base(&m.light_client_url)), None, LOOK)
}

// --- Paying out ---

/// L1 checks all of it against the batch it settled, so a light client that lies about it has the claims refused.
fn claim(by: &Payer, seq: u64, from: Option<String>) -> Result<(), String> {
    let (m, l1) = by.open()?;
    let m = asked_at(m, from);
    let node = base(&m.light_client_url);
    if pay_out(&l1, node, seq, false)?.is_none() {
        // L1 has a record of a settled batch for as long as any of what it pays is unclaimed (Lean `Records.Unsaid`). So nothing is left of this one, and its data says whether there was anything.
        match paid_by(node, seq)?.1.len() {
            0 => println!("batch {seq} pays nobody"),
            n => println!("batch {seq} pays {n} and 0 of them are still to be claimed"),
        }
    }
    Ok(())
}

/// A batch as the node at `node` shows it: its header, what it pays, and the accounts that come out in it.
pub(crate) fn paid_by(node: &str, seq: u64) -> Result<(Header, Vec<Exit>, Vec<([u8; 32], Held)>), String> {
    let b = ask(&format!("{node}/light/batch/{seq}"), None, LOOK)?;
    let bytes = |name: &str| hex::decode(b[name].as_str().unwrap_or("")).map_err(|e| format!("{name}: {e}"));
    let header = crate::wire::read_header(&bytes("header_hex")?)?;
    let data = bytes("data_hex")?;
    let no = "not a batch's data";
    Ok((header, flows_of(&data).ok_or(no)?.1, accounts_of(&data).ok_or(no)?.into_iter().collect()))
}

/// Have L1 pay what batch `seq` pays, and what the batches do that settled with it, as the node at `node` shows them ([`pay_exits`]). The number of the last of them, or none where L1 has nothing left to pay of batch `seq`.
pub(crate) fn pay_out(l1: &SolanaRpcL1Client, node: &str, seq: u64, lamports_only: bool) -> Result<Option<u64>, String> {
    let mut accounts = BTreeMap::new();
    let all = l1.settled_payout(seq, |n| {
        let (header, exits, out) = paid_by(node, n)?;
        accounts.extend(out);
        Ok((header, exits))
    })?;
    let Some(all) = all else { return Ok(None) };
    pay_exits(&all, &accounts, lamports_only)?;
    Ok(Some(all.payout().last))
}

/// Custody leaves pay account exits and returned deposits as native lamports.
/// Only the legacy vault can install account bytes or restore a shell.
#[derive(Debug, PartialEq, Eq)]
enum NativePayout<'a> {
    Lamports,
    Land(&'a Held),
    RestoreShell,
}

fn native_payout<'a>(lands_accounts: bool, exit: &Exit, accounts: &'a BTreeMap<[u8; 32], Held>, shell: bool) -> NativePayout<'a> {
    if lands_accounts {
        if let Some(a) = accounts.get(&exit.recipient).filter(|_| exit.kind == ACCOUNT) {
            return NativePayout::Land(a);
        }
        if shell {
            return NativePayout::RestoreShell;
        }
    }
    NativePayout::Lamports
}

/// What to say of the account that `shell` has back. A token account is there without its tokens until they are fetched out of the vault's reserve, which anybody may do and this does. That
/// fails while the mint's authority has the account or the reserve frozen; the account is back all the same.
fn tokens_fetched<R: L1Rpc>(l1: &VaultClient<R>, shell: &Pubkey) -> Result<String, String> {
    let s = l1.rpc.data_prefix(shell, S_DATA)?.filter(|s| s.len() == S_DATA).ok_or_else(|| format!("no shell at {shell}"))?;
    let at = |i: usize| -> [u8; 32] { s[i..i + 32].try_into().expect("32 bytes") };
    if !is_token_program(&at(S_OWNER)) {
        return Ok(String::new());
    }
    Ok(match l1.execute_action(&L1Action::FetchToken { account: at(S_KEY) }) {
        Ok(units) => format!(", with its tokens ({units} units)"),
        Err(e) => format!(". Its tokens wait in the vault's reserve until they can be fetched: {e}"),
    })
}

/// Have L1 pay the exits of `batch`, which it settled at once, with the `accounts` that come out in them. Whoever does this pays the fees and adds nothing to what anybody is paid: Solana opens
/// an address with the rent of an account or more, so an exit of less to an address with nothing at it waits there, for whoever has the address to put something at it. That is no failure.
/// With `lamports_only` accounts and calls stay where they are too: landing an account costs who does it the account's rent.
pub(crate) fn pay_exits<R: L1Rpc>(batch: &PreparedPayout<'_, R>, accounts: &BTreeMap<[u8; 32], Held>, lamports_only: bool) -> Result<(), String> {
    let (l1, all) = (batch.client(), batch.payout());
    let (first, exits) = (all.first, &all.exits);
    let mut left = l1.unclaimed(all.outbox, exits.len())?;
    if lamports_only {
        left.retain(|i| matches!(exits[*i].kind, VALUE | BACK));
    }
    let name = if all.last == first { format!("batch {first} pays") } else { format!("batches {first} to {}, which settled at once, pay", all.last) };
    println!("{name} {} and {} of them are still to be claimed", exits.len(), left.len());
    // The largest first: it may open an address for the others.
    left.sort_by_key(|i| std::cmp::Reverse(exits[*i].lamports()));
    let mut there = BTreeMap::new();
    for some in left.chunks(MOST_ACCOUNTS) {
        let keys: Vec<Pubkey> = some.iter().map(|i| Pubkey::new_from_array(exits[*i].recipient)).collect();
        let read = l1.rpc.heads(&keys, SHELL_SEED.len())?;
        there.extend(keys.into_iter().zip(read).map(|(k, a)| (k, a.map_or((0, false), |a| (a.lamports, a.data == SHELL_SEED)))));
    }
    let least = if left.is_empty() { 0 } else { l1.rpc.rent_exempt_minimum(0)? };
    each(left, |index| {
        let e = &exits[index];
        let to = Pubkey::new_from_array(e.recipient);
        if is_token(e.kind) {
            let mint = Pubkey::new_from_array(bytes(&e.data));
            let units = batch.pay(index, None)
                .map_err(|err| format!("exit {index}, {} units of the token {mint}: {err}. {to} has them at its associated token account, which has to be open", e.amount))?;
            return Ok(format!("exit {index}: {} units of the token {mint}, to the token account of {to} ({units} units)", e.amount));
        }
        if e.kind == CALL {
            return Err(format!("exit {index} is a call for the program {to}: whoever has its accounts makes it"));
        }
        let (has, shell) = there[&to];
        let how = native_payout(batch.lands_accounts(), e, accounts, shell);
        let restores = how == NativePayout::RestoreShell;
        let (payment, what) = match how {
            NativePayout::Land(a) => (batch.pay(index, Some((&a.owner, &a.data))), "the account"),
            NativePayout::RestoreShell => (batch.pay(index, Some((&[0; 32], &[]))), "back, the account in"),
            NativePayout::Lamports if e.recipient != SETTLER && has.saturating_add(e.amount) < least => {
                return Ok(format!("exit {index}: {} lamports wait for {to}, which has {has}: Solana opens an address with {least} or more", e.amount));
            }
            NativePayout::Lamports => match batch.pay_lamports(index) {
                Ok(None) => return Ok(format!("exit {index}: the finalized vault record shows {} lamports claimed", e.amount)),
                Ok(Some(units)) => (Ok(units), "to"),
                Err(e) => (Err(e), "to"),
            },
        };
        let units = payment.map_err(|err| format!("exit {index}, {} lamports, {what} {to}: {err}", e.amount))?;
        there.insert(to, (has.saturating_add(e.amount), shell));
        let tokens = if restores { tokens_fetched(l1, &to)? } else { String::new() };
        Ok(format!("exit {index}: {} lamports, {what} {to} ({units} units){tokens}", e.amount))
    })
}

/// Solana lets no transaction leave an address with less than an account's rent, and its error names neither the address nor what it lacks. So that is asked before
/// `lamports` are sent to `to`, and before anybody signs for it. Whoever has the address puts the rest there.
pub(crate) fn has_room<R: L1Rpc>(l1: &VaultClient<R>, to: &[u8; 32], lamports: u64) -> Result<(), String> {
    let (has, least) = (l1.balance(to)?, l1.rpc.rent_exempt_minimum(0)?);
    match least.saturating_sub(has.saturating_add(lamports)) {
        0 => Ok(()),
        lacks => Err(format!(
            "{} has {has} lamports, and Solana opens an address with {least} or more: send it {lacks} first, and then these {lamports} can follow",
            Pubkey::new_from_array(*to)
        )),
    }
}

// --- Stakes ---

fn staker<R: L1Rpc>(l1: &VaultClient<R>, who: &[u8; 32]) -> Result<Staker, String> {
    let s = l1.staker(who)?.ok_or_else(|| format!("{} has no stake in this vault", Pubkey::new_from_array(*who)))?;
    if s.convicted { Err(format!("{} was convicted, and has lost its stake", Pubkey::new_from_array(*who))) } else { Ok(s) }
}

/// L1 moves no stake that owes for the conviction of one it stood behind. What it owes is taken now, and the stake is as it is then.
fn nothing_owed<R: L1Rpc>(l1: &VaultClient<R>, who: &[u8; 32]) -> Result<Staker, String> {
    let mut s = staker(l1, who)?;
    for guilty in s.stood_behind().map(|b| b.to).collect::<BTreeSet<_>>() {
        while l1.staker(&guilty)?.is_some_and(|h| s.owes(&h) != 0) {
            l1.share_conviction(who, &guilty)?;
            s = staker(l1, who)?;
        }
    }
    Ok(s)
}

/// See that `me` has `amount` to stake: open its token account, and ask the network's faucet for a bond.
fn has_tokens<R: L1Rpc>(l1: &VaultClient<R>, m: &NetworkManifest, me: &[u8; 32], amount: u64) -> Result<(), String> {
    let has = l1.dregg(me)?;
    if has.is_some_and(|n| n >= amount) {
        return Ok(());
    }
    if has.is_none() {
        l1.open_tokens().map_err(|e| format!("opening your token account: {e}"))?;
    }
    let url = m.public_url.as_ref().unwrap_or(&m.light_client_url).trim_end_matches('/');
    let asked = ureq::post(&format!("{url}/faucet/stake")).timeout(std::time::Duration::from_secs(120)).send_json(json!({ "to": hex::encode(me) }));
    let said = match asked {
        Ok(r) | Err(ureq::Error::Status(_, r)) => r.into_json::<Value>().map_err(|e| format!("the faucet at {url}: {e}"))?,
        Err(e) => return Err(format!("the faucet at {url}: {e}")),
    };
    if let Some(e) = said["error"].as_str() {
        return Err(format!("the faucet at {url}: {e}"));
    }
    match l1.dregg(me)? {
        Some(n) if n >= amount => Ok(()),
        n => Err(format!("{} has {}, and the stake is {amount}", Pubkey::new_from_array(*me), n.unwrap_or(0))),
    }
}

/// How long slots of L1 are, in days, at the 0.4 s that Solana aims at.
fn days(slots: u64) -> u64 {
    slots * 4 / (10 * 86_400)
}

/// What it takes to have a stake back that is put up now: whoever stakes should know it before.
fn to_leave(v: &L1VaultSnapshot, window: u64) -> String {
    let wait = dsig_solana_wire::samasika::released_after(v.genesis, v.slot_len, window, v.slot) - v.slot;
    format!("a stake that is taken out is held back until nothing can convict it any more: for {wait} slots if it were today, some {} days at 0.4 s a slot", days(wait))
}

/// Stakes are the votes on a network of producers, and no node knows a key that a new one would vote with: it would count in the total and vote for nothing, and with a third of the total nothing is
/// final any more.
fn not_a_vote(m: &NetworkManifest) -> Result<(), String> {
    if m.producers.is_some() { Err(crate::faucet::VOTES.into()) } else { Ok(()) }
}

/// The first stake of somebody who has none in this vault.
pub(crate) fn first_stake<R: L1Rpc>(l1: &VaultClient<R>, m: &NetworkManifest, me: &[u8; 32], amount: Option<u64>, behind: Option<[u8; 32]>) -> Result<String, String> {
    not_a_vote(m)?;
    let to = behind.unwrap_or(*me);
    let units = l1.stake_behind(amount.unwrap_or(l1.observe_vault()?.min_bond), &[0; 4], &to)?;
    Ok(format!("{} has {} at stake, behind {} ({units} units)", Pubkey::new_from_array(*me), staker(l1, me)?.bonded, Pubkey::new_from_array(to)))
}

pub(crate) fn stake<R: L1Rpc>(l1: &VaultClient<R>, me: &[u8; 32], amount: u64, behind: Option<[u8; 32]>) -> Result<String, String> {
    let s = nothing_owed(l1, me)?;
    let to = behind.unwrap_or(s.to);
    let units = l1.stake_behind(amount, &s.vrf, &to)?;
    Ok(format!("{} has {} at stake, behind {} ({units} units)", Pubkey::new_from_array(*me), staker(l1, me)?.bonded, Pubkey::new_from_array(to)))
}

pub(crate) fn unstake<R: L1Rpc>(l1: &VaultClient<R>, me: &[u8; 32], amount: Option<u64>) -> Result<String, String> {
    let (s, least) = (nothing_owed(l1, me)?, l1.observe_vault()?.min_bond);
    let amount = amount.unwrap_or(s.bonded);
    match s.bonded.checked_sub(amount) {
        _ if amount == 0 => return Err("no stake of this key is in the table".into()),
        None => return Err(format!("{} is at stake, and not {amount}", s.bonded)),
        Some(left) if left != 0 && left < least => return Err(format!("{left} would stay, and the least stake is {least}: take out all {}, or at most {}", s.bonded, s.bonded.saturating_sub(least))),
        Some(_) => {}
    }
    let units = l1.unstake(amount)?;
    let (s, now) = (staker(l1, me)?, l1.observe_vault()?.slot);
    let wait = days(s.release.saturating_sub(now));
    Ok(format!("{} is on its way out, at risk until after slot {}, some {wait} days at 0.4 s a slot: then `release` pays it to the token account {} ({units} units)", s.unbonding, s.release, Pubkey::new_from_array(s.payout)))
}

pub(crate) fn release<R: L1Rpc>(l1: &VaultClient<R>, who: &[u8; 32]) -> Result<String, String> {
    let (s, slot) = (nothing_owed(l1, who)?, l1.observe_vault()?.slot);
    if s.unbonding == 0 && s.bonded != 0 {
        return Err(format!("all {} are at stake, and none is on its way out: `unstake` first", s.bonded));
    }
    if slot <= s.release {
        return Err(format!("{} is at risk until after slot {}, and this is slot {slot}", s.unbonding, s.release));
    }
    let payout = Pubkey::new_from_array(s.payout);
    if s.unbonding != 0 && l1.account(&payout)?.is_none() {
        return Err(format!("the token account {payout}, which the staker named, is closed: it has to be opened again at that address"));
    }
    let units = l1.release_stake(who)?;
    Ok(format!("{} went to the token account {payout} ({units} units)", s.unbonding))
}

fn reclaim(by: &Payer, only: Option<u64>) -> Result<(), String> {
    let (_, l1) = by.open()?;
    let s = l1.observe_vault()?;
    if !s.gives_back() {
        return Err("the vault is not frozen: the next batches take its queue in".into());
    }
    let waiting: Vec<_> = s.pending_deposits.iter().filter(|d| only.is_none_or(|i| i == d.index)).collect();
    if waiting.is_empty() {
        return Err("no such entry waits".into());
    }
    each(waiting, |d| {
        // An account's record names its shell, and the shell has where it was.
        let to = if d.kind == ACCOUNT { l1.shell_address(&d.back_pubkey)? } else { d.back_pubkey };
        if d.kind != ACCOUNT && !d.is_token() {
            has_room(&l1, &to, d.amount).map_err(|e| format!("entry {}: {e}", d.index))?;
        }
        let units = l1.execute_action(&L1Action::ReclaimDeposit { index: d.index, recipient: to }).map_err(|e| format!("entry {}: {e}", d.index))?;
        let of = if d.is_token() { format!("units of the token {}", Pubkey::new_from_array(d.mint)) } else { "lamports".into() };
        Ok(format!("entry {}: {} {of}, back to {} ({units} units)", d.index, d.amount, Pubkey::new_from_array(to)))
    })
}

/// The secrets of a wallet of the web app, each by its label, from the wallet's recovery code: 72 hex digits, of which the last eight are of the others (`Keys::new` in `wallet-wasm/src/keys.rs`).
fn secrets_of(code: &str) -> Result<impl Fn(&str) -> [u8; 32] + use<>, String> {
    let digits: String = code.chars().filter(|c| !c.is_whitespace() && *c != '-').collect();
    let all: [u8; 36] = hex::decode(digits).ok().and_then(|b| b.try_into().ok()).ok_or("a recovery code has 72 digits, 0-9 and a-f")?;
    let (seed, check) = all.split_at(32);
    if Sha256::new().chain_update(b"solana2-backup/v1").chain_update(seed).finalize()[..4] != *check {
        return Err("the recovery code has a mistake in it".into());
    }
    let seed: [u8; 32] = seed.try_into().expect("32 bytes");
    Ok(move |label: &str| Sha512::new().chain_update(b"solana2-wallet/v1/").chain_update(label).chain_update(seed).finalize()[..32].try_into().expect("32 bytes"))
}

/// The key of an account's holder.
enum HolderKey {
    Signer(SigningKey),
    /// The seed of its keys in this network.
    OneTime([u8; 32]),
}

impl HolderKey {
    /// The one of the two accounts of a wallet of the web app that is at `key` in the network of `vault`, by the wallet's recovery code: 72 hex digits, of which the last eight are of the others (`wallet-ext/src/vault.ts`).
    fn of_code(code: &str, vault: &[u8; 32], key: &Root) -> Result<Self, String> {
        let derive = secrets_of(code)?;
        let all = [HolderKey::OneTime(seed_in("one-time", vault, &derive("one-time"))), HolderKey::Signer(SigningKey::from_bytes(&derive("ed25519")))];
        all.into_iter().find(|h| home_of(&h.vk(), None, &PLAIN, 0) == *key).ok_or_else(|| "this address is of no account of the wallet with this recovery code".into())
    }

    fn vk(&self) -> Root {
        match self {
            HolderKey::Signer(k) => vk_of(&VkDesc::Signer(k.verifying_key().to_bytes())),
            HolderKey::OneTime(seed) => Keys::new(*seed).vk(),
        }
    }

    /// What the address is made of, where it is the one of this key's account `number`, which nobody made.
    fn unmade(&self, address: &Pubkey, number: u64) -> Result<wind_out::Unmade, String> {
        let of = wind_out::Unmade { vk: self.vk(), floor: None, commitment: PLAIN, number };
        if of.address() != key_of(&address.to_bytes()) {
            return Err(format!("nobody made an account at {address}, and it is not the address of this key's account number {number}"));
        }
        Ok(of)
    }
}

/// `holder` as the Solana key whose own address `at` is, where it is one.
fn own_key(holder: &HolderKey, at: &[u8; 32]) -> Option<solana_keypair::Keypair> {
    match holder {
        HolderKey::Signer(k) if k.verifying_key().to_bytes() == *at => Some(solana_keypair::Keypair::new_from_array(k.to_bytes())),
        _ => None,
    }
}

/// What is said to whoever names no key. The ledger does not know whether lamports wait for a Solana key or for an account of a key that nobody made, so either signs.
const HOLDER_SIGNS: &str = "the account's holder signs: name --recovery-code, --signer-key or --one-time-key. For a Solana address --signer-key is that address's own key";

/// The key that the options name, for an account of the ledger `inst`: one secret makes other one-time keys in each.
fn holder_of(m: &NetworkManifest, inst: &Root, key: &Root, signer_key: Option<&Path>, one_time_key: Option<&Path>, recovery_code: Option<&Path>) -> Result<Option<HolderKey>, String> {
    Ok(match (signer_key, one_time_key, recovery_code) {
        (Some(f), ..) => Some(HolderKey::Signer(load_ed25519_signing_key(f)?)),
        (_, Some(f), _) => Some(HolderKey::OneTime(crate::holder::seed_of(&load_secret_32(f)?, inst))),
        (.., Some(f)) => Some(HolderKey::of_code(&std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?, &m.vault_address()?, key)?),
        _ => None,
    })
}

/// The one-time keys that the account `v` is under now, or its first where nobody made it.
fn keys_now(seed: [u8; 32], unmade: bool, v: &Value) -> Result<Keys, String> {
    if unmade {
        return keys_of(seed, None);
    }
    let raw = hex::decode(v["account_hex"].as_str().ok_or("no account there")?).map_err(|e| e.to_string())?;
    let a = Account::read(&mut &raw[..]);
    keys_of(seed, Some(a.as_ref().and_then(Account::as_vk).ok_or("not an account of a key")?))
}

/// The same of an account that is at hand.
fn keys_of(seed: [u8; 32], a: Option<&panzk_zkvm::solana_squared::VkAccount>) -> Result<Keys, String> {
    let Some(a) = a else { return Ok(Keys::new(seed)) };
    narrow(&a.vk).and_then(|vk| Keys::held(seed, &vk, a.nonce)).ok_or_else(|| "the account is not under a key of this secret".into())
}

fn recovered(m: &NetworkManifest, vault: &L1VaultSnapshot, peers: &[String]) -> Result<crate::da::recovery::Recovered, String> {
    if m.custody.is_none() { return Err("the seats' coded rows are for a vault beside a verifier. Here use --from with a follower or a node, or --kept".into()) }
    let members: Vec<_> = m.members.iter().map(|v| v.endpoint.clone()).collect();
    crate::da::recovery::reconstruct_escape_from_zoda_stripes(m, vault, if peers.is_empty() { &members } else { peers })
}

/// The ledger at `at` in the network's, with every one inside it, as a node tells it or told it in the file `state`.
fn below_kept(m: &NetworkManifest, at: &[u8; 32], state: Option<&Path>) -> Result<crate::below::Kept, String> {
    let told = match state {
        Some(f) => {
            let mut v: Value = std::fs::read(f).map_err(|e| e.to_string()).and_then(|b| serde_json::from_slice(&b).map_err(|e| e.to_string())).map_err(|e| format!("{}: {e}", f.display()))?;
            v.get_mut("ok").map(Value::take).unwrap_or(v)
        }
        None => ask(&format!("{}/ledger/{}", base(&m.light_client_url), hex::encode(at)), None, LOOK)?,
    };
    crate::below::of_told(&told)
}

#[allow(clippy::too_many_arguments)]
fn escape(
    by: &Payer, address: Pubkey, to: Option<Pubkey>, holder: leaving::By<'_>, way: &[[u8; 32]], state: Option<&Path>, from: Option<String>,
    kept: Option<&Path>, peers: &[String],
) -> Result<(), String> {
    let (m, l1) = by.open()?;
    let direct = kept.is_none() && from.is_none() && state.is_none();
    let m = asked_at(m, from);
    let vault = l1.observe_vault()?;
    let (at, key) = (address.to_bytes(), key_of(&address.to_bytes()));
    if holder.leaves.is_some() && holder.legs.is_none() && holder.treasury.is_none() {
        return Err("--leaves requires --treasury or --legs".into());
    }
    if way.len() > wind_out::MAX_WAY || ((state.is_some() || holder.home_below.is_some()) && way.is_empty()) {
        return Err("use --below with one to three ledger addresses for a child state".into());
    }
    if !peers.is_empty() || (m.custody.is_some() && vault.frozen && direct) {
        let recovered = recovered(&m, &vault, peers)?;
        let holder = leaving::By { bridge_ledger: Some(&recovered.ledger), ..holder };
        let Some(first) = way.first() else {
            return leaving::leave(&m, &l1, address, to, holder, None, Some(&recovered.account(&key)?));
        };
        let k = key_of(first);
        let child = recovered.below.get(&k).ok_or("no such child in the recovered ledger")?;
        let page = recovered.ledger.escape(&k, 0).ok_or("missing child account")?;
        let inside = leaving::Inside::of(&m, way, child, page[1..].to_vec())?;
        let parent = holder.home_below.map(|_| recovered.account(&key)).transpose()?;
        return leaving::leave(&m, &l1, address, to, holder, Some(&inside), parent.as_ref());
    }
    if m.custody.is_some() {
        if !way.is_empty() {
            let above = account(&m, &way[0])?;
            let encoded = hex::decode(above["escape"]["one_time"].as_str().ok_or("the network has no such account")?).map_err(|e| e.to_string())?;
            let opening = encoded.get(1..).ok_or("empty child opening")?.to_vec();
            let inside = leaving::Inside::of(&m, way, &below_kept(&m, &way[0], state)?, opening)?;
            return leaving::leave(&m, &l1, address, to, holder, Some(&inside), None);
        }
        let v = match kept {
            Some(f) => account_kept(f, &at, &vault.state)?,
            None => account(&m, &at)?,
        };
        return leaving::leave(&m, &l1, address, to, holder, None, Some(&v));
    }
    if holder.program_key.is_some() || holder.spl_account.is_some() || holder.home_below.is_some() {
        return Err("--program-key, --spl-account and --home-below are for a vault beside a verifier, and this is none".into());
    }
    if holder.treasury.is_some() || holder.legs.is_some() {
        return Err("this vault pays each update and each leg by itself, by ESCAPE: no command sends them. --treasury and --legs are for a vault beside a verifier".into());
    }
    let leaving::By { signer_key, one_time_key, recovery_code, number, .. } = holder;
    if !vault.frozen {
        return Err("the vault is not frozen: leave by an exit".into());
    }
    if kept.is_none() && state.is_none() {
        sees_the_end(&m);
    }
    if !way.is_empty() {
        return escape_below(&m, &l1, &vault, address, to, signer_key, one_time_key, way, state);
    }
    let v = match kept {
        Some(f) => account_kept(f, &at, &vault.state)?,
        None => account(&m, &at)?,
    };
    let encoded = hex::decode(v["escape"]["self"].as_str().ok_or("missing account opening")?).map_err(|e| e.to_string())?;
    let opening = |kind: u8| -> Result<Vec<u8>, String> {
        let mut data = encoded.clone();
        *data.first_mut().ok_or("empty account opening")? = kind;
        Ok(data)
    };
    let mut reader = dsig_solana_wire::claim_run::Reader(encoded.get(1..).ok_or("empty account opening")?);
    let record = wind_out::account(&vault.state, vault.inbox, &mut reader).map_err(|_| "the opening differs from the frozen ledger")?;
    let lamports = crate::l1::way_out::amount(&record)?;
    if record[0] != key || !reader.0.is_empty() || lamports == 0 || v["lamports"].as_str().and_then(|s| s.parse::<u64>().ok()) != Some(lamports) {
        return Err("the address or amount differs from the frozen opening, or there is nothing to withdraw".into());
    }
    if !matches!(record[2][0], 1 | 5 | 6) {
        return Err("no command pays a token account or a mint out of this vault".into());
    }
    let lamports = leaving::committee_due(&l1, &at, record[2][0] == 1, lamports)?;
    if let Some(owner) = v["owner_hex"].as_str() {
        if to.is_some_and(|t| t != address) { return Err("a program account returns only to its own address".into()); }
        let (owner, data) = (decode_hex_exact("owner_hex", owner)?, hex::decode(v["data_hex"].as_str().unwrap_or("")).map_err(|e| e.to_string())?);
        let units = l1.execute_action(&L1Action::LandEscaped { account: at, escape_data: opening(wind_out::SELF)?, owner, data })?;
        println!("the account {address} is on L1 again, for its program to fetch ({units} units)");
        return Ok(());
    }
    let recipient = to.unwrap_or(address).to_bytes();
    let holder = holder_of(&m, &m.step_chain()?.instance(), &key, signer_key, one_time_key, recovery_code)?.ok_or(HOLDER_SIGNS)?;
    if let Some(k) = own_key(&holder, &at) {
        if recipient != at {
            return Err("this vault pays a Solana address at that address: leave --to out, and send the lamports on from there".into());
        }
        has_room(&l1, &at, lamports)?;
        let units = l1.escape_itself(&[], &k, &opening(wind_out::SELF)?)?;
        println!("{lamports} lamports of {address} are there on L1 ({units} units)");
        return Ok(());
    }
    if recipient == at {
        return Err("name --to: the address of an account of a key is one where nobody signs on L1".into());
    }
    has_room(&l1, &recipient, lamports)?;
    // Only an account of a key has a nonce. Where there is none, the lamports wait for the account that the key would have made here.
    let unmade = if v["nonce"].is_null() { Some(holder.unmade(&address, number)?) } else { None };
    let (mut escape_data, ed25519_consent, onetime_consent_run) = match holder {
        HolderKey::Signer(k) => {
            let message = escape_message(&m.vault_address()?, &key, &recipient).to_vec();
            let signed = (k.verifying_key().to_bytes(), k.sign(&message).to_bytes(), message);
            (opening(wind_out::SIGNER)?, Some((signed, vec![])), None)
        }
        HolderKey::OneTime(seed) => {
            // The last one-time key of the key that the account has signs, or of its first where nobody made it. Its place tells the account's run from the payer's others.
            let keys = keys_now(seed, unmade.is_some(), &v)?;
            let run = l1.record_onetime_escape_consent(key[0] & 0xffff_ffff, &key, &keys, recipient, &[])?;
            (opening(wind_out::ONE_TIME)?, None, Some(run))
        }
    };
    let key = at;
    let units = l1.execute_action(&if let Some(of) = unmade {
        escape_data.extend(of.bytes());
        L1Action::EscapeUnmade { key, recipient, escape_data, ed25519_consent, onetime_consent_run }
    } else {
        L1Action::EscapeAccount { key, recipient, escape_data, ed25519_consent, onetime_consent_run }
    })?;
    println!("{lamports} lamports of {address} went to {} ({units} units)", Pubkey::new_from_array(recipient));
    Ok(())
}

/// A follower supplies the entire public history and the account opening.
/// No owner identifier is needed to reconstruct a frozen path.
fn light_notes(
    m: &NetworkManifest,
    pool: &PoolEnv,
) -> Result<(History, panzk_zkvm::solana_squared::shielded_amm::Shielded, Vec<u8>, Option<escape_door::OwnedBridgedToken>), String> {
    let v = account(m, &pool.notes_address)?;
    let raw = |name: &Value| hex::decode(name.as_str().ok_or("the settled ledger has no account of private notes")?).map_err(|e| e.to_string());
    let held = raw(&v["account_hex"])?;
    let a = Account::read(&mut &held[..]);
    let commitment = a.as_ref().and_then(Account::as_vk).and_then(|a| narrow(&a.commitment)).ok_or("not the account of private notes")?;
    let told: Told = serde_json::from_value(ask(&format!("{}/light/notes", base(&m.light_client_url)), None, LOOK)?).map_err(|e| format!("the notes' history: {e}"))?;
    let history = History::of(&told)?;
    let s = history.account(pool, m.step_chain()?.instance(), &commitment)?;
    // The opening after its kind, as every account's.
    let record = raw(&v["escape"]["one_time"])?.get(1..).ok_or("missing account opening")?.to_vec();
    let bridged = escape_door::OwnedBridgedToken::from_json(&v)?;
    Ok((history, s, record, bridged))
}

/// Custody-vault core of `--notes`: withdraws EVERY unspent native SOL note AND every unspent
/// bridged-token note owned by `keys` (dispatching per note by `o.note.asset_id`).
pub(crate) fn escape_notes_custody<R: L1Rpc>(
    l1: &VaultClient<R>,
    pins: &panzk_zkvm::solana_squared::frozen_escape::Pins,
    pool_asset: u64,
    history: &History,
    s: &panzk_zkvm::solana_squared::shielded_amm::Shielded,
    record: &[u8],
    bridged: Option<&escape_door::OwnedBridgedToken>,
    keys: &note_history::Keys,
    to: [u8; 32],
) -> Result<(), String> {
    let mine = history.unspent_for_escape(keys, s, pool_asset);
    if mine.is_empty() {
        return Err("no unspent private notes for this recovery code".into());
    }
    let native_id = panzk_zkvm::solana_squared::shielded_amm::note_asset(panzk_zkvm::solana_squared::NATIVE);
    let bridged_id = panzk_zkvm::solana_squared::step::is_l1_asset(pool_asset)
        .then(|| panzk_zkvm::solana_squared::shielded_amm::note_asset(pool_asset));
    each(&mine, |o| {
        if o.note.asset_id == native_id {
            has_room(l1, &to, o.note.amount)?;
            let item = s.escape_note(o, &to, pins.tier, crate::cli::fresh_secret()?)?;
            let units = l1.pay_frozen_item(pins, s, record, item)?;
            Ok(format!("a note of {} lamports paid ({units} units)", o.note.amount))
        } else if bridged_id.is_some_and(|b| o.note.asset_id == b) {
            let bt = bridged.ok_or("no bridged mint registry opening found for this shielded pool")?;
            let item = s.escape_token_note(o, &bt.mint, bt.decimals, &to, pins.tier, crate::cli::fresh_secret()?)?;
            let units = l1.pay_frozen_token_item(pins, s, record, &bt.bridge_opening, item, None)?;
            Ok(format!("a bridged token note of {} units paid ({units} units)", o.note.amount))
        } else {
            Err("unsupported note asset for frozen escape".into())
        }
    })
}

/// The wallet’s unspent private notes (SOL and bridged token), one at a time.
fn escape_notes(by: &Payer, to: Pubkey, code: &Path, from: Option<String>, peers: &[String]) -> Result<(), String> {
    let secret = secrets_of(&std::fs::read_to_string(code).map_err(|e| format!("{}: {e}", code.display()))?)?;
    let keys = note_history::Keys::new(secret("drgpool5-spend"), &secret("drgpool5-view"));
    let (m, l1) = by.open()?;
    let has_from = from.is_some();
    let m = asked_at(m, from);
    let vault = l1.observe_vault()?;
    if !vault.frozen {
        return Err("the vault is not frozen: leave by an exit".into());
    }
    let pool = PoolEnv::of(&m)?.ok_or("this network has no private notes")?;
    if m.custody.is_some() || !peers.is_empty() {
        let pins = crate::l1::way_out::escape_pins(&m)?;
        let (history, s, record, bridged) = if has_from && peers.is_empty() {
            light_notes(&m, &pool)?
        } else {
            let state = recovered(&m, &vault, peers)?;
            let (history, s) = state.shielded(&pool, pins.instance)?;
            let page = state.ledger.escape(&pool.notes, 0).ok_or("no frozen notes account")?;
            let bridged = state
                .ledger
                .get(&pool.notes)
                .and_then(|a| escape_door::OwnedBridgedToken::from_ledger(&state.ledger, a, &m.bridged_mints, None, None));
            (history, s, page[1..].to_vec(), bridged)
        };
        return escape_notes_custody(&l1, &pins, pool.shielded.asset, &history, &s, &record, bridged.as_ref(), &keys, to.to_bytes());
    }
    sees_the_end(&m);
    let (history, s, record, _) = light_notes(&m, &pool)?;
    let mine = history.unspent(&keys, &s, pool.shielded.asset);
    if mine.is_empty() {
        return Err(format!("no unspent note of lamports of this wallet is among the {} of the settled ledger", s.notes()));
    }
    println!("{} notes, of {} lamports together", mine.len(), mine.iter().map(|o| o.note.amount).sum::<u64>());
    let (key, to_) = (s.key_shown(), to.to_bytes());
    let verifier = pool.shielded.out.ok_or("notes that have no way out of a frozen vault")?.verifier;
    each(&mine, |o| {
        let n = o.note.amount;
        has_room(&l1, &to_, n)?;
        let salt = crate::cli::fresh_secret()?[..24].try_into().expect("24 bytes");
        let leaving = s.leave(o, &to_, n, salt, crate::cli::fresh_secret()?)?;
        let unspent = s.shown_unspent(&leaving.nullifiers)?;
        let units = l1.pay_note(&m, &NoteOut { leaving: &leaving, verifier, key: &key, record: &record, account: &dsig_solana_wire::ledger_run::bytes(&pool.notes), unspent: &unspent })?;
        Ok(format!("a note of {n} lamports went to {to} ({units} units)"))
    })
}

/// Validate each child opening and the paid record before using the holder's key.
#[allow(clippy::too_many_arguments)]
fn escape_below(
    m: &NetworkManifest, l1: &SolanaRpcL1Client, vault: &L1VaultSnapshot, address: Pubkey, to: Option<Pubkey>, signer_key: Option<&Path>, one_time_key: Option<&Path>, way: &[[u8; 32]], state: Option<&Path>,
) -> Result<(), String> {
    let (at, key) = (address.to_bytes(), key_of(&address.to_bytes()));
    let first = below_kept(m, &way[0], state)?;
    let (mut kept, mut inside) = (&first, vec![]);
    for k in &way[1..] {
        let at = key_of(k);
        kept = kept.below.get(&at).ok_or_else(|| format!("no ledger that settled is at {}", Pubkey::new_from_array(*k)))?;
        inside.push((at, &kept.ledger));
    }
    // Every way out of the first ledger's own account has the account's opening after its kind.
    let above = hex::decode(account(m, &way[0])?["escape"]["one_time"].as_str().ok_or("the network has no such account")?).map_err(|e| e.to_string())?;
    let recipient = to.unwrap_or(address).to_bytes();
    let inst = way.iter().fold(m.step_chain()?, |of, k| panzk_zkvm::solana_squared::step::child::below(&of, &key_of(k))).instance();
    let holder = holder_of(m, &inst, &key, signer_key, one_time_key, None)?.ok_or(HOLDER_SIGNS)?;
    let own = own_key(&holder, &at);
    let by = match (&own, &holder) {
        (Some(_), _) if recipient != at => return Err("this vault pays the signing address itself. Leave --to out".into()),
        (Some(_), _) => wind_out::SELF,
        _ if recipient == at => return Err("name --to: the address of an account of a key is one where nobody signs on L1".into()),
        (_, HolderKey::Signer(_)) => wind_out::SIGNER,
        (_, HolderKey::OneTime(_)) => wind_out::ONE_TIME,
    };
    let there = first.ledger.escape_from_below(&inside, &key, by).ok_or("that ledger has no such account")?;
    let escape_data = [&[way.len() as u8][..], above.get(1..).ok_or("empty child opening")?, &there].concat();
    let lamports = leaving::committee_below_due(l1, vault, way, &at, &escape_data)?;
    has_room(l1, &recipient, lamports)?;
    let units = if let Some(k) = own {
        l1.escape_itself(way, &k, &escape_data)?
    } else {
        let (ed25519_consent, onetime_consent_run) = match holder {
            HolderKey::Signer(k) => {
                let message = escape_message(&name_along(&m.vault_address()?, way), &key, &recipient).to_vec();
                (Some(((k.verifying_key().to_bytes(), k.sign(&message).to_bytes(), message), vec![])), None)
            }
            HolderKey::OneTime(seed) => {
                let salt = dg(&name_along(&m.vault_address()?, &[way, &[at]].concat()))[0];
                let a = kept.ledger.get(&key).and_then(Account::as_vk).ok_or("not an account of a key")?;
                let keys = keys_of(seed, Some(a))?;
                (None, Some(l1.record_onetime_escape_consent(salt, &key, &keys, recipient, way)?))
            }
        };
        l1.execute_action(&L1Action::EscapeAccountBelow { way: way.to_vec(), account: at, recipient, escape_data, ed25519_consent, onetime_consent_run })?
    };
    println!("{lamports} lamports of {address}, {} ledgers down, went to {} ({units} units)", way.len(), Pubkey::new_from_array(recipient));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cli::{KeygenOptions, generate_cluster_configs};

    #[test]
    fn custody_pays_native_exits_even_with_account_data_or_a_shell() {
        let to = [7; 32];
        let accounts = BTreeMap::from([(to, Held { owner: [8; 32], data: vec![1, 2, 3], mark: 1 })]);
        let account = Exit { kind: ACCOUNT, data: [1, 2, 3, 4], ..Exit::pay(to, 600) };
        let back = Exit { kind: BACK, ..Exit::pay(to, 700) };
        let value = Exit::pay(to, 800);
        for shell in [false, true] {
            for e in [&account, &back, &value] {
                assert_eq!(native_payout(false, e, &accounts, shell), NativePayout::Lamports);
            }
            assert_eq!(native_payout(true, &account, &accounts, shell), NativePayout::Land(&accounts[&to]));
            for e in [&back, &value] {
                let expected = if shell { NativePayout::RestoreShell } else { NativePayout::Lamports };
                assert_eq!(native_payout(true, e, &accounts, shell), expected);
            }
        }
    }

    fn bad(l: &[(Found, String)]) -> Vec<&str> {
        l.iter().filter(|f| f.0 == Found::Bad).map(|f| f.1.as_str()).collect()
    }

    /// What the web wallet's module says of the seed 1, 2, …, 32: its recovery code, its one-time key in the network of the vault 8, 8, …, 8 and its Ed25519 key. The code opens both accounts here, and with a digit wrong none.
    #[test]
    fn a_recovery_code_has_the_wallets_keys() {
        let code = "010203-040506-070809-0a0b0c-0d0e0f-101112-131415-161718-191a1b-1c1d1e-1f20bd-90f9f0";
        let once: Vec<u64> = hex::decode("67cf7dd3261cb2a9a8f1ed0903d79e2368f0f0aca967a85d7652ba099922de37").unwrap().as_chunks::<8>().0.iter().map(|w| u64::from_le_bytes(*w)).collect();
        let signs = decode_hex_exact::<32>("the key", "2b6a2b627dee623534df891a6269b34ebbd5d502373d888124d3be98aeac603c").unwrap();
        let at = |vk: &Root| home_of(vk, None, &PLAIN, 0);
        let [once, signs] = [at(&once.try_into().unwrap()), at(&vk_of(&VkDesc::Signer(signs)))];
        let of_code = |code: &str, at: &Root| HolderKey::of_code(code, &[8; 32], at);
        assert!(matches!(of_code(code, &once), Ok(HolderKey::OneTime(_))));
        assert!(matches!(of_code(&code.to_uppercase().replace('-', " "), &signs), Ok(HolderKey::Signer(_))));
        assert!(HolderKey::of_code(code, &[9; 32], &once).is_err(), "another key in another network");
        assert!(of_code(code, &[1; 4]).is_err_and(|e| e.contains("no account of the wallet")));
        assert!(of_code(&format!("1{}", &code[1..]), &once).is_err_and(|e| e.contains("mistake")));
        assert!(of_code(&code[1..], &once).is_err());
    }

    #[test]
    fn check_finds_what_would_stop_a_node() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 1, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        for c in made.committee.iter().chain(&made.provers).chain([&made.sequencer, &made.watchtower, &made.light_client]) {
            assert_eq!(bad(&check(c, true)), [""; 0], "{}", c.display());
        }
        let member = RoleConfig::load(&made.committee[1]).unwrap();
        let with = |change: &dyn Fn(&mut RoleConfig)| {
            let (mut c, path) = (member.clone(), dir.path().join("changed.toml"));
            change(&mut c);
            c.save(&path).unwrap();
            let found = check(&path, true);
            (bad(&found).join("; "), found.iter().filter(|f| f.0 == Found::Odd).count())
        };
        assert!(with(&|c| c.member_index = Some(2)).0.contains("is not member 2's key"));
        assert!(with(&|c| c.member_master_seed_file = None).0.contains("member_master_seed_file"));
        assert!(with(&|c| c.bind_addr = "somewhere".into()).0.contains("bind_addr"));
        assert_eq!(with(&|c| c.bind_addr = "0.0.0.0:0".into()), (String::new(), 0), "keygen gives every node the network's token");
        assert_eq!(with(&|c| (c.bind_addr, c.auth_token) = ("0.0.0.0:0".into(), None)), (String::new(), 1), "open to others, and without a token");
        // A rollout makes the directory of the log before the node has run.
        assert_eq!(with(&|c| c.wal_dir = tempfile::tempdir().unwrap().keep()), (String::new(), 0));
        let taken = TcpListener::bind("127.0.0.1:0").unwrap();
        assert_eq!(with(&|c| c.bind_addr = taken.local_addr().unwrap().to_string()), (String::new(), 1));
        // Nobody serves L1 there.
        assert!(bad(&check(&made.watchtower, false)).iter().any(|e| e.contains("L1 at")));
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            let key = made.keys_dir.join("finder.key");
            std::fs::set_permissions(&key, std::fs::Permissions::from_mode(0o644)).unwrap();
            assert!(bad(&check(&made.watchtower, true))[0].contains("chmod 600"));
        }
        // A manifest that somebody put another vault in.
        let m = NetworkManifest { vault_address_hex: "07".repeat(32), ..made.manifest };
        m.save(&made.network).unwrap();
        assert!(bad(&check(&made.light_client, true))[0].contains("another ledger"));
    }
}
