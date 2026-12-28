// SPDX-License-Identifier: AGPL-3.0-or-later
//! The commands of `solana-squared` and `solana-squared-node`: `keygen`, `node`, `l1-server`, `localnet up|status|down`, `deploy-systemd`, and what is done by hand ([`crate::ops`]).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use clap::{Parser, Subcommand, ValueEnum};
use dregg_onion::hornet::WorkerKeypair;
use dsig_solana_wire::bridge_vault::{Handoff, MAX_MEMBERS, MAX_WIND_SLOTS, members_root, two_thirds_rule};
use dsig_solana_wire::keccak::HostKeccak256;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::blind_seq::Committee;
use panzk_zkvm::solana_squared::evidence::VkDesc;
use panzk_zkvm::solana_squared::fission::{Pool, PoolKey, Rate, Terms};
use panzk_zkvm::solana_squared::operator::roster_root;
use panzk_zkvm::solana_squared::shielded_amm::{Shielded, ShieldedKey};
use panzk_zkvm::solana_squared::slot_encrypt::ggm_envelope::{MOST_TICKETS, slab_holds};
use panzk_zkvm::solana_squared::step::claims::{key_of, vk_of};
use panzk_zkvm::solana_squared::step::{LIMIT, Ledger, Root, wide};
use panzk_zkvm::solana_squared::{Account, NATIVE, VkAccount, solana_key};
use serde::{Deserialize, Serialize};
use solana_address::Address as Pubkey;

use crate::onion::{Door, Place, Relay, RelayPath, public_hex, vouch};
use crate::slots::Seating;
use crate::book::PoolEnv;
use crate::markets::MarketsConfig;
use crate::config::{
    ledger_code,
    load_secret_32,
    write_private,
    ClusterManifest, ClusterNodeSpec, GenesisPoolConfig, KeygenRoom, L1ExecutionKind, MemberManifestEntry, NetworkManifest, ProgramAccount, ProgramEntry, ProvedPoolConfig, RelayHost, RelayHosts, RoleConfig, RoleKind, write_secret_0600,
};
use crate::core::{ProducerEntry, ProducersConfig, vrf_pubkey_hex, vrf_secret};
use crate::deploy::role_config;
use crate::l1::{L1Adapter as _, SolanaRpcL1Client, associated_token_address, sealed_key_digest, vault_address};

#[path = "flow_ceremony.rs"]
mod flow_ceremony;
#[cfg(test)]
pub(crate) use flow_ceremony::CheckedReshare;

#[derive(Debug, Parser)]
#[command(name = "solana-squared", version = crate::BUILD, about = "Makes, runs and looks after a SolanaSquared network")]
pub struct Cli {
    #[command(subcommand)]
    pub command: Commands,
}

#[derive(Debug, Subcommand)]
pub enum Commands {
    /// Register or invoke a bounded SLBC program on a proof-settled network.
    #[command(subcommand)]
    Program(crate::program_cli::Operation),
    /// Deploy a Solana program on a running network, call one, and read its accounts.
    #[command(subcommand)]
    SolanaProgram(crate::solana_program_cli::Operation),
    /// Run one round of Flow epoch key generation or resharing with other operators.
    #[command(subcommand)]
    FlowCeremony(flow_ceremony::Action),
    /// Seal a forced L1 kind-3 entry to the vault's current clock window (`seal_window_log2 in 1..=8`)
    /// using `seal_l1_window_ticket` and enqueue it on Solana L1.
    SealWindow {
        /// Network manifest (`network.toml`) with Clean v3.1 `[custody]` settings.
        #[arg(long)]
        network: PathBuf,
        /// Solana payer keypair JSON file funding the inbox PDA rent + `V3_FORCED_FEE`.
        #[arg(long)]
        payer: PathBuf,
        /// JSON file holding the certified [`crate::l1::clean::EpochKeyDescriptor::Windowed`] pinned to `VaultV3.epoch_enc_key_hash`.
        #[arg(long)]
        descriptor: PathBuf,
        /// JSON file holding the committee's window ticket columns (`[{"member", "slab_id", "ticket_j", "u_hex", "path_hex"}]`).
        #[arg(long)]
        columns: PathBuf,
        /// Plaintext payload file to seal (e.g. signed `MempoolAction` JSON).
        #[arg(long)]
        plaintext: PathBuf,
        /// Optional L2 recipient (32-byte hex; defaults to payer pubkey).
        #[arg(long)]
        recipient: Option<String>,
        /// Optional lamport deposit amount alongside the sealed entry.
        #[arg(long, default_value_t = 0)]
        amount: u64,
        /// Optional refund address (32-byte hex; defaults to payer pubkey).
        #[arg(long)]
        refund: Option<String>,
        /// Optional Solana RPC URL override (defaults to `network.toml`'s `l1_rpc_url`).
        #[arg(long)]
        rpc_url: Option<String>,
    },
    /// Quote or submit a claims escrow settlement. Pass one --receipt
    /// PUBKEY_HEX:SIGNATURE_HEX per account in quote order for submission.
    PolytopeSettle {
        #[command(flatten)]
        at: crate::bounty::At,
        #[arg(long)]
        escrow: String,
        #[arg(long)]
        quote: bool,
        #[arg(long)]
        receipt: Vec<String>,
        /// Take one share by itself, `claim` or `refund`, and leave the other in the escrow.
        #[arg(long, value_parser = share)]
        only: Option<crate::claims::Share>,
        /// JSON with the original salt, coef and prompt for a legacy account cover.
        #[arg(long)]
        legacy: Option<PathBuf>,
    },
    /// Call the Solana programs of the ledger, by messages in the queue of its vault.
    Message {
        #[command(subcommand)]
        what: crate::message_cli::Operation,
    },
    /// Agents that nobody has the key of: make one, write to it, and run its episodes.
    Agent {
        #[command(subcommand)]
        what: crate::agent::AgentCmd,
    },
    /// Generate operator, `(t, N)` committee, `pqtr-sched` epoch schedules, prover & watchtower keys + `network.toml`.
    Keygen {
        #[arg(long)]
        out_dir: PathBuf,
        #[arg(long, default_value_t = 4)]
        committee_size: u32,
        #[arg(long, default_value_t = 1)]
        fault_bound: u32,
        #[arg(long, default_value_t = 2)]
        provers: u32,
        #[arg(long, default_value_t = 5)]
        ticket_bits: u8,
        #[arg(long, default_value_t = 18900)]
        base_port: u16,
        #[arg(long)]
        l1_rpc_url: Option<String>,
        /// Provers use a GPU.
        #[arg(long)]
        gpu: bool,
        /// A Solana program that the ledger runs, as `<its address on L1>=<its .so>`: built for sBPF versions 0 through 3, without an upgrade authority. Once
        /// for each.
        #[arg(long = "solana-program", value_parser = program_entry)]
        programs: Vec<ProgramEntry>,
        /// An account of such a program that the ledger begins with, without lamports, as `<its address>=<the program>:<file of its data>`. Once for each.
        #[arg(long = "program-account", value_parser = program_account, requires = "programs")]
        program_accounts: Vec<ProgramAccount>,
        /// Where the vault program is on L1, if it is there already. Otherwise a key is made for it.
        #[arg(long, value_parser = l1_address)]
        program_id: Option<Pubkey>,
        /// Where the stateless trampoline program (`trampoline.so`) is on L1, if it is there already. Otherwise a key is made for it.
        #[arg(long, value_parser = l1_address)]
        trampoline_program_id: Option<Pubkey>,
        /// Where the slab verifier program is on L1, if it is there already: a shielded note leaves a frozen vault by its receipt. Otherwise a key is made for it.
        #[arg(long, value_parser = l1_address)]
        exit_verifier: Option<Pubkey>,
        /// The key under which the circuits of private notes and the keys of the batches' proofs are sealed on L1, if one network after another is to go by the same: with `--exit-verifier` and
        /// `--program-id` those that are there cost nothing. `bootstrap --sealer-key` seals what is not. [default: this network's payer]
        #[arg(long, value_parser = l1_address)]
        sealer: Option<Pubkey>,
        /// Slots past the operator's lease without a settled batch after which anybody may freeze the vault, for good, and everybody leaves by what the
        /// last settled state has of them. Choose a positive window longer than any outage the network is to survive.
        /// [default: 216000, and 6480000 with `--l1-rpc-url`]
        #[arg(long)]
        wind_slots: Option<u64>,
        /// Slots the operator has to settle the next batch, and an idle one's longest time between two. An entry of L1's queue may wait for no longer, or no batch settles any
        /// more, so on a cluster it is at least 9000. [default: 3000, 3000 for each slot of L1 in one of the ledger's where there are many producers, and 216000 with `--l1-rpc-url`]
        #[arg(long)]
        lease_slots: Option<u64>,
        /// Slots a bond waits before its operator has it back. [default: 50, and 216000 with `--l1-rpc-url`]
        #[arg(long)]
        unbond_slots: Option<u64>,
        /// Solana slots per ledger slot. A fallback block and its proof must reach peers within four ledger slots.
        #[arg(long)]
        slot_len: Option<u64>,
        /// Logical batches per epoch. Also sizes the first Flow deal unless --first-epoch is set.
        /// A later staged deal cannot extend a running standalone network's coverage.
        #[arg(long, default_value_t = MAX_SEQS)]
        max_seqs: u64,
        /// Logical batches in the first epoch. Budget for every header, including setup and
        /// batches without orders. A weighted Flow deal stops accepting orders at this number.
        #[arg(long)]
        first_epoch: Option<u64>,
        #[arg(long)]
        name: Option<String>,
        /// Begin without a public pool, a shielded account and a faucet. What they hold when a vault is frozen has no holder to take it out.
        #[arg(long)]
        no_pool: bool,
        /// Leave the pool's Flow key to independent operators running flow-ceremony before bootstrap.
        #[arg(long, conflicts_with_all = ["no_pool", "demo_cohort"])]
        defer_flow: bool,
        /// Lamports that the public pool begins with, and as many tokens as they are worth at its first price. Whoever starts the network deposits them.
        #[arg(long, default_value_t = POOL_LAMPORTS, value_parser = clap::value_parser!(u64).range(LEAST_POOL..=1 << 60))]
        pool_lamports: u64,
        /// Lamports that the concentrated pool and the order book begin with together. Whoever starts the network deposits them. Without a number they have their usual size, some 450 SOL on a network
        /// that proofs settle, which is for a Solana of one's own.
        #[arg(long, conflicts_with = "no_pool", value_parser = clap::value_parser!(u64).range(crate::markets::LEAST_VENUES..=1 << 60))]
        market_lamports: Option<u64>,
        /// Lamports that the faucet of private notes begins with. With none it pays test tokens alone.
        #[arg(long, default_value_t = FAUCET_LAMPORTS)]
        faucet_lamports: u64,
        /// The members register keys of slot encryption: orders are sealed to a round of the whole committee, with no ticket reserved first. A network
        /// of many producers has them always.
        #[arg(long)]
        slot_orders: bool,
        /// Use erasure-free adaptive lattice threshold IBE (`tibe_master_pk`, 0 `.reg` files, unbounded batches, 0 `GetSlotColumns` round-trip) in place of `.reg` slot directories. Enabled by default on proof-settled multi-member networks.
        #[arg(long, conflicts_with = "no_lattice_tibe")]
        lattice_tibe: bool,
        /// Disable lattice TIBE and fall back to legacy `.reg` slot-key directories (for existing pins / compatibility).
        #[arg(long, conflicts_with = "lattice_tibe")]
        no_lattice_tibe: bool,
        /// Use only the private lottery, including its empty blocks, on a multi-producer network.
        #[arg(long)]
        lottery_only: bool,
        /// The stakes of the on-demand producers in least bonds, as `50,20,15,10,5`. Without it the operator makes them all.
        #[arg(long, value_delimiter = ',')]
        producers: Vec<u64>,
        /// Among how many equal seats the keys of slot encryption are shared out by stake, where there are many producers. More follow the stake more closely, and each
        /// has 5.4 MB of keys that every node reads.
        #[arg(long, default_value_t = 16)]
        seats: u32,
        /// Where wallets outside reach the network, as they write it: `https://<host>/node`.
        #[arg(long)]
        public_url: Option<String>,
        /// Begin with an issuer of credentials for tests: a claim at a faucet once a day for each credential, and a poll ([`crate::doors`]).
        #[arg(long)]
        credentials: bool,
        /// Explicit URL of the faucet process that pays credential claims (`[credentials] faucet` in `sequencer.toml`).
        #[arg(long, requires = "credentials")]
        credentials_faucet: Option<String>,
        /// Single-use GGM envelope tickets per slab (a power of two up to 65536, or `0` to disable).
        #[arg(long, default_value_t = TICKETS)]
        tickets: u32,
        /// Seat-vouched `dregg-onion` HORNET relays (`0` or `2`). Defaults to `2` whenever the committee has at least three seats.
        #[arg(long)]
        relays: Option<u8>,
        /// Seed markets for ETH/USD, SOL/USD and Base WETH/USDC with chain checkpoints, credentials and gifts.
        /// For HOOD/USD also set SSQ_ROBINHOOD_EQUITY_ORACLE and SSQ_ROBINHOOD_EQUITY_SLOT to the contract and storage slot in hex.
        #[arg(long)]
        demo_cohort: bool,
        /// JSON array of binary bearer feed terms. Each entry names a zero-based
        /// claims source, one publication time (ledger slot), and three reporter
        /// account addresses in hex. Any two reporters must sign.
        #[arg(long, value_name = "PATH")]
        bearer_feeds: Option<PathBuf>,
        /// Optional Ethereum L1 JSON-RPC endpoint for the in-process `chain_relayer` in `--demo-cohort`.
        #[arg(long)]
        eth_rpc_url: Option<String>,
        /// Optional Ethereum Beacon Light Client API endpoint for `--demo-cohort`.
        #[arg(long)]
        eth_beacon_url: Option<String>,
        /// Optional Base (`8453`) JSON-RPC endpoint for `--demo-cohort`.
        #[arg(long)]
        base_rpc_url: Option<String>,
        /// Optional Robinhood Chain (`4663`) JSON-RPC endpoint for `--demo-cohort`.
        #[arg(long)]
        robinhood_rpc_url: Option<String>,
        /// Optional lamports a forced L1 inbox entry (`kind >= 1`) pays into its record for whoever closes it (`0..=2^32`).
        #[arg(long, default_value_t = 0)]
        forced_fee: u64,
        /// Where the anchors of the latest slots of Solana's mainnet are, 64 in a row or more, for `--demo-cohort`: its market on SOL is opened on them, and not without.
        #[arg(long)]
        solana_anchors_url: Option<String>,
    },
    /// Run a single composable node role daemon (`sequencer`, `committee`, `prover`, `watchtower`, `light-client`).
    Node {
        #[arg(long)]
        config: PathBuf,
        #[arg(long)]
        role: Option<RoleKind>,
        #[arg(long)]
        gpu: bool,
    },
    /// Check peer builds and clocks, the deployed vault and this machine's proving files.
    Doctor {
        /// The operator's network.toml, or cluster.toml to include assigned prover hosts.
        #[arg(long)]
        manifest: PathBuf,
    },
    /// Prove for a network from outside it: ask its sequencer for jobs, prove them, check the proofs and send them back. It has a key
    /// and no other state; stop it at any time, and its job goes to another. The network needs to know nothing of the key.
    Prove {
        /// The network's address, `https://<host>/node`, or its sequencer's. Of a network with many producers each one's, which are asked in turn.
        #[arg(long = "sequencer", required = true)]
        sequencers: Vec<String>,
        /// The vault's address, base58 or hex. Without it the first server's word is taken for which vault the network has.
        #[arg(long)]
        vault: Option<String>,
        /// Made if there is none; its public key is printed.
        #[arg(long)]
        key_file: PathBuf,
        /// Prove on a GPU, in a build with the `vulkan` feature.
        #[arg(long)]
        gpu: bool,
        /// Threads to prove on; by default, as many as there are cores.
        #[arg(long)]
        threads: Option<usize>,
        /// Stop after so many seconds without a job.
        #[arg(long)]
        idle_s: Option<u64>,
    },
    /// Time the proofs of a full batch on this machine, for its committee and for L1, each checked. Nothing is sent anywhere.
    ProveBench {
        #[arg(long, default_value = "small")]
        room: String,
        /// The `profile` of the network's manifest. `keygen` writes the default.
        #[arg(long, default_value = PROFILE, value_parser = ["everyday80", "standard128"])]
        profile: String,
        #[arg(long)]
        gpu: bool,
        /// Threads to prove on; by default, as many as there are cores.
        #[arg(long)]
        threads: Option<usize>,
        #[arg(long, default_value_t = 3)]
        runs: u32,
    },
    /// Print the public key of a node's `onion_key_file` or of a relay's key file, for the routes of wallets; make the file if there is none.
    OnionKey {
        #[arg(long)]
        key_file: PathBuf,
    },
    /// Run a relay. Set SSQ_COMPACT_RELAY to the station TOML for a paid three-hop circuit.
    /// Without it this serves the two-hop stream protocol. Use independent operators.
    OnionRelay {
        /// The relay's own key, as `onion-key` makes it.
        #[arg(long)]
        key_file: PathBuf,
        #[arg(long)]
        bind_addr: String,
        /// Destination in HOST:PORT form. A compact relay takes exactly one next address.
        /// The last hop forwards to the node's `onion_bind_addr`.
        #[arg(long, required = true)]
        next: Vec<String>,
        /// The public key of a first relay. With one or more this is a second relay, and takes streams from those alone.
        #[arg(long)]
        ingress_key: Vec<String>,
    },
    /// Serve a node's HTTP locally. Set SSQ_COMPACT_ROUTE to the middle key and credential
    /// configuration for three paid hops. Without it the gateway uses the two-hop stream.
    OnionGateway {
        /// The network's manifest, which names its relays and who vouches for each: a file, or the network's address. Whoever asks that address shows it theirs this once.
        #[arg(long, required_unless_present = "route")]
        network: Option<PathBuf>,
        /// Other relays than the network's: [`crate::onion::OnionRoute`] in TOML.
        #[arg(long, conflicts_with = "network")]
        route: Option<PathBuf>,
        /// A local Slots::write export from your SlotReceipt receiver. Check
        /// live accounts with .acctproof and .silence files beside that export.
        #[arg(long, requires = "network")]
        verified_slots: Option<PathBuf>,
        #[arg(long, default_value = "127.0.0.1:18990")]
        bind_addr: String,
    },
    /// Serve strangers: a built web app at `/`, and under `/node` what a browser needs of a network's light client and its faucet, with limits. It holds no key.
    Front {
        /// [`crate::front::FrontConfig`] in TOML.
        #[arg(long)]
        config: PathBuf,
    },
    /// Give test lamports to accounts of a network that ask, once each: from a key of its own, on L1. The front passes requests on to it.
    Faucet {
        #[arg(long)]
        network: PathBuf,
        #[arg(long)]
        key_file: PathBuf,
        /// Where it writes whom it paid.
        #[arg(long)]
        ledger: PathBuf,
        #[arg(long, default_value = "127.0.0.1:18991")]
        bind_addr: String,
        /// Lamports for the account in the ledger, and for its address on L1.
        #[arg(long, default_value_t = 20_000_000)]
        here: u64,
        #[arg(long, default_value_t = 3_000_000)]
        above: u64,
        /// Payments in a day.
        #[arg(long, default_value_t = 50)]
        daily: usize,
        /// The secret of its account in the ledger (`keys/user-faucet-purse.key` of `seed-demo`): after each payment it draws one payment of a treasury that this account owns into it, and takes that out to its key on L1.
        #[arg(long)]
        purse_key: Option<PathBuf>,
    },
    /// Keep the index of an explorer: what each batch did, how L1 checked it, and where each account, deposit and payment is. It holds no key, and serves `/explore`.
    Explorer {
        #[arg(long)]
        network: PathBuf,
        /// Where it writes what it read, in a file for each vault.
        #[arg(long)]
        data: PathBuf,
        /// Where the network's manifest has it (`explorer_url`), or a front (`explorer`).
        #[arg(long, default_value = "127.0.0.1:18992")]
        bind_addr: String,
    },
    /// Follow a network from outside and keep all of its batches: a light client that anybody runs, which believes the server it reads from in nothing. It answers as the network's own does,
    /// so wallets, `escape` and other followers can ask it when the network is gone.
    Follow(crate::follow::Options),
    /// Show what goes on between layers: an account's trip into a ledger that settles in this one and home, and orders from another chain.
    Layers {
        #[arg(long)]
        network: PathBuf,
        /// Holds what travels, and pays for it with test lamports.
        #[arg(long)]
        key_file: PathBuf,
        /// Where the network's manifest has it (`layers_url`).
        #[arg(long)]
        bind_addr: String,
    },
    /// Run the embedded multi-client `LiteSVM` Solana JSON-RPC server with the vault's program.
    L1Server {
        #[arg(long)]
        bind_addr: String,
        /// `solana_squared_sbf.so`; without it, the program that Lean writes, if it has all that the network of the manifest asks for.
        #[arg(long)]
        program: Option<PathBuf>,
        #[arg(long)]
        manifest: Option<PathBuf>,
        #[arg(long)]
        bootstrap_keys_dir: Option<PathBuf>,
    },
    /// A whole network on this machine: a process for each node, with its PID file and log.
    Localnet {
        #[command(subcommand)]
        action: LocalnetAction,
    },
    /// Say which machine runs which node, and check that any one place can be lost for good with its disk: `deploy-systemd` takes the cluster that this writes.
    Place {
        /// The machines: docs/guide/multi-host-ha.md.
        #[arg(long)]
        hosts: PathBuf,
        /// `cluster.toml` as `keygen` wrote it. Without one, a network of `--producers` and `--provers` is checked that is still to be made.
        #[arg(long, conflicts_with_all = ["producers", "provers", "no_relays"], requires = "out")]
        manifest: Option<PathBuf>,
        /// Where the cluster goes that has the machines in it.
        #[arg(long, requires = "manifest")]
        out: Option<PathBuf>,
        /// The program that is sent to the machines.
        #[arg(long, requires = "manifest")]
        binary: Option<PathBuf>,
        #[arg(long, value_delimiter = ',', required_unless_present = "manifest")]
        producers: Vec<u64>,
        #[arg(long, default_value_t = 2)]
        provers: u32,
        #[arg(long)]
        no_relays: bool,
        #[arg(long)]
        json: bool,
    },
    /// Write `systemd` user units and an idempotent SSH/rsync rollout script from `cluster.toml`.
    DeploySystemd {
        #[arg(long)]
        manifest: PathBuf,
        #[arg(long)]
        out_dir: PathBuf,
    },
    /// Write the files that this program reads at run time out of the checkout it was built in, so that it makes networks and runs nodes on a machine without one: there `SSQ_L1_DIR` names `rooms` in this directory.
    Artifacts {
        #[arg(long)]
        out_dir: PathBuf,
        /// The room of the networks, as `keygen` has it.
        #[arg(long, default_value = ROOM)]
        room: String,
    },
    /// A network over several machines, on a validator of its own, up and down by one command.
    Rehearse {
        #[command(subcommand)]
        what: crate::rehearse_config::RehearseCmd,
    },
    /// Accounts whose verifier can be replaced: certificates for a site, and accounts by hand.
    Agile {
        #[command(subcommand)]
        what: crate::agile::AgileCmd,
    },
    /// Fold equal payments in 2, 4 or 8 passes and claim their proof bounties.
    PraodHunt(crate::treasury::praod::Hunt),
    /// Open, fund, pay or improve a treasury settled by the recursive proof.
    Treasury {
        #[command(subcommand)]
        what: crate::treasury::TreasuryCmd,
    },
    /// Contracts that pay whoever makes their circuit cheaper.
    Bounty {
        #[command(subcommand)]
        what: crate::bounty::BountyCmd,
    },
    /// Look for circuits that somebody pays to have cheaper, find a cheaper one and offer it sealed; or make one of a file cheaper.
    HuntBounties(crate::bounty_hunter_service::HuntArgs),
    /// Run a ledger inside a network, or inside another such ledger, and use one: each settles by its own proof, which L1 checks.
    Ledger {
        #[command(subcommand)]
        what: crate::ledger::LedgerCmd,
    },
    /// The demo issuer of credentials.
    Credentials {
        #[command(subcommand)]
        what: crate::credentials::CredentialsCmd,
    },
    /// Seats of the committee: make a key for one, give one away, run its node, see who has them.
    Seat {
        #[command(subcommand)]
        what: crate::seats::SeatCmd,
    },
    #[command(flatten)]
    Ops(crate::ops::Ops),
    /// Open the vault of a network that `keygen` made on its cluster, where the vault program is already: pay its keys, make its token, seal the key of its
    /// proofs, open and bond. Begun again, it goes on from what is there. Not for mainnet.
    Bootstrap {
        /// The directory `keygen` wrote.
        #[arg(long)]
        dir: PathBuf,
        /// Pays for it all: a key in hex or as the Solana CLI writes it.
        #[arg(long, required_unless_present = "dry_run")]
        funder_key: Option<PathBuf>,
        /// Print what each program and each key costs on the cluster, what for and how it comes back, and pay nobody. With a funder's key also whether it can pay.
        #[arg(long)]
        dry_run: bool,
        /// The key of keygen's `--sealer`: it seals what is not there yet, for this network and for those after it.
        #[arg(long)]
        sealer_key: Option<PathBuf>,
        /// The sealer gives up closing what it sealed, for good: nobody can take it from the networks that go by it, and its rent stays there. Read `--dry-run` first.
        #[arg(long, requires = "sealer_key")]
        keep_sealed: bool,
        /// Lamports that the payer has at least, beside what it deposits. Without it it has what sealing the keys, settling and some days of fees take.
        #[arg(long, default_value_t = 0)]
        payer_lamports: u64,
        /// Busy hours of fees to fund per producer, in addition to the settlement reserve.
        #[arg(long, default_value_t = crate::bill::PRODUCER_HOURS, value_parser = clap::value_parser!(u32).range(1..))]
        producer_hours: u32,
        /// Lamports that the key of the network's faucet is brought up to. Zero: it is left as it is, and a faucet under it has nothing to give.
        #[arg(long, default_value_t = 0)]
        faucet_lamports: u64,
    },
    /// Idempotently seed a live network so every visitor surface is populated (demo credential holder, funded keyless SovereignAgent, resting FlowCurve liquidity, and optional bounty offers).
    SeedDemo(crate::demo_seed::SeedDemoArgs),
    /// Configure the private directory of a rich rehearsal and check the funded books against its L1 vault.
    CohortSeed(crate::demo_seed::cohort::CohortSeedArgs),
    /// Do what a user does on a network that runs, and check each step: two accounts, a deposit from L1, a payment, and an exit that L1 pays.
    Journey {
        /// Where the two users' keys are kept, under `keys`: the directory `keygen` wrote, or any other.
        #[arg(long)]
        dir: PathBuf,
        /// The front of the network (`https://<host>/node`), or its manifest (default: `network.toml` in `--dir`). By its front it goes the way that visitors go.
        #[arg(long)]
        manifest: Option<PathBuf>,
        /// Pays for the deposit and the claim on L1.
        #[arg(long)]
        payer_key: PathBuf,
        /// The longest that one step may take, in seconds.
        #[arg(long, default_value_t = 1_200)]
        patience_s: u64,
        /// Bring no private orders. The last line says that they were left out.
        #[arg(long)]
        no_private_orders: bool,
    },
}

#[derive(Debug, Subcommand)]
pub enum LocalnetAction {
    /// Spawn real OS processes for L1 + Sequencer + Committee `1..N` + Provers `1..M` + Watchtower + Light Client.
    Up {
        #[arg(long)]
        dir: PathBuf,
        #[arg(long, default_value_t = 4)]
        committee_size: u32,
        #[arg(long, default_value_t = 1)]
        fault_bound: u32,
        #[arg(long, default_value_t = 2)]
        provers: u32,
        #[arg(long, default_value_t = 18900)]
        base_port: u16,
        /// The vault program (default: `$SOLANA_SQUARED_SBF_SO` on a per-leg vault, and Lean's `vault_node.so` on a custody vault; `--program` overrides either). The pool needs `$DSIG_SOLANA_SBF_SO` too, for private notes.
        #[arg(long)]
        program: Option<PathBuf>,
        #[arg(long)]
        gpu: bool,
        /// A network by its name. What the options below say goes before what the name does.
        #[arg(long, value_enum, default_value_t = Profile::OneSequencer)]
        profile: Profile,
        /// As `keygen`'s: the stakes of many producers. They are the committee then, and `--committee-size` and `--fault-bound` say nothing.
        #[arg(long, value_delimiter = ',')]
        producers: Vec<u64>,
        /// As `keygen`'s: orders are sealed to a round of the members, with no ticket reserved first.
        #[arg(long)]
        slot_orders: bool,
        /// As `keygen`'s: use erasure-free adaptive lattice threshold IBE (`tibe_master_pk`, 0 `.reg` files, unbounded batches). Enabled by default on proof-settled multi-member networks.
        #[arg(long, conflicts_with = "no_lattice_tibe")]
        lattice_tibe: bool,
        /// As `keygen`'s: disable lattice TIBE and fall back to legacy `.reg` slot-key directories.
        #[arg(long, conflicts_with = "lattice_tibe")]
        no_lattice_tibe: bool,
        /// As `keygen`'s.
        #[arg(long)]
        seats: Option<u32>,
        /// As `keygen`'s: slots of L1, which are 0.4 seconds here, in one of the ledger's.
        #[arg(long)]
        slot_len: Option<u64>,
        /// As `keygen`'s: batches of an epoch.
        #[arg(long)]
        max_seqs: Option<u64>,
        /// As `keygen`'s: begin without a public pool, a shielded account and a faucet.
        #[arg(long)]
        no_pool: bool,
        /// As `keygen`'s.
        #[arg(long = "solana-program", value_parser = program_entry)]
        programs: Vec<ProgramEntry>,
        /// The address of the vault program, for programs that were built to name it.
        #[arg(long, value_parser = l1_address)]
        program_id: Option<Pubkey>,
        /// Use the V3 custody proof room and register a Solana token at genesis (base58 mint:decimals). May be repeated.
        #[arg(long = "bridge-mint", value_parser = bridge_mint, conflicts_with = "on_cluster")]
        bridged_mints: Vec<crate::config::BridgedMint>,
        /// As `keygen`'s: the address of the stateless trampoline program on L1.
        #[arg(long, value_parser = l1_address)]
        trampoline_program_id: Option<Pubkey>,
        /// As `keygen`'s: seat-vouched `dregg-onion` HORNET relays (`0` or `2`, default `2` when `n >= 3`).
        #[arg(long)]
        relays: Option<u8>,
        /// `crossing_counter.so`: the ledger runs it, and a process shows an account of it going from layer to layer (`layers`).
        #[arg(long, conflicts_with_all = ["programs", "program_id", "on_cluster"])]
        layers: Option<PathBuf>,
        /// L1 is the cluster that the network of `dir` names, where `bootstrap` opened its vault: start the nodes alone. After `down` they go on from their logs. Those that run are left as they are, so the same
        /// command starts again what has ended.
        #[arg(long)]
        on_cluster: bool,
        /// Begin without the agent that nobody has the key of, and skip it when seeding the local demo.
        #[arg(long)]
        no_agent: bool,
        /// As `keygen`'s: an issuer of credentials for tests, with the faucet that pays claims.
        #[arg(long, conflicts_with = "on_cluster")]
        credentials: bool,
        /// Turnkey demo mode: runs `seed-demo` (funded SovereignAgent and resting FlowCurve counterparty liquidity) right after startup.
        #[arg(long, conflicts_with = "on_cluster")]
        demo: bool,
        /// What a new network calls itself, as `keygen` has it.
        #[arg(long)]
        name: Option<String>,
        /// As `keygen`'s: where wallets reach it from outside.
        #[arg(long)]
        public_url: Option<String>,
        /// Seed markets, credentials and gifts, and start the bounty hunter. Configure RPC URLs to start the chain relayer.
        /// For HOOD/USD also set SSQ_ROBINHOOD_EQUITY_ORACLE and SSQ_ROBINHOOD_EQUITY_SLOT to the contract and storage slot in hex.
        #[arg(long)]
        demo_cohort: bool,
        /// JSON array of binary bearer feed terms. Each entry names a zero-based
        /// claims source, one publication time (ledger slot), and three reporter
        /// account addresses in hex. Any two reporters must sign.
        #[arg(long, value_name = "PATH")]
        bearer_feeds: Option<PathBuf>,
        /// Optional Ethereum L1 JSON-RPC endpoint for `chain_relayer` in `--demo-cohort`.
        #[arg(long)]
        eth_rpc_url: Option<String>,
        /// Optional Ethereum Beacon Light Client API endpoint for `--demo-cohort`.
        #[arg(long)]
        eth_beacon_url: Option<String>,
        /// Optional Base (`8453`) JSON-RPC endpoint for `--demo-cohort`.
        #[arg(long)]
        base_rpc_url: Option<String>,
        /// Optional Robinhood Chain (`4663`) JSON-RPC endpoint for `--demo-cohort`.
        #[arg(long)]
        robinhood_rpc_url: Option<String>,
        /// Optional lamports a forced L1 inbox entry (`kind >= 1`) pays into its record for whoever closes it (`0..=2^32`).
        #[arg(long, default_value_t = 0)]
        forced_fee: u64,
        /// Where the anchors of the latest slots of Solana's mainnet are, 64 in a row or more, for `--demo-cohort`: its market on SOL is opened on them, and not without.
        #[arg(long)]
        solana_anchors_url: Option<String>,
    },
    /// Inspect live PID liveness and `/status` RPC telemetry across all spawned localnet processes.
    Status {
        #[arg(long)]
        dir: PathBuf,
    },
    /// Stop all spawned localnet processes strictly by their `<role>.pid` files.
    Down {
        #[arg(long)]
        dir: PathBuf,
    },
}

impl LocalnetAction {
    /// What `up` starts.
    fn options(self) -> Option<LocalnetOptions> {
        let LocalnetAction::Up {
            dir, committee_size, fault_bound, provers, base_port, program, gpu, profile, producers, slot_orders, lattice_tibe, no_lattice_tibe, seats, slot_len, max_seqs, no_pool, programs, program_id, trampoline_program_id, relays, on_cluster, layers, name, public_url, credentials, demo,
            bridged_mints, demo_cohort, bearer_feeds, eth_rpc_url, eth_beacon_url, base_rpc_url, robinhood_rpc_url, solana_anchors_url,
            forced_fee,
            no_agent,
        } = self
        else {
            return None;
        };
        let named = profile.of(LocalnetOptions::new(dir));
        // A bridged mint selects custody. Its proof has no credential or dealer
        // program. Keep explicit credential requests for the normal compatibility check.
        let market_demo = demo && bridged_mints.is_empty();
        let relayer = demo_cohort
            .then(|| crate::cohort_feeds::demo_relayer_config(None, eth_rpc_url, eth_beacon_url, base_rpc_url, robinhood_rpc_url, solana_anchors_url))
            .flatten();
        Some(LocalnetOptions {
            committee_size,
            fault_bound,
            provers,
            base_port,
            program,
            gpu,
            programs,
            program_id: program_id.map(|k| k.to_bytes()),
            trampoline_program_id: trampoline_program_id.map(|k| k.to_bytes()),
            relays,
            on_cluster,
            bridged_mints,
            producers: if producers.is_empty() { named.producers.clone() } else { producers },
            slot_orders: slot_orders || named.slot_orders,
            lattice_tibe: if no_lattice_tibe { false } else { lattice_tibe || named.lattice_tibe },
            no_lattice_tibe: no_lattice_tibe || (named.no_lattice_tibe && !lattice_tibe),
            seats: seats.unwrap_or(named.seats),
            slot_len: slot_len.unwrap_or(named.slot_len),
            max_seqs: max_seqs.unwrap_or(named.max_seqs),
            pool: !no_pool,
            agent_lamports: if no_agent || on_cluster { 0 } else { crate::agent::DESK_LAMPORTS },
            credentials: credentials || market_demo || demo_cohort,
            layers,
            name,
            public_url,
            demo_dealer: market_demo,
            bearer_feeds,
            demo_cohort,
            relayer,
            forced_fee,
            ..named
        })
    }
}

/// The room that `keygen` makes a vault for whose batches L1 checks proofs of: the smallest that takes every kind of entry of L1's queue. A vault whose proofs
/// had no room for one kind would stop for good at the first of it.
pub const ROOM: &str = panzk_zkvm::solana_squared::step::closed::mosaic::ROOM;
/// The profile of a network's proofs.
const PROFILE: &str = "everyday80";
/// The signed setup of a network's directory, among its keys.
pub(crate) const DIRECTORY_SETUP: &str = "directory-setup.json";
/// Default TOPRF committee epoch of a network's directory.
pub const DIRECTORY_EPOCH: u64 = 1;
/// Default global-handle lease fee in lamports of a network's directory (0.001 SOL, above Solana's 890,880-lamport 0-byte rent-exempt minimum so a fresh treasury account can receive its first exit).
pub const DIRECTORY_LEASE_LAMPORTS: u64 = 1_000_000;
/// Default global-handle lease term in ledger slots of a network's directory.
pub const DIRECTORY_LEASE_SLOTS: u64 = 100_000;
/// Default post-expiry lease grace window in ledger slots of a network's directory.
pub const DIRECTORY_LEASE_GRACE_SLOTS: u64 = 0;

/// The networks that `localnet up` knows by name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum Profile {
    /// One sequencer makes every batch, and a committee locks and certifies it.
    OneSequencer,
    /// Four producers rotate by stake on demand. The private Samasika lottery takes over during a stall. Orders are sealed to keys that no third of
    /// the stake holds enough of.
    Samasika,
    /// Multi-seat rotating leaders with `< 150 ms` micro-batch `ANCHOR`, `> 2/3` raw-stake Witness `Seal`, single-use GGM envelopes, and `L1Proof` settlement targeting `vault_node.so` + `trampoline.so`.
    Alpenglow,
}

impl Profile {
    /// `o` as this network has it. Of the four stakes any one may be away: the others are more than two thirds. A slot of the ledger is one of L1's, so
    /// a block can be locked each slot. During an outage a lottery block has four slots to reach its peers. Five seats leave each producer one key to sealed orders,
    /// and three of the four open them.
    fn of(self, o: LocalnetOptions) -> LocalnetOptions {
        match self {
            Profile::OneSequencer => o,
            Profile::Samasika | Profile::Alpenglow => LocalnetOptions {
                producers: vec![30, 25, 25, 20],
                slot_orders: true,
                seats: 5,
                slot_len: 1,
                ..o
            },
        }
    }
}

fn l1_address(s: &str) -> Result<Pubkey, String> {
    s.parse().map_err(|_| format!("{s}: not an address of L1"))
}

fn bridge_mint(s: &str) -> Result<crate::config::BridgedMint, String> {
    let (mint, decimals) = s.split_once(':').ok_or("write <mint>:<decimals>")?;
    Ok(crate::config::BridgedMint::of(&l1_address(mint)?.to_bytes(), decimals.parse().map_err(|_| "invalid mint decimals")?))
}

/// `<address>=<owner>:<file of its data>`.
fn program_account(s: &str) -> Result<ProgramAccount, String> {
    let (address, rest) = s.split_once('=').ok_or("write <address>=<owner>:<file of its data>")?;
    let (owner, path) = rest.split_once(':').ok_or("write <address>=<owner>:<file of its data>")?;
    let data = fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    Ok(ProgramAccount { address_hex: hex::encode(l1_address(address)?), owner_hex: hex::encode(l1_address(owner)?), data_hex: hex::encode(data) })
}

fn program_entry(s: &str) -> Result<ProgramEntry, String> {
    let (address, path) = s.split_once('=').ok_or("write <address>=<path of the .so>")?;
    let elf = fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    Ok(ProgramEntry { address_hex: hex::encode(l1_address(address)?), elf_hex: hex::encode(elf) })
}

#[derive(Debug, Parser)]
#[command(name = "solana-squared-node", about = "One node of a SolanaSquared network")]
pub struct NodeDaemonArgs {
    #[arg(long)]
    pub config: PathBuf,
    #[arg(long)]
    pub role: Option<RoleKind>,
    #[arg(long)]
    pub gpu: bool,
}

fn share(s: &str) -> Result<crate::claims::Share, String> {
    match s {
        "claim" => Ok(crate::claims::Share::Claim),
        "refund" => Ok(crate::claims::Share::Refund),
        _ => Err("claim or refund".into()),
    }
}

pub fn dispatch(open: crate::net::OpenPayments, rehearse: fn(crate::rehearse_config::RehearseCmd) -> Result<(), String>, front: fn(crate::front::FrontConfig) -> Result<(), String>, cli: Cli) -> Result<(), String> {
    // Whoever proves all day keeps cores to itself, and says so below. Any other command that computes would be pinned to one, and whatever it starts afterwards would be on that core with it: a
    // rehearsal that dealt its keys had a whole network there.
    if !matches!(cli.command, Commands::Node { .. } | Commands::Prove { .. } | Commands::ProveBench { .. }) {
        dsig_field::par::configure(None, false);
    }
    match cli.command {
        Commands::Program(action) => action.run(),
        Commands::SolanaProgram(action) => action.run(),
        Commands::FlowCeremony(action) => action.run(),
        Commands::SealWindow { network, payer, descriptor, columns, plaintext, recipient, amount, refund, rpc_url } => {
            use crate::l1::clean::EpochKeyDescriptor;
            use panzk_zkvm::solana_squared::slot_encrypt::SingleUseTicketColumn;
            #[derive(Deserialize)]
            struct ColumnWire {
                member: usize,
                slab_id: u32,
                ticket_j: u32,
                u_hex: String,
                path_hex: Vec<String>,
            }
            use solana_signer::Signer as _;
            let mut m = NetworkManifest::load(&network)?;
            if let Some(url) = rpc_url {
                m.l1_rpc_url = url;
            }
            let payer_kp = crate::config::load_solana_keypair(&payer)?;
            let client = SolanaRpcL1Client::from_manifest(&m, Some(&payer), None)?;
            let desc: EpochKeyDescriptor = serde_json::from_slice(
                &fs::read(&descriptor).map_err(|e| format!("read descriptor {}: {e}", descriptor.display()))?,
            )
            .map_err(|e| format!("parse descriptor: {e}"))?;
            let raw_cols: Vec<ColumnWire> = serde_json::from_slice(
                &fs::read(&columns).map_err(|e| format!("read columns {}: {e}", columns.display()))?,
            )
            .map_err(|e| format!("parse columns: {e}"))?;
            let cols: Vec<SingleUseTicketColumn> = raw_cols
                .into_iter()
                .map(|c| {
                    let u_bytes = hex::decode(c.u_hex.trim()).map_err(|e| format!("column u_hex: {e}"))?;
                    let path = c
                        .path_hex
                        .iter()
                        .map(|h| crate::config::decode_hex_exact::<32>("column path", h))
                        .collect::<Result<Vec<_>, _>>()?;
                    Ok::<_, String>(SingleUseTicketColumn {
                        member: c.member,
                        slab_id: c.slab_id,
                        ticket_j: c.ticket_j,
                        u_bytes,
                        path,
                    })
                })
                .collect::<Result<Vec<_>, _>>()?;
            let plain = fs::read(&plaintext).map_err(|e| format!("read plaintext {}: {e}", plaintext.display()))?;
            let to = match recipient {
                Some(h) => crate::config::decode_hex_exact::<32>("recipient", &h)?,
                None => payer_kp.pubkey().to_bytes(),
            };
            let back = refund
                .as_deref()
                .map(|h| crate::config::decode_hex_exact::<32>("refund", h))
                .transpose()?;
            let seed = fresh_secret()?;
            let (seq, window, payload) = client.seal_window_ticket_with_descriptor(&desc, &cols, to, amount, back, &plain, &seed, None)?;
            println!(
                "{}",
                serde_json::json!({
                    "seq": seq,
                    "window": window,
                    "epoch": desc.epoch(),
                    "payload_bytes": payload.len(),
                })
            );
            Ok(())
        }
        Commands::PolytopeSettle { at, escrow, quote, receipt, only, legacy } => {
            use crate::claims::{Act, LegacyPosition, Receipt};
            use crate::markets::{MarketAct, MarketQuote};
            crate::config::decode_hex_exact::<32>("escrow", &escrow)?;
            let desk = crate::bounty::Desk::new(&at)?;
            let legacy = legacy.map(|p| {
                serde_json::from_slice::<LegacyPosition>(&fs::read(p).map_err(|e| e.to_string())?).map_err(|e| e.to_string())
            }).transpose()?;
            let result = if quote {
                let q = MarketQuote::PolytopeSettle { escrow_hex: escrow, legacy, only };
                desk.ask("/markets/quote", Some(&serde_json::json!(q)))?
            } else {
                let receipts = receipt.iter().map(|s| {
                    let (pk, sig) = s.split_once(':').ok_or("expected PUBKEY_HEX:SIGNATURE_HEX")?;
                    crate::config::decode_hex_exact::<32>("signer", pk)?;
                    crate::config::decode_hex_exact::<64>("signature", sig)?;
                    Ok::<_, String>(Receipt { signer_pubkey_hex: pk.into(), signature_hex: sig.into() })
                }).collect::<Result<_, _>>()?;
                let act = MarketAct::Claims { of: Act::PolytopeSettle { escrow_hex: escrow, receipts, legacy, only } };
                desk.ask("/market", Some(&serde_json::json!(act)))?
            };
            println!("{result}");
            Ok(())
        }
        Commands::Keygen { out_dir, committee_size, fault_bound, provers, ticket_bits, base_port, l1_rpc_url, gpu, programs, program_accounts, program_id, trampoline_program_id, exit_verifier, sealer, wind_slots, no_pool, defer_flow, pool_lamports, market_lamports, faucet_lamports, slot_orders, lattice_tibe, no_lattice_tibe, producers, lottery_only, lease_slots, unbond_slots, slot_len, max_seqs, first_epoch, name, public_url, seats, credentials, credentials_faucet, tickets, relays, demo_cohort, bearer_feeds, eth_rpc_url, eth_beacon_url, base_rpc_url, robinhood_rpc_url, forced_fee, solana_anchors_url } => {
            // A Solana that is named goes on when the nodes stop, on this machine too.
            let execution = L1ExecutionKind::in_room(ROOM);
            let slot_len = slot_len.unwrap_or(if producers.is_empty() || lottery_only { SLOT_LEN } else { 1 });
            let [lease, unbond, wind] = if l1_rpc_url.is_some() { ON_A_CLUSTER } else { [own_lease(&producers, slot_len), UNBOND_SLOTS, WIND_SLOTS] };
            let relayer = demo_cohort
                .then(|| crate::cohort_feeds::demo_relayer_config(None, eth_rpc_url, eth_beacon_url, base_rpc_url, robinhood_rpc_url, solana_anchors_url))
                .flatten();
            // A vault beside a verifier is opened for two circuits and keeps them, so it is made where that of its batches is named. The other is of `escape_item.so` where none is named.
            // A network that names none has the vault that checks each proof itself.
            let (custody, execution) = custody_from_env(execution)?;
            // The windows that sealed entries are of are L1's: a Solana that is there says which one it is in. One that is not begins with this network.
            let l1_slot = match &l1_rpc_url {
                Some(url) => match crate::l1::HttpRpc::new(url.as_str()).slot() {
                    Ok(slot) => slot,
                    Err(e) if crate::l1::is_local(url) => {
                        eprintln!("no Solana answers at {url} ({e}): its slots are taken to begin with this network");
                        crate::l1::first_slot()
                    }
                    Err(e) => return Err(format!("the slot of the Solana at {url}, which the first epoch's keys of sealed entries begin with: {e}")),
                },
                None => crate::l1::first_slot(),
            };
            let execution = execution.with_programs(!programs.is_empty())?;
            let made = generate_with_flow(&KeygenOptions {
                custody,
                committee_size,
                fault_bound,
                provers,
                ticket_bits,
                base_port,
                l1_rpc_url,
                gpu,
                execution,
                programs,
                genesis_accounts: program_accounts,
                program_id: program_id.map(|k| k.to_bytes()),
                trampoline_program_id: trampoline_program_id.map(|k| k.to_bytes()),
                exit_verifier: exit_verifier.map(|k| k.to_bytes()),
                sealer: sealer.map(|k| k.to_bytes()),
                wind_slots: wind_slots.unwrap_or(wind),
                pool: !no_pool,
                pool_lamports,
                market_lamports,
                faucet_lamports,
                slot_orders,
                lattice_tibe,
                no_lattice_tibe,
                two_gear: !lottery_only,
                producers,
                seats,
                public_url,
                credentials: credentials || demo_cohort,
                credentials_faucet,
                lease_slots: lease_slots.unwrap_or(lease),
                unbond_slots: unbond_slots.unwrap_or(unbond),
                slot_len,
                max_seqs,
                first_epoch,
                name: name.unwrap_or_else(|| NAME.into()),
                tickets,
                relays,
                demo_cohort,
                bearer_feeds,
                relayer,
                forced_fee,
                l1_slot,
                ..KeygenOptions::new(out_dir)
            }, false, defer_flow)?;
            println!("vault     {}", made.manifest.vault_address_hex);
            if let Some(note) = crate::vault_program::note(&made.manifest) {
                eprintln!("warning: {note}.");
            }
            if let Err(e) = crate::vault_program::circuits_named(&made.manifest) {
                eprintln!("warning: {e}.");
            }
            println!("network   {}", made.network.display());
            println!("cluster   {}", made.cluster.display());
            println!("keys      {} (mode 0600: back them up, and give each host only its own)", made.keys_dir.display());
            Ok(())
        }
        Commands::Node { config, role, gpu } => {
            let mut role_cfg = RoleConfig::load(&config)?;
            role_cfg.role = role.unwrap_or(role_cfg.role);
            role_cfg.gpu |= gpu;
            let manifest = NetworkManifest::load(&role_cfg.network_manifest)?;
            // The first process of a machine to compute keeps the cores it is pinned to until it ends. That is for whoever proves all day, and not for whichever
            // member or reader happened to verify a batch first.
            dsig_field::par::configure(role_cfg.threads, role_cfg.role == RoleKind::Prover);
            if role_cfg.role != RoleKind::Prover {
                few_heaps();
            }
            runtime()?.block_on(crate::net::run_with_payments(open, role_cfg, manifest))
        }
        Commands::Doctor { manifest } => crate::ops::doctor::run(&manifest),
        Commands::Prove { sequencers, vault, key_file, gpu, threads, idle_s } => {
            dsig_field::par::configure(threads, true);
            if !key_file.exists() {
                write_secret_0600(&key_file, &fresh_secret()?)?;
            }
            let vault = match vault {
                Some(v) => {
                    let b58 = || bs58::decode(&v).into_vec().ok().and_then(|v| v.try_into().ok());
                    crate::config::decode_hex_exact("vault", &v).ok().or_else(b58).ok_or("--vault is no address")?
                }
                None => {
                    let v = NetworkManifest::load(&sequencers[0])?.vault_address()?;
                    println!("vault  {}, as {} has it", Pubkey::new_from_array(v), sequencers[0]);
                    v
                }
            };
            let all = sequencers.iter().map(|s| crate::prove::Outside::new(s, vault, &key_file)).collect::<Result<Vec<_>, _>>()?;
            println!("prover {}", all[0].address());
            crate::prove::run(&all, gpu, idle_s.map(Duration::from_secs))
        }
        Commands::ProveBench { room, profile, gpu, threads, runs } => {
            dsig_field::par::configure(threads, true);
            crate::prove::bench(&room, crate::config::profile_named(&profile)?, gpu, runs)
        }
        Commands::OnionKey { key_file } => {
            if !key_file.exists() {
                write_secret_0600(&key_file, &fresh_secret()?)?;
            }
            println!("{}", crate::onion::public_hex(&crate::onion::load_key(&key_file)?.public));
            Ok(())
        }
        Commands::OnionRelay { key_file, bind_addr, next, ingress_key } => {
            let key = crate::onion::load_key(&key_file)?;
            let public = crate::onion::public_hex(&key.public);
            let listener = std::net::TcpListener::bind(&bind_addr).map_err(|e| format!("{bind_addr}: {e}"))?;
            if let Some(station) = std::env::var_os("SSQ_COMPACT_RELAY") {
                return crate::onion::compact::run(std::path::Path::new(&station), key, listener, &next);
            }
            let relay = crate::onion::spawn_relay(key, listener, next, &ingress_key)?;
            eprintln!("the {} relay on {}, key {public}", if ingress_key.is_empty() { "first" } else { "second" }, relay.local_addr());
            loop {
                std::thread::park();
            }
        }
        Commands::OnionGateway { network, route, bind_addr, verified_slots } => {
            let client = match (route, network) {
                (Some(r), _) => crate::onion::OnionClient::new(crate::onion::OnionRoute::load(&r)?)?,
                (None, Some(n)) => crate::onion::OnionClient::with_verified_slots(&NetworkManifest::load(&n)?, verified_slots.as_deref())?,
                (None, None) => return Err("--network or --route".into()),
            };
            runtime()?.block_on(async {
                let listener = tokio::net::TcpListener::bind(&bind_addr).await.map_err(|e| format!("{bind_addr}: {e}"))?;
                eprintln!("serving http://{bind_addr} through the relays");
                crate::onion::run_gateway(listener, client).await
            })
        }
        Commands::Front { config } => {
            let text = fs::read_to_string(&config).map_err(|e| format!("{}: {e}", config.display()))?;
            front(toml::from_str(&text).map_err(|e| format!("{}: {e}", config.display()))?)
        }
        Commands::Faucet { network, key_file, ledger, bind_addr, here, above, daily, purse_key } => {
            runtime()?.block_on(crate::faucet::run(crate::faucet::FaucetOptions { network, key_file, ledger, bind_addr, here, above, daily, purse: purse_key }))
        }
        Commands::Explorer { network, data, bind_addr } => crate::explorer::run(crate::explorer::ExplorerOptions { network, data, bind_addr }),
        Commands::Follow(o) => crate::follow::run(&o),
        Commands::Layers { network, key_file, bind_addr } => runtime()?.block_on(crate::layers::run(crate::layers::LayersOptions { network, key_file, bind_addr })),
        Commands::L1Server { bind_addr, program, manifest, bootstrap_keys_dir } => {
            l1_server(&bind_addr, program.as_deref(), manifest.as_deref(), bootstrap_keys_dir.as_deref())
        }
        Commands::Localnet { action } => match action {
            up @ LocalnetAction::Up { .. } => {
                let LocalnetAction::Up { no_agent, on_cluster, demo, .. } = &up else { unreachable!() };
                let (no_agent, on_cluster, demo) = (*no_agent, *on_cluster, *demo);
                let options = up.options().ok_or("no network to start")?;
                let net = localnet_up(&options)?;
                for p in &net.processes {
                    println!("{:<14} {}", p.name, p.url);
                }
                println!("stop it with: solana-squared localnet down --dir {}", net.dir.display());
                // A local cohort also needs the funded positions. It does
                // not request the rest of --demo (enrollment and orders).
                if options.demo_cohort && !demo && !on_cluster && net.manifest.genesis_markets.is_some() {
                    match crate::demo_seed::seed_local_markets(&net.dir) {
                        Ok(report) => println!("demo-markets   {}", serde_json::to_string(&report).unwrap_or_default()),
                        Err(e) => eprintln!("demo-markets: {e}"),
                    }
                }
                if demo && !on_cluster && !net.manifest.execution.custody_room() {
                    let mut seed_args = crate::demo_seed::SeedDemoArgs::for_localnet(&net.dir);
                    seed_args.no_agent = no_agent;
                    match crate::demo_seed::seed_demo(&seed_args) {
                        Ok(report) => println!("demo-seed      {}", serde_json::to_string(&report).unwrap_or_default()),
                        Err(e) => eprintln!("demo-seed: {e}"),
                    }
                }
                Ok(())
            }
            LocalnetAction::Status { dir } => {
                let all = localnet_status(&dir)?;
                for s in &all {
                    let pid = s.pid.map_or_else(|| "-".into(), |p| p.to_string());
                    let state = match (s.alive, s.healthy, &s.why) {
                        (false, ..) => "stopped",
                        (true, true, _) => "healthy",
                        (true, false, None) => "no answer",
                        (true, false, Some(_)) => "not ready",
                    };
                    println!("{:<14} pid {pid:<8} {state:<10} {}", s.name, s.url);
                    if let Some(why) = &s.why {
                        println!("{:<14} {why}", "");
                    }
                    if let Some(t) = &s.telemetry {
                        println!("{:<14} {t}", "");
                    }
                }
                match all.iter().filter(|s| !s.healthy).count() {
                    0 => Ok(()),
                    n => {
                        let why: Vec<String> = all.iter().filter_map(|s| Some(format!("; {}: {}", s.name, s.why.as_ref()?))).collect();
                        Err(format!("{n} of {} processes are not healthy{}", all.len(), why.concat()))
                    }
                }
            }
            LocalnetAction::Down { dir } => {
                for line in localnet_down(&dir)? {
                    println!("{line}");
                }
                Ok(())
            }
        },
        Commands::Bootstrap { dir, funder_key, dry_run, sealer_key, keep_sealed, payer_lamports, faucet_lamports, producer_hours } => match funder_key {
            Some(k) if !dry_run => crate::bootstrap::bootstrap_for(&dir, &k, sealer_key.as_deref(), keep_sealed, payer_lamports, faucet_lamports, producer_hours),
            k => crate::bootstrap::dry_run_for(&dir, k.as_deref(), sealer_key.as_deref(), payer_lamports, faucet_lamports, producer_hours),
        },
        Commands::SeedDemo(args) => crate::demo_seed::run(&args),
        Commands::CohortSeed(args) => {
            println!("{}", crate::demo_seed::cohort::seed(&args.dir, args.timeout_secs)?);
            Ok(())
        }
        Commands::Journey { dir, manifest, payer_key, patience_s, no_private_orders } => {
            crate::journey::journey(&manifest.unwrap_or_else(|| dir.join("network.toml")), &dir, &payer_key, Duration::from_secs(patience_s), !no_private_orders)
        }
        Commands::Place { hosts, manifest, out, binary, producers, provers, no_relays, json } => {
            use crate::placement::{Hosts, Parts, place, survey};
            let hosts = Hosts::load(&hosts)?;
            let survey = match manifest.zip(out) {
                None => survey(&Parts { stakes: producers, provers, relays: !no_relays }, &hosts).map_err(|w| w.join("\n"))?,
                Some((manifest, out)) => {
                    let mut m = ClusterManifest::load(&manifest)?;
                    let network = NetworkManifest::load(&m.network_manifest)?;
                    let of = place(&mut m, &network, &hosts)?;
                    m.binary_path = binary.unwrap_or(m.binary_path);
                    m.save(&out)?;
                    of
                }
            };
            if json { println!("{}", survey.json()) } else { print!("{}", survey.text()) }
            Ok(())
        }
        Commands::DeploySystemd { manifest, out_dir } => {
            for p in crate::deploy::emit_systemd_deployment(&ClusterManifest::load(manifest)?, &out_dir)? {
                println!("{}", p.display());
            }
            Ok(())
        }
        Commands::Artifacts { out_dir, room } => {
            let written = crate::deploy::write_artifacts(&room, &out_dir)?;
            println!("{} files. On the other machine: SSQ_L1_DIR=<this directory there>/rooms", written.len());
            Ok(())
        }
        Commands::Rehearse { what } => rehearse(what),
        Commands::Message { what } => crate::message_cli::run(what),
        Commands::Agent { what } => crate::agent::run(what),
        Commands::Credentials { what } => crate::credentials::run(what),
        Commands::Seat { what } => crate::seats::run(what),
        Commands::Ops(ops) => crate::ops::run(ops),
        Commands::Agile { what } => crate::agile::run(what),
        Commands::PraodHunt(a) => crate::treasury::praod::hunt(a),
        Commands::Treasury { what } => crate::treasury::run(what),
        Commands::Bounty { what } => crate::bounty::run(what),
        Commands::HuntBounties(a) => crate::bounty_hunter_service::run(a),
        Commands::Ledger { what } => crate::ledger::ledger(what),
    }
}

/// Choose whether a new network uses a custody vault beside its verifier (`custody == true`) and its
/// [`KeygenRoom`] from `SOLANA_SQUARED_BATCH_CIRCUIT` and `SOLANA_SQUARED_ESCAPE_CIRCUIT`.
/// Shared by `keygen` and `localnet up`.
pub(crate) fn custody_from_env(execution: KeygenRoom) -> Result<(bool, KeygenRoom), String> {
    custody_from_pins(
        std::env::var("SOLANA_SQUARED_BATCH_CIRCUIT").ok().filter(|s| !s.is_empty()).as_deref(),
        std::env::var("SOLANA_SQUARED_ESCAPE_CIRCUIT").ok().filter(|s| !s.is_empty()).as_deref(),
        execution,
    )
}

pub(crate) fn custody_from_pins(
    batch_circuit: Option<&str>,
    escape_circuit: Option<&str>,
    execution: KeygenRoom,
) -> Result<(bool, KeygenRoom), String> {
    match (batch_circuit, escape_circuit) {
        (Some(pin), _) => Ok((true, L1ExecutionKind::in_room(format!("custody:{pin}")))),
        (None, None) => Ok((false, execution)),
        (None, Some(_)) => Err("SOLANA_SQUARED_ESCAPE_CIRCUIT names the way out of a vault that takes a verifier's receipts: set SOLANA_SQUARED_BATCH_CIRCUIT too, or neither for a vault that checks proofs itself".into()),
    }
}

/// Have the system's allocator make one heap beside the main one, for all threads. By itself it makes one for each, up to eight a core, and each keeps what it had once: `dsig_field::huge_alloc` tells it to, for
/// the provers. A sequencer with 35 threads held 0.6 GB in 71 of them after 110 batches, and more with every one. To be called before there is another thread.
fn few_heaps() {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    // SAFETY: it takes the allocator's own lock.
    unsafe {
        libc::mallopt(libc::M_ARENA_MAX, 2);
    }
}

pub(crate) fn runtime() -> Result<tokio::runtime::Runtime, String> {
    tokio::runtime::Builder::new_multi_thread().enable_all().build().map_err(|e| format!("tokio: {e}"))
}

// --- keygen ---

/// Beside the manifest of a vault that checks proofs: the words of its key, and of the rows of circuits the key runs over, for [`crate::bootstrap`] to seal.
pub(crate) const KEY_FILES: [&str; 2] = ["l1-key.words", "l1-circuits.words"];
/// The same of the key of roots.
pub(crate) const ROOT_FILES: [&str; 2] = ["l1-root-key.words", "l1-root-circuits.words"];
/// The same of the key of closings that L1 checks themselves.
pub(crate) const CLOSING_FILES: [&str; 2] = ["l1-closing-key.words", "l1-closing-circuits.words"];
/// Those of a vault's keys, in the order of [`L1ExecutionKind::keys`].
pub(crate) const ALL_KEY_FILES: [[&str; 2]; 3] = [KEY_FILES, ROOT_FILES, CLOSING_FILES];

/// Only locally derived keys need writing beside network.toml for bootstrap.
struct DerivedKeys {
    batch: [Vec<u64>; 2],
    root: Option<[Vec<u64>; 2]>,
    closing: Option<[Vec<u64>; 2]>,
}

impl DerivedKeys {
    fn write(&self, dir: &Path) -> Result<(), String> {
        let write = |files: [&str; 2], words: &[Vec<u64>; 2]| -> Result<(), String> {
            for (name, w) in files.iter().zip(words) {
                fs::write(dir.join(name), w.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>()).map_err(|e| format!("{name}: {e}"))?;
            }
            Ok(())
        };
        write(KEY_FILES, &self.batch)?;
        if let Some(root) = &self.root {
            write(ROOT_FILES, root)?;
        }
        if let Some(closing) = &self.closing {
            write(CLOSING_FILES, closing)?;
        }
        Ok(())
    }
}

/// A room key depends on its profile and programs, independently of the new vault.
/// Pin the complete set once, before naming the ledger or choosing its genesis accounts.
fn pin_execution(request: &KeygenRoom) -> Result<(L1ExecutionKind, Option<DerivedKeys>), String> {
    let (pins, keys) = match request {
        KeygenRoom::Pinned(pins) => (pins.clone(), None),
        KeygenRoom::Derive(room) => {
            let (pins, keys) = derive_execution(room)?;
            (pins, Some(keys))
        }
    };
    pins.validate_pins()?;
    Ok((pins, keys))
}

fn derive_execution(room: &str) -> Result<(L1ExecutionKind, DerivedKeys), String> {
    // Receipt circuits have no room verifier from which to derive a sealed key.
    if matches!(room, "custody" | "custody-span") {
        return Err(format!("{room} needs a pinned batch circuit"));
    }
    let profile = crate::config::profile_named(PROFILE)?;
    let batch = crate::core::room_key(profile, room)?;
    let room = format!("{room}:{}", hex::encode(sealed_key_digest(&batch[0])));
    let roots = if crate::core::has_roots(profile) {
        let words = crate::core::root_key()?;
        let root = hex::encode(sealed_key_digest(&words[0]));
        let tree = hex::encode(crate::book::address_of(&crate::core::tree_keys()?.digest()));
        let closed = crate::core::closing_key()?;
        let closing = hex::encode(sealed_key_digest(&closed[0]));
        Some(([words, closed], [root, tree, closing]))
    } else {
        None
    };
    let (words, pins) = roots.unzip();
    let [root, tree, closing] = pins.map_or([None, None, None], |p| p.map(Some));
    let [root_words, closing_words] = words.map_or([None, None], |w| w.map(Some));
    Ok((L1ExecutionKind::L1ZkProof { room, root, tree, closing }, DerivedKeys { batch, root: root_words, closing: closing_words }))
}

/// The lease of a vault that checks proofs, on a Solana of one's own: it is the vault's window as well, and what waits for that long has to be proved and folded within it. Ten minutes where a slot takes 200 ms.
const PROVING_LEASE_SLOTS: u64 = 3_000;
/// Slots of the ledger from one block to the next, in the mean, where producers draw for them.
const MEAN_GAP: u64 = 40;
/// The lease of such a network on a Solana of one's own, in mean gaps. No block takes in what came to L1's queue after its first action, and the vault takes no block that leaves an entry behind which is
/// older than this: with a lease of 100 slots one gap in twelve was longer, and one deposit in it stopped the vault for good.
const GAPS_OF_A_LEASE: u64 = 75;
const UNBOND_SLOTS: u64 = 50;

/// The most of Solana's slots that a stake may stay bound after it is asked back: an account says behind whom a stake stood for four epochs, so the vault opens with less than one alone.
pub fn most_unbond(slot_len: u64) -> u64 {
    dsig_solana_wire::samasika::EPOCH_SLOTS.saturating_mul(slot_len) - 1
}
/// Slots of L1 in one of the ledger's: a second where L1's take 200 ms, 1.2 s at the 0.24 s of Devnet and 2 s at 0.4 s. Lean `designDelay` is four of the ledger's.
const SLOT_LEN: u64 = 5;
const MAX_SEQS: u64 = 256;
/// Tickets that are used once, in a network that somebody makes by command. A member's keys of them are 13 MB.
const TICKETS: u32 = 4_096;
const NAME: &str = "Solana² localnet";
const WIND_SLOTS: u64 = 216_000;
/// The same three on a cluster, where nobody can turn the clock: the public Devnet network's.
const ON_A_CLUSTER: [u64; 3] = [216_000, 216_000, 6_480_000];
/// The shortest lease on a cluster. It is the vault's window as well, and no batch settles that leaves an older entry of L1's queue behind. The sequencer makes a batch for an
/// entry when half of it is over ([`crate::purse`]), and the other half, 18 minutes at the 0.24 s of a Devnet slot, is for the batches before that one, its own proof and its
/// settlement, of which each takes minutes.
const LEAST_LEASE_ON_A_CLUSTER: u64 = 9_000;
/// The operator's bond: 1,000,000 `$DREGG` of six decimals. At the sequencer's default prices it covers promises of 810 SOL at once,
/// where the faucet pays 5.
const MIN_BOND: u64 = 1_000_000_000_000;
/// The web desk's pool, shielded account and token, so that a wallet meets the same ledger on either.
const POOL: [u8; 32] = [0xb0; 32];
const NOTES: [u8; 32] = [0xc5; 32];
/// The pool whose orders a batch's proof takes in, and what part of the first pool's reserves it begins with.
const PROVED_POOL: [u8; 32] = [0xb1; 32];
const PROVED_PART: u64 = 4;
const USD: u64 = 7_777;
const POOL_LAMPORTS: u64 = 400_000_000_000;
const POOL_TOKENS: u64 = 90_000_000_000;
/// A tenth of a SOL: a smaller pool moves its price by whole percents at the least trade.
const LEAST_POOL: u64 = 100_000_000;
/// Slots of a nullifier epoch where L1 ends the epochs.
const PROVED_EPOCH: u64 = 2_048;
/// The faucet pays 5 SOL at once, two thousand times.
const FAUCET_LAMPORTS: u64 = 10_000_000_000_000;
const FAUCET_TOKENS: u64 = 1 << 50;

/// What `solana-squared keygen` makes.
#[derive(Clone, Debug)]
pub struct KeygenOptions {
    pub out_dir: PathBuf,
    pub name: String,
    pub committee_size: u32,
    pub fault_bound: u32,
    /// Where there are many producers: the seats that have the keys of slot encryption, shared out by stake. Each has 5.4 MB of keys.
    pub seats: u32,
    pub provers: u32,
    pub ticket_bits: u8,
    /// L1 is served here when `l1_rpc_url` names no other, and the nodes on the ports after it ([`Ports`]).
    pub base_port: u16,
    pub l1_rpc_url: Option<String>,
    pub gpu: bool,
    pub execution: KeygenRoom,
    /// Where proofs settle the batches: whether the vault is the one beside a verifier, which takes that program's receipts for the circuit that the network names
    /// (`$SOLANA_SQUARED_BATCH_CIRCUIT`) and pays a frozen vault's items on those of `escape_item.so`, or of the same program where `$SOLANA_SQUARED_ESCAPE_CIRCUIT` names one of its circuits, with stake and calls out in programs of their own. Without it the vault checks each proof itself.
    pub custody: bool,
    /// Optional explicit batch circuit id (32 bytes) for a custody vault, taking precedence over `$SOLANA_SQUARED_BATCH_CIRCUIT`.
    pub batch_circuit: Option<[u8; 32]>,
    /// Optional explicit frozen-escape circuit id (32 bytes) for a custody vault, taking precedence over `$SOLANA_SQUARED_ESCAPE_CIRCUIT`.
    pub escape_circuit: Option<[u8; 32]>,
    /// Sequence numbers and rounds of each that the members commit to keys for, an epoch. A member makes them all when it starts.
    pub max_seqs: u64,
    /// The same of the first epoch, if it is another number.
    pub first_epoch: Option<u64>,
    pub max_rounds: u8,
    /// The Solana programs that the ledger runs.
    pub programs: Vec<ProgramEntry>,
    /// Accounts of theirs that it begins with.
    pub genesis_accounts: Vec<ProgramAccount>,
    /// Where the vault program is on L1. `None`: a key is made for it.
    pub program_id: Option<[u8; 32]>,
    /// Where stateless `trampoline.so` (`SSQTRAMP`) is on L1. `None`: a key is made for it.
    pub trampoline_program_id: Option<[u8; 32]>,
    /// Where the slab verifier program is on L1, by which a shielded note leaves a frozen vault. `None`: a key is made for it.
    pub exit_verifier: Option<[u8; 32]>,
    /// Who seals what several networks go by. Without one it is the network's payer.
    pub sealer: Option<[u8; 32]>,
    /// Slots past the lease without a settled batch after which anybody may freeze the vault, for good.
    pub wind_slots: u64,
    /// Slots the operator has for the next batch, and a bond waits.
    pub lease_slots: u64,
    pub unbond_slots: u64,
    /// Slots of L1 in one of the ledger's.
    pub slot_len: u64,
    /// Whether the network begins with a public pool, a shielded account and a faucet. One whose batches L1 runs itself has none either way.
    pub pool: bool,
    /// Lamports of the pool and of the faucet as it begins.
    pub pool_lamports: u64,
    /// What the concentrated pool and the book begin with together, if not with their usual size.
    pub market_lamports: Option<u64>,
    pub faucet_lamports: u64,
    /// The mints of L1 that are registered from the beginning.
    pub bridged_mints: Vec<crate::config::BridgedMint>,
    /// The shielded account and the pool are of the first of those and lamports. They begin without any of it: tokens of L1 come from L1.
    pub pool_of_bridged: bool,
    /// Whether the members register keys of slot encryption, by which orders are sealed with no ticket reserved. A vault whose batches L1 runs
    /// itself takes no sealed order, and a committee where one honest member could open them has none. Many producers need them: nobody could give a
    /// ticket there.
    pub slot_orders: bool,
    /// Use compact erasure-free adaptive lattice threshold IBE (`tibe_master_pk`, 0 `.reg` files, unbounded batches) instead of `.reg` slot directories.
    /// Enabled automatically on proof-settled (`L1ZkProof`) multi-member networks unless `no_lattice_tibe` is set.
    pub lattice_tibe: bool,
    /// Explicitly disable lattice TIBE (`--no-lattice-tibe`) to keep legacy `.reg` slot-key directories.
    pub no_lattice_tibe: bool,
    /// Optional explicit lattice TIBE parameter profile override (defaults to `TibeProfile::for_committee(n_seats, f)`).
    pub tibe_profile: Option<panzk_zkvm::solana_squared::lattice_tibe::TibeProfile>,
    /// Enable the on-demand clock for a new producer network.
    pub two_gear: bool,
    /// The stakes of many producers, in least bonds. Empty: the operator makes them all.
    pub producers: Vec<u64>,
    /// Where wallets outside reach the network.
    pub public_url: Option<String>,
    /// Whether [`crate::layers`] listens beside it, at [`Ports::layers`].
    pub layers: bool,
    /// Whether [`crate::explorer`] listens beside it, at [`Ports::explorer`].
    pub explorer: bool,
    /// Whether the ledger has doors that take a credential, with an issuer for tests at the first node that makes batches, and whether one is before the shielded pool.
    pub credentials: bool,
    /// Optional explicit URL for `[credentials] faucet` in `sequencer.toml` (defaults to the local faucet port).
    pub credentials_faucet: Option<String>,
    /// Lamports of the agent that the network begins with ([`crate::agent::GenesisAgentConfig::proved`]); zero for a network without one.
    pub agent_lamports: u64,
    /// Levels of the trees of agents' beacon ([`crate::beacon::DEPTH`], or [`crate::beacon::SHORT`] in tests).
    pub beacon_depth: u64,
    /// Tickets that are used once ([`crate::tickets`]), a power of two; zero for a network without them. Every member makes its keys of all of them when it starts.
    pub tickets: u32,
    /// What every key is drawn from, for a simulation that has to come out the same again: whoever knows it has all of them. `None`, as it is anywhere else: the system's randomness.
    pub drawn: Option<[u8; 32]>,
    /// Seat-vouched `dregg-onion` relays: `None` defaults to `2` when `n >= 3`, `Some(0)` disables relays, `Some(2)` requires `n >= 3`.
    pub relays: Option<u8>,
    /// What a global handle's lease costs, for how long and to whom; `None` is [`DIRECTORY_LEASE_LAMPORTS`] for [`DIRECTORY_LEASE_SLOTS`] to `keys/directory-treasury.key`.
    pub directory_lease: Option<crate::names::v2::Lease>,
    /// Rich deployable demo cohort seeding: live zero-signer canonical markets across Ethereum 1, Solana, Base 8453,
    /// and Robinhood Chain 4663 wired to checkpoints, credentials faucet, and generous gift reserves.
    pub demo_cohort: bool,
    /// Endow the ranges dealer by an L1 deposit on a disposable proof demo.
    pub demo_dealer: bool,
    pub bearer_feeds: Option<PathBuf>,
    /// Other chains that a network with markets follows, beside those of a demo cohort.
    pub chains: crate::chains::ChainsConfig,
    /// Optional `[relayer]` configuration attached to the light-client node when chain markets are enabled.
    pub relayer: Option<crate::chain_relayer::RelayerConfig>,
    /// Optional lamports a forced L1 inbox entry (`kind >= 1`) pays into its record (`0..=2^32`).
    pub forced_fee: u64,
    /// L1's slot now. The members' keys of the windows that sealed entries are sealed to begin with its window. An L1 in memory, that begins with the network, has a first slot of its own.
    pub l1_slot: u64,
    /// Enable `(t, N)` zero-depth-leak clamped price-only dark clearing on the flow pool.
    pub zero_leak_clearing: bool,
    /// Single-use dealer-split preprocessing slots stocked per threshold roster when `zero_leak_clearing == true`.
    pub zero_leak_slots: u32,
}

impl KeygenOptions {
    /// A proof-settled network with four members of whom one may be corrupt, and two provers.
    pub fn new(out_dir: impl Into<PathBuf>) -> Self {
        KeygenOptions {
            out_dir: out_dir.into(),
            name: NAME.into(),
            committee_size: 4,
            fault_bound: 1,
            seats: 16,
            provers: 2,
            ticket_bits: 5,
            base_port: 18_900,
            l1_rpc_url: None,
            gpu: false,
            execution: L1ExecutionKind::in_room(ROOM),
            custody: false,
            genesis_accounts: vec![],
            batch_circuit: None,
            escape_circuit: None,
            max_seqs: MAX_SEQS,
            first_epoch: None,
            max_rounds: 4,
            programs: vec![],
            program_id: None,
            trampoline_program_id: None,
            exit_verifier: None,
            sealer: None,
            wind_slots: WIND_SLOTS,
            lease_slots: PROVING_LEASE_SLOTS,
            unbond_slots: UNBOND_SLOTS,
            slot_len: SLOT_LEN,
            pool: true,
            pool_lamports: POOL_LAMPORTS,
            market_lamports: None,
            faucet_lamports: FAUCET_LAMPORTS,
            bridged_mints: vec![],
            pool_of_bridged: false,
            slot_orders: false,
            lattice_tibe: false,
            no_lattice_tibe: false,
            tibe_profile: None,
            two_gear: false,
            producers: vec![],
            public_url: None,
            layers: false,
            explorer: false,
            credentials: false,
            credentials_faucet: None,
            agent_lamports: 0,
            beacon_depth: crate::beacon::SHORT,
            tickets: 256,
            relays: None,
            drawn: None,
            directory_lease: None,
            demo_cohort: false,
            demo_dealer: false,
            bearer_feeds: None,
            chains: Default::default(),
            relayer: None,
            forced_fee: 0,
            l1_slot: crate::l1::first_slot(),
            zero_leak_clearing: false,
            zero_leak_slots: 4,
        }
    }

    /// Whether this keygen configuration enables compact lattice TIBE (`tibe_master_pk`, 0 `.reg` files).
    /// Proof-settled multi-member networks default to `true` unless `no_lattice_tibe` (`--no-lattice-tibe`) is set.
    pub fn effective_lattice_tibe(&self) -> bool {
        !self.no_lattice_tibe
    }
}

/// Have the ledger of `m` begin with these accounts of its programs too.
pub fn begin_with(m: &mut NetworkManifest, accounts: Vec<ProgramAccount>) -> Result<(), String> {
    if accounts.is_empty() {
        return Ok(());
    }
    if m.programs.is_empty() {
        return Err("accounts of programs, in a ledger that runs none".into());
    }
    m.genesis_accounts.extend(accounts);
    let mut ledger = m.genesis_ledger()?;
    for (k, h) in crate::config::held(&m.genesis_accounts)? {
        let new = Account::Svm { lamports: 0, token: None, data: wide(&h.digest()) };
        match ledger.get(&key_of(&k)) {
            None => ledger.begin_with(key_of(&k), new).map_err(|e| format!("{}: {e:?}", hex::encode(k)))?,
            Some(there) if *there == new => {}
            Some(_) => return Err(format!("the ledger begins with another account at {}", hex::encode(k))),
        }
    }
    m.genesis_ledger_hex = hex::encode(ledger.to_snapshot_bytes());
    Ok(())
}

/// The lease on a Solana of one's own.
pub fn own_lease(producers: &[u64], slot_len: u64) -> u64 {
    let least = PROVING_LEASE_SLOTS;
    if producers.is_empty() { least } else { least.max(GAPS_OF_A_LEASE * MEAN_GAP * slot_len) }
}

/// The most producers whose ports leave one for the explorer.
const WITH_EXPLORER: usize = 5;

/// Where a cluster on one machine listens.
#[derive(Clone, Copy, Debug)]
pub struct Ports(u16);

impl Ports {
    fn new(base: u16, committee: u32, provers: u32) -> Result<Self, String> {
        // The members' ports begin after ten, the provers' after the most members there may be, and the faucet's and the relays' follow them.
        let last = u32::from(base) + 10 + MAX_MEMBERS as u32 + provers + 3;
        if base == 0 || committee > MAX_MEMBERS as u32 || last > u32::from(u16::MAX) {
            return Err(format!("no ports for {committee} members and {provers} provers from {base} on"));
        }
        Ok(Ports(base))
    }

    pub fn l1(&self) -> u16 {
        self.0
    }

    /// Of a network with no more than [`WITH_EXPLORER`] producers.
    pub fn explorer(&self) -> u16 {
        self.0 + 8
    }

    /// Of a network with one producer.
    pub fn layers(&self) -> u16 {
        self.0 + 9
    }

    /// The faucet that pays claims with a credential, beside so many provers.
    pub fn faucet(&self, provers: u32) -> u16 {
        self.of(RoleKind::Prover, provers)
    }

    /// The two relays, and where the light client takes what they bring.
    pub fn relays(&self, provers: u32) -> [u16; 3] {
        [1, 2, 3].map(|i| self.faucet(provers) + i)
    }

    pub fn of(&self, role: RoleKind, index: u32) -> u16 {
        self.0
            + match role {
                RoleKind::Sequencer if index == 0 => 1,
                RoleKind::Sequencer => 3 + index as u16,
                RoleKind::LightClient => 2,
                RoleKind::Watchtower => 3,
                RoleKind::Committee => 10 + index as u16,
                RoleKind::Prover => 10 + MAX_MEMBERS as u16 + index as u16,
            }
    }
}

/// The files of a new cluster.
#[derive(Clone, Debug)]
pub struct GeneratedCluster {
    pub manifest: NetworkManifest,
    pub keys_dir: PathBuf,
    pub network: PathBuf,
    /// The one sequencer's, or the first producer's, whose key is the operator's.
    pub sequencer: PathBuf,
    /// Every producer's, where there are many.
    pub producers: Vec<PathBuf>,
    pub committee: Vec<PathBuf>,
    pub provers: Vec<PathBuf>,
    pub watchtower: PathBuf,
    pub light_client: PathBuf,
    /// For `solana-squared deploy-systemd`, with every node on this machine until its hosts are filled in.
    pub cluster: PathBuf,
}

/// A name of a role's node: `committee-2`, `sequencer`.
fn node_name(role: RoleKind, index: u32) -> String {
    match role {
        RoleKind::Committee | RoleKind::Prover => format!("{}-{index}", role.as_str()),
        RoleKind::Sequencer if index > 0 => format!("producer-{index}"),
        _ => role.as_str().into(),
    }
}

/// The nodes of a cluster, in the order they are started in.
fn nodes(committee: u32, provers: u32, producers: u32) -> Vec<(RoleKind, u32)> {
    let members = (0..committee).map(|i| (RoleKind::Committee, i));
    let rest = [(RoleKind::Watchtower, 0), (RoleKind::LightClient, 0)];
    members.chain((0..producers.max(1)).map(|i| (RoleKind::Sequencer, i))).chain(rest).chain((0..provers).map(|j| (RoleKind::Prover, j))).collect()
}

pub fn fresh_secret() -> Result<[u8; 32], String> {
    panzk_zkvm::fresh_zk_seed(b"solana-squared/keygen/v1", [0; 32]).map_err(|e| format!("the system's randomness: {e}"))
}

/// The accounts of the public pool, the shielded account that trades with it, and the faucet. Their lamports are L1 deposits, so the
/// ledger begins without any.
fn genesis_pool(pool: &GenesisPoolConfig, markets: Option<&MarketsConfig>, faucet: [u8; 32], instance: Root) -> Result<Vec<(Root, Account)>, String> {
    let terms = Terms { fee: Rate { parts: pool.pool_fee_parts, cap: LIMIT }, transfer: Rate { parts: 0, cap: 0 } };
    let start = Pool { lamports: pool.pool_lamports, tokens: pool.pool_tokens, fees: 0, withheld: 0 };
    let key = ShieldedKey {
        asset: pool.usd_asset,
        pool: solana_key(&POOL),
        slack: pool.shielded_slack,
        floor: pool.shielded_floor,
        epoch_slots: pool.epoch_slots,
        out: Some(pool.way_out()?),
    };
    let notes = Shielded::new(key, instance, key_of(&NOTES), 0);
    let account = |desc: &VkDesc, commitment: Root, tokens: u64| {
        let port = vec![(NATIVE, 0), (pool.usd_asset, i128::from(tokens))];
        Account::Vk(VkAccount { vk: wide(&vk_of(desc)), floor: None, commitment: wide(&commitment), port, nonce: 0 })
    };
    let mut accounts = vec![
        (key_of(&faucet), account(&VkDesc::Signer(faucet), [1, 0, 0, 0], pool.faucet_tokens)),
        (key_of(&POOL), account(&VkDesc::FissionedPool(PoolKey { terms, asset: pool.usd_asset }), start.commitment(), start.tokens)),
        (key_of(&NOTES), account(&VkDesc::Shielded(key), notes.commitment(), 0)),
    ];
    if let Some(m) = PoolEnv::proved_of(pool)? {
        let account = VkAccount { vk: wide(&m.vk()), floor: None, commitment: wide(&m.begins.commitment()), port: vec![(NATIVE, 0), (pool.usd_asset, i128::from(m.begins.tokens))], nonce: 0 };
        accounts.push((m.at, Account::Vk(account)));
    }
    accounts.extend(markets.map(MarketsConfig::accounts).transpose()?.into_iter().flatten());
    Ok(accounts)
}

/// Native market and owner-collection tests run individual ledger steps in memory.
/// Keep their funded accounts out of the proof network written to disk.
#[cfg(test)]
pub(crate) fn local_market_steps(o: &KeygenOptions, shown: bool) -> GeneratedCluster {
    let mut made = generate_cluster_configs(o).unwrap();
    let m = &mut made.manifest;
    let instance = m.step_chain().unwrap().instance();
    let mut pool = m.genesis_pool.clone().unwrap();
    assert!(pool.shown_to_l1);
    pool.proved = None;
    pool.shown_to_l1 = shown;
    pool.epoch_slots = 16;
    let pubkey = |name| crate::config::load_ed25519_signing_key(made.keys_dir.join(name)).unwrap().verifying_key().to_bytes();
    let markets = MarketsConfig::standard(pool.usd_asset, [pool.pool_lamports, pool.pool_tokens], pubkey("house.key"));
    let mut accounts = crate::names::genesis(&crate::names::bound::BoundDirectoryEnv::load(m, instance).unwrap());
    accounts.extend(genesis_pool(&pool, Some(&markets), pubkey("faucet.key"), instance).unwrap());
    let ledger = Ledger::genesis(accounts, &[panzk_zkvm::solana_squared::note_box::note_box_vk()]).unwrap();
    m.genesis_ledger_hex = hex::encode(ledger.to_snapshot_bytes());
    m.genesis_markets = Some(markets);
    m.genesis_pool = Some(pool);
    made
}

/// Make a cluster's secrets, its genesis and the configuration of each of its nodes. A directory that has a network keeps it: this never
/// writes over keys.
pub fn generate_cluster_configs(o: &KeygenOptions) -> Result<GeneratedCluster, String> {
    generate_network(o, false)
}

/// Only a private rehearsal opts into founding accounts whose moves
/// the proof vault cannot check. Its ordinary admission rules still apply.
pub fn generate_network(o: &KeygenOptions, rich: bool) -> Result<GeneratedCluster, String> {
    generate_with_flow(o, rich, false)
}

/// Why a network of producers with these stakes has no `what`.
fn uneven(stakes: &[u64], what: &str, without: &str) -> String {
    format!("with the stakes {stakes:?} no number of equal shares, one a producer, opens {what} for every two thirds of the stake that lock a batch and for no third of it. Spread the stake, or make the network without them ({without})")
}

use panzk_zkvm::solana_squared::step::closing::directory::clock::Profile as DirectoryProfile;

/// A network as they were made before the directory's clock had a proof of its own: it moves by the proof of an edit,
/// which costs what a name costs. Such networks run on, by the key in their genesis.
#[cfg(test)]
pub(crate) fn generate_with_edit_clock(o: &KeygenOptions) -> Result<GeneratedCluster, String> {
    generate_profile(o, false, false, Some(DirectoryProfile::Ordinary))
}

fn generate_with_flow(o: &KeygenOptions, rich: bool, defer_flow: bool) -> Result<GeneratedCluster, String> {
    generate_profile(o, rich, defer_flow, None)
}

/// `of` is the directory's key, for a test of an earlier one. Else it is the one whose room its committee's threshold fills.
fn generate_profile(o: &KeygenOptions, rich: bool, defer_flow: bool, of: Option<DirectoryProfile>) -> Result<GeneratedCluster, String> {
    // Where there are many producers they are the committee, and vote for their stake. The numbers of the roster are for wallets, who count its members.
    let (n, f) = if o.producers.is_empty() { (o.committee_size, o.fault_bound) } else { (o.producers.len() as u32, (o.producers.len() as u32 - 1) / 3) };
    if n == 0 || n > MAX_MEMBERS as u32 || f >= n {
        return Err(format!("a committee of {n} with {f} corrupt: it has 1 to {MAX_MEMBERS} members, and not all of them corrupt"));
    }
    // Where there are many producers nobody has a ticket, and a round is one winner's try.
    let many = KeygenOptions { ticket_bits: 0, max_rounds: o.max_rounds.max(32), ..o.clone() };
    let o = if o.producers.is_empty() { o } else { &many };
    let quorum = two_thirds_rule(n, f);
    if quorum > n || quorum.saturating_sub(f) <= f {
        return Err(format!("a committee of {n} cannot bear {f} corrupt members: a quorum of {quorum} has too few honest ones to open an order"));
    }
    // The vault takes the word of producers from the stakes on L1, and a committee's from the transaction that settles.
    if o.producers.is_empty() {
        crate::l1::word_fits(n, quorum)?;
    }
    if o.l1_rpc_url.as_deref().is_some_and(|u| !crate::l1::is_local(u)) && o.lease_slots < LEAST_LEASE_ON_A_CLUSTER {
        return Err(format!(
            "a lease of {} slots on a cluster: an entry of Solana's queue may wait for no longer, or the vault takes no batch any more, and a batch takes minutes. It is at least {LEAST_LEASE_ON_A_CLUSTER}",
            o.lease_slots
        ));
    }
    if o.wind_slots == 0 || o.lease_slots.checked_add(o.wind_slots).is_none_or(|n| n > MAX_WIND_SLOTS) {
        return Err(format!("wind slots must be positive and together with the lease at most {MAX_WIND_SLOTS} slots"));
    }
    if o.unbond_slots > most_unbond(o.slot_len) {
        return Err(format!("a stake that stays bound for {} slots: the vault opens with less than an epoch alone, which is at most {} where a slot of the ledger has {}", o.unbond_slots, most_unbond(o.slot_len), o.slot_len));
    }
    // Their ports are between the watchtower's and the members'.
    if o.producers.len() > 7 || o.producers.contains(&0) {
        return Err("this makes at most seven producers, each with a stake".into());
    }
    if o.tickets != 0 && !slab_holds(o.tickets) {
        return Err(format!("--tickets {}: must be 0 or a power of two, at most {MOST_TICKETS}", o.tickets));
    }
    let want_relays = match o.relays {
        None => n >= 3,
        Some(0) => false,
        Some(2) if n >= 3 => true,
        Some(2) => return Err("two seat-vouched relays require at least 3 committee members (two seats beside the operator)".into()),
        Some(k) => return Err(format!("--relays {k}: only 0 or 2 relays are supported (blind streams route through two distinct seat-vouched relays)")),
    };
    let has_pool = o.pool;
    // An entry names what each member's vote weighs, so a wallet that pins it counts stake as consensus and L1 do.
    let stakes = o.producers.iter().map(|s| s.checked_mul(MIN_BOND)).collect::<Option<Vec<_>>>().ok_or("a stake that is too large")?;
    // Check the settlement signing budget before provisioning any private files.
    if o.custody {
        let most = crate::quorum_seat::MOST_BATCHES;
        if o.max_seqs.max(o.first_epoch.unwrap_or(0)) > most {
            return Err(format!("an epoch of a custody network has at most {most} batches: its members sign each settlement with a one-time key of the epoch"));
        }
        if o.max_seqs < 2 || o.first_epoch.is_some_and(|n| n < 2) {
            return Err("an epoch of a custody network has at least two batches: one brings the members' next keys, and the last hands the vault to them".into());
        }
    }
    if has_pool || defer_flow {
        flow_ceremony::preflight(n as usize, &stakes, has_pool, o.first_epoch, o.max_seqs)?;
        if o.zero_leak_clearing && flow_ceremony::threshold(n as usize, &stakes).is_none() {
            return Err("price-only clearing requires exactly one Flow seat per member".into());
        }
    }
    let ports = Ports::new(o.base_port, n, o.provers)?;
    // What the relayer will bring of Solana is what the network is made to follow.
    let demo = has_pool && (rich || o.demo_cohort);
    let anchors = o.relayer.as_ref().filter(|_| demo).and_then(|r| r.solana.first()).map(|s| crate::chain_relayer::anchors(&s.anchors_url)).transpose()?;
    anchors.as_ref().map(crate::cohort_feeds::demo_window).transpose()?;
    if demo && anchors.is_none() {
        eprintln!("no market on SOL is opened: it reads pools of Solana, and no anchors of Solana's slots were named (--solana-anchors-url)");
    }
    fs::create_dir_all(&o.out_dir).map_err(|e| format!("{}: {e}", o.out_dir.display()))?;
    let dir = fs::canonicalize(&o.out_dir).map_err(|e| format!("{}: {e}", o.out_dir.display()))?;
    let (keys_dir, network) = (dir.join("keys"), dir.join("network.toml"));
    if network.exists() || keys_dir.exists() {
        return Err(format!("{} has a network already, and its keys are not written over", dir.display()));
    }

    if o.drawn.is_some() && o.l1_rpc_url.is_some() {
        return Err("keys that are drawn from what somebody knows are for a simulation, which has its L1 inside".into());
    }
    let (execution, derived) = pin_execution(&o.execution)?;
    let fresh = |what: &str| o.drawn.map_or_else(fresh_secret, |d| Ok(*blake3::keyed_hash(&d, what.as_bytes()).as_bytes()));
    let secret = |name: &str| -> Result<[u8; 32], String> {
        let s = fresh(name)?;
        write_secret_0600(keys_dir.join(name), &s)?;
        Ok(s)
    };
    let public = |s: &[u8; 32]| SigningKey::from_bytes(s).verifying_key().to_bytes();
    let authority = public(&secret("authority.key")?);
    let operator = public(&secret("operator.key")?);
    let finder = public(&secret("finder.key")?);
    let faucet = public(&secret("faucet.key")?);
    let house = public(&secret("house.key")?);
    // The addresses the program and the token are deployed at, where they are not there yet.
    let program_id = o.program_id.map_or_else(|| secret("program.key").map(|s| public(&s)), Ok)?;
    let trampoline_program_id = o.trampoline_program_id.map_or_else(|| secret("trampoline.key").map(|s| public(&s)), Ok)?;
    let exit_verifier = o.exit_verifier.map_or_else(|| secret("verifier.key").map(|s| public(&s)), Ok)?;
    let mint = public(&secret("dregg-mint.key")?);
    (0..o.provers).try_for_each(|j| secret(&format!("prover-{j}.key")).map(|_| ()))?;
    // A producer signs its blocks, its votes and its registration with one key: the one that has the stake on L1.
    let own = |i: u32| match i {
        0 => load_secret_32(keys_dir.join("operator.key")),
        _ => secret(&format!("producer-{i}.key")),
    };
    let member = |i: u32| {
        let name = format!("committee-{i}.ed25519.key");
        let key = if o.producers.is_empty() { secret(&name)? } else { own(i).and_then(|s| write_secret_0600(keys_dir.join(name), &s).map(|()| s))? };
        Ok((SigningKey::from_bytes(&key), secret(&format!("committee-{i}.master.key"))?))
    };
    let members = (0..n).map(member).collect::<Result<Vec<_>, String>>()?;

    let salt = fresh("salt")?[..8].try_into().expect("8 bytes");
    let L1ExecutionKind::L1ZkProof { room, .. } = &execution;
    let venues = crate::l1::room_name(room) == ROOM;
    let namespace = dsig_solana_wire::ledger_name::namespace(salt, &ledger_code(&execution, PROFILE, &o.programs)?);
    let vault = vault_address(&program_id, &authority, &namespace);
    let addresses: Vec<[u8; 32]> = members.iter().map(|(k, _)| k.verifying_key().to_bytes()).collect();
    let roster = Handoff {
        instance: vault,
        epoch: 0,
        prev_entry: [0; 32],
        prev_closing_batch: [0; 32],
        members_root: roster_root(&addresses, &stakes),
        committee_size: n,
        fault_bound: f,
        quorum,
    };
    // Each member's keys for every ticket of the epoch, on as many threads.
    let registrations = std::thread::scope(|s| {
        let work: Vec<_> = members
            .iter()
            .enumerate()
            .map(|(i, (key, master))| {
                let roster = &roster;
                s.spawn(move || {
                    let numbers = 0..o.first_epoch.unwrap_or(o.max_seqs);
                    let (m, _) = crate::terms::member_keys(roster, i as u32, master, numbers, o.max_rounds, o.ticket_bits, o.producers.is_empty()).map_err(|e| format!("member {i}: {e}"))?;
                    Ok(m.register(roster, |b| key.sign(b).to_bytes()))
                })
            })
            .collect();
        work.into_iter().map(|w| w.join().map_err(|_| "a member's keys".to_string())?).collect::<Result<Vec<_>, String>>()
    })?;
    // What every node does with them when it starts.
    Committee::staked(roster, &addresses, &stakes, o.ticket_bits, &registrations).map_err(|e| format!("the committee: {e:?}"))?;

    let round_keys_hex = if o.producers.is_empty() && o.ticket_bits != 0 {
        crate::core::rounds::provision(&keys_dir, &roster, &stakes, o.first_epoch.unwrap_or(o.max_seqs), o.max_rounds, &members)?
    } else {
        None
    };
    let secrets: Vec<[u8; 32]> = members.iter().map(|m| m.1).collect();
    let takes = (o.slot_orders || !o.producers.is_empty()) && n - f >= 2;
    let seating = match &o.producers[..] {
        [] => Seating::each(&roster),
        stakes => Seating::by_stake(o.seats, stakes).ok_or_else(|| {
            format!("no {} seats for these stakes open an order for every quorum and for no third of the stake: ask for more seats, or spread the stake", o.seats)
        })?,
    };
    // Quorum input sealing (`AnchorSeal`) binds batch inputs under > 2/3 stake before any GGM ticket or FlowCurve batch share opens, on both single-sequencer and multi-seat networks.
    // Tickets and the flow key are dealt in equal parts, one a member. Where the members vote for stake, so many parts open that whoever locks a batch opens what is in it, and no third does.
    if o.tickets != 0 && n >= 4 && !stakes.is_empty() && !crate::tickets::takes(&roster, &stakes) {
        return Err(uneven(&o.producers, "envelopes", "--tickets 0"));
    }
    let ticket_slab = (o.tickets != 0 && crate::tickets::takes(&roster, &stakes)).then(|| crate::tickets::keygen(&roster, &stakes, &secrets, fresh("tickets")?, o.tickets)).transpose()?;
    let tibe_master_pk = (o.effective_lattice_tibe() && n - f >= 2)
        .then(|| crate::tibe::keygen(&roster, &seating, &secrets, fresh("lattice tibe")?, o.tibe_profile, &keys_dir))
        .transpose()?;
    let slot_keys = if takes && tibe_master_pk.is_none() {
        // Erasing a slot window must not require erasing the voting key.
        let seeds = (0..n).map(|i| secret(&format!("committee-{i}.master.key.slots"))).collect::<Result<Vec<_>, _>>()?;
        let mut config = crate::slots::keygen(&roster, &seating, &zeroize::Zeroizing::new(seeds), fresh("slot keys")?, &dir.join("slot-keys"))?;
        config.separate_seed = true;
        Some(config)
    } else { None };

    let url = |port: u16| format!("http://127.0.0.1:{port}");
    let entry = |(i, stake): (u32, &u64)| {
        let key = &members[i as usize].0;
        Ok::<_, String>(ProducerEntry {
            ed25519_pubkey_hex: hex::encode(key.verifying_key().to_bytes()),
            vrf_pubkey_hex: vrf_pubkey_hex(&vrf_secret(key)),
            stake: *stake,
            endpoint: url(ports.of(RoleKind::Sequencer, i)),
        })
    };
    let list = (0..).zip(&stakes).map(entry).collect::<Result<Vec<_>, _>>()?;
    let producers = (!list.is_empty()).then_some(ProducersConfig { seed_hex: hex::encode(fresh("the first epoch's seed")?), list });
    let flow = if has_pool && !defer_flow {
        flow_ceremony::local(vault, &stakes, &members, &keys_dir, o.first_epoch.unwrap_or(o.max_seqs), fresh)?
    } else {
        None
    };
    if o.zero_leak_clearing && has_pool && !defer_flow {
        if let Some((ref key_hex, _)) = flow {
            use panzk_zkvm::solana_squared::flow_curve::FlowEpochKey;
            use panzk_zkvm::solana_squared::flow_zero_leak::{
                MAX_PHASE1_AND_GATES, MAX_PHASE2_AND_GATES, ZeroLeakSeatStock, deal_zero_leak_stock,
            };
            let key_bytes = hex::decode(key_hex).map_err(|e| format!("flow epoch key hex: {e}"))?;
            let epoch_key = FlowEpochKey::from_bytes(&key_bytes).map_err(|e| format!("flow epoch key: {e:?}"))?;
            let num_seats = u16::try_from(epoch_key.num_seats()).map_err(|_| "flow seats out of range")?;
            let threshold = epoch_key.sharing_degree() + 1;
            let reserve = o.custody;
            let rosters = ZeroLeakSeatStock::all_rosters(num_seats, threshold);
            let dealer_seed = zeroize::Zeroizing::new(fresh("zero-leak clearing preprocessing")?);
            let stocks = deal_zero_leak_stock(
                &dealer_seed,
                num_seats,
                &rosters,
                o.zero_leak_slots.max(1),
                reserve,
                MAX_PHASE1_AND_GATES,
                MAX_PHASE2_AND_GATES,
            )
            .map_err(|e| format!("zero-leak preprocessing deal: {e:?}"))?;
            for stock in &stocks {
                crate::config::write_private(
                    &keys_dir.join(format!("committee-{}.flow-zl.key", stock.seat)),
                    &stock.to_bytes(),
                )?;
            }
            drop(dealer_seed);
        }
    }
    let of_l1 = if o.pool_of_bridged { Some(o.bridged_mints.first().ok_or("a pool of a bridged mint without one")?.asset()?) } else { None };
    let pool = GenesisPoolConfig {
        flow_epoch_key_hex: flow.as_ref().map(|f| f.0.clone()),
        flow_share_keys_hex: flow.map(|f| f.1),
        zero_leak_clearing: o.zero_leak_clearing,
        pool_address_hex: hex::encode(POOL),
        notes_address_hex: hex::encode(NOTES),
        faucet_pubkey_hex: hex::encode(faucet),
        usd_asset: of_l1.unwrap_or(USD),
        pool_fee_parts: 30,
        pool_lamports: o.pool_lamports,
        pool_tokens: if of_l1.is_some() { 0 } else { (u128::from(o.pool_lamports) * u128::from(POOL_TOKENS) / u128::from(POOL_LAMPORTS)) as u64 },
        faucet_lamports: if o.demo_cohort { o.faucet_lamports.max(FAUCET_LAMPORTS) } else { o.faucet_lamports },
        faucet_tokens: if of_l1.is_some() { 0 } else { FAUCET_TOKENS },
        shielded_slack: [1 << 12; 2],
        shielded_floor: 200_000,
        // L1 ends each epoch itself in a vault that settles by proofs, however long nobody spent: so they are longer there.
        epoch_slots: PROVED_EPOCH,
        exit_verifier_hex: hex::encode(exit_verifier),
        exit_tier: 1,
        // A vault beside its verifier takes one receipt for a batch and follows no leg: only the vault that checks proofs itself is shown each.
        // Its proof leaves no claim and has no lane for a spend of private notes, so the node refuses them (`Env::shows`).
        shown_to_l1: !o.custody,
        proved: None,
    };
    let issuer = (o.credentials || o.demo_cohort).then(|| crate::credentials::issuer_keys(&keys_dir.join("issuer.key"))).transpose()?;
    if issuer.is_some() && !execution.program_calls() {
        return Err("credentials settle by proof, and this vault takes no program's proof".into());
    }
    let directory = deal_directory_committee(&keys_dir, authority, n, f, &ports, o.directory_lease.clone(), &fresh, &secret, &public)?;
    let mut manifest = NetworkManifest {
        name: o.name.clone(),
        program_id_hex: hex::encode(program_id),
        trampoline_program_id_hex: hex::encode(trampoline_program_id),
        custody: None,
        contract_shapes_hex: None,
        contract_ratchet_hex: None,
        qax_roster_root_hex: hex::encode(members_root(&HostKeccak256, addresses.as_flattened())),
        vault_address_hex: hex::encode(vault),
        authority_pubkey_hex: hex::encode(authority),
        namespace_hex: hex::encode(namespace),
        dregg_mint_hex: hex::encode(mint),
        bond_account_hex: hex::encode(associated_token_address(&vault, &mint)),
        operator_tokens_hex: hex::encode(associated_token_address(&operator, &mint)),
        finder_tokens_hex: hex::encode(associated_token_address(&finder, &mint)),
        finder_pubkey_hex: hex::encode(finder),
        faucet_pubkey_hex: hex::encode(faucet),
        studio_key_hex: hex::encode(crate::names::studio().key.digest()),
        sealer_pubkey_hex: { let payer = public(&secret("payer.key")?); hex::encode(o.sealer.unwrap_or(payer)) },
        operator_pubkey_hex: hex::encode(operator),
        lease_slots: o.lease_slots,
        unbond_slots: o.unbond_slots,
        min_bond: MIN_BOND,
        operator_vrf_hex: producers.as_ref().map(|p| p.list[0].vrf_pubkey_hex.clone()).unwrap_or_default(),
        slot_len: o.slot_len,
        wind_slots: o.wind_slots,
        ticket_bits: o.ticket_bits,
        max_rounds: o.max_rounds,
        max_seqs_per_epoch: o.max_seqs,
        whole_every: crate::again::EVERY,
        first_epoch_seqs: o.first_epoch,
        profile: PROFILE.into(),
        execution,
        handoff_hex: hex::encode(roster.to_bytes()),
        chain_digest_hex: String::new(),
        step_instance_hex: String::new(),
        l1_rpc_url: o.l1_rpc_url.clone().unwrap_or_else(|| url(ports.l1())),
        sequencer_url: url(ports.of(RoleKind::Sequencer, 0)),
        light_client_url: url(ports.of(RoleKind::LightClient, 0)),
        public_url: o.public_url.clone(),
        layers_url: o.layers.then(|| url(ports.layers())),
        explorer_url: o.explorer.then(|| url(ports.explorer())),
        relays: None,
        watchtower_urls: vec![url(ports.of(RoleKind::Watchtower, 0))],
        members: (0..n)
            .map(|i| MemberManifestEntry {
                index: i,
                ed25519_pubkey_hex: hex::encode(addresses[i as usize]),
                endpoint: url(ports.of(RoleKind::Committee, i)),
                registration_hex: hex::encode(crate::wire::encode_registration(&registrations[i as usize])),
                step_key_hex: String::new(),
            })
            .collect(),
        genesis_pool: None,
        bridged_mints: o.bridged_mints.clone(),
        genesis_markets: None,
        genesis_agent: None,
        genesis_credentials: None,
        agent_beacon: None,
        agent_shape_hex: String::new(),
        agent_brain_shape_hex: String::new(),
        directory_toprf_key_commit_hex: directory.as_ref().map(|d| d.toprf_key_commit.clone()),
        directory_epoch: directory.as_ref().map_or(0, |_| DIRECTORY_EPOCH),
        directory_lease: directory.as_ref().map(|d| d.lease.clone()),
        directory_receipt_roster_hex: directory.as_ref().map(|d| hex::encode(d.receipt_roster)),
        genesis_ledger_hex: String::new(),
        genesis_accounts: vec![],
        programs: o.programs.clone(),
        slot_keys,
        tibe_master_pk,
        ticket_slab,
        forced_windows: None,
        // The first batch is of a later slot than 0, and may be of the one that it is now.
        l1_begins: if o.custody { o.l1_slot.saturating_sub(o.slot_len) } else { 0 },
        round_keys_hex,
        two_gear: (o.two_gear && producers.is_some()).then(crate::config::TwoGear::default),
        producers,
    };
    let chain = manifest.name_ledger()?;
    // L1 is shown what private notes and their pool do where it checks proofs. A vault can be frozen, and then an
    // account leaves by its holder's word: a pool and a shielded account have no holder, so what is in them then stays.
    let mut pool = has_pool.then_some(pool);
    // A pool whose orders a batch's proof takes in, where the vault takes roots: L1 has no other way to know of them.
    if let Some(p) = &mut pool && manifest.execution.program_calls() {
        let shape = crate::core::proved_pool_shape()?.digest();
        let of = |n: u64| n / PROVED_PART;
        p.proved = Some(ProvedPoolConfig { address_hex: hex::encode(PROVED_POOL), shape_hex: hex::encode(crate::book::address_of(&shape)), lamports: of(p.pool_lamports), tokens: of(p.pool_tokens) });
    }
    // The concentrated pool and house book close their own taker proofs
    // alongside one-time orders on networks whose vault accepts roots.
    let shapes = pool.as_ref().is_some_and(|p| p.proved.is_some() && p.pool_tokens != 0).then(crate::core::proved_venue_shapes).transpose()?;
    let markets = match pool.as_ref().filter(|p| rich || p.proved.is_some()) {
        // A bridged pool starts without inventory. There is no opening
        // price for a house book, and no token reserves to seed it with.
        Some(p) if p.pool_tokens == 0 && (rich || o.demo_cohort) => return Err("demo markets need an opening token reserve".into()),
        Some(p) if p.pool_tokens == 0 => None,
        Some(p) if rich || o.demo_cohort => {
            let demo = MarketsConfig::demo_with_spot(p.usd_asset, [p.pool_lamports, p.pool_tokens], house, anchors.as_ref(), shapes)?;
            Some(if rich { demo.rich(&mint)? } else { demo })
        }
        None if rich => return Err("a rich rehearsal requires the pool".into()),
        Some(p) => Some(MarketsConfig {
            proof_shapes: shapes, ..MarketsConfig::standard(p.usd_asset, [p.pool_lamports, p.pool_tokens], house)
        }),
        None => None,
    };
    if o.bearer_feeds.is_some() && (markets.is_none() || rich || shapes.is_none() || !venues) {
        return Err("--bearer-feeds requires a proof network with the venues room".into());
    }
    let markets = match (markets, o.market_lamports) {
        (Some(m), Some(most)) if !rich => Some(m.with_venues_of(most)?),
        (None, Some(_)) => return Err("this network begins without a concentrated pool and a book, so --market-lamports has nobody to go to".into()),
        (m, _) => m,
    };
    let markets = match markets {
        Some(mut m) => {
            if m.proof_shapes.is_some() && m.goods.len() == 3 {
                let shape = crate::core::clearing_descriptor()?.digest();
                m.root_clearing_hex = Some(hex::encode(crate::book::address_of(&shape)));
            }
            if m.proof_shapes.is_some() {
                let shape = crate::core::ladder_descriptor()?.digest();
                m.ladder_shape_hex = Some(hex::encode(crate::book::address_of(&shape)));
                if !rich && venues {
                    m.bearer_shapes_hex = Some(crate::markets::bearer::pins()?);
                    m.residual_pool_hex = pool.as_ref().map(|p| p.pool_address_hex.clone());
                    if let Some(path) = &o.bearer_feeds {
                        let raw = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
                        m.bearer_feeds = serde_json::from_slice(&raw).map_err(|e| format!("{}: {e}", path.display()))?;
                    }
                }
            }
            // A proof vault cannot spend the house and gift accounts' Ed25519
            // signatures. Only the explicit rehearsal seeds those balances.
            if m.proof_shapes.is_some() && !rich {
                m.house_lamports = 0;
                m.gift_lamports = 0;
                m.house_tokens = 0;
                m.gift_tokens = 0;
                m.house_goods = 0;
                // Seed only the ranges dealer on the proof network. Its subsidy
                // still enters through the vault. No private-note market leg is enabled.
                for c in &mut m.claims {
                    if !o.demo_dealer || !matches!(c.shape, crate::claims::Shape::Ranges { .. }) || !venues {
                        c.dealer = None;
                    }
                }
                if m.claims.iter().any(|c| c.dealer.is_some()) {
                    m.dealer_shape_hex = Some(hex::encode(crate::book::address_of(&crate::core::dealer_descriptor()?.digest())));
                }
            }
            m.chains.ethereum.extend(o.chains.ethereum.iter().cloned());
            m.chains.solana.extend(o.chains.solana.iter().cloned());
            m.chains.rollups.extend(&o.chains.rollups);
            Some(m)
        }
        None if !o.chains.is_empty() => return Err("a network without markets follows no chain".into()),
        None => None,
    };
    let directory_profile = of.unwrap_or_else(|| DirectoryProfile::of_threshold(directory.as_ref().map_or(0, |d| d.threshold)));
    let mut accounts = crate::names::genesis(&crate::names::bound::BoundDirectoryEnv::for_genesis(&manifest, chain.instance(), directory_profile)?);
    if let Some((issuer_pubkey_hex, issuer_acct, issuer_first)) = &issuer {
        let hex32 = |r: &Root| hex::encode(crate::book::address_of(r));
        let issuer_key = panzk_zkvm::tab::PqVerifierKey::mldsa44(hex::decode(issuer_pubkey_hex).map_err(|e| format!("the issuer's key: {e}"))?).map_err(|e| format!("the issuer's key: {e:?}"))?;
        let issuer_pk = panzk_zkvm::solana_squared::shielded_note::words(&panzk_zkvm::uniform_blind_vc::issuer_pk_digest(&issuer_key));
        let shown = crate::doors::issuer_vk_pop_digest(issuer_acct, &issuer_pk, &chain.instance());
        let cfg = crate::doors::DoorsConfig {
            issuer_pubkey_hex: issuer_pubkey_hex.clone(),
            poll: Default::default(),
            issuer_account_hex: hex32(issuer_acct),
            issuer_first_vk_hex: hex32(&issuer_first.vk()),
            issuer_vk_pop_hex: hex::encode(issuer_first.sign(crate::doors::ISSUER_POP_LEAF, &shown).ok_or("the issuer's account signs nothing")?.to_bytes()),
            cred_desc_hex: hex32(&crate::core::credential_descriptor()?.digest()),
            word_shape_hex: hex32(&crate::core::credential_word_descriptor()?.digest()),
            act_shape_hex: hex32(&crate::core::credential_leg_descriptor()?.digest()),
            pass_shape_hex: hex32(&crate::core::credential_pass_descriptor()?.digest()),
        };
        accounts.push((*issuer_acct, panzk_zkvm::solana_squared::step::account(&issuer_first.vk(), &crate::doors::ISSUER_FRESH)));
        accounts.push(crate::doors::DoorsEnv::of(&cfg, &chain.instance())?.bound.genesis_account());
        manifest.genesis_credentials = Some(cfg);
    }
    if let Some(p) = &pool {
        accounts.extend(genesis_pool(p, markets.as_ref(), faucet, chain.instance())?);
    }
    // Agents are proved on any network whose vault takes roots and whose build has the agent verifier shape.
    // Rehearsal networks (`rich = true`) skip proof shapes and keep the multi-asset desk agent for local-step tests.
    let proved_agents = !rich && manifest.execution.program_calls();
    let agent_shape = if proved_agents {
        match crate::core::agent_descriptor() {
            Ok(d) => Some(d.digest()),
            Err(e) if o.agent_lamports > 0 => return Err(format!("the network's agent needs the proofs of its moves: {e}")),
            Err(_) => None,
        }
    } else {
        None
    };
    let agent_beacon = if agent_shape.is_some() || rich {
        Some(crate::beacon::deal(n, o.beacon_depth, &fresh, |i| keys_dir.join(format!("committee-{i}.master.key.{}", crate::beacon::FILE)))?)
    } else {
        None
    };
    manifest.agent_beacon = agent_beacon.clone();
    let brain_shape = agent_shape.and_then(|_| crate::core::agent_brain_descriptor().ok())
        .filter(|_| crate::agent::rebalancer().is_ok()).map(|d| d.digest());
    manifest.agent_brain_shape_hex = brain_shape.map_or(String::new(), |s| hex::encode(crate::book::address_of(&s)));
    manifest.agent_shape_hex = agent_shape.map_or(String::new(), |s| hex::encode(crate::book::address_of(&s)));
    let agent = (o.agent_lamports > 0).then(|| {
        let beacon = agent_beacon.as_ref().ok_or_else(|| "the batch proof cannot verify a native agent's moves".to_string())?.beacon()?;
        if let Some(shape) = agent_shape {
            return Ok(crate::agent::GenesisAgentConfig::proved(o.agent_lamports, beacon, shape));
        }
        if !rich {
            return Err("the batch proof cannot verify a native agent's moves".to_string());
        }
        // As many tokens as its lamports are worth at the pool's first price.
        Ok::<_, String>(crate::agent::GenesisAgentConfig::desk(o.agent_lamports, (USD, (u128::from(o.agent_lamports) * u128::from(POOL_TOKENS) / u128::from(POOL_LAMPORTS)) as u64), beacon))
    });
    let agent = agent.transpose()?;
    accounts.extend(agent.as_ref().map(|a| a.account()).transpose()?);
    manifest.genesis_agent = agent;
    let mut registry = vec![panzk_zkvm::solana_squared::note_box::note_box_vk()];
    if let Some(g) = markets.as_ref().map(|c| c.cohort()).transpose()?.flatten() {
        accounts.extend(g.accounts);
        registry.extend(g.registry);
    }
    let bridged = o.bridged_mints.iter().map(|m| Ok((m.root()?, m.decimals))).collect::<Result<Vec<_>, String>>()?;
    let genesis = Ledger::genesis_of(accounts, &registry, &[], &bridged).map_err(|e| format!("the genesis ledger: {e:?}"))?;
    manifest.genesis_ledger_hex = hex::encode(genesis.to_snapshot_bytes());
    if !o.programs.is_empty() && o.l1_rpc_url.as_ref().is_some_and(|u| !crate::l1::is_local(u)) {
        return Err("programs on a public cluster: a message that does not run cannot be given back under a proof yet, and anybody can send one, which stops the vault's queue. Run them on a Solana of your own".into());
    }
    begin_with(&mut manifest, o.genesis_accounts.clone())?;
    manifest.genesis_pool = pool;
    manifest.genesis_markets = markets;
    // Check the completed manifest against the namespace and vault, as a node will at startup.
    manifest.step_chain()?;
    if (derived.is_some() || manifest.execution.custody_span()) && manifest.execution.program_calls() {
        let pc = crate::book::ProvenContractEnv::load(&crate::book::statements_dir())
            .map_err(|e| format!("provenContracts/provenTreasuries pins: {e}"))?;
        manifest.contract_shapes_hex = Some(crate::book::ProvenContractEnv::encode_shapes(&pc.shapes));
        manifest.contract_ratchet_hex = Some(crate::book::ProvenContractEnv::encode_statement(&pc.statement));
    }
    if let Some(keys) = derived {
        keys.write(&dir)?;
    }
    // The members' keys that sealed entries of L1's queue are sealed to in the first epoch. The vault is opened with their hash, and hands over to the next epoch's with each committee.
    let mut epoch_key_hash = [0; 32];
    if o.custody && crate::tickets::takes(&roster, &stakes) {
        let first_slab = crate::forced_windows::slab_at(o.l1_slot).ok_or("no window of L1's slot")?;
        let root = |i: u32| {
            let secret = secret(&format!("committee-{i}.master.key.windows"))?;
            Ok::<_, String>(hex::encode(crate::forced_windows::tree(&roster, i, &secret, first_slab)?.root()))
        };
        manifest.forced_windows = Some(crate::forced_windows::FirstWindows { first_slab, roots_hex: (0..n).map(root).collect::<Result<_, _>>()? });
        let keys = manifest.forced_windows.as_ref().expect("set above").keys(&roster, &stakes)?;
        epoch_key_hash = panzk_zkvm::solana_squared::slot_encrypt::l1_window_key_hash(&keys);
    }
    if o.custody {
        // The verifier names a compiled circuit. Its name is distinct from the
        // step ledger key, even when that circuit verifies the step ledger.
        let pin = |var: &str| -> Result<[u8; 32], String> {
            std::env::var(var).ok().filter(|s| !s.is_empty()).map(|s| crate::config::decode_hex_exact(var, &s)).transpose().map(Option::unwrap_or_default)
        };
        let program = |var: &str, file: &str| -> Result<[u8; 32], String> {
            match std::env::var(var) {
                Ok(s) => Pubkey::try_from(s.as_str()).map(|p| p.to_bytes()).map_err(|e| format!("{var}: {e}")),
                Err(std::env::VarError::NotPresent) => Ok(public(&secret(file)?)),
                Err(e) => Err(format!("{var}: {e}")),
            }
        };
        let batch_circuit = match o.batch_circuit {
            Some(c) => c,
            None => pin("SOLANA_SQUARED_BATCH_CIRCUIT")?,
        };
        let raw_escape = match o.escape_circuit {
            Some(c) => c,
            None => pin("SOLANA_SQUARED_ESCAPE_CIRCUIT")?,
        };
        if batch_circuit != [0; 32] {
            crate::vault_program::check_circuit_id(&batch_circuit)?;
        }
        if raw_escape != [0; 32] {
            crate::vault_program::check_circuit_id(&raw_escape)?;
        }
        let (escape_circuit, escape_verifier) = crate::l1::way_out::pinned(&manifest, batch_circuit, raw_escape, || program("SOLANA_SQUARED_ESCAPE_PROGRAM_ID", "escape.key"))?;
        let programs = crate::l1::clean::Programs {
            stake: program("SOLANA_SQUARED_STAKE_PROGRAM_ID", "stake.key")?,
            decider: program("SOLANA_SQUARED_DECIDER_PROGRAM_ID", "decider.key")?,
            batch_circuit,
            batch_verifiers: match std::env::var("SOLANA_SQUARED_BATCH_VERIFIERS") {
                Err(std::env::VarError::NotPresent) => Vec::new(),
                Err(e) => return Err(format!("SOLANA_SQUARED_BATCH_VERIFIERS: {e}")),
                Ok(list) if list.trim().is_empty() => Vec::new(),
                Ok(list) => list.split(',').map(|entry| {
                    let (key, name) = entry.trim().split_once(':').ok_or("expected program:circuit in SOLANA_SQUARED_BATCH_VERIFIERS")?;
                    let program = Pubkey::try_from(key).map_err(|e| format!("batch verifier: {e}"))?;
                    let circuit = crate::config::decode_hex_exact("batch circuit", name)?;
                    crate::vault_program::check_circuit_id(&circuit)?;
                    Ok((program.to_bytes(), circuit))
                }).collect::<Result<Vec<_>, String>>()?,
            },
            escape_circuit,
            epoch_key_hash,
            force_window: manifest.lease_slots.min(manifest.wind_slots / 2).max(1),
            forced_fee: o.forced_fee,
            // The program asks nothing of a sealed entry's first bytes. The members open one by the window that it was posted in, of 64 slots.
            seal_window_log2: 0,
            crossing: if manifest.programs.is_empty() { None } else { Some(program("SOLANA_SQUARED_CROSSING_PROGRAM_ID", "crossing.key")?) },
            escape_verifier,
            // A vault takes messages where its proof shows what they did, and nowhere else.
            allow_forced_public_tx: manifest.execution.custody_span() && !o.programs.is_empty(),
        };
        if !programs.batch_verifiers.is_empty() { programs.validate_batch_keys()?; }
        manifest.bond_account_hex = hex::encode(programs.bonds(&vault, &mint).to_bytes());
        manifest.custody = Some(programs);
        // The vault holds the committee as the key of several that the batch's program reads its word by.
        for i in 0..n {
            let name = format!("committee-{i}.step.key");
            let mut keys = crate::quorum_seat::SeatKeys::create(&keys_dir.join(&name), &fresh(&name)?, &chain.instance())?;
            manifest.members[i as usize].step_key_hex = hex::encode(dsig_solana_wire::claim_run::bytes(&keys.vk(0)));
        }
        manifest.qax_roster_root_hex = hex::encode(manifest.step_quorum()?.ok_or("a committee without keys")?.root());
    }

    // The seat after the first is behind one relay and the next behind the other: the first is the operator's own where producers are many. Two seats beside the operator there have to be.
    let relay_ports = ports.relays(o.provers).map(|p| format!("127.0.0.1:{p}"));
    if want_relays {
        let [first, second, door] = &relay_ports;
        let key = |name: &str| Ok::<_, String>(WorkerKeypair::from_seed(&secret(name)?).public.clone());
        let relay = |seat: u32, place: Place, name: &str, addr: &String| {
            let key = key(name)?;
            Ok::<_, String>(Relay { seat, addr: addr.clone(), key_hex: public_hex(&key), signature_hex: vouch(&members[seat as usize].0, &vault, place, &key) })
        };
        let (operator, at_door) = (SigningKey::from_bytes(&load_secret_32(keys_dir.join("operator.key"))?), key(DOOR_KEY)?);
        manifest.relays = Some(RelayPath {
            first: relay(1, Place::First, FIRST_RELAY, first)?,
            second: relay(2, Place::Second, SECOND_RELAY, second)?,
            door: Door { addr: door.clone(), key_hex: public_hex(&at_door), signature_hex: vouch(&operator, &vault, Place::Door, &at_door) },
        });
        crate::onion::OnionRoute::of(&manifest)?;
    }

    // The first producer puts it on the ledger ([`RoleConfig::directory_setup`]).
    if directory.is_some() {
        let raw = fs::read(keys_dir.join("directory/setup.json")).map_err(|e| format!("the directory's setup: {e}"))?;
        let setup: crate::names::v2::Setup = serde_json::from_slice(&raw).map_err(|e| format!("the directory's setup: {e}"))?;
        let scope = crate::names::Names::scope(&manifest.step_chain()?.instance());
        let signature = hex::encode(crate::config::load_ed25519_signing_key(keys_dir.join("authority.key"))?.sign(&setup.message(&scope)).to_bytes());
        let op = crate::names::v2::Op::Configure { setup, signature };
        write_private(&keys_dir.join(DIRECTORY_SETUP), &serde_json::to_vec(&op).map_err(|e| e.to_string())?)?;
    }

    let me = std::env::var("USER").unwrap_or_else(|_| "solana-squared".into());
    let mut specs = Vec::new();
    let mut configs = BTreeMap::new();
    let token = hex::encode(fresh_secret()?);
    for (role, index) in nodes(n, o.provers, o.producers.len() as u32) {
        let (name, gpu) = (node_name(role, index), o.gpu && role == RoleKind::Prover);
        let bind_addr = format!("127.0.0.1:{}", ports.of(role, index));
        let path = dir.join(format!("{name}.toml"));
        let mut config = role_config(role, index, bind_addr.clone(), &keys_dir, dir.join("wal").join(&name), network.clone(), gpu).on_l1(&manifest.l1_rpc_url);
        if defer_flow && role == RoleKind::Committee {
            config.flow_secret_file = Some(keys_dir.join(format!("committee-{index}.flow.key")));
        }
        if o.zero_leak_clearing && has_pool && role == RoleKind::Committee {
            let zl_path = keys_dir.join(format!("committee-{index}.flow-zl.key"));
            if defer_flow || zl_path.is_file() {
                config.flow_zl_prep_file = Some(zl_path);
            }
        }
        if (o.credentials || o.demo_cohort) && role == RoleKind::Sequencer && index == 0 {
            config.credentials = Some(crate::credentials::CredentialsConfig {
                issuer_key_file: keys_dir.join("issuer.key"),
                dir: dir.join("credentials"),
                faucet: Some(o.credentials_faucet.clone().unwrap_or_else(|| url(ports.faucet(o.provers)))),
            });
        }
        config.auth_token = Some(token.clone());
        if role == RoleKind::LightClient && manifest.relays.is_some() {
            (config.onion_bind_addr, config.onion_key_file) = (Some(relay_ports[2].clone()), Some(keys_dir.join(DOOR_KEY)));
        }
        if role == RoleKind::LightClient && manifest.genesis_markets.is_some() {
            if let Some(relayer) = &o.relayer {
                config.relayer = Some(relayer.clone());
            }
        }
        if let Some(d) = &directory {
            match role {
                RoleKind::Committee if index < d.seats => {
                    config.directory_dir = Some(keys_dir.join("directory").join(index.to_string()).join("names-v2"));
                }
                RoleKind::Sequencer if index == 0 && manifest.execution.program_calls() => config.directory_setup = Some(keys_dir.join(DIRECTORY_SETUP)),
                RoleKind::LightClient => {
                    config.directory_dir = Some(keys_dir.join("directory").join("gateway").join("names-v2"));
                }
                _ => {}
            }
        }
        config.save(&path)?;
        specs.push(ClusterNodeSpec {
            unit_name: name.clone(),
            role,
            ssh_host: "127.0.0.1".into(),
            ssh_user: me.clone(),
            public_url: format!("http://{bind_addr}"),
            bind_addr,
            remote_dir: format!("/home/{me}/solana-squared/{name}"),
            member_index: (role == RoleKind::Committee).then_some(index),
            prover_id: (role == RoleKind::Prover).then_some(index),
            producer_index: (role == RoleKind::Sequencer).then_some(index),
            gpu,
        });
        configs.insert((role, index), path);
    }
    let cluster = dir.join("cluster.toml");
    ClusterManifest {
        cluster_name: "solana-squared".into(),
        l1_rpc_url: manifest.l1_rpc_url.clone(),
        binary_path: "target/release/solana-squared".into(),
        network_manifest: network.clone(),
        fault_bound: f,
        explorer_url: None,
        layers_url: None,
        relays: manifest.relays.as_ref().map(|p| {
            let on = |unit_name: &str, addr: &String| RelayHost {
                unit_name: unit_name.into(),
                ssh_host: "127.0.0.1".into(),
                ssh_user: me.clone(),
                remote_dir: format!("/home/{me}/solana-squared/{unit_name}"),
                bind_addr: addr.clone(),
                addr: addr.clone(),
            };
            RelayHosts { first: on("relay-first", &p.first.addr), second: on("relay-second", &p.second.addr), door_bind_addr: p.door.addr.clone(), door_addr: p.door.addr.clone() }
        }),
        nodes: specs,
    }
    .save(&cluster)?;
    // Last: a directory with a network has all of it.
    manifest.save(&network)?;
    let of = |role, index| configs[&(role, index)].clone();
    Ok(GeneratedCluster {
        keys_dir,
        network,
        sequencer: of(RoleKind::Sequencer, 0),
        producers: (0..o.producers.len() as u32).map(|i| of(RoleKind::Sequencer, i)).collect(),
        committee: (0..n).map(|i| of(RoleKind::Committee, i)).collect(),
        provers: (0..o.provers).map(|j| of(RoleKind::Prover, j)).collect(),
        watchtower: of(RoleKind::Watchtower, 0),
        light_client: of(RoleKind::LightClient, 0),
        cluster,
        manifest,
    })
}

// --- l1-server ---

/// Lamports each of the nodes' own payers is given on an embedded L1.
#[cfg(feature = "litesvm-backend")]
const NODE_PURSE: u64 = 1_000_000_000_000;

/// The embedded L1 with the manifest's vault opened from the keys in `keys_dir`, the operator bonded, the nodes' payers funded, and the
/// lamports of the genesis pool and faucet deposited for the first batch to take in.
#[cfg(feature = "litesvm-backend")]
pub fn bootstrap_l1(manifest: &NetworkManifest, program: &[u8], keys_dir: &Path) -> Result<crate::l1::InMemoryLiteSvmL1, String> {
    bootstrap_l1_with_verifier(manifest, program, keys_dir, None)
}

/// Bootstrap an embedded cluster with a caller-supplied circuit-bound verifier.
/// With no override the program comes from SOLANA_SQUARED_LAST_PROOF_SO.
#[cfg(feature = "litesvm-backend")]
pub fn bootstrap_l1_with_verifier(manifest: &NetworkManifest, program: &[u8], keys_dir: &Path, verifier: Option<&[u8]>) -> Result<crate::l1::InMemoryLiteSvmL1, String> {
    use crate::config::load_solana_keypair;
    use crate::l1::L1Adapter as _;
    use solana_signer::Signer as _;

    crate::vault_program::circuits_named(manifest)?;
    let key = |name: &str| load_solana_keypair(keys_dir.join(name));
    let l1 = crate::l1::InMemoryLiteSvmL1::open_with_verifier(manifest, program, key("authority.key")?, key("payer.key")?, key("operator.key")?, verifier)?;
    l1.airdrop(&manifest.finder_pubkey()?, NODE_PURSE)?;
    for j in 0.. {
        let name = format!("prover-{j}.key");
        if !keys_dir.join(&name).exists() {
            break;
        }
        l1.airdrop(&key(&name)?.pubkey().to_bytes(), NODE_PURSE)?;
    }
    if let Some(p) = &manifest.producers {
        let keys = (1..p.list.len()).map(|i| key(&format!("producer-{i}.key"))).collect::<Result<Vec<_>, _>>()?;
        keys.iter().try_for_each(|k| l1.airdrop(&k.pubkey().to_bytes(), NODE_PURSE))?;
        l1.stake_producers(manifest, keys)?;
        // Nobody is waited for here: slot 0 begins.
        let v = l1.observe_vault()?;
        l1.warp_slots(v.genesis.saturating_sub(v.slot))?;
    }
    if let Some(p) = &manifest.genesis_pool {
        if manifest.custody.is_none() {
            crate::l1::VaultClient::new(l1.rpc.clone(), manifest, Some(key("authority.key")?.into()), None)?.seal_circuits(manifest, false)?;
        }
        for (to, lamports) in p.deposits()? {
            l1.deposit(lamports, &to, None)?;
        }
    }
    if manifest.custody.is_none() && !manifest.programs.is_empty() {
        l1.seal_programs_cached(false)?;
    }
    for (to, lamports) in manifest.genesis_markets.as_ref().map(MarketsConfig::deposits).transpose()?.into_iter().flatten() {
        l1.deposit(lamports, &solana_key(&to), None)?;
    }
    if let Some((to, lamports)) = manifest.genesis_agent.as_ref().map(|a| a.deposit()).transpose()? {
        l1.deposit(lamports, &solana_key(&to), None)?;
    }
    Ok(l1)
}

#[cfg(feature = "litesvm-backend")]
fn l1_server(bind_addr: &str, program: Option<&Path>, manifest: Option<&Path>, keys_dir: Option<&Path>) -> Result<(), String> {
    use crate::l1::{LiteSvmRpc, LiteSvmRpcServer};

    let manifest = manifest.map(NetworkManifest::load).transpose()?;
    let so = manifest.as_ref().map(|m| crate::vault_program::of(m, program)).transpose()?.unwrap_or_default();
    // The vault is there before anybody is answered.
    let rpc = match (&manifest, keys_dir) {
        (Some(m), Some(keys)) => bootstrap_l1(m, &so, keys)?.rpc,
        (Some(m), None) => LiteSvmRpc::of_manifest(m, &so)?.into(),
        (None, Some(_)) => return Err("--bootstrap-keys-dir opens the vault of a --manifest".into()),
        (None, None) => return Err("--manifest says at which address the program is".into()),
    };
    runtime()?.block_on(async {
        let clock = rpc.clone();
        let server = LiteSvmRpcServer::bind_rpc(rpc, bind_addr).await?;
        println!("L1 at http://{}", server.local_addr()?);
        // Its slots pass as Solana's do, and the ledger's with them.
        let slots = async {
            loop {
                tokio::time::sleep(SLOT).await;
                if let Err(e) = clock.warp_slots(1) {
                    return Err(e);
                }
            }
        };
        let stop = stop_signal()?;
        tokio::select! {
            () = server.serve(stop) => Ok(()),
            e = slots => e,
        }
    })
}

/// How long a slot of Solana's is.
#[cfg(feature = "litesvm-backend")]
const SLOT: std::time::Duration = std::time::Duration::from_millis(400);

#[cfg(not(feature = "litesvm-backend"))]
fn l1_server(_bind_addr: &str, _program: Option<&Path>, _manifest: Option<&Path>, _keys_dir: Option<&Path>) -> Result<(), String> {
    Err("this binary is built without the embedded L1 (feature `litesvm-backend`)".into())
}

/// Done at the first SIGINT or SIGTERM.
#[cfg(feature = "litesvm-backend")]
fn stop_signal() -> Result<impl Future<Output = ()>, String> {
    use tokio::signal::unix::{SignalKind, signal};
    let of = |k| signal(k).map_err(|e| format!("signals: {e}"));
    let (mut int, mut term) = (of(SignalKind::interrupt())?, of(SignalKind::terminate())?);
    Ok(async move {
        tokio::select! {
            _ = int.recv() => {}
            _ = term.recv() => {}
        }
    })
}

// --- localnet ---

/// How long a process may take to answer after it is started, and to end after it is asked to.
const READY_WITHIN: Duration = Duration::from_secs(120);
const ENDS_WITHIN: Duration = Duration::from_secs(20);
const L1_SERVER: &str = "l1-server";
const LAYERS: &str = "layers";
const EXPLORER: &str = "explorer";
const FAUCET: &str = "credential-faucet";
const BOUNTY_HUNTER: &str = "bounty-hunter";
/// The files of the relays' keys and of the light client's key for what they bring.
pub(crate) const FIRST_RELAY: &str = "relay-first.key";
pub(crate) const SECOND_RELAY: &str = "relay-second.key";
const DOOR_KEY: &str = "onion.key";
/// How the address of a process begins that speaks no HTTP.
const TCP: &str = "tcp://";
/// How the address of a background companion worker begins that exposes no TCP/HTTP listener.
const WORKER: &str = "worker://";
/// Lamports that the faucet of a localnet has, and what it pays a claim and in a day.
const FAUCET_HAS: u64 = 1_000_000_000_000;
const CLAIM_PAYS: u64 = 1_000_000_000;
const CLAIMS_A_DAY: usize = 500;

/// What `solana-squared localnet up` starts.
#[derive(Clone, Debug)]
pub struct LocalnetOptions {
    /// Solana token mints registered in the new ledger.
    pub bridged_mints: Vec<crate::config::BridgedMint>,
    /// Holds the network, and `pids`, `logs` and `wal` of its processes. A network that `keygen` made there is taken as it is, and then
    /// the numbers here are not used.
    pub dir: PathBuf,
    pub committee_size: u32,
    pub fault_bound: u32,
    pub provers: u32,
    pub base_port: u16,
    pub gpu: bool,
    pub execution: KeygenRoom,
    /// As [`KeygenOptions`] has them.
    pub programs: Vec<ProgramEntry>,
    pub program_id: Option<[u8; 32]>,
    pub trampoline_program_id: Option<[u8; 32]>,
    pub relays: Option<u8>,
    pub producers: Vec<u64>,
    pub slot_orders: bool,
    pub lattice_tibe: bool,
    pub no_lattice_tibe: bool,
    pub seats: u32,
    pub slot_len: u64,
    pub max_seqs: u64,
    pub pool: bool,
    /// L1 is a cluster that runs already, with the vault open, and not a process of this localnet.
    pub on_cluster: bool,
    /// The counter's program: the ledger runs it, and [`crate::layers`] shows it going from layer to layer.
    pub layers: Option<PathBuf>,
    pub credentials: bool,
    pub name: Option<String>,
    pub public_url: Option<String>,
    /// The vault program; when `None`, `$SOLANA_SQUARED_SBF_SO` on a per-leg vault, or Lean's `vault_node.so` on a custody vault (ignoring `$SOLANA_SQUARED_SBF_SO`, which names the Rust per-leg vault).
    pub program: Option<PathBuf>,
    /// The `solana-squared` binary; `$SOLANA_SQUARED_BIN`, or the one running, when it is not named.
    pub binary: Option<PathBuf>,
    /// As [`KeygenOptions`] has it.
    pub directory_lease: Option<crate::names::v2::Lease>,
    /// Turnkey demo cohort mode: rich cross-chain canonical markets, credentials faucet, and live companion workers (`hunt-bounties`, `chain_relayer`).
    pub demo_cohort: bool,
    /// Endow the ranges dealer by an L1 deposit on a disposable proof demo.
    pub demo_dealer: bool,
    pub bearer_feeds: Option<PathBuf>,
    /// As [`KeygenOptions`] has them.
    pub chains: crate::chains::ChainsConfig,
    /// Optional `[relayer]` config for the light-client node.
    pub relayer: Option<crate::chain_relayer::RelayerConfig>,
    pub forced_fee: u64,
    /// Lamports of the agent that the network begins with, as [`KeygenOptions`] has it.
    pub agent_lamports: u64,
}

impl LocalnetOptions {
    pub fn new(dir: impl Into<PathBuf>) -> Self {
        let k = KeygenOptions::new("");
        LocalnetOptions {
            dir: dir.into(),
            committee_size: k.committee_size,
            fault_bound: k.fault_bound,
            provers: k.provers,
            base_port: k.base_port,
            gpu: false,
            execution: k.execution,
            programs: k.programs,
            program_id: k.program_id,
            bridged_mints: k.bridged_mints,
            trampoline_program_id: k.trampoline_program_id,
            relays: k.relays,
            producers: k.producers,
            slot_orders: k.slot_orders,
            lattice_tibe: k.lattice_tibe,
            no_lattice_tibe: k.no_lattice_tibe,
            seats: k.seats,
            slot_len: k.slot_len,
            max_seqs: k.max_seqs,
            pool: k.pool,
            agent_lamports: k.agent_lamports,
            on_cluster: false,
            layers: None,
            credentials: k.credentials,
            name: None,
            public_url: None,
            program: None,
            binary: None,
            directory_lease: None,
            demo_cohort: false,
            demo_dealer: false,
            bearer_feeds: None,
            chains: Default::default(),
            relayer: None,
            forced_fee: 0,
        }
    }
}

/// A process of a localnet, as `<dir>/localnet.json` keeps it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LocalProcess {
    pub name: String,
    pub url: String,
    pub binary: PathBuf,
    pub args: Vec<String>,
}

/// A localnet. Its processes outlive this: [`LocalnetHandle::down`] stops them, or `localnet down` in another process.
#[derive(Clone, Debug)]
pub struct LocalnetHandle {
    pub dir: PathBuf,
    pub manifest: NetworkManifest,
    pub processes: Vec<LocalProcess>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProcessStatus {
    pub name: String,
    pub url: String,
    pub pid: Option<i32>,
    pub alive: bool,
    pub healthy: bool,
    /// Why it is not, where it says so itself.
    pub why: Option<String>,
    /// What `/status` answered.
    pub telemetry: Option<serde_json::Value>,
}

fn pid_file(dir: &Path, name: &str) -> PathBuf {
    dir.join("pids").join(format!("{name}.pid"))
}

fn log_file(dir: &Path, name: &str) -> PathBuf {
    dir.join("logs").join(format!("{name}.log"))
}

fn read_pid(path: &Path) -> Option<i32> {
    fs::read_to_string(path).ok()?.trim().parse().ok().filter(|p| *p > 1)
}

/// The command line of a running process; `None` when it has ended with all its threads. A child of this process that ended is reaped.
fn command_line(pid: i32) -> Option<String> {
    let mut status = 0;
    // SAFETY: `status` is a valid place for the result, and a process that is no child of this one is left alone.
    if unsafe { libc::waitpid(pid, &mut status, libc::WNOHANG) } == pid {
        return None;
    }
    let out = Command::new("ps").args(["-ww", "-o", "stat=,args=", "-p", &pid.to_string()]).output().ok()?;
    let text = String::from_utf8_lossy(&out.stdout);
    let (state, args) = text.trim().split_once(char::is_whitespace)?;
    // Its first thread may have ended and others not, which still hold its files and ports.
    (!state.starts_with('Z') || state.contains('l')).then(|| args.trim().to_owned())
}

/// Whether a process is ending: it has no command line any more, and `ps` writes its name in brackets. Its ports may still be taken.
fn ending(args: &str) -> bool {
    args.starts_with(['[', '('])
}

/// Whether the process with this command line is one that a localnet in `dir` started. A number in an old file may be anybody's by now.
fn ours(args: &str, dir: &Path) -> bool {
    [" l1-server ", " node ", " layers ", " explorer ", " faucet ", " onion-relay ", " hunt-bounties "]
        .iter()
        .any(|w| args.contains(w))
        && args.contains(&format!("{}/", dir.display()))
}

fn canonical(dir: &Path) -> Result<PathBuf, String> {
    fs::canonicalize(dir).map_err(|e| format!("{}: {e}", dir.display()))
}

fn log_tail(dir: &Path, name: &str) -> String {
    let text = fs::read(log_file(dir, name)).map(|b| String::from_utf8_lossy(&b).into_owned()).unwrap_or_default();
    let lines: Vec<&str> = text.lines().collect();
    lines[lines.len().saturating_sub(30)..].join("\n")
}

fn agent() -> ureq::Agent {
    ureq::AgentBuilder::new().timeout(Duration::from_secs(2)).build()
}

fn healthy(agent: &ureq::Agent, url: &str) -> bool {
    if url.starts_with(WORKER) {
        return true;
    }
    match url.strip_prefix(TCP) {
        Some(at) => at.parse().is_ok_and(|at| std::net::TcpStream::connect_timeout(&at, Duration::from_secs(2)).is_ok()),
        None => agent.get(&format!("{url}/health")).call().is_ok(),
    }
}

/// Whether what answers at `url` can do its work, and if not why. What is no node only says that it runs.
fn ready(agent: &ureq::Agent, url: &str) -> Result<(), Option<String>> {
    match agent.get(&format!("{url}/ready")).call() {
        Ok(_) => Ok(()),
        Err(ureq::Error::Status(503, r)) => Err(r.into_json::<serde_json::Value>().ok().and_then(|v| v["error"].as_str().map(str::to_owned))),
        Err(_) => if healthy(agent, url) { Ok(()) } else { Err(None) },
    }
}

fn processes_of(dir: &Path) -> Result<Vec<LocalProcess>, String> {
    let path = dir.join("localnet.json");
    let text = fs::read(&path).map_err(|e| format!("{}: {e} (no localnet was started there)", path.display()))?;
    serde_json::from_slice(&text).map_err(|e| format!("{}: {e}", path.display()))
}

impl LocalnetHandle {
    /// The localnet that was started in `dir`.
    pub fn open(dir: &Path) -> Result<Self, String> {
        let dir = canonical(dir)?;
        Ok(LocalnetHandle { manifest: NetworkManifest::load(dir.join("network.toml"))?, processes: processes_of(&dir)?, dir })
    }

    fn process(&self, name: &str) -> Result<&LocalProcess, String> {
        self.processes.iter().find(|p| p.name == name).ok_or_else(|| format!("no process {name} in this localnet"))
    }

    pub fn pid(&self, name: &str) -> Option<i32> {
        read_pid(&pid_file(&self.dir, name))
    }

    /// Start a process, the leader of its own group, and write its number down.
    fn spawn(&self, p: &LocalProcess) -> Result<(), String> {
        use std::os::unix::process::CommandExt as _;
        if let Some(pid) = self.pid(&p.name)
            && command_line(pid).is_some_and(|a| ours(&a, &self.dir))
        {
            return Err(format!("{} runs already, as {pid}", p.name));
        }
        let log = fs::OpenOptions::new().create(true).append(true).open(log_file(&self.dir, &p.name)).map_err(|e| format!("{}'s log: {e}", p.name))?;
        let errors = log.try_clone().map_err(|e| e.to_string())?;
        let child = Command::new(&p.binary)
            .args(&p.args)
            .stdin(Stdio::null())
            .stdout(log)
            .stderr(errors)
            .process_group(0)
            .spawn()
            .map_err(|e| format!("{}: {e}", p.binary.display()))?;
        fs::write(pid_file(&self.dir, &p.name), format!("{}\n", child.id())).map_err(|e| format!("{}'s pid: {e}", p.name))
    }

    /// Wait until each of `names` answers; an error, with the end of its log, once one has ended.
    fn wait_healthy(&self, names: &[&str]) -> Result<(), String> {
        let (agent, begun) = (agent(), Instant::now());
        for name in names {
            let p = self.process(name)?;
            while !healthy(&agent, &p.url) {
                if self.pid(name).and_then(command_line).is_none() {
                    return Err(format!("{name} ended before it answered:\n{}", log_tail(&self.dir, name)));
                }
                if begun.elapsed() > READY_WITHIN {
                    return Err(format!("{name} does not answer {}/health:\n{}", p.url, log_tail(&self.dir, name)));
                }
                std::thread::sleep(Duration::from_millis(50));
            }
        }
        // Something else may have answered on the port of one that could not take it.
        match names.iter().find(|n| self.pid(n).and_then(command_line).is_none()) {
            Some(n) => Err(format!("{n} ended, and something else answers in its place:\n{}", log_tail(&self.dir, n))),
            None => Ok(()),
        }
    }

    /// Start a process that was stopped or killed, on the files it left, and wait until it answers.
    pub fn start(&self, name: &str) -> Result<(), String> {
        self.spawn(self.process(name)?)?;
        self.wait_healthy(&[name])
    }

    /// Stop one process as `localnet down` does.
    pub fn stop(&self, name: &str) -> Result<(), String> {
        self.process(name)?;
        end(&self.dir, name, libc::SIGTERM).map(|_| ())
    }

    /// End one process at once, as a power cut would.
    pub fn kill(&self, name: &str) -> Result<(), String> {
        self.process(name)?;
        end(&self.dir, name, libc::SIGKILL).map(|_| ())
    }

    pub fn status(&self) -> Result<Vec<ProcessStatus>, String> {
        localnet_status(&self.dir)
    }

    pub fn down(&self) -> Result<(), String> {
        localnet_down(&self.dir).map(|_| ())
    }
}

/// End the process whose number is in `<dir>/pids/<name>.pid`, with its group, and remove the file. What was done, in words.
fn end(dir: &Path, name: &str, signal: i32) -> Result<String, String> {
    let file = pid_file(dir, name);
    let Some(pid) = read_pid(&file) else {
        return Err(format!("{} holds no process number", file.display()));
    };
    let done = |what: String| fs::remove_file(&file).map(|()| what).map_err(|e| format!("{}: {e}", file.display()));
    match command_line(pid) {
        None => return done(format!("{name} ({pid}) had ended")),
        Some(a) if !ours(&a, dir) && !ending(&a) => return done(format!("{name} had ended: {pid} is another program's now, and was left alone")),
        Some(_) => {}
    }
    // SAFETY: a plain system call. The process leads its own group, which `spawn` made, and was just seen to be one of this localnet's.
    let send = |signal: i32| unsafe { libc::kill(-pid, signal) == 0 || libc::kill(pid, signal) == 0 };
    if !send(signal) && command_line(pid).is_some() {
        return Err(format!("{name} ({pid}): {}", std::io::Error::last_os_error()));
    }
    let gone = |within: Duration| {
        let begun = Instant::now();
        while command_line(pid).is_some_and(|a| ours(&a, dir) || ending(&a)) {
            if begun.elapsed() > within {
                return false;
            }
            std::thread::sleep(Duration::from_millis(20));
        }
        true
    };
    if gone(ENDS_WITHIN) {
        return done(format!("{name} ({pid}) stopped"));
    }
    send(libc::SIGKILL);
    if gone(ENDS_WITHIN) { done(format!("{name} ({pid}) did not stop within {ENDS_WITHIN:?} and was killed")) } else { Err(format!("{name} ({pid}) does not end")) }
}

/// Make a network in `o.dir`, unless `keygen` has, and start L1 and every node of it. On a cluster, the nodes that run already are left as they are. When this returns they all
/// answer; on an error none that it started is left running.
pub fn localnet_up(o: &LocalnetOptions) -> Result<LocalnetHandle, String> {
    localnet_up_with_directory_limit(o, DIRECTORY_TIMEOUT)
}

/// Like localnet_up, allowing a longer total directory startup only for
/// time spent waiting on a known, certified setup batch to settle locally.
/// The registration, replication and liveness checks are unchanged.
pub fn localnet_up_with_directory_limit(o: &LocalnetOptions, limit: Duration) -> Result<LocalnetHandle, String> {
    // As `run_cli` does, for whoever calls this without it, as a test: the thread that deals the keys would be pinned to one core, and every node that it starts is where it is. A caller that has
    // computed on this thread before is pinned already, and does that on another.
    dsig_field::par::configure(None, false);
    // Validate an explicit `--program` path before creating any files or directories.
    let explicit_program = o.program.as_deref().map(canonical).transpose()?;
    let binary = match o.binary.clone().or_else(|| std::env::var_os("SOLANA_SQUARED_BIN").map(PathBuf::from)) {
        Some(b) => canonical(&b)?,
        None => std::env::current_exe().map_err(|e| format!("this program's path: {e}"))?,
    };
    fs::create_dir_all(&o.dir).map_err(|e| format!("{}: {e}", o.dir.display()))?;
    let dir = canonical(&o.dir)?;
    if !o.on_cluster && (dir.join("wal").exists() || dir.join("localnet.json").exists()) {
        return Err(format!(
            "{} has a localnet, or has had one. Its L1 keeps nothing on disk and ends with it, and the nodes' logs are of that one: stop it with `localnet down` if it runs, and use a new directory. \
             A network that goes on after a stop has its vault on a cluster, which may be a `solana-test-validator` of this machine: docs/guide/localnet.md",
            dir.display()
        ));
    }
    let network = dir.join("network.toml");
    if !network.exists() {
        if o.on_cluster {
            return Err(format!("{} has no network: `keygen` makes it, and `bootstrap` opens its vault", dir.display()));
        }
        // The counter's program was built to name the bridge at an address of its own.
        // Ledgers running Solana programs need the `claims` room (which carries Solana writes).
        let (programs, program_id, execution) = match &o.layers {
            Some(so) => (
                vec![ProgramEntry { address_hex: hex::encode([0xC0; 32]), elf_hex: hex::encode(fs::read(so).map_err(|e| format!("{}: {e}", so.display()))?) }],
                Some([97; 32]),
                if o.execution == L1ExecutionKind::in_room(ROOM) { L1ExecutionKind::in_room("claims") } else { o.execution.clone() },
            ),
            None => (o.programs.clone(), o.program_id, o.execution.clone()),
        };
        let (custody, execution) = custody_from_env(execution)?;
        let execution = execution.with_programs(!programs.is_empty())?;
        let made = KeygenOptions::new(&dir);
        // An amount of a token crosses by the custody vault's queue, and a custody vault is pinned by its circuit.
        if !o.bridged_mints.is_empty() && !custody {
            return Err("--bridge-mint needs SOLANA_SQUARED_BATCH_CIRCUIT".into());
        }
        generate_cluster_configs(&KeygenOptions {
            custody,
            name: o.name.clone().unwrap_or(made.name.clone()),
            public_url: o.public_url.clone(),
            committee_size: o.committee_size,
            fault_bound: o.fault_bound,
            provers: o.provers,
            base_port: o.base_port,
            gpu: o.gpu,
            execution,
            programs,
            program_id,
            trampoline_program_id: o.trampoline_program_id,
            relays: o.relays,
            layers: o.layers.is_some(),
            bridged_mints: o.bridged_mints.clone(),
            credentials: o.credentials || o.demo_cohort,
            // An agent's moves are shown by proofs in a root (`SovereignBook`).
            agent_lamports: o.agent_lamports,
            beacon_depth: crate::beacon::DEPTH,
            explorer: o.producers.len() <= WITH_EXPLORER,
            producers: o.producers.clone(),
            two_gear: true,
            slot_orders: o.slot_orders,
            lattice_tibe: o.lattice_tibe,
            no_lattice_tibe: o.no_lattice_tibe,
            seats: o.seats,
            lease_slots: own_lease(&o.producers, o.slot_len),
            slot_len: o.slot_len,
            max_seqs: o.max_seqs,
            pool: o.pool,
            tickets: TICKETS,
            directory_lease: o.directory_lease.clone(),
            demo_cohort: o.demo_cohort,
            demo_dealer: o.demo_dealer,
            bearer_feeds: o.bearer_feeds.clone(),
            chains: o.chains.clone(),
            relayer: o.relayer.clone(),
            forced_fee: o.forced_fee,
            ..made
        })?;
    }
    let manifest = NetworkManifest::load(&network)?;
    // A custody network uses Lean's `vault_node.so` unless `--program` explicitly overrides it;
    // ignore `$SOLANA_SQUARED_SBF_SO`, which names the Rust per-leg vault, and note that clearly.
    let program = match explicit_program {
        Some(p) => Some(p),
        None => match std::env::var_os("SOLANA_SQUARED_SBF_SO").filter(|s| !s.is_empty()) {
            Some(env_so) if manifest.custody.is_some() => {
                eprintln!(
                    "note: ignoring SOLANA_SQUARED_SBF_SO ({}) on a custody network; using Lean's vault_node.so (pass --program to override)",
                    Path::new(&env_so).display()
                );
                None
            }
            Some(env_so) => Some(canonical(&PathBuf::from(env_so))?),
            None => None,
        },
    };
    // Before anything runs: no node of this program would.
    manifest.step_chain()?;
    let word = |p: &Path| p.to_string_lossy().into_owned();
    let process = |name: String, url: String, args: Vec<String>| LocalProcess { name, url, binary: binary.clone(), args };
    let mut processes = vec![];
    if !o.on_cluster {
        let l1_addr = manifest.l1_rpc_url.strip_prefix("http://127.0.0.1:").map(|port| format!("127.0.0.1:{}", port.trim_end_matches('/')));
        let l1_addr = l1_addr.ok_or_else(|| format!("this network's L1 is {}: start its nodes with --on-cluster", manifest.l1_rpc_url))?;
        // Said here, before anything runs, when no program will do.
        crate::vault_program::of(&manifest, program.as_deref())?;
        let mut args = ["l1-server", "--bind-addr", &l1_addr, "--manifest", &word(&network), "--bootstrap-keys-dir", &word(&dir.join("keys"))].map(String::from).to_vec();
        args.extend(program.iter().flat_map(|p| ["--program".into(), word(p)]));
        processes.push(process(L1_SERVER.into(), format!("http://{l1_addr}"), args));
    }
    let provers = (0..).take_while(|j| dir.join(format!("prover-{j}.toml")).exists()).count() as u32;
    let mut faucet = None;
    for (role, index) in nodes(manifest.members.len() as u32, provers, manifest.producers.as_ref().map_or(1, |p| p.list.len() as u32)) {
        let name = node_name(role, index);
        let path = dir.join(format!("{name}.toml"));
        let config = RoleConfig::load(&path)?;
        faucet = faucet.or(config.credentials.and_then(|c| c.faucet));
        processes.push(process(name, format!("http://{}", config.bind_addr), vec!["node".into(), "--config".into(), word(&path)]));
    }
    // All on this machine, so they hide nothing here: they show the way that a deployment has over three.
    if let Some(p) = manifest.relays.as_ref().filter(|_| dir.join("keys").join(FIRST_RELAY).exists()) {
        let relay = |name: &str, key: &str, at: &str, next: &str, from: &[&str]| {
            let key = word(&dir.join("keys").join(key));
            let args = ["onion-relay", "--key-file", &key, "--bind-addr", at, "--next", next].into_iter().chain(from.iter().copied());
            process(name.into(), format!("{TCP}{at}"), args.map(String::from).collect())
        };
        processes.push(relay("relay-second", SECOND_RELAY, &p.second.addr, &p.door.addr, &["--ingress-key", &p.first.key_hex]));
        processes.push(relay("relay-first", FIRST_RELAY, &p.first.addr, &p.second.addr, &[]));
    }
    if let Some(url) = &manifest.layers_url {
        let key = dir.join("keys").join("layers.key");
        if !key.exists() {
            write_secret_0600(&key, &fresh_secret()?)?;
        }
        let at = url.trim_start_matches("http://");
        processes.push(process(LAYERS.into(), url.clone(), ["layers", "--network", &word(&network), "--key-file", &word(&key), "--bind-addr", at].map(String::from).to_vec()));
    }
    if let Some(url) = &manifest.explorer_url {
        let at = url.trim_start_matches("http://");
        processes.push(process(EXPLORER.into(), url.clone(), ["explorer", "--network", &word(&network), "--data", &word(&dir.join("explorer")), "--bind-addr", at].map(String::from).to_vec()));
    }
    let faucet_key = dir.join("keys").join("credential-faucet.key");
    // On a cluster nobody gives it lamports, and whoever runs the network starts it.
    if let Some(url) = faucet.filter(|_| !o.on_cluster) {
        if !faucet_key.exists() {
            write_secret_0600(&faucet_key, &fresh_secret()?)?;
        }
        let at = url.trim_start_matches("http://");
        let args = ["faucet", "--network", &word(&network), "--key-file", &word(&faucet_key), "--ledger", &word(&dir.join("claims-paid")), "--bind-addr", at, "--here", &CLAIM_PAYS.to_string(), "--above", "0", "--daily", &CLAIMS_A_DAY.to_string()];
        processes.push(process(FAUCET.into(), url.clone(), args.map(String::from).to_vec()));
    }
    if o.demo_cohort {
        let args = [
            "hunt-bounties",
            "--network",
            &word(&network),
            "--node",
            &manifest.light_client_url,
            "--finder",
            &manifest.finder_pubkey_hex,
            "--every",
            "5",
        ]
        .map(String::from)
        .to_vec();
        processes.push(process(BOUNTY_HUNTER.into(), format!("{WORKER}{BOUNTY_HUNTER}"), args));
    }
    if o.on_cluster {
        // Nodes would wait for a vault that nobody has opened. Where L1 does not answer, they wait for it as they do when it goes away.
        let l1 = SolanaRpcL1Client::from_manifest(&manifest, None, None)?;
        if let Ok(None) = l1.account(&l1.vault()) {
            return Err(format!("there is no vault {} on the Solana at {}: `solana-squared bootstrap --dir {}` opens it", l1.vault(), manifest.l1_rpc_url, dir.display()));
        }
    }
    let runs = |p: &LocalProcess| read_pid(&pid_file(&dir, &p.name)).and_then(command_line).is_some_and(|a| ours(&a, &dir));
    let run_already: Vec<String> = processes.iter().filter(|p| runs(p)).map(|p| p.name.clone()).collect();
    // A port that is taken would answer for the process that wanted it.
    for p in processes.iter().filter(|p| !run_already.contains(&p.name) && !p.url.starts_with(WORKER)) {
        let addr = p.url.trim_start_matches("http://").trim_start_matches(TCP);
        std::net::TcpListener::bind(addr).map_err(|e| format!("{} cannot listen at {addr}: {e}", p.name))?;
    }
    for sub in ["pids", "logs"] {
        fs::create_dir_all(dir.join(sub)).map_err(|e| format!("{}: {e}", dir.display()))?;
    }
    let text = serde_json::to_vec_pretty(&processes).map_err(|e| e.to_string())?;
    fs::write(dir.join("localnet.json"), text).map_err(|e| format!("{}: {e}", dir.display()))?;
    let net = LocalnetHandle { dir, manifest, processes };
    let started = (|| {
        // The L1 that the nodes look at first, where it is one of them.
        let (l1, nodes): (Vec<_>, Vec<_>) = net.processes.iter().filter(|p| !run_already.contains(&p.name)).partition(|p| p.name == L1_SERVER);
        for p in l1 {
            net.spawn(p)?;
            net.wait_healthy(&[&p.name])?;
        }
        // What shows the layers asks the nodes at once, and so does the explorer and bounty hunter.
        let (last, nodes): (Vec<_>, Vec<_>) = nodes.into_iter().partition(|p| [LAYERS, EXPLORER, FAUCET, BOUNTY_HUNTER].contains(&p.name.as_str()));
        nodes.iter().try_for_each(|p| net.spawn(p))?;
        net.wait_healthy(&nodes.iter().map(|p| p.name.as_str()).collect::<Vec<_>>())?;
        if last.iter().any(|p| p.name == FAUCET) {
            let me = crate::config::load_ed25519_signing_key(&faucet_key)?.verifying_key().to_bytes().into();
            let l1 = SolanaRpcL1Client::from_manifest(&net.manifest, Some(&faucet_key), None)?;
            if l1.balance(&me)? < FAUCET_HAS / 2 {
                l1.airdrop_rpc(&me, FAUCET_HAS)?;
            }
        } else if !o.on_cluster && net.dir.join("keys/faucet.key").is_file() {
            let pub_faucet = net.dir.join("keys/faucet.key");
            let me = crate::config::load_ed25519_signing_key(&pub_faucet)?.verifying_key().to_bytes().into();
            let l1 = SolanaRpcL1Client::from_manifest(&net.manifest, Some(&pub_faucet), None)?;
            if l1.balance(&me)? < FAUCET_HAS / 2 {
                l1.airdrop_rpc(&me, FAUCET_HAS)?;
            }
        }
        // Layers deposits and opens the child before it answers /health. Let the
        // directory settle first so those batches do not become setup prerequisites.
        // Only new processes are in last. Keep watching a layers process already up.
        let (layers, last): (Vec<_>, Vec<_>) = last.into_iter().partition(|p| p.name == LAYERS);
        last.into_iter().try_for_each(|p| net.spawn(p))?;
        // The network is good without the explorer, which reads all there is before it answers.
        let wait_healthy = |pending: &[&LocalProcess]| {
            let running = net.processes.iter().filter(|p| p.name != EXPLORER && !pending.contains(p));
            net.wait_healthy(&running.map(|p| p.name.as_str()).collect::<Vec<_>>())
        };
        wait_healthy(&layers)?;
        if net.manifest.directory_toprf_key_commit_hex.is_some() && net.manifest.execution.program_calls() {
            await_directory(&net, &net.dir.join("keys/directory/setup.json"), provers, o.on_cluster, &layers, limit)?;
        }
        if !layers.is_empty() {
            layers.into_iter().try_for_each(|p| net.spawn(p))?;
            wait_healthy(&[])?;
        }
        Ok(())
    })();
    match started {
        Ok(()) => Ok(net),
        Err(e) => {
            let mine = net.processes.iter().map(|p| &p.name).filter(|n| !run_already.contains(n) && pid_file(&net.dir, n).exists());
            let left: Vec<String> = mine.filter_map(|n| end(&net.dir, n, libc::SIGTERM).err()).collect();
            if left.is_empty() { Err(e) } else { Err(format!("{e}\nand then: {}", left.join("\n"))) }
        }
    }
}

struct DealtDirectory {
    /// Members that have a seat, the first ones.
    seats: u32,
    toprf_key_commit: String,
    lease: crate::names::v2::Lease,
    receipt_roster: [u8; 32],
    /// The receipts that a name takes.
    threshold: u16,
}

/// Compute the 32-byte canonical digest of a certifying TOPRF committee's `DRGCER04`
/// ML-DSA-44 receipt-key roster (`step::chain(&[[t, N, 0, 0], ts12_32(rk_0)..ts12_32(rk_9)])`).
/// Returns `None` when `!params.certifies()`.
pub fn directory_receipt_roster(params: &oblivious_naming::toprf::ToprfPublicParams) -> Option<[u8; 32]> {
    use dreggference_wire::mldsa44::MLDSA44_PK_LEN;
    use panzk_zkvm::solana_squared::step::chain;
    if !params.certifies() {
        return None;
    }
    let n = usize::from(params.total_seats());
    if n > oblivious_naming::toprf::TOPRF_MAX_SEATS {
        return None;
    }
    let bytes = params.to_bytes();
    const VECTOR_BYTES: usize = 12 * 256 * 8;
    let prefix = 20 + VECTOR_BYTES + params.subsets() * (2 + VECTOR_BYTES);
    let tail = bytes.get(prefix..)?;
    if tail.len() != n * MLDSA44_PK_LEN {
        return None;
    }
    let mut blocks = [[0u64; 4]; 11];
    blocks[0] = [u64::from(params.threshold()), u64::from(params.total_seats()), 0, 0];
    for (i, pk) in tail.chunks_exact(MLDSA44_PK_LEN).enumerate() {
        let mut out = [0u8; 32];
        dsig_field::keccak::turboshake256(pk, 0x1f, &mut out);
        blocks[i + 1] = std::array::from_fn(|j| u64::from_le_bytes(out[8 * j..8 * j + 8].try_into().unwrap()));
    }
    let root = chain(&blocks);
    Some(wide(&root)[..32].try_into().expect("32 bytes"))
}

/// The largest TOPRF committee of the first of `n` members, `f` of whom may fail, whose setup a transaction has room for: its seats, and how many answer a look-up. A seat has a share for every
/// set of `threshold - 1` others, so the setup grows with those. `None` where there are not two members to share a key.
fn directory_seats(n: u32, f: u32) -> Option<(u32, u16)> {
    const VECTOR: u64 = 2 + 12 * 256 * 8;
    let sets = |n: u64, k: u64| (0..k).fold(1u64, |c, i| c * (n - i) / (i + 1));
    (2..=n.min(oblivious_naming::toprf::TOPRF_MAX_SEATS as u32)).rev().find_map(|seats| {
        let threshold = seats.saturating_sub(f.min((seats - 1) / 3)).max(2);
        // Twice, as the setup has it in hex; and room for all else in it.
        (2 * (sets(seats.into(), u64::from(threshold) - 1) + 2) * VECTOR + (64 << 10) < oblivious_naming::MAX_TX_BYTES as u64).then_some((seats, threshold as u16))
    })
}

/// The committee that a look-up asks blind, its setup, and the lease that it certifies. A network of fewer than two members has none: its directory takes scoped names alone.
#[allow(clippy::too_many_arguments)]
fn deal_directory_committee(
    keys_dir: &Path,
    authority: [u8; 32],
    committee_size: u32,
    fault_bound: u32,
    ports: &Ports,
    explicit_lease: Option<crate::names::v2::Lease>,
    fresh: &impl Fn(&str) -> Result<[u8; 32], String>,
    secret: &impl Fn(&str) -> Result<[u8; 32], String>,
    public: &impl Fn(&[u8; 32]) -> [u8; 32],
) -> Result<Option<DealtDirectory>, String> {
    use oblivious_naming::toprf::{RateIssuer, ToprfCommitteeSetup};
    let Some((seats, threshold)) = directory_seats(committee_size, fault_bound) else { return Ok(None) };
    let (total_seats, epoch) = (seats as u16, DIRECTORY_EPOCH);
    let lease = match explicit_lease {
        Some(lease) => lease,
        None => crate::names::v2::Lease {
            treasury: public(&secret("directory-treasury.key")?),
            lamports: DIRECTORY_LEASE_LAMPORTS,
            slots: DIRECTORY_LEASE_SLOTS,
            grace_slots: DIRECTORY_LEASE_GRACE_SLOTS,
        },
    };
    if lease.treasury == [0; 32]
        || lease.lamports < crate::names::v2::MIN_DIRECTORY_LEASE_LAMPORTS
        || lease.slots == 0
    {
        return Err(format!(
            "a directory's lease requires a non-zero treasury, fee >= {} lamports (L1 exit rent floor), and positive term slots",
            crate::names::v2::MIN_DIRECTORY_LEASE_LAMPORTS
        ));
    }
    let seed = zeroize::Zeroizing::new(fresh("directory TOPRF committee")?);
    let committee = ToprfCommitteeSetup::deal_deterministic(epoch, threshold, total_seats, &seed)
        .map_err(|e| format!("directory TOPRF deal: {e:?}"))?;
    let receipt_roster = directory_receipt_roster(&committee.public)
        .ok_or("dealt directory TOPRF committee does not certify global receipts")?;
    let rate_key = zeroize::Zeroizing::new(fresh("directory rate issuer")?);
    let issuer_pin = RateIssuer::new(*rate_key).issuer_pin();
    let quorum: Vec<u16> = (0..total_seats).collect();
    let rate_json = serde_json::json!({ "issuer": issuer_pin, "quorum": quorum }).to_string();
    let params_bytes = committee.public.to_bytes();
    let pin = *committee.public.key_commit();
    let toprf_key_commit = hex::encode(pin);
    let setup = crate::names::v2::Setup {
        authority,
        lease: Some(lease.clone()),
        web: None,
        toprf_key_commit: toprf_key_commit.clone(),
        params: hex::encode(&params_bytes),
        threshold: 0,
        schedules: vec![],
    };
    let probe = crate::names::v2::Op::Configure {
        setup: setup.clone(),
        signature: hex::encode([0u8; 64]),
    };
    let encoded_len = probe.encode().len();
    if encoded_len > oblivious_naming::MAX_TX_BYTES {
        return Err(format!(
            "directory Op::Configure ({encoded_len} bytes) exceeds MAX_TX_BYTES ({}) for {threshold}-of-{total_seats} TOPRF committee",
            oblivious_naming::MAX_TX_BYTES
        ));
    }
    let tmp = tempfile::Builder::new().prefix(".directory-").tempdir_in(keys_dir).map_err(|e| format!("directory tempdir: {e}"))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).map_err(|e| format!("directory perms: {e}"))?;
    }
    write_secret_0600(tmp.path().join("rate.key"), &rate_key)?;
    for (i, seat) in committee.seats.iter().enumerate() {
        let at = tmp.path().join(i.to_string()).join("names-v2");
        let mut priv_bytes = seat.export_private();
        let wrote = write_private(&at.join("seat.bin"), &priv_bytes);
        priv_bytes.fill(0);
        wrote?;
        write_private(&at.join("params.bin"), &params_bytes)?;
        write_private(&at.join("committee.pin"), &pin)?;
        write_private(&at.join("rate.json"), rate_json.as_bytes())?;
        write_private(&at.join("spent.bin"), &[])?;
    }
    let routes: Vec<String> = (0..seats)
        .map(|i| format!("http://127.0.0.1:{}", ports.of(RoleKind::Committee, i)))
        .collect();
    let gw = tmp.path().join("gateway").join("names-v2");
    write_private(&gw.join("seats.json"), &serde_json::to_vec(&routes).map_err(|e| e.to_string())?)?;
    write_private(&gw.join("params.bin"), &params_bytes)?;
    write_private(&gw.join("committee.pin"), &pin)?;
    write_secret_0600(gw.join("rate.key"), &rate_key)?;
    write_private(&tmp.path().join("setup.json"), &serde_json::to_vec(&setup).map_err(|e| e.to_string())?)?;
    let dest = keys_dir.join("directory");
    fs::rename(tmp.path(), &dest).map_err(|e| format!("{}: {e}", dest.display()))?;
    Ok(Some(DealtDirectory { seats, toprf_key_commit, lease, receipt_roster, threshold }))
}

const DIRECTORY_TIMEOUT: Duration = Duration::from_secs(360);

// Grant only the actual wait for settlement, bounded from the start of
// setup. Never restart a timer when /status changes or becomes unavailable.
fn directory_budget(elapsed: Duration, start: Option<Duration>, settled: Option<Duration>, limit: Duration) -> Duration {
    let wait = start.map_or(Duration::ZERO, |at| settled.unwrap_or(elapsed).saturating_sub(at));
    DIRECTORY_TIMEOUT.saturating_add(wait).min(limit.max(DIRECTORY_TIMEOUT))
}

fn await_directory(
    net: &LocalnetHandle, setup_path: &Path, provers: u32, on_cluster: bool, pending_layers: &[&LocalProcess], limit: Duration,
) -> Result<(), String> {
    let raw = fs::read(setup_path).map_err(|e| format!("{}: {e}", setup_path.display()))?;
    let setup: crate::names::v2::Setup = serde_json::from_slice(&raw)
        .map_err(|e| format!("{}: {e}", setup_path.display()))?;
    if setup.authority != net.manifest.authority_pubkey()? {
        return Err("directory setup authority differs from network manifest".into());
    }
    let Some(lease) = &setup.lease else {
        return Err("directory setup is missing its priced lease".into());
    };
    if lease.treasury == [0; 32] || lease.lamports == 0 || lease.slots == 0 {
        return Err("directory setup has an invalid lease".into());
    }
    let params = setup.committee()?.ok_or("directory setup has no TOPRF committee")?;
    if !params.certifies() {
        return Err("directory setup TOPRF committee does not certify receipts".into());
    }
    crate::names::v2::ManifestPins::from_manifest(&net.manifest)?.check(&setup)?;
    let poll_agent = ureq::AgentBuilder::new().timeout(Duration::from_secs(5)).build();
    let (mut proof_start, mut settled) = (None, None);
    let begun = Instant::now();
    let check_alive = || -> Result<(), String> {
        for p in &net.processes {
            if p.name == EXPLORER || p.url.starts_with(WORKER) || pending_layers.contains(&p) {
                continue;
            }
            if net.pid(&p.name).and_then(command_line).is_none() {
                return Err(format!("{} ended while the directory was set up:\n{}", p.name, log_tail(&net.dir, &p.name)));
            }
        }
        Ok(())
    };
    let configured_at = |url: &str| -> Result<Option<u64>, String> {
        let Ok(resp) = poll_agent.get(&format!("{url}/names")).call() else { return Ok(None) };
        let Ok(v) = resp.into_json::<serde_json::Value>() else { return Ok(None) };
        let ok = &v["ok"];
        let v2 = &ok["v2"];
        if v2.is_null() || ok["account"].is_null() {
            return Ok(None);
        }
        if v2["toprfKeyCommit"].as_str() != Some(setup.toprf_key_commit.as_str()) {
            return Err(format!("refusing to replace another directory configured at {url}"));
        }
        // Use the batch of this very account proof. A later /status can be
        // ahead of it, and a failed status read is no evidence for batch zero.
        Ok(ok["account"]["seq"].as_str().and_then(|s| s.parse().ok()))
    };
    let params_ready_at = |url: &str| -> bool {
        let Ok(resp) = poll_agent.get(&format!("{url}/names/v2/params")).call() else { return false };
        let Ok(v) = resp.into_json::<serde_json::Value>() else { return false };
        v["ok"]["params"].as_str().is_some_and(|s| !s.is_empty())
            && v["ok"]["seats"].as_array().is_some_and(|a| a.len() == usize::from(params.total_seats()))
    };

    let seq_url = net.manifest.sequencer_url.trim_end_matches('/');
    let lc_url = net.manifest.light_client_url.trim_end_matches('/');
    let l1_next = || -> Option<u64> {
        let resp = poll_agent.get(&format!("{seq_url}/status")).call().ok()?;
        resp.into_json::<serde_json::Value>().ok()?["ok"]["l1_seq"].as_u64()
    };
    let mut configured = None;
    loop {
        check_alive()?;
        if configured.is_none() {
            configured = configured_at(seq_url)?;
        }
        let target = configured.filter(|_| provers > 0 || on_cluster);
        let next = target.and_then(|_| l1_next());
        if !on_cluster && limit > DIRECTORY_TIMEOUT {
            if let (Some(seq), Some(next)) = (target, next) {
                let elapsed = begun.elapsed();
                if next <= seq && proof_start.is_none() && elapsed <= DIRECTORY_TIMEOUT {
                    eprintln!("directory ready by batch {seq} after {elapsed:.1?}, waiting for L1 from {next}");
                    proof_start = Some(elapsed);
                } else if next > seq && settled.is_none() {
                    settled = Some(elapsed);
                    eprintln!("directory batch {seq} settled after {elapsed:.1?}, L1 wait {:.1?}",
                        elapsed.saturating_sub(proof_start.unwrap_or(elapsed)));
                }
            }
        }
        let waiting_for = match configured {
            None => "the sequencer to certify setup",
            Some(seq) if target.is_some() && next.is_none_or(|n| n <= seq) => "L1 settlement",
            Some(_) if configured_at(lc_url)?.is_none() => "light-client replication",
            Some(_) if !params_ready_at(lc_url) => "light-client directory parameters",
            Some(_) => {
                let mut missing = None;
                for m in &net.manifest.members {
                    if configured_at(m.endpoint.trim_end_matches('/'))?.is_none() {
                        missing = Some(m.endpoint.as_str());
                        break;
                    }
                }
                let Some(endpoint) = missing else { return Ok(()) };
                endpoint
            }
        };
        let elapsed = begun.elapsed();
        if elapsed > directory_budget(elapsed, proof_start, settled, limit) {
            // What its own sequencer says it waits for, and who works on that.
            let status = poll_agent.get(&format!("{seq_url}/status")).call().ok().and_then(|r| r.into_json::<serde_json::Value>().ok()).unwrap_or_default();
            let provers = (0..provers).map(|j| node_name(RoleKind::Prover, j));
            let logs = ["sequencer".into(), "light-client".into()].into_iter().chain(provers).map(|n| format!("--- {n} ---\n{}", log_tail(&net.dir, &n)));
            return Err(format!(
                "timed out after {elapsed:.1?} waiting for the directory's setup (by batch {configured:?}) at {waiting_for}; the sequencer waits for {}, and its provers are at {}:\n{}",
                status["ok"]["standing"], status["ok"]["proving"],
                logs.collect::<Vec<_>>().join("\n"),
            ));
        }
        std::thread::sleep(Duration::from_millis(100));
    }
}

/// Which processes of the localnet in `dir` run and can do their work, and what they say of themselves.
pub fn localnet_status(dir: &Path) -> Result<Vec<ProcessStatus>, String> {
    let (dir, agent) = (canonical(dir)?, agent());
    let of = |p: LocalProcess| {
        let pid = read_pid(&pid_file(&dir, &p.name));
        let alive = pid.and_then(command_line).is_some_and(|a| ours(&a, &dir));
        let telemetry = || agent.get(&format!("{}/status", p.url)).call().ok()?.into_json().ok();
        let is = if alive { ready(&agent, &p.url) } else { Err(None) };
        ProcessStatus { alive, healthy: is.is_ok(), why: is.err().flatten(), telemetry: if alive { telemetry() } else { None }, pid, name: p.name, url: p.url }
    };
    Ok(processes_of(&dir)?.into_iter().map(of).collect())
}

/// Stop every process whose number is under `<dir>/pids`, the nodes before the L1 they write to: what was done about each.
pub fn localnet_down(dir: &Path) -> Result<Vec<String>, String> {
    let dir = canonical(dir)?;
    let mut names: Vec<String> = match fs::read_dir(dir.join("pids")) {
        Ok(files) => files.flatten().filter_map(|f| Some(f.file_name().to_str()?.strip_suffix(".pid")?.to_owned())).collect(),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Vec::new(),
        Err(e) => return Err(format!("{}: {e}", dir.display())),
    };
    names.sort_by_key(|n| (n == L1_SERVER, n.clone()));
    // One that does not end keeps none of the others running.
    let (done, left): (Vec<_>, Vec<_>) = names.iter().map(|n| end(&dir, n, libc::SIGTERM)).partition(Result::is_ok);
    let words = |l: Vec<Result<String, String>>| l.into_iter().map(|r| r.unwrap_or_else(|e| e)).collect::<Vec<_>>();
    if left.is_empty() { Ok(words(done)) } else { Err(words(left).join("\n")) }
}

#[cfg(test)]
#[path = "cli_tests.rs"]
mod tests;

#[cfg(test)]
include!("../../solana-squared-node/src/dispatch.rs");
