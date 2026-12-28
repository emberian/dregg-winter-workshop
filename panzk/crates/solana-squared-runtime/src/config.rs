// SPDX-License-Identifier: AGPL-3.0-or-later
//! Clean TOML configuration schemas (`network.toml`, per-role `*.toml`, bare-metal `cluster.toml`),
//! `0600` keypair/secret file I/O, and `Solana² Cipherclerk` `/network` JSON projection.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use clap::ValueEnum;
use dsig_binfield::BinZkProfile;
use dsig_solana_wire::ledger_name;
use dsig_solana_wire::bridge_vault::{HANDOFF_BODY, HANDOFF_BYTES, HANDOFF_TAG, Handoff};
use ed25519_dalek::SigningKey;
use panzk_zkvm::solana_squared::blind_seq::Registration;
use panzk_zkvm::solana_squared::economics::{Prices, Risk};
use panzk_zkvm::sbpf_zk_exec::cpi::{Program, Programs, RENT, Reserved};
use panzk_zkvm::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID;
use panzk_zkvm::solana_squared::evidence::{Chain, StepChain, World};
use panzk_zkvm::solana_squared::solana_key;
use panzk_zkvm::solana_squared::step::{self, Root, wide};
use serde::{Deserialize, Serialize};
use solana_keypair::Keypair;

use crate::purse::PurseToml;
use crate::terms::Shares;

/// Composable node role selectable via `--role` or `role.toml`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize, ValueEnum)]
#[serde(rename_all = "kebab-case")]
pub enum RoleKind {
    Sequencer,
    Committee,
    Prover,
    Watchtower,
    LightClient,
}

impl RoleKind {
    pub fn as_str(&self) -> &'static str {
        match self {
            RoleKind::Sequencer => "sequencer",
            RoleKind::Committee => "committee",
            RoleKind::Prover => "prover",
            RoleKind::Watchtower => "watchtower",
            RoleKind::LightClient => "light-client",
        }
    }
}

/// Input to key generation. A room whose keys still need deriving cannot go into a manifest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KeygenRoom {
    Derive(String),
    Pinned(L1ExecutionKind),
}

/// How L1 validates settled batches for this vault (`bridge_vault::V_EXECUTION`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "mode", rename_all = "kebab-case")]
pub enum L1ExecutionKind {
    /// L1 verifies transparent `SemVm` proofs over `GF(2^192)` (`CHECK_*`) and establishes claims (`CLAIMS_*`).
    L1ZkProof {
        /// The room of a batch that settles alone, and the digest of its sealed key in hex: `<room>:<digest>`.
        room: String,
        /// The digest of the sealed key of roots, under which L1 takes one proof of the proofs of many batches ([`crate::core::root_key`]). A network without one settles batch after batch.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        root: Option<String>,
        /// The digest of the keys of folds and closings in hex ([`panzk_zkvm::solana_squared::step::fold::Keys::digest`]), which the root's program has as a constant and the key of a ledger inside this one names.
        /// Present with `root`, or on its own for a custody span.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        tree: Option<String>,
        /// The digest of the sealed key of closings that L1 checks themselves ([`crate::core::closing_key`]): a batch whose claims fit one has no root over it. Only with `root`, by which
        /// the others settle, and `tree`. The vault's name has it, so a network that began without one has none.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        closing: Option<String>,
    },
}

impl KeygenRoom {
    /// Program runs require a custody span. Only the plain custody request changes room.
    pub(crate) fn with_programs(self, any: bool) -> Result<Self, String> {
        if any && let Self::Pinned(L1ExecutionKind::L1ZkProof { room, root: None, tree: None, closing: None }) = &self
            && let Some(pin) = room.strip_prefix("custody:")
        {
            return L1ExecutionKind::custody_span_of(pin).map(Self::Pinned);
        }
        Ok(self)
    }
}

impl L1ExecutionKind {
    /// A new custody network names its last-proof circuit before the seats make their keys.
    pub(crate) fn custody_room(&self) -> bool {
        matches!(self, Self::L1ZkProof { room, root: None, tree: None, closing: None } if room.starts_with("custody:")) || self.custody_span()
    }

    /// Of a custody network whose last proof takes in one closed proof of its batches, under the keys that `tree` names.
    /// Only there the runs of Solana programs are proved to the vault.
    pub(crate) fn custody_span(&self) -> bool {
        matches!(self, Self::L1ZkProof { room, root: None, tree: Some(_), closing: None } if room.starts_with("custody-span:"))
    }

    /// Of a custody vault that takes the span proof of the circuit `pin`, in hex, over the proofs that this program makes.
    pub fn custody_span_of(pin: &str) -> Result<Self, String> {
        let pin = decode_hex_exact::<32>("the span proof's circuit", pin)?;
        let tree = hex::encode(crate::book::address_of(&crate::core::tree_keys()?.digest()));
        Ok(Self::L1ZkProof { room: format!("custody-span:{}", hex::encode(pin)), root: None, tree: Some(tree), closing: None })
    }

    /// Request a room for keygen. A caller that supplies the key digest already pins that room alone.
    /// Use [`Self::single`] for a manifest with a known single key.
    pub fn in_room(room: impl Into<String>) -> KeygenRoom {
        let room = room.into();
        if room.contains(':') {
            KeygenRoom::Pinned(Self::L1ZkProof { room, root: None, tree: None, closing: None })
        } else {
            KeygenRoom::Derive(room)
        }
    }

    /// A vault that accepts just this sealed key.
    pub fn single(room: &str, key: [u8; 32]) -> Self {
        Self::L1ZkProof { room: format!("{room}:{}", hex::encode(key)), root: None, tree: None, closing: None }
    }

    /// The same check for supplied keygen pins and every decoded network manifest.
    /// An ordinary vault can also accept roots. Its proof key and the tree it verifies go together.
    pub(crate) fn validate_pins(&self) -> Result<(), String> {
        self.keys()?;
        self.tree()?;
        let Self::L1ZkProof { room, root, tree, closing } = self;
        if closing.is_some() && (root.is_none() || tree.is_none()) {
            return Err("execution.closing requires execution.root and execution.tree".into());
        }
        match (crate::l1::room_name(room), root, tree) {
            ("", _, _) => Err("execution.room needs a room name".into()),
            (_, Some(_), None) => Err("a root proof requires both execution.root and execution.tree".into()),
            ("custody-span", None, Some(_)) => Ok(()),
            ("custody-span", _, _) => Err("a custody span requires just execution.tree beside its circuit".into()),
            ("custody", None, None) => Ok(()),
            ("custody", _, _) => Err("a custody circuit takes neither execution.root nor execution.tree".into()),
            (_, None, Some(_)) => Err("a tree without a root does not name this room's proofs".into()),
            _ => Ok(()),
        }
    }

    fn read_pins<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let pins = Self::deserialize(d)?;
        pins.validate_pins().map_err(serde::de::Error::custom)?;
        Ok(pins)
    }

    /// The digests of the sealed keys that the vault takes proofs under, in the order of its name.
    pub fn keys(&self) -> Result<Vec<[u8; 32]>, String> {
        let Self::L1ZkProof { room, root, closing, .. } = self;
        let (_, digest) = room.split_once(':').ok_or_else(|| {
            format!("execution.room {room:?} does not name its sealed key: write `<room>:<64 hex digits of the key's Keccak-256 digest>`")
        })?;
        let room = decode_hex_exact::<32>("execution.room key digest", digest)?;
        let root = root.as_ref().map(|r| decode_hex_exact("execution.root", r)).transpose()?;
        let closing = closing.as_ref().map(|k| decode_hex_exact("execution.closing", k)).transpose()?;
        Ok([room].into_iter().chain(root).chain(closing).collect())
    }

    /// The digest of the keys of folds and closings, where there are roots.
    pub fn tree(&self) -> Result<Option<step::Root>, String> {
        let Self::L1ZkProof { tree: Some(tree), .. } = self else { return Ok(None) };
        decode_hex_exact::<32>("execution.tree", tree).map(|b| Some(dsig_solana_wire::claim_run::dg(&b)))
    }

    /// Whether the proof that the vault takes can have the proofs of a batch's claims in it: a root's, and that of a custody span, are over closings under the keys that `tree` names.
    pub fn program_calls(&self) -> bool {
        matches!(self, Self::L1ZkProof { root: Some(_), tree: Some(_), .. }) || self.custody_span()
    }

    /// Whether a batch may settle here by its closing, with no root over it.
    pub fn takes_closings(&self) -> bool {
        matches!(self, Self::L1ZkProof { closing: Some(_), .. })
    }

    /// Whether batches settle here by roots too.
    pub fn takes_roots(&self) -> bool {
        matches!(self, Self::L1ZkProof { root: Some(_), .. })
    }
}

/// One committee member's public identity, network endpoint, and epoch-0 `pqtr-sched` registration.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MemberManifestEntry {
    pub index: u32,
    pub ed25519_pubkey_hex: String,
    pub endpoint: String,
    pub registration_hex: String,
    /// The member's key of the ledger's own one-time keys in the first epoch, where the committee's word is proved to the vault ([`crate::quorum_seat`]).
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub step_key_hex: String,
}

/// A mint of L1 that the ledger registers (`step::Batch::register_bridge`): its address, and its decimals, which are the mint's own.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BridgedMint {
    pub mint_hex: String,
    pub decimals: u8,
}

impl BridgedMint {
    pub fn of(mint: &[u8; 32], decimals: u8) -> Self {
        BridgedMint { mint_hex: hex::encode(mint), decimals }
    }

    /// Its address as the ledger has it.
    pub fn root(&self) -> Result<panzk_zkvm::solana_squared::step::Root, String> {
        Ok(dsig_solana_wire::claim_run::dg(&decode_hex_exact::<32>("bridged_mints", &self.mint_hex)?))
    }

    /// The id of its asset.
    pub fn asset(&self) -> Result<u64, String> {
        Ok(panzk_zkvm::solana_squared::step::l1_asset(&self.root()?, self.decimals))
    }
}

/// Genesis parameters for the public `ProofFission` pool, `ShieldedAmm` (`DRGPOOL5`) account, and devnet faucet.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenesisPoolConfig {
    /// The key that orders of the flow curve are encrypted to (`FlowEpochKey::to_bytes`). More than two thirds of the members open a sum of them together, each with its own
    /// [`RoleConfig::flow_secret_file`]. `None`: this network takes no such orders.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub flow_epoch_key_hex: Option<String>,
    /// The members' keys by which their shares of such a sum are checked (`FlowShareKeys::to_bytes`), for the batches of a window: a member proves each share it gives of one of them, and a
    /// share that is not proved counts for nothing when the members' silence is audited. `None`: this network's shares are signed and not proved.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub flow_share_keys_hex: Option<String>,
    /// When `true`, flow batches clear via the `(t, N)` zero-depth-leak clamped price-only MPC
    /// (`panzk_zkvm::solana_squared::flow_zero_leak`): seats keep Hint-MLWE decryptions strictly
    /// local, never publish 256-tick `flow_shares_hex`, and certify only `(p*, matched_lots, candidates)`.
    #[serde(default)]
    pub zero_leak_clearing: bool,
    pub pool_address_hex: String,
    pub notes_address_hex: String,
    pub faucet_pubkey_hex: String,
    pub usd_asset: u64,
    pub pool_fee_parts: u64,
    pub pool_lamports: u64,
    pub pool_tokens: u64,
    pub faucet_lamports: u64,
    pub faucet_tokens: u64,
    pub shielded_slack: [u64; 2],
    pub shielded_floor: u64,
    /// Slots of a nullifier epoch of the shielded account.
    #[serde(default = "default_epoch_slots")]
    pub epoch_slots: u64,
    /// Where the slab verifier program is on L1, and the least tier of the proof it checks for a note that leaves the vault once it is frozen: 1 or 2.
    pub exit_verifier_hex: String,
    pub exit_tier: u8,
    /// That program checks every spend and clearing, and L1 is shown each leg of the shielded account: where the vault settles by proofs and is no custody vault, which reads nothing but its
    /// statement.
    #[serde(default)]
    pub shown_to_l1: bool,
    /// The pool of public accounts, where L1 takes one proof of many: [`ProvedPoolConfig`].
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proved: Option<ProvedPoolConfig>,
}

/// A second pool, of the same token and terms, that trades with accounts under one-time keys. Its account's key names the shape of the proofs of its orders
/// ([`panzk_zkvm::solana_squared::fission_child`]), so the proof of a batch takes them in and L1 is shown nothing of them.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProvedPoolConfig {
    pub address_hex: String,
    /// The name of the shape ([`crate::core::proved_pool_shape`]).
    pub shape_hex: String,
    pub lamports: u64,
    pub tokens: u64,
}

impl GenesisPoolConfig {
    pub(crate) fn flow_key(&self) -> Result<Option<panzk_zkvm::solana_squared::flow_curve::FlowEpochKey>, String> {
        self.flow_epoch_key_hex.as_ref().map(|h| {
            let wire = hex::decode(h).map_err(|_| "invalid flow_epoch_key_hex")?;
            panzk_zkvm::solana_squared::flow_curve::FlowEpochKey::from_bytes(&wire).map_err(|e| format!("invalid flow epoch key: {e:?}"))
        }).transpose()
    }

    /// The keys by which the members' shares are checked: one for each seat of the flow key.
    pub(crate) fn flow_share_keys(&self) -> Result<Option<panzk_zkvm::solana_squared::flow_share_proof::FlowShareKeys>, String> {
        let Some(h) = &self.flow_share_keys_hex else { return Ok(None) };
        let wire = hex::decode(h).map_err(|_| "invalid flow_share_keys_hex")?;
        let keys = panzk_zkvm::solana_squared::flow_share_proof::FlowShareKeys::from_bytes(&wire).map_err(|e| format!("invalid flow share keys: {e:?}"))?;
        match self.flow_key()? {
            Some(k) if k.num_seats() == keys.keys.len() => Ok(Some(keys)),
            _ => Err("flow_share_keys_hex: not a key for each seat of the flow key".into()),
        }
    }

    /// What the network's first deposits are: the lamports of the faucet and of the pools, each at its address in the ledger.
    pub fn deposits(&self) -> Result<Vec<([u8; 50], u64)>, String> {
        let of = [(&self.faucet_pubkey_hex, self.faucet_lamports), (&self.pool_address_hex, self.pool_lamports)];
        of.into_iter().chain(self.proved.iter().map(|p| (&p.address_hex, p.lamports))).filter(|d| d.1 != 0).map(|(to, n)| Ok((solana_key(&decode_hex_exact("genesis_pool address", to)?), n))).collect()
    }

    /// How a note of the shielded account leaves when the vault is frozen.
    pub fn way_out(&self) -> Result<panzk_zkvm::solana_squared::shielded_note::WayOut, String> {
        let way = panzk_zkvm::solana_squared::shielded_note::WayOut::by(decode_hex_exact("exit_verifier_hex", &self.exit_verifier_hex)?, self.exit_tier);
        Ok(if self.shown_to_l1 { way.for_legs() } else { way })
    }
}

fn default_epoch_slots() -> u64 {
    16
}

/// A Solana program that the ledger runs: the one that is at this address on L1, with the same code, which nobody can change there.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProgramEntry {
    pub address_hex: String,
    /// The program's file as it is deployed, built for sBPF versions 0 through 3.
    pub elf_hex: String,
}

/// Shared cluster genesis and L1 anchor (`network.toml`), readable by all roles and wallets.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct NetworkManifest {
    pub name: String,
    pub program_id_hex: String,
    /// Stateless `trampoline.so` program ID on L1 (`SSQTRAMP` call-exits, zero self-CPI inside `vault_node.so`).
    #[serde(default)]
    pub trampoline_program_id_hex: String,
    /// The standalone stake program and external verifier of a proof vault.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub custody: Option<crate::l1::clean::Programs>,
    /// Active `roster_or_qax_root` 32-byte commitment pinned in `V_ROSTER_OR_QAX_ROOT` and `RootPublicFrame`.
    #[serde(default)]
    pub qax_roster_root_hex: String,
    pub vault_address_hex: String,
    pub authority_pubkey_hex: String,
    /// What the vault's address is made of beside the program and the authority. It is of the ledger's code ([`ledger_name::namespace`]), so the address names the step book, the profile and the
    /// programs, whatever L1 checks of the batches.
    pub namespace_hex: String,
    pub dregg_mint_hex: String,
    pub bond_account_hex: String,
    pub operator_tokens_hex: String,
    pub finder_tokens_hex: String,
    /// Who owns the account `finder_tokens_hex`, which a slash's bounty goes to.
    #[serde(default)]
    pub finder_pubkey_hex: String,
    /// Whose key `solana-squared faucet` pays with. It holds the test tokens that strangers stake. Empty: the network has none for them.
    #[serde(default)]
    pub faucet_pubkey_hex: String,
    /// Who sealed the key of the proofs on L1, the first to settle. Whoever else settles goes by that account and need not pay the rent of one. Empty: each seals its own.
    #[serde(default)]
    pub sealer_pubkey_hex: String,
    pub operator_pubkey_hex: String,
    /// The key the operator's wins of a slot are drawn with, 32 bytes. Empty for one that draws no slot.
    #[serde(default)]
    pub operator_vrf_hex: String,
    pub lease_slots: u64,
    pub unbond_slots: u64,
    pub min_bond: u64,
    /// Slots of L1 that one of the ledger's has.
    pub slot_len: u64,
    /// Slots past the lease without a settled batch after which anybody may freeze the vault for good.
    pub wind_slots: u64,
    pub ticket_bits: u8,
    pub max_rounds: u8,
    /// Batches of an epoch: a committee has keys for so many, and hands over to the next ([`crate::terms`]). With many producers no ticket is reserved and no committee hands over,
    /// so it bounds nothing ([`Self::shares`]).
    pub max_seqs_per_epoch: u64,
    /// Those of the first epoch, if it has another number of them.
    #[serde(default)]
    pub first_epoch_seqs: Option<u64>,
    /// The members sign the root of the state at every such number, and there it may be had whole ([`crate::again`]).
    #[serde(default = "whole_every")]
    pub whole_every: std::num::NonZeroU64,
    /// The tier of the network's proofs, by its name ([`profile_named`]).
    #[serde(deserialize_with = "a_profile")]
    pub profile: String,
    #[serde(deserialize_with = "L1ExecutionKind::read_pins")]
    pub execution: L1ExecutionKind,
    /// Full 156-byte `Handoff::to_bytes()` anchor in hex.
    pub handoff_hex: String,
    /// 50-byte `StepChain::digest()` in hex.
    pub chain_digest_hex: String,
    /// 32-byte `StepChain::instance()` in hex.
    pub step_instance_hex: String,
    pub l1_rpc_url: String,
    pub sequencer_url: String,
    pub light_client_url: String,
    /// Where wallets reach the light client from outside, if that is another address: `<url>/state` and the rest.
    #[serde(default)]
    pub public_url: Option<String>,
    /// Where a process that shows what goes on between layers listens ([`crate::layers`]), if there is one. The light client passes `/layers` on to it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub layers_url: Option<String>,
    /// Where the process with the index of an explorer listens ([`crate::explorer`]), if there is one. The light client passes `/explore` on to it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub explorer_url: Option<String>,
    /// The two relays by which wallets reach the light client without showing it their address, and who vouches for each ([`crate::onion::OnionRoute::of`]). `None`: the network has none.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub relays: Option<crate::onion::RelayPath>,
    /// Where watchtowers take gossiped promises. They need no address here to watch L1.
    #[serde(default)]
    pub watchtower_urls: Vec<String>,
    pub members: Vec<MemberManifestEntry>,
    #[serde(default)]
    pub genesis_pool: Option<GenesisPoolConfig>,
    /// The mints of L1 whose tokens have a balance here from the first batch on. Anybody may register another later ([`crate::wire::MempoolAction::BridgeMint`]).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub bridged_mints: Vec<BridgedMint>,
    /// The concentrated pool, the first order book and the hall of baskets. `None`: the network began without them.
    #[serde(default)]
    pub genesis_markets: Option<crate::markets::MarketsConfig>,
    /// The digest of the studio's key, which is of the RISC-V programs that draw its pieces. A node built with others refuses every state of this network. Empty: a manifest from before it was named.
    #[serde(default)]
    pub studio_key_hex: String,
    /// The issuer whose credentials the ledger's doors take, and what they ask. `None`: it has no such doors.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub genesis_credentials: Option<crate::doors::DoorsConfig>,
    /// Pinned 50-byte TOPRF committee commitment; when set, nodes refuse `Op::Configure` with any other commitment.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub directory_toprf_key_commit_hex: Option<String>,
    /// Pinned directory epoch; when non-zero, nodes refuse `Op::Configure` with any other TOPRF epoch.
    #[serde(default, skip_serializing_if = "is_zero_u64")]
    pub directory_epoch: u64,
    /// Pinned global-handle lease policy; when set, nodes refuse `Op::Configure` with any other lease, and `localnet up` configures the directory on startup.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub directory_lease: Option<crate::names::v2::Lease>,
    /// Pinned 32-byte digest of the certifying TOPRF receipt-key roster (`DRGCER04`); when set, nodes refuse `Op::Configure` whose committee roster differs.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub directory_receipt_roster_hex: Option<String>,
    /// The agent that nobody has the key of which the network begins with, if it begins with one.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub genesis_agent: Option<crate::agent::GenesisAgentConfig>,
    /// Where the draws of agents' episodes come from. `None`: a network from before it was named, where nobody makes an agent.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub agent_beacon: Option<crate::beacon::BeaconConfig>,
    /// The name of the shape of the proofs that show agents' moves, where the vault takes roots. It is in the agents' keys. Empty where no agent is.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub agent_shape_hex: String,
    /// The same of agents that think with a brain.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub agent_brain_shape_hex: String,
    /// `step::Ledger::to_snapshot_bytes()` in hex.
    pub genesis_ledger_hex: String,
    /// Accounts of those programs that the ledger begins with, without lamports: whoever starts the network deposits what they are to have.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub genesis_accounts: Vec<ProgramAccount>,
    /// The Solana programs the ledger runs. They are in its name: another list is another instance.
    #[serde(default)]
    pub programs: Vec<ProgramEntry>,
    /// The members' keys of slot encryption, whose registrations are in `slot-keys` beside this file. `None`: orders are sealed to reserved tickets.
    #[serde(default)]
    pub slot_keys: Option<crate::slots::SlotKeysConfig>,
    /// Digests of the two bound contract verifier descriptors (`[contract, contract-improve]`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub contract_shapes_hex: Option<[String; 2]>,
    /// Canonical `.zolean` Ratchet environment (`root[6]` + `depth`, 56 bytes hex) pinned by `provenContracts`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub contract_ratchet_hex: Option<String>,
    /// Compact erasure-free adaptive lattice threshold IBE master public key (`pqtr-c1`, `0` `.reg` files, unbounded batches).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tibe_master_pk: Option<crate::tibe::TibeMasterPkConfig>,
    /// The members' keys of the tickets that are used once. `None`: this network takes no envelopes under them.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ticket_slab: Option<crate::tickets::SlabConfig>,
    /// The members' keys of the windows of L1's clock that sealed entries of its queue are sealed to in the first epoch, where the vault takes such entries.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub forced_windows: Option<crate::forced_windows::FirstWindows>,
    /// The slot of L1 that the ledger's slot 0 begins in, one of the ledger's before the network was made, where the vault is beside a verifier and does not keep it ([`crate::book::Env::l1_slot`]). Whatever counts the ledger's slots from
    /// its beginning, as the draws of agents do, would be over at once if it were zero on a cluster that has run for years.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub l1_begins: u64,
    /// The members' signed roots of their round seeds for the first epoch ([`crate::core::rounds`]). `None`: a precommit carries no layer, and a lock is opened by what the members answer to it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub round_keys_hex: Option<String>,
    /// On-demand proposals with stake-weighted leaders. Absent on lottery-only networks.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub two_gear: Option<TwoGear>,
    /// Who may make batches. `None`: the operator makes them all.
    #[serde(default)]
    pub producers: Option<crate::core::ProducersConfig>,
}

/// The timers affect when an honest proposer speaks. Neither starts a new ballot domain.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TwoGear {
    pub fast_timeout_ms: u64,
    pub stall_slots: u64,
}

impl Default for TwoGear {
    fn default() -> Self {
        Self { fast_timeout_ms: 1_200, stall_slots: 12 }
    }
}

pub fn decode_hex_exact<const N: usize>(field: &str, s: &str) -> Result<[u8; N], String> {
    let s = s.trim();
    if s.len() == N * 2 {
        let mut out = [0; N];
        hex::decode_to_slice(s, &mut out).map_err(|e| format!("{field}: invalid hex ({e})"))?;
        return Ok(out);
    }
    // Keep the original diagnostics for malformed and wrong-length values.
    let bytes = hex::decode(s).map_err(|e| format!("{field}: invalid hex ({e})"))?;
    bytes.try_into().map_err(|v: Vec<u8>| format!("{field}: expected {N} bytes, got {}", v.len()))
}

/// [`StepChain::code`] of a ledger that this program makes: of its step book, the profile and the Solana programs.
pub(crate) fn ledger_code(execution: &L1ExecutionKind, profile: &str, programs: &[ProgramEntry]) -> Result<[u8; 50], String> {
    let profile = profile_named(profile)?;
    let solana = chain_of([0; 50], execution, profile, programs)?;
    let of = StepChain { id: [0; 50], profile, solana: solana.as_ref().map(Chain::digest), floors: None };
    let mut world = World::default();
    world.chains.extend(solana.map(|c| (c.digest(), c)));
    of.code(&world).ok_or_else(|| "a ledger of programs that are not here".into())
}

/// The configuration by which the ledger `id` runs `programs` and those that anybody deploys on it; `None` where it runs none.
pub(crate) fn chain_of(id: [u8; 50], execution: &L1ExecutionKind, profile: BinZkProfile, programs: &[ProgramEntry]) -> Result<Option<Chain>, String> {
    if programs.is_empty() {
        // Even a program-free custody book opens the Solana configuration.
        return if execution.custody_room() { named_chain(id, execution, profile, programs).map(Some) } else { Ok(None) };
    }
    let L1ExecutionKind::L1ZkProof { root, .. } = execution;
    let expected = execution.tree()?.ok_or("deployed programs require a pinned execution tree")?;
    let keys = crate::core::tree_keys()?;
    if root.is_none() && !execution.custody_span() || keys.digest() != expected || !step::sbpf_closing::supports(&keys, step::sbpf_closing::Engine::Sparse) {
        return Err("the proof vault needs its registered sBPF evidence key".into());
    }
    crate::core::folding()?;
    named_chain(id, execution, profile, programs).map(Some)
}

/// [`deployed_chain`] with the rent that programs are told where the vault is of the kind `execution`. The evidence book has one rent in it, and the accounts of a custody
/// vault's ledger do not cross. The rent is in the chain's name, so whoever writes a message asks here too.
fn named_chain(id: [u8; 50], execution: &L1ExecutionKind, profile: BinZkProfile, programs: &[ProgramEntry]) -> Result<Chain, String> {
    let mut chain = deployed_chain(id, profile, programs)?.ok_or("no Solana configuration")?;
    if execution.custody_room() {
        chain.programs.rent = RENT;
    }
    Ok(chain)
}

pub(crate) fn deployed_chain(id: [u8; 50], profile: BinZkProfile, programs: &[ProgramEntry]) -> Result<Option<Chain>, String> {
    let mut deployed: Vec<([u8; 32], Program)> = Vec::new();
    for p in programs {
        let (address, elf) = (decode_hex_exact("programs.address_hex", &p.address_hex)?, p.elf()?);
        if deployed.iter().any(|d| d.0 == address) {
            return Err(format!("the program {} is named twice", p.address_hex));
        }
        let program = crate::sbpf_proved::load(&elf).map_err(|e| format!("program {}: {e}", p.address_hex))?;
        deployed.push((address, program));
    }
    // Solana's rent ceiling (6,960 lamports/byte, 1.0x threshold, 50% burn) covers legacy 3,480*2,
    // mainnet 5,080*1 (LiteSVM with_mainnet_features), and devnet 2,575*1 so `crossing::MOVER`'s
    // `Head::covers(&rent)` check passes on every Solana cluster while keeping program-free
    // custody chains byte-identical.
    const CROSSING_RENT: panzk_zkvm::sbpf_zk_exec::cpi::Rent =
        [0x30, 0x1B, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xF0, 0x3F, 50];
    let rent = if deployed.is_empty() { RENT } else { CROSSING_RENT };
    let programs = Programs { deployed, token: SPL_TOKEN_PROGRAM_ID, reserved: Reserved::runtime(), rent };
    Ok(Some(Chain { id, assets: Default::default(), bridged: Default::default(), programs, profile }))
}

/// An account of a Solana program in the first state of a ledger.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProgramAccount {
    pub address_hex: String,
    pub owner_hex: String,
    pub data_hex: String,
}

impl ProgramAccount {
    /// Its address, and what the ledger keeps of it under the number `mark`.
    pub(crate) fn held(&self, mark: u64) -> Result<([u8; 32], crate::book::Held), String> {
        let (address, owner) = (decode_hex_exact("genesis_accounts.address_hex", &self.address_hex)?, decode_hex_exact("genesis_accounts.owner_hex", &self.owner_hex)?);
        Ok((address, crate::book::Held { owner, data: hex::decode(self.data_hex.trim()).map_err(|e| format!("genesis_accounts.data_hex: {e}"))?, mark }))
    }
}

/// The accounts `of` by address, numbered from one on.
pub(crate) fn held(of: &[ProgramAccount]) -> Result<BTreeMap<[u8; 32], crate::book::Held>, String> {
    let all: BTreeMap<_, _> = (1..).zip(of).map(|(n, a)| a.held(n)).collect::<Result<_, _>>()?;
    if all.len() == of.len() { Ok(all) } else { Err("an account that the ledger begins with twice".into()) }
}

impl ProgramEntry {
    pub fn elf(&self) -> Result<Vec<u8>, String> {
        hex::decode(self.elf_hex.trim()).map_err(|e| format!("programs.elf_hex: {e}"))
    }
}

pub(crate) struct GenesisFlow {
    pub key: panzk_zkvm::solana_squared::flow_curve::FlowEpochKey,
    pub checks: Option<panzk_zkvm::solana_squared::flow_share_proof::FlowShareKeys>,
    pub seating: crate::slots::Seating,
}

/// The account key in a root-checked genesis snapshot. A wallet request
/// should not rebuild the whole ledger or load the proving descriptors.
/// Keep one public registration, indexed by both snapshot and address.
fn genesis_note_vk(snapshot: &str, address: Root) -> Option<[u8; 50]> {
    use std::sync::Mutex;
    static LAST: Mutex<Option<(blake3::Hash, Root, [u8; 50])>> = Mutex::new(None);
    let snapshot = snapshot.trim();
    let id = blake3::hash(snapshot.as_bytes());
    if let Some((seen, at, vk)) = *LAST.lock().ok()?
        && seen == id && at == address
    {
        return Some(vk);
    }
    let ledger = step::Ledger::from_snapshot_bytes(&hex::decode(snapshot).ok()?)?;
    let vk = ledger.get(&address)?.as_vk()?.vk;
    *LAST.lock().ok()? = Some((id, address, vk));
    Some(vk)
}

fn is_zero(n: &u64) -> bool {
    *n == 0
}

impl NetworkManifest {
    /// The programs of a network whose batches L1 settles by a proof: custody, the stake and the calls out are a program each there. The client and the nodes go by this one answer, so that what a
    /// watchtower finds is what the client can show the stake's program.
    pub fn proof_programs(&self) -> Option<&crate::l1::clean::Programs> {
        self.custody.as_ref()
    }

    /// The manifest in the file `path`, or, where that is a URL, the one that a network shows strangers there ([`Self::for_strangers`]).
    pub fn load(path: impl AsRef<Path>) -> Result<Self, String> {
        let p = path.as_ref();
        if let Some(url) = p.to_str().filter(|u| u.starts_with("https://") || u.starts_with("http://")) {
            return Self::shown_at(url.trim_end_matches('/'));
        }
        let text = fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))?;
        let m: Self = toml::from_str(&text).map_err(|e| format!("{}: {e}", p.display()))?;
        m.shows_no_key().map_err(|e| format!("{}: {e}", p.display()))?;
        Ok(m)
    }

    /// Load a manifest from a local file whose SHA-256 digest equals `sha256_hex` (64 hex chars).
    /// Refuses HTTP(S) URLs so no server can choose which network is followed or watched.
    pub fn load_pinned(path: impl AsRef<Path>, sha256_hex: &str) -> Result<Self, String> {
        use sha2::{Digest as _, Sha256};
        let want: [u8; 32] = decode_hex_exact("manifest sha256", sha256_hex)?;
        let p = path.as_ref();
        if p.to_str().is_some_and(|u| u.starts_with("https://") || u.starts_with("http://")) {
            return Err(format!("{}: a pinned manifest must be a local file, never a server URL", p.display()));
        }
        let raw = fs::read(p).map_err(|e| format!("{}: {e}", p.display()))?;
        let got: [u8; 32] = Sha256::digest(&raw).into();
        if got != want {
            return Err(format!("{}: manifest sha256 is {}, expected {}", p.display(), hex::encode(got), hex::encode(want)));
        }
        let text = std::str::from_utf8(&raw).map_err(|e| format!("{}: {e}", p.display()))?;
        let m: Self = toml::from_str(text).map_err(|e| format!("{}: {e}", p.display()))?;
        m.shows_no_key().map_err(|e| format!("{}: {e}", p.display()))?;
        Ok(m)
    }

    /// Ask the front of a network, or its light client, at `url` for its manifest. Whoever goes by it goes by that server's word on which network it is: compare the vault.
    fn shown_at(url: &str) -> Result<Self, String> {
        #[derive(Deserialize)]
        struct Shown {
            ok: NetworkManifest,
        }
        let r = ureq::get(&format!("{url}/manifest")).timeout(std::time::Duration::from_secs(60)).call().map_err(|e| match e {
            ureq::Error::Status(404, _) => format!("{url} shows no manifest: it is not a network's address (https://<host>/node), or its nodes are of a version from before 24 December 2026. Then name a file that has the network's manifest"),
            e => e.to_string(),
        })?;
        let m = r.into_json::<Shown>().map_err(|e| format!("{url}/manifest: {e}"))?.ok;
        m.shows_no_key()?;
        Ok(m.reached_at(url))
    }

    /// The same network for somebody who reaches it at `url` alone.
    fn reached_at(self, url: &str) -> Self {
        let members = self.members.into_iter().map(|e| MemberManifestEntry { endpoint: String::new(), ..e }).collect();
        let mut producers = self.producers;
        producers.iter_mut().flat_map(|p| &mut p.list).for_each(|e| e.endpoint.clear());
        // Relays on the machine that the network is made on are no way in for anybody elsewhere.
        let relays = self.relays.filter(|p| crate::l1::is_local(url) || !p.is_local());
        NetworkManifest { sequencer_url: url.into(), light_client_url: url.into(), public_url: Some(url.into()), layers_url: None, explorer_url: None, relays, watchtower_urls: vec![], members, producers, ..self }
    }

    /// What strangers are shown: everything but where the nodes are inside. With it anybody checks the network's batches, and takes what is theirs out of its vault when its operator is gone.
    pub fn for_strangers(&self) -> Self {
        let url = self.public_url.clone().unwrap_or_else(|| self.light_client_url.clone());
        self.clone().reached_at(&url)
    }

    /// Everybody reads a manifest, and wallets are given its L1 address.
    fn shows_no_key(&self) -> Result<(), String> {
        if self.l1_rpc_url.contains(['?', '@']) {
            return Err(format!("l1_rpc_url has a query or a password, and a manifest is public: a provider's key goes in the file that {} names", crate::l1::PROVIDER_KEY_FILE));
        }
        Ok(())
    }

    pub fn save(&self, path: impl AsRef<Path>) -> Result<(), String> {
        self.shows_no_key()?;
        let p = path.as_ref();
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        let text = toml::to_string_pretty(self).map_err(|e| format!("serialize network.toml: {e}"))?;
        fs::write(p, text).map_err(|e| format!("{}: {e}", p.display()))
    }

    pub fn program_id(&self) -> Result<[u8; 32], String> {
        decode_hex_exact("program_id_hex", &self.program_id_hex)
    }

    pub fn trampoline_program_id(&self) -> Result<Option<[u8; 32]>, String> {
        if self.trampoline_program_id_hex.trim().is_empty() {
            Ok(None)
        } else {
            decode_hex_exact("trampoline_program_id_hex", &self.trampoline_program_id_hex).map(Some)
        }
    }

    pub fn roster_or_qax_root(&self) -> Result<[u8; 32], String> {
        if self.qax_roster_root_hex.trim().is_empty() {
            Ok(dsig_solana_wire::bridge_vault::members_root(&dsig_solana_wire::keccak::HostKeccak256, self.member_pubkeys()?.as_flattened()))
        } else {
            decode_hex_exact("qax_roster_root_hex", &self.qax_roster_root_hex)
        }
    }

    /// The committee of the first epoch as a proof names it to the vault. `None`: the members have no keys for that.
    pub fn step_quorum(&self) -> Result<Option<crate::quorum_seat::Quorum>, String> {
        if self.members.iter().all(|m| m.step_key_hex.is_empty()) {
            return Ok(None);
        }
        let keys = self.members.iter().map(|m| decode_hex_exact("step_key_hex", &m.step_key_hex).map(|k: [u8; 32]| dsig_solana_wire::claim_run::dg(&k))).collect::<Result<_, _>>()?;
        match &self.producers {
            Some(p) => crate::quorum_seat::Quorum::by_stake(keys, &p.list.iter().map(|e| e.stake).collect::<Vec<_>>()),
            None => crate::quorum_seat::Quorum::each(keys, self.handoff()?.quorum.into()),
        }
        .map(Some)
    }

    pub fn vault_address(&self) -> Result<[u8; 32], String> {
        decode_hex_exact("vault_address_hex", &self.vault_address_hex)
    }

    pub fn authority_pubkey(&self) -> Result<[u8; 32], String> {
        decode_hex_exact("authority_pubkey_hex", &self.authority_pubkey_hex)
    }

    pub fn namespace(&self) -> Result<[u8; 32], String> {
        decode_hex_exact("namespace_hex", &self.namespace_hex)
    }

    pub fn dregg_mint(&self) -> Result<[u8; 32], String> {
        decode_hex_exact("dregg_mint_hex", &self.dregg_mint_hex)
    }

    pub fn bond_account(&self) -> Result<[u8; 32], String> {
        decode_hex_exact("bond_account_hex", &self.bond_account_hex)
    }

    pub fn operator_tokens(&self) -> Result<[u8; 32], String> {
        decode_hex_exact("operator_tokens_hex", &self.operator_tokens_hex)
    }

    pub fn finder_tokens(&self) -> Result<[u8; 32], String> {
        decode_hex_exact("finder_tokens_hex", &self.finder_tokens_hex)
    }

    pub fn finder_pubkey(&self) -> Result<[u8; 32], String> {
        decode_hex_exact("finder_pubkey_hex", &self.finder_pubkey_hex)
    }

    pub fn sealer(&self) -> Result<Option<[u8; 32]>, String> {
        if self.sealer_pubkey_hex.is_empty() { Ok(None) } else { decode_hex_exact("sealer_pubkey_hex", &self.sealer_pubkey_hex).map(Some) }
    }

    /// Who holds `$DREGG` from the start, and how much: the operator, to stake, and the faucet, for whoever else wants to. Where stakes vote, every producer and nobody else: a bond says
    /// nothing of a key to vote with, so a third of the table in the hands of strangers would end the network for good. What anybody else has there, a producer gave it.
    pub(crate) fn holders(&self) -> Result<Vec<([u8; 32], u64)>, String> {
        /// Bonds that a holder can put up one after another.
        const BONDS: u64 = 5;
        /// Strangers whom the faucet can give a bond.
        const STRANGERS: u64 = 10_000;
        let of = |n: u64, times: u64| n.checked_mul(times).ok_or_else(|| "a stake that is too large".to_string());
        let mut all = if let Some(p) = &self.producers {
            p.keys()?.into_iter().zip(&p.list).map(|(k, e)| Ok((k, of(e.stake, BONDS)?))).collect::<Result<Vec<_>, String>>()?
        } else {
            let mut all = vec![(self.operator_pubkey()?, of(self.min_bond, BONDS)?)];
            if !self.faucet_pubkey_hex.is_empty() {
                all.push((decode_hex_exact("faucet_pubkey_hex", &self.faucet_pubkey_hex)?, of(self.min_bond, STRANGERS)?));
            }
            all
        };
        // Carve the LP reserve out of the first operator's spare tokens.
        // Its voting bond and the total supply stay the same.
        if let Some((owner, amount)) = crate::markets::cohort::reserve(self)? {
            let first = all.first_mut().ok_or("no operator")?;
            first.1 = first.1.checked_sub(amount).filter(|n| *n >= self.min_bond).ok_or("not enough spare tokens for the demo LP")?;
            all.push((owner, amount));
        }
        Ok(all)
    }

    pub fn operator_pubkey(&self) -> Result<[u8; 32], String> {
        decode_hex_exact("operator_pubkey_hex", &self.operator_pubkey_hex)
    }

    /// The operator's key in the table of stakes: zero, which nobody has the secret of, for one that draws no slot.
    pub fn operator_vrf(&self) -> Result<[u64; 4], String> {
        if self.operator_vrf_hex.is_empty() { Ok([0; 4]) } else { decode_hex_exact::<32>("operator_vrf_hex", &self.operator_vrf_hex).map(|b| dsig_solana_wire::claim_run::dg(&b)) }
    }

    pub fn bin_profile(&self) -> BinZkProfile {
        profile_named(&self.profile).expect("a manifest with another name does not read")
    }

    /// The stakes that the first entry names beside its members, where they vote for stake ([`panzk_zkvm::solana_squared::operator::roster_root`]). Empty: a vote each.
    pub fn stakes(&self) -> Vec<u64> {
        self.producers.iter().flat_map(|p| &p.list).map(|p| p.stake).collect()
    }

    pub fn handoff(&self) -> Result<Handoff, String> {
        let raw = decode_hex_exact::<HANDOFF_BYTES>("handoff_hex", &self.handoff_hex)?;
        if raw[..8] != HANDOFF_TAG[..] {
            return Err("handoff_hex: bad SSQHAND1 tag".into());
        }
        let instance: [u8; 32] = raw[8..40].try_into().expect("32 bytes");
        let body: &[u8; HANDOFF_BODY] = raw[40..].try_into().expect("body");
        let h = Handoff::from_body(instance, body);
        if !h.numbers_sound() {
            return Err("handoff_hex: unsound (n, f, q) quorum parameters".into());
        }
        Ok(h)
    }

    /// The first epoch's keys of the windows that sealed entries of L1's queue are sealed to, whose hash the vault was opened with.
    pub fn first_windows(&self) -> Result<Option<panzk_zkvm::solana_squared::slot_encrypt::L1WindowKeys>, String> {
        let Some(w) = &self.forced_windows else { return Ok(None) };
        let keys = w.keys(&self.handoff()?, &self.stakes())?;
        let hash = panzk_zkvm::solana_squared::slot_encrypt::l1_window_key_hash(&keys);
        if self.custody.as_ref().is_none_or(|p| p.epoch_key_hash != hash) {
            return Err("forced_windows: not the keys that the vault was opened with".into());
        }
        Ok(Some(keys))
    }

    /// Which batches each epoch has. With many producers the vault has no committee that hands over, and all are of the first.
    pub fn shares(&self) -> Shares {
        match &self.producers {
            Some(_) => Shares { first: u64::MAX, each: 1 },
            None => Shares { first: self.first_epoch_seqs.unwrap_or(self.max_seqs_per_epoch), each: self.max_seqs_per_epoch },
        }
    }

    /// Which batches each epoch of a custody vault has, whose committee signs each settlement with a one-time key of the epoch: also where the producers' stake votes, and the ledger has one epoch.
    pub fn vault_shares(&self) -> Shares {
        Shares { first: self.first_epoch_seqs.unwrap_or(self.max_seqs_per_epoch), each: self.max_seqs_per_epoch }
    }

    /// Whether `held`, which the vault on L1 has, is this network's committee, in whatever epoch it is. Its seats may have gone to others since the first.
    pub fn is_with(&self, held: &Handoff) -> bool {
        let first = self.handoff();
        match &self.producers {
            Some(_) => held.epoch == 0 && held.committee_size == 0 && held.fault_bound == 0 && held.quorum == 0,
            None => first.is_ok_and(|f| {
                if held.epoch == f.epoch {
                    *held == f
                } else {
                    held.epoch > f.epoch
                        && held.instance == f.instance
                        && held.committee_size >= 1
                        && held.committee_size as usize <= dsig_solana_wire::bridge_vault::MAX_MEMBERS
                        && held.numbers_sound()
                }
            }),
        }
    }

    /// The `OPEN (32)` `iBody` (`116` bytes) that the vault on L1 goes by at first:
    /// - For a proof-settled multi-seat vault (`producers.is_some()` + `L1ZkProof`) on Lean's `vault_node.so`, once that has every instruction which such a network sends ([`crate::vault_program::lacks`]):
    ///   `iBody[0..8) = 0`, `iBody[8..40) = trampoline_program_id` (`V_TRAMPOLINE_PROGRAM = 178`),
    ///   `iBody[40..72) = roster_or_qax_root` (`V_ROSTER_OR_QAX_ROOT = 73`), `iBody[72..116) = 0`.
    /// - For any other vault of many producers, which is on `solana_squared_sbf.so`: `[0; HANDOFF_BODY]`. That program opens none with another body but a committee's.
    /// - For a single-sequencer committee vault: `Handoff::body()`.
    pub fn vault_committee(&self) -> Result<[u8; HANDOFF_BODY], String> {
        if self.producers.is_some() {
            let mut body = [0u8; HANDOFF_BODY];
            if crate::vault_program::lacks(self).is_empty() {
                if let Some(tramp) = self.trampoline_program_id()? {
                    body[8..40].copy_from_slice(&tramp);
                }
                let root = self.roster_or_qax_root()?;
                body[40..72].copy_from_slice(&root);
            }
            Ok(body)
        } else {
            Ok(self.handoff()?.body())
        }
    }

    /// The network's ledger. A ledger's name has the digest of its step book in it, so a program with another book makes another ledger of the same vault: one that
    /// L1 settles no batch of, or, where a committee vouches for the batches, one that has nobody's signatures. This program then has no business here, and whatever
    /// signs, proves or tells a wallet the ledger's name begins by asking this.
    pub fn step_chain(&self) -> Result<StepChain, String> {
        let chain = self.chain_here()?;
        let ([digest, instance], named) = (Self::names_of(&chain), [&self.chain_digest_hex, &self.step_instance_hex].map(|s| s.trim().to_ascii_lowercase()));
        if named != [&digest[..], &instance[..]] {
            return Err(format!(
                "another ledger than the network's: of its vault, profile and programs this program makes the instance {instance} (chain {digest}), and the manifest names {} (chain {}). \
                 This program's step book is {}. A network keeps the book it began with: run it with a build of its own commit (docs/guide/operating.md, Upgrade)",
                named[1],
                named[0],
                hex::encode(step::step_book().book_digest()),
            ));
        }
        // The manifest is a file. The vault's address is not: it is of the ledger's code.
        let (namespace, vault) = (self.namespace()?, self.vault_address()?);
        let ours = ledger_name::namespace(namespace[..8].try_into().expect("8 bytes"), &ledger_code(&self.execution, &self.profile, &self.programs)?);
        if namespace != ours || crate::l1::vault_address(&self.program_id()?, &self.authority_pubkey()?, &namespace) != vault {
            return Err(format!(
                "another ledger than the vault's: the vault {} would be at the namespace {} of its authority for this program's step book and the manifest's profile and programs, and the manifest has {}",
                hex::encode(vault),
                hex::encode(ours),
                hex::encode(namespace),
            ));
        }
        Ok(chain)
    }

    /// Name the ledger that this program makes of the vault, the profile and the programs: for a network that begins.
    pub(crate) fn name_ledger(&mut self) -> Result<StepChain, String> {
        let chain = self.chain_here()?;
        [self.chain_digest_hex, self.step_instance_hex] = Self::names_of(&chain);
        Ok(chain)
    }

    fn chain_here(&self) -> Result<StepChain, String> {
        Ok(StepChain {
            id: solana_key(&self.vault_address()?),
            profile: self.bin_profile(),
            solana: self.solana_chain()?.map(|c| c.digest()),
            floors: None,
        })
    }

    /// `chain_digest_hex` and `step_instance_hex` of `chain`.
    fn names_of(chain: &StepChain) -> [String; 2] {
        [hex::encode(chain.digest()), hex::encode(&wide(&chain.instance())[..32])]
    }

    /// The same for whoever writes a message, who needs the ledger's name and none of the keys that its proofs are made with.
    pub fn programs_chain(&self) -> Result<Chain, String> {
        if self.programs.is_empty() {
            return Err("this network runs no Solana programs".into());
        }
        named_chain(solana_key(&self.vault_address()?), &self.execution, self.bin_profile(), &self.programs)
    }

    /// The configuration by which the ledger runs Solana programs; `None` when the manifest names none.
    pub fn solana_chain(&self) -> Result<Option<Chain>, String> {
        chain_of(solana_key(&self.vault_address()?), &self.execution, self.bin_profile(), &self.programs)
    }

    /// That this program's studio is the network's. The programs are compiled from Rust, so another compiler makes another studio of the same sources.
    pub fn has_our_studio(&self) -> Result<(), String> {
        let ours = hex::encode(crate::names::studio().key.digest());
        if self.studio_key_hex.is_empty() || self.studio_key_hex.trim().eq_ignore_ascii_case(&ours) {
            return Ok(());
        }
        Err(format!(
            "the network's studio is under the key {}, and this program's is {ours}: its RISC-V programs (rvlift/guests) were compiled from other sources or by another release of the toolchain",
            self.studio_key_hex
        ))
    }

    pub fn genesis_ledger(&self) -> Result<step::Ledger, String> {
        let bytes = hex::decode(self.genesis_ledger_hex.trim()).map_err(|e| format!("genesis_ledger_hex: {e}"))?;
        step::Ledger::from_snapshot_bytes(&bytes).ok_or_else(|| "genesis_ledger_hex: corrupt or mismatched ledger snapshot".into())
    }

    pub fn member_pubkeys(&self) -> Result<Vec<[u8; 32]>, String> {
        self.members
            .iter()
            .map(|m| decode_hex_exact("ed25519_pubkey_hex", &m.ed25519_pubkey_hex))
            .collect()
    }

    pub fn member_registrations(&self) -> Result<Vec<Registration>, String> {
        self.members
            .iter()
            .map(|m| {
                let raw = hex::decode(m.registration_hex.trim()).map_err(|e| format!("member {} registration_hex: {e}", m.index))?;
                crate::wire::decode_registration(&raw).ok_or_else(|| format!("member {} registration_hex: malformed", m.index))
            })
            .collect()
    }

    /// A ceremony output for a later interval is never a genesis deal,
    /// even on a producer network whose voting epoch has no scheduled end.
    pub(crate) fn genesis_flow(&self, pool: &GenesisPoolConfig) -> Result<Option<GenesisFlow>, String> {
        let checks = pool.flow_share_keys()?;
        let Some(key) = pool.flow_key()? else { return Ok(None) };
        let members = self.members.len();
        let stakes = self.stakes();
        let seating = match &checks {
            Some(c) => crate::flow_member::checked_deal(self.vault_shares(), 0, members, &stakes, 0, &key, c)?.seating,
            None if key.opens_any_batch() => crate::flow_member::checked_seating(&key, members, &stakes, 0)?,
            None => return Err("a finite Flow deal needs its committed proof window".into()),
        };
        if seating.seats.iter().any(|&n| n != 1) && (checks.is_none() || pool.zero_leak_clearing) {
            return Err("weighted Flow requires sum clearing and committed share checks".into());
        }
        Ok(Some(GenesisFlow { key, checks, seating }))
    }

    /// What a wallet pins (`dreggference/web/wallet-ext/src/wallet.ts` `readNetwork`): `rpc` is L1's, and `sequencer` the node that serves wallets.
    pub fn cipherclerk_network_json(&self) -> Result<serde_json::Value, String> {
        self.step_chain()?;
        self.as_named()
    }

    /// The same by the names that the manifest has. Whoever only follows a network makes no ledger, and need not have its step book.
    pub(crate) fn as_named(&self) -> Result<serde_json::Value, String> {
        let bridge = self.program_id()?;
        let vault = self.vault_address()?;
        let [chain, instance] = [&self.chain_digest_hex, &self.step_instance_hex].map(|s| s.trim().to_ascii_lowercase());
        let handoff = self.handoff()?;
        let flow = self.genesis_pool.as_ref()
            .and_then(|g| g.flow_epoch_key_hex.as_ref().map(|key| (g, key)))
            .map(|(g, key)| -> Result<_, String> {
                let GenesisFlow { checks, seating, key: epoch } = self.genesis_flow(g)?.ok_or("missing Flow key")?;
                // Match inputs::opens_sums_at. A small equal-seat deal can
                // still open orders outside the share proof interval.
                let required = !epoch.opens_any_batch() || seating.seats.iter().any(|&n| n != 1);
                let proof_window = checks.map(|k| serde_json::json!({
                    "required": required,
                    "first": k.first.to_string(), "endExclusive": (k.first + u64::from(k.slots)).to_string(),
                }));
                let l = panzk_zkvm::solana_squared::flow_keeper::FlowLadder::around(g.pool_lamports, g.pool_tokens);
                Ok(serde_json::json!({ "epochKey": key.to_ascii_lowercase(), "proofWindow": proof_window, "base": l.base.to_string(), "step": l.step.to_string(), "size": l.size.to_string(), "keeper": "sequencer" }))
            }).transpose()?;
        let tibe_master_pk = self.tibe_master_pk.as_ref().map(|t| -> Result<serde_json::Value, String> {
            let mpk = t.master_pk()?;
            let n_seats: usize = t.seating.seats.iter().sum::<u32>() as usize;
            let setup = panzk_zkvm::solana_squared::lattice_tibe::TibeSetup::from_seating(
                mpk.profile.params(),
                n_seats,
                t.seating.threshold as usize,
            ).map_err(|e| format!("tibe setup: {e:?}"))?;
            Ok(serde_json::json!({
                "profile": t.profile,
                "mpkHex": t.mpk_hex.trim().to_ascii_lowercase(),
                "mpkDigest": t.mpk_digest_hex.trim().to_ascii_lowercase(),
                "seats": n_seats,
                "threshold": t.seating.threshold,
                "overheadBytes": setup.params.ciphertext_overhead(),
                "keySetBytes": setup.posted_key_budget_bytes(),
                "unbounded": true,
            }))
        }).transpose()?;
        let tibe_summary = tibe_master_pk.as_ref().map(|v| serde_json::json!({
            "profile": v["profile"],
            "mpkDigest": v["mpkDigest"],
            "seats": v["seats"],
            "threshold": v["threshold"],
            "overheadBytes": v["overheadBytes"],
            "keySetBytes": v["keySetBytes"],
            "unbounded": true,
        }));
        let relays = self
            .relays
            .as_ref()
            .filter(|p| self.public_url.as_deref().is_none_or(crate::l1::is_local) || !p.is_local())
            .map(|p| {
                serde_json::json!({
                    "hops": 2,
                    "first": { "seat": p.first.seat, "addr": p.first.addr, "key": p.first.key_hex },
                    "second": { "seat": p.second.seat, "addr": p.second.addr, "key": p.second.key_hex },
                    "door": { "addr": p.door.addr, "key": p.door.key_hex },
                })
            });
        let L1ExecutionKind::L1ZkProof { room, .. } = &self.execution;
        let mut out = serde_json::json!({
            "flow": flow,
            "relays": relays,
            "name": self.name,
            "rpc": self.l1_rpc_url,
            "sequencer": self.public_url.as_ref().unwrap_or(&self.light_client_url),
            "bridge": hex::encode(bridge),
            "trampoline": (!self.trampoline_program_id_hex.trim().is_empty())
                .then(|| self.trampoline_program_id_hex.trim().to_ascii_lowercase()),
            "rosterOrQaxRoot": (!self.qax_roster_root_hex.trim().is_empty())
                .then(|| self.qax_roster_root_hex.trim().to_ascii_lowercase()),
            "vault": hex::encode(vault),
            "chain": chain,
            "instance": instance,
            // What a Solana message for this ledger names in place of a blockhash begins with it; null when the ledger runs none.
            "solana": self.solana_chain()?.map(|c| hex::encode(c.digest())),
            "programs": self.programs.iter().map(|p| p.address_hex.trim().to_ascii_lowercase()).collect::<Vec<_>>(),
            "anchor": hex::encode(handoff.to_bytes()),
            // Whom somebody asks that the sequencer refuses.
            "members": self.members.iter().map(|m| &m.endpoint).collect::<Vec<_>>(),
            // Whom orders are sealed to. Null: orders are not sealed here, or not by a wallet.
            "sealers": self.slot_keys.as_ref().map(|k| k.sealers()).transpose()?.map(|s| hex::encode(s.digest())),
            // Compact lattice TIBE master key (0 `.reg` files, unbounded batches, 0 `GetSlotColumns` round-trip).
            "tibe": tibe_summary,
            "tibeMasterPk": tibe_master_pk,
            // The same of envelopes under tickets that are used once.
            "tickets": self.ticket_slab.as_ref().map(|t| t.slab()).transpose()?.map(|s| hex::encode(s.digest())),
            // Advertise only the features covered by the network's proofs. Native contracts are omitted; proved reflex agents are added below.
            "names": true,
            "studio": true,
            "markets": self.genesis_markets.is_some(),
            "credentials": self.genesis_credentials.is_some(),
            // Proof-settled networks discharge registered SSQMOSVK1 SLBC program calls via closed recursive child spans (`programLegs`) and the four
            // fixed Mosaic venues (dealer, dark ladder, polytope margin, kernel bounty) in the `venues` L1 proof room (`mosaicVenues`).
            "provenContracts": self.execution.program_calls() && self.contract_shapes_hex.is_some() && self.contract_ratchet_hex.is_some(),
            "provenTreasuries": self.execution.program_calls() && self.contract_shapes_hex.is_some() && self.contract_ratchet_hex.is_some(),
            "programLegs": self.execution.program_calls(),
            "programCalls": self.execution.program_calls(),
            "mosaicVenues": crate::l1::room_name(room) == panzk_zkvm::solana_squared::step::closed::mosaic::ROOM,
            "layers": self.layers_url.is_some(),
            "settledBy": "proof",
            "l1Proved": true,
            "l1Proofs": { "room": crate::l1::room_name(room) },
            "oneTime": true,
            // Whether the network has the account of private notes and the pool that they trade with.
            "notes": self.genesis_pool.is_some(),
            "bridgedMints": self.named_mints()?,
            "escape": self.named_way_out(),
        });
        if self.takes_agents()? {
            if let Some(map) = out.as_object_mut() {
                map.insert("agents".into(), serde_json::json!(true));
                map.insert("agentShape".into(), serde_json::json!(self.agent_shape()?.map(|s| hex::encode(crate::book::address_of(&s)))));
                if let Some(shape) = self.agent_brain_shape()? {
                    let brain = crate::agent::rebalancer()?;
                    map.insert("agentBrainShape".into(), serde_json::json!(hex::encode(crate::book::address_of(&shape))));
                    map.insert("agentBrainPin".into(), serde_json::json!(hex::encode(&brain.digest()[..32])));
                }
                map.insert("agentBeacon".into(), serde_json::json!(self.agent_beacon.as_ref().map(|b| serde_json::json!({ "depth": b.depth, "roots": b.roots_hex, "holders": b.holders }))));
            }
        }
        Ok(out)
    }

    /// The shape of the proofs of agents' moves, where proofs show them.
    pub fn agent_shape(&self) -> Result<Option<Root>, String> {
        Self::shape("agent_shape_hex", &self.agent_shape_hex)
    }

    /// The same of agents that think with a brain, where a program shows those.
    pub fn agent_brain_shape(&self) -> Result<Option<Root>, String> {
        Self::shape("agent_brain_shape_hex", &self.agent_brain_shape_hex)
    }

    fn shape(name: &str, h: &str) -> Result<Option<Root>, String> {
        let h = h.trim();
        if h.is_empty() { Ok(None) } else { decode_hex_exact::<32>(name, h).map(|b| Some(panzk_zkvm::solana_squared::step::claims::key_of(&b))) }
    }

    /// Whether somebody can make an agent here: its episodes have draws, and its moves are shown by proofs.
    pub fn takes_agents(&self) -> Result<bool, String> {
        let shape = self.agent_shape()?;
        if let Some(brain) = self.agent_brain_shape()? {
            if shape.is_none() || self.agent_beacon.is_none() || !self.execution.program_calls() || Some(brain) == shape
                || brain != crate::core::agent_brain_descriptor()?.digest() {
                return Err("agent_brain_shape_hex needs the installed brain book, proof roots and a beacon".into());
            }
            crate::agent::rebalancer()?;
        }
        if shape.is_some() && !self.execution.program_calls() {
            return Err("agent_shape_hex: proofs of agents' moves on a network whose vault takes no roots".into());
        }
        Ok(self.agent_beacon.is_some() && shape.is_some())
    }

    /// The tokens of Solana that this ledger takes, as wallets read them.
    fn named_mints(&self) -> Result<Vec<serde_json::Value>, String> {
        self.bridged_mints.iter().map(|b| Ok::<_, String>(serde_json::json!({
            "mint": b.mint_hex.trim().to_ascii_lowercase(),
            "decimals": b.decimals,
            "asset": b.asset()?.to_string(),
        }))).collect::<Result<Vec<_>, _>>()
    }

    /// What a wallet needs to take its balances out of a frozen vault without a node: the programs, their circuit and the account of private notes.
    fn named_way_out(&self) -> Option<serde_json::Value> {
        let direct = self.custody.is_none();
        let (verifier, circuit, named) = match &self.custody {
            Some(c) => (c.escape_verifier.unwrap_or(c.decider), Some(hex::encode(c.escape_circuit)), None),
            None => {
                // The vault reads an opening itself. OPEN checks the ledger name, including
                // the sealed batch keys. An offline wallet cannot ask a node for these later.
                (self.program_id().ok()?, None, Some(hex::encode(self.note_ledger_name().ok()?)))
            }
        };
        // The market's quote asset cannot identify a MASP or another
        // registered program. Only name an exit whose key the ledger used.
        let note_exit = self.genesis_pool.as_ref().and_then(|g| {
            use panzk_zkvm::solana_squared::evidence::VkDesc;
            use step::claims::{key_of, vk_of};
            let address = key_of(&decode_hex_exact("notes_address_hex", &g.notes_address_hex).ok()?);
            let pool_addr: [u8; 32] = decode_hex_exact("pool_address_hex", &g.pool_address_hex).ok()?;
            let sk = panzk_zkvm::solana_squared::shielded_amm::ShieldedKey {
                asset: g.usd_asset,
                pool: panzk_zkvm::solana_squared::solana_key(&pool_addr),
                slack: g.shielded_slack,
                floor: g.shielded_floor,
                epoch_slots: g.epoch_slots,
                out: Some(g.way_out().ok()?),
            };
            if sk.is_masp() || genesis_note_vk(&self.genesis_ledger_hex, address)? != wide(&vk_of(&VkDesc::Shielded(sk))) {
                return None;
            }
            let parts = sk.parts(panzk_zkvm::solana_squared::shielded_note::CIRCUITS.each_ref());
            Some((g, hex::encode(parts.concat())))
        });
        let registered = note_exit.as_ref().map(|(g, _)| *g);
        Some(serde_json::json!({
            "verifier": hex::encode(verifier),
            "circuit": circuit,
            "direct": direct,
            "named": named,
            "authority": self.authority_pubkey_hex,
            "exitVerifier": registered.map(|g| g.exit_verifier_hex.trim().to_ascii_lowercase()),
            "exitTier": registered.map(|g| g.exit_tier),
            "notesAccount": self.genesis_pool.as_ref().map(|g| g.notes_address_hex.trim().to_ascii_lowercase()),
            "poolAsset": registered.map(|g| g.usd_asset.to_string()),
            "notesKeyShown": note_exit.map(|(_, shown)| shown),
            "sealer": (!self.sealer_pubkey_hex.is_empty()).then(|| self.sealer_pubkey_hex.trim().to_ascii_lowercase()),
        }))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RiskToml {
    pub audit_bps: u16,
    pub price: u64,
    pub haircut_bps: u16,
}

impl Default for RiskToml {
    fn default() -> Self {
        RiskToml {
            audit_bps: 10_000,
            price: 1_000_000_000,
            haircut_bps: 1_000,
        }
    }
}

impl From<RiskToml> for Risk {
    fn from(r: RiskToml) -> Self {
        Risk {
            audit_bps: r.audit_bps,
            price: r.price,
            haircut_bps: r.haircut_bps,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PricesToml {
    pub byte: u64,
    pub bit: u64,
    pub margin: u64,
    pub seat_bps: u16,
}

impl Default for PricesToml {
    fn default() -> Self {
        PricesToml {
            byte: 1,
            bit: 1,
            margin: 1_000,
            seat_bps: 5_000,
        }
    }
}

impl PricesToml {
    pub fn as_prices(&self) -> Prices {
        Prices {
            byte: self.byte,
            bit: self.bit,
            margin: self.margin,
        }
    }
}

/// Per-node TOML configuration (`sequencer.toml`, `committee-i.toml`, `prover-i.toml`, `watchtower.toml`, `light-client.toml`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RoleConfig {
    pub role: RoleKind,
    pub bind_addr: String,
    pub wal_dir: PathBuf,
    pub network_manifest: PathBuf,
    /// Path to this role's own Ed25519 secret key (holding ONLY its own role key).
    #[serde(default)]
    pub secret_key_file: Option<PathBuf>,
    /// A producer's place in the manifest's list (used when `role == Sequencer` in a network of many producers).
    #[serde(default)]
    pub producer_index: Option<u32>,
    /// Optional L1 transaction fee-payer keypair file (for Sequencer, Prover, or Watchtower submitting L1 txs).
    #[serde(default)]
    pub payer_key_file: Option<PathBuf>,
    /// Committee member index `0..N` (required when `role == Committee`).
    #[serde(default)]
    pub member_index: Option<u32>,
    /// Path to the 32-byte `pqtr-sched` master secret file (required when `role == Committee`).
    #[serde(default)]
    pub member_master_seed_file: Option<PathBuf>,
    /// A member's share of the key that orders of the flow curve are encrypted to (`FlowSeatSecret::to_bytes`), where the network has one.
    #[serde(default)]
    pub flow_secret_file: Option<PathBuf>,
    /// Single-use per-seat trusted-dealer preprocessing stock (`ZeroLeakSeatStock::to_bytes`, mode `0600`) for zero-depth-leak clamped clearing.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub flow_zl_prep_file: Option<PathBuf>,
    /// A member's secret of the one-time keys by which it signs settlements for a custody vault. What they signed is beside it, in `<file>.signed` ([`crate::quorum_seat::SeatKeys`]).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub step_key_file: Option<PathBuf>,
    /// Prover worker identifier `0..M` (used when `role == Prover`).
    #[serde(default)]
    pub prover_id: Option<u32>,
    #[serde(default)]
    pub gpu: bool,
    /// How many threads this node proves and verifies on; by default, as many as the machine has cores. `DSIG_THREADS` in its environment goes before it. Only a
    /// prover's threads are pinned to cores, which are then no other node's of the machine.
    #[serde(default)]
    pub threads: Option<usize>,
    #[serde(default = "default_poll_ms")]
    pub poll_interval_ms: u64,
    #[serde(default = "default_round_timeout_ms")]
    pub round_timeout_ms: u64,
    /// The sequencer's: how long a batch stays open after the first request in it, and as long again for each batch that waits for L1. Each costs a proof and its
    /// fees there, and requests that come together share one.
    #[serde(default = "default_gather_ms")]
    pub gather_ms: u64,
    #[serde(default)]
    pub auth_token: Option<String>,
    /// This node is not the operator's: it goes by the network's public manifest, signs what it sends with the key of its seat, and takes what is signed ([`crate::peers`]). It has no `auth_token`.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub outside: bool,
    /// The sequencer's: the public keys (hex, or as Solana addresses) of provers outside the network, which have no `auth_token` ([`crate::prove`]).
    #[serde(default)]
    pub prover_keys: Vec<String>,
    /// The sequencer's: lamports that its payer pays one of those for the proof by which a full batch settles alone. Others are paid by how much longer they take ([`crate::prover_market::worth`]).
    #[serde(default)]
    pub prover_lamports: u64,
    /// The sequencer's: whether outside provers are also paid the part of each batch's fees that is for its proving ([`crate::prover_market`]). The payer pays that from its own lamports, and as long as no
    /// batch draws the ledger's fees for whoever settles it, those do not come back: so whoever pays a fee and proves its batch would turn the fee into the payer's lamports.
    #[serde(default)]
    pub provers_share_fees: bool,
    #[serde(default)]
    pub risk: RiskToml,
    #[serde(default)]
    pub prices: PricesToml,
    /// The sequencer's: how many batches it settles that nobody pays for. `None`: as many as are asked for.
    #[serde(default)]
    pub purse: Option<PurseToml>,
    #[serde(default)]
    pub certs_dir: Option<PathBuf>,
    /// Where requests that come through relays are taken ([`crate::onion`]), for the key of the seed in `onion_key_file`. Both or neither.
    #[serde(default)]
    pub onion_bind_addr: Option<String>,
    #[serde(default)]
    pub onion_key_file: Option<PathBuf>,
    /// Of one node that makes batches: the issuer of the network's credentials, for tests.
    #[serde(default)]
    pub credentials: Option<crate::credentials::CredentialsConfig>,
    /// Of any node, one or several: what it brings the network of other chains, and the endpoints that it reads them from.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub relayer: Option<crate::chain_relayer::RelayerConfig>,
    /// Provisioned v2 directory responder or blind-gateway directory (`names-v2/`).
    /// A committee seat directory holds `seat.bin`, `params.bin`, `committee.pin`, `rate.json` and `spent.bin`;
    /// a gateway directory (`light-client` / `sequencer`) holds `seats.json`, `params.bin`, `committee.pin` and `rate.key`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub directory_dir: Option<PathBuf>,
    /// Of one node that makes batches: the setup of the network's directory, signed by its authority, which the node puts on the ledger where it is not there yet.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub directory_setup: Option<PathBuf>,
}

fn is_zero_u64(v: &u64) -> bool {
    *v == 0
}

fn default_poll_ms() -> u64 {
    50
}

fn default_round_timeout_ms() -> u64 {
    1_500
}

fn whole_every() -> std::num::NonZeroU64 {
    crate::again::EVERY
}

fn default_gather_ms() -> u64 {
    crate::anchor::MICRO_BATCH_TARGET_MS
}

impl RoleConfig {
    /// The defaults, without any key.
    pub fn bare(role: RoleKind, bind_addr: &str, wal_dir: PathBuf, network_manifest: PathBuf) -> Self {
        RoleConfig {
            role,
            bind_addr: bind_addr.into(),
            wal_dir,
            network_manifest,
            secret_key_file: None,
            payer_key_file: None,
            member_index: None,
            member_master_seed_file: None,
            flow_secret_file: None,
            flow_zl_prep_file: None,
            step_key_file: None,
            prover_id: None,
            producer_index: None,
            gpu: false,
            threads: None,
            poll_interval_ms: default_poll_ms(),
            round_timeout_ms: default_round_timeout_ms(),
            gather_ms: default_gather_ms(),
            auth_token: None,
            outside: false,
            prover_keys: vec![],
            prover_lamports: 0,
            provers_share_fees: false,
            risk: Default::default(),
            prices: Default::default(),
            purse: None,
            certs_dir: None,
            onion_bind_addr: None,
            onion_key_file: None,
            credentials: None,
            relayer: None,
            directory_dir: None,
            directory_setup: None,
        }
    }

    /// The same for a network whose vault is at `l1_rpc_url`: on a cluster its batches cost lamports, and strangers can ask for them.
    pub fn on_l1(self, l1_rpc_url: &str) -> Self {
        let purse = (self.role == RoleKind::Sequencer && !crate::l1::is_local(l1_rpc_url)).then(|| self.purse.unwrap_or_default());
        RoleConfig { purse, ..self }
    }

    pub fn load(path: impl AsRef<Path>) -> Result<Self, String> {
        let p = path.as_ref();
        let text = fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))?;
        toml::from_str(&text).map_err(|e| format!("{}: {e}", p.display()))
    }

    pub fn save(&self, path: impl AsRef<Path>) -> Result<(), String> {
        let p = path.as_ref();
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        let text = toml::to_string_pretty(self).map_err(|e| format!("serialize role config: {e}"))?;
        fs::write(p, text).map_err(|e| format!("{}: {e}", p.display()))?;
        for_the_owner(p)
    }

    /// The directories that a node of this configuration writes to while it runs: its own, and that of a key which it erases, or beside which it keeps what the key signed. Whatever starts
    /// a node has to let it write there: [`crate::deploy`] makes the units by this, and [`Self::can_write`] looks before the node says anything.
    pub fn writes(&self, m: &NetworkManifest) -> Vec<PathBuf> {
        let key = match self.role {
            // Erased when the first epoch is over, and before that the member does not sign the hand-over.
            RoleKind::Committee => self.member_master_seed_file.as_ref(),
            RoleKind::Sequencer if m.producers.is_some() => self.secret_key_file.as_ref(),
            _ => None,
        };
        let beside = key.and_then(|k| k.parent()).filter(|p| !p.as_os_str().is_empty());
        let mut all = vec![self.wal_dir.clone()];
        all.extend(beside.map(Path::to_path_buf));
        // An issuer's journal, and what its operator tells it to do.
        all.extend(self.credentials.iter().map(|c| c.dir.clone()));
        all
    }

    /// That it can write where [`Self::writes`] says. One that is not there yet is made by the node.
    pub fn can_write(&self, m: &NetworkManifest) -> Result<(), String> {
        self.writes(m).iter().filter(|d| d.exists()).try_for_each(|d| {
            let path = std::ffi::CString::new(d.as_os_str().as_encoded_bytes()).map_err(|_| format!("{}: not a path", d.display()))?;
            // SAFETY: `path` ends in a zero, and the call keeps nothing of it.
            if unsafe { libc::access(path.as_ptr(), libc::W_OK | libc::X_OK) } == 0 {
                return Ok(());
            }
            let e = std::io::Error::last_os_error();
            Err(format!("{}: {e}: this node has to write there while it runs. In a systemd unit the directory belongs in ReadWritePaths", d.display()))
        })
    }
}

/// Nobody but its owner reads `p`: it has a secret in it.
pub(crate) fn for_the_owner(p: &Path) -> Result<(), String> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        fs::set_permissions(p, fs::Permissions::from_mode(0o600)).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    Ok(())
}

/// Bare-metal host assignment inside `cluster.toml` for `solana-squared deploy-systemd`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClusterNodeSpec {
    pub unit_name: String,
    pub role: RoleKind,
    pub ssh_host: String,
    pub ssh_user: String,
    pub bind_addr: String,
    pub public_url: String,
    pub remote_dir: String,
    #[serde(default)]
    pub member_index: Option<u32>,
    #[serde(default)]
    pub prover_id: Option<u32>,
    #[serde(default)]
    pub producer_index: Option<u32>,
    #[serde(default)]
    pub gpu: bool,
}

/// A machine that one of the two relays is put on, which is somebody else's than the machine of the node and of the other relay.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RelayHost {
    pub unit_name: String,
    pub ssh_host: String,
    pub ssh_user: String,
    pub remote_dir: String,
    pub bind_addr: String,
    /// `<host>:<port>` as the hop before reaches it: a wallet the first, the first the second.
    pub addr: String,
}

/// Where the way through the relays is ([`crate::onion::RelayPath`]).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RelayHosts {
    pub first: RelayHost,
    pub second: RelayHost,
    /// The light client's `onion_bind_addr`, and its `<host>:<port>` as the second relay reaches it.
    pub door_bind_addr: String,
    pub door_addr: String,
}

/// Bare-metal multi-host cluster deployment manifest (`cluster.toml`) — zero Kubernetes, zero Docker.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClusterManifest {
    pub cluster_name: String,
    pub l1_rpc_url: String,
    pub binary_path: PathBuf,
    pub network_manifest: PathBuf,
    pub fault_bound: u32,
    pub nodes: Vec<ClusterNodeSpec>,
    /// Without it the deployed network names no relays.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub relays: Option<RelayHosts>,
    /// Where the light client reaches the explorer and what shows the layers, which this deployment does not start. Without them it is where the network's manifest says, and an address of a loopback there
    /// is one of the light client's own host.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub explorer_url: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub layers_url: Option<String>,
}

impl ClusterManifest {
    pub fn load(path: impl AsRef<Path>) -> Result<Self, String> {
        let p = path.as_ref();
        let text = fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))?;
        toml::from_str(&text).map_err(|e| format!("{}: {e}", p.display()))
    }

    pub fn save(&self, path: impl AsRef<Path>) -> Result<(), String> {
        let p = path.as_ref();
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        let text = toml::to_string_pretty(self).map_err(|e| format!("serialize cluster manifest: {e}"))?;
        fs::write(p, text).map_err(|e| format!("{}: {e}", p.display()))
    }
}

/// Write a 32-byte secret (hex-encoded) with strict `0600` owner-only permissions on Unix.
pub fn write_secret_0600(path: impl AsRef<Path>, secret: &[u8; 32]) -> Result<(), String> {
    write_private(path.as_ref(), format!("{}\n", hex::encode(secret)).as_bytes())
}

/// Write `bytes` to a file that its owner alone reads.
pub fn write_private(p: &Path, bytes: &[u8]) -> Result<(), String> {
    use std::io::Write as _;
    if let Some(parent) = p.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    }
    let mut of = fs::OpenOptions::new();
    of.create(true).truncate(true).write(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut of, 0o600);
    let mut f = of.open(p).map_err(|e| format!("{}: {e}", p.display()))?;
    f.write_all(bytes).and_then(|()| f.sync_all()).map_err(|e| format!("{}: {e}", p.display()))
}

/// Load a 32-byte secret seed from either:
/// - a 64-char hex file (`write_secret_0600`),
/// - a Solana CLI 64-byte JSON keypair array `[b0, b1, ..., b63]` (taking the 32-byte secret scalar seed),
/// - or raw 32 bytes.
pub fn load_secret_32(path: impl AsRef<Path>) -> Result<[u8; 32], String> {
    let p = path.as_ref();
    let raw = fs::read(p).map_err(|e| format!("{}: {e}", p.display()))?;
    if raw.len() == 32 {
        return Ok(raw.try_into().expect("32 bytes"));
    }
    let text = String::from_utf8_lossy(&raw);
    let trimmed = text.trim();
    if trimmed.starts_with('[') {
        let arr: Vec<u8> = serde_json::from_str(trimmed).map_err(|e| format!("{}: invalid Solana JSON keypair ({e})", p.display()))?;
        if arr.len() != 64 && arr.len() != 32 {
            return Err(format!("{}: expected 32 or 64 bytes in JSON keypair, got {}", p.display(), arr.len()));
        }
        return Ok(arr[..32].try_into().expect("32 bytes"));
    }
    decode_hex_exact::<32>(&p.display().to_string(), trimmed)
}

/// A manifest's `profile`. A name that is none is an error: read as the lower tier it would make a network that says one thing and checks another.
pub fn profile_named(name: &str) -> Result<BinZkProfile, String> {
    match name.to_ascii_lowercase().as_str() {
        "standard128" => Ok(BinZkProfile::Standard128),
        "everyday80" => Ok(BinZkProfile::Everyday80),
        _ => Err(format!("no profile {name:?}: a network has standard128 or everyday80")),
    }
}

/// The name of a profile, where one is read.
pub(crate) fn a_profile<'de, D: serde::Deserializer<'de>>(d: D) -> Result<String, D::Error> {
    let name = String::deserialize(d)?;
    profile_named(&name).map_err(serde::de::Error::custom)?;
    Ok(name)
}

pub fn load_ed25519_signing_key(path: impl AsRef<Path>) -> Result<SigningKey, String> {
    Ok(SigningKey::from_bytes(&load_secret_32(path)?))
}

pub fn load_solana_keypair(path: impl AsRef<Path>) -> Result<Keypair, String> {
    Ok(Keypair::new_from_array(load_secret_32(path)?))
}

#[cfg(test)]
mod profile_tests {
    use super::*;

    #[test]
    fn note_registration_tracks_both_snapshot_and_address() {
        let (a, b) = ([11; 4], [12; 4]);
        let snapshot = |key| {
            let accounts = vec![(a, step::account(&key, &[7; 4])), (b, step::account(&[2; 4], &[8; 4]))];
            hex::encode(step::Ledger::genesis(accounts, &[]).unwrap().to_snapshot_bytes())
        };
        let first = snapshot([1; 4]);
        assert_eq!(genesis_note_vk(&first, a), Some(wide(&[1; 4])));
        assert_eq!(genesis_note_vk(&first, b), Some(wide(&[2; 4])));
        assert!(genesis_note_vk(&first, [13; 4]).is_none());
        let mut other = snapshot([3; 4]);
        assert_eq!(genesis_note_vk(&other, a), Some(wide(&[3; 4])));
        other.truncate(other.len() - 2);
        assert!(genesis_note_vk(&other, a).is_none());
    }

    #[test]
    fn a_profile_that_is_none_does_not_read_as_the_weaker_one() {
        #[derive(Deserialize)]
        struct Of {
            #[serde(deserialize_with = "a_profile")]
            profile: String,
        }
        assert_eq!((profile_named("Standard128"), profile_named("everyday80")), (Ok(BinZkProfile::Standard128), Ok(BinZkProfile::Everyday80)));
        for name in ["standard-128", "standard", "qrom148", ""] {
            let e = toml::from_str::<Of>(&format!("profile = \"{name}\"")).map(|o| o.profile).unwrap_err().to_string();
            assert!(e.contains("standard128 or everyday80"), "{e}");
        }
    }
}
