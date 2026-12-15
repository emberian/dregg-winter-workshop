// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Live Solana Devnet daemon (`dreggfi-devnetd`) for the post-quantum `DreggFi` stack:
//! - Strictly targets Solana Devnet (pinning exact Devnet genesis hash, refusing Mainnet/Testnet/localnet).
//! - Serves loopback-default (`127.0.0.1:47920`) CORS-scoped JSON routes (`API.md` + blind onion ingress +
//!   `DRGWIBE1` -> `ObliviousDirectory` + `DRGRABE1` + Dark CoW + `PqTlsnFiatCoReceipt`):
//!   `GET /health`, `GET /v1/status`, `GET /v1/sync?after=&limit=`, `POST /v1/devnet/faucet`,
//!   `POST /v1/intent/swap`, `POST /v1/relay/joinsplit`, `POST /v1/payword/open`,
//!   `POST /v1/payword/inference`, `POST /v1/wibe/deposit`, `POST /v1/wibe/claim`,
//!   `GET /v1/receipt/<token>`, `POST /v1/rabe/memo`, `POST /v1/fiat/escrow`,
//!   `POST /v1/admin/sanction`, and `POST /v1/onion/submit` (`dregg-onion` 3-hop Sphinx + `180 B` SURB).
//! - Executes real atomic `FLASH_BEGIN_CORECEIPT_FILL (99) -> SPL Token-Swap (wSOL <-> USDC) ->
//!   FLASH_SETTLE_CORECEIPT_FILL (100)` via Solana `v0` Address Lookup Tables on live Devnet.
//! - Supports both 1-tx `ZkSpineVault` Layerless Spine settlement (`ASSERT_SPINE_TIP`, opcode 80)
//!   and direct L1 `dsig_solana_sbf` + `EXECUTE_POOL5_JOINSPLIT` (opcode 103) settlement.
//! - Verifies `Pool5JoinSplit` (`Standard128`), `Pool5AssociationProof` (`Qrom128`), and
//!   `DTIK0001` PayWord ticks host-side before spending gas or serving `--prove=stapled`
//!   Four-Russians ternary sumcheck + 1-uniform VRF inference receipts.

#![deny(warnings)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, OpenOptions};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

use base64::engine::general_purpose::STANDARD as BASE64;
use base64::Engine;
use bonsai_model::four_russians_sumcheck::{
    fp_from_i64, fp_to_centered_i64, prove_matmul_sumcheck, prove_vrf_inverse_cdf,
    verify_matmul_sumcheck, verify_vrf_inverse_cdf, FourRussiansTranscript, Fp,
    PackedFourRussiansTernary, ProbMerkleSumTree, VrfServerCommitment, WeightCommitment,
};
use dregg_onion::hornet::{
    AffineSurbMode, CompactForwardPacket, SURB_E2E_TAG_LEN,
};
use dreggference_node::chain::{
    derive_ata, missing_ata_ixs, ChainClient, RpcChainClient, MAINNET_GENESIS_HASH,
};
use dreggference_sdk::coreceipt_flash::{
    build_atomic_flash_fill_instructions, ix_deposit_pool5_note, ix_execute_pool5_joinsplit,
    ix_init_pool5, pool5_asset_vault_pda, pool5_nullifier_pda, pool5_pda, pool5_token_vault_pda,
    JoinSplitSplAccounts,
};
use dreggference_sdk::dreggfi_router::{
    pad_onion_reply_plaintext, DarkCoWOrder, InterchainCoWNetter, OnionBlindRelayerIngress,
    OnionBlindRouteKind, PqTlsnFiatPaymentSpec, PqTlsnFiatSessionReplayGuard,
    ONION_MAX_REPLY_PAYLOAD_LEN, ONION_SURB_BYTES_1MAC,
};
use dreggference_sdk::oblivious_naming::{NamingRecord, ObliviousDirectory};
use dreggference_sdk::pool_tab::{
    ix_zk_close_stage, ix_zk_freeze_stage, ix_zk_freeze_vk, ix_zk_init_stage_with_tier,
    ix_zk_init_vk, ix_zk_verify_crank_auto, ixs_zk_grow_stage_packed, zk_stage_pda,
    zk_stage_verified, zk_vk_frozen, zk_vk_pda,
};
use dreggference_sdk::spine_vault::{
    ix_assert_spine_tip, ix_finalize_spine_tip, ix_init_zk_spine_vault, spine_tip_pda,
    zk_spine_vault_pda,
};
use dreggference_sdk::{
    config_pda, ix_compute_unit_limit, ix_init_config, token_2022_program_address,
    token_program_address,
};
use dreggference_wire::anon_pool::{
    zk_stage_payload_off_for_tier, ZK_MAX_CHUNK_LEGACY, ZK_OP_WRITE_STAGE, ZK_OP_WRITE_VK,
    ZK_RECEIPT_TIER,
};
use dreggference_wire::coreceipt_flash::{
    coreceipt_fill_binding, coreceipt_fill_d12_vk, prove_coreceipt_fill, CoReceiptFillWitness,
    DepositPool5NoteArgs, FlashBeginCoReceiptFillArgs, FlashSettleCoReceiptFillArgs, InitPool5Args,
    ShieldedCoReceiptTerms, CORECEIPT_ACTION_FILL, SCHEMA_PQTLSN_ORACLE_V1,
};
use dreggference_wire::pool5::{
    pool5_nullifier, pool5_owner_root, pool5_pk_prf, pool5_scope, DrgPool5Note, Pool5SpendPublic,
    Pool5State, SparsePool5Tree, POOL5_NOTE_PREIMAGE_LEN,
};
use dreggference_wire::pool5_discovery::{v3_envelope, TREE_LAYERLESS_SPINE, TREE_POOL5_L1};
use dreggference_wire::pool5_joinsplit::{
    pool5_joinsplit_memo_hash, pool5_joinsplit_vk, prove_pool5_joinsplit, verify_pool5_joinsplit,
    ExecutePool5JoinSplitArgs, Pool5JoinSplitInput, Pool5JoinSplitPublic,
    Pool5JoinSplitRelayerTerms, Pool5JoinSplitWitness, POOL5_POI_BUS_SCHEMA_V1,
};
use dreggference_wire::pool5_payword::pool5_payword_d12_vk;
use dreggference_wire::pool_spend::QuadStep;
use dreggference_wire::protocol::{
    InitConfigArgs, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS, MIN_UNBOND_SLOTS,
};
use dreggference_wire::spine_vault::{
    outbox_rail, AdmittedLaneVks, InitSpineVaultArgs, SpineBlock, SpineNftTree, SpineObject,
    SpineVaultRules, ZkSpineVault, MIN_ASSERTER_BOND_LAMPORTS, MIN_CHALLENGER_RESPONSE_BOND,
    MIN_SPINE_WINDOW_SLOTS,
};
use dreggference_wire::tab_voucher::{
    keccak256_parts, payword_iterate, TabTickFrame, TabTickVerifier,
};
use dsig_dark_coord::pq_adaptor_sig::{PqPublicKey, PqSignature};
use dsig_dark_coord::sec_gated_release::{
    encrypt_witness_kem_os, extract_blinded_partial_os, wibe_dkg_deal_seat_with_rng,
    wibe_dkg_derive_master_pk, wibe_dkg_finalize_seat, GateCondition, GatePredicateWitness,
    SecAccessPolicy, SecGatedProfile, WitnessKemCiphertext, WitnessKemDkgPrivatePackage,
    WitnessKemMasterPk, WitnessKemParams, WitnessKemSeatShare, WIBE_BLINDED_SHARE_PAYLOAD_BYTES,
};
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_realcrypto::mlkem1024::EK_BYTES as MLKEM1024_EK_BYTES;
use dsig_slab::micro_voleith::{MicroVoleithProfile, MicroVoleithProof, MicroVoleithProver};
use dsig_slab::slab_circuit::LoadedSlabCircuit;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::prover::{verify_solana_slab_host_min_tier, ProvedSlab};
use dsig_solana_wire::wprg::VkView;
use panzk_passkey::prf_custody::{
    compute_owner_root, AuthmeshRabe1Envelope, PrfDirectoryEntry,
    RABE1_FLAG_HAS_WIBE_FALLBACK,
};
use panzk_passkey_wasm::pool5::{
    pool5_spend_vk, seal_pool5_discovery_memo_scoped, Pool5DepthMode,
    Pool5SpendRequest, Pool5VaultInput, Pool5WalletDescriptor, WasmPool5Vault,
};
use panzk_zktls::pqtlsn_bridge::{
    jorts_ev80_verify, pq_seat_key_hash, pqtlsn_seat_keys_digest, JortsEv80SigningKey, PqGroupPolicy,
    PqSeatPin, PqSeatScheme, PqTlsnCommittee, PqTlsnSeatEndorsement, PqTlsnWireStatement,
    JORTS_EV80_PK_LEN, PQTLSN_STATEMENT_MLDSA_CONTEXT,
};
use panzk_zkvm::co_receipt::pqtlsn_statement_commit48;
use panzk_zkvm::dark_batch::DarkSettlementTerms;
use panzk_zkvm::pool5_joinsplit_poi::{
    prove_poi_micro_voleith, verify_poi_micro_voleith, BadDepositGapTree, CleanAssociationTree,
    PoiMode, Pool5PoiPublic, Pool5PoiWitness,
};
use rand_core::{OsRng, RngCore};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use solana_address::Address;
use solana_hash::Hash;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::v0::Message as V0Message;
use solana_message::{AddressLookupTableAccount, Message as LegacyMessage, VersionedMessage};
use solana_program_pack::Pack;
use solana_signer::Signer;
use solana_system_interface::{instruction as system_ix, program as system_program};
use solana_transaction::{versioned::VersionedTransaction, Transaction};
use spl_token_interface::instruction as spl_tok_ix;
use spl_token_interface::state::{Account as SplTokenAccount, Mint as SplTokenMint};
use zeroize::Zeroizing;

const DEFAULT_RPC_URL: &str = "https://api.devnet.solana.com";
const DEVNET_GENESIS_HASH: &str = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
const DEFAULT_BIND: &str = "127.0.0.1:47920";
const DEFAULT_ALLOWED_ORIGIN: &str = "http://127.0.0.1:5173";
const WSOL_MINT_STR: &str = "So11111111111111111111111111111111111111112";
const DEVNET_DREGG_MINT_STR: &str = "3UMgqvvbR6HXDk5fB8heTz9KEYr8vYosNgbNtZHUesca";
const SPL_TOKEN_SWAP_PROGRAM_STR: &str = "SwaPpA9LAaLfeLi3a68M4DjnLqgtticKg6CnyNwgAC8";
const SPL_TOKEN_SWAP_FEE_OWNER_STR: &str = "HfoTxFR1Tm6kGmWgYWD6J7YHVy1UwqSULUGVLXkJqaKN";
const ALT_PROGRAM_STR: &str = "AddressLookupTab1e1111111111111111111111111";
const POOL_DEPTH: usize = 12;
const POI_DEPTH: usize = 6;
const MAX_HTTP_BODY: usize = 16 * 1024 * 1024;
const MAX_HTTP_LINE_BYTES: usize = 4 * 1024;
const MAX_HTTP_HEADER_BYTES: usize = 8 * 1024;
const MAX_HTTP_HEADERS: usize = 64;
const MAX_CONCURRENT_CONNS: usize = 64;
const DEFAULT_SYNC_PAGE_LIMIT: usize = 128;
const MAX_SYNC_PAGE_LIMIT: usize = 256;
const MAX_RABE_MEMOS: usize = 1_024;
const MAX_RABE_B64_CHARS: usize = 5_600;
const MAX_RECEIPT_PICKUP_CACHE: usize = 256;
const FAUCET_WINDOW_SECS: u64 = 60;
const FAUCET_MAX_DRIPS_PER_WINDOW: usize = 5;
const TOY_AI_MODEL_NAME: &str = "Devnet-Toy-Ternary-64x64";
const TOKEN_SWAP_ACCOUNT_LEN: usize = 324;

static ACTIVE_HTTP_CONNS: AtomicUsize = AtomicUsize::new(0);

// -------------------------------------------------------------------------------------------------
// Configuration & Persistent State
// -------------------------------------------------------------------------------------------------

#[derive(Clone, Debug, Serialize, Deserialize)]
struct AssetConfig {
    mint: String,
    decimals: u8,
    token_program: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct AmmPoolConfig {
    swap_program: String,
    swap_state: String,
    swap_authority: String,
    wsol_vault: String,
    usdc_vault: String,
    pool_mint: String,
    fee_account: String,
    trade_fee_num: u64,
    trade_fee_den: u64,
    owner_fee_num: u64,
    owner_fee_den: u64,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct DevnetConfig {
    network: String,
    rpc_url: String,
    genesis_hash: String,
    dreggfi_program_id: String,
    dsig_verifier_program_id: String,
    col_dispute_program_id: String,
    pool_id_hex: String,
    pool5_pda: String,
    pool_scope_hex: String,
    pool_depth: usize,
    poi_depth: usize,
    spine_id_hex: String,
    spine_vault_pda: String,
    spine_rules_verifier: String,
    alt_address: String,
    relayer_pubkey: String,
    relayer_owner_root_hex: String,
    coreceipt_fill_vk_pda: Option<String>,
    joinsplit_vk_pda: Option<String>,
    spend_vk_pda: Option<String>,
    wsol: AssetConfig,
    usdc: AssetConfig,
    dregg: AssetConfig,
    amm: AmmPoolConfig,
    /// The `pqtlsn` notary committee whose endorsements settle fiat escrows. Absent: the daemon
    /// pins a `(2, 3)` devnet committee from `pqtlsn_notary_seat_{0,1,2}.key`
    /// ([`PinnedPqTlsnCommittee::load`]).
    #[serde(default)]
    pqtlsn_committee: Option<PqTlsnCommitteeConfig>,
}

/// One pinned `pqtlsn` notary seat in `config.json`.
#[derive(Clone, Debug, Serialize, Deserialize)]
struct PqTlsnSeatConfig {
    /// `mldsa87`, `mldsa44` or `jorts_ev80`.
    scheme: String,
    /// Jorts tree height (`jorts_ev80` only).
    #[serde(default)]
    height: Option<u8>,
    public_key_b64: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct PqTlsnCommitteeConfig {
    threshold: usize,
    seats: Vec<PqTlsnSeatConfig>,
}

/// Seats and threshold of the devnet committee pinned when `config.json` names none.
const DEVNET_NOTARY_SEATS: usize = 3;
const DEVNET_NOTARY_THRESHOLD: usize = 2;
/// `2^8` one-time Jorts leaves per devnet seat.
const DEVNET_NOTARY_JORTS_HEIGHT: usize = 8;

fn parse_seat_scheme(scheme: &str, height: Option<u64>) -> Result<PqSeatScheme, String> {
    match scheme {
        "mldsa87" => Ok(PqSeatScheme::MlDsa87),
        "mldsa44" => Ok(PqSeatScheme::MlDsa44),
        "jorts_ev80" => Ok(PqSeatScheme::JortsEv80 {
            height: u8::try_from(height.unwrap_or(4)).map_err(|_| "jorts_ev80 height out of range")?,
        }),
        other => Err(format!("unsupported pqtlsn seat scheme '{other}'")),
    }
}

/// The devnet notary signing key of one seat: Jorts Everyday80 from its persisted `0600` seed,
/// with the public seed derived from it, so the seat's public key is a pure function of the file.
fn devnet_notary_signing_key(seed: &[u8; 32]) -> JortsEv80SigningKey {
    let pk_seed_full = keccak256_parts(&[b"DRGPQTLSN/DEVNET-NOTARY/PK-SEED/v1", seed]);
    // A Jorts public key is `pk_seed || root`, two halves of `JORTS_EV80_PK_LEN`.
    let mut pk_seed = [0u8; JORTS_EV80_PK_LEN / 2];
    pk_seed.copy_from_slice(&pk_seed_full[..JORTS_EV80_PK_LEN / 2]);
    JortsEv80SigningKey::generate(*seed, pk_seed, DEVNET_NOTARY_JORTS_HEIGHT)
}

/// The daemon's pinned `pqtlsn` notary committee. Fiat escrow settlement accepts endorsements
/// only from these seats; callers never supply committee keys.
#[derive(Clone)]
struct PinnedPqTlsnCommittee {
    committee: PqTlsnCommittee,
    seat_public_keys: Vec<Vec<u8>>,
    /// `pqtlsn_seat_keys_digest` of the seat keys, which a statement's `seat_keys` must equal.
    seat_keys_digest: [u8; 32],
}

impl PinnedPqTlsnCommittee {
    fn from_seats(threshold: usize, seats: Vec<(PqSeatScheme, Vec<u8>)>) -> Result<Self, String> {
        let mut pins = Vec::with_capacity(seats.len());
        for (scheme, pk) in &seats {
            pins.push(
                PqSeatPin::from_public_key(*scheme, pk)
                    .map_err(|e| format!("invalid pinned pqtlsn seat: {e:?}"))?,
            );
        }
        let committee = PqTlsnCommittee::new(threshold, pins)
            .map_err(|e| format!("invalid pinned PqTlsnCommittee: {e:?}"))?;
        let seat_public_keys: Vec<Vec<u8>> = seats.into_iter().map(|(_, pk)| pk).collect();
        let refs: Vec<&[u8]> = seat_public_keys.iter().map(Vec::as_slice).collect();
        let seat_keys_digest = pqtlsn_seat_keys_digest(&refs);
        Ok(Self { committee, seat_public_keys, seat_keys_digest })
    }

    /// The committee `config.json` pins, or else the devnet committee whose seat seeds are the
    /// `0600` keyfiles `pqtlsn_notary_seat_{i}.key` in `state_dir`, created from the OS CSPRNG on
    /// first start.
    fn load(state_dir: &Path, cfg: Option<&PqTlsnCommitteeConfig>) -> Result<Self, String> {
        if let Some(c) = cfg {
            let mut seats = Vec::with_capacity(c.seats.len());
            for s in &c.seats {
                let scheme = parse_seat_scheme(&s.scheme, s.height.map(u64::from))?;
                let pk = BASE64
                    .decode(&s.public_key_b64)
                    .map_err(|e| format!("config.json pqtlsn seat public_key_b64: {e}"))?;
                seats.push((scheme, pk));
            }
            return Self::from_seats(c.threshold, seats);
        }
        let mut seats = Vec::with_capacity(DEVNET_NOTARY_SEATS);
        for i in 0..DEVNET_NOTARY_SEATS {
            let path = state_dir.join(format!("pqtlsn_notary_seat_{i}.key"));
            let seed = if path.exists() {
                read_secret_keyfile_0600(&path)?
            } else {
                let mut s = Zeroizing::new([0u8; 32]);
                OsRng.fill_bytes(&mut s[..]);
                write_secret_keyfile_0600(&path, &s[..])?;
                s
            };
            let pk = devnet_notary_signing_key(&seed).public_key().to_vec();
            seats.push((
                PqSeatScheme::JortsEv80 { height: DEVNET_NOTARY_JORTS_HEIGHT as u8 },
                pk,
            ));
        }
        Self::from_seats(DEVNET_NOTARY_THRESHOLD, seats)
    }

    fn status_json(&self) -> Value {
        json!({
            "threshold": self.committee.threshold(),
            "seats": self
                .committee
                .seats()
                .iter()
                .zip(&self.seat_public_keys)
                .map(|(pin, pk)| json!({
                    "scheme_tag": hex_encode(&pin.scheme.tag_bytes()),
                    "public_key_b64": BASE64.encode(pk),
                }))
                .collect::<Vec<_>>(),
            "seat_keys_digest": hex_encode(&self.seat_keys_digest),
            "committee_digest": hex_encode(&self.committee.digest()),
        })
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct RecentTx {
    tx_signature: String,
    kind: String,
    explorer_url: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct LeafEntry {
    leaf_index: u32,
    note_cm_hex: String,
    // Only on output zero of a v3 JoinSplit. Its position and both commitments
    // come from the two actual leaf records, never from the relay request.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    discovery_v3: Option<Box<DiscoveryPair>>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct DiscoveryPair {
    tx_signature: String,
    memo_hash: String,
    memos: [String; 2],
}

impl DiscoveryPair {
    fn validate(&self, tree: LeafTree) -> Result<(), String> {
        let tree_id = match tree {
            LeafTree::Pool5L1 => TREE_POOL5_L1,
            LeafTree::LayerlessSpine => TREE_LAYERLESS_SPINE,
        };
        let mut raw = [Vec::new(), Vec::new()];
        for (slot, (encoded, bytes)) in self.memos.iter().zip(&mut raw).enumerate() {
            *bytes = BASE64.decode(encoded).map_err(|e| format!("invalid v3 memo base64: {e}"))?;
            v3_envelope(bytes, tree_id, slot as u8)
                .ok_or_else(|| format!("invalid {} v3 discovery frame at slot {slot}", tree.as_str()))?;
        }
        if pool5_joinsplit_memo_hash(&[&raw[0], &raw[1]]) != hex_decode_fixed::<32>(&self.memo_hash)? {
            return Err("memo_hash does not match drgdisc3_memos".into());
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct WibeEscrowRecord {
    escrow_id_hex: String,
    gate_id_hex: String,
    asset: String,
    #[serde(default)]
    escrow_asset_mint_hex: String,
    amount: u64,
    escrow_leaf_index: u32,
    escrow_note_cm_hex: String,
    #[serde(default)]
    expected_escrow_nf_hex: String,
    wibe_memo_hash_hex: String,
    l1_anchor_64b_hex: String,
    wibe_ct_b64: String,
    claimed: bool,
    /// Spine-tree indices of the sweep outputs (`ledger.spine_leaves`).
    claimed_leaf_indices: Vec<u32>,
}

/// Persisted replay log entry used to rebuild `ObliviousDirectory` graduated slots across restarts
/// (replacing the legacy unverified `graduated_directory` map; `#4`).
#[derive(Clone, Debug, Serialize, Deserialize)]
struct PersistedWibeGraduation {
    gate_id_hex: String,
    owner_root_hex: String,
    pk_prf_hex: String,
    ek_1024_b64: String,
    guardian_policy_root_hex: String,
    escrow_nullifier_hex: String,
    lease_era: u64,
}

/// Persisted funded PayWord channel anchor + last consumed tick across restarts (`#13`).
#[derive(Clone, Debug, Serialize, Deserialize)]
struct PersistedPaywordChannel {
    tab_id_hex: String,
    allowance_id_hex: String,
    pay_root_hex: String,
    chain_id_hex: String,
    owner_root_hex: String,
    funding_leaf_index: u32,
    funding_note_cm_hex: String,
    max_ticks: u32,
    unit_price: u64,
    last_consumed_tick: u32,
    #[serde(default)]
    last_consumed_preimage_hex: Option<String>,
}

/// Persisted funded Flappy DREGGon bounty escrow settled via Law #1 Lean-SLBC `FDRP0002` proof
/// (`POST /v1/flappy/bounty`, `W5_10 #36`, `FD-04`).
#[derive(Clone, Debug, Serialize, Deserialize)]
struct PersistedFlappyBountyEscrow {
    escrow_id_hex: String,
    dungeon_root_hex: String,
    #[serde(default)]
    prover_pk_commit_hex: String,
    bounty_amount: u64,
    claimed: bool,
    #[serde(default)]
    claim_tx_id: Option<String>,
    #[serde(default)]
    bounty_nullifier_hex: Option<String>,
}

/// A `DRGPOOL5` note nullifier consumed by a settlement that never reaches `DRGPOOL5`
/// (`ASSERT_SPINE_TIP` or daemon-local). The on-chain pool cannot see these spends, so the daemon
/// refuses them on every route, including `direct_l1`.
#[derive(Clone, Debug, Serialize, Deserialize)]
struct CrossLayerSpentNullifier {
    nullifier_hex: String,
    /// The route that consumed it: `joinsplit_layerless_spine`, `wibe_sweep_and_graduate`,
    /// `dark_cow_netting` or `fiat_escrow_funding`.
    route: String,
}

/// A funded `pqtlsn` Web2/Fiat -> Shielded CoReceipt escrow (`POST /v1/fiat/escrow`). The escrow
/// note is `cm_out0` of a verified `Pool5JoinSplit` that spent `funding_nullifiers_hex`, so the
/// proceeds a settlement mints are backed by value taken out of real notes.
#[derive(Clone, Debug, Serialize, Deserialize)]
struct PersistedFiatEscrow {
    escrow_id_hex: String,
    asset: String,
    asset_mint_hex: String,
    /// Spine-tree index of the escrow note.
    escrow_leaf_index: u32,
    /// The escrow note's nullifier, spent by the settlement.
    escrow_nullifier_hex: String,
    expected_status: String,
    expected_recipient_iban_hash: String,
    min_amount_cents: u64,
    escrow_amount: u64,
    expected_server_id_hex: String,
    min_timestamp: u64,
    max_timestamp: u64,
    /// Digest of the daemon's pinned `PqTlsnCommittee` at lock time; settlement requires the
    /// committee to be unchanged.
    committee_digest_hex: String,
    funding_input_tree: String,
    funding_nullifiers_hex: [String; 2],
    /// Spine-tree index of the funding JoinSplit's change output.
    change_leaf_index: u32,
    claimed: bool,
    #[serde(default)]
    proceeds_leaf_index: Option<u32>,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
struct PersistedLedger {
    leaves: Vec<LeafEntry>,
    drgdisc2_memos_b64: Vec<String>,
    spent_nullifiers_hex: Vec<String>,
    spine_tip_height: u64,
    recent_txs: Vec<RecentTx>,
    #[serde(default)]
    wibe_escrows: Vec<WibeEscrowRecord>,
    #[serde(default)]
    drgrabe1_memos_b64: Vec<String>,
    #[serde(default)]
    drgrabe1_digests_hex: Vec<String>,
    #[serde(default)]
    wibe_graduations: Vec<PersistedWibeGraduation>,
    #[serde(default)]
    sanctioned_leaves: Vec<u64>,
    #[serde(default)]
    payword_channels: Vec<PersistedPaywordChannel>,
    #[serde(default)]
    consumed_fiat_sessions: Vec<(String, String)>,
    #[serde(default)]
    onion_worker_replay_entries: Vec<(u64, String)>,
    #[serde(default)]
    flappy_bounties: Vec<PersistedFlappyBountyEscrow>,
    #[serde(default)]
    flappy_claimed_nullifiers_hex: Vec<String>,
    /// Commitments the daemon settles outside `DRGPOOL5`: outputs asserted onto `ZkSpineVault`
    /// (`ASSERT_SPINE_TIP`) and daemon-local settlements with no on-chain insert (Dark CoW netting,
    /// `pqtlsn` fiat escrows and proceeds). Indexed in the spine tree, never in `leaves`, which
    /// stays leaf-for-leaf equal to `DRGPOOL5`.
    #[serde(default)]
    spine_leaves: Vec<LeafEntry>,
    /// `DRGDISC2` memos for `spine_leaves`; the leaf indices sealed inside refer to the spine tree.
    #[serde(default)]
    spine_drgdisc2_memos_b64: Vec<String>,
    /// Every `DRGPOOL5` nullifier spent off `DRGPOOL5`; each is also in `spent_nullifiers_hex`.
    #[serde(default)]
    cross_layer_spent_l1_nullifiers: Vec<CrossLayerSpentNullifier>,
    /// Funded fiat escrows, claimed or not.
    #[serde(default)]
    fiat_escrows: Vec<PersistedFiatEscrow>,
    /// Nullifiers inserted into the `ZkSpineVault` nullifier tree by confirmed `ASSERT_SPINE_TIP`
    /// blocks, in insertion order; replayed into `spine_nft` at startup.
    #[serde(default)]
    spine_nft_nullifiers_hex: Vec<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct WibeCohortPublicFile {
    crs_seed_hex: String,
    mpk_hash_hex: String,
    threshold: usize,
    num_seats: usize,
}

struct WibeCohortState {
    params: WitnessKemParams,
    mpk: WitnessKemMasterPk,
    shares: Vec<WitnessKemSeatShare>,
}

fn write_secret_keyfile_0600(path: &Path, secret_bytes: &[u8]) -> Result<(), String> {
    let tmp = path.with_extension("key.tmp");
    let mut opts = OpenOptions::new();
    opts.write(true).create(true).truncate(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let mut f = opts
        .open(&tmp)
        .map_err(|e| format!("create secret keyfile {}: {e}", tmp.display()))?;
    f.write_all(secret_bytes)
        .map_err(|e| format!("write secret keyfile {}: {e}", tmp.display()))?;
    f.sync_all()
        .map_err(|e| format!("sync secret keyfile {}: {e}", tmp.display()))?;
    drop(f);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&tmp, fs::Permissions::from_mode(0o600))
            .map_err(|e| format!("chmod 0600 {}: {e}", tmp.display()))?;
    }
    fs::rename(&tmp, path).map_err(|e| format!("rename secret keyfile {}: {e}", path.display()))?;
    Ok(())
}

fn read_secret_keyfile_0600(path: &Path) -> Result<Zeroizing<[u8; 32]>, String> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let meta = fs::metadata(path)
            .map_err(|e| format!("stat secret keyfile {}: {e}", path.display()))?;
        let mode = meta.permissions().mode() & 0o777;
        if (mode & 0o077) != 0 {
            return Err(format!(
                "refusing insecure permissions {mode:04o} on {} (must be 0600)",
                path.display()
            ));
        }
    }
    let raw = Zeroizing::new(
        fs::read(path).map_err(|e| format!("read secret keyfile {}: {e}", path.display()))?,
    );
    if raw.len() != 32 {
        return Err(format!(
            "secret keyfile {} must be 32 raw bytes, got {}",
            path.display(),
            raw.len()
        ));
    }
    let mut seed = Zeroizing::new([0u8; 32]);
    seed.copy_from_slice(&raw);
    Ok(seed)
}

impl WibeCohortState {
    /// Load or initialize an OS-CSPRNG `(2, 3)` `DRGWIBE1` cohort whose independent seat seeds
    /// are persisted in separate `0600` keyfiles (`wibe_seat_{0,1,2}.key`) and zeroized in RAM
    /// (zero derivation from public `pool_id`/`spine_id`).
    fn load_or_init_os_keyfiles(state_dir: &Path) -> Result<Self, String> {
        let pub_path = state_dir.join("wibe_cohort_public.json");
        let num_seats = 3usize;
        let threshold = 2usize;

        let (crs_seed, expected_mpk_hash, seat_seeds): ([u8; 32], Option<[u8; 32]>, Vec<Zeroizing<[u8; 32]>>) =
            if pub_path.exists() {
                let raw = fs::read_to_string(&pub_path)
                    .map_err(|e| format!("read {}: {e}", pub_path.display()))?;
                let meta: WibeCohortPublicFile = serde_json::from_str(&raw)
                    .map_err(|e| format!("corrupt {}: {e}", pub_path.display()))?;
                if meta.threshold != threshold || meta.num_seats != num_seats {
                    return Err("unsupported persisted WIBE cohort geometry".into());
                }
                let crs = hex_decode_fixed::<32>(&meta.crs_seed_hex)?;
                let mpk_h = hex_decode_fixed::<32>(&meta.mpk_hash_hex)?;
                let mut seeds = Vec::with_capacity(num_seats);
                for i in 0..num_seats {
                    let seat_path = state_dir.join(format!("wibe_seat_{i}.key"));
                    seeds.push(read_secret_keyfile_0600(&seat_path)?);
                }
                (crs, Some(mpk_h), seeds)
            } else {
                let mut crs = [0u8; 32];
                OsRng.fill_bytes(&mut crs);
                let mut seeds = Vec::with_capacity(num_seats);
                for i in 0..num_seats {
                    let mut s = Zeroizing::new([0u8; 32]);
                    OsRng.fill_bytes(&mut s[..]);
                    let seat_path = state_dir.join(format!("wibe_seat_{i}.key"));
                    write_secret_keyfile_0600(&seat_path, &s[..])?;
                    seeds.push(s);
                }
                (crs, None, seeds)
            };

        let params = WitnessKemParams::setup(
            SecGatedProfile::Standard128,
            SecAccessPolicy::ExactThreshold {
                threshold,
                num_seats,
            },
            crs_seed,
        )
        .map_err(|e| format!("WitnessKemParams::setup: {e:?}"))?;

        let mut broadcasts = Vec::with_capacity(num_seats);
        let mut all_pkgs = Vec::with_capacity(num_seats);
        for (i, seed_i) in seat_seeds.iter().enumerate() {
            let mut seat_rng = XofRng::from_seed(**seed_i);
            let (b_i, pkgs_i) = wibe_dkg_deal_seat_with_rng(&params, i, &mut seat_rng)
                .map_err(|e| format!("wibe_dkg_deal_seat_with_rng({i}): {e:?}"))?;
            broadcasts.push(b_i);
            all_pkgs.push(pkgs_i);
        }
        drop(seat_seeds);

        let mpk = wibe_dkg_derive_master_pk(&params, &broadcasts)
            .map_err(|e| format!("wibe_dkg_derive_master_pk: {e:?}"))?;
        let mut shares = Vec::with_capacity(num_seats);
        for j in 0..num_seats {
            let incoming_j: Vec<WitnessKemDkgPrivatePackage> =
                (0..num_seats).map(|i| all_pkgs[i][j].clone()).collect();
            shares.push(
                wibe_dkg_finalize_seat(&params, j, &broadcasts, &incoming_j)
                    .map_err(|e| format!("wibe_dkg_finalize_seat({j}): {e:?}"))?,
            );
        }

        let actual_mpk_hash = mpk.mpk_hash();
        if let Some(exp) = expected_mpk_hash {
            if actual_mpk_hash != exp {
                return Err(
                    "reconstructed WIBE cohort mpk_hash does not match wibe_cohort_public.json"
                        .into(),
                );
            }
        } else {
            let pub_meta = WibeCohortPublicFile {
                crs_seed_hex: hex_encode(&crs_seed),
                mpk_hash_hex: hex_encode(&actual_mpk_hash),
                threshold,
                num_seats,
            };
            let bytes = serde_json::to_vec_pretty(&pub_meta).map_err(|e| e.to_string())?;
            let tmp = pub_path.with_extension("json.tmp");
            fs::write(&tmp, bytes).map_err(|e| format!("write {}: {e}", tmp.display()))?;
            fs::rename(&tmp, &pub_path)
                .map_err(|e| format!("rename {}: {e}", pub_path.display()))?;
        }
        Ok(Self {
            params,
            mpk,
            shares,
        })
    }
}

struct PaywordTabState {
    pay_root: [u8; 32],
    chain_id: [u8; 32],
    owner_root: [u8; 32],
    funding_leaf_index: u32,
    funding_note_cm: [u8; 32],
    max_ticks: u32,
    unit_price: u64,
    verifier: TabTickVerifier,
}

/// Verified maker order resting in the daemon's live Dark CoW netting book (`#33`).
#[derive(Clone)]
struct RestingDarkCoWOrder {
    order_id: [u8; 32],
    sell_mint: [u8; 32],
    buy_mint: [u8; 32],
    terms: ShieldedCoReceiptTerms,
    fill_secret: [u8; 32],
    order_note: DrgPool5Note,
    order_leaf_idx: u32,
    desc: Pool5WalletDescriptor,
    spent_nfs_from_proof: Vec<[u8; 32]>,
}

/// A [`PersistedFiatEscrow`] decoded for settlement (`#32`).
#[derive(Clone)]
struct FiatEscrowView {
    escrow_id: [u8; 32],
    asset_key: String,
    asset_mint: [u8; 32],
    escrow_leaf_index: u32,
    escrow_nf: [u8; 32],
    spec: PqTlsnFiatPaymentSpec,
    expected_server_id: [u8; 32],
    min_timestamp: u64,
    max_timestamp: u64,
    committee_digest: Vec<u8>,
    claimed: bool,
}

impl FiatEscrowView {
    fn decode(p: &PersistedFiatEscrow) -> Result<Self, String> {
        Ok(Self {
            escrow_id: hex_decode_fixed::<32>(&p.escrow_id_hex)?,
            asset_key: p.asset.clone(),
            asset_mint: hex_decode_fixed::<32>(&p.asset_mint_hex)?,
            escrow_leaf_index: p.escrow_leaf_index,
            escrow_nf: hex_decode_fixed::<32>(&p.escrow_nullifier_hex)?,
            spec: PqTlsnFiatPaymentSpec {
                expected_status: p.expected_status.clone(),
                expected_recipient_iban_hash: p.expected_recipient_iban_hash.clone(),
                min_amount_cents: p.min_amount_cents,
                escrow_usdc_amount: p.escrow_amount,
            },
            expected_server_id: hex_decode_fixed::<32>(&p.expected_server_id_hex)?,
            min_timestamp: p.min_timestamp,
            max_timestamp: p.max_timestamp,
            committee_digest: hex_decode_vec_bounded(&p.committee_digest_hex, 64)?,
            claimed: p.claimed,
        })
    }
}

struct StapledAiModel {
    weight: PackedFourRussiansTernary,
    weight_commit: WeightCommitment,
    vocab: Vec<&'static str>,
}

impl StapledAiModel {
    fn new() -> Self {
        let rows = 64usize;
        let cols = 64usize;
        let mut trits = vec![0i8; rows * cols];
        let mut state: u64 = 0xD2E6_6F1B_0A5A_122B;
        for t in &mut trits {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            *t = match state % 3 {
                0 => -1,
                1 => 0,
                _ => 1,
            };
        }
        let weight = PackedFourRussiansTernary::from_trits(rows, cols, &trits)
            .expect("64x64 ternary projection");
        let weight_commit = weight.commitment();
        let vocab = vec![
            "Post-quantum", "DreggFi", "settled", "on", "Solana", "Devnet:", "zero", "elliptic",
            "curves,", "TurboSHAKE256", "Merkle", "roots,", "ML-KEM-1024", "stealth", "memos,",
            "and", "Standard128", "Akita", "Four-Russians", "ternary", "sumcheck", "verified",
            "with", "1-uniform", "VRF", "inverse-CDF", "sampling", "over", "Fp61", "extension",
            "fields.", "Atomic", "CoReceipt", "flash", "swaps", "route", "wSOL", "<->", "USDC",
            "liquidity", "without", "solver", "capital", "while", "Layerless", "Spine", "tips",
            "commit", "gasless", "JoinSplit", "transitions", "under", "Qrom128", "Proof-of-",
            "Innocence", "clean-set", "and", "sorted-gap", "invariants", "at", "sub-second",
            "finality", "across", "Bonsai-2-2B.",
        ];
        Self {
            weight,
            weight_commit,
            vocab,
        }
    }

    fn infer_stapled(
        &self,
        model_name: &str,
        prompt: &str,
        tick: u32,
        tab_id: &[u8; 32],
        tick_frame_bytes: &[u8],
    ) -> Result<(String, Value, bool), String> {
        let cols = self.weight.cols();
        let seed = keccak256_parts(&[
            b"DRGSTPL1/PROMPT-ACT/v1",
            model_name.as_bytes(),
            prompt.as_bytes(),
            &tick.to_le_bytes(),
            tab_id,
        ]);
        let mut x_i64 = Vec::with_capacity(cols);
        let mut x = Vec::with_capacity(cols);
        for i in 0..cols {
            let h = keccak256_parts(&[b"ACT", &seed, &(i as u32).to_le_bytes()]);
            let v = (u64::from_le_bytes(h[..8].try_into().unwrap()) % 17) as i64 - 8;
            x_i64.push(v);
            x.push(fp_from_i64(v));
        }
        // Compute exact y = W * x over Fp61.
        let y_i64 = self.weight.cleartext_gemv_i64(&x_i64);
        let y: Vec<Fp> = y_i64.iter().map(|&v| fp_from_i64(v)).collect();
        let domain = format!("DRGSTPL1/{model_name}/tick/{tick}");
        let mut prover_tr = FourRussiansTranscript::new(domain.as_bytes());
        let proof = prove_matmul_sumcheck(&mut prover_tr, &self.weight, self.weight_commit, &x, &y, 1)
            .map_err(|e| format!("prove_matmul_sumcheck: {e}"))?;
        let mut verifier_tr = FourRussiansTranscript::new(domain.as_bytes());
        verify_matmul_sumcheck(
            &mut verifier_tr,
            &proof,
            &self.weight,
            self.weight_commit,
            &x,
            &y,
        )
        .map_err(|e| format!("verify_matmul_sumcheck: {e}"))?;

        let probs: Vec<u64> = y
            .iter()
            .map(|&v| (fp_to_centered_i64(v).unsigned_abs() % 1024) + 1)
            .collect();
        let prob_tree = ProbMerkleSumTree::build(&probs)
            .map_err(|e| format!("ProbMerkleSumTree::build: {e}"))?;
        let client_nonce = keccak256_parts(&[b"DRGSTPL1/CLIENT-NONCE/v1", tick_frame_bytes]);
        let mut server_nonce = [0u8; 32];
        OsRng.fill_bytes(&mut server_nonce);
        let server_commit = VrfServerCommitment::commit(&server_nonce);
        let transcript_root = keccak256_parts(&[
            b"DRGSTPL1/TRANSCRIPT/v1",
            &proof.weight_commit.root,
            &proof.x_commit,
            &proof.y_commit,
        ]);
        let vrf_proof = prove_vrf_inverse_cdf(
            &prob_tree,
            client_nonce,
            server_commit,
            server_nonce,
            transcript_root,
            u64::from(tick),
        )
        .map_err(|e| format!("prove_vrf_inverse_cdf: {e}"))?;
        verify_vrf_inverse_cdf(
            &vrf_proof,
            client_nonce,
            server_commit,
            transcript_root,
            prob_tree.root(),
            prob_tree.total_mass(),
            u64::from(tick),
        )
        .map_err(|e| format!("verify_vrf_inverse_cdf: {e}"))?;

        let start = vrf_proof.token_id % self.vocab.len();
        let mut words = Vec::with_capacity(14);
        for i in 0..14 {
            words.push(self.vocab[(start + i) % self.vocab.len()]);
        }
        let token_output = format!(
            "[{} · tick #{}] {}",
            model_name,
            tick,
            words.join(" ")
        );
        let round_polys_export: Vec<[[String; 5]; 3]> = proof
            .round_polys
            .iter()
            .map(|p| {
                let fmt5 = |e: bonsai_model::four_russians_sumcheck::B61Ext5| {
                    let limbs = e.to_raw_u64s();
                    [
                        limbs[0].to_string(),
                        limbs[1].to_string(),
                        limbs[2].to_string(),
                        limbs[3].to_string(),
                        limbs[4].to_string(),
                    ]
                };
                [fmt5(p.0), fmt5(p.1), fmt5(p.2)]
            })
            .collect();
        let receipt = json!({
            "verified": true,
            "format": "DRGSTPL1",
            "prove_mode": "stapled",
            "security_tier": "Standard128",
            "model": TOY_AI_MODEL_NAME,
            "requested_model": model_name,
            "tick": tick,
            "weight_commitment": hex_encode(&self.weight_commit.root),
            "x_commit": hex_encode(&proof.x_commit),
            "y_commit": hex_encode(&proof.y_commit),
            "sumcheck_rounds": proof.round_polys.len(),
            "sumcheck_round_polys": round_polys_export,
            "vrf_client_nonce": hex_encode(&client_nonce),
            "vrf_server_commit": hex_encode(&server_commit.0),
            "vrf_prob_root": hex_encode(&vrf_proof.prob_root),
            "vrf_total_mass": vrf_proof.total_mass.to_string(),
            "vrf_u_t": vrf_proof.u_t.to_string(),
            "selected_token_id": vrf_proof.token_id,
            "transcript_root": hex_encode(&transcript_root),
        });
        Ok((token_output, receipt, true))
    }
}

/// Which note-commitment tree a leaf lives in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LeafTree {
    /// The on-chain `DRGPOOL5` `Pool5State` tree, mirrored by `DaemonState::tree`.
    Pool5L1,
    /// Everything settled outside `DRGPOOL5` (spine-asserted or daemon-local), mirrored by
    /// `DaemonState::spine`.
    LayerlessSpine,
}

impl LeafTree {
    fn parse(raw: &str) -> Option<Self> {
        match raw {
            "pool5_l1" | "pool5" => Some(LeafTree::Pool5L1),
            "layerless_spine" | "spine" => Some(LeafTree::LayerlessSpine),
            _ => None,
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            LeafTree::Pool5L1 => "pool5_l1",
            LeafTree::LayerlessSpine => "layerless_spine",
        }
    }
}

/// Settlement route of a relayed `Pool5JoinSplit`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum JoinSplitSettlement {
    /// `ASSERT_SPINE_TIP` on `ZkSpineVault`; outputs go to the spine tree.
    LayerlessSpine,
    /// `EXECUTE_POOL5_JOINSPLIT` on `DRGPOOL5`; outputs are inserted on-chain.
    DirectL1,
}

impl JoinSplitSettlement {
    fn parse(raw: &str) -> Option<Self> {
        match raw {
            "layerless_spine" => Some(Self::LayerlessSpine),
            "direct_l1" => Some(Self::DirectL1),
            _ => None,
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::LayerlessSpine => "layerless_spine",
            Self::DirectL1 => "direct_l1",
        }
    }

    fn output_tree(self) -> LeafTree {
        match self {
            Self::LayerlessSpine => LeafTree::LayerlessSpine,
            Self::DirectL1 => LeafTree::Pool5L1,
        }
    }

    /// Whether inputs proven against `tree` can be spent on this route. `DRGPOOL5` only knows its
    /// own roots, so direct L1 settlement can never spend a spine output.
    fn accepts_inputs_from(self, tree: LeafTree) -> bool {
        match self {
            Self::LayerlessSpine => true,
            Self::DirectL1 => tree == LeafTree::Pool5L1,
        }
    }
}

/// Mirror of the commitments the daemon settles outside `DRGPOOL5`: outputs asserted onto
/// `ZkSpineVault` and daemon-local settlements (Dark CoW netting, `pqtlsn` fiat). These leaves never
/// enter on-chain `DRGPOOL5`, so they get their own tree (indices from 0), root set, and association
/// trees for Proof-of-Innocence. The `bad_gap` tree stays empty: sanctions name `DRGPOOL5`
/// deposit indices.
#[derive(Clone)]
struct SpineLeafMirror {
    tree: SparsePool5Tree,
    known_roots: BTreeSet<[u8; 32]>,
    clean_assoc: CleanAssociationTree,
    bad_gap: BadDepositGapTree,
}

impl SpineLeafMirror {
    /// Rebuild from the persisted `spine_leaves`, checking each recorded index.
    fn replay(cfg: &DevnetConfig, entries: &[LeafEntry]) -> Result<Self, String> {
        let (tree, known_roots, clean_assoc) =
            replay_leaf_entries(cfg, entries, LeafTree::LayerlessSpine)?;
        Ok(Self {
            tree,
            known_roots,
            clean_assoc,
            bad_gap: BadDepositGapTree::new(cfg.poi_depth).map_err(|e| format!("{e:?}"))?,
        })
    }
}

/// Insert `cm` into a pool tree and its clean-association tree, prechecking both capacities so a
/// failure leaves every structure untouched. Returns `(leaf_index, new_root)`.
fn insert_mirrored_leaf(
    cfg: &DevnetConfig,
    which: LeafTree,
    tree: &mut SparsePool5Tree,
    clean_assoc: &mut CleanAssociationTree,
    known_roots: &mut BTreeSet<[u8; 32]>,
    cm: [u8; 32],
) -> Result<(u32, [u8; 32]), String> {
    let label = which.as_str();
    let pool_cap = 1u64 << (2 * cfg.pool_depth);
    let poi_cap = 1u64 << (2 * cfg.poi_depth);
    let next_idx = u64::from(tree.len());
    if next_idx >= pool_cap {
        return Err(format!("{label} tree full"));
    }
    if next_idx >= poi_cap {
        return Err(format!(
            "{label} clean association tree full at capacity {poi_cap} (poi_depth={})",
            cfg.poi_depth
        ));
    }
    let mut clean_clone = clean_assoc.clone();
    clean_clone
        .insert_clean(next_idx, cm)
        .map_err(|e| format!("{label} clean_assoc precheck failed: {e:?}"))?;
    let (idx, root) = tree.insert(cm).ok_or_else(|| format!("{label} tree full"))?;
    *clean_assoc = clean_clone;
    known_roots.insert(root);
    Ok((idx, root))
}

/// Replay persisted leaves into a fresh tree, its root history, and its clean-association tree,
/// rejecting a ledger whose recorded indices disagree with the replay.
fn replay_leaf_entries(
    cfg: &DevnetConfig,
    entries: &[LeafEntry],
    which: LeafTree,
) -> Result<(SparsePool5Tree, BTreeSet<[u8; 32]>, CleanAssociationTree), String> {
    let mut tree = SparsePool5Tree::new(cfg.pool_depth).ok_or("invalid pool_depth")?;
    let mut known_roots = BTreeSet::new();
    known_roots.insert(tree.root());
    let mut clean_assoc = CleanAssociationTree::new(cfg.poi_depth).map_err(|e| format!("{e:?}"))?;
    for entry in entries {
        let cm = hex_decode_fixed::<32>(&entry.note_cm_hex)?;
        if let Some(pair) = &entry.discovery_v3 {
            pair.validate(which)?;
            let next = entries.get(entry.leaf_index as usize + 1)
                .ok_or("corrupt ledger.json: missing second v3 leaf")?;
            if next.discovery_v3.is_some() {
                return Err("corrupt ledger.json: overlapping v3 discovery pairs".into());
            }
        }
        let (idx, _) =
            insert_mirrored_leaf(cfg, which, &mut tree, &mut clean_assoc, &mut known_roots, cm)
                .map_err(|e| format!("replay {}: {e}", which.as_str()))?;
        if idx != entry.leaf_index {
            return Err(format!(
                "corrupt ledger.json: {} leaf_index {} != replayed index {idx}",
                which.as_str(),
                entry.leaf_index
            ));
        }
    }
    Ok((tree, known_roots, clean_assoc))
}

/// Fail closed unless the local `DRGPOOL5` mirror equals the on-chain `Pool5State` exactly.
fn check_pool5_mirror_parity<D: AsRef<[u8]>>(
    onchain: &Pool5State<D>,
    tree: &SparsePool5Tree,
) -> Result<(), String> {
    if onchain.next_leaf_index() != tree.len() || onchain.current_root() != tree.root() {
        return Err(format!(
            "fail-closed: local mirror (leaves={}, root={}) diverges from on-chain DRGPOOL5 (leaves={}, root={})",
            tree.len(),
            hex_encode(&tree.root()),
            onchain.next_leaf_index(),
            hex_encode(&onchain.current_root()),
        ));
    }
    Ok(())
}

/// Copy of every mirror structure a settlement commit may mutate, restored wholesale when the
/// commit or its `ledger.json` persist fails.
struct MirrorSnapshot {
    ledger: PersistedLedger,
    tree: SparsePool5Tree,
    known_roots: BTreeSet<[u8; 32]>,
    clean_assoc: CleanAssociationTree,
    spent_nullifiers: BTreeSet<[u8; 32]>,
    cross_layer_spent_l1: BTreeSet<[u8; 32]>,
    spine: SpineLeafMirror,
}

struct DaemonState {
    state_dir: PathBuf,
    cfg: DevnetConfig,
    min_tier: SolanaSecurityTier,
    admin_token: String,
    allowed_origin: String,
    relayer: Keypair,
    rpc: RpcChainClient,
    ledger: PersistedLedger,
    tree: SparsePool5Tree,
    known_roots: BTreeSet<[u8; 32]>,
    spent_nullifiers: BTreeSet<[u8; 32]>,
    /// `DRGPOOL5` nullifiers spent off `DRGPOOL5` (`ledger.cross_layer_spent_l1_nullifiers`).
    cross_layer_spent_l1: BTreeSet<[u8; 32]>,
    clean_assoc: CleanAssociationTree,
    bad_gap: BadDepositGapTree,
    spine: SpineLeafMirror,
    oblivious_dir: ObliviousDirectory,
    spine_nft: SpineNftTree,
    spine_outbox: dreggference_sdk::spine_vault::SpineOutbox,
    payword_tabs: BTreeMap<([u8; 32], [u8; 32]), PaywordTabState>,
    stapled_model: StapledAiModel,
    onion_ingress: OnionBlindRelayerIngress,
    wibe_cohort: WibeCohortState,
    dark_cow_book: Vec<RestingDarkCoWOrder>,
    pqtlsn_committee: PinnedPqTlsnCommittee,
    fiat_replay_guard: PqTlsnFiatSessionReplayGuard,
    receipt_pickup_cache: BTreeMap<String, Value>,
    faucet_rate_log: BTreeMap<String, Vec<Instant>>,
    submit_wibe_onchain: bool,
    /// Before an off-`DRGPOOL5` settlement spends `DRGPOOL5` notes, refuse it if `DRGPOOL5` already
    /// holds a nullifier PDA for either input (a spend made directly on chain, past the daemon).
    probe_l1_nullifiers_onchain: bool,
}

/// Write `ledger.json` through an fsynced temporary file and an atomic rename.
fn write_ledger_atomic(state_dir: &Path, ledger: &PersistedLedger) -> Result<(), String> {
    let path = state_dir.join("ledger.json");
    let tmp = state_dir.join("ledger.json.tmp");
    let bytes = serde_json::to_vec_pretty(ledger).map_err(|e| e.to_string())?;
    let mut f = fs::File::create(&tmp).map_err(|e| format!("create ledger tmp: {e}"))?;
    f.write_all(&bytes).map_err(|e| format!("write ledger tmp: {e}"))?;
    f.sync_all().map_err(|e| format!("fsync ledger tmp: {e}"))?;
    drop(f);
    fs::rename(&tmp, &path).map_err(|e| format!("rename ledger.json: {e}"))?;
    Ok(())
}

impl DaemonState {
    fn save_ledger(&self) -> Result<(), String> {
        write_ledger_atomic(&self.state_dir, &self.ledger)
    }

    fn sync_onion_replay_to_ledger(&mut self) {
        self.ledger.onion_worker_replay_entries = self
            .onion_ingress
            .export_worker_replay_entries()
            .into_iter()
            .map(|(tick, dig)| (tick, hex_encode(&dig)))
            .collect();
    }

    /// Atomically insert a leaf commitment into the `DRGPOOL5` mirror (`tree`, `clean_assoc`,
    /// `known_roots`, `ledger.leaves`). Only for commitments that land in on-chain `Pool5State`.
    fn record_leaf(&mut self, cm: [u8; 32]) -> Result<(u32, [u8; 32]), String> {
        let (idx, root) = insert_mirrored_leaf(
            &self.cfg,
            LeafTree::Pool5L1,
            &mut self.tree,
            &mut self.clean_assoc,
            &mut self.known_roots,
            cm,
        )?;
        self.ledger.leaves.push(LeafEntry {
            leaf_index: idx,
            note_cm_hex: hex_encode(&cm),
            discovery_v3: None,
        });
        Ok((idx, root))
    }

    /// Atomically insert a commitment settled onto `ZkSpineVault` into the spine mirror and
    /// `ledger.spine_leaves`, leaving the `DRGPOOL5` mirror untouched.
    fn record_spine_leaf(&mut self, cm: [u8; 32]) -> Result<(u32, [u8; 32]), String> {
        let spine = &mut self.spine;
        let (idx, root) = insert_mirrored_leaf(
            &self.cfg,
            LeafTree::LayerlessSpine,
            &mut spine.tree,
            &mut spine.clean_assoc,
            &mut spine.known_roots,
            cm,
        )?;
        self.ledger.spine_leaves.push(LeafEntry {
            leaf_index: idx,
            note_cm_hex: hex_encode(&cm),
            discovery_v3: None,
        });
        Ok((idx, root))
    }

    fn record_leaf_in(&mut self, which: LeafTree, cm: [u8; 32]) -> Result<(u32, [u8; 32]), String> {
        match which {
            LeafTree::Pool5L1 => self.record_leaf(cm),
            LeafTree::LayerlessSpine => self.record_spine_leaf(cm),
        }
    }

    /// Next insertion index of `which`.
    fn leaf_count_of(&self, which: LeafTree) -> u32 {
        match which {
            LeafTree::Pool5L1 => self.tree.len(),
            LeafTree::LayerlessSpine => self.spine.tree.len(),
        }
    }

    /// The tree both JoinSplit inputs were proven in: the one whose root history contains
    /// `pool_root` (a JoinSplit proves both inputs against that one root), among the trees
    /// `settlement` can spend from. A caller's `declared` tree must be that tree; a root both trees
    /// share (two empty trees) must be declared.
    fn joinsplit_input_tree(
        &self,
        pool_root: &[u8; 32],
        settlement: JoinSplitSettlement,
        declared: Option<LeafTree>,
    ) -> Result<LeafTree, String> {
        let candidates: Vec<LeafTree> = [
            (self.known_roots.contains(pool_root), LeafTree::Pool5L1),
            (self.spine.known_roots.contains(pool_root), LeafTree::LayerlessSpine),
        ]
        .into_iter()
        .filter(|&(found, t)| found && settlement.accepts_inputs_from(t))
        .map(|(_, t)| t)
        .collect();
        match (declared, candidates.as_slice()) {
            (Some(t), c) if c.contains(&t) => Ok(t),
            (Some(t), _) => Err(format!(
                "joinsplit pool_root is not a {} root spendable by settlement_mode {}",
                t.as_str(),
                settlement.as_str()
            )),
            (None, [t]) => Ok(*t),
            (None, []) => Err(format!(
                "joinsplit references unknown pool_root for settlement_mode {}",
                settlement.as_str()
            )),
            (None, _) => Err("joinsplit pool_root is a root of both trees; declare input_tree".into()),
        }
    }

    /// Current `(clean_assoc_root, bad_gap_root)` that Proof-of-Innocence for inputs of `which`
    /// must be proven against.
    fn association_roots_of(&self, which: LeafTree) -> ([u8; 32], [u8; 32]) {
        match which {
            LeafTree::Pool5L1 => (self.clean_assoc.root(), self.bad_gap.root()),
            LeafTree::LayerlessSpine => (self.spine.clean_assoc.root(), self.spine.bad_gap.root()),
        }
    }

    fn snapshot_mirror(&self) -> MirrorSnapshot {
        MirrorSnapshot {
            ledger: self.ledger.clone(),
            tree: self.tree.clone(),
            known_roots: self.known_roots.clone(),
            clean_assoc: self.clean_assoc.clone(),
            spent_nullifiers: self.spent_nullifiers.clone(),
            cross_layer_spent_l1: self.cross_layer_spent_l1.clone(),
            spine: self.spine.clone(),
        }
    }

    fn restore_mirror(&mut self, snap: MirrorSnapshot) {
        self.ledger = snap.ledger;
        self.tree = snap.tree;
        self.known_roots = snap.known_roots;
        self.clean_assoc = snap.clean_assoc;
        self.spent_nullifiers = snap.spent_nullifiers;
        self.cross_layer_spent_l1 = snap.cross_layer_spent_l1;
        self.spine = snap.spine;
    }

    /// Mark `nf` spent (memory and ledger).
    fn mark_nullifier_spent(&mut self, nf: [u8; 32]) {
        if self.spent_nullifiers.insert(nf) {
            self.ledger.spent_nullifiers_hex.push(hex_encode(&nf));
        }
    }

    /// Mark the nullifier of a `DRGPOOL5` note spent by a settlement that never reaches `DRGPOOL5`.
    fn mark_cross_layer_l1_spent(&mut self, nf: [u8; 32], route: &str) {
        self.mark_nullifier_spent(nf);
        if self.cross_layer_spent_l1.insert(nf) {
            self.ledger.cross_layer_spent_l1_nullifiers.push(CrossLayerSpentNullifier {
                nullifier_hex: hex_encode(&nf),
                route: route.to_string(),
            });
        }
    }

    /// Refuse inputs whose nullifiers are spent: they must be distinct, unknown to the daemon on
    /// every route, and (for an off-`DRGPOOL5` spend of `DRGPOOL5` notes) have no nullifier PDA on
    /// `DRGPOOL5`.
    fn check_inputs_unspent(
        &self,
        nfs: [[u8; 32]; 2],
        input_tree: LeafTree,
        settles_on_l1: bool,
    ) -> Result<(), (u16, Value)> {
        if nfs[0] == nfs[1] {
            return Err((400, json!({"error": "duplicate nullifiers nf0 == nf1"})));
        }
        if nfs.iter().any(|nf| self.cross_layer_spent_l1.contains(nf)) {
            return Err((
                409,
                json!({"error": "nullifier already spent off DRGPOOL5 (cross-layer double spend refused)"}),
            ));
        }
        if nfs.iter().any(|nf| self.spent_nullifiers.contains(nf)) {
            return Err((409, json!({"error": "nullifier already spent"})));
        }
        if input_tree == LeafTree::Pool5L1 && !settles_on_l1 {
            match self.l1_nullifier_pda_exists(&nfs) {
                Ok(false) => {}
                Ok(true) => {
                    return Err((
                        409,
                        json!({"error": "nullifier already spent on DRGPOOL5 (cross-layer double spend refused)"}),
                    ));
                }
                Err(e) => {
                    return Err((502, json!({"error": format!("fail-closed: DRGPOOL5 nullifier probe: {e}")})));
                }
            }
        }
        Ok(())
    }

    /// Whether `DRGPOOL5` holds a nullifier PDA for any of `nfs`; `false` when probing is off.
    fn l1_nullifier_pda_exists(&self, nfs: &[[u8; 32]]) -> Result<bool, String> {
        if !self.probe_l1_nullifiers_onchain {
            return Ok(false);
        }
        let program_id = Address::from_str(&self.cfg.dreggfi_program_id).map_err(|e| e.to_string())?;
        let pool_id = hex_decode_fixed::<32>(&self.cfg.pool_id_hex)?;
        for nf in nfs {
            let (pda, _) = pool5_nullifier_pda(&program_id, &pool_id, nf);
            if self.rpc.get_account_data(&pda).map_err(|e| e.to_string())?.is_some() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Record nullifiers a confirmed `ASSERT_SPINE_TIP` block inserted into the vault's tree.
    fn record_spine_nft_insertions(&mut self, nfs: &[[u8; 32]]) {
        self.ledger
            .spine_nft_nullifiers_hex
            .extend(nfs.iter().map(|nf| hex_encode(nf)));
    }

    fn fiat_escrow_pos(&self, escrow_id: &[u8; 32]) -> Option<usize> {
        let id_hex = hex_encode(escrow_id);
        self.ledger.fiat_escrows.iter().position(|e| e.escrow_id_hex == id_hex)
    }

    /// Record a settled JoinSplit: outputs into the tree its settlement route inserted them into,
    /// nullifiers, discovery memos, and the tx, then persist. All-or-nothing: on any failure the
    /// mirror is restored to its pre-call state. Returns `(out0_idx, out1_idx, output_tree_root)`.
    fn commit_joinsplit_outputs(
        &mut self,
        settlement: JoinSplitSettlement,
        input_tree: LeafTree,
        stmt: &Pool5JoinSplitPublic,
        pair: Box<DiscoveryPair>,
        tx_sig: &str,
    ) -> Result<(u32, u32, [u8; 32]), String> {
        let snap = self.snapshot_mirror();
        let res = self.apply_joinsplit_outputs(settlement, input_tree, stmt, pair, tx_sig);
        if res.is_err() {
            self.restore_mirror(snap);
        }
        res
    }

    /// Called under the state lock within a mirror rollback scope. The pair is
    /// indexed by the first actual output and stored in its tree's leaf ledger.
    fn append_discovery_pair(
        &mut self,
        tree: LeafTree,
        stmt: &Pool5JoinSplitPublic,
        mut pair: Box<DiscoveryPair>,
        tx_sig: &str,
    ) -> Result<(u32, u32, [u8; 32]), String> {
        let (idx0, _) = self.record_leaf_in(tree, stmt.cm_out0)?;
        let (idx1, root) = self.record_leaf_in(tree, stmt.cm_out1)?;
        let leaves = match tree {
            LeafTree::Pool5L1 => &mut self.ledger.leaves,
            LeafTree::LayerlessSpine => &mut self.ledger.spine_leaves,
        };
        pair.tx_signature = tx_sig.to_owned();
        leaves[idx0 as usize].discovery_v3 = Some(pair);
        Ok((idx0, idx1, root))
    }

    fn apply_joinsplit_outputs(
        &mut self,
        settlement: JoinSplitSettlement,
        input_tree: LeafTree,
        stmt: &Pool5JoinSplitPublic,
        pair: Box<DiscoveryPair>,
        tx_sig: &str,
    ) -> Result<(u32, u32, [u8; 32]), String> {
        let (idx0, idx1, root) = self.append_discovery_pair(settlement.output_tree(), stmt, pair, tx_sig)?;
        // `DRGPOOL5` records the nullifiers of a direct-L1 spend itself; a spine spend of
        // `DRGPOOL5` notes is invisible to it.
        let cross_layer =
            settlement == JoinSplitSettlement::LayerlessSpine && input_tree == LeafTree::Pool5L1;
        for nf in [stmt.nf0, stmt.nf1] {
            if cross_layer {
                self.mark_cross_layer_l1_spent(nf, "joinsplit_layerless_spine");
            } else {
                self.mark_nullifier_spent(nf);
            }
        }
        self.record_tx(tx_sig, &format!("joinsplit_{}", settlement.as_str()));
        self.save_ledger()?;
        Ok((idx0, idx1, root))
    }

    fn leaf_commitment_at(&self, idx: u32) -> Option<[u8; 32]> {
        self.ledger
            .leaves
            .get(idx as usize)
            .filter(|e| e.leaf_index == idx)
            .and_then(|e| hex_decode_fixed::<32>(&e.note_cm_hex).ok())
    }

    fn store_pickup_receipt(&mut self, receipt: Value) -> String {
        let mut tok = [0u8; 32];
        OsRng.fill_bytes(&mut tok);
        let key = hex_encode(&tok);
        if self.receipt_pickup_cache.len() >= MAX_RECEIPT_PICKUP_CACHE {
            if let Some(oldest) = self.receipt_pickup_cache.keys().next().cloned() {
                self.receipt_pickup_cache.remove(&oldest);
            }
        }
        self.receipt_pickup_cache.insert(key.clone(), receipt);
        key
    }

    fn record_tx(&mut self, sig: &str, kind: &str) {
        self.ledger.recent_txs.push(RecentTx {
            tx_signature: sig.to_string(),
            kind: kind.to_string(),
            explorer_url: explorer_url(sig),
        });
        if self.ledger.recent_txs.len() > 64 {
            let drain = self.ledger.recent_txs.len() - 64;
            self.ledger.recent_txs.drain(0..drain);
        }
    }

    fn asset_cfg(&self, key: &str) -> Result<&AssetConfig, String> {
        match key.to_ascii_lowercase().as_str() {
            "wsol" | "sol" => Ok(&self.cfg.wsol),
            "usdc" => Ok(&self.cfg.usdc),
            "dregg" => Ok(&self.cfg.dregg),
            other => Err(format!("unsupported asset '{other}' (expected wsol, usdc, dregg)")),
        }
    }
}

// -------------------------------------------------------------------------------------------------
// Hex / Encoding / Keypair / Safety Helpers
// -------------------------------------------------------------------------------------------------

fn hex_encode(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn hex_decode_fixed<const N: usize>(raw: &str) -> Result<[u8; N], String> {
    let s = raw.strip_prefix("0x").unwrap_or(raw);
    if s.len() != N * 2 {
        return Err(format!("expected {} hex chars, got {}", N * 2, s.len()));
    }
    let mut out = [0u8; N];
    for i in 0..N {
        out[i] = u8::from_str_radix(&s[2 * i..2 * i + 2], 16)
            .map_err(|_| format!("invalid hex at byte {i}"))?;
    }
    Ok(out)
}

fn decode_bytes32(raw: &str) -> Result<[u8; 32], String> {
    let s = raw.strip_prefix("0x").unwrap_or(raw);
    if s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit()) {
        return hex_decode_fixed::<32>(s);
    }
    Address::from_str(raw)
        .map(|a| a.to_bytes())
        .map_err(|_| format!("invalid 32-byte hex or base58 address: {raw}"))
}

fn read_keypair_file(path: &Path) -> Result<Keypair, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read keypair file {}: {e}", path.display()))?;
    let bytes: Vec<u8> =
        serde_json::from_str(&raw).map_err(|e| format!("invalid keypair JSON: {e}"))?;
    Keypair::try_from(bytes.as_slice()).map_err(|e| format!("invalid keypair bytes: {e}"))
}

fn explorer_url(sig: &str) -> String {
    format!("https://explorer.solana.com/tx/{sig}?cluster=devnet")
}

fn validate_devnet_genesis(genesis: &str) -> Result<(), String> {
    if genesis == MAINNET_GENESIS_HASH {
        return Err("Refusing Solana Mainnet-Beta genesis hash!".to_string());
    }
    if genesis != DEVNET_GENESIS_HASH {
        return Err(format!(
            "Refusing non-Devnet cluster genesis '{genesis}' (expected exact Solana Devnet genesis {DEVNET_GENESIS_HASH})"
        ));
    }
    Ok(())
}

fn assert_strictly_devnet(rpc_url: &str) -> Result<(RpcChainClient, String), String> {
    if rpc_url.to_ascii_lowercase().contains("mainnet") {
        return Err(format!("Refusing Mainnet RPC URL: {rpc_url}"));
    }
    let mut client = RpcChainClient::new(rpc_url).map_err(|e| e.to_string())?;
    client.verify_not_mainnet().map_err(|e| e.to_string())?;
    let genesis = rpc_raw_call(rpc_url, "getGenesisHash", json!([]))?
        .as_str()
        .ok_or("getGenesisHash returned non-string")?
        .to_string();
    validate_devnet_genesis(&genesis)?;
    Ok((client, genesis))
}

fn rpc_raw_call(rpc_url: &str, method: &str, params: Value) -> Result<Value, String> {
    let agent = ureq::AgentBuilder::new()
        .timeout(Duration::from_secs(30))
        .build();
    for attempt in 0..5 {
        let resp = agent
            .post(rpc_url)
            .set("Content-Type", "application/json")
            .send_json(json!({
                "jsonrpc": "2.0",
                "id": 1,
                "method": method,
                "params": params,
            }));
        match resp {
            Ok(r) => {
                let val: Value = r.into_json().map_err(|e| format!("RPC decode: {e}"))?;
                if let Some(err) = val.get("error") {
                    let msg = err.to_string();
                    if (msg.contains("429") || msg.contains("Too many")) && attempt < 4 {
                        thread::sleep(Duration::from_millis(600 * (attempt + 1)));
                        continue;
                    }
                    return Err(format!("RPC {method} error: {msg}"));
                }
                return Ok(val.get("result").cloned().unwrap_or(Value::Null));
            }
            Err(ureq::Error::Status(429, _)) if attempt < 4 => {
                thread::sleep(Duration::from_millis(800 * (attempt + 1)));
            }
            Err(e) => {
                if attempt < 3 {
                    thread::sleep(Duration::from_millis(500 * (attempt + 1)));
                    continue;
                }
                return Err(format!("RPC {method} transport error: {e}"));
            }
        }
    }
    Err(format!("RPC {method} exhausted retries"))
}

fn get_latest_blockhash(rpc_url: &str) -> Result<Hash, String> {
    let res = rpc_raw_call(rpc_url, "getLatestBlockhash", json!([{"commitment": "confirmed"}]))?;
    let bh = res
        .pointer("/value/blockhash")
        .and_then(Value::as_str)
        .ok_or("missing blockhash")?;
    Hash::from_str(bh).map_err(|e| format!("bad blockhash: {e}"))
}

fn send_raw_wire_and_confirm(rpc_url: &str, wire: &[u8]) -> Result<String, String> {
    let b64 = BASE64.encode(wire);
    let sig = rpc_raw_call(
        rpc_url,
        "sendTransaction",
        json!([b64, {"encoding": "base64", "preflightCommitment": "confirmed", "maxRetries": 5}]),
    )?
    .as_str()
    .ok_or("sendTransaction non-string")?
    .to_string();
    let start = Instant::now();
    while start.elapsed() < Duration::from_secs(90) {
        let st = rpc_raw_call(
            rpc_url,
            "getSignatureStatuses",
            json!([[sig], {"searchTransactionHistory": true}]),
        )?;
        if let Some(item) = st.pointer("/value/0").filter(|v| !v.is_null()) {
            if let Some(err) = item.get("err").filter(|v| !v.is_null()) {
                return Err(format!("tx {sig} failed on-chain: {err}"));
            }
            let conf = item
                .get("confirmationStatus")
                .and_then(Value::as_str)
                .unwrap_or("");
            if conf == "confirmed" || conf == "finalized" {
                return Ok(sig);
            }
        }
        thread::sleep(Duration::from_millis(500));
    }
    Err(format!("confirmation timeout for {sig}"))
}

fn send_v0_and_confirm(
    rpc_url: &str,
    ixs: &[Instruction],
    payer: &Keypair,
    signers: &[&Keypair],
    alts: &[AddressLookupTableAccount],
) -> Result<String, String> {
    let bh = get_latest_blockhash(rpc_url)?;
    let msg = V0Message::try_compile(&payer.pubkey(), ixs, alts, bh)
        .map_err(|e| format!("v0 message compile: {e}"))?;
    let tx = VersionedTransaction::try_new(VersionedMessage::V0(msg), signers)
        .map_err(|e| format!("v0 tx sign: {e}"))?;
    let wire = bincode::serialize(&tx).map_err(|e| format!("v0 serialize: {e}"))?;
    if wire.len() > 1_232 {
        return Err(format!(
            "v0 tx size {} B exceeds 1,232 B Solana MTU",
            wire.len()
        ));
    }
    send_raw_wire_and_confirm(rpc_url, &wire)
}

fn send_pipelined_ixs(
    rpc_url: &str,
    ix_batches: &[Vec<Instruction>],
    payer: &Keypair,
    label: &str,
) -> Result<(), String> {
    const WINDOW: usize = 6;
    let total = ix_batches.len();
    let mut done = 0usize;
    for chunk in ix_batches.chunks(WINDOW) {
        let mut pending: Vec<Vec<Instruction>> = chunk.to_vec();
        for round in 0..6 {
            if pending.is_empty() {
                break;
            }
            let bh = get_latest_blockhash(rpc_url)?;
            let mut in_flight: Vec<(String, Vec<Instruction>)> = Vec::with_capacity(pending.len());
            for ixs in &pending {
                let msg = LegacyMessage::new_with_blockhash(ixs, Some(&payer.pubkey()), &bh);
                let tx = Transaction::new(&[payer], msg, bh.clone());
                let wire = bincode::serialize(&tx).map_err(|e| e.to_string())?;
                let b64 = BASE64.encode(wire);
                match rpc_raw_call(
                    rpc_url,
                    "sendTransaction",
                    json!([b64, {"encoding": "base64", "skipPreflight": true, "maxRetries": 2}]),
                ) {
                    Ok(v) => {
                        if let Some(sig) = v.as_str() {
                            in_flight.push((sig.to_string(), ixs.clone()));
                        }
                    }
                    Err(e) => {
                        eprintln!("[{label}] send retry round={round}: {e}");
                        thread::sleep(Duration::from_millis(500));
                    }
                }
                thread::sleep(Duration::from_millis(120));
            }
            let start = Instant::now();
            let mut waiting = in_flight;
            while !waiting.is_empty() && start.elapsed() < Duration::from_secs(30) {
                thread::sleep(Duration::from_millis(600));
                let sigs: Vec<&str> = waiting.iter().map(|(s, _)| s.as_str()).collect();
                let Ok(res) = rpc_raw_call(
                    rpc_url,
                    "getSignatureStatuses",
                    json!([sigs, {"searchTransactionHistory": false}]),
                ) else {
                    continue;
                };
                let Some(vals) = res.get("value").and_then(Value::as_array) else {
                    continue;
                };
                let mut next = Vec::new();
                for (entry, st) in waiting.into_iter().zip(vals.iter()) {
                    if !st.is_null() {
                        if let Some(err) = st.get("err").filter(|e| !e.is_null()) {
                            return Err(format!("[{label}] tx {} failed: {err}", entry.0));
                        }
                        let conf = st
                            .get("confirmationStatus")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        if conf == "confirmed" || conf == "finalized" {
                            done += 1;
                            continue;
                        }
                    }
                    next.push(entry);
                }
                waiting = next;
            }
            pending = waiting.into_iter().map(|(_, ixs)| ixs).collect();
            if !pending.is_empty() && round == 5 {
                return Err(format!(
                    "[{label}] {} txs still unconfirmed after 6 rounds",
                    pending.len()
                ));
            }
        }
        if done % 80 == 0 || done == total {
            eprintln!("[{label}] confirmed {done}/{total} txs");
        }
    }
    Ok(())
}

// -------------------------------------------------------------------------------------------------
// SPL Token-Swap (Constant-Product CPMM) & Address Lookup Table Instruction Builders
// -------------------------------------------------------------------------------------------------

fn ix_token_swap_initialize(
    swap_program: &Address,
    swap_state: &Address,
    swap_authority: &Address,
    bump: u8,
    token_a: &Address,
    token_b: &Address,
    pool_mint: &Address,
    fee_account: &Address,
    destination: &Address,
    token_program: &Address,
) -> Instruction {
    let mut data = Vec::with_capacity(99);
    data.push(0u8); // Initialize
    data.push(bump); // PDA bump nonce (spl-token-swap v2/v3 Devnet wire format)
    for v in [25u64, 10_000, 5, 10_000, 0, 0, 20, 100] {
        data.extend_from_slice(&v.to_le_bytes());
    }
    data.push(0u8); // CurveType::ConstantProduct
    data.extend_from_slice(&[0u8; 32]);
    Instruction {
        program_id: *swap_program,
        accounts: vec![
            AccountMeta::new(*swap_state, true),
            AccountMeta::new_readonly(*swap_authority, false),
            AccountMeta::new_readonly(*token_a, false),
            AccountMeta::new_readonly(*token_b, false),
            AccountMeta::new(*pool_mint, false),
            AccountMeta::new_readonly(*fee_account, false),
            AccountMeta::new(*destination, false),
            AccountMeta::new_readonly(*token_program, false),
        ],
        data,
    }
}

fn ix_token_swap_swap(
    swap_program: &Address,
    swap_state: &Address,
    swap_authority: &Address,
    user_transfer_authority: &Address,
    user_source: &Address,
    pool_source: &Address,
    pool_destination: &Address,
    user_destination: &Address,
    pool_mint: &Address,
    fee_account: &Address,
    token_program: &Address,
    amount_in: u64,
    minimum_amount_out: u64,
) -> Instruction {
    let mut data = Vec::with_capacity(17);
    data.push(1u8); // Swap
    data.extend_from_slice(&amount_in.to_le_bytes());
    data.extend_from_slice(&minimum_amount_out.to_le_bytes());
    Instruction {
        program_id: *swap_program,
        accounts: vec![
            AccountMeta::new_readonly(*swap_state, false),
            AccountMeta::new_readonly(*swap_authority, false),
            AccountMeta::new_readonly(*user_transfer_authority, true),
            AccountMeta::new(*user_source, false),
            AccountMeta::new(*pool_source, false),
            AccountMeta::new(*pool_destination, false),
            AccountMeta::new(*user_destination, false),
            AccountMeta::new(*pool_mint, false),
            AccountMeta::new(*fee_account, false),
            AccountMeta::new_readonly(*token_program, false),
        ],
        data,
    }
}

fn spl_token_swap_fee(amount: u128, num: u128, den: u128) -> u128 {
    if num == 0 || amount == 0 {
        return 0;
    }
    let f = (amount * num) / den;
    if f == 0 { 1 } else { f }
}

/// Exact `spl-token-swap` `ConstantProductCurve::swap_without_fees` + fee calculation.
fn quote_token_swap_exact(
    reserve_in: u64,
    reserve_out: u64,
    amount_in: u64,
    cfg: &AmmPoolConfig,
) -> Result<u64, String> {
    if amount_in == 0 || reserve_in == 0 || reserve_out == 0 {
        return Err("empty AMM reserve or zero swap amount".into());
    }
    let a = u128::from(amount_in);
    let trade_fee = spl_token_swap_fee(a, u128::from(cfg.trade_fee_num), u128::from(cfg.trade_fee_den));
    let owner_fee = spl_token_swap_fee(a, u128::from(cfg.owner_fee_num), u128::from(cfg.owner_fee_den));
    let total_fee = trade_fee + owner_fee;
    let source_after_fee = a
        .checked_sub(total_fee)
        .ok_or("swap amount smaller than fee")?;
    if source_after_fee == 0 {
        return Err("swap amount consumed by fee".into());
    }
    let r_in = u128::from(reserve_in);
    let r_out = u128::from(reserve_out);
    let invariant = r_in * r_out;
    let new_r_in = r_in + source_after_fee;
    // Ceiling division matching spl-token-swap ConstantProductCurve:
    let new_r_out = invariant.div_ceil(new_r_in);
    let out = r_out
        .checked_sub(new_r_out)
        .ok_or("AMM constant product underflow")?;
    u64::try_from(out).map_err(|_| "AMM output overflow".into())
}

fn ix_create_alt(
    authority: &Address,
    payer: &Address,
    recent_slot: u64,
) -> (Instruction, Address) {
    let alt_prog = Address::from_str(ALT_PROGRAM_STR).unwrap();
    let (alt_pda, bump) =
        Address::find_program_address(&[authority.as_ref(), &recent_slot.to_le_bytes()], &alt_prog);
    let mut data = Vec::with_capacity(13);
    data.extend_from_slice(&0u32.to_le_bytes());
    data.extend_from_slice(&recent_slot.to_le_bytes());
    data.push(bump);
    let ix = Instruction {
        program_id: alt_prog,
        accounts: vec![
            AccountMeta::new(alt_pda, false),
            AccountMeta::new_readonly(*authority, true),
            AccountMeta::new(*payer, true),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data,
    };
    (ix, alt_pda)
}

fn ix_extend_alt(
    alt_pda: &Address,
    authority: &Address,
    payer: &Address,
    addresses: &[Address],
) -> Instruction {
    let alt_prog = Address::from_str(ALT_PROGRAM_STR).unwrap();
    let mut data = Vec::with_capacity(12 + addresses.len() * 32);
    data.extend_from_slice(&2u32.to_le_bytes());
    data.extend_from_slice(&(addresses.len() as u64).to_le_bytes());
    for a in addresses {
        data.extend_from_slice(a.as_ref());
    }
    Instruction {
        program_id: alt_prog,
        accounts: vec![
            AccountMeta::new(*alt_pda, false),
            AccountMeta::new_readonly(*authority, true),
            AccountMeta::new(*payer, true),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data,
    }
}

fn load_alt_account(rpc: &RpcChainClient, alt_key: &Address) -> Result<AddressLookupTableAccount, String> {
    let data = rpc
        .get_account_data(alt_key)
        .map_err(|e| e.to_string())?
        .ok_or_else(|| format!("ALT account not found: {alt_key}"))?;
    if data.len() < 56 || (data.len() - 56) % 32 != 0 {
        return Err(format!("invalid ALT account length {}", data.len()));
    }
    let mut addresses = Vec::with_capacity((data.len() - 56) / 32);
    for chunk in data[56..].chunks_exact(32) {
        addresses.push(Address::new_from_array(chunk.try_into().unwrap()));
    }
    Ok(AddressLookupTableAccount {
        key: *alt_key,
        addresses,
    })
}

// -------------------------------------------------------------------------------------------------
// On-Chain ZK VK Upload & Proof Staging / Cranking (Legacy 1,232 B Devnet MTU)
// -------------------------------------------------------------------------------------------------

fn read_pda_u32_at(rpc_url: &str, pda: &Address, offset: usize) -> Result<u32, String> {
    let res = rpc_raw_call(
        rpc_url,
        "getAccountInfo",
        json!([
            pda.to_string(),
            {
                "encoding": "base64",
                "commitment": "confirmed",
                "dataSlice": { "offset": offset, "length": 4 }
            }
        ]),
    )?;
    let b64 = res
        .pointer("/value/data/0")
        .and_then(Value::as_str)
        .ok_or_else(|| format!("missing PDA {pda} dataSlice"))?;
    let bytes = BASE64.decode(b64).map_err(|e| e.to_string())?;
    if bytes.len() != 4 {
        return Err(format!("expected 4 bytes at offset {offset}, got {}", bytes.len()));
    }
    Ok(u32::from_le_bytes(bytes.try_into().unwrap()))
}

/// Resumable, self-healing sequential chunk streamer for `OP_WRITE_VK` / `OP_WRITE_STAGE` PDAs
/// (which enforce strict `offset == cur_written`). Polls the 4-byte `cur_written` counter directly
/// via `dataSlice` so out-of-order races and dropped UDP packets self-heal automatically.
#[allow(clippy::too_many_arguments)]
fn stream_sequential_pda_writes(
    rpc_url: &str,
    verifier: &Address,
    writer: &Keypair,
    target_pda: &Address,
    opcode: u8,
    written_off: usize,
    payload: &[u8],
    label: &str,
) -> Result<(), String> {
    let total = payload.len();
    let mut cur_written = read_pda_u32_at(rpc_url, target_pda, written_off)? as usize;
    eprintln!("[{label}] Streaming PDA {target_pda}: resuming at {cur_written}/{total} B");
    let mut last_logged = cur_written;
    let mut stalls = 0u32;
    let mut window = 4usize;

    while cur_written < total {
        let bh = get_latest_blockhash(rpc_url)?;
        let mut cursor = cur_written;
        let mut sent = 0usize;
        while cursor < total && sent < window {
            let end = (cursor + ZK_MAX_CHUNK_LEGACY).min(total);
            let mut data = Vec::with_capacity(5 + (end - cursor));
            data.push(opcode);
            data.extend_from_slice(&(cursor as u32).to_le_bytes());
            data.extend_from_slice(&payload[cursor..end]);
            let ix = Instruction {
                program_id: *verifier,
                accounts: vec![
                    AccountMeta::new(writer.pubkey(), true),
                    AccountMeta::new(*target_pda, false),
                ],
                data,
            };
            let msg = LegacyMessage::new_with_blockhash(&[ix], Some(&writer.pubkey()), &bh);
            let tx = Transaction::new(&[writer], msg, bh.clone());
            let wire = bincode::serialize(&tx).map_err(|e| e.to_string())?;
            let b64 = BASE64.encode(wire);
            let _ = rpc_raw_call(
                rpc_url,
                "sendTransaction",
                json!([b64, {"encoding": "base64", "skipPreflight": true, "maxRetries": 0}]),
            );
            cursor = end;
            sent += 1;
            thread::sleep(Duration::from_millis(220));
        }

        // Poll on-chain `cur_written` until either `cursor` is reached or progress settles.
        let before = cur_written;
        for _ in 0..8 {
            thread::sleep(Duration::from_millis(550));
            if let Ok(w) = read_pda_u32_at(rpc_url, target_pda, written_off) {
                cur_written = w as usize;
                if cur_written >= cursor {
                    break;
                }
            }
        }
        if cur_written > before {
            stalls = 0;
            if cur_written >= cursor && window < 5 {
                window += 1;
            } else if cur_written < cursor && window > 2 {
                window -= 1;
            }
            if cur_written >= last_logged + 92_000 || cur_written == total {
                eprintln!(
                    "[{label}] confirmed {cur_written}/{total} B ({:.1}%, win={window})",
                    (cur_written as f64) * 100.0 / (total as f64)
                );
                last_logged = cur_written;
            }
        } else {
            stalls += 1;
            window = 1;
            if stalls > 30 {
                return Err(format!("[{label}] upload stalled at {cur_written}/{total} B"));
            }
            thread::sleep(Duration::from_millis(800));
        }
    }
    Ok(())
}

fn upload_and_freeze_vk_devnet(
    rpc: &mut RpcChainClient,
    rpc_url: &str,
    verifier: &Address,
    writer: &Keypair,
    salt: &[u8; 32],
    vk_payload: &[u8],
    label: &str,
) -> Result<Address, String> {
    let vk_pda = zk_vk_pda(verifier, &writer.pubkey(), salt);
    if let Some(existing) = rpc.get_account_data(&vk_pda).map_err(|e| e.to_string())? {
        if zk_vk_frozen(&existing) {
            eprintln!("[{label}] VK PDA {vk_pda} already frozen on Devnet!");
            return Ok(vk_pda);
        }
    } else {
        eprintln!(
            "[{label}] Initializing VK PDA {vk_pda} ({} B, {} legacy txs)...",
            vk_payload.len(),
            vk_payload.len().div_ceil(ZK_MAX_CHUNK_LEGACY)
        );
        let init_ix = ix_zk_init_vk(verifier, &writer.pubkey(), salt, vk_payload.len() as u32);
        rpc.send_and_confirm(&[init_ix], writer, &[writer])
            .map_err(|e| format!("init_vk {label}: {e}"))?;
    }
    stream_sequential_pda_writes(
        rpc_url,
        verifier,
        writer,
        &vk_pda,
        ZK_OP_WRITE_VK,
        dsig_solana_wire::wire::VK_WRITTEN,
        vk_payload,
        label,
    )?;
    for step in 0..64 {
        let data = rpc
            .get_account_data(&vk_pda)
            .map_err(|e| e.to_string())?
            .ok_or("VK PDA vanished")?;
        if zk_vk_frozen(&data) {
            eprintln!("[{label}] VK PDA {vk_pda} frozen in {step} steps!");
            return Ok(vk_pda);
        }
        rpc.send_and_confirm(
            &[
                ix_compute_unit_limit(1_400_000),
                ix_zk_freeze_vk(verifier, &writer.pubkey(), salt),
            ],
            writer,
            &[writer],
        )
        .map_err(|e| format!("freeze_vk {label}: {e}"))?;
    }
    Err(format!("VK {label} did not freeze within 64 steps"))
}

#[allow(clippy::too_many_arguments)]
fn stage_and_crank_proof_devnet(
    rpc: &mut RpcChainClient,
    rpc_url: &str,
    verifier: &Address,
    writer: &Keypair,
    vk_pda: &Address,
    vk_payload: &[u8],
    statements_root: &[u8; 32],
    tier: u8,
    proof: &[u8],
    label: &str,
) -> Result<Address, String> {
    let mut salt = [0u8; 32];
    OsRng.fill_bytes(&mut salt);
    let stage_pda = zk_stage_pda(verifier, &writer.pubkey(), &salt);
    let vk_view = VkView::parse(vk_payload).ok_or("invalid vk_payload")?;
    let payload_off = zk_stage_payload_off_for_tier(tier).ok_or("invalid tier")?;
    let tail_len = vk_view.wprg.scratch_tail_bytes_for_tier(tier);
    let full_len = payload_off + proof.len() + tail_len;

    rpc.send_and_confirm(
        &[ix_zk_init_stage_with_tier(
            verifier,
            &writer.pubkey(),
            vk_pda,
            &salt,
            statements_root,
            tier,
            proof.len() as u32,
        )],
        writer,
        &[writer],
    )
    .map_err(|e| format!("init_stage {label}: {e}"))?;

    let cur_len = rpc
        .get_account_data(&stage_pda)
        .map_err(|e| e.to_string())?
        .ok_or("stage missing")?
        .len();
    let pre_target = payload_off + ZK_MAX_CHUNK_LEGACY;
    if cur_len < pre_target {
        let steps = (pre_target - cur_len).div_ceil(dsig_solana_wire::wire::MAX_RESIZE_STEP);
        let batches = ixs_zk_grow_stage_packed(verifier, &writer.pubkey(), &stage_pda, steps);
        send_pipelined_ixs(rpc_url, &batches, writer, &format!("{label}:pregrow"))?;
    }

    stream_sequential_pda_writes(
        rpc_url,
        verifier,
        writer,
        &stage_pda,
        ZK_OP_WRITE_STAGE,
        dsig_solana_wire::wire::STAGE_WRITTEN,
        proof,
        &format!("{label}:upload"),
    )?;

    let after_write_len = rpc
        .get_account_data(&stage_pda)
        .map_err(|e| e.to_string())?
        .ok_or("stage missing after write")?
        .len();
    if after_write_len < full_len {
        let steps = (full_len - after_write_len).div_ceil(dsig_solana_wire::wire::MAX_RESIZE_STEP);
        let batches = ixs_zk_grow_stage_packed(verifier, &writer.pubkey(), &stage_pda, steps);
        send_pipelined_ixs(rpc_url, &batches, writer, &format!("{label}:tailgrow"))?;
    }

    rpc.send_and_confirm(
        &[
            ix_compute_unit_limit(1_400_000),
            ix_zk_freeze_stage(verifier, &writer.pubkey(), vk_pda, &stage_pda),
        ],
        writer,
        &[writer],
    )
    .map_err(|e| format!("freeze_stage {label}: {e}"))?;

    for crank in 0..800 {
        // Read only the 168-byte stage header (avoids transferring 688 KB account data on every crank!).
        let hdr_res = rpc_raw_call(
            rpc_url,
            "getAccountInfo",
            json!([
                stage_pda.to_string(),
                {
                    "encoding": "base64",
                    "commitment": "confirmed",
                    "dataSlice": { "offset": 0, "length": 168 }
                }
            ]),
        )?;
        let hdr_b64 = hdr_res
            .pointer("/value/data/0")
            .and_then(Value::as_str)
            .ok_or("stage header missing during crank")?;
        let data = BASE64.decode(hdr_b64).map_err(|e| e.to_string())?;
        if zk_stage_verified(&data) {
            eprintln!("[{label}] Stage {stage_pda} VERIFIED on Devnet in {crank} cranks!");
            return Ok(stage_pda);
        }
        let bh = get_latest_blockhash(rpc_url)?;
        let crank_ixs = [
            ix_compute_unit_limit(1_400_000),
            ix_zk_verify_crank_auto(verifier, vk_pda, &stage_pda, &data),
        ];
        let msg = LegacyMessage::new_with_blockhash(&crank_ixs, Some(&writer.pubkey()), &bh);
        let tx = Transaction::new(&[writer], msg, bh);
        let wire = bincode::serialize(&tx).map_err(|e| e.to_string())?;
        send_raw_wire_and_confirm(rpc_url, &wire)
            .map_err(|e| format!("verify_crank {label} #{crank}: {e}"))?;
        if (crank + 1) % 25 == 0 {
            eprintln!("[{label}] cranked {} txs...", crank + 1);
        }
    }
    Err(format!("stage {label} did not verify within 800 cranks"))
}

// -------------------------------------------------------------------------------------------------
// Devnet Deployment Initialization (`init-devnet`)
// -------------------------------------------------------------------------------------------------

fn ensure_ata(
    rpc: &mut RpcChainClient,
    payer: &Keypair,
    owner: &Address,
    mint: &Address,
    token_program: &Address,
) -> Result<Address, String> {
    let ata = derive_ata(owner, mint, token_program);
    let ixs = missing_ata_ixs(rpc, &payer.pubkey(), mint, token_program, &[*owner])
        .map_err(|e| e.to_string())?;
    if !ixs.is_empty() {
        rpc.send_and_confirm(&ixs, payer, &[payer])
            .map_err(|e| format!("create ATA {ata}: {e}"))?;
    }
    Ok(ata)
}

fn wrap_sol_to_ata(
    rpc: &mut RpcChainClient,
    payer: &Keypair,
    wsol_ata: &Address,
    lamports: u64,
) -> Result<String, String> {
    let tok_prog = token_program_address();
    let ix1 = system_ix::transfer(&payer.pubkey(), wsol_ata, lamports);
    let ix2 = spl_tok_ix::sync_native(&tok_prog, wsol_ata).map_err(|e| e.to_string())?;
    let r = rpc
        .send_and_confirm(&[ix1, ix2], payer, &[payer])
        .map_err(|e| format!("wrap wSOL: {e}"))?;
    Ok(r.signature)
}

#[allow(clippy::too_many_arguments)]
fn cmd_init_devnet(
    rpc_url: &str,
    state_dir: &Path,
    relayer_path: &Path,
    deployer_path: Option<&Path>,
    dreggfi_program_str: &str,
    dsig_verifier_str: &str,
    col_dispute_str: &str,
    upload_vks: bool,
) -> Result<(), String> {
    fs::create_dir_all(state_dir).map_err(|e| e.to_string())?;
    let (mut rpc, genesis_hash) = assert_strictly_devnet(rpc_url)?;
    let relayer = read_keypair_file(relayer_path)?;
    let authority = match deployer_path {
        Some(p) => read_keypair_file(p)?,
        None => read_keypair_file(relayer_path)?,
    };
    let program_id = Address::from_str(dreggfi_program_str).map_err(|e| e.to_string())?;
    let verifier_id = Address::from_str(dsig_verifier_str).map_err(|e| e.to_string())?;
    let court_id = Address::from_str(col_dispute_str).map_err(|e| e.to_string())?;
    let wsol_mint = Address::from_str(WSOL_MINT_STR).unwrap();
    let dregg_mint = Address::from_str(DEVNET_DREGG_MINT_STR).unwrap();
    let tok_prog = token_program_address();
    let tok22_prog = token_2022_program_address();
    let swap_prog = Address::from_str(SPL_TOKEN_SWAP_PROGRAM_STR).unwrap();

    eprintln!(
        "[init-devnet] cluster={rpc_url} genesis={genesis_hash}\n  program={program_id}\n  verifier={verifier_id}\n  relayer={}",
        relayer.pubkey()
    );

    // 1. Ensure ProtocolConfig PDA exists.
    let (cfg_pda, _) = config_pda(&program_id);
    if rpc.get_account_data(&cfg_pda).map_err(|e| e.to_string())?.is_none() {
        eprintln!("[init-devnet] Initializing ProtocolConfig PDA {cfg_pda}...");
        let ix = ix_init_config(
            &program_id,
            &authority.pubkey(),
            &InitConfigArgs {
                col_dispute_program_id: court_id.to_bytes(),
                dregg_mint: dregg_mint.to_bytes(),
                builder_treasury: authority.pubkey().to_bytes(),
                treasury_bps: DEFAULT_TREASURY_BPS,
                slash_bps: DEFAULT_SLASH_BPS,
                unbond_slots: MIN_UNBOND_SLOTS,
                challenge_window_slots: 16,
                max_bond_cap: 100_000_000_000,
                min_operator_bond: 1_000_000_000,
                dregg_decimals: 6,
            },
        );
        let r = rpc
            .send_and_confirm(&[ix], &authority, &[&authority])
            .map_err(|e| format!("init_config: {e}"))?;
        eprintln!("[init-devnet] ProtocolConfig tx: {}", explorer_url(&r.signature));
    } else {
        eprintln!("[init-devnet] ProtocolConfig PDA {cfg_pda} already initialized.");
    }

    // 2. Create fresh Devnet USDC SPL mint (6 decimals, mint_authority = relayer).
    let usdc_mint_kp = Keypair::new();
    let mint_rent = rpc
        .minimum_balance_for_rent_exemption(SplTokenMint::LEN)
        .map_err(|e| e.to_string())?;
    let create_usdc = system_ix::create_account(
        &relayer.pubkey(),
        &usdc_mint_kp.pubkey(),
        mint_rent,
        SplTokenMint::LEN as u64,
        &tok_prog,
    );
    let init_usdc = spl_tok_ix::initialize_mint2(
        &tok_prog,
        &usdc_mint_kp.pubkey(),
        &relayer.pubkey(),
        None,
        6,
    )
    .map_err(|e| e.to_string())?;
    let usdc_tx = rpc
        .send_and_confirm(&[create_usdc, init_usdc], &relayer, &[&relayer, &usdc_mint_kp])
        .map_err(|e| format!("create USDC mint: {e}"))?;
    let usdc_mint = usdc_mint_kp.pubkey();
    eprintln!(
        "[init-devnet] Created Devnet USDC mint {usdc_mint} | {}",
        explorer_url(&usdc_tx.signature)
    );

    // 3. Create relayer ATAs (wSOL, USDC, DREGG), wrap 3.0 wSOL, and mint 1,000,000 USDC.
    let relayer_wsol_ata = ensure_ata(&mut rpc, &relayer, &relayer.pubkey(), &wsol_mint, &tok_prog)?;
    let relayer_usdc_ata = ensure_ata(&mut rpc, &relayer, &relayer.pubkey(), &usdc_mint, &tok_prog)?;
    let _relayer_dregg_ata =
        ensure_ata(&mut rpc, &relayer, &relayer.pubkey(), &dregg_mint, &tok22_prog)?;
    let wsol_bal = rpc.get_token_balance(&relayer_wsol_ata).unwrap_or(0);
    if wsol_bal < 3_000_000_000 {
        let sig = wrap_sol_to_ata(&mut rpc, &relayer, &relayer_wsol_ata, 3_000_000_000 - wsol_bal)?;
        eprintln!("[init-devnet] Wrapped wSOL for relayer | {}", explorer_url(&sig));
    }
    let mint_ix = spl_tok_ix::mint_to(
        &tok_prog,
        &usdc_mint,
        &relayer_usdc_ata,
        &relayer.pubkey(),
        &[],
        1_000_000_000_000, // 1,000,000 USDC
    )
    .map_err(|e| e.to_string())?;
    rpc.send_and_confirm(&[mint_ix], &relayer, &[&relayer])
        .map_err(|e| format!("mint USDC: {e}"))?;

    // 4. Initialize canonical SPL Token-Swap wSOL <-> Devnet USDC CPMM AMM Pool (2.0 wSOL / 300.00 USDC).
    let swap_state_kp = Keypair::new();
    let (swap_authority, swap_bump) =
        Address::find_program_address(&[swap_state_kp.pubkey().as_ref()], &swap_prog);
    let amm_wsol_vault_kp = Keypair::new();
    let amm_usdc_vault_kp = Keypair::new();
    let amm_lp_mint_kp = Keypair::new();
    let amm_fee_acct_kp = Keypair::new();
    let amm_dest_lp_kp = Keypair::new();

    let tok_acc_rent = rpc
        .minimum_balance_for_rent_exemption(SplTokenAccount::LEN)
        .map_err(|e| e.to_string())?;
    let swap_rent = rpc
        .minimum_balance_for_rent_exemption(TOKEN_SWAP_ACCOUNT_LEN)
        .map_err(|e| e.to_string())?;

    // Tx A: Create AMM wSOL + USDC vaults (owned by swap_authority) and seed with 2.0 wSOL + 300.00 USDC.
    let ixs_a = vec![
        system_ix::create_account(
            &relayer.pubkey(),
            &amm_wsol_vault_kp.pubkey(),
            tok_acc_rent + 2_000_000_000, // 2.0 wSOL seeded directly
            SplTokenAccount::LEN as u64,
            &tok_prog,
        ),
        spl_tok_ix::initialize_account3(
            &tok_prog,
            &amm_wsol_vault_kp.pubkey(),
            &wsol_mint,
            &swap_authority,
        )
        .map_err(|e| e.to_string())?,
        system_ix::create_account(
            &relayer.pubkey(),
            &amm_usdc_vault_kp.pubkey(),
            tok_acc_rent,
            SplTokenAccount::LEN as u64,
            &tok_prog,
        ),
        spl_tok_ix::initialize_account3(
            &tok_prog,
            &amm_usdc_vault_kp.pubkey(),
            &usdc_mint,
            &swap_authority,
        )
        .map_err(|e| e.to_string())?,
        spl_tok_ix::mint_to(
            &tok_prog,
            &usdc_mint,
            &amm_usdc_vault_kp.pubkey(),
            &relayer.pubkey(),
            &[],
            300_000_000, // 300.00 USDC -> 150.00 USDC/wSOL
        )
        .map_err(|e| e.to_string())?,
    ];
    rpc.send_and_confirm(
        &ixs_a,
        &relayer,
        &[&relayer, &amm_wsol_vault_kp, &amm_usdc_vault_kp],
    )
    .map_err(|e| format!("create AMM vaults: {e}"))?;

    // Tx B: Create LP mint + fee account + destination LP account + swap_state & Initialize SPL Token-Swap!
    let ixs_b = vec![
        system_ix::create_account(
            &relayer.pubkey(),
            &amm_lp_mint_kp.pubkey(),
            mint_rent,
            SplTokenMint::LEN as u64,
            &tok_prog,
        ),
        spl_tok_ix::initialize_mint2(
            &tok_prog,
            &amm_lp_mint_kp.pubkey(),
            &swap_authority,
            None,
            6,
        )
        .map_err(|e| e.to_string())?,
        system_ix::create_account(
            &relayer.pubkey(),
            &amm_fee_acct_kp.pubkey(),
            tok_acc_rent,
            SplTokenAccount::LEN as u64,
            &tok_prog,
        ),
        spl_tok_ix::initialize_account3(
            &tok_prog,
            &amm_fee_acct_kp.pubkey(),
            &amm_lp_mint_kp.pubkey(),
            &Address::from_str(SPL_TOKEN_SWAP_FEE_OWNER_STR).unwrap(),
        )
        .map_err(|e| e.to_string())?,
        system_ix::create_account(
            &relayer.pubkey(),
            &amm_dest_lp_kp.pubkey(),
            tok_acc_rent,
            SplTokenAccount::LEN as u64,
            &tok_prog,
        ),
        spl_tok_ix::initialize_account3(
            &tok_prog,
            &amm_dest_lp_kp.pubkey(),
            &amm_lp_mint_kp.pubkey(),
            &relayer.pubkey(),
        )
        .map_err(|e| e.to_string())?,
    ];
    rpc.send_and_confirm(
        &ixs_b,
        &relayer,
        &[&relayer, &amm_lp_mint_kp, &amm_fee_acct_kp, &amm_dest_lp_kp],
    )
    .map_err(|e| format!("create AMM LP accounts: {e}"))?;

    let ixs_c = vec![
        system_ix::create_account(
            &relayer.pubkey(),
            &swap_state_kp.pubkey(),
            swap_rent,
            TOKEN_SWAP_ACCOUNT_LEN as u64,
            &swap_prog,
        ),
        ix_token_swap_initialize(
            &swap_prog,
            &swap_state_kp.pubkey(),
            &swap_authority,
            swap_bump,
            &amm_wsol_vault_kp.pubkey(),
            &amm_usdc_vault_kp.pubkey(),
            &amm_lp_mint_kp.pubkey(),
            &amm_fee_acct_kp.pubkey(),
            &amm_dest_lp_kp.pubkey(),
            &tok_prog,
        ),
    ];
    let amm_tx = rpc
        .send_and_confirm(&ixs_c, &relayer, &[&relayer, &swap_state_kp])
        .map_err(|e| format!("init SPL Token-Swap AMM: {e}"))?;
    eprintln!(
        "[init-devnet] Initialized SPL Token-Swap wSOL<->USDC AMM {} | {}",
        swap_state_kp.pubkey(),
        explorer_url(&amm_tx.signature)
    );

    // 5. Initialize DRGPOOL5 (depth = 12) on Solana Devnet with exact canonical d12 VK digests.
    let mut pool_id = [0u8; 32];
    OsRng.fill_bytes(&mut pool_id);
    let genesis_bytes = bs58::decode(&genesis_hash)
        .into_vec()
        .map_err(|e| format!("decode genesis_hash: {e}"))?;
    let cluster_genesis: [u8; 32] = genesis_bytes
        .try_into()
        .map_err(|_| "genesis_hash not 32 bytes")?;
    let (spend_vk_payload, spend_vk_digest) = pool5_spend_vk(Pool5DepthMode::ProductionD12);
    let (fill_vk_payload, fill_vk_digest) = coreceipt_fill_d12_vk();
    let (_, payword_vk_digest) = pool5_payword_d12_vk();
    let (js_vk_payload, joinsplit_vk_digest) = pool5_joinsplit_vk(POOL_DEPTH).unwrap();

    let (pool5_addr, _) = pool5_pda(&program_id, &pool_id);
    let scope = pool5_scope(program_id.as_array(), &cluster_genesis, &pool_id);
    let init_pool_ix = ix_init_pool5(
        &program_id,
        &authority.pubkey(),
        &InitPool5Args {
            pool_id,
            cluster_genesis,
            verifier_program: verifier_id.to_bytes(),
            spend_vk_digest: *spend_vk_digest,
            coreceipt_fill_vk_digest: *fill_vk_digest,
            payword_vk_digest: *payword_vk_digest,
            joinsplit_vk_digest: *joinsplit_vk_digest,
            depth: POOL_DEPTH as u8,
            min_security_tier: ZK_RECEIPT_TIER,
        },
    );
    let pool_tx = rpc
        .send_and_confirm(&[init_pool_ix], &authority, &[&authority])
        .map_err(|e| format!("init_pool5: {e}"))?;
    eprintln!(
        "[init-devnet] Initialized DRGPOOL5 {pool5_addr} (depth={POOL_DEPTH}) | {}",
        explorer_url(&pool_tx.signature)
    );

    // 6. Initialize canonical ZkSpineVault on Solana Devnet.
    let mut spine_id = [0u8; 32];
    OsRng.fill_bytes(&mut spine_id);
    let admitted =
        AdmittedLaneVks::new(&[*joinsplit_vk_digest, *fill_vk_digest, *spend_vk_digest]).unwrap();
    let genesis_tip_root = keccak256_parts(&[b"DREGGFI/SPINE-GENESIS-TIP/v1", &spine_id]);
    let genesis_agent_state_root = keccak256_parts(&[b"DREGGFI/SPINE-GENESIS-STATE/v1", &pool_id]);
    let spine_rules = SpineVaultRules {
        spine_id,
        agent_bushel_id: 1,
        agent_instance_id: 1,
        verifier_program: verifier_id.to_bytes(),
        outbox_vk_digest: *joinsplit_vk_digest,
        challenge_window_slots: MIN_SPINE_WINDOW_SLOTS,
        asserter_bond_lamports: MIN_ASSERTER_BOND_LAMPORTS,
        challenger_bond_lamports: MIN_CHALLENGER_RESPONSE_BOND,
        genesis_tip_root,
        admitted_lane_vk_root: admitted.root(),
        genesis_agent_state_root,
        outbox_rail: outbox_rail::POOL_QUAD,
    };
    let (spine_vault_addr, _) = zk_spine_vault_pda(&program_id, &spine_rules);
    let init_spine_ix = ix_init_zk_spine_vault(
        &program_id,
        &relayer.pubkey(),
        &InitSpineVaultArgs {
            rules: spine_rules,
            initial_deposit: 50_000_000, // 0.05 SOL backing
        },
    );
    let spine_tx = rpc
        .send_and_confirm(&[init_spine_ix], &relayer, &[&relayer])
        .map_err(|e| format!("init_zk_spine_vault: {e}"))?;
    eprintln!(
        "[init-devnet] Initialized ZkSpineVault {spine_vault_addr} | {}",
        explorer_url(&spine_tx.signature)
    );

    // 7. Create & extend Solana v0 Address Lookup Table (ALT) for 1-tx atomic FlashBegin->Swap->FlashSettle!
    let slot = rpc.get_slot().map_err(|e| e.to_string())?.saturating_sub(4);
    let (create_alt_ix, alt_addr) = ix_create_alt(&relayer.pubkey(), &relayer.pubkey(), slot);
    let (wsol_v_pda, _) = pool5_asset_vault_pda(&program_id, &pool_id, wsol_mint.as_array());
    let (wsol_vt_pda, _) = pool5_token_vault_pda(&program_id, &pool_id, wsol_mint.as_array());
    let (usdc_v_pda, _) = pool5_asset_vault_pda(&program_id, &pool_id, usdc_mint.as_array());
    let (usdc_vt_pda, _) = pool5_token_vault_pda(&program_id, &pool_id, usdc_mint.as_array());
    let (dregg_v_pda, _) = pool5_asset_vault_pda(&program_id, &pool_id, dregg_mint.as_array());
    let (dregg_vt_pda, _) = pool5_token_vault_pda(&program_id, &pool_id, dregg_mint.as_array());
    let alt_entries = vec![
        program_id,
        verifier_id,
        pool5_addr,
        wsol_mint,
        usdc_mint,
        dregg_mint,
        wsol_v_pda,
        wsol_vt_pda,
        usdc_v_pda,
        usdc_vt_pda,
        dregg_v_pda,
        dregg_vt_pda,
        relayer_wsol_ata,
        relayer_usdc_ata,
        swap_prog,
        swap_state_kp.pubkey(),
        swap_authority,
        amm_wsol_vault_kp.pubkey(),
        amm_usdc_vault_kp.pubkey(),
        amm_lp_mint_kp.pubkey(),
        amm_fee_acct_kp.pubkey(),
        tok_prog,
        tok22_prog,
        dreggference_sdk::instructions_sysvar_address(),
        system_program::ID,
    ];
    let extend_alt_ix = ix_extend_alt(&alt_addr, &relayer.pubkey(), &relayer.pubkey(), &alt_entries);
    let alt_tx = rpc
        .send_and_confirm(&[create_alt_ix, extend_alt_ix], &relayer, &[&relayer])
        .map_err(|e| format!("create/extend ALT: {e}"))?;
    eprintln!(
        "[init-devnet] Created v0 ALT {alt_addr} ({} entries) | {}",
        alt_entries.len(),
        explorer_url(&alt_tx.signature)
    );

    // 8. Derive deterministic relayer owner_root and persist config.json + ledger.json BEFORE VK uploads.
    let relayer_sk = keccak256_parts(&[b"DREGGFI/RELAYER-VIEW/v1", relayer.pubkey().as_ref()]);
    let relayer_owner_root = pool5_owner_root(&pool5_pk_prf(&relayer_sk), &[0u8; 32]);
    let _ = spend_vk_payload;

    let mut cfg = DevnetConfig {
        network: "solana-devnet".to_string(),
        rpc_url: rpc_url.to_string(),
        genesis_hash,
        dreggfi_program_id: program_id.to_string(),
        dsig_verifier_program_id: verifier_id.to_string(),
        col_dispute_program_id: court_id.to_string(),
        pool_id_hex: hex_encode(&pool_id),
        pool5_pda: pool5_addr.to_string(),
        pool_scope_hex: hex_encode(&scope),
        pool_depth: POOL_DEPTH,
        poi_depth: POI_DEPTH,
        spine_id_hex: hex_encode(&spine_id),
        spine_vault_pda: spine_vault_addr.to_string(),
        spine_rules_verifier: verifier_id.to_string(),
        alt_address: alt_addr.to_string(),
        relayer_pubkey: relayer.pubkey().to_string(),
        relayer_owner_root_hex: hex_encode(&relayer_owner_root),
        coreceipt_fill_vk_pda: None,
        joinsplit_vk_pda: None,
        spend_vk_pda: None,
        wsol: AssetConfig {
            mint: wsol_mint.to_string(),
            decimals: 9,
            token_program: tok_prog.to_string(),
        },
        usdc: AssetConfig {
            mint: usdc_mint.to_string(),
            decimals: 6,
            token_program: tok_prog.to_string(),
        },
        dregg: AssetConfig {
            mint: dregg_mint.to_string(),
            decimals: 6,
            token_program: tok22_prog.to_string(),
        },
        amm: AmmPoolConfig {
            swap_program: swap_prog.to_string(),
            swap_state: swap_state_kp.pubkey().to_string(),
            swap_authority: swap_authority.to_string(),
            wsol_vault: amm_wsol_vault_kp.pubkey().to_string(),
            usdc_vault: amm_usdc_vault_kp.pubkey().to_string(),
            pool_mint: amm_lp_mint_kp.pubkey().to_string(),
            fee_account: amm_fee_acct_kp.pubkey().to_string(),
            trade_fee_num: 25,
            trade_fee_den: 10_000,
            owner_fee_num: 5,
            owner_fee_den: 10_000,
        },
        pqtlsn_committee: None,
    };
    let cfg_path = state_dir.join("config.json");
    fs::write(&cfg_path, serde_json::to_vec_pretty(&cfg).unwrap()).map_err(|e| e.to_string())?;
    let ledger = PersistedLedger {
        recent_txs: vec![
            RecentTx {
                tx_signature: pool_tx.signature.clone(),
                kind: "init_pool5".into(),
                explorer_url: explorer_url(&pool_tx.signature),
            },
            RecentTx {
                tx_signature: spine_tx.signature.clone(),
                kind: "init_zk_spine_vault".into(),
                explorer_url: explorer_url(&spine_tx.signature),
            },
            RecentTx {
                tx_signature: amm_tx.signature.clone(),
                kind: "init_wsol_usdc_amm".into(),
                explorer_url: explorer_url(&amm_tx.signature),
            },
        ],
        ..PersistedLedger::default()
    };
    fs::write(
        state_dir.join("ledger.json"),
        serde_json::to_vec_pretty(&ledger).unwrap(),
    )
    .map_err(|e| e.to_string())?;

    // 9. Upload & freeze canonical d12 VKs on dsig_solana_sbf (saving config.json after each VK).
    if upload_vks {
        let f_pda = upload_and_freeze_vk_devnet(
            &mut rpc,
            rpc_url,
            &verifier_id,
            &relayer,
            &[0xF1; 32],
            fill_vk_payload,
            "coreceipt_fill_d12",
        )?;
        cfg.coreceipt_fill_vk_pda = Some(f_pda.to_string());
        fs::write(&cfg_path, serde_json::to_vec_pretty(&cfg).unwrap()).map_err(|e| e.to_string())?;

        let j_pda = upload_and_freeze_vk_devnet(
            &mut rpc,
            rpc_url,
            &verifier_id,
            &relayer,
            &[0xF2; 32],
            js_vk_payload,
            "pool5_joinsplit_d12",
        )?;
        cfg.joinsplit_vk_pda = Some(j_pda.to_string());
        fs::write(&cfg_path, serde_json::to_vec_pretty(&cfg).unwrap()).map_err(|e| e.to_string())?;
    }
    println!("{}", serde_json::to_string_pretty(&cfg).unwrap());
    Ok(())
}

fn cmd_upload_vks(state_dir: &Path, relayer_path: &Path, only: Option<&str>) -> Result<(), String> {
    let cfg_path = state_dir.join("config.json");
    let raw = fs::read_to_string(&cfg_path).map_err(|e| format!("read config.json: {e}"))?;
    let mut cfg: DevnetConfig = serde_json::from_str(&raw).map_err(|e| e.to_string())?;
    let (mut rpc, genesis_hash) = assert_strictly_devnet(&cfg.rpc_url)?;
    let relayer = read_keypair_file(relayer_path)?;
    let program_id = Address::from_str(&cfg.dreggfi_program_id).unwrap();
    let verifier_id = Address::from_str(&cfg.dsig_verifier_program_id).unwrap();
    let pool_id = hex_decode_fixed::<32>(&cfg.pool_id_hex)?;
    let genesis_bytes = bs58::decode(&genesis_hash)
        .into_vec()
        .map_err(|e| format!("decode genesis_hash: {e}"))?;
    let cluster_genesis: [u8; 32] = genesis_bytes
        .try_into()
        .map_err(|_| "genesis_hash not 32 bytes")?;
    cfg.pool_scope_hex = hex_encode(&pool5_scope(program_id.as_array(), &cluster_genesis, &pool_id));
    let relayer_sk = keccak256_parts(&[b"DREGGFI/RELAYER-VIEW/v1", relayer.pubkey().as_ref()]);
    cfg.relayer_owner_root_hex = hex_encode(&pool5_owner_root(&pool5_pk_prf(&relayer_sk), &[0u8; 32]));
    let swap_prog = Address::from_str(&cfg.amm.swap_program).unwrap();
    let swap_state = Address::from_str(&cfg.amm.swap_state).unwrap();
    let (swap_authority, _) = Address::find_program_address(&[swap_state.as_ref()], &swap_prog);
    cfg.amm.swap_authority = swap_authority.to_string();

    if cfg.alt_address.is_empty() || cfg.alt_address == "pending" {
        let pool5_addr = Address::from_str(&cfg.pool5_pda).unwrap();
        let wsol_mint = Address::from_str(&cfg.wsol.mint).unwrap();
        let usdc_mint = Address::from_str(&cfg.usdc.mint).unwrap();
        let dregg_mint = Address::from_str(&cfg.dregg.mint).unwrap();
        let tok_prog = token_program_address();
        let tok22_prog = token_2022_program_address();
        let relayer_wsol_ata = derive_ata(&relayer.pubkey(), &wsol_mint, &tok_prog);
        let relayer_usdc_ata = derive_ata(&relayer.pubkey(), &usdc_mint, &tok_prog);
        let (wsol_v_pda, _) = pool5_asset_vault_pda(&program_id, &pool_id, wsol_mint.as_array());
        let (wsol_vt_pda, _) = pool5_token_vault_pda(&program_id, &pool_id, wsol_mint.as_array());
        let (usdc_v_pda, _) = pool5_asset_vault_pda(&program_id, &pool_id, usdc_mint.as_array());
        let (usdc_vt_pda, _) = pool5_token_vault_pda(&program_id, &pool_id, usdc_mint.as_array());
        let (dregg_v_pda, _) = pool5_asset_vault_pda(&program_id, &pool_id, dregg_mint.as_array());
        let (dregg_vt_pda, _) = pool5_token_vault_pda(&program_id, &pool_id, dregg_mint.as_array());
        let slot = rpc.get_slot().map_err(|e| e.to_string())?.saturating_sub(4);
        let (create_alt_ix, alt_addr) = ix_create_alt(&relayer.pubkey(), &relayer.pubkey(), slot);
        let alt_entries = vec![
            program_id,
            verifier_id,
            pool5_addr,
            wsol_mint,
            usdc_mint,
            dregg_mint,
            wsol_v_pda,
            wsol_vt_pda,
            usdc_v_pda,
            usdc_vt_pda,
            dregg_v_pda,
            dregg_vt_pda,
            relayer_wsol_ata,
            relayer_usdc_ata,
            swap_prog,
            swap_state,
            swap_authority,
            Address::from_str(&cfg.amm.wsol_vault).unwrap(),
            Address::from_str(&cfg.amm.usdc_vault).unwrap(),
            Address::from_str(&cfg.amm.pool_mint).unwrap(),
            Address::from_str(&cfg.amm.fee_account).unwrap(),
            tok_prog,
            tok22_prog,
            dreggference_sdk::instructions_sysvar_address(),
            system_program::ID,
        ];
        let extend_alt_ix = ix_extend_alt(&alt_addr, &relayer.pubkey(), &relayer.pubkey(), &alt_entries);
        let alt_tx = rpc
            .send_and_confirm(&[create_alt_ix, extend_alt_ix], &relayer, &[&relayer])
            .map_err(|e| format!("create/extend ALT: {e}"))?;
        eprintln!(
            "[upload-vks] Created v0 ALT {alt_addr} ({} entries) | {}",
            alt_entries.len(),
            explorer_url(&alt_tx.signature)
        );
        cfg.alt_address = alt_addr.to_string();
        fs::write(&cfg_path, serde_json::to_vec_pretty(&cfg).unwrap()).map_err(|e| e.to_string())?;
    }

    let (fill_vk_payload, _) = coreceipt_fill_d12_vk();
    let (js_vk_payload, _) = pool5_joinsplit_vk(POOL_DEPTH).unwrap();
    if only.is_none() || only == Some("coreceipt") {
        let f_pda = upload_and_freeze_vk_devnet(
            &mut rpc,
            &cfg.rpc_url,
            &verifier_id,
            &relayer,
            &[0xF1; 32],
            fill_vk_payload,
            "coreceipt_fill_d12",
        )?;
        cfg.coreceipt_fill_vk_pda = Some(f_pda.to_string());
        fs::write(&cfg_path, serde_json::to_vec_pretty(&cfg).unwrap()).map_err(|e| e.to_string())?;
    }
    if only.is_none() || only == Some("joinsplit") {
        let j_pda = upload_and_freeze_vk_devnet(
            &mut rpc,
            &cfg.rpc_url,
            &verifier_id,
            &relayer,
            &[0xF2; 32],
            js_vk_payload,
            "pool5_joinsplit_d12",
        )?;
        cfg.joinsplit_vk_pda = Some(j_pda.to_string());
        fs::write(&cfg_path, serde_json::to_vec_pretty(&cfg).unwrap()).map_err(|e| e.to_string())?;
    }
    println!("{}", serde_json::to_string_pretty(&cfg).unwrap());
    Ok(())
}

// -------------------------------------------------------------------------------------------------
// HTTP Route Handlers (`API.md` exact JSON schemas)
// -------------------------------------------------------------------------------------------------

fn quad_steps_to_json(steps: &[QuadStep]) -> Value {
    Value::Array(
        steps
            .iter()
            .map(|s| {
                json!({
                    "position": s.position,
                    "siblings": [
                        hex_encode(&s.siblings[0]),
                        hex_encode(&s.siblings[1]),
                        hex_encode(&s.siblings[2]),
                    ]
                })
            })
            .collect(),
    )
}

fn handle_status(state: &Arc<Mutex<DaemonState>>) -> (u16, Value) {
    let (
        rpc_url,
        network,
        dreggfi_program_id,
        dsig_verifier_program_id,
        col_dispute_program_id,
        pool5_pda,
        spine_vault_pda,
        amm_swap_state,
        wsol_cfg,
        usdc_cfg,
        dregg_cfg,
        pool_root,
        pool_scope_hex,
        pool_depth,
        leaf_count,
        spine_tip_height,
        spine_tree_root,
        spine_leaf_count,
        clean_assoc_root,
        bad_gap_root,
        sanctioned_count,
        worker_id,
        worker_mlkem,
        worker_decaf,
        bkz_beta,
        threshold,
        num_seats,
        mpk_core_bytes,
        mpk_hash,
        pending_escrows,
        oblivious_dir_count,
        oblivious_dir_root,
        drgrabe1_count,
        dark_cow_resting,
        relayer_pubkey,
        relayer_owner_root_hex,
        recent_txs,
        min_tier_label,
        pqtlsn_committee_json,
        cross_layer_count,
        fiat_escrows_json,
    ) = {
        let st = state.lock().unwrap();
        (
            st.cfg.rpc_url.clone(),
            st.cfg.network.clone(),
            st.cfg.dreggfi_program_id.clone(),
            st.cfg.dsig_verifier_program_id.clone(),
            st.cfg.col_dispute_program_id.clone(),
            st.cfg.pool5_pda.clone(),
            st.cfg.spine_vault_pda.clone(),
            st.cfg.amm.swap_state.clone(),
            st.cfg.wsol.clone(),
            st.cfg.usdc.clone(),
            st.cfg.dregg.clone(),
            st.tree.root(),
            st.cfg.pool_scope_hex.clone(),
            st.cfg.pool_depth,
            st.tree.len(),
            st.ledger.spine_tip_height,
            st.spine.tree.root(),
            st.spine.tree.len(),
            st.clean_assoc.root(),
            st.bad_gap.root(),
            st.ledger.sanctioned_leaves.len(),
            st.onion_ingress.worker_id(),
            st.onion_ingress.worker_public_key().mlkem768_ek,
            st.onion_ingress.worker_public_key().decaf448_pk.compress().0,
            st.wibe_cohort.params.bkz_beta,
            st.wibe_cohort.params.sharing.policy.min_active_seats(),
            st.wibe_cohort.params.sharing.policy.num_seats(),
            st.wibe_cohort.mpk.to_mpk_core_bytes().len(),
            st.wibe_cohort.mpk.mpk_hash(),
            st.ledger.wibe_escrows.iter().filter(|e| !e.claimed).count(),
            st.oblivious_dir.registered_count(),
            st.oblivious_dir.directory_root().root_digest,
            st.ledger.drgrabe1_memos_b64.len(),
            st.dark_cow_book.len(),
            st.cfg.relayer_pubkey.clone(),
            st.cfg.relayer_owner_root_hex.clone(),
            st.ledger.recent_txs.clone(),
            if st.min_tier == SolanaSecurityTier::Standard128 {
                "Standard128"
            } else {
                "Everyday80"
            },
            st.pqtlsn_committee.status_json(),
            st.cross_layer_spent_l1.len(),
            json!({
                "total": st.ledger.fiat_escrows.len(),
                "pending": st.ledger.fiat_escrows.iter().filter(|e| !e.claimed).count(),
            }),
        )
    };
    // Perform RPC slot query OUTSIDE the global DaemonState lock (`#12`) and fail honestly on outage (`#18`)!
    let slot_res = RpcChainClient::new(&rpc_url)
        .map_err(|e| e.to_string())
        .and_then(|c| c.get_slot().map_err(|e| e.to_string()));
    let (current_slot_val, slot_error_val) = match slot_res {
        Ok(s) => (json!(s.to_string()), Value::Null),
        Err(e) => (Value::Null, json!(e)),
    };
    let wsol_id = Address::from_str(&wsol_cfg.mint).unwrap().to_bytes();
    let usdc_id = Address::from_str(&usdc_cfg.mint).unwrap().to_bytes();
    let dregg_id = Address::from_str(&dregg_cfg.mint).unwrap().to_bytes();
    (
        200,
        json!({
            "network": network,
            "rpc_url": rpc_url,
            "min_security_tier": min_tier_label,
            "dreggfi_program_id": dreggfi_program_id,
            "dsig_verifier_program_id": dsig_verifier_program_id,
            "col_dispute_program_id": col_dispute_program_id,
            "pool5_pda": pool5_pda,
            "spine_vault_pda": spine_vault_pda,
            "amm_pool_pda": amm_swap_state,
            "assets": {
                "wsol": { "mint": wsol_cfg.mint, "asset_id": hex_encode(&wsol_id), "decimals": wsol_cfg.decimals },
                "usdc": { "mint": usdc_cfg.mint, "asset_id": hex_encode(&usdc_id), "decimals": usdc_cfg.decimals },
                "dregg": { "mint": dregg_cfg.mint, "asset_id": hex_encode(&dregg_id), "decimals": dregg_cfg.decimals },
            },
            "current_pool_root": hex_encode(&pool_root),
            "pool_scope": pool_scope_hex,
            "pool_depth": pool_depth,
            "leaf_count": leaf_count,
            "spine_tip_height": spine_tip_height,
            "spine_tree": {
                "pool_root": hex_encode(&spine_tree_root),
                "leaf_count": spine_leaf_count,
            },
            "current_slot": current_slot_val,
            "slot_error": slot_error_val,
            "clean_assoc_root": hex_encode(&clean_assoc_root),
            "bad_gap_root": hex_encode(&bad_gap_root),
            "sanctioned_count": sanctioned_count,
            "dark_cow_resting_orders": dark_cow_resting,
            "onion_ingress": {
                "endpoint": "/v1/onion/submit",
                "worker_id": worker_id,
                "worker_mlkem768_ek_b64": BASE64.encode(worker_mlkem),
                "worker_decaf448_pk_hex": hex_encode(&worker_decaf),
                "surb_mode": "SingleMac180B",
                "surb_bytes": ONION_SURB_BYTES_1MAC,
                "max_reply_payload_len": ONION_MAX_REPLY_PAYLOAD_LEN,
            },
            "wibe_cohort": {
                "format": "DRGWIBE1",
                "profile": "Ring71-WitnessKem128",
                "bkz_beta": bkz_beta,
                "threshold": threshold,
                "num_seats": num_seats,
                "mpk_core_bytes": mpk_core_bytes,
                "mpk_hash": hex_encode(&mpk_hash),
                "pending_escrows": pending_escrows,
                "oblivious_directory_count": oblivious_dir_count,
                "oblivious_directory_root": hex_encode(&oblivious_dir_root),
                "drgrabe1_memos": drgrabe1_count,
            },
            "relayer_pubkey": relayer_pubkey,
            "relayer_owner_root": relayer_owner_root_hex,
            "recent_txs": recent_txs,
            "pqtlsn_committee": pqtlsn_committee_json,
            "fiat_escrows": fiat_escrows_json,
            "cross_layer_spent_l1_nullifiers": cross_layer_count,
        }),
    )
}

/// PoI association witness for one leaf, collected under the state lock and serialized after.
struct AssocWitnessRaw {
    leaf_index: u32,
    note_cm_hex: String,
    assoc_idx: u64,
    clean_path: Vec<QuadStep>,
    bad_gap_lo: u64,
    bad_gap_hi: u64,
    gap_slot: u64,
    gap_path: Vec<QuadStep>,
}

/// Merkle openings and PoI witnesses for one page of a leaf tree's entries.
struct LeafPageRaw {
    paths: Vec<(u32, Vec<QuadStep>)>,
    assoc: Vec<AssocWitnessRaw>,
    pairs: Vec<(u32, String, String, Box<DiscoveryPair>)>,
}

fn collect_leaf_page(
    tree: &SparsePool5Tree,
    clean_assoc: &CleanAssociationTree,
    bad_gap: &BadDepositGapTree,
    entries: &[LeafEntry],
    after: usize,
    limit: usize,
) -> LeafPageRaw {
    let mut page = LeafPageRaw {
        paths: Vec::new(),
        assoc: Vec::new(),
        pairs: Vec::new(),
    };
    for entry in entries.iter().skip(after.min(entries.len())).take(limit) {
        if let Some(pair) = &entry.discovery_v3 {
            // Page by first leaf. A pair straddling the page boundary still needs
            // both paths against this snapshot, even when limit == 1.
            let next = &entries[entry.leaf_index as usize + 1];
            page.pairs.push((entry.leaf_index, entry.note_cm_hex.clone(), next.note_cm_hex.clone(), pair.clone()));
            if next.leaf_index as usize >= after.saturating_add(limit) {
                if let Some((steps, _)) = tree.opening(next.leaf_index) {
                    page.paths.push((next.leaf_index, steps));
                }
            }
        }
        if let Some((steps, _)) = tree.opening(entry.leaf_index) {
            page.paths.push((entry.leaf_index, steps));
        }
        if let Ok(cm) = hex_decode_fixed::<32>(&entry.note_cm_hex) {
            if let (Ok((assoc_idx, clean_path)), Ok((lo, hi, gap_slot, gap_path))) = (
                clean_assoc.inclusion_proof(u64::from(entry.leaf_index), cm),
                bad_gap.exclusion_proof(u64::from(entry.leaf_index)),
            ) {
                page.assoc.push(AssocWitnessRaw {
                    leaf_index: entry.leaf_index,
                    note_cm_hex: entry.note_cm_hex.clone(),
                    assoc_idx,
                    clean_path,
                    bad_gap_lo: lo,
                    bad_gap_hi: hi,
                    gap_slot,
                    gap_path,
                });
            }
        }
    }
    page
}

/// The caller supplies the tree context (top-level L1 or nested spine).
fn leaf_page_json(page: LeafPageRaw) -> (Value, Value, Vec<Value>) {
    let mut paths_map = serde_json::Map::new();
    for (idx, steps) in page.paths {
        paths_map.insert(idx.to_string(), quad_steps_to_json(&steps));
    }
    let witnesses: Vec<Value> = page
        .assoc
        .into_iter()
        .map(|w| {
            json!({
                "deposit_leaf_idx": w.leaf_index.to_string(),
                "note_cm": w.note_cm_hex,
                "assoc_leaf_idx": w.assoc_idx.to_string(),
                "clean_path": quad_steps_to_json(&w.clean_path),
                "bad_gap_lo": w.bad_gap_lo.to_string(),
                "bad_gap_hi": w.bad_gap_hi.to_string(),
                "gap_slot_idx": w.gap_slot.to_string(),
                "gap_path": quad_steps_to_json(&w.gap_path),
            })
        })
        .collect();
    let pairs = page.pairs.into_iter().map(|(first, cm0, cm1, pair)| json!({
        "first_leaf_index": first.to_string(),
        "cm_out0": cm0,
        "cm_out1": cm1,
        "tx_signature": pair.tx_signature,
        "memo_hash": pair.memo_hash,
        "memos": pair.memos,
    })).collect();
    (Value::Object(paths_map), Value::Array(witnesses), pairs)
}

fn handle_sync(state: &Arc<Mutex<DaemonState>>, after: usize, limit: usize) -> (u16, Value) {
    let page_limit = limit.clamp(1, MAX_SYNC_PAGE_LIMIT);
    // Snapshot strictly the requested page slice under a short lock (`#12`, `#29`), then serialize outside!
    let (
        pool_root,
        pool_scope_hex,
        pool_depth,
        poi_depth,
        leaf_count,
        spine_tip_height,
        clean_assoc_root,
        bad_gap_root,
        worker_id,
        worker_mlkem,
        worker_decaf,
        bkz_beta,
        threshold,
        num_seats,
        mpk_core_bytes,
        mpk_hash,
        pending_escrows,
        oblivious_dir_count,
        oblivious_dir_root,
        drgrabe1_total,
        memos_page,
        rabe_page,
        escrows_page,
        nfs_page,
        l1_page,
        spine_page,
        spine_memos_page,
        spine_tree_root,
        spine_leaf_count,
        spine_clean_root,
        spine_bad_root,
        has_more,
    ) = {
        let st = state.lock().unwrap();
        let l1_page = collect_leaf_page(
            &st.tree,
            &st.clean_assoc,
            &st.bad_gap,
            &st.ledger.leaves,
            after,
            page_limit,
        );
        // Spine outputs are opened against the spine tree and its own association trees; their
        // indices collide with `DRGPOOL5` indices, so they are served in a separate section.
        let spine_page = collect_leaf_page(
            &st.spine.tree,
            &st.spine.clean_assoc,
            &st.spine.bad_gap,
            &st.ledger.spine_leaves,
            after,
            page_limit,
        );
        let spine_memos_page: Vec<String> = st
            .ledger
            .spine_drgdisc2_memos_b64
            .iter()
            .skip(after.min(st.ledger.spine_drgdisc2_memos_b64.len()))
            .take(page_limit)
            .cloned()
            .collect();
        let memos_page: Vec<String> = st
            .ledger
            .drgdisc2_memos_b64
            .iter()
            .skip(after.min(st.ledger.drgdisc2_memos_b64.len()))
            .take(page_limit)
            .cloned()
            .collect();
        let rabe_page: Vec<String> = st
            .ledger
            .drgrabe1_memos_b64
            .iter()
            .skip(after.min(st.ledger.drgrabe1_memos_b64.len()))
            .take(page_limit)
            .cloned()
            .collect();
        let escrows_page: Vec<WibeEscrowRecord> = st
            .ledger
            .wibe_escrows
            .iter()
            .skip(after.min(st.ledger.wibe_escrows.len()))
            .take(page_limit)
            .cloned()
            .collect();
        let nfs_page: Vec<String> = st
            .ledger
            .spent_nullifiers_hex
            .iter()
            .skip(after.min(st.ledger.spent_nullifiers_hex.len()))
            .take(page_limit)
            .cloned()
            .collect();
        let max_len = st
            .ledger
            .leaves
            .len()
            .max(st.ledger.drgdisc2_memos_b64.len())
            .max(st.ledger.drgrabe1_memos_b64.len())
            .max(st.ledger.wibe_escrows.len())
            .max(st.ledger.spent_nullifiers_hex.len())
            .max(st.ledger.spine_leaves.len())
            .max(st.ledger.spine_drgdisc2_memos_b64.len());
        let has_more = after.saturating_add(page_limit) < max_len;
        (
            st.tree.root(),
            st.cfg.pool_scope_hex.clone(),
            st.cfg.pool_depth,
            st.cfg.poi_depth,
            st.tree.len(),
            st.ledger.spine_tip_height,
            st.clean_assoc.root(),
            st.bad_gap.root(),
            st.onion_ingress.worker_id(),
            st.onion_ingress.worker_public_key().mlkem768_ek,
            st.onion_ingress.worker_public_key().decaf448_pk.compress().0,
            st.wibe_cohort.params.bkz_beta,
            st.wibe_cohort.params.sharing.policy.min_active_seats(),
            st.wibe_cohort.params.sharing.policy.num_seats(),
            st.wibe_cohort.mpk.to_mpk_core_bytes().len(),
            st.wibe_cohort.mpk.mpk_hash(),
            st.ledger.wibe_escrows.iter().filter(|e| !e.claimed).count(),
            st.oblivious_dir.registered_count(),
            st.oblivious_dir.directory_root().root_digest,
            st.ledger.drgrabe1_memos_b64.len(),
            memos_page,
            rabe_page,
            escrows_page,
            nfs_page,
            l1_page,
            spine_page,
            spine_memos_page,
            st.spine.tree.root(),
            st.spine.tree.len(),
            st.spine.clean_assoc.root(),
            st.spine.bad_gap.root(),
            has_more,
        )
    };

    let (paths_json, assoc_witnesses, pairs) = leaf_page_json(l1_page);
    let (spine_paths_json, spine_assoc_witnesses, spine_pairs) = leaf_page_json(spine_page);
    (
        200,
        json!({
            "pool_root": hex_encode(&pool_root),
            "current_pool_root": hex_encode(&pool_root),
            "pool_scope": pool_scope_hex,
            "pool_depth": pool_depth,
            "leaf_count": leaf_count,
            "spine_tip_height": spine_tip_height,
            "clean_assoc_root": hex_encode(&clean_assoc_root),
            "bad_gap_root": hex_encode(&bad_gap_root),
            "poi_depth": poi_depth,
            "page_after": after,
            "page_limit": page_limit,
            "next_cursor": after.saturating_add(page_limit),
            "has_more": has_more,
            "onion_ingress": {
                "endpoint": "/v1/onion/submit",
                "worker_id": worker_id,
                "worker_mlkem768_ek_b64": BASE64.encode(worker_mlkem),
                "worker_decaf448_pk_hex": hex_encode(&worker_decaf),
                "surb_mode": "SingleMac180B",
                "surb_bytes": ONION_SURB_BYTES_1MAC,
                "max_reply_payload_len": ONION_MAX_REPLY_PAYLOAD_LEN,
            },
            "wibe_cohort": {
                "format": "DRGWIBE1",
                "profile": "Ring71-WitnessKem128",
                "bkz_beta": bkz_beta,
                "threshold": threshold,
                "num_seats": num_seats,
                "mpk_core_bytes": mpk_core_bytes,
                "mpk_hash": hex_encode(&mpk_hash),
                "pending_escrows": pending_escrows,
                "oblivious_directory_count": oblivious_dir_count,
                "oblivious_directory_root": hex_encode(&oblivious_dir_root),
                "drgrabe1_memos": drgrabe1_total,
            },
            "drgdisc3_pairs": pairs,
            "drgdisc2_memos": memos_page,
            "drgrabe1_memos": rabe_page,
            "wibe_escrows": escrows_page,
            "paths": paths_json,
            "spent_nullifiers": nfs_page,
            "association_witnesses": assoc_witnesses,
            "spine_tree": {
                "pool_root": hex_encode(&spine_tree_root),
                "leaf_count": spine_leaf_count,
                "clean_assoc_root": hex_encode(&spine_clean_root),
                "bad_gap_root": hex_encode(&spine_bad_root),
                "paths": spine_paths_json,
                "association_witnesses": spine_assoc_witnesses,
                "drgdisc3_pairs": spine_pairs,
                "drgdisc2_memos": spine_memos_page,
            },
        }),
    )
}

fn handle_faucet(state: &Arc<Mutex<DaemonState>>, body: &Value) -> (u16, Value) {
    let owner_hex = match body.get("ownerRoot5").and_then(Value::as_str) {
        Some(v) => v,
        None => return (400, json!({"error": "missing ownerRoot5"})),
    };
    let owner_root = match hex_decode_fixed::<32>(owner_hex) {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": format!("invalid ownerRoot5: {e}")})),
    };
    let asset_key = body.get("asset").and_then(Value::as_str).unwrap_or("usdc");
    let amount: u64 = match body
        .get("amount")
        .and_then(|v| v.as_str().and_then(|s| s.parse().ok()).or_else(|| v.as_u64()))
    {
        Some(a) if a > 0 => a,
        _ => return (400, json!({"error": "amount must be a positive integer"})),
    };
    let max_cap = match asset_key.to_ascii_lowercase().as_str() {
        "wsol" | "sol" => 500_000_000u64,     // 0.5 wSOL max per drip
        "usdc" => 10_000_000_000u64,          // 10,000 USDC max per drip
        "dregg" => 100_000_000_000u64,        // 100,000 DREGG max per drip
        _ => return (400, json!({"error": "unsupported asset"})),
    };
    if amount > max_cap {
        return (400, json!({"error": format!("faucet amount exceeds Devnet cap {max_cap}")}));
    }

    let opt_descriptor = match body.get("receive_descriptor").and_then(Value::as_str) {
        Some(b64) => match BASE64
            .decode(b64)
            .map_err(|e| e.to_string())
            .and_then(|raw| Pool5WalletDescriptor::decode(&raw))
        {
            Ok(d) => {
                if d.owner_root != owner_root {
                    return (400, json!({"error": "receive_descriptor owner_root does not match ownerRoot5"}));
                }
                Some(d)
            }
            Err(e) => return (400, json!({"error": format!("invalid receive_descriptor: {e}")})),
        },
        None => None,
    };

    // Enforce per-owner sliding-window rate limit on `/v1/devnet/faucet` (`#2`)!
    let (asset, program_id, pool_id, pool_scope, relayer_copy, rpc_url) = {
        let mut st = state.lock().unwrap();
        let now = Instant::now();
        let window = Duration::from_secs(FAUCET_WINDOW_SECS);
        let entry = st.faucet_rate_log.entry(owner_hex.to_string()).or_default();
        entry.retain(|&ts| now.duration_since(ts) < window);
        if entry.len() >= FAUCET_MAX_DRIPS_PER_WINDOW {
            return (
                429,
                json!({"error": format!("Devnet faucet rate limit exceeded ({FAUCET_MAX_DRIPS_PER_WINDOW} drips / {FAUCET_WINDOW_SECS}s)")}),
            );
        }
        entry.push(now);
        let asset = match st.asset_cfg(asset_key) {
            Ok(a) => a.clone(),
            Err(e) => return (400, json!({"error": e})),
        };
        (
            asset,
            Address::from_str(&st.cfg.dreggfi_program_id).unwrap(),
            hex_decode_fixed::<32>(&st.cfg.pool_id_hex).unwrap(),
            hex_decode_fixed::<32>(&st.cfg.pool_scope_hex).unwrap(),
            st.relayer.insecure_clone(),
            st.cfg.rpc_url.clone(),
        )
    };
    let mint = Address::from_str(&asset.mint).unwrap();
    let tok_prog = Address::from_str(&asset.token_program).unwrap();
    let relayer_pk = relayer_copy.pubkey();
    let relayer_ata = derive_ata(&relayer_pk, &mint, &tok_prog);
    let mut rpc = match RpcChainClient::new(&rpc_url) {
        Ok(r) => r,
        Err(e) => return (502, json!({"error": format!("RPC client init failed: {e}")})),
    };

    // Ensure relayer has sufficient balance (mint for Devnet USDC, wrap for wSOL) OUTSIDE the global lock (`#12`).
    let mut ixs = Vec::new();
    if asset_key.eq_ignore_ascii_case("usdc") {
        let mint_ix = match spl_tok_ix::mint_to(&tok_prog, &mint, &relayer_ata, &relayer_pk, &[], amount) {
            Ok(ix) => ix,
            Err(e) => return (500, json!({"error": e.to_string()})),
        };
        ixs.push(mint_ix);
    } else if asset_key.eq_ignore_ascii_case("wsol") || asset_key.eq_ignore_ascii_case("sol") {
        let bal = rpc.get_token_balance(&relayer_ata).unwrap_or(0);
        if bal < amount {
            ixs.push(system_ix::transfer(&relayer_pk, &relayer_ata, amount - bal));
            if let Ok(sync_ix) = spl_tok_ix::sync_native(&tok_prog, &relayer_ata) {
                ixs.push(sync_ix);
            }
        }
    }

    let mut salt = [0u8; 24];
    OsRng.fill_bytes(&mut salt);
    let note = DrgPool5Note::standard(mint.to_bytes(), amount, owner_root, salt);
    ixs.push(ix_compute_unit_limit(400_000));
    ixs.push(ix_deposit_pool5_note(
        &program_id,
        &relayer_pk,
        &pool_id,
        &DepositPool5NoteArgs {
            note,
            decimals: asset.decimals,
        },
        Some((&relayer_ata, &tok_prog)),
    ));

    let receipt = match rpc.send_and_confirm(&ixs, &relayer_copy, &[&relayer_copy]) {
        Ok(r) => r,
        Err(e) => return (502, json!({"error": format!("Devnet DEPOSIT_POOL5_NOTE failed: {e}")})),
    };

    let mut st = state.lock().unwrap();
    let cm = note.commitment();
    let (leaf_idx, pool_root) = match st.record_leaf(cm) {
        Ok(v) => v,
        Err(e) => return (500, json!({"error": e})),
    };
    let mut memo_b64 = None;
    if let Some(desc) = opt_descriptor {
        let mut seed = [0u8; 32];
        OsRng.fill_bytes(&mut seed);
        if let Ok(env) = seal_pool5_discovery_memo_scoped(
            &desc.ek_1024,
            &desc.dir_id,
            &pool_scope,
            &note,
            u64::from(leaf_idx),
            b"faucet-shield",
            &seed,
        ) {
            let enc = BASE64.encode(&env);
            st.ledger.drgdisc2_memos_b64.push(enc.clone());
            memo_b64 = Some(enc);
        }
    }
    st.record_tx(&receipt.signature, &format!("faucet_{asset_key}"));
    if let Err(e) = st.save_ledger() {
        return (500, json!({"error": format!("failed to persist ledger after faucet: {e}")}));
    }

    (
        200,
        json!({
            "tx_signature": receipt.signature,
            "explorer_url": explorer_url(&receipt.signature),
            "leaf_index": leaf_idx.to_string(),
            "pool_root": hex_encode(&pool_root),
            "note_cm": hex_encode(&cm),
            "note_preimage": BASE64.encode(note.preimage()),
            "drgdisc2_memo": memo_b64,
        }),
    )
}

fn parse_security_tier(s: &str) -> Result<SolanaSecurityTier, String> {
    match s {
        "Everyday80" | "1" => Ok(SolanaSecurityTier::Everyday80),
        "Standard128" | "2" => Ok(SolanaSecurityTier::Standard128),
        other => Err(format!("unsupported security_tier '{other}'")),
    }
}

fn handle_intent_swap(state: &Arc<Mutex<DaemonState>>, body: &Value) -> (u16, Value) {
    let sell_key = match body.get("sell_asset").and_then(Value::as_str) {
        Some(v) => v,
        None => return (400, json!({"error": "missing sell_asset"})),
    };
    let buy_key = match body.get("buy_asset").and_then(Value::as_str) {
        Some(v) => v,
        None => return (400, json!({"error": "missing buy_asset"})),
    };
    if sell_key.eq_ignore_ascii_case(buy_key) {
        return (400, json!({"error": "sell_asset and buy_asset must differ"}));
    }
    let allow_dark_cow = body
        .get("allow_dark_cow_netting")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let settlement_mode = body
        .get("settlement_mode")
        .and_then(Value::as_str)
        .unwrap_or("atomic_flash_swap");
    if settlement_mode != "atomic_flash_swap"
        && settlement_mode != "dark_cow_queue"
        && settlement_mode != "dark_cow_netting"
    {
        return (
            400,
            json!({"error": format!("unsupported settlement_mode '{settlement_mode}' (expected atomic_flash_swap, dark_cow_netting, or dark_cow_queue)")}),
        );
    }
    let terms_b64 = match body.get("terms_bytes").and_then(Value::as_str) {
        Some(v) => v,
        None => return (400, json!({"error": "missing terms_bytes"})),
    };
    let terms_raw = match BASE64.decode(terms_b64) {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": format!("invalid terms_bytes base64: {e}")})),
    };
    let terms = match ShieldedCoReceiptTerms::decode(&terms_raw) {
        Some(t) => t,
        None => return (400, json!({"error": "malformed 280-byte ShieldedCoReceiptTerms"})),
    };
    if let Err(e) = terms.validate() {
        return (400, json!({"error": format!("invalid CoReceipt terms: {e:?}")}));
    }
    let fill_secret = match body
        .get("fill_secret")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing fill_secret".to_string())
        .and_then(hex_decode_fixed::<32>)
    {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": e})),
    };
    let desc_b64 = match body.get("receive_descriptor").and_then(Value::as_str) {
        Some(v) => v,
        None => return (400, json!({"error": "missing receive_descriptor"})),
    };
    let desc = match BASE64
        .decode(desc_b64)
        .map_err(|e| e.to_string())
        .and_then(|raw| Pool5WalletDescriptor::decode(&raw))
    {
        Ok(d) => d,
        Err(e) => return (400, json!({"error": format!("invalid receive_descriptor: {e}")})),
    };
    // Enforce exact SDK precommit binding (`#2`)!
    if terms.receive_precommit != desc.owner_root {
        return (
            400,
            json!({"error": "terms.receive_precommit does not match receive_descriptor.owner_root"}),
        );
    }
    let order_salt = match body
        .get("order_salt")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing order_salt (relayer-funded swap creation is disabled; fund via /v1/devnet/faucet first)".to_string())
        .and_then(hex_decode_fixed::<24>)
    {
        Ok(s) => s,
        Err(e) => return (400, json!({"error": e})),
    };
    let order_note = terms.initial_note(&fill_secret, order_salt);
    let expected_order_cm = order_note.commitment();

    // Require MANDATORY maker-bound `coreceipt_proof` (`Pool5Spend` at >= pinned `min_tier`, `#2`, `#10`)!
    let cp = match body.get("coreceipt_proof").filter(|v| v.is_object()) {
        Some(v) => v,
        None => {
            return (
                400,
                json!({"error": "missing required maker-bound coreceipt_proof on /v1/intent/swap"}),
            );
        }
    };
    let depth = cp.get("depth").and_then(Value::as_u64).unwrap_or(POOL_DEPTH as u64) as usize;
    let Some(depth_mode) = Pool5DepthMode::from_depth(depth) else {
        return (400, json!({"error": "unsupported coreceipt_proof depth"}));
    };
    let tier_str = cp
        .get("security_tier")
        .and_then(Value::as_str)
        .unwrap_or("Standard128");
    let claimed_tier = match parse_security_tier(tier_str) {
        Ok(t) => t,
        Err(e) => return (400, json!({"error": e})),
    };
    let vk_d = match cp
        .get("vk_digest")
        .and_then(Value::as_str)
        .ok_or("missing coreceipt_proof.vk_digest".to_string())
        .and_then(hex_decode_fixed::<32>)
    {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": e})),
    };
    let st_r = match cp
        .get("statements_root")
        .and_then(Value::as_str)
        .ok_or("missing coreceipt_proof.statements_root".to_string())
        .and_then(hex_decode_fixed::<32>)
    {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": e})),
    };
    let proof_bytes = match cp
        .get("proof_bytes")
        .and_then(Value::as_str)
        .ok_or("missing coreceipt_proof.proof_bytes".to_string())
        .and_then(|b| BASE64.decode(b).map_err(|e| e.to_string()))
    {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": e})),
    };
    let stmt_obj = match cp.get("statement").and_then(Value::as_object) {
        Some(o) => o,
        None => return (400, json!({"error": "missing required coreceipt_proof.statement"})),
    };
    let parse_s32 = |k: &str| -> Result<[u8; 32], String> {
        stmt_obj
            .get(k)
            .and_then(Value::as_str)
            .ok_or_else(|| format!("missing coreceipt_proof.statement.{k}"))
            .and_then(hex_decode_fixed::<32>)
    };
    let (sp_nf0, sp_nf1, sp_c0, sp_c1, sp_c2, sp_pa, sp_po, sp_bd, sp_pr, sp_ps) = match (
        parse_s32("nf0"),
        parse_s32("nf1"),
        parse_s32("cm_out0"),
        parse_s32("cm_out1"),
        parse_s32("cm_out2"),
        parse_s32("pub_asset"),
        stmt_obj
            .get("pub_out")
            .and_then(|v| v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok())))
            .ok_or_else(|| "missing coreceipt_proof.statement.pub_out".to_string()),
        parse_s32("binding"),
        parse_s32("pool_root"),
        parse_s32("pool_scope"),
    ) {
        (Ok(a), Ok(b), Ok(c0), Ok(c1), Ok(c2), Ok(pa), Ok(po), Ok(bd), Ok(pr), Ok(ps)) => {
            (a, b, c0, c1, c2, pa, po, bd, pr, ps)
        }
        _ => {
            return (
                400,
                json!({"error": "coreceipt_proof.statement missing or malformed required fields"}),
            );
        }
    };
    let sp = Pool5SpendPublic {
        pool_root: sp_pr,
        pool_scope: sp_ps,
        nf0: sp_nf0,
        nf1: sp_nf1,
        cm_out: [sp_c0, sp_c1, sp_c2],
        pub_asset: sp_pa,
        pub_out: sp_po,
        binding: sp_bd,
    };
    if sp.statements_root() != st_r {
        return (400, json!({"error": "coreceipt_proof statements_root mismatch"}));
    }
    if sp.cm_out[0] != expected_order_cm {
        return (
            400,
            json!({"error": "coreceipt_proof statement.cm_out0 does not bind order_note commitment"}),
        );
    }
    if sp.nf0 == sp.nf1 || sp.nf0 == [0u8; 32] || sp.nf1 == [0u8; 32] {
        return (400, json!({"error": "coreceipt_proof nullifiers must be non-zero and distinct"}));
    }

    let (spend_vk_payload, expected_spend_vk) = pool5_spend_vk(depth_mode);
    if vk_d != *expected_spend_vk {
        return (
            400,
            json!({"error": "coreceipt_proof vk_digest does not match pinned pool5_spend VK"}),
        );
    }

    // Check daemon policy & verify maker proof BEFORE mutating any state (`#2`, `#10`).
    let (sell_cfg, buy_cfg, min_tier, pool_scope, pool_depth, cfg_clone, relayer_copy) = {
        let st = state.lock().unwrap();
        if depth != st.cfg.pool_depth {
            return (
                400,
                json!({"error": format!("coreceipt_proof depth {depth} != pool_depth {}", st.cfg.pool_depth)}),
            );
        }
        let sell_cfg = match st.asset_cfg(sell_key) {
            Ok(a) => a.clone(),
            Err(e) => return (400, json!({"error": e})),
        };
        let buy_cfg = match st.asset_cfg(buy_key) {
            Ok(a) => a.clone(),
            Err(e) => return (400, json!({"error": e})),
        };
        let pool_scope = hex_decode_fixed::<32>(&st.cfg.pool_scope_hex).unwrap();
        if sp.pool_scope != pool_scope {
            return (400, json!({"error": "coreceipt_proof pool_scope mismatch"}));
        }
        if !st.known_roots.contains(&sp.pool_root) {
            return (400, json!({"error": "coreceipt_proof references unknown pool_root"}));
        }
        if st.spent_nullifiers.contains(&sp.nf0) || st.spent_nullifiers.contains(&sp.nf1) {
            return (409, json!({"error": "coreceipt_proof nullifier already spent"}));
        }
        (
            sell_cfg,
            buy_cfg,
            st.min_tier,
            pool_scope,
            st.cfg.pool_depth,
            st.cfg.clone(),
            st.relayer.insecure_clone(),
        )
    };
    let sell_mint = Address::from_str(&sell_cfg.mint).unwrap();
    let buy_mint = Address::from_str(&buy_cfg.mint).unwrap();
    if terms.sell_mint != sell_mint.to_bytes() || terms.buy_mint != buy_mint.to_bytes() {
        return (400, json!({"error": "terms sell_mint/buy_mint do not match requested assets"}));
    }
    if claimed_tier.tag() < min_tier.tag() {
        return (
            400,
            json!({"error": format!("security_tier {claimed_tier:?} below daemon minimum {min_tier:?}")}),
        );
    }
    let proved = ProvedSlab {
        vk_digest: vk_d,
        statements_root: st_r,
        batch_count: cp.get("batch_count").and_then(Value::as_u64).unwrap_or(1) as u16,
        security_tier: claimed_tier.tag(),
        proof_bytes,
    };
    // Verify host proof OUTSIDE global mutex against pinned `min_tier` (`#10`, `#12`)!
    if let Err(e) = verify_solana_slab_host_min_tier(spend_vk_payload, &proved, min_tier) {
        return (
            400,
            json!({"error": format!("coreceipt_proof host verification failed: {e:?}")}),
        );
    }
    let spent_nfs_from_proof = vec![sp.nf0, sp.nf1];
    let _ = pool_depth;

    // Locate or verify pre-committed `order_leaf_idx` (or commit verified `cm_out0` from the
    // maker's verified `Pool5Spend` proof strictly under Dark CoW mode!).
    let opt_order_leaf_idx = body
        .get("order_leaf_idx")
        .and_then(|v| v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok())))
        .map(|v| v as u32);

    // LIVE DARK-COW NETTING ROUTE:
    // When `allow_dark_cow_netting: true` (or `settlement_mode` requests dark CoW), attempt
    // internal 3-custodian `DarkFbaSettlement` uniform-price netting against resting opposing
    // orders BEFORE touching any public AMM!
    if allow_dark_cow || settlement_mode == "dark_cow_queue" || settlement_mode == "dark_cow_netting" {
        let mut st = state.lock().unwrap();
        // Re-check nullifiers under lock after host proof verification (including resting dark CoW book).
        if st.spent_nullifiers.contains(&sp.nf0)
            || st.spent_nullifiers.contains(&sp.nf1)
            || st.dark_cow_book.iter().any(|p| {
                p.spent_nfs_from_proof.contains(&sp.nf0)
                    || p.spent_nfs_from_proof.contains(&sp.nf1)
            })
        {
            return (409, json!({"error": "coreceipt_proof nullifier already spent or reserved"}));
        }
        let match_pos = st.dark_cow_book.iter().position(|peer| {
            peer.sell_mint == buy_mint.to_bytes()
                && peer.buy_mint == sell_mint.to_bytes()
                && peer.order_id != expected_order_cm
        });
        if let Some(pos) = match_pos {
            let peer = st.dark_cow_book[pos].clone();
            // Dimensionally consistent Dark CoW clearing:
            // `good` = incoming maker's `sell_mint` (`terms.total_sell`),
            // `quote` = incoming maker's `buy_mint` (`peer.terms.total_sell`).
            let lot_size = terms.min_lot.max(1);
            let my_lots = u16::try_from(terms.total_sell / lot_size)
                .unwrap_or(u16::MAX)
                .max(1);
            let peer_lots = u16::try_from(peer.terms.end_min_buy.div_ceil(lot_size))
                .unwrap_or(u16::MAX)
                .max(1);
            let my_min_quote_per_lot = terms.end_min_buy.div_ceil(u64::from(my_lots));
            let peer_max_quote_per_lot = peer.terms.total_sell / u64::from(peer_lots);
            if peer_max_quote_per_lot >= my_min_quote_per_lot {
                let midpoint_price = my_min_quote_per_lot
                    + (peer_max_quote_per_lot - my_min_quote_per_lot) / 2;
                let dark_terms = DarkSettlementTerms {
                    good_asset: 1,
                    quote_asset: 2,
                    lot_size,
                    tick_base: midpoint_price.max(1),
                    tick_step: 1,
                };
                let my_p = u64::from_le_bytes(expected_order_cm[0..8].try_into().unwrap());
                let peer_p = u64::from_le_bytes(peer.order_id[0..8].try_into().unwrap()) ^ 1;
                let dark_orders = [
                    DarkCoWOrder {
                        order_id: expected_order_cm,
                        principal_id: my_p,
                        buy_good: false,
                        limit_tick: 0,
                        lots: my_lots,
                    },
                    DarkCoWOrder {
                        order_id: peer.order_id,
                        principal_id: peer_p,
                        buy_good: true,
                        limit_tick: 0,
                        lots: peer_lots,
                    },
                ];
                let cow_outcome = match InterchainCoWNetter.clear_batch([1, 1], dark_terms, &dark_orders) {
                    Ok(o) => o,
                    Err(e) => return (500, json!({"error": format!("Dark CoW clear_batch failed: {e:?}")})),
                };
                if let Err(e) = InterchainCoWNetter::verify_outcome(&cow_outcome) {
                    return (500, json!({"error": format!("Dark CoW verify_outcome failed: {e:?}")}));
                }
                if cow_outcome.cleared_lots > 0 {
                    let netted_sell = cow_outcome.per_order[0]
                        .netted_good_amount
                        .min(terms.total_sell);
                    let netted_buy = cow_outcome.per_order[0]
                        .netted_quote_amount
                        .min(peer.terms.total_sell);
                    if netted_sell > 0
                        && netted_buy >= terms.end_min_buy
                        && netted_sell >= peer.terms.end_min_buy
                    {
                        let my_fk = dreggference_wire::coreceipt_flash::coreceipt_fill_key(
                            &terms.app_tag(),
                            &fill_secret,
                        );
                        let my_leaf = opt_order_leaf_idx.unwrap_or(st.tree.len());
                        let my_nf = pool5_nullifier(
                            &my_fk,
                            &expected_order_cm,
                            u64::from(my_leaf),
                            &pool_scope,
                        );
                        let peer_fk = dreggference_wire::coreceipt_flash::coreceipt_fill_key(
                            &peer.terms.app_tag(),
                            &peer.fill_secret,
                        );
                        let peer_nf = pool5_nullifier(
                            &peer_fk,
                            &peer.order_note.commitment(),
                            u64::from(peer.order_leaf_idx),
                            &pool_scope,
                        );
                        let my_proceeds = terms.buy_proceeds_note(netted_buy, &fill_secret, &my_nf);
                        let peer_proceeds =
                            peer.terms
                                .buy_proceeds_note(netted_sell, &peer.fill_secret, &peer_nf);
                        let my_proc_cm = my_proceeds.commitment();
                        let peer_proc_cm = peer_proceeds.commitment();

                        // Atomic mirror commit: snapshot before mutating!
                        let mirror_snap = st.snapshot_mirror();
                        // Netting settles inside the daemon with no on-chain insert, so the
                        // proceeds go to the spine mirror and `DRGPOOL5` parity is untouched.
                        let commit_res = (|| -> Result<(u32, u32, String, String), String> {
                            let (my_idx, _) = st.record_spine_leaf(my_proc_cm)?;
                            let (peer_idx, _) = st.record_spine_leaf(peer_proc_cm)?;
                            let mut s1 = [0u8; 32];
                            let mut s2 = [0u8; 32];
                            OsRng.fill_bytes(&mut s1);
                            OsRng.fill_bytes(&mut s2);
                            let m1 = seal_pool5_discovery_memo_scoped(
                                &desc.ek_1024,
                                &desc.dir_id,
                                &pool_scope,
                                &my_proceeds,
                                u64::from(my_idx),
                                b"dark-cow-netted",
                                &s1,
                            )?;
                            let m2 = seal_pool5_discovery_memo_scoped(
                                &peer.desc.ek_1024,
                                &peer.desc.dir_id,
                                &pool_scope,
                                &peer_proceeds,
                                u64::from(peer_idx),
                                b"dark-cow-netted",
                                &s2,
                            )?;
                            let m1_b64 = BASE64.encode(&m1);
                            let m2_b64 = BASE64.encode(&m2);
                            // Netting settles inside the daemon: every input and order note it
                            // consumes is a `DRGPOOL5` note that `DRGPOOL5` never sees spent.
                            for nf_item in spent_nfs_from_proof
                                .iter()
                                .chain(peer.spent_nfs_from_proof.iter())
                                .chain([my_nf, peer_nf].iter())
                            {
                                st.mark_cross_layer_l1_spent(*nf_item, "dark_cow_netting");
                            }
                            st.ledger.spine_drgdisc2_memos_b64.push(m1_b64.clone());
                            st.ledger.spine_drgdisc2_memos_b64.push(m2_b64.clone());
                            st.dark_cow_book.remove(pos);
                            st.save_ledger()?;
                            Ok((my_idx, peer_idx, m1_b64, m2_b64))
                        })();
                        match commit_res {
                            Ok((my_idx, peer_idx, m1_b64, m2_b64)) => {
                                return (
                                    200,
                                    json!({
                                        "settlement_route": "dark_cow_netted",
                                        "public_amm_volume": "0",
                                        "cow_cleared_lots": cow_outcome.cleared_lots,
                                        "cow_clearing_price": cow_outcome.clearing_price_per_lot.unwrap_or(0).to_string(),
                                        "sold_amount": netted_sell.to_string(),
                                        "buy_delivered": netted_buy.to_string(),
                                        "buy_proceeds_cm": hex_encode(&my_proc_cm),
                                        "output_tree": LeafTree::LayerlessSpine.as_str(),
                                        "proceeds_leaf_index": my_idx.to_string(),
                                        "peer_proceeds_cm": hex_encode(&peer_proc_cm),
                                        "peer_proceeds_leaf_index": peer_idx.to_string(),
                                        "drgdisc2_memo": m1_b64,
                                        "peer_drgdisc2_memo": m2_b64,
                                    }),
                                );
                            }
                            Err(e) => {
                                st.restore_mirror(mirror_snap);
                                return (500, json!({"error": format!("Dark CoW atomic commit failed: {e}")}));
                            }
                        }
                    }
                }
            }
        }
        if settlement_mode == "dark_cow_queue" || settlement_mode == "dark_cow_netting" {
            let leaf_idx = opt_order_leaf_idx.unwrap_or(st.tree.len());
            st.dark_cow_book.push(RestingDarkCoWOrder {
                order_id: expected_order_cm,
                sell_mint: sell_mint.to_bytes(),
                buy_mint: buy_mint.to_bytes(),
                terms,
                fill_secret,
                order_note,
                order_leaf_idx: leaf_idx,
                desc,
                spent_nfs_from_proof,
            });
            return (
                200,
                json!({
                    "settlement_route": "dark_cow_queued",
                    "order_id": hex_encode(&expected_order_cm),
                    "resting_orders": st.dark_cow_book.len(),
                }),
            );
        }
    }

    // Direct live AMM flash-swap requires the maker's order_note to already exist in DRGPOOL5 (`#2`).
    let order_leaf_idx = match opt_order_leaf_idx {
        Some(idx) => idx,
        None => {
            return (
                400,
                json!({"error": "missing order_leaf_idx for atomic_flash_swap (deposit note first)"}),
            );
        }
    };
    let (order_path, pool_root) = {
        let st = state.lock().unwrap();
        if st.leaf_commitment_at(order_leaf_idx) != Some(expected_order_cm) {
            return (
                400,
                json!({"error": "order_note commitment does not match leaf at order_leaf_idx"}),
            );
        }
        match st.tree.opening(order_leaf_idx) {
            Some(v) => v,
            None => return (400, json!({"error": "order_leaf_idx out of range"})),
        }
    };

    // Quote live on-chain SPL Token-Swap wSOL <-> USDC pool reserves OUTSIDE global mutex (`#12`, `#18`)!
    let amm_wsol_vault = Address::from_str(&cfg_clone.amm.wsol_vault).unwrap();
    let amm_usdc_vault = Address::from_str(&cfg_clone.amm.usdc_vault).unwrap();
    let wsol_mint = Address::from_str(&cfg_clone.wsol.mint).unwrap();
    let usdc_mint = Address::from_str(&cfg_clone.usdc.mint).unwrap();
    let (amm_sell_vault, amm_buy_vault) = if sell_mint == wsol_mint && buy_mint == usdc_mint {
        (amm_wsol_vault, amm_usdc_vault)
    } else if sell_mint == usdc_mint && buy_mint == wsol_mint {
        (amm_usdc_vault, amm_wsol_vault)
    } else {
        return (400, json!({"error": "live AMM flash-swap pair must be wsol <-> usdc"}));
    };

    let mut rpc = match RpcChainClient::new(&cfg_clone.rpc_url) {
        Ok(r) => r,
        Err(e) => return (502, json!({"error": format!("RPC client init failed: {e}")})),
    };
    let reserve_in = match rpc.get_token_balance(&amm_sell_vault) {
        Ok(b) => b,
        Err(e) => return (502, json!({"error": format!("fetch AMM sell reserve: {e}")})),
    };
    let reserve_out = match rpc.get_token_balance(&amm_buy_vault) {
        Ok(b) => b,
        Err(e) => return (502, json!({"error": format!("fetch AMM buy reserve: {e}")})),
    };
    let sold_amount = terms.total_sell;
    let buy_delivered = match quote_token_swap_exact(reserve_in, reserve_out, sold_amount, &cfg_clone.amm) {
        Ok(q) => q,
        Err(e) => return (400, json!({"error": format!("AMM quote failed: {e}")})),
    };
    // Fail closed on slot RPC error — NEVER fall back to `terms.auction_start_slot` (`#18`)!
    let now_slot = match rpc.get_slot() {
        Ok(s) => s,
        Err(e) => return (502, json!({"error": format!("fetch current Devnet slot failed: {e}")})),
    };
    if now_slot > terms.expiry_slot {
        return (400, json!({"error": "CoReceipt order expired"}));
    }
    let min_buy_required = match terms.min_buy_for_fill(sold_amount, now_slot) {
        Ok(m) => m,
        Err(e) => return (400, json!({"error": format!("min_buy_for_fill: {e:?}")})),
    };
    if buy_delivered < min_buy_required {
        return (
            400,
            json!({
                "error": format!(
                    "AMM quote {buy_delivered} below Dutch-auction floor {min_buy_required} (reserves {reserve_in}/{reserve_out})"
                )
            }),
        );
    }

    let program_id = Address::from_str(&cfg_clone.dreggfi_program_id).unwrap();
    let verifier_id = Address::from_str(&cfg_clone.dsig_verifier_program_id).unwrap();
    let pool_id = hex_decode_fixed::<32>(&cfg_clone.pool_id_hex).unwrap();
    let tok_prog = Address::from_str(&sell_cfg.token_program).unwrap();
    let relayer_pk = relayer_copy.pubkey();
    let solver_sell_tok = derive_ata(&relayer_pk, &sell_mint, &tok_prog);
    let solver_buy_tok = derive_ata(&relayer_pk, &buy_mint, &tok_prog);

    let fk = dreggference_wire::coreceipt_flash::coreceipt_fill_key(&terms.app_tag(), &fill_secret);
    let nf = pool5_nullifier(
        &fk,
        &order_note.commitment(),
        u64::from(order_leaf_idx),
        &pool_scope,
    );
    let proceeds_note = terms.buy_proceeds_note(buy_delivered, &fill_secret, &nf);
    let buy_proceeds_cm = proceeds_note.commitment();
    let binding = coreceipt_fill_binding(
        program_id.as_array(),
        &pool_id,
        &pool_scope,
        &terms.app_tag(),
        sold_amount,
        sold_amount,
        &[0u8; 32],
        &buy_proceeds_cm,
        &[0u8; 32],
        relayer_pk.as_array(),
    );
    let fill_wit = CoReceiptFillWitness {
        depth: POOL_DEPTH,
        action_mode: CORECEIPT_ACTION_FILL,
        pool_root,
        pool_scope,
        note_in: order_note,
        leaf_idx: u64::from(order_leaf_idx),
        fill_secret,
        maker_owner_root: terms.owner_root,
        sk_spend: [0u8; 32],
        guardian_policy_root: [0u8; 32],
        path: order_path,
        out_amount: sold_amount,
        refund_salt: [0u8; 24],
        buy_mint: buy_mint.to_bytes(),
        min_buy_required,
        buy_delivered,
        receive_precommit: terms.receive_precommit,
        bus_link: None,
        binding,
    };
    let mut entropy = [0u8; 32];
    OsRng.fill_bytes(&mut entropy);
    let (_fill_stmt, fill_proved) = match prove_coreceipt_fill(&fill_wit, min_tier, &entropy) {
        Ok(v) => v,
        Err(e) => return (500, json!({"error": format!("prove_coreceipt_fill: {e:?}")})),
    };

    let fill_vk_pda_str = match &cfg_clone.coreceipt_fill_vk_pda {
        Some(s) => s.clone(),
        None => return (503, json!({"error": "coreceipt_fill_d12 VK not uploaded yet"})),
    };
    let fill_vk_pda = Address::from_str(&fill_vk_pda_str).unwrap();
    let (fill_vk_payload, _) = coreceipt_fill_d12_vk();
    let rpc_url = cfg_clone.rpc_url.clone();
    let stage_pda = match stage_and_crank_proof_devnet(
        &mut rpc,
        &rpc_url,
        &verifier_id,
        &relayer_copy,
        &fill_vk_pda,
        fill_vk_payload,
        &fill_proved.statements_root,
        min_tier.tag(),
        &fill_proved.proof_bytes,
        "coreceipt_fill_d12",
    ) {
        Ok(s) => s,
        Err(e) => return (502, json!({"error": format!("stage/crank CoReceiptFill failed: {e}")})),
    };

    // Build ONE atomic Solana v0 ALT tx:
    // [ComputeBudget(1_400_000), FLASH_BEGIN_CORECEIPT_FILL, SPL Token-Swap Swap, FLASH_SETTLE_CORECEIPT_FILL]
    let swap_prog = Address::from_str(&cfg_clone.amm.swap_program).unwrap();
    let swap_state = Address::from_str(&cfg_clone.amm.swap_state).unwrap();
    let swap_auth = Address::from_str(&cfg_clone.amm.swap_authority).unwrap();
    let amm_lp_mint = Address::from_str(&cfg_clone.amm.pool_mint).unwrap();
    let amm_fee_acct = Address::from_str(&cfg_clone.amm.fee_account).unwrap();
    let swap_ix = ix_token_swap_swap(
        &swap_prog,
        &swap_state,
        &swap_auth,
        &relayer_pk,
        &solver_sell_tok,
        &amm_sell_vault,
        &amm_buy_vault,
        &solver_buy_tok,
        &amm_lp_mint,
        &amm_fee_acct,
        &tok_prog,
        sold_amount,
        buy_delivered,
    );
    let begin_args = FlashBeginCoReceiptFillArgs {
        pool_root,
        nullifier: nf,
        terms,
        rem_sell_before: sold_amount,
        sold_amount,
        buy_delivered,
        buy_proceeds_cm,
        remainder_cm: [0u8; 32],
        bus_port_commit: [0u8; 32],
        sell_decimals: sell_cfg.decimals,
        mmr_link: None,
    };
    let settle_args = FlashSettleCoReceiptFillArgs {
        buy_delivered,
        buy_decimals: buy_cfg.decimals,
    };
    let mut ixs = vec![ix_compute_unit_limit(1_400_000)];
    let flash_ixs = match build_atomic_flash_fill_instructions(
        &program_id,
        &relayer_pk,
        &verifier_id,
        &stage_pda,
        &pool_id,
        &begin_args,
        None,
        Some((&solver_sell_tok, &tok_prog)),
        vec![swap_ix],
        &settle_args,
        Some((&solver_buy_tok, &tok_prog)),
    ) {
        Some(v) => v,
        None => return (500, json!({"error": "failed to build atomic flash fill instructions"})),
    };
    ixs.extend(flash_ixs);

    let alt_key = Address::from_str(&cfg_clone.alt_address).unwrap();
    let alt_account = match load_alt_account(&rpc, &alt_key) {
        Ok(a) => a,
        Err(e) => return (502, json!({"error": format!("load ALT: {e}")})),
    };
    let sig = match send_v0_and_confirm(&rpc_url, &ixs, &relayer_copy, &[&relayer_copy], &[alt_account]) {
        Ok(s) => s,
        Err(e) => {
            let _ = rpc.send_and_confirm(
                &[ix_zk_close_stage(&verifier_id, &relayer_pk, &stage_pda)],
                &relayer_copy,
                &[&relayer_copy],
            );
            return (502, json!({"error": format!("atomic flash-swap v0 tx failed: {e}")}));
        }
    };

    // Update mirror state with spent nullifiers, BuyProceedsNote leaf, and pool-scope-bound DRGDISC2 memo!
    let mut st = state.lock().unwrap();
    for snf in spent_nfs_from_proof {
        if st.spent_nullifiers.insert(snf) {
            st.ledger.spent_nullifiers_hex.push(hex_encode(&snf));
        }
    }
    if st.spent_nullifiers.insert(nf) {
        st.ledger.spent_nullifiers_hex.push(hex_encode(&nf));
    }
    let (proceeds_idx, _) = match st.record_leaf(buy_proceeds_cm) {
        Ok(v) => v,
        Err(e) => return (500, json!({"error": e})),
    };
    let mut memo_seed = [0u8; 32];
    OsRng.fill_bytes(&mut memo_seed);
    let memo_env = match seal_pool5_discovery_memo_scoped(
        &desc.ek_1024,
        &desc.dir_id,
        &pool_scope,
        &proceeds_note,
        u64::from(proceeds_idx),
        b"flash-swap-proceeds",
        &memo_seed,
    ) {
        Ok(v) => v,
        Err(e) => return (500, json!({"error": format!("seal DRGDISC2 memo: {e}")})),
    };
    let memo_b64 = BASE64.encode(&memo_env);
    st.ledger.drgdisc2_memos_b64.push(memo_b64.clone());
    st.record_tx(&sig, &format!("flash_swap_{sell_key}_to_{buy_key}"));
    if let Err(e) = st.save_ledger() {
        return (500, json!({"error": format!("failed to persist ledger after flash swap: {e}")}));
    }

    (
        200,
        json!({
            "settlement_route": "atomic_flash_swap",
            "tx_signature": sig,
            "explorer_url": explorer_url(&sig),
            "sold_amount": sold_amount.to_string(),
            "buy_delivered": buy_delivered.to_string(),
            "buy_proceeds_cm": hex_encode(&buy_proceeds_cm),
            "proceeds_leaf_index": proceeds_idx.to_string(),
            "drgdisc2_memo": memo_b64,
        }),
    )
}

fn parse_poi_mode(v: &Value) -> Result<PoiMode, String> {
    if let Some(s) = v.as_str() {
        return match s {
            "CleanInclusion" | "0" => Ok(PoiMode::CleanInclusion),
            "BadGapExclusion" | "1" => Ok(PoiMode::BadGapExclusion),
            "Both" | "2" => Ok(PoiMode::Both),
            other => Err(format!("invalid poi_mode '{other}'")),
        };
    }
    match v.as_u64() {
        Some(0) => Ok(PoiMode::CleanInclusion),
        Some(1) => Ok(PoiMode::BadGapExclusion),
        Some(2) => Ok(PoiMode::Both),
        _ => Err("missing/invalid poi_mode".into()),
    }
}

/// A relayed `Pool5JoinSplit` request, decoded without touching daemon state: the `joinsplit`
/// object, `memo_hash` over the ordered envelopes, `recipient`, `target_chain_scope`, the optional
/// declared `input_tree`. [`verify_joinsplit_request`]
/// checks `poi_mode` and `association_proofs` against the daemon's association roots.
struct JoinSplitRequest {
    depth: usize,
    tier: SolanaSecurityTier,
    stmt: Pool5JoinSplitPublic,
    proved: ProvedSlab,
    memo_hash: [u8; 32],
    recipient: [u8; 32],
    target_chain_scope: Option<[u8; 32]>,
    declared_input_tree: Option<LeafTree>,
}

fn getu64_field(obj: &Value, key: &str) -> Result<u64, String> {
    obj.get(key)
        .and_then(|v| v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok())))
        .ok_or_else(|| format!("missing/invalid {key}"))
}

fn parse_joinsplit_request(body: &Value) -> Result<JoinSplitRequest, (u16, Value)> {
    let bad = |e: String| (400, json!({"error": e}));
    let js = body.get("joinsplit").ok_or_else(|| bad("missing joinsplit object".into()))?;
    let depth = js.get("depth").and_then(Value::as_u64).unwrap_or(POOL_DEPTH as u64) as usize;
    let tier = parse_security_tier(js.get("security_tier").and_then(Value::as_str).unwrap_or("Standard128"))
        .map_err(bad)?;
    let get_js32 = |key: &str| -> Result<[u8; 32], (u16, Value)> {
        js.get(key)
            .and_then(Value::as_str)
            .ok_or_else(|| format!("missing joinsplit.{key}"))
            .and_then(hex_decode_fixed::<32>)
            .map_err(bad)
    };
    let vk_digest = get_js32("vk_digest")?;
    let statements_root = get_js32("statements_root")?;
    let proof_bytes = js
        .get("proof_bytes")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing joinsplit.proof_bytes".to_string())
        .and_then(|b| BASE64.decode(b).map_err(|e| e.to_string()))
        .map_err(bad)?;
    let stmt_obj = js.get("statement").ok_or_else(|| bad("missing joinsplit.statement".into()))?;
    let get32 = |key: &str| -> Result<[u8; 32], String> {
        stmt_obj
            .get(key)
            .and_then(Value::as_str)
            .ok_or_else(|| format!("missing statement.{key}"))
            .and_then(hex_decode_fixed::<32>)
    };
    let stmt = match (
        get32("pool_root"),
        get32("pool_scope"),
        get32("nf0"),
        get32("nf1"),
        get32("cm_out0"),
        get32("cm_out1"),
        get32("pub_asset"),
        getu64_field(stmt_obj, "public_withdraw_amount"),
        getu64_field(stmt_obj, "relayer_fee"),
        get32("relayer_recipient_binding"),
        get32("poi_link_commit0"),
        get32("poi_link_commit1"),
    ) {
        (Ok(pr), Ok(ps), Ok(nf0), Ok(nf1), Ok(c0), Ok(c1), Ok(pa), Ok(pwa), Ok(rf), Ok(rrb), Ok(p0), Ok(p1)) => {
            Pool5JoinSplitPublic {
                pool_root: pr,
                pool_scope: ps,
                nf0,
                nf1,
                cm_out0: c0,
                cm_out1: c1,
                pub_asset: pa,
                public_withdraw_amount: pwa,
                relayer_fee: rf,
                relayer_recipient_binding: rrb,
                poi_link_commit0: p0,
                poi_link_commit1: p1,
            }
        }
        _ => return Err(bad("malformed joinsplit.statement fields".into())),
    };
    let proved = ProvedSlab {
        vk_digest,
        statements_root,
        batch_count: js.get("batch_count").and_then(Value::as_u64).unwrap_or(1) as u16,
        security_tier: tier.tag(),
        proof_bytes,
    };

    let memo_hash = body
        .get("memo_hash")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing memo_hash".to_string())
        .and_then(hex_decode_fixed::<32>)
        .map_err(bad)?;
    if body.get("drgdisc2_memos").is_some() || body.get("expected_leaf_index").is_some() {
        return Err(bad("JoinSplit cannot include drgdisc2_memos or expected_leaf_index".into()));
    }
    let recipient = match body.get("recipient").and_then(Value::as_str) {
        Some(r) => decode_bytes32(r).map_err(bad)?,
        None => [0u8; 32],
    };
    let target_chain_scope = match body.get("target_chain_scope").and_then(Value::as_str) {
        Some(s) => Some(hex_decode_fixed::<32>(s).map_err(|e| bad(format!("invalid target_chain_scope: {e}")))?),
        None => None,
    };
    let declared_input_tree = match body.get("input_tree").and_then(Value::as_str) {
        Some(raw) => Some(
            LeafTree::parse(raw)
                .ok_or_else(|| bad("input_tree must be pool5_l1 or layerless_spine".into()))?,
        ),
        None => None,
    };
    Ok(JoinSplitRequest {
        depth,
        tier,
        stmt,
        proved,
        memo_hash,
        recipient,
        target_chain_scope,
        declared_input_tree,
    })
}

/// Ordinary payments always carry a pair bound to the output tree and slots.
/// The separate escrow lock route has no payment discovery envelopes.
fn parse_relay_request(
    body: &Value,
    settlement: JoinSplitSettlement,
) -> Result<(JoinSplitRequest, Box<DiscoveryPair>), (u16, Value)> {
    let req = parse_joinsplit_request(body)?;
    let tree = settlement.output_tree();
    if body.get("output_tree").and_then(Value::as_str) != Some(tree.as_str()) {
        return Err((400, json!({"error": "output_tree must match settlement_mode"})));
    }
    let pair = Box::new(DiscoveryPair {
        tx_signature: String::new(),
        memo_hash: hex_encode(&req.memo_hash),
        memos: serde_json::from_value(body["drgdisc3_memos"].clone())
            .map_err(|_| (400, json!({"error": "drgdisc3_memos must contain exactly two base64 frames"})))?,
    });
    pair.validate(tree).map_err(|e| (400, json!({"error": e})))?;
    Ok((req, pair))
}

/// Check a relayed JoinSplit against daemon policy and state before any gas is spent: pinned
/// depth and tier, discovery placement policy, pool scope, the
/// origin tree of both inputs, nullifier freshness on every layer, the relayer binding, the host
/// proof, and mandatory `Qrom128` Proof-of-Innocence for both inputs against that tree's current
/// association roots. Returns the input tree.
fn verify_joinsplit_request(
    st: &DaemonState,
    req: &JoinSplitRequest,
    body: &Value,
    settlement: JoinSplitSettlement,
) -> Result<LeafTree, (u16, Value)> {
    let stmt = &req.stmt;
    let output_tree = settlement.output_tree();
    if req.depth != st.cfg.pool_depth {
        return Err((
            400,
            json!({"error": format!("joinsplit depth {} != pool_depth {}", req.depth, st.cfg.pool_depth)}),
        ));
    }
    // Enforce pinned daemon security tier (`#10`: caller cannot downgrade Standard128 -> Everyday80)!
    if req.tier.tag() < st.min_tier.tag() {
        return Err((
            400,
            json!({"error": format!("joinsplit security_tier {:?} below daemon minimum {:?}", req.tier, st.min_tier)}),
        ));
    }
    let out_leaf_count = u64::from(st.leaf_count_of(output_tree));
    let capacity = 1u64 << (2 * st.cfg.pool_depth.min(st.cfg.poi_depth));
    if out_leaf_count + 2 > capacity {
        return Err((409, json!({"error": "insufficient output or association tree capacity"})));
    }
    let pool_scope = hex_decode_fixed::<32>(&st.cfg.pool_scope_hex).unwrap();
    if stmt.pool_scope != pool_scope {
        return Err((400, json!({"error": "joinsplit pool_scope mismatch"})));
    }
    let input_tree = st
        .joinsplit_input_tree(&stmt.pool_root, settlement, req.declared_input_tree)
        .map_err(|e| (400, json!({"error": e})))?;
    st.check_inputs_unspent(
        [stmt.nf0, stmt.nf1],
        input_tree,
        settlement == JoinSplitSettlement::DirectL1,
    )?;

    let relayer_terms = Pool5JoinSplitRelayerTerms {
        recipient: req.recipient,
        relayer: st.relayer.pubkey().to_bytes(),
        relayer_fee: stmt.relayer_fee,
        public_withdraw_amount: stmt.public_withdraw_amount,
        target_chain_scope: req.target_chain_scope.unwrap_or(pool_scope),
        memo_hash: req.memo_hash,
    };
    if relayer_terms.binding() != stmt.relayer_recipient_binding {
        return Err((400, json!({"error": "relayer_recipient_binding mismatch"})));
    }
    if let Err(e) = verify_pool5_joinsplit(req.depth, stmt, &relayer_terms, st.min_tier, &req.proved) {
        return Err((400, json!({"error": format!("Pool5JoinSplit host verification failed: {e:?}")})));
    }

    // Require MANDATORY Zero-Wait Qrom128 Association-Set Proof-of-Innocence proofs (exact count 2,
    // explicit `poi_mode == Both`, exact current clean_assoc_root & bad_gap_root, `#8`)!
    let req_mode = match body.get("poi_mode").map(parse_poi_mode) {
        Some(Ok(PoiMode::Both)) => PoiMode::Both,
        Some(Ok(other)) => {
            return Err((
                400,
                json!({"error": format!("poi_mode {other:?} rejected; daemon policy requires Both (CleanInclusion + BadGapExclusion)")}),
            ));
        }
        _ => return Err((400, json!({"error": "missing or invalid required poi_mode (expected Both)"}))),
    };
    let arr = match body.get("association_proofs").and_then(Value::as_array) {
        Some(a) if a.len() == 2 => a,
        _ => {
            return Err((
                400,
                json!({"error": "association_proofs is mandatory and must contain exactly 2 proofs (one per JoinSplit input)"}),
            ));
        }
    };
    let expected_links = [stmt.poi_link_commit0, stmt.poi_link_commit1];
    let (expected_clean_root, expected_bad_root) = st.association_roots_of(input_tree);
    for (idx, item) in arr.iter().enumerate() {
        let p_depth = item
            .get("depth")
            .and_then(Value::as_u64)
            .unwrap_or(st.cfg.poi_depth as u64) as usize;
        if p_depth != st.cfg.poi_depth {
            return Err((400, json!({"error": format!("PoI #{idx} depth {p_depth} != poi_depth {}", st.cfg.poi_depth)})));
        }
        let profile_str = item.get("profile").and_then(Value::as_str).unwrap_or("");
        if profile_str != "Qrom128" {
            return Err((400, json!({"error": "PoI profile must be Qrom128"})));
        }
        let ps = match item.get("statement") {
            Some(v) => v,
            None => return Err((400, json!({"error": "missing association_proof statement"}))),
        };
        let field32 = |key: &str| ps.get(key).and_then(Value::as_str).and_then(|s| hex_decode_fixed::<32>(s).ok());
        let p_scope = match field32("pool_scope") {
            Some(v) if v == pool_scope => v,
            _ => return Err((400, json!({"error": format!("PoI #{idx} pool_scope mismatch")}))),
        };
        let p_schema = getu64_field(ps, "bus_schema").unwrap_or(0);
        if p_schema != POOL5_POI_BUS_SCHEMA_V1 {
            return Err((400, json!({"error": format!("PoI #{idx} bus_schema mismatch")})));
        }
        let p_link = match field32("poi_link_commit") {
            Some(v) if v == expected_links[idx] => v,
            _ => {
                return Err((
                    400,
                    json!({"error": format!("PoI #{idx} bus link commit does not match JoinSplit input {idx}")}),
                ));
            }
        };
        let p_clean = match field32("clean_assoc_root") {
            Some(v) if v == expected_clean_root => v,
            _ => return Err((400, json!({"error": format!("PoI #{idx} clean_assoc_root mismatch")}))),
        };
        let p_bad = match field32("bad_gap_root") {
            Some(v) if v == expected_bad_root => v,
            _ => return Err((400, json!({"error": format!("PoI #{idx} bad_gap_root mismatch")}))),
        };
        let p_mode = match ps.get("mode").and_then(|v| parse_poi_mode(v).ok()) {
            Some(m) if m == req_mode => m,
            _ => return Err((400, json!({"error": format!("PoI #{idx} mode mismatch (expected Both)")}))),
        };
        let p_bytes = item
            .get("proof_bytes")
            .and_then(Value::as_str)
            .ok_or("missing PoI proof_bytes".to_string())
            .and_then(|b| BASE64.decode(b).map_err(|e| e.to_string()))
            .map_err(|e| (400, json!({"error": e})))?;
        let mv_proof = match MicroVoleithProof::from_bytes(&p_bytes) {
            Some(p) => p,
            None => return Err((400, json!({"error": format!("PoI #{idx} malformed MicroVoleithProof")}))),
        };
        let poi_stmt = Pool5PoiPublic {
            pool_scope: p_scope,
            bus_schema: p_schema,
            poi_link_commit: p_link,
            clean_assoc_root: p_clean,
            bad_gap_root: p_bad,
            mode: p_mode,
        };
        if let Err(e) = verify_poi_micro_voleith(p_depth, &poi_stmt, MicroVoleithProfile::Qrom128, &mv_proof) {
            return Err((400, json!({"error": format!("PoI #{idx} verification failed: {e:?}")})));
        }
    }
    Ok(input_tree)
}

/// The two `SpineObject` lanes of a Layerless Spine JoinSplit. Lane 0 commits `nf0` and moves the
/// agent state to `post_state`; lane 1 commits `nf1` and moves it on to a `DRGPOOL5/SPINE-JS-NF1/v1`
/// companion digest binding both nullifiers to `post_state`. Both inputs' nullifiers enter the
/// vault's nullifier tree, so `SpineNftTree` and `ZkSpineVault` refuse either one a second time.
fn spine_joinsplit_objects(vk_digest: [u8; 32], nf0: [u8; 32], nf1: [u8; 32], post_state: [u8; 32]) -> [SpineObject; 2] {
    let companion = keccak256_parts(&[b"DRGPOOL5/SPINE-JS-NF1/v1", &post_state, &nf0, &nf1]);
    [
        SpineObject { vk_digest, nullifier: nf0, post_agent_state: post_state, payout: None },
        SpineObject { vk_digest, nullifier: nf1, post_agent_state: companion, payout: None },
    ]
}

/// Assert one block of `objects` onto the devnet `ZkSpineVault` (`ASSERT_SPINE_TIP`), finalizing a
/// pending tip first. Only once the transaction confirms are the nullifier-tree and outbox mirrors,
/// the inserted nullifiers (`ledger.spine_nft_nullifiers_hex`) and the tip height updated. Returns
/// the transaction signature.
fn assert_spine_block(st: &mut DaemonState, objects: &[SpineObject], what: &str) -> Result<String, (u16, Value)> {
    let program_id = Address::from_str(&st.cfg.dreggfi_program_id).unwrap();
    let spine_vault_addr = Address::from_str(&st.cfg.spine_vault_pda).unwrap();
    let relayer_pk = st.relayer.pubkey();
    let relayer_copy = st.relayer.insecure_clone();
    let load_vault = |st: &DaemonState| -> Result<ZkSpineVault, (u16, Value)> {
        let raw = match st.rpc.get_account_data(&spine_vault_addr) {
            Ok(Some(d)) => d,
            Ok(None) => return Err((502, json!({"error": "ZkSpineVault PDA missing on Devnet"}))),
            Err(e) => return Err((502, json!({"error": format!("fetch ZkSpineVault: {e}")}))),
        };
        ZkSpineVault::unpack(&raw).ok_or_else(|| (502, json!({"error": "failed to unpack ZkSpineVault"})))
    };
    let mut vault_state = load_vault(st)?;
    if vault_state.pending_tip_seq != 0 {
        let (pending_tip_addr, _) = spine_tip_pda(&program_id, &spine_vault_addr, vault_state.pending_tip_seq);
        let fin_ix = ix_finalize_spine_tip(&program_id, &spine_vault_addr, &pending_tip_addr, &relayer_pk);
        if let Err(e) = st.rpc.send_and_confirm(&[fin_ix], &relayer_copy, &[&relayer_copy]) {
            return Err((
                409,
                json!({"error": format!("prior spine tip {} still within challenge window: {e}", vault_state.pending_tip_seq)}),
            ));
        }
        vault_state = load_vault(st)?;
    }
    let mut nft_clone = st.spine_nft.clone();
    let mut outbox_clone = st.spine_outbox.clone();
    let block = SpineBlock::build(
        spine_vault_addr.as_array(),
        &vault_state,
        objects,
        &[0u8; 32],
        &mut nft_clone,
        &mut outbox_clone,
    )
    .ok_or_else(|| (500, json!({"error": format!("failed to build Layerless SpineBlock for {what}")})))?;
    let assert_ix = ix_assert_spine_tip(
        &program_id,
        &relayer_pk,
        &spine_vault_addr,
        vault_state.next_tip_seq,
        &block.fields,
    );
    match st.rpc.send_and_confirm(&[assert_ix], &relayer_copy, &[&relayer_copy]) {
        Ok(r) => {
            st.spine_nft = nft_clone;
            st.spine_outbox = outbox_clone;
            let inserted: Vec<[u8; 32]> = objects
                .iter()
                .map(|o| o.nullifier)
                .filter(|nf| *nf != [0u8; 32])
                .collect();
            st.record_spine_nft_insertions(&inserted);
            st.ledger.spine_tip_height = vault_state.next_tip_seq + 1;
            Ok(r.signature)
        }
        Err(e) => Err((502, json!({"error": format!("ASSERT_SPINE_TIP for {what} on Devnet failed: {e}")}))),
    }
}

/// Check the top-level program's sol_log_data event in the already confirmed
/// receipt. Missing logs allow a Pool5State check. A conflicting event must
/// fail even when the requested pair appears elsewhere in root history.
fn confirmed_joinsplit_event(
    logs: &[String],
    program: &Address,
    first: u32,
    stmt: &Pool5JoinSplitPublic,
    memo_hash: &[u8; 32],
) -> Result<bool, String> {
    use dreggference_wire::pool5_joinsplit::POOL5_JS_DISCOVERY_EVENT_TAG;
    let program = program.to_string();
    let tag = BASE64.encode(POOL5_JS_DISCOVERY_EVENT_TAG);
    let mut stack = Vec::new();
    let mut found = false;
    for line in logs {
        if let Some(data) = line.strip_prefix("Program data: ") {
            if stack.as_slice() != [program.as_str()] {
                continue;
            }
            let mut parts = data.split_ascii_whitespace();
            if parts.next() != Some(tag.as_str()) {
                continue;
            }
            let fields: [&[u8]; 8] = [
                memo_hash, &stmt.cm_out0, &stmt.cm_out1, &first.to_le_bytes(),
                &stmt.nf0, &stmt.nf1, &stmt.poi_link_commit0, &stmt.poi_link_commit1,
            ];
            if found || parts.ne(fields.iter().map(|bytes| BASE64.encode(bytes))) {
                return Err("confirmed JoinSplit discovery event differs from mirrored append".into());
            }
            found = true;
        } else if let Some(rest) = line.strip_prefix("Program ") {
            if let Some((id, action)) = rest.split_once(' ') {
                if action.starts_with("invoke [") {
                    stack.push(id);
                } else if action == "success" && stack.last() == Some(&id) {
                    stack.pop();
                }
            }
        }
    }
    Ok(found)
}

/// The daemon lock serializes local writes, but other clients can insert on L1.
/// Confirm that the two outputs actually occupied the mirrored indices. A later
/// on-chain append is fine while the resulting root remains in history.
fn check_l1_pair_placement<D: AsRef<[u8]>>(
    tree: &SparsePool5Tree,
    stmt: &Pool5JoinSplitPublic,
    confirmed: &Pool5State<D>,
) -> Result<(), String> {
    let mut candidate = tree.clone();
    candidate.insert(stmt.cm_out0).ok_or("L1 output tree full")?;
    candidate.insert(stmt.cm_out1).ok_or("L1 output tree full")?;
    if confirmed.next_leaf_index() < candidate.len() || !confirmed.is_known_root(&candidate.root()) {
        return Err("JoinSplit append missing at mirrored positions".into());
    }
    Ok(())
}

fn handle_relay_joinsplit(state: &Arc<Mutex<DaemonState>>, body: &Value) -> (u16, Value) {
    let settlement = match JoinSplitSettlement::parse(
        body.get("settlement_mode")
            .and_then(Value::as_str)
            .unwrap_or("layerless_spine"),
    ) {
        Some(s) => s,
        None => return (400, json!({"error": "settlement_mode must be layerless_spine or direct_l1"})),
    };
    let (req, pair) = match parse_relay_request(body, settlement) {
        Ok(parsed) => parsed,
        Err(e) => return e,
    };
    let output_tree = settlement.output_tree();

    let mut st = state.lock().unwrap();
    let input_tree = match verify_joinsplit_request(&st, &req, body, settlement) {
        Ok(t) => t,
        Err(e) => return e,
    };
    let poi_verified = true;
    let JoinSplitRequest { tier, stmt, proved, memo_hash, recipient, .. } = req;

    // Settle on LIVE Solana Devnet!
    let program_id = Address::from_str(&st.cfg.dreggfi_program_id).unwrap();
    let verifier_id = Address::from_str(&st.cfg.dsig_verifier_program_id).unwrap();
    let pool_id = hex_decode_fixed::<32>(&st.cfg.pool_id_hex).unwrap();
    let relayer_pk = st.relayer.pubkey();
    let relayer_copy = st.relayer.insecure_clone();

    let mut confirmed_logs = Vec::new();
    let tx_sig = if settlement == JoinSplitSettlement::LayerlessSpine {
        let post_agent = keccak256_parts(&[
            b"DRGPOOL5/SPINE-JS/v1",
            &stmt.cm_out0,
            &stmt.cm_out1,
            &memo_hash,
        ]);
        let objects = spine_joinsplit_objects(proved.vk_digest, stmt.nf0, stmt.nf1, post_agent);
        match assert_spine_block(&mut st, &objects, "joinsplit") {
            Ok(sig) => sig,
            Err(e) => return e,
        }
    } else {
        // Direct L1: stage & crank on dsig_solana_sbf -> EXECUTE_POOL5_JOINSPLIT (opcode 103)!
        let js_vk_pda_str = match &st.cfg.joinsplit_vk_pda {
            Some(s) => s.clone(),
            None => return (503, json!({"error": "pool5_joinsplit_d12 VK not uploaded yet"})),
        };
        let js_vk_pda = Address::from_str(&js_vk_pda_str).unwrap();
        let (js_vk_payload, _) = pool5_joinsplit_vk(POOL_DEPTH).unwrap();
        let rpc_url = st.cfg.rpc_url.clone();
        let stage_pda = match stage_and_crank_proof_devnet(
            &mut st.rpc,
            &rpc_url,
            &verifier_id,
            &relayer_copy,
            &js_vk_pda,
            js_vk_payload,
            &proved.statements_root,
            tier.tag(),
            &proved.proof_bytes,
            "pool5_joinsplit_d12",
        ) {
            Ok(s) => s,
            Err(e) => return (502, json!({"error": format!("stage/crank JoinSplit failed: {e}")})),
        };
        let outflow = stmt.public_withdraw_amount.saturating_add(stmt.relayer_fee);
        let (decimals, spl_info) = if outflow > 0 && stmt.pub_asset != [0u8; 32] {
            let asset = if stmt.pub_asset == Address::from_str(&st.cfg.wsol.mint).unwrap().to_bytes() {
                st.cfg.wsol.clone()
            } else if stmt.pub_asset == Address::from_str(&st.cfg.usdc.mint).unwrap().to_bytes() {
                st.cfg.usdc.clone()
            } else {
                st.cfg.dregg.clone()
            };
            let mint = Address::from_str(&asset.mint).unwrap();
            let tp = Address::from_str(&asset.token_program).unwrap();
            let recip_addr = Address::new_from_array(recipient);
            let r_tok = derive_ata(&recip_addr, &mint, &tp);
            let rel_tok = derive_ata(&relayer_pk, &mint, &tp);
            (asset.decimals, Some((r_tok, rel_tok, tp)))
        } else {
            (0, None)
        };
        let args = ExecutePool5JoinSplitArgs::from_public(&stmt, memo_hash, decimals);
        let recip_addr = if recipient == [0u8; 32] {
            relayer_pk
        } else {
            Address::new_from_array(recipient)
        };
        let js_ix = ix_execute_pool5_joinsplit(
            &program_id,
            &relayer_pk,
            &verifier_id,
            &stage_pda,
            &pool_id,
            &recip_addr,
            &args,
            spl_info.as_ref().map(|(rt, relt, tp)| JoinSplitSplAccounts {
                recipient_tok: rt,
                relayer_tok: relt,
                token_program: tp,
            }),
        );
        match st.rpc.send_and_confirm(
            &[ix_compute_unit_limit(400_000), js_ix],
            &relayer_copy,
            &[&relayer_copy],
        ) {
            Ok(r) => {
                confirmed_logs = r.logs;
                r.signature
            }
            Err(e) => return (502, json!({"error": format!("EXECUTE_POOL5_JOINSPLIT failed: {e}")})),
        }
    };

    if settlement == JoinSplitSettlement::DirectL1 {
        let (pool_addr, _) = pool5_pda(&program_id, &pool_id);
        let checked = (|| -> Result<(), String> {
            if confirmed_joinsplit_event(&confirmed_logs, &program_id, st.tree.len(), &stmt, &memo_hash)? {
                return Ok(());
            }
            let raw = st.rpc.get_account_data(&pool_addr)
                .map_err(|e| format!("read confirmed DRGPOOL5: {e}"))?
                .ok_or("confirmed DRGPOOL5 missing")?;
            let pool = Pool5State::load(raw.as_slice()).ok_or("invalid DRGPOOL5 state")?;
            check_l1_pair_placement(&st.tree, &stmt, &pool)
        })();
        if let Err(e) = checked {
            return (502, json!({
                "error": format!("transaction confirmed, cannot publish discovery until mirror is reconciled: {e}"),
                "tx_signature": tx_sig,
            }));
        }
    }

    // Commit nullifiers, output commitments, and discovery memos atomically and check persistence (`#11`)!
    let (out0_idx, out1_idx, output_root) =
        match st.commit_joinsplit_outputs(settlement, input_tree, &stmt, pair, &tx_sig) {
            Ok(v) => v,
            Err(e) => {
                return (500, json!({"error": format!("post-settlement mirror commit/persist failed: {e}")}));
            }
        };

    (
        200,
        json!({
            "tx_signature": tx_sig,
            "explorer_url": explorer_url(&tx_sig),
            "poi_verified": poi_verified,
            "settlement_mode": settlement.as_str(),
            "output_tree": output_tree.as_str(),
            "out0_leaf_index": out0_idx.to_string(),
            "out1_leaf_index": out1_idx.to_string(),
            "output_tree_root": hex_encode(&output_root),
        }),
    )
}

/// `POST /v1/payword/open`: register a funded PayWord channel anchored to an existing deposited
/// pool leaf (`funding_leaf_index`, `funding_note_cm`) and persist across daemon restarts (`#13`).
fn handle_payword_open(state: &Arc<Mutex<DaemonState>>, body: &Value) -> (u16, Value) {
    let parse32 = |key: &str| -> Result<[u8; 32], String> {
        body.get(key)
            .and_then(Value::as_str)
            .ok_or_else(|| format!("missing {key}"))
            .and_then(hex_decode_fixed::<32>)
    };
    let (tab_id, allowance_id, pay_root, chain_id, owner_root, funding_note_cm) = match (
        parse32("tab_id"),
        parse32("allowance_id"),
        parse32("pay_root"),
        parse32("chain_id"),
        parse32("ownerRoot5"),
        parse32("funding_note_cm"),
    ) {
        (Ok(a), Ok(b), Ok(c), Ok(d), Ok(e), Ok(f)) => (a, b, c, d, e, f),
        _ => return (400, json!({"error": "missing or invalid required PayWord channel anchor fields"})),
    };
    let funding_leaf_index = match body
        .get("funding_leaf_index")
        .and_then(|v| v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok())))
        .and_then(|v| u32::try_from(v).ok())
    {
        Some(v) => v,
        None => return (400, json!({"error": "missing/invalid funding_leaf_index"})),
    };
    let max_ticks = match body.get("max_ticks").and_then(Value::as_u64) {
        Some(v) if v >= 1 && v <= u64::from(u32::MAX) => v as u32,
        _ => return (400, json!({"error": "invalid max_ticks"})),
    };
    let unit_price = match body
        .get("unit_price")
        .and_then(|v| v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok())))
    {
        Some(v) if v > 0 => v,
        _ => return (400, json!({"error": "invalid unit_price"})),
    };
    if u64::from(max_ticks).checked_mul(unit_price).is_none() {
        return (400, json!({"error": "max_ticks * unit_price overflows u64"}));
    }

    let mut st = state.lock().unwrap();
    if st.leaf_commitment_at(funding_leaf_index) != Some(funding_note_cm) {
        return (
            400,
            json!({"error": "PayWord channel funding_note_cm does not match deposited pool leaf"}),
        );
    }
    let key = (tab_id, allowance_id);
    // Keep legacy consumed IDs reserved even when their checkpoint is unavailable.
    let tab_hex = hex_encode(&tab_id);
    let allow_hex = hex_encode(&allowance_id);
    if st.payword_tabs.contains_key(&key) || st.ledger.payword_channels.iter()
        .any(|c| c.tab_id_hex == tab_hex && c.allowance_id_hex == allow_hex)
    {
        return (409, json!({"error": "PayWord channel already registered"}));
    }
    let verifier = match TabTickVerifier::new(
        tab_id,
        allowance_id,
        chain_id,
        pay_root,
        max_ticks,
        unit_price,
        64,
    ) {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": format!("invalid PayWord tab config: {e:?}")})),
    };
    st.payword_tabs.insert(
        key,
        PaywordTabState {
            pay_root,
            chain_id,
            owner_root,
            funding_leaf_index,
            funding_note_cm,
            max_ticks,
            unit_price,
            verifier,
        },
    );
    st.ledger.payword_channels.push(PersistedPaywordChannel {
        tab_id_hex: hex_encode(&tab_id),
        allowance_id_hex: hex_encode(&allowance_id),
        pay_root_hex: hex_encode(&pay_root),
        chain_id_hex: hex_encode(&chain_id),
        owner_root_hex: hex_encode(&owner_root),
        funding_leaf_index,
        funding_note_cm_hex: hex_encode(&funding_note_cm),
        max_ticks,
        unit_price,
        last_consumed_tick: 0,
        last_consumed_preimage_hex: None,
    });
    if let Err(e) = st.save_ledger() {
        st.ledger.payword_channels.pop();
        st.payword_tabs.remove(&key);
        return (500, json!({"error": format!("persist PayWord channel failed: {e}")}));
    }
    (
        200,
        json!({
            "opened": true,
            "tab_id": hex_encode(&tab_id),
            "allowance_id": hex_encode(&allowance_id),
            "funding_leaf_index": funding_leaf_index.to_string(),
            "model": TOY_AI_MODEL_NAME,
        }),
    )
}

fn handle_payword_inference(state: &Arc<Mutex<DaemonState>>, body: &Value) -> (u16, Value) {
    let frame_b64 = match body.get("tick_frame").and_then(Value::as_str) {
        Some(v) => v,
        None => return (400, json!({"error": "missing tick_frame"})),
    };
    let frame_bytes = match BASE64.decode(frame_b64) {
        Ok(b) => b,
        Err(e) => return (400, json!({"error": format!("invalid tick_frame base64: {e}")})),
    };
    let frame = match TabTickFrame::from_wire_bytes(&frame_bytes) {
        Ok(f) => f,
        Err(e) => return (400, json!({"error": format!("malformed 108-byte DTIK0001 frame: {e:?}")})),
    };
    let tab_id = match body
        .get("tab_id")
        .and_then(Value::as_str)
        .ok_or("missing tab_id".to_string())
        .and_then(hex_decode_fixed::<32>)
    {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": e})),
    };
    let allowance_id = match body
        .get("allowance_id")
        .and_then(Value::as_str)
        .ok_or("missing allowance_id".to_string())
        .and_then(hex_decode_fixed::<32>)
    {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": e})),
    };
    let pay_root = match body
        .get("pay_root")
        .and_then(Value::as_str)
        .ok_or("missing pay_root".to_string())
        .and_then(hex_decode_fixed::<32>)
    {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": e})),
    };
    let chain_id = match body
        .get("chain_id")
        .and_then(Value::as_str)
        .ok_or("missing chain_id".to_string())
        .and_then(hex_decode_fixed::<32>)
    {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": e})),
    };
    let owner_root = match body
        .get("ownerRoot5")
        .and_then(Value::as_str)
        .ok_or("missing ownerRoot5".to_string())
        .and_then(hex_decode_fixed::<32>)
    {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": e})),
    };
    let max_ticks = match body.get("max_ticks").and_then(Value::as_u64) {
        Some(v) if v >= 1 && v <= u64::from(u32::MAX) => v as u32,
        _ => return (400, json!({"error": "invalid max_ticks"})),
    };
    let unit_price = match body
        .get("unit_price")
        .and_then(|v| v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok())))
    {
        Some(v) if v > 0 => v,
        _ => return (400, json!({"error": "invalid unit_price"})),
    };
    if frame.tab_id != tab_id || frame.allowance_id != allowance_id {
        return (400, json!({"error": "tick_frame tab_id/allowance_id does not match request"}));
    }
    if let Some(req_tick) = body.get("tick").and_then(Value::as_u64) {
        if u64::from(frame.tick) != req_tick {
            return (400, json!({"error": "tick_frame tick number does not match request tick"}));
        }
    }
    let model_name = body
        .get("model")
        .and_then(Value::as_str)
        .unwrap_or(TOY_AI_MODEL_NAME);
    if model_name != TOY_AI_MODEL_NAME {
        return (
            400,
            json!({"error": format!("unsupported model '{model_name}'; only '{TOY_AI_MODEL_NAME}' is served on Devnet")}),
        );
    }
    let prompt = body.get("prompt").and_then(Value::as_str).unwrap_or("");

    let mut st = state.lock().unwrap();
    let key = (tab_id, allowance_id);
    let Some(tab) = st.payword_tabs.get(&key) else {
        return (
            404,
            json!({"error": "unknown PayWord channel; open an anchored channel via POST /v1/payword/open first"}),
        );
    };
    if tab.pay_root != pay_root
        || tab.chain_id != chain_id
        || tab.owner_root != owner_root
        || tab.max_ticks != max_ticks
        || tab.unit_price != unit_price
    {
        return (400, json!({"error": "PayWord channel parameters or ownerRoot5 do not match funded anchor"}));
    }
    let mut next = tab.verifier;
    let verified_tick = match next.verify_tick(&frame) {
        Ok(_) => next.highest_tick(),
        Err(e) => {
            return (
                400,
                json!({"error": format!("PayWord tick verification rejected (replay or invalid hash chain): {e:?}")}),
            );
        }
    };
    let accrued_payout = match u64::from(verified_tick).checked_mul(unit_price) {
        Some(v) => v,
        None => return (400, json!({"error": "PayWord accrued payout overflow"})),
    };
    let funding_leaf_index = tab.funding_leaf_index;
    let funding_note_cm = tab.funding_note_cm;
    let tab_hex = hex_encode(&tab_id);
    let allow_hex = hex_encode(&allowance_id);
    let (token_output, mut receipt, receipt_verified) =
        match st
            .stapled_model
            .infer_stapled(model_name, prompt, verified_tick, &tab_id, &frame_bytes)
        {
            Ok(v) => v,
            Err(e) => return (500, json!({"error": format!("stapled inference failed: {e}")})),
        };
    let Some(index) = st.ledger.payword_channels.iter()
        .position(|c| c.tab_id_hex == tab_hex && c.allowance_id_hex == allow_hex)
    else {
        return (500, json!({"error": "missing PayWord checkpoint"}));
    };
    let persisted = &mut st.ledger.payword_channels[index];
    let previous = persisted.clone();
    persisted.last_consumed_tick = verified_tick;
    persisted.last_consumed_preimage_hex = Some(hex_encode(&next.highest_preimage()));
    if let Err(e) = st.save_ledger() {
        st.ledger.payword_channels[index] = previous;
        return (500, json!({"error": format!("persist consumed PayWord tick failed: {e}")}));
    }
    st.payword_tabs.get_mut(&(tab_id, allowance_id)).unwrap().verifier = next;
    if let Some(obj) = receipt.as_object_mut() {
        obj.insert("accrued_payout".into(), json!(accrued_payout.to_string()));
        obj.insert("tab_id".into(), json!(tab_hex));
        obj.insert("funding_leaf_index".into(), json!(funding_leaf_index.to_string()));
        obj.insert("funding_note_cm".into(), json!(hex_encode(&funding_note_cm)));
    }
    (
        200,
        json!({
            "token_output": token_output,
            "receipt_verified": receipt_verified,
            "verified": receipt_verified,
            "tick": verified_tick,
            "accrued_payout": accrued_payout.to_string(),
            "receipt": receipt,
        }),
    )
}

/// Authenticated admin sanctions route (`POST /v1/admin/sanction`): inserts `deposit_leaf_idx`
/// into `BadDepositGapTree` and persists to `ledger.json` across restarts.
fn handle_admin_sanction(
    state: &Arc<Mutex<DaemonState>>,
    auth_header: Option<&str>,
    body: &Value,
) -> (u16, Value) {
    let deposit_leaf_idx = match body
        .get("deposit_leaf_idx")
        .and_then(|v| v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok())))
    {
        Some(v) => v,
        None => return (400, json!({"error": "missing/invalid deposit_leaf_idx"})),
    };
    let mut st = state.lock().unwrap();
    let expected = format!("Bearer {}", st.admin_token);
    if auth_header != Some(expected.as_str()) {
        return (403, json!({"error": "unauthorized: valid admin bearer token required"}));
    }
    if let Err(e) = st.bad_gap.sanction_deposit(deposit_leaf_idx) {
        return (400, json!({"error": format!("sanction_deposit failed: {e:?}")}));
    }
    if !st.ledger.sanctioned_leaves.contains(&deposit_leaf_idx) {
        st.ledger.sanctioned_leaves.push(deposit_leaf_idx);
    }
    if let Err(e) = st.save_ledger() {
        return (500, json!({"error": format!("failed to persist sanction: {e}")}));
    }
    (
        200,
        json!({
            "sanctioned": true,
            "deposit_leaf_idx": deposit_leaf_idx.to_string(),
            "bad_gap_root": hex_encode(&st.bad_gap.root()),
            "sanctioned_count": st.ledger.sanctioned_leaves.len(),
        }),
    )
}

/// `POST /v1/fiat/escrow`: lock a funded `pqtlsn` Web2/Fiat -> Shielded CoReceipt escrow (`#32`).
///
/// The escrow note `terms.initial_note(fill_secret, escrow_salt)` must be `cm_out0` of the
/// `funding_joinsplit`, a `Pool5JoinSplit` (zero memo hash, no discovery pair, with
/// mandatory `Qrom128` PoI) that spends real notes from the `DRGPOOL5` or spine tree with no public
/// outflow. The escrow is therefore backed by value removed from those notes; settlement later
/// spends the escrow note's nullifier. The lock settles inside the daemon: both outputs go to the
/// spine tree, and the funding nullifiers of `DRGPOOL5` notes are recorded as cross-layer spends.
///
/// Endorsements are checked against the daemon's pinned `PqTlsnCommittee` only; a request naming
/// its own committee (`committee_seats` / `committee_threshold`) is refused.
fn handle_fiat_escrow(state: &Arc<Mutex<DaemonState>>, body: &Value) -> (u16, Value) {
    if body.get("committee_seats").is_some() || body.get("committee_threshold").is_some() {
        return (
            400,
            json!({"error": "caller-supplied pqtlsn committee refused: endorsements are checked against the daemon's pinned PqTlsnCommittee (GET /v1/status pqtlsn_committee)"}),
        );
    }
    let asset_key = body.get("asset").and_then(Value::as_str).unwrap_or("usdc");
    let terms_raw = match body
        .get("terms_bytes")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing terms_bytes".to_string())
        .and_then(|b| BASE64.decode(b).map_err(|e| e.to_string()))
    {
        Ok(b) => b,
        Err(e) => return (400, json!({"error": e})),
    };
    let terms = match ShieldedCoReceiptTerms::decode(&terms_raw) {
        Some(t) => t,
        None => return (400, json!({"error": "malformed 280-byte ShieldedCoReceiptTerms"})),
    };
    let fill_secret = match body
        .get("fill_secret")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing fill_secret".to_string())
        .and_then(hex_decode_fixed::<32>)
    {
        Ok(v) => Zeroizing::new(v),
        Err(e) => return (400, json!({"error": e})),
    };
    let escrow_salt = match body
        .get("escrow_salt")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing escrow_salt".to_string())
        .and_then(hex_decode_fixed::<24>)
    {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": e})),
    };
    let expected_server_id = match body
        .get("expected_server_id")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing expected_server_id".to_string())
        .and_then(hex_decode_fixed::<32>)
    {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": e})),
    };
    let expected_status = body
        .get("expected_status")
        .and_then(Value::as_str)
        .unwrap_or("COMPLETED")
        .to_string();
    let expected_recipient_iban_hash = match body.get("expected_recipient_iban_hash").and_then(Value::as_str) {
        Some(s) if !s.is_empty() => s.to_string(),
        _ => return (400, json!({"error": "missing expected_recipient_iban_hash"})),
    };
    let min_amount_cents = match body
        .get("min_amount_cents")
        .and_then(|v| v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok())))
    {
        Some(v) if v > 0 => v,
        _ => return (400, json!({"error": "missing/invalid min_amount_cents"})),
    };
    let min_timestamp = body.get("min_timestamp").and_then(Value::as_u64).unwrap_or(0);
    let max_timestamp = body
        .get("max_timestamp")
        .and_then(Value::as_u64)
        .unwrap_or(u64::MAX);
    let funding_body = match body.get("funding_joinsplit") {
        Some(v) if v.is_object() => v,
        _ => {
            return (
                400,
                json!({"error": "missing funding_joinsplit: a fiat escrow must lock a funded note (Pool5JoinSplit whose cm_out0 is the escrow note)"}),
            );
        }
    };
    let funding = match parse_joinsplit_request(funding_body) {
        Ok(r) => r,
        Err(e) => return e,
    };

    if funding.memo_hash != [0; 32] || funding_body.get("drgdisc3_memos").is_some() {
        return (400, json!({"error": "fiat escrow funding requires zero memo_hash and no envelopes"}));
    }
    let escrow_note = terms.initial_note(&fill_secret, escrow_salt);
    let escrow_id = escrow_note.commitment();
    if funding.stmt.cm_out0 != escrow_id {
        return (
            400,
            json!({"error": "funding_joinsplit cm_out0 is not this escrow's note (terms.initial_note(fill_secret, escrow_salt))"}),
        );
    }
    if funding.stmt.public_withdraw_amount != 0 || funding.stmt.relayer_fee != 0 || funding.recipient != [0u8; 32] {
        return (
            400,
            json!({"error": "funding_joinsplit must keep all value shielded (public_withdraw_amount = 0, relayer_fee = 0, no recipient)"}),
        );
    }
    let spec = PqTlsnFiatPaymentSpec {
        expected_status,
        expected_recipient_iban_hash,
        min_amount_cents,
        escrow_usdc_amount: terms.total_sell,
    };

    let mut st = state.lock().unwrap();
    let asset = match st.asset_cfg(asset_key) {
        Ok(a) => a.clone(),
        Err(e) => return (400, json!({"error": e})),
    };
    let asset_mint = Address::from_str(&asset.mint).unwrap().to_bytes();
    if terms.sell_mint != asset_mint {
        return (400, json!({"error": "escrow terms.sell_mint does not match asset"}));
    }
    if st.fiat_escrow_pos(&escrow_id).is_some() {
        return (409, json!({"error": "fiat escrow already registered"}));
    }
    // The lock settles inside the daemon, so it is verified as a spine settlement: outputs to the
    // spine tree, inputs from either tree.
    let input_tree = match verify_joinsplit_request(&st, &funding, funding_body, JoinSplitSettlement::LayerlessSpine) {
        Ok(t) => t,
        Err(e) => return e,
    };
    let pool_scope = hex_decode_fixed::<32>(&st.cfg.pool_scope_hex).unwrap();
    let committee_digest = st.pqtlsn_committee.committee.digest();
    let fk = dreggference_wire::coreceipt_flash::coreceipt_fill_key(&terms.app_tag(), &fill_secret);

    let mirror_snap = st.snapshot_mirror();
    let commit_res = (|| -> Result<(u32, u32, [u8; 32]), String> {
        let (escrow_idx, _) = st.record_spine_leaf(funding.stmt.cm_out0)?;
        let (change_idx, root) = st.record_spine_leaf(funding.stmt.cm_out1)?;
        for nf in [funding.stmt.nf0, funding.stmt.nf1] {
            if input_tree == LeafTree::Pool5L1 {
                st.mark_cross_layer_l1_spent(nf, "fiat_escrow_funding");
            } else {
                st.mark_nullifier_spent(nf);
            }
        }
        let escrow_nf = pool5_nullifier(&fk, &escrow_id, u64::from(escrow_idx), &pool_scope);
        st.ledger.fiat_escrows.push(PersistedFiatEscrow {
            escrow_id_hex: hex_encode(&escrow_id),
            asset: asset_key.to_string(),
            asset_mint_hex: hex_encode(&asset_mint),
            escrow_leaf_index: escrow_idx,
            escrow_nullifier_hex: hex_encode(&escrow_nf),
            expected_status: spec.expected_status.clone(),
            expected_recipient_iban_hash: spec.expected_recipient_iban_hash.clone(),
            min_amount_cents: spec.min_amount_cents,
            escrow_amount: spec.escrow_usdc_amount,
            expected_server_id_hex: hex_encode(&expected_server_id),
            min_timestamp,
            max_timestamp,
            committee_digest_hex: hex_encode(&committee_digest),
            funding_input_tree: input_tree.as_str().to_string(),
            funding_nullifiers_hex: [hex_encode(&funding.stmt.nf0), hex_encode(&funding.stmt.nf1)],
            change_leaf_index: change_idx,
            claimed: false,
            proceeds_leaf_index: None,
        });
        st.save_ledger()?;
        Ok((escrow_idx, change_idx, root))
    })();
    let (leaf_idx, change_idx, escrow_tree_root) = match commit_res {
        Ok(v) => v,
        Err(e) => {
            st.restore_mirror(mirror_snap);
            return (500, json!({"error": format!("record/persist fiat escrow failed: {e}")}));
        }
    };
    let context_digest = spec.context_digest(&escrow_id, &asset_mint);
    let template_digest = spec.template_digest();
    (
        200,
        json!({
            "registered": true,
            "funded": true,
            "escrow_id": hex_encode(&escrow_id),
            "escrow_tree": LeafTree::LayerlessSpine.as_str(),
            "escrow_leaf_index": leaf_idx.to_string(),
            "change_leaf_index": change_idx.to_string(),
            "escrow_tree_root": hex_encode(&escrow_tree_root),
            "funding_input_tree": input_tree.as_str(),
            "template_digest": hex_encode(&template_digest),
            "context_digest": hex_encode(&context_digest),
            "committee_digest": hex_encode(&committee_digest),
            "seat_keys_digest": hex_encode(&st.pqtlsn_committee.seat_keys_digest),
        }),
    )
}

/// Live `OnionBlindRouteKind::PqTlsnFiatCoReceipt` handler invoked over `/v1/onion/submit` (`#32`).
fn handle_pqtlsn_fiat_coreceipt(state: &Arc<Mutex<DaemonState>>, body: &Value) -> (u16, Value) {
    let escrow_id = match body
        .get("escrow_id")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing escrow_id".to_string())
        .and_then(hex_decode_fixed::<32>)
    {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": e})),
    };
    let stmt_raw = match body
        .get("wire_statement_b64")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing wire_statement_b64".to_string())
        .and_then(|b| BASE64.decode(b).map_err(|e| e.to_string()))
    {
        Ok(b) => b,
        Err(e) => return (400, json!({"error": e})),
    };
    let wire_stmt = match PqTlsnWireStatement::from_bytes(&stmt_raw) {
        Ok(s) => s,
        Err(e) => return (400, json!({"error": format!("malformed pqtlsn/statement: {e:?}")})),
    };
    let desc_raw = match body
        .get("recipient_descriptor_b64")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing recipient_descriptor_b64".to_string())
        .and_then(|b| BASE64.decode(b).map_err(|e| e.to_string()))
    {
        Ok(b) => b,
        Err(e) => return (400, json!({"error": e})),
    };
    let recip_desc = match Pool5WalletDescriptor::decode(&desc_raw) {
        Ok(d) => d,
        Err(e) => return (400, json!({"error": format!("invalid recipient_descriptor_b64: {e}")})),
    };
    let endorsements_arr = match body.get("endorsements").and_then(Value::as_array) {
        Some(a) if !a.is_empty() => a,
        _ => return (400, json!({"error": "missing endorsements"})),
    };
    let mut endorsements = Vec::with_capacity(endorsements_arr.len());
    for item in endorsements_arr {
        let seat = match item.get("seat").and_then(Value::as_u64) {
            Some(s) => s as usize,
            None => return (400, json!({"error": "missing endorsement.seat"})),
        };
        let scheme = match item.get("scheme").and_then(Value::as_str) {
            Some("mldsa87") => PqSeatScheme::MlDsa87,
            Some("mldsa44") => PqSeatScheme::MlDsa44,
            Some("jorts_ev80") => {
                let h = item.get("height").and_then(Value::as_u64).unwrap_or(4) as u8;
                PqSeatScheme::JortsEv80 { height: h }
            }
            _ => return (400, json!({"error": "unsupported endorsement scheme"})),
        };
        let pk = match item
            .get("public_key_b64")
            .and_then(Value::as_str)
            .ok_or_else(|| "missing endorsement.public_key_b64".to_string())
            .and_then(|b| BASE64.decode(b).map_err(|e| e.to_string()))
        {
            Ok(b) => b,
            Err(e) => return (400, json!({"error": e})),
        };
        let sig = match item
            .get("signature_b64")
            .and_then(Value::as_str)
            .ok_or_else(|| "missing endorsement.signature_b64".to_string())
            .and_then(|b| BASE64.decode(b).map_err(|e| e.to_string()))
        {
            Ok(b) => b,
            Err(e) => return (400, json!({"error": e})),
        };
        endorsements.push(PqTlsnSeatEndorsement {
            seat,
            scheme,
            public_key: pk,
            signature: sig,
        });
    }
    let payment_status = body.get("payment_status").and_then(Value::as_str).unwrap_or("");
    let payment_iban_hash = body
        .get("payment_recipient_iban_hash")
        .and_then(Value::as_str)
        .unwrap_or("");
    let payment_amount_cents = match body
        .get("payment_amount_cents")
        .and_then(|v| v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok())))
    {
        Some(v) => v,
        None => return (400, json!({"error": "missing payment_amount_cents"})),
    };

    let (escrow, pool_scope, pinned) = {
        let st = state.lock().unwrap();
        let Some(pos) = st.fiat_escrow_pos(&escrow_id) else {
            return (404, json!({"error": "unknown fiat escrow_id"}));
        };
        let e = match FiatEscrowView::decode(&st.ledger.fiat_escrows[pos]) {
            Ok(v) => v,
            Err(err) => return (500, json!({"error": format!("corrupt fiat escrow record: {err}")})),
        };
        if e.claimed {
            return (409, json!({"error": "fiat escrow already settled"}));
        }
        if let Err(err) = st.fiat_replay_guard.check_fresh(&wire_stmt.sid, &wire_stmt.transcript_id) {
            return (409, json!({"error": format!("{err:?}")}));
        }
        (
            e,
            hex_decode_fixed::<32>(&st.cfg.pool_scope_hex).unwrap(),
            st.pqtlsn_committee.clone(),
        )
    };

    if PqGroupPolicy::RequirePostQuantum.admits(wire_stmt.group).is_err() {
        return (400, json!({"error": "classical TLS 1.3 group rejected; RequirePostQuantum enforced"}));
    }
    if wire_stmt.server_id != escrow.expected_server_id {
        return (400, json!({"error": "pqtlsn server_id mismatch"}));
    }
    if wire_stmt.template != escrow.spec.template_digest() {
        return (400, json!({"error": "pqtlsn template_digest mismatch"}));
    }
    let expected_ctx = escrow.spec.context_digest(&escrow.escrow_id, &escrow.asset_mint);
    if wire_stmt.context != expected_ctx {
        return (400, json!({"error": "pqtlsn context_digest does not bind this escrow order"}));
    }
    if wire_stmt.time_unix < escrow.min_timestamp || wire_stmt.time_unix > escrow.max_timestamp {
        return (400, json!({"error": "pqtlsn statement timestamp outside escrow freshness window"}));
    }
    if payment_status != escrow.spec.expected_status {
        return (400, json!({"error": "fiat payment status mismatch"}));
    }
    if payment_iban_hash != escrow.spec.expected_recipient_iban_hash {
        return (400, json!({"error": "fiat recipient_iban_hash mismatch"}));
    }
    if payment_amount_cents < escrow.spec.min_amount_cents {
        return (400, json!({"error": "underpaid fiat amount_cents"}));
    }
    // Only the daemon's pinned committee settles: the one the escrow was locked under, named by
    // the statement itself.
    if escrow.committee_digest.as_slice() != pinned.committee.digest().as_slice() {
        return (
            409,
            json!({"error": "daemon pqtlsn committee changed since this escrow was locked"}),
        );
    }
    if wire_stmt.seat_keys != pinned.seat_keys_digest
        || usize::from(wire_stmt.seats) != pinned.committee.size()
        || usize::from(wire_stmt.threshold) != pinned.committee.threshold()
    {
        return (
            400,
            json!({"error": "pqtlsn statement does not name the daemon's pinned committee (seat_keys, seats, threshold)"}),
        );
    }
    if endorsements.len() < pinned.committee.threshold() {
        return (400, json!({"error": "pqtlsn endorsements below (t, N) committee threshold"}));
    }
    let encoded_stmt = wire_stmt.to_bytes();
    let stmt_digest = wire_stmt.digest();
    let seats = pinned.committee.seats();
    let mut prev_seat: Option<usize> = None;
    for e in &endorsements {
        if prev_seat.is_some_and(|p| e.seat <= p) {
            return (400, json!({"error": "pqtlsn endorsements must have strictly ascending distinct seats"}));
        }
        prev_seat = Some(e.seat);
        let Some(pin) = seats.get(e.seat) else {
            return (400, json!({"error": "pqtlsn seat index out of range"}));
        };
        if pin.scheme != e.scheme
            || e.public_key.len() != e.scheme.public_key_len()
            || e.signature.len() != e.scheme.signature_len()
            || pq_seat_key_hash(e.scheme, &e.public_key) != pin.key_hash
        {
            return (400, json!({"error": "pqtlsn seat key/scheme does not match committee pin"}));
        }
        let ok = match e.scheme {
            PqSeatScheme::MlDsa87 => wire_stmt.verify_mldsa87(&e.public_key, &e.signature),
            PqSeatScheme::MlDsa44 => dreggference_wire::mldsa44::mldsa44_verify(
                &e.public_key,
                &encoded_stmt,
                PQTLSN_STATEMENT_MLDSA_CONTEXT,
                &e.signature,
            ),
            PqSeatScheme::JortsEv80 { height } => {
                let Ok(pk): Result<&[u8; JORTS_EV80_PK_LEN], _> = e.public_key.as_slice().try_into()
                else {
                    return (400, json!({"error": "invalid JortsEv80 pk length"}));
                };
                jorts_ev80_verify(pk, usize::from(height), &stmt_digest, &e.signature).is_some()
            }
        };
        if !ok {
            return (400, json!({"error": format!("pqtlsn seat {} PQ signature invalid", e.seat)}));
        }
    }
    let commit48 = pqtlsn_statement_commit48(SCHEMA_PQTLSN_ORACLE_V1, &wire_stmt);

    let mut st = state.lock().unwrap();
    if st.fiat_escrow_pos(&escrow_id).map_or(true, |p| st.ledger.fiat_escrows[p].claimed) {
        return (409, json!({"error": "fiat escrow already settled"}));
    }
    if let Err(err) = st.fiat_replay_guard.check_fresh(&wire_stmt.sid, &wire_stmt.transcript_id) {
        return (409, json!({"error": format!("{err:?}")}));
    }
    let escrow_nf = escrow.escrow_nf;
    if st.spent_nullifiers.contains(&escrow_nf) {
        return (409, json!({"error": "fiat escrow nullifier already spent"}));
    }
    let mut salt = [0u8; 24];
    OsRng.fill_bytes(&mut salt);
    let proceeds_note = DrgPool5Note::standard(
        escrow.asset_mint,
        escrow.spec.escrow_usdc_amount,
        recip_desc.owner_root,
        salt,
    );
    let proceeds_cm = proceeds_note.commitment();

    // The fiat settlement has no on-chain insert, so the proceeds go to the spine mirror. The
    // escrow's `claimed` flag flips inside the commit, so a failed commit leaves it claimable.
    let mirror_snap = st.snapshot_mirror();
    let replay_snap = st.fiat_replay_guard.clone();
    let commit_res = (|| -> Result<(u32, String), String> {
        let (leaf_idx, _) = st.record_spine_leaf(proceeds_cm)?;
        let mut memo_seed = [0u8; 32];
        OsRng.fill_bytes(&mut memo_seed);
        let memo_env = seal_pool5_discovery_memo_scoped(
            &recip_desc.ek_1024,
            &recip_desc.dir_id,
            &pool_scope,
            &proceeds_note,
            u64::from(leaf_idx),
            b"pqtlsn-fiat-usdc",
            &memo_seed,
        )?;
        let memo_b64 = BASE64.encode(&memo_env);
        st.mark_nullifier_spent(escrow_nf);
        st.ledger.spine_drgdisc2_memos_b64.push(memo_b64.clone());
        let pos = st.fiat_escrow_pos(&escrow_id).ok_or("fiat escrow record vanished")?;
        st.ledger.fiat_escrows[pos].claimed = true;
        st.ledger.fiat_escrows[pos].proceeds_leaf_index = Some(leaf_idx);
        st.fiat_replay_guard
            .consume(wire_stmt.sid, wire_stmt.transcript_id)
            .map_err(|e| format!("{e:?}"))?;
        st.ledger
            .consumed_fiat_sessions
            .push((hex_encode(&wire_stmt.sid), hex_encode(&wire_stmt.transcript_id)));
        st.save_ledger()?;
        Ok((leaf_idx, memo_b64))
    })();
    match commit_res {
        Ok((leaf_idx, _memo_b64)) => {
            (
                200,
                json!({
                    "settled": true,
                    "route": "pqtlsn_fiat_coreceipt",
                    "escrow_id": hex_encode(&escrow_id),
                    "asset": escrow.asset_key,
                    "amount": escrow.spec.escrow_usdc_amount.to_string(),
                    "output_tree": LeafTree::LayerlessSpine.as_str(),
                    "proceeds_leaf_index": leaf_idx.to_string(),
                    "proceeds_cm": hex_encode(&proceeds_cm),
                    "commit48": hex_encode(&commit48),
                }),
            )
        }
        Err(e) => {
            st.restore_mirror(mirror_snap);
            st.fiat_replay_guard = replay_snap;
            (500, json!({"error": format!("atomic fiat settlement failed: {e}")}))
        }
    }
}

/// Blind `dregg-onion` (`ML-KEM-768 + Decaf448`) + `180 B` `AffineSurbEnvelope` ingress handler.
fn handle_onion_submit(state: &Arc<Mutex<DaemonState>>, body: &Value) -> (u16, Value) {
    let mode = body
        .get("mode")
        .and_then(Value::as_str)
        .unwrap_or("compact_forward_3hop");
    let pkt_b64 = match body
        .get("packet_wire_b64")
        .or_else(|| body.get("envelope_b64"))
        .and_then(Value::as_str)
    {
        Some(v) => v,
        None => return (400, json!({"error": "missing packet_wire_b64"})),
    };
    let raw_bytes = match BASE64.decode(pkt_b64) {
        Ok(b) => b,
        Err(e) => return (400, json!({"error": format!("invalid packet_wire_b64 base64: {e}")})),
    };

    let (frame, traverse_3hop_bwd) = match mode {
        "compact_forward_3hop" => {
            let mut pkt = match CompactForwardPacket::from_wire(&raw_bytes) {
                Ok(p) => p,
                Err(e) => {
                    return (
                        400,
                        json!({"error": format!("malformed CompactForwardPacket: {e:?}")}),
                    );
                }
            };
            let unwrapped = {
                let mut st = state.lock().unwrap();
                match st.onion_ingress.unwrap_3hop_forward(&mut pkt) {
                    Ok(f) => {
                        st.sync_onion_replay_to_ledger();
                        if let Err(e) = st.save_ledger() {
                            Err((500u16, format!("persist onion replay state failed: {e}")))
                        } else {
                            Ok(f)
                        }
                    }
                    Err(e) => Err((400u16, format!("onion unwrap rejected: {e:?}"))),
                }
            };
            match unwrapped {
                Ok(f) => (f, true),
                Err((code, msg)) => return (code, json!({"error": msg})),
            }
        }
        "worker_sealed" => {
            let tick_id = match body
                .get("tick_id")
                .and_then(|v| v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok())))
            {
                Some(t) => t,
                None => return (400, json!({"error": "worker_sealed mode requires tick_id"})),
            };
            let cohort_id = match body.get("cohort_id").and_then(Value::as_u64) {
                Some(c) if c <= u64::from(u32::MAX) => c as u32,
                _ => return (400, json!({"error": "worker_sealed mode requires u32 cohort_id"})),
            };
            let unwrapped = {
                let mut st = state.lock().unwrap();
                match st
                    .onion_ingress
                    .unwrap_worker_sealed(tick_id, cohort_id, &raw_bytes)
                {
                    Ok(f) => {
                        st.sync_onion_replay_to_ledger();
                        if let Err(e) = st.save_ledger() {
                            Err((500u16, format!("persist onion worker replay state failed: {e}")))
                        } else {
                            Ok(f)
                        }
                    }
                    Err(e) => Err((400u16, format!("worker_sealed decrypt rejected: {e:?}"))),
                }
            };
            match unwrapped {
                Ok(f) => (f, false),
                Err((code, msg)) => return (code, json!({"error": msg})),
            }
        }
        other => {
            return (
                400,
                json!({"error": format!("unsupported onion mode '{other}' (expected compact_forward_3hop or worker_sealed)")}),
            );
        }
    };

    if frame.reply_payload_len > ONION_MAX_REPLY_PAYLOAD_LEN
        || frame.reply_payload_len < SURB_E2E_TAG_LEN + 4
    {
        return (
            400,
            json!({"error": format!("SURB reply_payload_len {} outside allowed bounds", frame.reply_payload_len)}),
        );
    }

    let inner_json: Value = match serde_json::from_slice(&frame.request_body) {
        Ok(v) => v,
        Err(e) => {
            return (
                400,
                json!({"error": format!("decrypted onion payload is not valid JSON: {e}")}),
            );
        }
    };
    let (inner_status, inner_resp) = match frame.route {
        OnionBlindRouteKind::JoinSplit => handle_relay_joinsplit(state, &inner_json),
        OnionBlindRouteKind::CoReceiptSwap => handle_intent_swap(state, &inner_json),
        OnionBlindRouteKind::PqTlsnFiatCoReceipt => handle_pqtlsn_fiat_coreceipt(state, &inner_json),
        OnionBlindRouteKind::WibeClaim => handle_wibe_claim(state, &inner_json),
    };

    let full_reply_envelope = json!({
        "http_status": inner_status,
        "body": inner_resp,
    });
    let max_body_bytes = frame.reply_payload_len - SURB_E2E_TAG_LEN - 4;
    let reply_bytes = match serde_json::to_vec(&full_reply_envelope) {
        Ok(b) if b.len() <= max_body_bytes => b,
        Ok(_) => {
            let pickup_token = {
                let mut st = state.lock().unwrap();
                st.store_pickup_receipt(full_reply_envelope)
            };
            let compact = json!({
                "http_status": inner_status,
                "deferred_receipt": true,
                "pickup_token": pickup_token,
                "pickup_path": format!("/v1/receipt/{pickup_token}"),
            });
            match serde_json::to_vec(&compact) {
                Ok(b) => b,
                Err(e) => return (500, json!({"error": format!("compact reply JSON encode failed: {e}")})),
            }
        }
        Err(e) => return (500, json!({"error": format!("reply JSON encode failed: {e}")})),
    };
    let padded = match pad_onion_reply_plaintext(frame.reply_payload_len, &reply_bytes) {
        Ok(p) => p,
        Err(e) => return (500, json!({"error": format!("SURB reply framing failed: {e:?}")})),
    };
    let bwd = match frame
        .surb
        .try_seal_reply(frame.tick_id, frame.reply_payload_len, &padded)
    {
        Ok(p) => p,
        Err(e) => return (500, json!({"error": format!("180 B SURB reply seal failed: {e:?}")})),
    };
    let final_bwd = if traverse_3hop_bwd {
        let mut st = state.lock().unwrap();
        match st.onion_ingress.route_3hop_backward(bwd) {
            Ok(p) => p,
            Err(e) => return (500, json!({"error": format!("3-hop backward SURB route failed: {e:?}")})),
        }
    } else {
        bwd
    };

    (
        200,
        json!({
            "ok": true,
            "mode": mode,
            "surb_mode": "SingleMac180B",
            "surb_bytes": ONION_SURB_BYTES_1MAC,
            "reply_packet_wire_b64": BASE64.encode(final_bwd.to_wire()),
            "ip_correlation": "zero",
        }),
    )
}

// -------------------------------------------------------------------------------------------------
// `DRGWIBE1` Pre-Onboarding Escrow Deposit / Blinded Claim / Auto-`DRGDISC2` Graduation & `DRGRABE1`
// -------------------------------------------------------------------------------------------------

fn parse_gate_condition_json(val: &Value) -> Result<GateCondition, String> {
    let kind = val
        .get("kind")
        .and_then(Value::as_str)
        .ok_or("condition.kind missing")?;
    match kind {
        "pqtlsn_github" => {
            let handle_lc = val
                .get("handle_lc")
                .and_then(Value::as_str)
                .ok_or("condition.handle_lc missing")?
                .to_ascii_lowercase();
            let notary_quorum_root = hex_decode_fixed::<32>(
                val.get("notary_quorum_root")
                    .and_then(Value::as_str)
                    .ok_or("condition.notary_quorum_root missing")?,
            )?;
            Ok(GateCondition::PqtlsnGithubHandle {
                handle_lc,
                notary_quorum_root,
            })
        }
        "pqtlsn_dns" => {
            let domain_lc = val
                .get("domain_lc")
                .and_then(Value::as_str)
                .ok_or("condition.domain_lc missing")?
                .to_ascii_lowercase();
            let well_known_path_hash = hex_decode_fixed::<32>(
                val.get("well_known_path_hash")
                    .and_then(Value::as_str)
                    .ok_or("condition.well_known_path_hash missing")?,
            )?;
            let notary_quorum_root = hex_decode_fixed::<32>(
                val.get("notary_quorum_root")
                    .and_then(Value::as_str)
                    .ok_or("condition.notary_quorum_root missing")?,
            )?;
            Ok(GateCondition::PqtlsnDnsOrigin {
                domain_lc,
                well_known_path_hash,
                notary_quorum_root,
            })
        }
        "dkim_email" => {
            let email_lc = val
                .get("email_lc")
                .and_then(Value::as_str)
                .ok_or("condition.email_lc missing")?
                .to_ascii_lowercase();
            let selector_domain_root = hex_decode_fixed::<32>(
                val.get("selector_domain_root")
                    .and_then(Value::as_str)
                    .ok_or("condition.selector_domain_root missing")?,
            )?;
            Ok(GateCondition::DkimEmail {
                email_lc,
                selector_domain_root,
            })
        }
        "authmesh_policy" => {
            let root = val
                .get("root")
                .and_then(|v| v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok())))
                .ok_or("condition.root missing")?;
            let region_scope_hash = hex_decode_fixed::<32>(
                val.get("region_scope_hash")
                    .and_then(Value::as_str)
                    .ok_or("condition.region_scope_hash missing")?,
            )?;
            let required_ops = val
                .get("required_ops")
                .and_then(|v| v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok())))
                .ok_or("condition.required_ops missing")?;
            let max_era = val
                .get("max_era")
                .and_then(|v| v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok())))
                .ok_or("condition.max_era missing")?;
            let auth_vk_anchor = hex_decode_fixed::<32>(
                val.get("auth_vk_anchor")
                    .and_then(Value::as_str)
                    .ok_or("condition.auth_vk_anchor missing")?,
            )?;
            Ok(GateCondition::AuthmeshPolicy {
                root,
                region_scope_hash,
                required_ops,
                max_era,
                auth_vk_anchor,
            })
        }
        other => Err(format!("unsupported GateCondition kind '{other}'")),
    }
}

fn parse_optional_pq_attestation(
    val: &Value,
    pk_field: &str,
    sig_field: &str,
) -> Result<Option<(PqPublicKey, PqSignature)>, String> {
    match (
        val.get(pk_field).and_then(Value::as_str),
        val.get(sig_field).and_then(Value::as_str),
    ) {
        (Some(pk_b64), Some(sig_b64)) => {
            let pk_bytes = BASE64
                .decode(pk_b64)
                .map_err(|e| format!("invalid {pk_field} base64: {e}"))?;
            let sig_bytes = BASE64
                .decode(sig_b64)
                .map_err(|e| format!("invalid {sig_field} base64: {e}"))?;
            let pk = PqPublicKey::from_bytes(&pk_bytes)
                .map_err(|e| format!("invalid PqPublicKey: {e:?}"))?;
            let sig = PqSignature::from_bytes(&sig_bytes)
                .map_err(|e| format!("invalid PqSignature: {e:?}"))?;
            Ok(Some((pk, sig)))
        }
        (None, None) => Ok(None),
        _ => Err(format!("must supply both {pk_field} and {sig_field}, or neither")),
    }
}

fn parse_gate_witness_json(val: &Value) -> Result<GatePredicateWitness, String> {
    let kind = val
        .get("kind")
        .and_then(Value::as_str)
        .ok_or("witness.kind missing")?;
    let eph_root = hex_decode_fixed::<32>(
        val.get("eph_root")
            .and_then(Value::as_str)
            .ok_or("witness.eph_root missing")?,
    )?;
    match kind {
        "pqtlsn_github" => {
            let handle_lc = val
                .get("handle_lc")
                .and_then(Value::as_str)
                .ok_or("witness.handle_lc missing")?
                .to_ascii_lowercase();
            let transcript_bytes = BASE64
                .decode(
                    val.get("transcript_b64")
                        .and_then(Value::as_str)
                        .ok_or("witness.transcript_b64 missing")?,
                )
                .map_err(|e| format!("invalid transcript_b64: {e}"))?;
            let notary_attestation =
                parse_optional_pq_attestation(val, "notary_pk_b64", "notary_sig_b64")?;
            Ok(GatePredicateWitness::PqtlsnGithubReceipt {
                handle_lc,
                transcript_bytes,
                eph_root,
                notary_attestation,
            })
        }
        "pqtlsn_dns" => {
            let domain_lc = val
                .get("domain_lc")
                .and_then(Value::as_str)
                .ok_or("witness.domain_lc missing")?
                .to_ascii_lowercase();
            let well_known_path_hash = hex_decode_fixed::<32>(
                val.get("well_known_path_hash")
                    .and_then(Value::as_str)
                    .ok_or("witness.well_known_path_hash missing")?,
            )?;
            let transcript_bytes = BASE64
                .decode(
                    val.get("transcript_b64")
                        .and_then(Value::as_str)
                        .ok_or("witness.transcript_b64 missing")?,
                )
                .map_err(|e| format!("invalid transcript_b64: {e}"))?;
            let notary_attestation =
                parse_optional_pq_attestation(val, "notary_pk_b64", "notary_sig_b64")?;
            Ok(GatePredicateWitness::PqtlsnDnsReceipt {
                domain_lc,
                well_known_path_hash,
                transcript_bytes,
                eph_root,
                notary_attestation,
            })
        }
        "dkim_email" => {
            let email_lc = val
                .get("email_lc")
                .and_then(Value::as_str)
                .ok_or("witness.email_lc missing")?
                .to_ascii_lowercase();
            let dkim_header_bytes = BASE64
                .decode(
                    val.get("dkim_header_b64")
                        .and_then(Value::as_str)
                        .ok_or("witness.dkim_header_b64 missing")?,
                )
                .map_err(|e| format!("invalid dkim_header_b64: {e}"))?;
            let dkim_attestation =
                parse_optional_pq_attestation(val, "dkim_pk_b64", "dkim_sig_b64")?;
            Ok(GatePredicateWitness::DkimEmailReceipt {
                email_lc,
                dkim_header_bytes,
                eph_root,
                dkim_attestation,
            })
        }
        "authmesh_policy" => {
            let root = val
                .get("root")
                .and_then(|v| v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok())))
                .ok_or("witness.root missing")?;
            let region_scope_hash = hex_decode_fixed::<32>(
                val.get("region_scope_hash")
                    .and_then(Value::as_str)
                    .ok_or("witness.region_scope_hash missing")?,
            )?;
            let granted_ops = val
                .get("granted_ops")
                .and_then(|v| v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok())))
                .ok_or("witness.granted_ops missing")?;
            let verified_era = val
                .get("verified_era")
                .and_then(|v| v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok())))
                .ok_or("witness.verified_era missing")?;
            let discharges_fresh = val
                .get("discharges_fresh")
                .and_then(Value::as_bool)
                .ok_or("witness.discharges_fresh missing")?;
            let proof_bytes = BASE64
                .decode(
                    val.get("proof_b64")
                        .and_then(Value::as_str)
                        .ok_or("witness.proof_b64 missing")?,
                )
                .map_err(|e| format!("invalid proof_b64: {e}"))?;
            let vk_attestation = parse_optional_pq_attestation(val, "vk_pk_b64", "vk_sig_b64")?;
            Ok(GatePredicateWitness::AuthmeshPolicyProof {
                root,
                region_scope_hash,
                granted_ops,
                verified_era,
                discharges_fresh,
                eph_root,
                proof_bytes,
                vk_attestation,
            })
        }
        other => Err(format!("unsupported GatePredicateWitness kind '{other}'")),
    }
}

fn derive_wibe_escrow_spend_key(claim_seed: &[u8; 32], gate_id: &[u8; 32]) -> [u8; 32] {
    let mut pre = Vec::with_capacity(22 + 64);
    pre.extend_from_slice(b"DRG/WIBE/ESCROW-SK/v1|");
    pre.extend_from_slice(claim_seed);
    pre.extend_from_slice(gate_id);
    let mut out = [0u8; 32];
    turboshake256(&pre, 0x1F, &mut out);
    out
}

/// `POST /v1/wibe/deposit`: pre-onboarding shielded `DRGPOOL5` escrow locked to a `DRGWIBE1`
/// `gate_id` (`64 B` L1 footprint: `note_cm(32) || wibe_memo_hash(32)`), OR automatic `0`-cohort
/// `2,126 B` `DRGDISC2` graduation if `gate_id` already published a verified [`PrfDirectoryEntry`].
fn handle_wibe_deposit(state: &Arc<Mutex<DaemonState>>, body: &Value) -> (u16, Value) {
    let cond_val = match body.get("condition") {
        Some(v) => v,
        None => return (400, json!({"error": "missing condition"})),
    };
    let condition = match parse_gate_condition_json(cond_val) {
        Ok(c) => c,
        Err(e) => return (400, json!({"error": format!("invalid condition: {e}")})),
    };
    let gate_id = condition.gate_id();
    let gate_id_hex = hex_encode(&gate_id);

    let asset_key = body.get("asset").and_then(Value::as_str).unwrap_or("usdc");
    let amount: u64 = match body
        .get("amount")
        .and_then(|v| v.as_str().and_then(|s| s.parse().ok()).or_else(|| v.as_u64()))
    {
        Some(a) if a > 0 => a,
        _ => return (400, json!({"error": "amount must be a positive integer"})),
    };
    let force_wibe = body
        .get("force_wibe")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let auth_grant_b64 = body
        .get("auth_grant_b64")
        .and_then(Value::as_str)
        .map(ToString::to_string);

    // Optional attached `DRGRABE1` multi-slot policy envelope (`<= 4,096 B`) stored alongside sync memos.
    let mut attached_rabe1: Option<(String, usize, usize)> = None;
    if let Some(rabe_b64) = body.get("rabe1_memo_b64").and_then(Value::as_str) {
        let raw = match BASE64.decode(rabe_b64) {
            Ok(b) => b,
            Err(e) => return (400, json!({"error": format!("invalid rabe1_memo_b64: {e}")})),
        };
        let env = match AuthmeshRabe1Envelope::decode(&raw) {
            Ok(e) => e,
            Err(e) => return (400, json!({"error": format!("invalid DRGRABE1 envelope: {e:?}")})),
        };
        attached_rabe1 = Some((rabe_b64.to_string(), env.slots.len(), raw.len()));
    }

    let mut st = state.lock().unwrap();
    let asset = match st.asset_cfg(asset_key) {
        Ok(a) => a.clone(),
        Err(e) => return (400, json!({"error": e})),
    };
    let mint = Address::from_str(&asset.mint).unwrap();

    // Auto-graduation fast path: look up recipient directly in `ObliviousDirectory` (`SortedGapTree`
    // + `SlotRecordMerkleTree`, `#4`) — bypasses `(t, N)` cohort and emits `0`-cohort `2,126 B` `DRGDISC2`!
    let pool_scope = hex_decode_fixed::<32>(&st.cfg.pool_scope_hex).unwrap();
    if !force_wibe {
        if let Some((slot_idx, owner_root, naming_rec)) = st.oblivious_dir.lookup_wibe_graduated(&gate_id) {
            let dir_id = naming_rec.dir_id();
            let ek_1024 = naming_rec.ek_mlkem1024;
            let mut salt = [0u8; 24];
            OsRng.fill_bytes(&mut salt);
            let note = DrgPool5Note::standard(mint.to_bytes(), amount, owner_root, salt);

            let tx_sig = if st.submit_wibe_onchain {
                let program_id = Address::from_str(&st.cfg.dreggfi_program_id).unwrap();
                let pool_id = hex_decode_fixed::<32>(&st.cfg.pool_id_hex).unwrap();
                let tok_prog = Address::from_str(&asset.token_program).unwrap();
                let relayer_pk = st.relayer.pubkey();
                let relayer_ata = derive_ata(&relayer_pk, &mint, &tok_prog);
                let mut ixs = Vec::new();
                if asset_key.eq_ignore_ascii_case("usdc") {
                    if let Ok(ix) = spl_tok_ix::mint_to(&tok_prog, &mint, &relayer_ata, &relayer_pk, &[], amount) {
                        ixs.push(ix);
                    }
                }
                ixs.push(ix_compute_unit_limit(400_000));
                ixs.push(ix_deposit_pool5_note(
                    &program_id,
                    &relayer_pk,
                    &pool_id,
                    &DepositPool5NoteArgs {
                        note,
                        decimals: asset.decimals,
                    },
                    Some((&relayer_ata, &tok_prog)),
                ));
                let relayer_copy = st.relayer.insecure_clone();
                match st.rpc.send_and_confirm(&ixs, &relayer_copy, &[&relayer_copy]) {
                    Ok(r) => {
                        st.record_tx(&r.signature, "wibe_graduated_drgdisc2");
                        Some(r.signature)
                    }
                    Err(e) => {
                        return (502, json!({"error": format!("Devnet graduated deposit failed: {e}")}));
                    }
                }
            } else {
                None
            };

            let cm = note.commitment();
            let (leaf_idx, pool_root) = match st.record_leaf(cm) {
                Ok(v) => v,
                Err(e) => return (500, json!({"error": e})),
            };
            let mut memo_seed = [0u8; 32];
            OsRng.fill_bytes(&mut memo_seed);
            let env_bytes = match seal_pool5_discovery_memo_scoped(
                &ek_1024,
                &dir_id,
                &pool_scope,
                &note,
                u64::from(leaf_idx),
                b"wibe-graduated",
                &memo_seed,
            ) {
                Ok(b) => b,
                Err(e) => return (500, json!({"error": format!("DRGDISC2 seal failed: {e:?}")})),
            };
            let memo_b64 = BASE64.encode(&env_bytes);
            st.ledger.drgdisc2_memos_b64.push(memo_b64.clone());
            if let Some((rabe_b64, _, _)) = &attached_rabe1 {
                st.ledger.drgrabe1_memos_b64.push(rabe_b64.clone());
            }
            if let Err(e) = st.save_ledger() {
                return (500, json!({"error": format!("failed to persist graduated deposit: {e}")}));
            }
            return (
                200,
                json!({
                    "graduated": true,
                    "cohort_rounds": 0,
                    "oblivious_directory_slot": slot_idx,
                    "oblivious_directory_root": hex_encode(&st.oblivious_dir.directory_root().root_digest),
                    "memo_format": "DRGDISC2",
                    "memo_bytes": env_bytes.len(),
                    "drgdisc2_memo": memo_b64,
                    "gate_id": gate_id_hex,
                    "dir_id": hex_encode(&dir_id),
                    "leaf_index": leaf_idx.to_string(),
                    "note_cm": hex_encode(&cm),
                    "pool_root": hex_encode(&pool_root),
                    "tx_signature": tx_sig,
                }),
            );
        }
    }

    // Pre-onboarding `DRGWIBE1` escrow path: lock shielded `DRGPOOL5` note under temporary
    // `claim_seed`-derived `escrow_owner_root`, encrypt opening under `DRGWIBE1` `gate_id`, and
    // anchor strictly `64 B` (`note_cm || wibe_memo_hash`) on L1!
    let mut claim_seed = Zeroizing::new([0u8; 32]);
    let mut salt = [0u8; 24];
    OsRng.fill_bytes(&mut claim_seed[..]);
    OsRng.fill_bytes(&mut salt);
    let sk_escrow = Zeroizing::new(derive_wibe_escrow_spend_key(&claim_seed, &gate_id));
    let pk_escrow = pool5_pk_prf(&sk_escrow);
    let escrow_owner_root = pool5_owner_root(&pk_escrow, &[0u8; 32]);
    let escrow_note = DrgPool5Note::standard(mint.to_bytes(), amount, escrow_owner_root, salt);

    let tx_sig = if st.submit_wibe_onchain {
        let program_id = Address::from_str(&st.cfg.dreggfi_program_id).unwrap();
        let pool_id = hex_decode_fixed::<32>(&st.cfg.pool_id_hex).unwrap();
        let tok_prog = Address::from_str(&asset.token_program).unwrap();
        let relayer_pk = st.relayer.pubkey();
        let relayer_ata = derive_ata(&relayer_pk, &mint, &tok_prog);
        let mut ixs = Vec::new();
        if asset_key.eq_ignore_ascii_case("usdc") {
            if let Ok(ix) = spl_tok_ix::mint_to(&tok_prog, &mint, &relayer_ata, &relayer_pk, &[], amount) {
                ixs.push(ix);
            }
        }
        ixs.push(ix_compute_unit_limit(400_000));
        ixs.push(ix_deposit_pool5_note(
            &program_id,
            &relayer_pk,
            &pool_id,
            &DepositPool5NoteArgs {
                note: escrow_note,
                decimals: asset.decimals,
            },
            Some((&relayer_ata, &tok_prog)),
        ));
        let relayer_copy = st.relayer.insecure_clone();
        match st.rpc.send_and_confirm(&ixs, &relayer_copy, &[&relayer_copy]) {
            Ok(r) => {
                st.record_tx(&r.signature, "wibe_escrow_deposit");
                Some(r.signature)
            }
            Err(e) => return (502, json!({"error": format!("Devnet WIBE escrow deposit failed: {e}")})),
        }
    } else {
        None
    };

    let cm = escrow_note.commitment();
    let (leaf_idx, pool_root) = match st.record_leaf(cm) {
        Ok(v) => v,
        Err(e) => return (500, json!({"error": e})),
    };
    let expected_escrow_nf = pool5_nullifier(&sk_escrow, &cm, u64::from(leaf_idx), &pool_scope);

    let escrow_secret_json = json!({
        "claim_seed": hex_encode(&*claim_seed),
        "sk_escrow": hex_encode(&*sk_escrow),
        "escrow_leaf_index": leaf_idx,
        "asset": asset_key,
        "amount": amount.to_string(),
        "note_preimage_b64": BASE64.encode(escrow_note.preimage()),
        "auth_grant_b64": auth_grant_b64,
    });
    let secret_bytes = Zeroizing::new(serde_json::to_vec(&escrow_secret_json).unwrap());
    let ct = match encrypt_witness_kem_os(
        &st.wibe_cohort.params,
        &st.wibe_cohort.mpk,
        &condition,
        &secret_bytes,
    ) {
        Ok(c) => c,
        Err(e) => return (500, json!({"error": format!("DRGWIBE1 encrypt failed: {e:?}")})),
    };
    drop(secret_bytes);
    drop(sk_escrow);
    drop(claim_seed);
    let wibe_memo_hash = ct.wibe_memo_hash();
    let mut l1_anchor_64b = [0u8; 64];
    l1_anchor_64b[..32].copy_from_slice(&cm);
    l1_anchor_64b[32..64].copy_from_slice(&wibe_memo_hash);
    let escrow_id_hex = hex_encode(&wibe_memo_hash);
    let wibe_header_bytes = ct.header_wire_bytes().len();
    let wibe_ct_b64 = BASE64.encode(ct.encode());

    st.ledger.wibe_escrows.push(WibeEscrowRecord {
        escrow_id_hex: escrow_id_hex.clone(),
        gate_id_hex: gate_id_hex.clone(),
        asset: asset_key.to_string(),
        escrow_asset_mint_hex: hex_encode(&mint.to_bytes()),
        amount,
        escrow_leaf_index: leaf_idx,
        escrow_note_cm_hex: hex_encode(&cm),
        expected_escrow_nf_hex: hex_encode(&expected_escrow_nf),
        wibe_memo_hash_hex: hex_encode(&wibe_memo_hash),
        l1_anchor_64b_hex: hex_encode(&l1_anchor_64b),
        wibe_ct_b64: wibe_ct_b64.clone(),
        claimed: false,
        claimed_leaf_indices: Vec::new(),
    });
    if let Some((rabe_b64, _, _)) = &attached_rabe1 {
        st.ledger.drgrabe1_memos_b64.push(rabe_b64.clone());
    }
    if let Err(e) = st.save_ledger() {
        return (500, json!({"error": format!("failed to persist WIBE escrow: {e}")}));
    }

    (
        200,
        json!({
            "graduated": false,
            "format": "DRGWIBE1",
            "escrow_id": escrow_id_hex,
            "gate_id": gate_id_hex,
            "leaf_index": leaf_idx.to_string(),
            "note_cm": hex_encode(&cm),
            "wibe_memo_hash": hex_encode(&wibe_memo_hash),
            "l1_footprint_bytes": 64,
            "l1_anchor_64b": hex_encode(&l1_anchor_64b),
            "wibe_header_bytes": wibe_header_bytes,
            "wibe_ct_b64": wibe_ct_b64,
            "pool_root": hex_encode(&pool_root),
            "attached_rabe1": attached_rabe1.map(|(_, s, b)| json!({"slot_count": s, "wire_bytes": b})),
            "tx_signature": tx_sig,
        }),
    )
}

/// `POST /v1/wibe/claim`:
/// - `action = "extract_blinded_shares"`: 1-round `eph_root`-blinded `(t, N)` cohort partial
///   decryption (`2,170 B` + PQ sig per seat; `0` bits leaked to daemon/observers!).
/// - `action = "sweep_and_graduate"`: verifies recipient's `Pool5JoinSplit` sweep into their
///   newly onboarded `FaceIdPrfCustody` `DRGPOOL5` note, stores their `2,126 B` `DRGDISC2` memo,
///   and graduates their verified `PrfDirectoryEntry` so all subsequent sends use `0`-cohort `DRGDISC2`.
fn handle_wibe_claim(state: &Arc<Mutex<DaemonState>>, body: &Value) -> (u16, Value) {
    let action = body
        .get("action")
        .and_then(Value::as_str)
        .unwrap_or("extract_blinded_shares");
    let escrow_id_hex = match body.get("escrow_id").and_then(Value::as_str) {
        Some(v) => v,
        None => return (400, json!({"error": "missing escrow_id"})),
    };

    match action {
        "extract_blinded_shares" => {
            let cond_val = match body.get("condition") {
                Some(v) => v,
                None => return (400, json!({"error": "missing condition"})),
            };
            let wit_val = match body.get("witness") {
                Some(v) => v,
                None => return (400, json!({"error": "missing witness"})),
            };
            let condition = match parse_gate_condition_json(cond_val) {
                Ok(c) => c,
                Err(e) => return (400, json!({"error": format!("invalid condition: {e}")})),
            };
            let witness = match parse_gate_witness_json(wit_val) {
                Ok(w) => w,
                Err(e) => return (400, json!({"error": format!("invalid witness: {e}")})),
            };
            let eph_root = match body
                .get("eph_root")
                .and_then(Value::as_str)
                .ok_or_else(|| "missing eph_root".to_string())
                .and_then(hex_decode_fixed::<32>)
            {
                Ok(r) => r,
                Err(e) => return (400, json!({"error": e})),
            };
            let seat_reqs = match body.get("seat_requests").and_then(Value::as_array) {
                Some(arr) if !arr.is_empty() => arr,
                _ => return (400, json!({"error": "missing non-empty seat_requests"})),
            };

            let st = state.lock().unwrap();
            let escrow = match st
                .ledger
                .wibe_escrows
                .iter()
                .find(|e| e.escrow_id_hex == escrow_id_hex)
            {
                Some(e) => e.clone(),
                None => return (404, json!({"error": "unknown WIBE escrow_id"})),
            };
            if escrow.claimed {
                return (409, json!({"error": "WIBE escrow already claimed"}));
            }
            if escrow.gate_id_hex != hex_encode(&condition.gate_id()) {
                return (400, json!({"error": "condition gate_id does not match escrow"}));
            }
            let ct_raw = match BASE64.decode(&escrow.wibe_ct_b64) {
                Ok(b) => b,
                Err(e) => return (500, json!({"error": format!("corrupt stored wibe_ct: {e}")})),
            };
            let ct = match WitnessKemCiphertext::decode(&ct_raw) {
                Ok(c) => c,
                Err(e) => return (500, json!({"error": format!("corrupt DRGWIBE1 ct: {e:?}")})),
            };

            let mut blinded_shares_json = Vec::with_capacity(seat_reqs.len());
            for req in seat_reqs {
                let seat_idx = match req.get("seat_idx").and_then(Value::as_u64) {
                    Some(s) if (s as usize) < st.wibe_cohort.shares.len() => s as usize,
                    _ => return (400, json!({"error": "invalid seat_idx in seat_requests"})),
                };
                let ek_bytes = match req
                    .get("ek_eph_b64")
                    .and_then(Value::as_str)
                    .ok_or_else(|| "missing ek_eph_b64".to_string())
                    .and_then(|s| BASE64.decode(s).map_err(|e| e.to_string()))
                {
                    Ok(b) if b.len() == MLKEM1024_EK_BYTES => b,
                    _ => return (400, json!({"error": "invalid 1,568 B ek_eph_b64"})),
                };
                let ek_eph: [u8; MLKEM1024_EK_BYTES] = ek_bytes.try_into().unwrap();
                let path_arr = match req.get("merkle_path").and_then(Value::as_array) {
                    Some(p) => p,
                    None => return (400, json!({"error": "missing merkle_path"})),
                };
                let mut merkle_path = Vec::with_capacity(path_arr.len());
                for node in path_arr {
                    let h = match node
                        .as_str()
                        .ok_or_else(|| "merkle_path entry must be hex".to_string())
                        .and_then(hex_decode_fixed::<32>)
                    {
                        Ok(v) => v,
                        Err(e) => return (400, json!({"error": e})),
                    };
                    merkle_path.push(h);
                }

                let partial = match extract_blinded_partial_os(
                    &st.wibe_cohort.params,
                    &st.wibe_cohort.shares[seat_idx],
                    &condition,
                    &witness,
                    &ct,
                    &eph_root,
                    &ek_eph,
                    &merkle_path,
                ) {
                    Ok(p) => p,
                    Err(e) => {
                        return (
                            400,
                            json!({"error": format!("seat {seat_idx} blinded extraction rejected: {e:?}")}),
                        );
                    }
                };
                blinded_shares_json.push(json!({
                    "seat_idx": partial.seat_idx,
                    "gate_id": hex_encode(&partial.gate_id),
                    "eph_root": hex_encode(&partial.eph_root),
                    "ek_eph_b64": BASE64.encode(partial.ek_eph_i),
                    "ct_u_hash": hex_encode(&partial.ct_u_hash),
                    "kem_ct_b64": BASE64.encode(partial.kem_ct),
                    "encrypted_share_b64": BASE64.encode(partial.encrypted_share),
                    "siv_tag": hex_encode(&partial.siv_tag),
                    "auth_sig_b64": BASE64.encode(partial.auth_sig.to_bytes()),
                    "blinded_payload_bytes": WIBE_BLINDED_SHARE_PAYLOAD_BYTES,
                }));
            }

            let escrow_path = st
                .tree
                .opening(escrow.escrow_leaf_index)
                .map(|(steps, _)| quad_steps_to_json(&steps));
            (
                200,
                json!({
                    "action": "extract_blinded_shares",
                    "escrow_id": escrow.escrow_id_hex,
                    "gate_id": escrow.gate_id_hex,
                    "cohort_rounds": 1,
                    "payload_bits_leaked_to_cohort": 0,
                    "escrow_leaf_index": escrow.escrow_leaf_index,
                    "escrow_note_cm": escrow.escrow_note_cm_hex,
                    "pool_root": hex_encode(&st.tree.root()),
                    "escrow_merkle_path": escrow_path,
                    "wibe_ct_b64": escrow.wibe_ct_b64,
                    "blinded_shares": blinded_shares_json,
                }),
            )
        }
        "sweep_and_graduate" => {
            // 1. Validate recipient's `PrfDirectoryEntry` (FIPS 203 §7.2 + `dir_id` content-addressing).
            let dir_val = match body.get("recipient_directory_entry") {
                Some(v) => v,
                None => return (400, json!({"error": "missing recipient_directory_entry"})),
            };
            let dir_id = match dir_val
                .get("dir_id")
                .and_then(Value::as_str)
                .ok_or_else(|| "missing dir_id".to_string())
                .and_then(hex_decode_fixed::<32>)
            {
                Ok(v) => v,
                Err(e) => return (400, json!({"error": e})),
            };
            let pk_prf = match dir_val
                .get("pk_prf")
                .and_then(Value::as_str)
                .ok_or_else(|| "missing pk_prf".to_string())
                .and_then(hex_decode_fixed::<32>)
            {
                Ok(v) => v,
                Err(e) => return (400, json!({"error": e})),
            };
            let guardian_policy_root = match dir_val
                .get("guardian_policy_root")
                .and_then(Value::as_str)
                .map(hex_decode_fixed::<32>)
                .transpose()
            {
                Ok(v) => v.unwrap_or([0u8; 32]),
                Err(e) => return (400, json!({"error": format!("invalid guardian_policy_root: {e}")})),
            };
            let ek_raw = match dir_val
                .get("ek_1024_b64")
                .and_then(Value::as_str)
                .ok_or_else(|| "missing ek_1024_b64".to_string())
                .and_then(|s| BASE64.decode(s).map_err(|e| e.to_string()))
            {
                Ok(b) if b.len() == MLKEM1024_EK_BYTES => b,
                _ => return (400, json!({"error": "invalid 1,568 B ek_1024_b64"})),
            };
            let ek_1024: [u8; MLKEM1024_EK_BYTES] = ek_raw.try_into().unwrap();
            let dir_entry = PrfDirectoryEntry {
                dir_id,
                pk_prf,
                ek_1024,
            };
            if let Err(e) = dir_entry.verify() {
                return (
                    400,
                    json!({"error": format!("recipient PrfDirectoryEntry verification failed: {e:?}")}),
                );
            }
            let recipient_owner_root = compute_owner_root(&pk_prf, &guardian_policy_root);

            // The payment and graduation paths share the same proof envelope,
            // ordered discovery pair and append logic. The escrow authorizes this
            // sweep through its registered nullifier and recipient below.
            let (req, pair) = match parse_relay_request(body, JoinSplitSettlement::LayerlessSpine) {
                Ok(parsed) => parsed,
                Err(e) => return e,
            };
            let JoinSplitRequest { depth, tier, stmt, proved, memo_hash, .. } = req;
            let (relayer_pk_bytes, daemon_pool_scope, min_tier, pool_depth) = {
                let st = state.lock().unwrap();
                (
                    st.relayer.pubkey().to_bytes(),
                    hex_decode_fixed::<32>(&st.cfg.pool_scope_hex).unwrap(),
                    st.min_tier,
                    st.cfg.pool_depth,
                )
            };
            if depth != pool_depth {
                return (
                    400,
                    json!({"error": format!("sweep joinsplit depth {depth} != pool_depth {pool_depth}")}),
                );
            }
            if tier.tag() < min_tier.tag() {
                return (
                    400,
                    json!({"error": format!("sweep joinsplit security_tier {tier:?} below daemon minimum {min_tier:?}")}),
                );
            }
            if stmt.pool_scope != daemon_pool_scope {
                return (400, json!({"error": "sweep joinsplit pool_scope does not match daemon pool_scope"}));
            }
            if stmt.public_withdraw_amount != 0 || stmt.relayer_fee != 0 {
                return (400, json!({"error": "WIBE graduation sweep must conserve full escrow value privately (public_withdraw_amount=0, relayer_fee=0)"}));
            }
            // Cryptographically bind `cm_out0` to an output note paying `recipient_owner_root` (`#4`)!
            let out0_raw = match body
                .get("out0_note_preimage_b64")
                .and_then(Value::as_str)
                .ok_or_else(|| "missing required out0_note_preimage_b64 binding swept output note to recipient_owner_root".to_string())
                .and_then(|s| BASE64.decode(s).map_err(|e| e.to_string()))
            {
                Ok(b) if b.len() == POOL5_NOTE_PREIMAGE_LEN => b,
                Ok(_) => return (400, json!({"error": "out0_note_preimage_b64 must decode to 135 bytes"})),
                Err(e) => return (400, json!({"error": e})),
            };
            let out0_note = match DrgPool5Note::from_preimage(out0_raw.as_slice().try_into().unwrap()) {
                Some(n) => n,
                None => return (400, json!({"error": "malformed out0 DRGPN5 note preimage"})),
            };
            if out0_note.commitment() != stmt.cm_out0 {
                return (400, json!({"error": "out0_note_preimage commitment does not match joinsplit cm_out0"}));
            }
            if out0_note.owner_root != recipient_owner_root {
                return (400, json!({"error": "swept out0 note does not pay recipient_directory_entry owner_root"}));
            }

            let relayer_terms = Pool5JoinSplitRelayerTerms {
                recipient: [0u8; 32],
                relayer: relayer_pk_bytes,
                relayer_fee: stmt.relayer_fee,
                public_withdraw_amount: stmt.public_withdraw_amount,
                target_chain_scope: daemon_pool_scope,
                memo_hash,
            };
            if relayer_terms.binding() != stmt.relayer_recipient_binding {
                return (400, json!({"error": "sweep relayer_recipient_binding mismatch"}));
            }
            if let Err(e) = verify_pool5_joinsplit(depth, &stmt, &relayer_terms, min_tier, &proved) {
                return (
                    400,
                    json!({"error": format!("Pool5JoinSplit sweep verification failed: {e:?}")}),
                );
            }

            // 3. Cryptographically bind the verified JoinSplit to `escrow_id`'s EXACT escrow nullifier,
            //    escrow asset, and escrow amount (`#4`), optionally settle on-chain via Layerless Spine,
            //    and register directly into `ObliviousDirectory`!
            let mut st = state.lock().unwrap();
            let escrow_pos = match st
                .ledger
                .wibe_escrows
                .iter()
                .position(|e| e.escrow_id_hex == escrow_id_hex)
            {
                Some(idx) => idx,
                None => return (404, json!({"error": "unknown WIBE escrow_id"})),
            };
            let escrow_rec = st.ledger.wibe_escrows[escrow_pos].clone();
            if escrow_rec.claimed {
                return (409, json!({"error": "WIBE escrow already claimed"}));
            }
            let expected_escrow_nf = match hex_decode_fixed::<32>(&escrow_rec.expected_escrow_nf_hex) {
                Ok(v) => v,
                Err(_) => return (500, json!({"error": "escrow missing expected_escrow_nf binding"})),
            };
            if stmt.nf0 != expected_escrow_nf && stmt.nf1 != expected_escrow_nf {
                return (
                    400,
                    json!({"error": "JoinSplit does not consume this escrow_id's cryptographic escrow nullifier (unrelated JoinSplit rejected)"}),
                );
            }
            let expected_asset_mint = match hex_decode_fixed::<32>(&escrow_rec.escrow_asset_mint_hex) {
                Ok(v) => v,
                Err(_) => return (500, json!({"error": "escrow missing escrow_asset_mint binding"})),
            };
            if out0_note.asset_id != expected_asset_mint || out0_note.amount != escrow_rec.amount {
                return (
                    400,
                    json!({"error": "swept out0 note asset or amount does not match locked escrow"}),
                );
            }
            // The escrow note was deposited into `DRGPOOL5`, and the sweep settles off it: refuse a
            // nullifier spent on any route or already holding a `DRGPOOL5` nullifier PDA.
            if !st.known_roots.contains(&stmt.pool_root) {
                return (400, json!({"error": "joinsplit pool_root unknown"}));
            }
            if let Err(e) = st.check_inputs_unspent([stmt.nf0, stmt.nf1], LeafTree::Pool5L1, false) {
                return e;
            }

            // When `submit_wibe_onchain` is true, confirm the actual Layerless Spine transition
            // BEFORE modifying the local mirror (`#4`)!
            let mut onchain_tx_sig: Option<String> = None;
            if st.submit_wibe_onchain {
                let post_agent = keccak256_parts(&[
                    b"DRGPOOL5/WIBE-SWEEP/v1",
                    &stmt.cm_out0,
                    &stmt.cm_out1,
                    &memo_hash,
                ]);
                let objects = spine_joinsplit_objects(proved.vk_digest, stmt.nf0, stmt.nf1, post_agent);
                match assert_spine_block(&mut st, &objects, "WIBE sweep") {
                    Ok(sig) => {
                        st.record_tx(&sig, "wibe_sweep_and_graduate");
                        onchain_tx_sig = Some(sig);
                    }
                    Err(e) => return e,
                }
            }

            let gate_id_bytes = match hex_decode_fixed::<32>(&escrow_rec.gate_id_hex) {
                Ok(v) => v,
                Err(_) => return (500, json!({"error": "corrupt escrow gate_id"})),
            };
            // Construct a valid intro SURB + `NamingRecord` and register directly into `ObliviousDirectory`!
            let intro_surb_bytes = match st.onion_ingress.setup_client_circuit(1, 1, 1024) {
                Ok(c) => {
                    let (env, _) = c.build_affine_surb_envelope(
                        AffineSurbMode::SingleMac,
                        1,
                        ONION_MAX_REPLY_PAYLOAD_LEN,
                    );
                    env.to_bytes()
                }
                Err(e) => return (500, json!({"error": format!("build graduation intro SURB failed: {e:?}")})),
            };
            let lease_era = st.ledger.spine_tip_height + 1;
            let naming_rec = NamingRecord {
                ek_mlkem1024: ek_1024,
                pk_prf,
                onion_intro_surb: intro_surb_bytes,
                onion_surb_mode: AffineSurbMode::SingleMac,
                owner_cap_commit: guardian_policy_root,
                lease_era,
                record_seq: 0,
            };

            let mirror_snap = st.snapshot_mirror();
            let dir_snap = st.oblivious_dir.clone();

            // The sweep settles through `ASSERT_SPINE_TIP`, never `DRGPOOL5`, so its outputs belong
            // to the spine tree (also when on-chain submission is disabled: nothing reaches
            // `DRGPOOL5` then either).
            let commit_res = (|| -> Result<(u32, u32, [u8; 32], u64, [u8; 32]), String> {
                let (idx0, idx1, spine_root) = st.append_discovery_pair(
                    LeafTree::LayerlessSpine, &stmt, pair, onchain_tx_sig.as_deref().unwrap_or_default(),
                )?;
                let (dir_slot, dir_root) = st
                    .oblivious_dir
                    .register_wibe_graduated(
                        &gate_id_bytes,
                        recipient_owner_root,
                        &naming_rec,
                        expected_escrow_nf,
                    )
                    .map_err(|e| format!("ObliviousDirectory::register_wibe_graduated: {e:?}"))?;
                st.mark_cross_layer_l1_spent(stmt.nf0, "wibe_sweep_and_graduate");
                st.mark_cross_layer_l1_spent(stmt.nf1, "wibe_sweep_and_graduate");
                st.ledger.wibe_escrows[escrow_pos].claimed = true;
                st.ledger.wibe_escrows[escrow_pos].claimed_leaf_indices = vec![idx0, idx1];
                st.ledger.wibe_graduations.push(PersistedWibeGraduation {
                    gate_id_hex: escrow_rec.gate_id_hex.clone(),
                    owner_root_hex: hex_encode(&recipient_owner_root),
                    pk_prf_hex: hex_encode(&pk_prf),
                    ek_1024_b64: BASE64.encode(ek_1024),
                    guardian_policy_root_hex: hex_encode(&guardian_policy_root),
                    escrow_nullifier_hex: hex_encode(&expected_escrow_nf),
                    lease_era,
                });
                st.save_ledger()?;
                Ok((idx0, idx1, spine_root, dir_slot, dir_root.root_digest))
            })();
            match commit_res {
                Ok((idx0, idx1, spine_root, dir_slot, dir_root_digest)) => (
                    200,
                    json!({
                        "action": "sweep_and_graduate",
                        "swept": true,
                        "graduated": true,
                        "escrow_id": escrow_id_hex,
                        "gate_id": escrow_rec.gate_id_hex,
                        "dir_id": hex_encode(&dir_id),
                        "owner_root": hex_encode(&recipient_owner_root),
                        "oblivious_directory_slot": dir_slot,
                        "oblivious_directory_root": hex_encode(&dir_root_digest),
                        "output_tree": LeafTree::LayerlessSpine.as_str(),
                        "out0_leaf_index": idx0.to_string(),
                        "out1_leaf_index": idx1.to_string(),
                        "output_tree_root": hex_encode(&spine_root),
                        "tx_signature": onchain_tx_sig,
                        "subsequent_send_mode": "DRGDISC2_0_COHORT_2126B",
                    }),
                ),
                Err(e) => {
                    st.restore_mirror(mirror_snap);
                    st.oblivious_dir = dir_snap;
                    (500, json!({"error": format!("atomic sweep_and_graduate failed: {e}")}))
                }
            }
        }
        other => (
            400,
            json!({"error": format!("unsupported WIBE claim action '{other}' (expected extract_blinded_shares or sweep_and_graduate)")}),
        ),
    }
}

/// `POST /v1/rabe/memo`: validate, deduplicate, cap, and store a Zero-PKG `< 4 KB` `DRGRABE1`
/// multi-slot policy KEM envelope.
fn handle_rabe_memo(state: &Arc<Mutex<DaemonState>>, body: &Value) -> (u16, Value) {
    let b64 = match body.get("rabe1_memo_b64").and_then(Value::as_str) {
        Some(v) => v,
        None => return (400, json!({"error": "missing rabe1_memo_b64"})),
    };
    // Reject impossible base64 lengths BEFORE allocation/decoding!
    if b64.is_empty() || b64.len() > MAX_RABE_B64_CHARS {
        return (
            413,
            json!({"error": format!("rabe1_memo_b64 length {} exceeds hard cap {MAX_RABE_B64_CHARS}", b64.len())}),
        );
    }
    let raw = match BASE64.decode(b64) {
        Ok(b) => b,
        Err(e) => return (400, json!({"error": format!("invalid rabe1_memo_b64: {e}")})),
    };
    if raw.len() > 4_096 {
        return (413, json!({"error": "DRGRABE1 envelope exceeds 4,096 B ceiling"}));
    }
    let env = match AuthmeshRabe1Envelope::decode(&raw) {
        Ok(e) => e,
        Err(e) => return (400, json!({"error": format!("invalid DRGRABE1 envelope: {e:?}")})),
    };
    let mut digest = [0u8; 32];
    turboshake256(&raw, 0x1F, &mut digest);
    let digest_hex = hex_encode(&digest);

    let mut st = state.lock().unwrap();
    if st.ledger.drgrabe1_digests_hex.iter().any(|d| d == &digest_hex) {
        return (409, json!({"error": "duplicate DRGRABE1 envelope rejected"}));
    }
    if st.ledger.drgrabe1_memos_b64.len() >= MAX_RABE_MEMOS {
        return (
            429,
            json!({"error": format!("DRGRABE1 storage quota reached ({MAX_RABE_MEMOS} envelopes)")}),
        );
    }
    let idx = st.ledger.drgrabe1_memos_b64.len();
    st.ledger.drgrabe1_memos_b64.push(b64.to_string());
    st.ledger.drgrabe1_digests_hex.push(digest_hex);
    if let Err(e) = st.save_ledger() {
        st.ledger.drgrabe1_memos_b64.pop();
        st.ledger.drgrabe1_digests_hex.pop();
        return (500, json!({"error": format!("failed to persist DRGRABE1 memo: {e}")}));
    }
    (
        200,
        json!({
            "ok": true,
            "format": "DRGRABE1",
            "index": idx,
            "policy_id": hex_encode(&env.policy_id),
            "slot_count": env.slots.len(),
            "wire_bytes": raw.len(),
            "has_wibe_fallback": (env.flags & RABE1_FLAG_HAS_WIBE_FALLBACK) != 0,
        }),
    )
}

// -------------------------------------------------------------------------------------------------
// HTTP/1.1 Server Loop (Bounded Header Reads, Concurrency Cap, Scoped CORS)
// -------------------------------------------------------------------------------------------------

struct ConnGuard;
impl Drop for ConnGuard {
    fn drop(&mut self) {
        ACTIVE_HTTP_CONNS.fetch_sub(1, Ordering::AcqRel);
    }
}

fn read_bounded_line<R: BufRead>(reader: &mut R, max_bytes: usize) -> Result<Option<String>, &'static str> {
    let mut buf = Vec::new();
    let n = reader
        .take((max_bytes + 1) as u64)
        .read_until(b'\n', &mut buf)
        .map_err(|_| "IO error reading HTTP line")?;
    if n == 0 {
        return Ok(None);
    }
    if buf.len() > max_bytes {
        return Err("HTTP request or header line exceeds maximum allowed length");
    }
    let s = String::from_utf8(buf).map_err(|_| "non-UTF8 HTTP header line")?;
    Ok(Some(s))
}

fn write_http_json(stream: &mut TcpStream, status: u16, allowed_origin: &str, body: &Value) {
    let reason = match status {
        200 => "OK",
        204 => "No Content",
        400 => "Bad Request",
        403 => "Forbidden",
        404 => "Not Found",
        405 => "Method Not Allowed",
        409 => "Conflict",
        413 => "Payload Too Large",
        429 => "Too Many Requests",
        431 => "Request Header Fields Too Large",
        502 => "Bad Gateway",
        503 => "Service Unavailable",
        _ => "Internal Server Error",
    };
    let payload = if status == 204 {
        Vec::new()
    } else {
        serde_json::to_vec(body).unwrap_or_else(|_| b"{\"error\":\"json encode\"}".to_vec())
    };
    let header = format!(
        "HTTP/1.1 {status} {reason}\r\n\
         Access-Control-Allow-Origin: {allowed_origin}\r\n\
         Vary: Origin\r\n\
         Access-Control-Allow-Methods: GET, POST, OPTIONS\r\n\
         Access-Control-Allow-Headers: Content-Type, Accept, Authorization\r\n\
         Cache-Control: no-store\r\n\
         Content-Type: application/json\r\n\
         Content-Length: {}\r\n\
         Connection: close\r\n\r\n",
        payload.len()
    );
    let _ = stream.write_all(header.as_bytes());
    if !payload.is_empty() {
        let _ = stream.write_all(&payload);
    }
    let _ = stream.flush();
}

/// Authoritative Law #1 Lean-emitted `SLBC` circuit for `POST /v1/flappy/bounty`
/// (`Dreggference.FlappyRunSlabEmit`).
const FLAPPY_RUN_V1_SLBC: &[u8] =
    include_bytes!("../../../../flappy-dreggon/wasm/descriptors/flappy_run_v1.slbc");
const FLAPPY_FDRP_MAGIC: &[u8; 8] = b"FDRP0002";
const FLAPPY_MAX_PROOF_BYTES: usize = 512 * 1024;

fn flappy_run_slbc_circuit() -> &'static LoadedSlabCircuit {
    static CIRC: OnceLock<LoadedSlabCircuit> = OnceLock::new();
    CIRC.get_or_init(|| {
        LoadedSlabCircuit::from_slbc_bytes(FLAPPY_RUN_V1_SLBC)
            .expect("Lean-emitted flappy_run_v1.slbc decodes cleanly")
    })
}

fn hex_decode_vec_bounded(raw: &str, max_bytes: usize) -> Result<Vec<u8>, String> {
    let s = raw.trim().strip_prefix("0x").unwrap_or(raw.trim());
    if s.len() % 2 != 0 {
        return Err("odd-length hex string".into());
    }
    let n = s.len() / 2;
    if n > max_bytes {
        return Err(format!("hex payload exceeds max {max_bytes} bytes"));
    }
    let b = s.as_bytes();
    let hex_val = |c: u8| -> Result<u8, String> {
        match c {
            b'0'..=b'9' => Ok(c - b'0'),
            b'a'..=b'f' => Ok(c - b'a' + 10),
            b'A'..=b'F' => Ok(c - b'A' + 10),
            _ => Err(format!("invalid hex char 0x{c:02x}")),
        }
    };
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push((hex_val(b[2 * i])? << 4) | hex_val(b[2 * i + 1])?);
    }
    Ok(out)
}

struct DecodedFlappyRunProof {
    profile: MicroVoleithProfile,
    dungeon_merkle_root: [u8; 32],
    input_tape_commit: [u8; 32],
    causal_vole_root: [u8; 32],
    bitmap_high_water: u64,
    bitmap_tail: [u64; 8],
    final_score: u32,
    ticks: u64,
    crystals: u32,
    portals: u32,
    cleared: bool,
    bounty_enabled: bool,
    bounty_claimable: bool,
    bounty_amount: u64,
    winner_owner_root: [u8; 32],
    bounty_app_tag: [u8; 32],
    bounty_note_commitment: [u8; 32],
    prover_pk_commit: [u8; 32],
    run_attestation_digest: [u8; 32],
    proof: MicroVoleithProof,
    proof_bytes_len: usize,
}

fn decode_flappy_fdrp0002(bytes: &[u8]) -> Result<DecodedFlappyRunProof, String> {
    let mut pos = 0usize;
    let take = |pos: &mut usize, n: usize| -> Result<&[u8], String> {
        if bytes.len().saturating_sub(*pos) < n {
            return Err("truncated FDRP0002 proof".into());
        }
        let s = &bytes[*pos..*pos + n];
        *pos += n;
        Ok(s)
    };
    if take(&mut pos, 8)? != FLAPPY_FDRP_MAGIC {
        return Err("bad FDRP0002 magic".into());
    }
    let profile = MicroVoleithProfile::from_id(take(&mut pos, 1)?[0])
        .ok_or_else(|| "invalid MicroVoleith profile".to_string())?;
    let take32 = |pos: &mut usize| -> Result<[u8; 32], String> {
        take(pos, 32)?
            .try_into()
            .map_err(|_| "bad 32B field".to_string())
    };
    let take_u64 = |pos: &mut usize| -> Result<u64, String> {
        Ok(u64::from_le_bytes(
            take(pos, 8)?
                .try_into()
                .map_err(|_| "bad u64".to_string())?,
        ))
    };
    let take_u32 = |pos: &mut usize| -> Result<u32, String> {
        Ok(u32::from_le_bytes(
            take(pos, 4)?
                .try_into()
                .map_err(|_| "bad u32".to_string())?,
        ))
    };
    let take_bool = |pos: &mut usize| -> Result<bool, String> {
        match take(pos, 1)?[0] {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err("invalid boolean flag".into()),
        }
    };

    let dungeon_merkle_root = take32(&mut pos)?;
    let input_tape_commit = take32(&mut pos)?;
    let causal_vole_root = take32(&mut pos)?;
    let bitmap_high_water = take_u64(&mut pos)?;
    let mut bitmap_tail = [0u64; 8];
    for slot in &mut bitmap_tail {
        *slot = take_u64(&mut pos)?;
    }
    let final_score = take_u32(&mut pos)?;
    let ticks = take_u64(&mut pos)?;
    let crystals = take_u32(&mut pos)?;
    let portals = take_u32(&mut pos)?;
    let cleared = take_bool(&mut pos)?;
    let bounty_enabled = take_bool(&mut pos)?;
    let bounty_claimable = take_bool(&mut pos)?;
    let bounty_amount = take_u64(&mut pos)?;
    let winner_owner_root = take32(&mut pos)?;
    let bounty_app_tag = take32(&mut pos)?;
    let bounty_note_commitment = take32(&mut pos)?;
    let prover_pk_commit = take32(&mut pos)?;
    let run_attestation_digest = take32(&mut pos)?;
    let proof_len = take_u32(&mut pos)? as usize;
    if proof_len == 0 || proof_len > FLAPPY_MAX_PROOF_BYTES || bytes.len() - pos != proof_len {
        return Err("invalid inner MicroVoleithProof length".into());
    }
    let proof_slice = take(&mut pos, proof_len)?;
    let proof = MicroVoleithProof::from_bytes(proof_slice)
        .ok_or_else(|| "malformed MicroVoleithProof wire bytes".to_string())?;
    Ok(DecodedFlappyRunProof {
        profile,
        dungeon_merkle_root,
        input_tape_commit,
        causal_vole_root,
        bitmap_high_water,
        bitmap_tail,
        final_score,
        ticks,
        crystals,
        portals,
        cleared,
        bounty_enabled,
        bounty_claimable,
        bounty_amount,
        winner_owner_root,
        bounty_app_tag,
        bounty_note_commitment,
        prover_pk_commit,
        run_attestation_digest,
        proof,
        proof_bytes_len: proof_len,
    })
}

fn verify_flappy_fdrp0002_proof(
    decoded: &DecodedFlappyRunProof,
) -> Result<(f64, [f64; 3], [u8; 32]), String> {
    let circ = flappy_run_slbc_circuit();
    let le64 = |b: &[u8]| u64::from_le_bytes(b.try_into().unwrap());
    let mut pub_io = [0u64; 35];
    for i in 0..4 {
        pub_io[i] = le64(&decoded.dungeon_merkle_root[8 * i..8 * i + 8]);
        pub_io[4 + i] = le64(&decoded.input_tape_commit[8 * i..8 * i + 8]);
        pub_io[8 + i] = le64(&decoded.causal_vole_root[8 * i..8 * i + 8]);
        pub_io[12 + i] = le64(&decoded.bounty_app_tag[8 * i..8 * i + 8]);
        pub_io[16 + i] = le64(&decoded.winner_owner_root[8 * i..8 * i + 8]);
        pub_io[20 + i] = le64(&decoded.prover_pk_commit[8 * i..8 * i + 8]);
        pub_io[24 + i] = le64(&decoded.run_attestation_digest[8 * i..8 * i + 8]);
    }
    pub_io[28] = decoded.final_score as u64;
    pub_io[29] = decoded.ticks;
    pub_io[30] = (decoded.crystals as u64) | ((decoded.portals as u64) << 32);
    pub_io[31] = decoded.bounty_amount;
    pub_io[32] = u64::from(decoded.cleared);
    pub_io[33] = u64::from(decoded.bounty_enabled);
    pub_io[34] = u64::from(decoded.bounty_claimable);

    let mut ctx = Vec::with_capacity(384);
    ctx.extend_from_slice(b"FLAPPY_DREGGON/RUN_SEAL/v2");
    ctx.extend_from_slice(&decoded.dungeon_merkle_root);
    ctx.extend_from_slice(&decoded.input_tape_commit);
    ctx.extend_from_slice(&decoded.causal_vole_root);
    ctx.extend_from_slice(&decoded.bitmap_high_water.to_le_bytes());
    for &w in &decoded.bitmap_tail {
        ctx.extend_from_slice(&w.to_le_bytes());
    }
    ctx.extend_from_slice(&decoded.final_score.to_le_bytes());
    ctx.extend_from_slice(&decoded.ticks.to_le_bytes());
    ctx.extend_from_slice(&decoded.crystals.to_le_bytes());
    ctx.extend_from_slice(&decoded.portals.to_le_bytes());
    ctx.push(u8::from(decoded.cleared));
    ctx.push(u8::from(decoded.bounty_enabled));
    ctx.push(u8::from(decoded.bounty_claimable));
    ctx.extend_from_slice(&decoded.bounty_amount.to_le_bytes());
    ctx.extend_from_slice(&decoded.winner_owner_root);
    ctx.extend_from_slice(&decoded.bounty_app_tag);
    ctx.extend_from_slice(&decoded.bounty_note_commitment);
    ctx.extend_from_slice(&decoded.prover_pk_commit);
    ctx.extend_from_slice(&decoded.run_attestation_digest);

    MicroVoleithProver::verify_slab_circuit(decoded.profile, circ, &pub_io, &ctx, &decoded.proof)
        .map_err(|e| format!("Lean-SLBC MicroVoleith verification failed: {e:?}"))?;

    let mut nf_in = Vec::with_capacity(28 + 128);
    nf_in.extend_from_slice(b"FLAPPY_DREGGON/BOUNTY_NF/v1");
    nf_in.extend_from_slice(&decoded.bounty_app_tag);
    nf_in.extend_from_slice(&decoded.dungeon_merkle_root);
    nf_in.extend_from_slice(&decoded.input_tape_commit);
    nf_in.extend_from_slice(&decoded.run_attestation_digest);
    let mut nf = [0u8; 32];
    turboshake256(&nf_in, 0x1F, &mut nf);

    let sys = circ.word_system();
    let total_rows = sys.flat_num_rows() + pub_io.len();
    let qrom_bits = decoded.profile.qrom_bits(sys.word_count, total_rows);
    let rbr_bits = decoded.profile.rbr_bits(sys.word_count, total_rows);
    Ok((qrom_bits, rbr_bits, nf))
}

/// `POST /v1/flappy/bounty` (`W5_10 #36`, `FD-01`, `FD-04`):
/// - `action = "create_escrow"`: register a funded Flappy DREGGon bounty escrow anchored to
///   `(escrow_id_hex, dungeon_root_hex, prover_pk_commit_hex, bounty_amount)`.
/// - `action = "claim"` (or default when `proof_hex` is supplied): verify a portable `FDRP0002`
///   Lean-SLBC `MicroVoleith` proof against the funded escrow, enforce replay-preventing
///   `bounty_nullifier`, persist settlement, and return confirmation!
fn handle_flappy_bounty(state: &Arc<Mutex<DaemonState>>, body: &Value) -> (u16, Value) {
    let action = body
        .get("action")
        .and_then(|v| v.as_str())
        .unwrap_or_else(|| {
            if body.get("proof_hex").is_some() {
                "claim"
            } else {
                "create_escrow"
            }
        });

    if action == "create_escrow" {
        let escrow_hex = match body.get("escrow_id_hex").and_then(|v| v.as_str()) {
            Some(s) => s.trim().to_ascii_lowercase(),
            None => return (400, json!({"error": "missing escrow_id_hex"})),
        };
        let dungeon_hex = match body.get("dungeon_root_hex").and_then(|v| v.as_str()) {
            Some(s) => s.trim().to_ascii_lowercase(),
            None => return (400, json!({"error": "missing dungeon_root_hex"})),
        };
        if hex_decode_fixed::<32>(&escrow_hex).is_err()
            || hex_decode_fixed::<32>(&dungeon_hex).is_err()
        {
            return (400, json!({"error": "escrow_id_hex and dungeon_root_hex must be 32-byte hex"}));
        }
        let pk_hex = body
            .get("prover_pk_commit_hex")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .trim()
            .to_ascii_lowercase();
        if !pk_hex.is_empty() && hex_decode_fixed::<32>(&pk_hex).is_err() {
            return (400, json!({"error": "prover_pk_commit_hex must be 32-byte hex when present"}));
        }
        let bounty_amount = match body
            .get("bounty_amount_str")
            .and_then(|v| v.as_str())
            .and_then(|s| s.parse::<u64>().ok())
            .or_else(|| body.get("bounty_amount").and_then(|v| v.as_u64()))
        {
            Some(a) if a > 0 => a,
            _ => return (400, json!({"error": "bounty_amount must be a positive u64"})),
        };
        let mut st = state.lock().unwrap();
        if st
            .ledger
            .flappy_bounties
            .iter()
            .any(|e| e.escrow_id_hex == escrow_hex)
        {
            return (409, json!({"error": "flappy bounty escrow_id already registered"}));
        }
        st.ledger.flappy_bounties.push(PersistedFlappyBountyEscrow {
            escrow_id_hex: escrow_hex.clone(),
            dungeon_root_hex: dungeon_hex.clone(),
            prover_pk_commit_hex: pk_hex,
            bounty_amount,
            claimed: false,
            claim_tx_id: None,
            bounty_nullifier_hex: None,
        });
        if let Err(e) = st.save_ledger() {
            st.ledger.flappy_bounties.pop();
            return (500, json!({"error": format!("persist flappy escrow failed: {e}")}));
        }
        return (
            200,
            json!({
                "registered": true,
                "escrow_id_hex": escrow_hex,
                "dungeon_root_hex": dungeon_hex,
                "bounty_amount": bounty_amount,
                "bounty_amount_str": bounty_amount.to_string(),
            }),
        );
    }

    if action != "claim" {
        return (400, json!({"error": format!("unsupported flappy bounty action '{action}'")}));
    }

    let proof_hex = match body.get("proof_hex").and_then(|v| v.as_str()) {
        Some(s) => s,
        None => return (400, json!({"error": "missing proof_hex"})),
    };
    let raw_wire = match hex_decode_vec_bounded(proof_hex, FLAPPY_MAX_PROOF_BYTES + 1024) {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": format!("bad proof_hex: {e}")})),
    };
    let decoded = match decode_flappy_fdrp0002(&raw_wire) {
        Ok(d) => d,
        Err(e) => return (400, json!({"error": format!("invalid FDRP0002 wire proof: {e}")})),
    };
    let escrow_id_hex = body
        .get("escrow_id_hex")
        .and_then(|v| v.as_str())
        .map(|s| s.trim().to_ascii_lowercase())
        .unwrap_or_else(|| hex_encode(&decoded.bounty_app_tag));
    let expected_escrow_id = match hex_decode_fixed::<32>(&escrow_id_hex) {
        Ok(id) => id,
        Err(e) => return (400, json!({"error": format!("bad escrow_id_hex: {e}")})),
    };
    if decoded.bounty_app_tag != expected_escrow_id {
        return (400, json!({"error": "proof bounty_app_tag does not match requested escrow_id_hex"}));
    }
    if !decoded.cleared
        || !decoded.bounty_enabled
        || !decoded.bounty_claimable
        || decoded.ticks == 0
        || decoded.bounty_amount == 0
    {
        return (400, json!({"error": "proof does not satisfy cleared & claimable bounty policy"}));
    }

    let (exp_dungeon_root, exp_pk_opt, exp_amount) = {
        let st = state.lock().unwrap();
        let Some(escrow) = st
            .ledger
            .flappy_bounties
            .iter()
            .find(|e| e.escrow_id_hex == escrow_id_hex)
        else {
            return (404, json!({"error": "unknown or unfunded flappy bounty escrow"}));
        };
        if escrow.claimed {
            return (409, json!({"error": "flappy bounty escrow already claimed"}));
        }
        let d_root = match hex_decode_fixed::<32>(&escrow.dungeon_root_hex) {
            Ok(r) => r,
            Err(_) => return (500, json!({"error": "corrupt persisted escrow dungeon_root_hex"})),
        };
        let pk_opt = if escrow.prover_pk_commit_hex.is_empty() {
            None
        } else {
            match hex_decode_fixed::<32>(&escrow.prover_pk_commit_hex) {
                Ok(p) => Some(p),
                Err(_) => return (500, json!({"error": "corrupt persisted prover_pk_commit_hex"})),
            }
        };
        (d_root, pk_opt, escrow.bounty_amount)
    };

    if decoded.dungeon_merkle_root != exp_dungeon_root {
        return (400, json!({"error": "proof dungeon_merkle_root does not match funded escrow"}));
    }
    if let Some(exp_pk) = exp_pk_opt {
        if decoded.prover_pk_commit != exp_pk {
            return (400, json!({"error": "proof prover_pk_commit does not match funded escrow"}));
        }
    }
    if decoded.bounty_amount != exp_amount {
        return (400, json!({"error": "proof bounty_amount does not match funded escrow"}));
    }

    let (qrom_bits, rbr_bits, bounty_nf) = match verify_flappy_fdrp0002_proof(&decoded) {
        Ok(res) => res,
        Err(e) => return (400, json!({"error": e})),
    };
    let nf_hex = hex_encode(&bounty_nf);

    let mut st = state.lock().unwrap();
    if st.spent_nullifiers.contains(&bounty_nf)
        || st
            .ledger
            .flappy_claimed_nullifiers_hex
            .iter()
            .any(|x| x == &nf_hex)
    {
        return (409, json!({"error": "bounty nullifier already spent (replay rejected)"}));
    }
    let Some(escrow_idx) = st
        .ledger
        .flappy_bounties
        .iter()
        .position(|e| e.escrow_id_hex == escrow_id_hex)
    else {
        return (404, json!({"error": "flappy bounty escrow missing"}));
    };
    if st.ledger.flappy_bounties[escrow_idx].claimed {
        return (409, json!({"error": "flappy bounty escrow already claimed"}));
    }

    let claim_tx_id = format!("flappy_bounty_{}", &nf_hex[..16]);
    st.ledger.flappy_bounties[escrow_idx].claimed = true;
    st.ledger.flappy_bounties[escrow_idx].claim_tx_id = Some(claim_tx_id.clone());
    st.ledger.flappy_bounties[escrow_idx].bounty_nullifier_hex = Some(nf_hex.clone());
    st.ledger.flappy_claimed_nullifiers_hex.push(nf_hex.clone());
    st.spent_nullifiers.insert(bounty_nf);
    st.ledger.spent_nullifiers_hex.push(nf_hex.clone());

    if let Err(e) = st.save_ledger() {
        st.ledger.flappy_bounties[escrow_idx].claimed = false;
        st.ledger.flappy_bounties[escrow_idx].claim_tx_id = None;
        st.ledger.flappy_bounties[escrow_idx].bounty_nullifier_hex = None;
        st.ledger.flappy_claimed_nullifiers_hex.pop();
        st.spent_nullifiers.remove(&bounty_nf);
        st.ledger.spent_nullifiers_hex.pop();
        return (500, json!({"error": format!("persist flappy claim failed: {e}")}));
    }

    (
        200,
        json!({
            "claimed": true,
            "claim_tx_id": claim_tx_id,
            "escrow_id_hex": escrow_id_hex,
            "bounty_nullifier_hex": nf_hex,
            "bounty_amount": decoded.bounty_amount,
            "bounty_amount_str": decoded.bounty_amount.to_string(),
            "final_score": decoded.final_score,
            "ticks": decoded.ticks,
            "proof_bytes": decoded.proof_bytes_len,
            "qrom_bits": qrom_bits,
            "rbr_bits": rbr_bits,
        }),
    )
}

fn handle_connection(mut stream: TcpStream, state: Arc<Mutex<DaemonState>>) {
    let allowed_origin = {
        let st = state.lock().unwrap();
        st.allowed_origin.clone()
    };
    let _ = stream.set_read_timeout(Some(Duration::from_secs(30)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(180)));
    let mut reader = BufReader::new(match stream.try_clone() {
        Ok(s) => s,
        Err(_) => return,
    });
    let request_line = match read_bounded_line(&mut reader, MAX_HTTP_LINE_BYTES) {
        Ok(Some(l)) => l,
        Ok(None) => return,
        Err(msg) => {
            write_http_json(&mut stream, 431, &allowed_origin, &json!({"error": msg}));
            return;
        }
    };
    let parts: Vec<&str> = request_line.split_whitespace().collect();
    if parts.len() < 2 {
        write_http_json(&mut stream, 400, &allowed_origin, &json!({"error": "malformed HTTP request"}));
        return;
    }
    let method = parts[0];
    let target = parts[1];
    let mut content_len: usize = 0;
    let mut auth_header: Option<String> = None;
    let mut header_count = 0usize;
    loop {
        let line = match read_bounded_line(&mut reader, MAX_HTTP_HEADER_BYTES) {
            Ok(Some(l)) => l,
            Ok(None) => break,
            Err(msg) => {
                write_http_json(&mut stream, 431, &allowed_origin, &json!({"error": msg}));
                return;
            }
        };
        let trimmed = line.trim();
        if trimmed.is_empty() {
            break;
        }
        header_count += 1;
        if header_count > MAX_HTTP_HEADERS {
            write_http_json(
                &mut stream,
                431,
                &allowed_origin,
                &json!({"error": "too many HTTP headers"}),
            );
            return;
        }
        if let Some((k, v)) = trimmed.split_once(':') {
            if k.eq_ignore_ascii_case("content-length") {
                match v.trim().parse::<usize>() {
                    Ok(n) => content_len = n,
                    Err(_) => {
                        write_http_json(&mut stream, 400, &allowed_origin, &json!({"error": "invalid Content-Length"}));
                        return;
                    }
                }
            } else if k.eq_ignore_ascii_case("authorization") {
                auth_header = Some(v.trim().to_string());
            }
        }
    }
    if method == "OPTIONS" {
        write_http_json(&mut stream, 204, &allowed_origin, &Value::Null);
        return;
    }
    if content_len > MAX_HTTP_BODY {
        write_http_json(&mut stream, 413, &allowed_origin, &json!({"error": "request body exceeds 16 MiB"}));
        return;
    }
    let mut raw_body = vec![0u8; content_len];
    if content_len > 0 && reader.read_exact(&mut raw_body).is_err() {
        write_http_json(&mut stream, 400, &allowed_origin, &json!({"error": "truncated request body"}));
        return;
    }

    let (path, query) = target.split_once('?').unwrap_or((target, ""));
    let (status, resp) = match (method, path) {
        ("GET", "/health") => (200, json!({"ok": true, "network": "solana-devnet"})),
        ("GET", "/v1/status") => handle_status(&state),
        ("GET", "/v1/sync") => {
            let after = query
                .split('&')
                .find_map(|kv| kv.strip_prefix("after="))
                .and_then(|v| v.parse::<usize>().ok())
                .unwrap_or(0);
            let limit = query
                .split('&')
                .find_map(|kv| kv.strip_prefix("limit="))
                .and_then(|v| v.parse::<usize>().ok())
                .unwrap_or(DEFAULT_SYNC_PAGE_LIMIT);
            handle_sync(&state, after, limit)
        }
        ("GET", p) if p.starts_with("/v1/receipt/") => {
            let token = &p["/v1/receipt/".len()..];
            let st = state.lock().unwrap();
            match st.receipt_pickup_cache.get(token) {
                Some(v) => (200, v.clone()),
                None => (404, json!({"error": "unknown or expired receipt pickup token"})),
            }
        }
        ("POST", "/v1/devnet/faucet")
        | ("POST", "/v1/intent/swap")
        | ("POST", "/v1/relay/joinsplit")
        | ("POST", "/v1/payword/open")
        | ("POST", "/v1/payword/inference")
        | ("POST", "/v1/wibe/deposit")
        | ("POST", "/v1/wibe/claim")
        | ("POST", "/v1/rabe/memo")
        | ("POST", "/v1/fiat/escrow")
        | ("POST", "/v1/admin/sanction")
        | ("POST", "/v1/onion/submit")
        | ("POST", "/v1/flappy/bounty") => match serde_json::from_slice::<Value>(&raw_body) {
            Ok(body) => match path {
                "/v1/devnet/faucet" => handle_faucet(&state, &body),
                "/v1/intent/swap" => handle_intent_swap(&state, &body),
                "/v1/relay/joinsplit" => handle_relay_joinsplit(&state, &body),
                "/v1/payword/open" => handle_payword_open(&state, &body),
                "/v1/payword/inference" => handle_payword_inference(&state, &body),
                "/v1/wibe/deposit" => handle_wibe_deposit(&state, &body),
                "/v1/wibe/claim" => handle_wibe_claim(&state, &body),
                "/v1/rabe/memo" => handle_rabe_memo(&state, &body),
                "/v1/fiat/escrow" => handle_fiat_escrow(&state, &body),
                "/v1/admin/sanction" => handle_admin_sanction(&state, auth_header.as_deref(), &body),
                "/v1/onion/submit" => handle_onion_submit(&state, &body),
                "/v1/flappy/bounty" => handle_flappy_bounty(&state, &body),
                _ => unreachable!(),
            },
            Err(e) => (400, json!({"error": format!("invalid JSON body: {e}")})),
        },
        (_, p) if p.starts_with("/v1/lab/") => dreggference_node::protocol_lab::handle_lab_request(method, p, &raw_body)
            .unwrap_or_else(|| (404, json!({"error": format!("unknown route {method} {path}")}))),
        _ => (404, json!({"error": format!("unknown route {method} {path}")})),
    };
    if status >= 400 {
        eprintln!("[dreggfi-devnetd] HTTP {status} {method} {path}: {resp}");
    }
    write_http_json(&mut stream, status, &allowed_origin, &resp);
}

fn load_persisted_ledger_strict(state_dir: &Path) -> Result<PersistedLedger, String> {
    let path = state_dir.join("ledger.json");
    if !path.exists() {
        return Ok(PersistedLedger::default());
    }
    let raw = fs::read_to_string(&path)
        .map_err(|e| format!("fail-closed: cannot read {}: {e}", path.display()))?;
    serde_json::from_str::<PersistedLedger>(&raw)
        .map_err(|e| format!("fail-closed: corrupt {}: {e}", path.display()))
}

/// Every in-memory structure `cmd_serve` derives from `ledger.json`.
struct RebuiltState {
    tree: SparsePool5Tree,
    known_roots: BTreeSet<[u8; 32]>,
    spent_nullifiers: BTreeSet<[u8; 32]>,
    cross_layer_spent_l1: BTreeSet<[u8; 32]>,
    clean_assoc: CleanAssociationTree,
    bad_gap: BadDepositGapTree,
    spine: SpineLeafMirror,
    spine_nft: SpineNftTree,
    oblivious_dir: ObliviousDirectory,
    payword_tabs: BTreeMap<([u8; 32], [u8; 32]), PaywordTabState>,
    fiat_replay_guard: PqTlsnFiatSessionReplayGuard,
}

fn rebuild_state_from_ledger(
    cfg: &DevnetConfig,
    ledger: &PersistedLedger,
    onion_ingress: &mut OnionBlindRelayerIngress,
) -> Result<RebuiltState, String> {
    let (tree, known_roots, clean_assoc) =
        replay_leaf_entries(cfg, &ledger.leaves, LeafTree::Pool5L1)?;
    let spine = SpineLeafMirror::replay(cfg, &ledger.spine_leaves)?;
    let mut bad_gap = BadDepositGapTree::new(cfg.poi_depth).map_err(|e| format!("{e:?}"))?;
    for &sanctioned_idx in &ledger.sanctioned_leaves {
        bad_gap
            .sanction_deposit(sanctioned_idx)
            .map_err(|e| format!("replay sanction_deposit({sanctioned_idx}): {e:?}"))?;
    }
    let mut spent_nullifiers = BTreeSet::new();
    for hex_nf in &ledger.spent_nullifiers_hex {
        spent_nullifiers.insert(hex_decode_fixed::<32>(hex_nf)?);
    }
    let mut cross_layer_spent_l1 = BTreeSet::new();
    for rec in &ledger.cross_layer_spent_l1_nullifiers {
        let nf = hex_decode_fixed::<32>(&rec.nullifier_hex)?;
        if !spent_nullifiers.contains(&nf) {
            return Err(format!(
                "corrupt ledger.json: cross-layer nullifier {} ({}) is not in spent_nullifiers_hex",
                rec.nullifier_hex, rec.route
            ));
        }
        cross_layer_spent_l1.insert(nf);
    }
    let mut spine_nft = SpineNftTree::new();
    for hex_nf in &ledger.spine_nft_nullifiers_hex {
        let nf = hex_decode_fixed::<32>(hex_nf)?;
        spine_nft
            .insert(&nf)
            .ok_or_else(|| format!("corrupt ledger.json: spine nullifier {hex_nf} inserted twice"))?;
    }
    for e in &ledger.fiat_escrows {
        let view = FiatEscrowView::decode(e).map_err(|err| format!("corrupt ledger.json fiat escrow: {err}"))?;
        let at = |idx: u32| ledger.spine_leaves.get(idx as usize).map(|l| l.note_cm_hex.as_str());
        if at(view.escrow_leaf_index) != Some(e.escrow_id_hex.as_str()) {
            return Err(format!(
                "corrupt ledger.json: fiat escrow {} is not spine leaf {}",
                e.escrow_id_hex, view.escrow_leaf_index
            ));
        }
        if e.claimed && !spent_nullifiers.contains(&view.escrow_nf) {
            return Err(format!("corrupt ledger.json: claimed fiat escrow {} has an unspent nullifier", e.escrow_id_hex));
        }
        for nf_hex in &e.funding_nullifiers_hex {
            if !spent_nullifiers.contains(&hex_decode_fixed::<32>(nf_hex)?) {
                return Err(format!(
                    "corrupt ledger.json: fiat escrow {} funding nullifier {nf_hex} is unspent",
                    e.escrow_id_hex
                ));
            }
        }
    }

    let pool_scope = hex_decode_fixed::<32>(&cfg.pool_scope_hex)?;
    let mut oblivious_dir =
        ObliviousDirectory::new(pool_scope, 8, 64).map_err(|e| format!("ObliviousDirectory::new: {e:?}"))?;
    let dummy_surb_bytes = onion_ingress
        .setup_client_circuit(1, 1, 1024)
        .map_err(|e| format!("{e:?}"))?
        .build_affine_surb_envelope(AffineSurbMode::SingleMac, 1, ONION_MAX_REPLY_PAYLOAD_LEN)
        .0
        .to_bytes();
    for g in &ledger.wibe_graduations {
        let gate_id = hex_decode_fixed::<32>(&g.gate_id_hex)?;
        let owner_root = hex_decode_fixed::<32>(&g.owner_root_hex)?;
        let pk_prf = hex_decode_fixed::<32>(&g.pk_prf_hex)?;
        let guard_root = hex_decode_fixed::<32>(&g.guardian_policy_root_hex)?;
        let escrow_nf = hex_decode_fixed::<32>(&g.escrow_nullifier_hex)?;
        let ek_raw = BASE64
            .decode(&g.ek_1024_b64)
            .map_err(|e| format!("corrupt graduation ek_1024_b64: {e}"))?;
        let ek_1024: [u8; MLKEM1024_EK_BYTES] = ek_raw
            .try_into()
            .map_err(|_| "corrupt graduation ek_1024 length".to_string())?;
        let rec = NamingRecord {
            ek_mlkem1024: ek_1024,
            pk_prf,
            onion_intro_surb: dummy_surb_bytes.clone(),
            onion_surb_mode: AffineSurbMode::SingleMac,
            owner_cap_commit: guard_root,
            lease_era: g.lease_era,
            record_seq: 0,
        };
        oblivious_dir
            .register_wibe_graduated(&gate_id, owner_root, &rec, escrow_nf)
            .map_err(|e| format!("replay ObliviousDirectory graduation: {e:?}"))?;
    }

    let mut payword_tabs = BTreeMap::new();
    for ch in &ledger.payword_channels {
        let tab_id = hex_decode_fixed::<32>(&ch.tab_id_hex)?;
        let allowance_id = hex_decode_fixed::<32>(&ch.allowance_id_hex)?;
        let pay_root = hex_decode_fixed::<32>(&ch.pay_root_hex)?;
        let chain_id = hex_decode_fixed::<32>(&ch.chain_id_hex)?;
        let owner_root = hex_decode_fixed::<32>(&ch.owner_root_hex)?;
        let funding_note_cm = hex_decode_fixed::<32>(&ch.funding_note_cm_hex)?;
        let checkpoint = match &ch.last_consumed_preimage_hex {
            Some(hex) => hex_decode_fixed::<32>(hex)?,
            None if ch.last_consumed_tick == 0 => pay_root,
            // Old ledgers kept only a delta. Retire this channel without
            // blocking unrelated channels or starting it again at zero.
            None => continue,
        };
        let verifier = TabTickVerifier::resume(
            tab_id,
            allowance_id,
            chain_id,
            pay_root,
            ch.max_ticks,
            ch.unit_price,
            64,
            ch.last_consumed_tick,
            checkpoint,
        )
        .map_err(|e| format!("replay PayWord verifier: {e:?}"))?;
        payword_tabs.insert(
            (tab_id, allowance_id),
            PaywordTabState {
                pay_root,
                chain_id,
                owner_root,
                funding_leaf_index: ch.funding_leaf_index,
                funding_note_cm,
                max_ticks: ch.max_ticks,
                unit_price: ch.unit_price,
                verifier,
            },
        );
    }

    let mut fiat_replay_guard = PqTlsnFiatSessionReplayGuard::new();
    for (sid_hex, tid_hex) in &ledger.consumed_fiat_sessions {
        let sid = hex_decode_fixed::<32>(sid_hex)?;
        let tid = hex_decode_fixed::<32>(tid_hex)?;
        fiat_replay_guard
            .consume(sid, tid)
            .map_err(|e| format!("replay fiat session guard: {e:?}"))?;
    }

    let mut onion_entries = Vec::with_capacity(ledger.onion_worker_replay_entries.len());
    for (tick, dig_hex) in &ledger.onion_worker_replay_entries {
        onion_entries.push((*tick, hex_decode_fixed::<32>(dig_hex)?));
    }
    onion_ingress.import_worker_replay_entries(&onion_entries);

    Ok(RebuiltState {
        tree,
        known_roots,
        spent_nullifiers,
        cross_layer_spent_l1,
        clean_assoc,
        bad_gap,
        spine,
        spine_nft,
        oblivious_dir,
        payword_tabs,
        fiat_replay_guard,
    })
}

fn load_or_init_admin_token(state_dir: &Path) -> Result<String, String> {
    let path = state_dir.join("admin_token.key");
    if path.exists() {
        let seed = read_secret_keyfile_0600(&path)?;
        Ok(hex_encode(&*seed))
    } else {
        let mut tok = Zeroizing::new([0u8; 32]);
        OsRng.fill_bytes(&mut tok[..]);
        write_secret_keyfile_0600(&path, &tok[..])?;
        Ok(hex_encode(&*tok))
    }
}

fn cmd_serve(
    bind: &str,
    rpc_override: Option<&str>,
    state_dir: &Path,
    relayer_path: &Path,
) -> Result<(), String> {
    let cfg_raw = fs::read_to_string(state_dir.join("config.json"))
        .map_err(|e| format!("failed to read config.json: {e}"))?;
    let mut cfg: DevnetConfig = serde_json::from_str(&cfg_raw).map_err(|e| e.to_string())?;
    if let Some(u) = rpc_override {
        cfg.rpc_url = u.to_string();
    }
    let (rpc, genesis) = assert_strictly_devnet(&cfg.rpc_url)?;
    if genesis != cfg.genesis_hash {
        return Err(format!(
            "cluster genesis mismatch: expected {}, got {genesis}",
            cfg.genesis_hash
        ));
    }
    let relayer = read_keypair_file(relayer_path)?;
    if relayer.pubkey().to_string() != cfg.relayer_pubkey {
        return Err("relayer keypair pubkey does not match config.json".into());
    }
    // Fail closed if `ledger.json` exists and is corrupt/unreadable (`#11`)!
    let ledger = load_persisted_ledger_strict(state_dir)?;
    let mut onion_ingress = OnionBlindRelayerIngress::new(777);
    let rebuilt = rebuild_state_from_ledger(&cfg, &ledger, &mut onion_ingress)?;

    // Fail closed on startup if on-chain Pool5State root or leaf_count mismatches local mirror (`#11`)!
    let pool5_addr = Address::from_str(&cfg.pool5_pda).unwrap();
    let onchain_pool = rpc
        .get_account_data(&pool5_addr)
        .map_err(|e| format!("fail-closed: cannot fetch on-chain DRGPOOL5 {pool5_addr}: {e}"))?
        .ok_or_else(|| format!("fail-closed: on-chain DRGPOOL5 {pool5_addr} account missing"))?;
    let ps = Pool5State::load(onchain_pool.as_slice())
        .ok_or_else(|| "fail-closed: on-chain DRGPOOL5 account failed Pool5State::load invariants".to_string())?;
    check_pool5_mirror_parity(&ps, &rebuilt.tree)?;
    let RebuiltState {
        tree,
        known_roots,
        spent_nullifiers,
        cross_layer_spent_l1,
        clean_assoc,
        bad_gap,
        spine,
        spine_nft,
        oblivious_dir,
        payword_tabs,
        fiat_replay_guard,
    } = rebuilt;
    eprintln!(
        "[dreggfi-devnetd] Verified EXACT on-chain DRGPOOL5 parity {pool5_addr}: leaf_count={} root={} | spine mirror leaf_count={} root={}",
        ps.next_leaf_index(),
        hex_encode(&ps.current_root()),
        spine.tree.len(),
        hex_encode(&spine.tree.root()),
    );

    let spine_vault_addr = Address::from_str(&cfg.spine_vault_pda).unwrap();
    let wibe_cohort = WibeCohortState::load_or_init_os_keyfiles(state_dir)?;
    let pqtlsn_committee = PinnedPqTlsnCommittee::load(state_dir, cfg.pqtlsn_committee.as_ref())?;
    let admin_token = load_or_init_admin_token(state_dir)?;
    let allowed_origin = std::env::var("DREGGFI_ALLOWED_ORIGIN")
        .unwrap_or_else(|_| DEFAULT_ALLOWED_ORIGIN.to_string());
    let state = Arc::new(Mutex::new(DaemonState {
        state_dir: state_dir.to_path_buf(),
        cfg: cfg.clone(),
        min_tier: SolanaSecurityTier::Standard128,
        admin_token,
        allowed_origin,
        relayer,
        rpc,
        ledger,
        tree,
        known_roots,
        spent_nullifiers,
        cross_layer_spent_l1,
        clean_assoc,
        bad_gap,
        spine,
        oblivious_dir,
        spine_nft,
        spine_outbox: dreggference_sdk::spine_vault::SpineOutbox::new(&spine_vault_addr),
        payword_tabs,
        stapled_model: StapledAiModel::new(),
        onion_ingress,
        wibe_cohort,
        dark_cow_book: Vec::new(),
        pqtlsn_committee,
        fiat_replay_guard,
        receipt_pickup_cache: BTreeMap::new(),
        faucet_rate_log: BTreeMap::new(),
        submit_wibe_onchain: true,
        probe_l1_nullifiers_onchain: true,
    }));

    let listener = TcpListener::bind(bind).map_err(|e| format!("bind {bind}: {e}"))?;
    eprintln!(
        "[dreggfi-devnetd] LIVE on http://{bind} | network=solana-devnet | min_tier=Standard128 | program={} | verifier={} | pool5={} | spine={} | amm={}",
        cfg.dreggfi_program_id,
        cfg.dsig_verifier_program_id,
        cfg.pool5_pda,
        cfg.spine_vault_pda,
        cfg.amm.swap_state,
    );
    for stream in listener.incoming().flatten() {
        let cur = ACTIVE_HTTP_CONNS.fetch_add(1, Ordering::AcqRel);
        if cur >= MAX_CONCURRENT_CONNS {
            ACTIVE_HTTP_CONNS.fetch_sub(1, Ordering::AcqRel);
            let mut s = stream;
            let origin = { state.lock().unwrap().allowed_origin.clone() };
            write_http_json(
                &mut s,
                503,
                &origin,
                &json!({"error": "server busy: max concurrent HTTP connections reached"}),
            );
            continue;
        }
        let st = Arc::clone(&state);
        thread::spawn(move || {
            let _guard = ConnGuard;
            handle_connection(stream, st);
        });
    }
    Ok(())
}

// -------------------------------------------------------------------------------------------------
// Built-In Live End-to-End Solana Devnet Smoke Client (`smoke`)
// -------------------------------------------------------------------------------------------------

fn http_json(agent: &ureq::Agent, method: &str, url: &str, body: Option<Value>) -> Result<Value, String> {
    let req = match method {
        "GET" => agent.get(url),
        "POST" => agent.post(url).set("Content-Type", "application/json"),
        _ => return Err("unsupported method".into()),
    };
    let resp = match body {
        Some(v) => req.send_json(v),
        None => req.call(),
    };
    match resp {
        Ok(r) => r.into_json().map_err(|e| format!("JSON parse {url}: {e}")),
        Err(ureq::Error::Status(code, r)) => {
            let txt = r.into_string().unwrap_or_default();
            Err(format!("HTTP {code} from {url}: {txt}"))
        }
        Err(e) => Err(format!("HTTP error {url}: {e}")),
    }
}

fn parse_sync_path(val: &Value) -> Result<Vec<QuadStep>, String> {
    let arr = val.as_array().ok_or("path not array")?;
    let mut out = Vec::with_capacity(arr.len());
    for step in arr {
        let pos = step.get("position").and_then(Value::as_u64).ok_or("pos")? as u8;
        let sibs = step.get("siblings").and_then(Value::as_array).ok_or("sibs")?;
        let mut s_arr = [[0u8; 32]; 3];
        for i in 0..3 {
            s_arr[i] = hex_decode_fixed::<32>(sibs[i].as_str().ok_or("sib str")?)?;
        }
        out.push(QuadStep { position: pos, siblings: s_arr });
    }
    Ok(out)
}

fn cmd_smoke(api_base: &str) -> Result<(), String> {
    let base = api_base.trim_end_matches('/');
    let agent = ureq::AgentBuilder::new()
        .timeout(Duration::from_secs(1200))
        .build();

    // 1. GET /v1/status
    let status = http_json(&agent, "GET", &format!("{base}/v1/status"), None)?;
    assert_eq!(status["network"], "solana-devnet");
    let pool_depth = status["pool_depth"].as_u64().unwrap() as usize;
    let pool_scope = hex_decode_fixed::<32>(status["pool_scope"].as_str().unwrap())?;
    let usdc_id = hex_decode_fixed::<32>(status["assets"]["usdc"]["asset_id"].as_str().unwrap())?;
    let wsol_id = hex_decode_fixed::<32>(status["assets"]["wsol"]["asset_id"].as_str().unwrap())?;
    let relayer_pk = Address::from_str(status["relayer_pubkey"].as_str().unwrap()).unwrap();
    println!("[SMOKE 0] GET /v1/status OK | pool5={} | spine={}", status["pool5_pda"], status["spine_vault_pda"]);

    // Open fresh FaceID-PRF wallet via WasmPool5Vault.
    let mut prf = [0u8; 32];
    OsRng.fill_bytes(&mut prf);
    let vault = WasmPool5Vault::open(prf, None).map_err(|e| format!("{e:?}"))?;
    let desc = vault.descriptor();
    let desc_b64 = BASE64.encode(desc.encode());
    let owner_hex = hex_encode(&desc.owner_root);

    // 2. Shielded USDC & wSOL deposits into DRGPOOL5 via rate-limited POST /v1/devnet/faucet!
    let usdc_faucet = http_json(
        &agent,
        "POST",
        &format!("{base}/v1/devnet/faucet"),
        Some(json!({
            "ownerRoot5": owner_hex,
            "receive_descriptor": desc_b64,
            "asset": "usdc",
            "amount": "25000000", // 25.00 USDC
        })),
    )?;
    println!(
        "[SMOKE 1a] Shielded 25 USDC deposit TX: {} | leaf={}",
        usdc_faucet["explorer_url"], usdc_faucet["leaf_index"]
    );
    let wsol_faucet = http_json(
        &agent,
        "POST",
        &format!("{base}/v1/devnet/faucet"),
        Some(json!({
            "ownerRoot5": owner_hex,
            "receive_descriptor": desc_b64,
            "asset": "wsol",
            "amount": "50000000", // 0.05 wSOL
        })),
    )?;
    println!(
        "[SMOKE 1b] Shielded 0.05 wSOL deposit TX: {} | leaf={}",
        wsol_faucet["explorer_url"], wsol_faucet["leaf_index"]
    );

    // 3. Open anchored PayWord channel + gasless 2x2 Pool5JoinSplit + Zero-Wait Qrom128 PoI!
    let sync = http_json(&agent, "GET", &format!("{base}/v1/sync?after=0&limit=512"), None)?;
    let pool_root = hex_decode_fixed::<32>(sync["pool_root"].as_str().unwrap())?;
    let clean_root = hex_decode_fixed::<32>(sync["clean_assoc_root"].as_str().unwrap())?;
    let bad_root = hex_decode_fixed::<32>(sync["bad_gap_root"].as_str().unwrap())?;
    let poi_depth = sync["poi_depth"].as_u64().unwrap() as usize;
    // The JoinSplit below settles on the Layerless Spine, so its outputs (and the leaf indices
    // sealed into their memos) land in the spine tree.
    let usdc_leaf_idx: u64 = usdc_faucet["leaf_index"].as_str().unwrap().parse().unwrap();
    let usdc_note_raw = BASE64.decode(usdc_faucet["note_preimage"].as_str().unwrap()).unwrap();
    let usdc_note = DrgPool5Note::from_preimage(usdc_note_raw.as_slice().try_into().unwrap()).unwrap();
    let path0 = parse_sync_path(&sync["paths"][usdc_leaf_idx.to_string()])?;

    // Build a Standard128 Pool5Spend funding proof for a Dark CoW CoReceipt swap intent.
    let slot: u64 = http_json(&agent, "GET", &format!("{base}/v1/status"), None)?["current_slot"]
        .as_str()
        .unwrap()
        .parse()
        .unwrap();
    let custody = panzk_passkey::prf_custody::FaceIdPrfCustody::from_prf_secret(prf).unwrap();
    let sk_real = *custody.sk_spend();
    let guard = desc.guardian_policy_root;
    let mut fill_secret = [0u8; 32];
    let mut nonce = [0u8; 32];
    let mut order_salt = [0u8; 24];
    OsRng.fill_bytes(&mut fill_secret);
    OsRng.fill_bytes(&mut nonce);
    OsRng.fill_bytes(&mut order_salt);
    let swap_terms = ShieldedCoReceiptTerms {
        sell_mint: usdc_id,
        buy_mint: wsol_id,
        total_sell: 15_000_000,
        start_min_buy: 80_000_000,
        end_min_buy: 80_000_000,
        auction_start_slot: slot,
        auction_end_slot: slot + 500,
        expiry_slot: slot + 12_000,
        min_lot: 1_000_000,
        receive_precommit: desc.owner_root,
        owner_root: desc.owner_root,
        predicate_vk_digest: [0u8; 32],
        linked_context_digest: [0u8; 32],
        nonce,
    };
    let wsol_leaf_idx: u64 = wsol_faucet["leaf_index"].as_str().unwrap().parse().unwrap();
    let wsol_note_raw = BASE64.decode(wsol_faucet["note_preimage"].as_str().unwrap()).unwrap();
    let wsol_note = DrgPool5Note::from_preimage(wsol_note_raw.as_slice().try_into().unwrap()).unwrap();
    let wsol_path = parse_sync_path(&sync["paths"][wsol_leaf_idx.to_string()])?;
    let mut change_salt = [0u8; 24];
    let mut fee_salt = [0u8; 24];
    let mut dummy_salt = [0u8; 24];
    let mut spend_ent = [0u8; 32];
    OsRng.fill_bytes(&mut change_salt);
    OsRng.fill_bytes(&mut fee_salt);
    OsRng.fill_bytes(&mut dummy_salt);
    OsRng.fill_bytes(&mut spend_ent);
    let mut swap_terms_wsol = swap_terms.clone();
    swap_terms_wsol.sell_mint = wsol_id;
    swap_terms_wsol.buy_mint = usdc_id;
    let spend_req = Pool5SpendRequest::create_coreceipt_order(
        Pool5DepthMode::from_depth(pool_depth).ok_or("unsupported pool depth")?,
        SolanaSecurityTier::Standard128,
        pool_root,
        pool_scope,
        [
            Pool5VaultInput {
                note: wsol_note,
                is_dummy: false,
                leaf_idx: wsol_leaf_idx,
                path: wsol_path,
            },
            Pool5VaultInput::dummy(pool_depth, desc.owner_root, dummy_salt),
        ],
        &swap_terms_wsol,
        &fill_secret,
        order_salt,
        DrgPool5Note::standard(wsol_id, 35_000_000, desc.owner_root, change_salt),
        DrgPool5Note::standard(wsol_id, 0, desc.owner_root, fee_salt),
        [0u8; 32],
    )?;
    let sp_bundle = vault.prove_spend(&spend_req, &spend_ent)?;
    let sp_stmt = &sp_bundle.statement;
    let sp_proved = sp_bundle.to_proved_slab();
    let swap_resp = http_json(
        &agent,
        "POST",
        &format!("{base}/v1/intent/swap"),
        Some(json!({
            "ownerRoot5": owner_hex,
            "receive_descriptor": desc_b64,
            "sell_asset": "wsol",
            "buy_asset": "usdc",
            "terms_bytes": BASE64.encode(swap_terms_wsol.encode()),
            "fill_secret": hex_encode(&fill_secret),
            "order_salt": hex_encode(&order_salt),
            "allow_dark_cow_netting": true,
            "settlement_mode": "dark_cow_netting",
            "coreceipt_proof": {
                "depth": pool_depth,
                "security_tier": "Standard128",
                "vk_digest": hex_encode(&sp_proved.vk_digest),
                "statements_root": hex_encode(&sp_proved.statements_root),
                "batch_count": sp_proved.batch_count,
                "statement": {
                    "pool_root": hex_encode(&sp_stmt.pool_root),
                    "pool_scope": hex_encode(&sp_stmt.pool_scope),
                    "nf0": hex_encode(&sp_stmt.nf0),
                    "nf1": hex_encode(&sp_stmt.nf1),
                    "cm_out0": hex_encode(&sp_stmt.cm_out[0]),
                    "cm_out1": hex_encode(&sp_stmt.cm_out[1]),
                    "cm_out2": hex_encode(&sp_stmt.cm_out[2]),
                    "pub_asset": hex_encode(&sp_stmt.pub_asset),
                    "pub_out": sp_stmt.pub_out.to_string(),
                    "binding": hex_encode(&sp_stmt.binding),
                },
                "proof_bytes": BASE64.encode(&sp_proved.proof_bytes),
            },
        })),
    )?;
    println!(
        "[SMOKE 2] Standard128 CoReceipt Dark-CoW intent accepted: {}",
        swap_resp
    );

    // 4. Gasless 2x2 Pool5JoinSplit + Zero-Wait Qrom128 PoI settled via 1-tx ZkSpineVault Layerless Spine!

    let mut bus0 = [0u8; 32];
    let mut bus1 = [0u8; 32];
    OsRng.fill_bytes(&mut bus0);
    OsRng.fill_bytes(&mut bus1);
    let inp0 = Pool5JoinSplitInput {
        is_dummy: false,
        sk_spend: sk_real,
        guardian_policy_root: guard,
        note: usdc_note,
        leaf_idx: usdc_leaf_idx,
        path: path0,
        bus_salt: bus0,
    };
    let mut inp1 = Pool5JoinSplitInput::dummy_from_os(pool_depth, sk_real, guard, usdc_id).unwrap();
    inp1.bus_salt = bus1;

    let mut s0 = [0u8; 24];
    let mut s1 = [0u8; 24];
    OsRng.fill_bytes(&mut s0);
    OsRng.fill_bytes(&mut s1);
    let out0 = DrgPool5Note::standard(usdc_id, 10_000_000, desc.owner_root, s0);
    let out1 = DrgPool5Note::standard(usdc_id, 14_900_000, desc.owner_root, s1);
    use dreggference_sdk::dreggfi_router::{seal_dreggfi_joinsplit_memo, WalletPublicDescriptor};
    let recipient = WalletPublicDescriptor {
        pk_prf: desc.pk_prf, guardian_policy_root: desc.guardian_policy_root,
        owner_root: desc.owner_root, dir_id: desc.dir_id, ek_1024: desc.ek_1024,
    };
    let seal = |slot| seal_dreggfi_joinsplit_memo(&recipient, &pool_scope, &[out0, out1], TREE_LAYERLESS_SPINE, slot)
        .map_err(|e| format!("seal JoinSplit memo: {e:?}"));
    let (env0, env1) = (seal(0)?, seal(1)?);
    let memo_hash = pool5_joinsplit_memo_hash(&[&env0, &env1]);
    let relayer_terms = Pool5JoinSplitRelayerTerms {
        recipient: [0u8; 32],
        relayer: relayer_pk.to_bytes(),
        relayer_fee: 100_000,
        public_withdraw_amount: 0,
        target_chain_scope: pool_scope,
        memo_hash,
    };
    let js_wit = Pool5JoinSplitWitness {
        depth: pool_depth,
        pool_root,
        pool_scope,
        tx_asset_id: usdc_id,
        inputs: [inp0, inp1.clone()],
        out_note0: out0,
        out_note1: out1,
        relayer_terms,
    };
    let (js_stmt, _, js_proved) = prove_pool5_joinsplit(&js_wit, SolanaSecurityTier::Standard128)
        .map_err(|e| format!("prove_pool5_joinsplit: {e:?}"))?;

    // Find association witness for usdc_leaf_idx from /v1/sync and generate 2 Qrom128 PoI proofs!
    let assoc_rec = sync["association_witnesses"]
        .as_array()
        .unwrap()
        .iter()
        .find(|w| w["deposit_leaf_idx"].as_str() == Some(&usdc_leaf_idx.to_string()))
        .ok_or("missing association witness for faucet deposit")?;
    let poi_wit0 = Pool5PoiWitness {
        depth: poi_depth,
        pool_scope,
        bus_schema: POOL5_POI_BUS_SCHEMA_V1,
        clean_assoc_root: clean_root,
        bad_gap_root: bad_root,
        mode: PoiMode::Both,
        is_dummy: false,
        note_cm: usdc_note.commitment(),
        deposit_leaf_idx: usdc_leaf_idx,
        bus_salt: bus0,
        assoc_leaf_idx: assoc_rec["assoc_leaf_idx"].as_str().unwrap().parse().unwrap(),
        clean_path: parse_sync_path(&assoc_rec["clean_path"])?,
        bad_gap_lo: assoc_rec["bad_gap_lo"].as_str().unwrap().parse().unwrap(),
        bad_gap_hi: assoc_rec["bad_gap_hi"].as_str().unwrap().parse().unwrap(),
        gap_slot_idx: assoc_rec["gap_slot_idx"].as_str().unwrap().parse().unwrap(),
        gap_path: parse_sync_path(&assoc_rec["gap_path"])?,
    };
    let poi_wit1 = Pool5PoiWitness::dummy_for_joinsplit(
        poi_depth,
        pool_scope,
        clean_root,
        bad_root,
        PoiMode::Both,
        inp1.note.commitment(),
        inp1.leaf_idx,
        bus1,
    );
    let (poi_s0, poi_p0) = prove_poi_micro_voleith(&poi_wit0, MicroVoleithProfile::Qrom128)
        .map_err(|e| format!("poi0: {e:?}"))?;
    let (poi_s1, poi_p1) = prove_poi_micro_voleith(&poi_wit1, MicroVoleithProfile::Qrom128)
        .map_err(|e| format!("poi1: {e:?}"))?;

    let poi_json = |s: &Pool5PoiPublic, p: &MicroVoleithProof| {
        json!({
            "depth": poi_depth,
            "profile": "Qrom128",
            "statement": {
                "pool_scope": hex_encode(&s.pool_scope),
                "bus_schema": s.bus_schema.to_string(),
                "poi_link_commit": hex_encode(&s.poi_link_commit),
                "clean_assoc_root": hex_encode(&s.clean_assoc_root),
                "bad_gap_root": hex_encode(&s.bad_gap_root),
                "mode": "Both",
            },
            "proof_bytes": BASE64.encode(p.to_bytes()),
            "proof_encoding": "base64",
            "locally_verified": true,
        })
    };

    let relay_resp = http_json(
        &agent,
        "POST",
        &format!("{base}/v1/relay/joinsplit"),
        Some(json!({
            "joinsplit": {
                "depth": pool_depth,
                "security_tier": "Standard128",
                "vk_digest": hex_encode(&js_proved.vk_digest),
                "statements_root": hex_encode(&js_proved.statements_root),
                "batch_count": js_proved.batch_count,
                "statement": {
                    "pool_root": hex_encode(&js_stmt.pool_root),
                    "pool_scope": hex_encode(&js_stmt.pool_scope),
                    "nf0": hex_encode(&js_stmt.nf0),
                    "nf1": hex_encode(&js_stmt.nf1),
                    "cm_out0": hex_encode(&js_stmt.cm_out0),
                    "cm_out1": hex_encode(&js_stmt.cm_out1),
                    "pub_asset": hex_encode(&js_stmt.pub_asset),
                    "public_withdraw_amount": js_stmt.public_withdraw_amount.to_string(),
                    "relayer_fee": js_stmt.relayer_fee.to_string(),
                    "relayer_recipient_binding": hex_encode(&js_stmt.relayer_recipient_binding),
                    "poi_link_commit0": hex_encode(&js_stmt.poi_link_commit0),
                    "poi_link_commit1": hex_encode(&js_stmt.poi_link_commit1),
                },
                "proof_bytes": BASE64.encode(&js_proved.proof_bytes),
                "proof_encoding": "base64",
            },
            "memo_hash": hex_encode(&memo_hash),
            "drgdisc3_memos": [BASE64.encode(&env0), BASE64.encode(&env1)],
            "association_proofs": [poi_json(&poi_s0, &poi_p0), poi_json(&poi_s1, &poi_p1)],
            "poi_mode": "Both",
            "settlement_mode": "layerless_spine",
            "relayer_fee": "100000",
            "public_withdraw_amount": "0",
            "output_tree": "layerless_spine",
        })),
    )?;
    println!(
        "[SMOKE 3+4] Gasless 2x2 JoinSplit + Qrom128 PoI + ZkSpineVault 1-tx Layerless Spine TX: {} | poi_verified={}",
        relay_resp["explorer_url"], relay_resp["poi_verified"]
    );

    // 5. Anchored PayWord channel + verifiable --prove=stapled toy-ternary AI inference tick!
    let mut tab_id = [0u8; 32];
    let mut allowance_id = [0u8; 32];
    let mut seed_pw = [0u8; 32];
    OsRng.fill_bytes(&mut tab_id);
    OsRng.fill_bytes(&mut allowance_id);
    OsRng.fill_bytes(&mut seed_pw);
    let max_ticks_pw: u32 = 64;
    let pay_root_pw = payword_iterate(&tab_id, &pool_scope, seed_pw, max_ticks_pw);
    let _open_resp = http_json(
        &agent,
        "POST",
        &format!("{base}/v1/payword/open"),
        Some(json!({
            "tab_id": hex_encode(&tab_id),
            "allowance_id": hex_encode(&allowance_id),
            "pay_root": hex_encode(&pay_root_pw),
            "chain_id": hex_encode(&pool_scope),
            "ownerRoot5": owner_hex,
            "funding_leaf_index": usdc_leaf_idx.to_string(),
            "funding_note_cm": hex_encode(&usdc_note.commitment()),
            "max_ticks": max_ticks_pw,
            "unit_price": "1000",
        })),
    )?;
    let preimage_tick1 = payword_iterate(&tab_id, &pool_scope, seed_pw, max_ticks_pw - 1);
    let frame1 = TabTickFrame {
        tab_id,
        allowance_id,
        tick: 1,
        preimage: preimage_tick1,
    };
    let ai_req = json!({
        "tick_frame": BASE64.encode(frame1.to_wire_bytes()),
        "tick": 1,
        "tab_id": hex_encode(&tab_id),
        "allowance_id": hex_encode(&allowance_id),
        "pay_root": hex_encode(&pay_root_pw),
        "chain_id": hex_encode(&pool_scope),
        "max_ticks": max_ticks_pw,
        "unit_price": "1000",
        "ownerRoot5": owner_hex,
        "receive_precommit": hex_encode(&desc.receive_precommit),
        "model": TOY_AI_MODEL_NAME,
        "prompt": "Verify post-quantum DreggFi settlement on Solana Devnet.",
        "prove": "stapled",
    });
    let ai_resp = http_json(&agent, "POST", &format!("{base}/v1/payword/inference"), Some(ai_req.clone()))?;
    assert_eq!(ai_resp["receipt_verified"], Value::Bool(true));
    // Verify strict replay rejection!
    assert!(
        http_json(&agent, "POST", &format!("{base}/v1/payword/inference"), Some(ai_req)).is_err(),
        "replayed PayWord tick must be rejected"
    );
    println!(
        "[SMOKE 5] PayWord --prove=stapled AI verified={} | output={}",
        ai_resp["receipt_verified"], ai_resp["token_output"]
    );
    Ok(())
}

// -------------------------------------------------------------------------------------------------
// CLI Entrypoint
// -------------------------------------------------------------------------------------------------

fn flag_val(args: &[String], name: &str) -> Option<String> {
    args.windows(2)
        .find(|w| w[0] == name)
        .map(|w| w[1].clone())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(String::as_str).unwrap_or("help");
    let res = match cmd {
        "init-devnet" => {
            let rpc = flag_val(&args, "--rpc-url").unwrap_or_else(|| DEFAULT_RPC_URL.to_string());
            let state_dir = PathBuf::from(
                flag_val(&args, "--state-dir").unwrap_or_else(|| "/tank/dreggfi/devnet".to_string()),
            );
            let relayer = PathBuf::from(
                flag_val(&args, "--relayer-keypair")
                    .unwrap_or_else(|| "/tank/dreggfi/devnet/relayer.json".to_string()),
            );
            let deployer = flag_val(&args, "--deployer-keypair").map(PathBuf::from);
            let prog = flag_val(&args, "--dreggfi-program")
                .expect("pass --dreggfi-program <PUBKEY>");
            let verifier = flag_val(&args, "--dsig-verifier-program")
                .expect("pass --dsig-verifier-program <PUBKEY>");
            let court = flag_val(&args, "--col-dispute-program")
                .expect("pass --col-dispute-program <PUBKEY>");
            let upload_vks = !args.iter().any(|a| a == "--skip-vk-upload");
            cmd_init_devnet(
                &rpc,
                &state_dir,
                &relayer,
                deployer.as_deref(),
                &prog,
                &verifier,
                &court,
                upload_vks,
            )
        }
        "upload-vks" => {
            let state_dir = PathBuf::from(
                flag_val(&args, "--state-dir").unwrap_or_else(|| "/tank/dreggfi/devnet".to_string()),
            );
            let relayer = PathBuf::from(
                flag_val(&args, "--relayer-keypair")
                    .unwrap_or_else(|| "/tank/dreggfi/devnet/relayer.json".to_string()),
            );
            let only = flag_val(&args, "--only");
            cmd_upload_vks(&state_dir, &relayer, only.as_deref())
        }
        "serve" => {
            let bind = flag_val(&args, "--bind").unwrap_or_else(|| DEFAULT_BIND.to_string());
            let rpc = flag_val(&args, "--rpc-url");
            let state_dir = PathBuf::from(
                flag_val(&args, "--state-dir").unwrap_or_else(|| "/tank/dreggfi/devnet".to_string()),
            );
            let relayer = PathBuf::from(
                flag_val(&args, "--relayer-keypair")
                    .unwrap_or_else(|| "/tank/dreggfi/devnet/relayer.json".to_string()),
            );
            cmd_serve(&bind, rpc.as_deref(), &state_dir, &relayer)
        }
        "smoke" => {
            let api = flag_val(&args, "--api").unwrap_or_else(|| "http://127.0.0.1:47920".to_string());
            cmd_smoke(&api)
        }
        _ => {
            eprintln!(
                "Usage:\n  \
                 dreggfi-devnetd init-devnet --dreggfi-program <ID> --dsig-verifier-program <ID> --col-dispute-program <ID> [--rpc-url ...] [--state-dir ...] [--relayer-keypair ...] [--deployer-keypair ...] [--skip-vk-upload]\n  \
                 dreggfi-devnetd serve [--bind 127.0.0.1:47920] [--state-dir ...] [--relayer-keypair ...] [--rpc-url ...]\n  \
                 dreggfi-devnetd smoke [--api http://127.0.0.1:47920]"
            );
            Ok(())
        }
    };
    if let Err(e) = res {
        eprintln!("ERROR: {e}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dregg_onion::hornet::{AffineBackwardPacket, AffineSurbMode};
    use dreggference_sdk::dreggfi_router::{
        open_onion_blind_reply, seal_onion_blind_submission,
    };
    use dsig_dark_coord::pq_adaptor_sig::{sign as pq_sign, PqAdaptorParams, PqSecretKey};
    use dsig_dark_coord::sec_gated_release::{
        combine_and_decrypt_witness_kem, unblind_partial_decryption, verify_blinded_partial_signature,
        BlindedPartialDecryption,
    };
    use dsig_lattice_pcs::ring71::{SecurityTier, RING71_WIRE_BYTES};
    use dsig_realcrypto::mlkem1024::CT_BYTES as MLKEM1024_CT_BYTES;
    use panzk_passkey::prf_custody::{
        compute_authmesh_policy_id, derive_wibe_ephemeral_kem_tree, open_authmesh_rabe1,
        open_authmesh_rabe1_with_fallback_secret, seal_authmesh_rabe1, FaceIdPrfCustody,
        NoteDiscoveryEnvelope,
    };

    fn test_daemon_state() -> (tempfile::TempDir, Arc<Mutex<DaemonState>>) {
        let dir = tempfile::tempdir().unwrap();
        let relayer = Keypair::new();
        let program_id = Keypair::new().pubkey();
        let verifier_id = Keypair::new().pubkey();
        let court_id = Keypair::new().pubkey();
        let pool_id = [0x11u8; 32];
        let spine_id = [0x22u8; 32];
        let genesis = [0x33u8; 32];
        let (pool5_addr, _) = pool5_pda(&program_id, &pool_id);
        let spine_addr = Keypair::new().pubkey();
        let usdc_mint = Keypair::new().pubkey();
        let wsol_mint = Address::from_str(WSOL_MINT_STR).unwrap();
        let dregg_mint = Address::from_str(DEVNET_DREGG_MINT_STR).unwrap();
        let pool_scope = pool5_scope(program_id.as_array(), &genesis, &pool_id);
        let tok_prog = token_program_address();
        let cfg = DevnetConfig {
            network: "solana-devnet".into(),
            rpc_url: DEFAULT_RPC_URL.into(),
            genesis_hash: "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG".into(),
            dreggfi_program_id: program_id.to_string(),
            dsig_verifier_program_id: verifier_id.to_string(),
            col_dispute_program_id: court_id.to_string(),
            pool_id_hex: hex_encode(&pool_id),
            pool5_pda: pool5_addr.to_string(),
            pool_scope_hex: hex_encode(&pool_scope),
            pool_depth: POOL_DEPTH,
            poi_depth: POI_DEPTH,
            spine_id_hex: hex_encode(&spine_id),
            spine_vault_pda: spine_addr.to_string(),
            spine_rules_verifier: verifier_id.to_string(),
            alt_address: Keypair::new().pubkey().to_string(),
            relayer_pubkey: relayer.pubkey().to_string(),
            relayer_owner_root_hex: hex_encode(&[0x44u8; 32]),
            coreceipt_fill_vk_pda: None,
            joinsplit_vk_pda: None,
            spend_vk_pda: None,
            wsol: AssetConfig {
                mint: wsol_mint.to_string(),
                decimals: 9,
                token_program: tok_prog.to_string(),
            },
            usdc: AssetConfig {
                mint: usdc_mint.to_string(),
                decimals: 6,
                token_program: tok_prog.to_string(),
            },
            dregg: AssetConfig {
                mint: dregg_mint.to_string(),
                decimals: 6,
                token_program: tok_prog.to_string(),
            },
            amm: AmmPoolConfig {
                swap_program: SPL_TOKEN_SWAP_PROGRAM_STR.into(),
                swap_state: Keypair::new().pubkey().to_string(),
                swap_authority: Keypair::new().pubkey().to_string(),
                wsol_vault: Keypair::new().pubkey().to_string(),
                usdc_vault: Keypair::new().pubkey().to_string(),
                pool_mint: Keypair::new().pubkey().to_string(),
                fee_account: Keypair::new().pubkey().to_string(),
                trade_fee_num: 25,
                trade_fee_den: 10_000,
                owner_fee_num: 5,
                owner_fee_den: 10_000,
            },
            pqtlsn_committee: None,
        };
        let tree = SparsePool5Tree::new(POOL_DEPTH).unwrap();
        let mut known_roots = BTreeSet::new();
        known_roots.insert(tree.root());
        let wibe_cohort = WibeCohortState::load_or_init_os_keyfiles(dir.path()).unwrap();
        let admin_token = load_or_init_admin_token(dir.path()).unwrap();
        let oblivious_dir = ObliviousDirectory::new(pool_scope, 8, 64).unwrap();
        let rpc = RpcChainClient::new(DEFAULT_RPC_URL).unwrap();
        let spine = SpineLeafMirror::replay(&cfg, &[]).unwrap();
        let pqtlsn_committee = PinnedPqTlsnCommittee::load(dir.path(), None).unwrap();
        let state = Arc::new(Mutex::new(DaemonState {
            state_dir: dir.path().to_path_buf(),
            cfg,
            min_tier: SolanaSecurityTier::Standard128,
            admin_token,
            allowed_origin: DEFAULT_ALLOWED_ORIGIN.to_string(),
            relayer,
            rpc,
            ledger: PersistedLedger::default(),
            tree,
            known_roots,
            spent_nullifiers: BTreeSet::new(),
            cross_layer_spent_l1: BTreeSet::new(),
            clean_assoc: CleanAssociationTree::new(POI_DEPTH).unwrap(),
            bad_gap: BadDepositGapTree::new(POI_DEPTH).unwrap(),
            spine,
            oblivious_dir,
            spine_nft: SpineNftTree::new(),
            spine_outbox: dreggference_sdk::spine_vault::SpineOutbox::new(&spine_addr),
            payword_tabs: BTreeMap::new(),
            stapled_model: StapledAiModel::new(),
            onion_ingress: OnionBlindRelayerIngress::new(777),
            wibe_cohort,
            dark_cow_book: Vec::new(),
            pqtlsn_committee,
            fiat_replay_guard: PqTlsnFiatSessionReplayGuard::new(),
            receipt_pickup_cache: BTreeMap::new(),
            faucet_rate_log: BTreeMap::new(),
            submit_wibe_onchain: false,
            probe_l1_nullifiers_onchain: false,
        }));
        (dir, state)
    }

    #[test]
    fn e2e_wibe_deposit_onion_claim_joinsplit_sweep_graduation_and_drgrabe1_policy() {
        let (tmp, state) = test_daemon_state();

        // Verify `#3`: OS-CSPRNG per-seat WIBE keyfiles persisted with `0600` mode and reload identically.
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            for seat in 0..3 {
                let p = tmp.path().join(format!("wibe_seat_{seat}.key"));
                let mode = fs::metadata(&p).unwrap().permissions().mode() & 0o777;
                assert_eq!(mode, 0o600, "WIBE seat {seat} keyfile must be 0600");
            }
        }
        let reloaded = WibeCohortState::load_or_init_os_keyfiles(tmp.path()).unwrap();
        {
            let st = state.lock().unwrap();
            assert_eq!(
                reloaded.mpk.to_mpk_core_bytes(),
                st.wibe_cohort.mpk.to_mpk_core_bytes(),
                "reloaded OS WIBE keyfiles must produce identical master PK"
            );
        }

        // 0. Create notary PQ keypair for `pqtlsn` GitHub & AuthmeshPolicy witnesses.
        let mut notary_rng = XofRng::from_seed([0x99u8; 32]);
        let (notary_pk, notary_sk) = PqSecretKey::keygen_with_rng(
            PqAdaptorParams::new(SecurityTier::Everyday80),
            &mut notary_rng,
        )
        .unwrap();
        let notary_anchor = GatePredicateWitness::vk_anchor_digest(&notary_pk);
        let github_cond_json = json!({
            "kind": "pqtlsn_github",
            "handle_lc": "emberian",
            "notary_quorum_root": hex_encode(&notary_anchor),
        });

        // 1. Pre-onboarding `POST /v1/wibe/deposit` (50 USDC to `github:emberian` BEFORE onboarding!).
        let auth_grant_sample = b"AuthGrant(root=org7,scope=prefix:101,ops=read+spend)";
        let (st1, dep1) = handle_wibe_deposit(
            &state,
            &json!({
                "condition": github_cond_json,
                "asset": "usdc",
                "amount": "50000000",
                "auth_grant_b64": BASE64.encode(auth_grant_sample),
            }),
        );
        assert_eq!(st1, 200, "wibe deposit failed: {dep1}");
        assert_eq!(dep1["graduated"], json!(false));
        assert_eq!(dep1["l1_footprint_bytes"], json!(64));
        assert_eq!(dep1["wibe_header_bytes"], json!(18_212));
        let escrow_id = dep1["escrow_id"].as_str().unwrap().to_string();
        let gate_id_bytes = hex_decode_fixed::<32>(dep1["gate_id"].as_str().unwrap()).unwrap();

        // 2. Bob onboards with FaceID WebAuthn PRF, derives one-time `eph_root` (N=3 seats),
        //    and submits `POST /v1/wibe/claim` (`extract_blinded_shares`) OVER 3-hop `dregg-onion` SURB
        //    bounded strictly to `<= 2048 B` (`#7`)!
        let bob_prf = [0xB0u8; 32];
        let bob_custody = FaceIdPrfCustody::from_prf_secret(bob_prf).unwrap();
        let bob_dir = bob_custody.directory_entry();
        let bob_guard_root = [0u8; 32];
        let bob_owner_root = bob_custody.owner_root(&bob_guard_root);
        let eph_tree = derive_wibe_ephemeral_kem_tree(&bob_prf, &[0xC1u8; 32], 3).unwrap();

        let gh_transcript = br#"{"login":"emberian","id":1}"#.to_vec();
        let gh_digest = GatePredicateWitness::github_receipt_digest(
            &notary_anchor,
            "emberian",
            &eph_tree.eph_root,
            &gh_transcript,
        );
        let gh_sig = pq_sign(&notary_sk, &gh_digest).unwrap();

        let seat_reqs: Vec<Value> = [0usize, 2usize]
            .iter()
            .map(|&s| {
                json!({
                    "seat_idx": s,
                    "ek_eph_b64": BASE64.encode(eph_tree.encapsulation_key(s).unwrap()),
                    "merkle_path": eph_tree
                        .merkle_path(s)
                        .unwrap()
                        .iter()
                        .map(|h| hex_encode(h))
                        .collect::<Vec<_>>(),
                })
            })
            .collect();
        let claim_extract_req = json!({
            "action": "extract_blinded_shares",
            "escrow_id": escrow_id,
            "condition": github_cond_json,
            "eph_root": hex_encode(&eph_tree.eph_root),
            "witness": {
                "kind": "pqtlsn_github",
                "handle_lc": "emberian",
                "eph_root": hex_encode(&eph_tree.eph_root),
                "transcript_b64": BASE64.encode(&gh_transcript),
                "notary_pk_b64": BASE64.encode(notary_pk.to_bytes()),
                "notary_sig_b64": BASE64.encode(gh_sig.to_bytes()),
            },
            "seat_requests": seat_reqs,
        });

        let (circuit, worker_pk) = {
            let st = state.lock().unwrap();
            (
                st.onion_ingress.setup_client_circuit(7, 1, 256).unwrap(),
                st.onion_ingress.worker_public_key().clone(),
            )
        };
        let req_bytes = serde_json::to_vec(&claim_extract_req).unwrap();
        // `#7`: Oversized `reply_payload_len > 2048` MUST be rejected!
        assert!(
            seal_onion_blind_submission(
                &circuit,
                &worker_pk,
                1,
                OnionBlindRouteKind::WibeClaim,
                196_608,
                &req_bytes,
            )
            .is_err(),
            "reply_payload_len > 2048 must be rejected"
        );
        // Valid 3-hop Sphinx + 180 B SURB with `reply_payload_len = 2048`!
        let onion_env = seal_onion_blind_submission(
            &circuit,
            &worker_pk,
            1,
            OnionBlindRouteKind::WibeClaim,
            ONION_MAX_REPLY_PAYLOAD_LEN,
            &req_bytes,
        )
        .unwrap();
        let (onion_st, onion_resp) = handle_onion_submit(
            &state,
            &json!({
                "mode": "compact_forward_3hop",
                "packet_wire_b64": BASE64.encode(onion_env.packet.to_wire()),
            }),
        );
        assert_eq!(onion_st, 200, "onion wibe claim failed: {onion_resp}");
        assert_eq!(onion_resp["ip_correlation"], json!("zero"));
        let bwd_wire = BASE64
            .decode(onion_resp["reply_packet_wire_b64"].as_str().unwrap())
            .unwrap();
        let bwd_pkt = AffineBackwardPacket::from_wire(AffineSurbMode::SingleMac, &bwd_wire).unwrap();
        let reply_raw = open_onion_blind_reply(&circuit, &onion_env.surb_state, &bwd_pkt).unwrap();
        let reply_compact: Value = serde_json::from_slice(&reply_raw).unwrap();
        let full_reply_env = if reply_compact.get("deferred_receipt") == Some(&json!(true)) {
            let token = reply_compact["pickup_token"].as_str().unwrap();
            let st = state.lock().unwrap();
            st.receipt_pickup_cache.get(token).cloned().unwrap()
        } else {
            reply_compact
        };
        assert_eq!(full_reply_env["http_status"], json!(200), "inner claim: {full_reply_env}");
        let claim_resp = &full_reply_env["body"];
        assert_eq!(claim_resp["cohort_rounds"], json!(1));
        assert_eq!(claim_resp["payload_bits_leaked_to_cohort"], json!(0));

        // 3. Bob locally unblinds the 2 shares with `eph_tree` and decrypts `claim_seed` + `AuthGrant`!
        let ct_bytes = BASE64
            .decode(claim_resp["wibe_ct_b64"].as_str().unwrap())
            .unwrap();
        let ct = WitnessKemCiphertext::decode(&ct_bytes).unwrap();
        let (wibe_params, wibe_mpk, pool_scope, relayer_pk_bytes, usdc_id) = {
            let st = state.lock().unwrap();
            (
                st.wibe_cohort.params.clone(),
                st.wibe_cohort.mpk.clone(),
                hex_decode_fixed::<32>(&st.cfg.pool_scope_hex).unwrap(),
                st.relayer.pubkey().to_bytes(),
                Address::from_str(&st.cfg.usdc.mint).unwrap().to_bytes(),
            )
        };
        let mut unblinded = Vec::new();
        for sh in claim_resp["blinded_shares"].as_array().unwrap() {
            let seat_idx = sh["seat_idx"].as_u64().unwrap() as u32;
            assert_eq!(sh["blinded_payload_bytes"], json!(2_170));
            let partial = BlindedPartialDecryption {
                seat_idx,
                gate_id: hex_decode_fixed::<32>(sh["gate_id"].as_str().unwrap()).unwrap(),
                eph_root: hex_decode_fixed::<32>(sh["eph_root"].as_str().unwrap()).unwrap(),
                ek_eph_i: BASE64
                    .decode(sh["ek_eph_b64"].as_str().unwrap())
                    .unwrap()
                    .try_into()
                    .unwrap(),
                ct_u_hash: hex_decode_fixed::<32>(sh["ct_u_hash"].as_str().unwrap()).unwrap(),
                kem_ct: {
                    let b = BASE64.decode(sh["kem_ct_b64"].as_str().unwrap()).unwrap();
                    let arr: [u8; MLKEM1024_CT_BYTES] = b.try_into().unwrap();
                    arr
                },
                encrypted_share: {
                    let b = BASE64
                        .decode(sh["encrypted_share_b64"].as_str().unwrap())
                        .unwrap();
                    let arr: [u8; RING71_WIRE_BYTES] = b.try_into().unwrap();
                    arr
                },
                siv_tag: hex_decode_fixed::<32>(sh["siv_tag"].as_str().unwrap()).unwrap(),
                auth_sig: PqSignature::from_bytes(
                    &BASE64.decode(sh["auth_sig_b64"].as_str().unwrap()).unwrap(),
                )
                .unwrap(),
            };
            verify_blinded_partial_signature(&wibe_params, &wibe_mpk, &partial).unwrap();
            let d_i = unblind_partial_decryption(
                eph_tree.decapsulation_key(seat_idx as usize).unwrap(),
                &partial,
            )
            .unwrap();
            unblinded.push((seat_idx as usize, d_i));
        }
        let opening =
            combine_and_decrypt_witness_kem(&wibe_params, &wibe_mpk, &ct, &unblinded).unwrap();
        let secret_val: Value = serde_json::from_slice(&opening.plaintext).unwrap();
        assert_eq!(
            BASE64
                .decode(secret_val["auth_grant_b64"].as_str().unwrap())
                .unwrap(),
            auth_grant_sample
        );

        // 4. Bob builds a REAL `Standard128` `Pool5JoinSplit` sweeping `escrow_note` -> Bob's note!
        let sk_escrow = hex_decode_fixed::<32>(secret_val["sk_escrow"].as_str().unwrap()).unwrap();
        let escrow_leaf_idx = secret_val["escrow_leaf_index"].as_u64().unwrap();
        let escrow_note_raw = BASE64
            .decode(secret_val["note_preimage_b64"].as_str().unwrap())
            .unwrap();
        let escrow_note =
            DrgPool5Note::from_preimage(escrow_note_raw.as_slice().try_into().unwrap()).unwrap();
        let pool_root = hex_decode_fixed::<32>(claim_resp["pool_root"].as_str().unwrap()).unwrap();
        let path0 = parse_sync_path(&claim_resp["escrow_merkle_path"]).unwrap();

        let inp0 = Pool5JoinSplitInput {
            is_dummy: false,
            sk_spend: sk_escrow,
            guardian_policy_root: [0u8; 32],
            note: escrow_note,
            leaf_idx: escrow_leaf_idx,
            path: path0,
            bus_salt: [0x51u8; 32],
        };
        let mut inp1 =
            Pool5JoinSplitInput::dummy_from_os(POOL_DEPTH, sk_escrow, [0u8; 32], usdc_id).unwrap();
        inp1.bus_salt = [0x52u8; 32];
        let bob_out0 = DrgPool5Note::standard(usdc_id, 50_000_000, bob_owner_root, [0x61u8; 24]);
        let bob_out1 = DrgPool5Note::standard(usdc_id, 0, bob_owner_root, [0x62u8; 24]);
        use dreggference_sdk::dreggfi_router::{seal_dreggfi_joinsplit_memo, DreggFiClientWallet};
        let bob_wallet = DreggFiClientWallet::from_webauthn_prf(bob_prf, None).unwrap();
        let [env0, env1] = [0, 1].map(|slot| {
            seal_dreggfi_joinsplit_memo(
                &bob_wallet.descriptor(), &pool_scope, &[bob_out0, bob_out1], TREE_LAYERLESS_SPINE, slot,
            ).unwrap()
        });
        let memo_hash = pool5_joinsplit_memo_hash(&[&env0, &env1]);
        let relayer_terms = Pool5JoinSplitRelayerTerms {
            recipient: [0u8; 32],
            relayer: relayer_pk_bytes,
            relayer_fee: 0,
            public_withdraw_amount: 0,
            target_chain_scope: pool_scope,
            memo_hash,
        };

        // `#4` Negative refuter: Mallory tries to hijack `github:emberian` graduation with an
        // UNRELATED valid Standard128 JoinSplit (consuming Mallory's own 50 USDC note, NOT `escrow_id`)!
        let mallory_custody = FaceIdPrfCustody::from_prf_secret([0xEEu8; 32]).unwrap();
        let mallory_dir = mallory_custody.directory_entry();
        let mallory_owner = mallory_custody.owner_root(&[0u8; 32]);
        let mallory_note = DrgPool5Note::standard(usdc_id, 50_000_000, mallory_owner, [0x91u8; 24]);
        let (mallory_idx, mallory_root, mallory_path) = {
            let mut st = state.lock().unwrap();
            let (idx, rt) = st.record_leaf(mallory_note.commitment()).unwrap();
            let (path, _) = st.tree.opening(idx).unwrap();
            (idx, rt, path)
        };
        let mal_out0 = DrgPool5Note::standard(usdc_id, 50_000_000, mallory_owner, [0x92u8; 24]);
        let mal_out1 = DrgPool5Note::standard(usdc_id, 0, mallory_owner, [0x93u8; 24]);
        let mal_wit = Pool5JoinSplitWitness {
            depth: POOL_DEPTH,
            pool_root: mallory_root,
            pool_scope,
            tx_asset_id: usdc_id,
            inputs: [
                Pool5JoinSplitInput {
                    is_dummy: false,
                    sk_spend: *mallory_custody.sk_spend(),
                    guardian_policy_root: [0u8; 32],
                    note: mallory_note,
                    leaf_idx: u64::from(mallory_idx),
                    path: mallory_path,
                    bus_salt: [0x94u8; 32],
                },
                Pool5JoinSplitInput::dummy_from_os(
                    POOL_DEPTH,
                    *mallory_custody.sk_spend(),
                    [0u8; 32],
                    usdc_id,
                )
                .unwrap(),
            ],
            out_note0: mal_out0,
            out_note1: mal_out1,
            relayer_terms: relayer_terms.clone(),
        };
        let (mal_stmt, _, mal_proved) =
            prove_pool5_joinsplit(&mal_wit, SolanaSecurityTier::Standard128).unwrap();
        let (hijack_st, hijack_resp) = handle_wibe_claim(
            &state,
            &json!({
                "action": "sweep_and_graduate",
                "escrow_id": escrow_id,
                "out0_note_preimage_b64": BASE64.encode(mal_out0.preimage()),
                "recipient_directory_entry": {
                    "dir_id": hex_encode(&mallory_dir.dir_id),
                    "pk_prf": hex_encode(&mallory_dir.pk_prf),
                    "ek_1024_b64": BASE64.encode(mallory_dir.ek_1024),
                    "guardian_policy_root": hex_encode(&[0u8; 32]),
                },
                "joinsplit": {
                    "depth": POOL_DEPTH,
                    "security_tier": "Standard128",
                    "vk_digest": hex_encode(&mal_proved.vk_digest),
                    "statements_root": hex_encode(&mal_proved.statements_root),
                    "batch_count": mal_proved.batch_count,
                    "statement": {
                        "pool_root": hex_encode(&mal_stmt.pool_root),
                        "pool_scope": hex_encode(&mal_stmt.pool_scope),
                        "nf0": hex_encode(&mal_stmt.nf0),
                        "nf1": hex_encode(&mal_stmt.nf1),
                        "cm_out0": hex_encode(&mal_stmt.cm_out0),
                        "cm_out1": hex_encode(&mal_stmt.cm_out1),
                        "pub_asset": hex_encode(&mal_stmt.pub_asset),
                        "public_withdraw_amount": mal_stmt.public_withdraw_amount.to_string(),
                        "relayer_fee": mal_stmt.relayer_fee.to_string(),
                        "relayer_recipient_binding": hex_encode(&mal_stmt.relayer_recipient_binding),
                        "poi_link_commit0": hex_encode(&mal_stmt.poi_link_commit0),
                        "poi_link_commit1": hex_encode(&mal_stmt.poi_link_commit1),
                    },
                    "proof_bytes": BASE64.encode(&mal_proved.proof_bytes),
                },
                "memo_hash": hex_encode(&memo_hash),
                "output_tree": "layerless_spine",
                "drgdisc3_memos": [BASE64.encode(&env0), BASE64.encode(&env1)],
            }),
        );
        assert_eq!(
            hijack_st, 400,
            "unrelated JoinSplit MUST NOT hijack sweep_and_graduate: {hijack_resp}"
        );

        let js_wit = Pool5JoinSplitWitness {
            depth: POOL_DEPTH,
            pool_root,
            pool_scope,
            tx_asset_id: usdc_id,
            inputs: [inp0, inp1],
            out_note0: bob_out0,
            out_note1: bob_out1,
            relayer_terms,
        };
        // `#10`: Everyday80 downgrade MUST be rejected!
        let (ev_stmt, _, ev_proved) =
            prove_pool5_joinsplit(&js_wit, SolanaSecurityTier::Everyday80).unwrap();
        let (ev_st, _) = handle_wibe_claim(
            &state,
            &json!({
                "action": "sweep_and_graduate",
                "escrow_id": escrow_id,
                "out0_note_preimage_b64": BASE64.encode(bob_out0.preimage()),
                "recipient_directory_entry": {
                    "dir_id": hex_encode(&bob_dir.dir_id),
                    "pk_prf": hex_encode(&bob_dir.pk_prf),
                    "ek_1024_b64": BASE64.encode(bob_dir.ek_1024),
                    "guardian_policy_root": hex_encode(&bob_guard_root),
                },
                "joinsplit": {
                    "depth": POOL_DEPTH,
                    "security_tier": "Everyday80",
                    "vk_digest": hex_encode(&ev_proved.vk_digest),
                    "statements_root": hex_encode(&ev_proved.statements_root),
                    "batch_count": ev_proved.batch_count,
                    "statement": {
                        "pool_root": hex_encode(&ev_stmt.pool_root),
                        "pool_scope": hex_encode(&ev_stmt.pool_scope),
                        "nf0": hex_encode(&ev_stmt.nf0),
                        "nf1": hex_encode(&ev_stmt.nf1),
                        "cm_out0": hex_encode(&ev_stmt.cm_out0),
                        "cm_out1": hex_encode(&ev_stmt.cm_out1),
                        "pub_asset": hex_encode(&ev_stmt.pub_asset),
                        "public_withdraw_amount": ev_stmt.public_withdraw_amount.to_string(),
                        "relayer_fee": ev_stmt.relayer_fee.to_string(),
                        "relayer_recipient_binding": hex_encode(&ev_stmt.relayer_recipient_binding),
                        "poi_link_commit0": hex_encode(&ev_stmt.poi_link_commit0),
                        "poi_link_commit1": hex_encode(&ev_stmt.poi_link_commit1),
                    },
                    "proof_bytes": BASE64.encode(&ev_proved.proof_bytes),
                },
                "memo_hash": hex_encode(&memo_hash),
                "output_tree": "layerless_spine",
                "drgdisc3_memos": [BASE64.encode(&env0), BASE64.encode(&env1)],
            }),
        );
        assert_eq!(ev_st, 400, "Everyday80 downgrade must be rejected on sweep_and_graduate");

        let (js_stmt, _, js_proved) =
            prove_pool5_joinsplit(&js_wit, SolanaSecurityTier::Standard128).unwrap();

        let (sweep_st, sweep_resp) = handle_wibe_claim(
            &state,
            &json!({
                "action": "sweep_and_graduate",
                "escrow_id": escrow_id,
                "out0_note_preimage_b64": BASE64.encode(bob_out0.preimage()),
                "recipient_directory_entry": {
                    "dir_id": hex_encode(&bob_dir.dir_id),
                    "pk_prf": hex_encode(&bob_dir.pk_prf),
                    "ek_1024_b64": BASE64.encode(bob_dir.ek_1024),
                    "guardian_policy_root": hex_encode(&bob_guard_root),
                },
                "joinsplit": {
                    "depth": POOL_DEPTH,
                    "security_tier": "Standard128",
                    "vk_digest": hex_encode(&js_proved.vk_digest),
                    "statements_root": hex_encode(&js_proved.statements_root),
                    "batch_count": js_proved.batch_count,
                    "statement": {
                        "pool_root": hex_encode(&js_stmt.pool_root),
                        "pool_scope": hex_encode(&js_stmt.pool_scope),
                        "nf0": hex_encode(&js_stmt.nf0),
                        "nf1": hex_encode(&js_stmt.nf1),
                        "cm_out0": hex_encode(&js_stmt.cm_out0),
                        "cm_out1": hex_encode(&js_stmt.cm_out1),
                        "pub_asset": hex_encode(&js_stmt.pub_asset),
                        "public_withdraw_amount": js_stmt.public_withdraw_amount.to_string(),
                        "relayer_fee": js_stmt.relayer_fee.to_string(),
                        "relayer_recipient_binding": hex_encode(&js_stmt.relayer_recipient_binding),
                        "poi_link_commit0": hex_encode(&js_stmt.poi_link_commit0),
                        "poi_link_commit1": hex_encode(&js_stmt.poi_link_commit1),
                    },
                    "proof_bytes": BASE64.encode(&js_proved.proof_bytes),
                },
                "memo_hash": hex_encode(&memo_hash),
                "output_tree": "layerless_spine",
                "drgdisc3_memos": [BASE64.encode(&env0), BASE64.encode(&env1)],
            }),
        );
        assert_eq!(sweep_st, 200, "sweep_and_graduate failed: {sweep_resp}");
        assert_eq!(sweep_resp["swept"], json!(true));
        assert_eq!(sweep_resp["graduated"], json!(true));
        let (_, sync) = handle_sync(&state, 0, 1);
        let spine = &sync["spine_tree"];
        let pair = &spine["drgdisc3_pairs"][0];
        assert_eq!(pair["first_leaf_index"], sweep_resp["out0_leaf_index"]);
        assert_eq!(pair["memo_hash"], hex_encode(&memo_hash));
        let opened = bob_wallet.scan_joinsplit_memos(
            &pool_scope, TREE_LAYERLESS_SPINE,
            &hex_decode_fixed::<32>(sweep_resp["output_tree_root"].as_str().unwrap()).unwrap(),
            0, &[js_stmt.cm_out0, js_stmt.cm_out1],
            [&parse_sync_path(&spine["paths"]["0"]).unwrap(), &parse_sync_path(&spine["paths"]["1"]).unwrap()],
            &memo_hash, [&env0, &env1],
        ).unwrap();
        assert_eq!(opened.len(), 2);
        assert_eq!(opened[0].note, bob_out0);
        assert_eq!(opened[0].leaf_idx, 0);
        // The sweep spent the DRGPOOL5 escrow note off DRGPOOL5: both inputs are cross-layer spends.
        {
            let st = state.lock().unwrap();
            assert!(st.cross_layer_spent_l1.contains(&js_stmt.nf0) && st.cross_layer_spent_l1.contains(&js_stmt.nf1));
            assert!(st
                .ledger
                .cross_layer_spent_l1_nullifiers
                .iter()
                .any(|r| r.route == "wibe_sweep_and_graduate"));
        }
        // `#4`: Verify registration landed directly inside `ObliviousDirectory`!
        {
            let st = state.lock().unwrap();
            let (_dir_slot, owner, rec) = st
                .oblivious_dir
                .lookup_wibe_graduated(&gate_id_bytes)
                .expect("graduated record must be in ObliviousDirectory");
            assert_eq!(owner, bob_owner_root);
            assert_eq!(rec.pk_prf, bob_dir.pk_prf);
        }

        // 5. Subsequent send to `github:emberian` AUTOMATICALLY graduates to `0`-cohort `2,126 B` scoped `DRGDISC2`!
        let (st2, dep2) = handle_wibe_deposit(
            &state,
            &json!({
                "condition": github_cond_json,
                "asset": "usdc",
                "amount": "25000000",
            }),
        );
        assert_eq!(st2, 200, "graduated send failed: {dep2}");
        assert_eq!(dep2["graduated"], json!(true));
        assert_eq!(dep2["cohort_rounds"], json!(0));
        assert_eq!(dep2["memo_format"], json!("DRGDISC2"));
        assert_eq!(dep2["memo_bytes"], json!(2_126));
        let grad_memo_raw = BASE64
            .decode(dep2["drgdisc2_memo"].as_str().unwrap())
            .unwrap();
        let grad_env = NoteDiscoveryEnvelope::decode(&grad_memo_raw).unwrap();
        let opened_grad = bob_custody.open_note_discovery(&grad_env).unwrap();
        assert!(opened_grad.len() >= 8 && &opened_grad[..8] == b"DRGPM5\x02\0");

        // 6. `DRGRABE1` `< 4 KB` Multi-Slot Policy Memo (S=4 roles, 2,644 B) + `DRGWIBE1` fallback + dedup/size cap (`M-21`)!
        let policy_id = compute_authmesh_policy_id(77, b"bushel=1/inst=2/pfx=101", 0b11, 1_000);
        let role_kps: Vec<_> = (0..4u8)
            .map(|i| {
                FaceIdPrfCustody::from_prf_secret([0xD0 + i; 32])
                    .unwrap()
                    .derive_authmesh_role_key(format!("org77/role-{i}").as_bytes())
            })
            .collect();
        let role_pks: Vec<_> = role_kps.iter().map(|k| k.public_key()).collect();
        let policy_payload = b"SealCarrier(prefix=101)+AuthGrant(root=77,ops=0b11,era<=1000)";
        let (rabe_env, fallback_m_rand) =
            seal_authmesh_rabe1(&policy_id, &role_pks, policy_payload, true).unwrap();
        let rabe_wire = rabe_env.encode().unwrap();
        assert_eq!(rabe_wire.len(), 2_644);
        assert!(rabe_wire.len() <= 4_096);

        let (rabe_st, rabe_resp) = handle_rabe_memo(
            &state,
            &json!({"rabe1_memo_b64": BASE64.encode(&rabe_wire)}),
        );
        assert_eq!(rabe_st, 200, "handle_rabe_memo failed: {rabe_resp}");
        assert_eq!(rabe_resp["slot_count"], json!(4));
        assert_eq!(rabe_resp["wire_bytes"], json!(2_644));
        assert_eq!(rabe_resp["has_wibe_fallback"], json!(true));
        // Duplicate RABE memo rejected (409) and oversized base64 rejected pre-decode (413)!
        let (dup_st, _) = handle_rabe_memo(
            &state,
            &json!({"rabe1_memo_b64": BASE64.encode(&rabe_wire)}),
        );
        assert_eq!(dup_st, 409);
        let (big_st, _) = handle_rabe_memo(
            &state,
            &json!({"rabe1_memo_b64": "A".repeat(MAX_RABE_B64_CHARS + 4)}),
        );
        assert_eq!(big_st, 413);

        // Verify `/v1/sync` serves the `DRGRABE1` memo and all 4 roles + fallback decrypt cleanly!
        let (sync_st, sync_resp) = handle_sync(&state, 0, DEFAULT_SYNC_PAGE_LIMIT);
        assert_eq!(sync_st, 200);
        let synced_rabe_b64 = sync_resp["drgrabe1_memos"][0].as_str().unwrap();
        let synced_rabe =
            AuthmeshRabe1Envelope::decode(&BASE64.decode(synced_rabe_b64).unwrap()).unwrap();
        for kp in &role_kps {
            assert_eq!(
                open_authmesh_rabe1(kp, &synced_rabe).unwrap().as_slice(),
                policy_payload
            );
        }
        assert_eq!(
            open_authmesh_rabe1_with_fallback_secret(&fallback_m_rand, &synced_rabe)
                .unwrap()
                .as_slice(),
            policy_payload
        );
    }

    #[test]
    fn http_e2e_hardened_routes_fiat_onion_dark_cow_poi_sanctions_payword_and_bounds() {
        use panzk_zktls::key_schedule::TLS13_CHACHA20_POLY1305_SHA256;
        use panzk_zktls::pqtlsn_bridge::{
            pqtlsn_seat_keys_digest, pqtlsn_share_root, JortsEv80SigningKey, PqTlsnWireRelease,
            GROUP_MLKEM1024, GROUP_SECP256R1, PQTLSN_ENGINE_AUTHENTICATED,
        };

        let (tmp, state) = test_daemon_state();

        // Spawn a live loopback HTTP/1.1 server running `handle_connection`!
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let srv_state = Arc::clone(&state);
        let _srv_handle = thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                let st = Arc::clone(&srv_state);
                thread::spawn(move || handle_connection(stream, st));
            }
        });
        let base = format!("http://{addr}");
        let agent = ureq::AgentBuilder::new()
            .timeout(Duration::from_secs(60))
            .build();

        // 1. `#12`: Oversized HTTP header line (> 8 KiB) returns 431 without OOM!
        {
            let mut raw = TcpStream::connect(addr).unwrap();
            let big = format!("GET /health HTTP/1.1\r\nX-Big: {}\r\n\r\n", "A".repeat(MAX_HTTP_HEADER_BYTES + 128));
            raw.write_all(big.as_bytes()).unwrap();
            let mut resp_str = String::new();
            raw.read_to_string(&mut resp_str).unwrap();
            assert!(
                resp_str.starts_with("HTTP/1.1 431"),
                "expected 431 on oversized header, got: {resp_str}"
            );
        }

        // 2. `#11`: Corrupt `ledger.json` MUST fail closed on startup!
        {
            let corrupt_dir = tempfile::tempdir().unwrap();
            fs::write(corrupt_dir.path().join("ledger.json"), b"{corrupt json").unwrap();
            assert!(
                load_persisted_ledger_strict(corrupt_dir.path()).is_err(),
                "corrupt ledger.json must fail closed"
            );
        }

        // Extract daemon constants for constructing real proofs & escrows.
        let (pool_scope, usdc_id, wsol_id, admin_token) = {
            let st = state.lock().unwrap();
            (
                hex_decode_fixed::<32>(&st.cfg.pool_scope_hex).unwrap(),
                Address::from_str(&st.cfg.usdc.mint).unwrap().to_bytes(),
                Address::from_str(&st.cfg.wsol.mint).unwrap().to_bytes(),
                st.admin_token.clone(),
            )
        };

        // 3. `#32` & `#6`: LIVE `/v1/fiat/escrow` + LIVE `/v1/onion/submit` (`PqTlsnFiatCoReceipt`)
        //    + Classical TLS rejection + Failed validation does NOT consume `(sid, transcript_id)`
        //    + Multi-tick sliding onion replay ring `A(t1) -> B(t2) -> A(t1)`!
        let taker_vault = WasmPool5Vault::open([0x5Au8; 32], None).unwrap();
        let taker_desc = taker_vault.descriptor();
        // The daemon's pinned devnet notary committee (`pqtlsn_notary_seat_{i}.key`): the only
        // seats whose endorsements settle.
        let notary = devnet_notary_keys(&state.lock().unwrap().state_dir);
        let (seat0, seat2) = (&notary[0], &notary[2]);
        let pk0 = seat0.public_key();
        let pk1 = notary[1].public_key();
        let pk2 = seat2.public_key();
        let seat_keys = pqtlsn_seat_keys_digest(&[&pk0, &pk1, &pk2]);
        assert_eq!(seat_keys, state.lock().unwrap().pqtlsn_committee.seat_keys_digest);
        let notary_height = DEVNET_NOTARY_JORTS_HEIGHT as u64;
        let share_root = pqtlsn_share_root(&[[0x41; 32], [0x42; 32], [0x43; 32]]);

        let fiat_terms = ShieldedCoReceiptTerms {
            sell_mint: usdc_id,
            buy_mint: wsol_id,
            total_sell: 25_000_000,
            start_min_buy: 1,
            end_min_buy: 1,
            auction_start_slot: 1,
            auction_end_slot: 100,
            expiry_slot: 10_000,
            min_lot: 1_000_000,
            receive_precommit: taker_desc.owner_root,
            owner_root: taker_desc.owner_root,
            predicate_vk_digest: [0u8; 32],
            linked_context_digest: [0u8; 32],
            nonce: [0x41u8; 32],
        };
        let fiat_fill_secret = [0x42u8; 32];
        let fiat_salt = [0x43u8; 24];
        let server_id = [0x55u8; 32];
        let iban_hash = "iban_sha256_de89370400440532013000";

        let escrow_body = |salt: [u8; 24], funding: Option<&Value>| -> Value {
            let mut b = json!({
                "asset": "usdc",
                "terms_bytes": BASE64.encode(fiat_terms.encode()),
                "fill_secret": hex_encode(&fiat_fill_secret),
                "escrow_salt": hex_encode(&salt),
                "expected_server_id": hex_encode(&server_id),
                "expected_status": "COMPLETED",
                "expected_recipient_iban_hash": iban_hash,
                "min_amount_cents": "2500",
                "min_timestamp": 1_700_000_000u64,
                "max_timestamp": 1_900_000_000u64,
            });
            if let Some(f) = funding {
                b["funding_joinsplit"] = f.clone();
            }
            b
        };
        let (funding, funding_stmt) =
            funded_escrow_joinsplit(&state, &fiat_terms, &fiat_fill_secret, fiat_salt, 0x0F);

        // A caller naming its own notary committee is refused, even with a funded lock.
        let mut self_notarized = escrow_body(fiat_salt, Some(&funding));
        self_notarized["committee_threshold"] = json!(1);
        self_notarized["committee_seats"] =
            json!([{"scheme": "jorts_ev80", "height": 4, "public_key_b64": BASE64.encode(&pk0)}]);
        let (code, resp) = handle_fiat_escrow(&state, &self_notarized);
        assert_eq!(code, 400, "{resp}");
        assert!(resp["error"].as_str().unwrap().contains("caller-supplied pqtlsn committee refused"));
        // An unfunded lock (the old way: escrow note from thin air) is refused.
        let (code, resp) = handle_fiat_escrow(&state, &escrow_body(fiat_salt, None));
        assert_eq!(code, 400, "{resp}");
        assert!(resp["error"].as_str().unwrap().contains("missing funding_joinsplit"));
        // A funding JoinSplit that does not mint this escrow's note is refused.
        let (code, resp) = handle_fiat_escrow(&state, &escrow_body([0x44u8; 24], Some(&funding)));
        assert_eq!(code, 400, "{resp}");
        assert!(resp["error"].as_str().unwrap().contains("cm_out0"));
        assert_eq!(state.lock().unwrap().spine.tree.len(), 0, "refused locks leave the spine tree untouched");

        let escrow_resp = http_json(
            &agent,
            "POST",
            &format!("{base}/v1/fiat/escrow"),
            Some(escrow_body(fiat_salt, Some(&funding))),
        )
        .unwrap();
        assert_eq!(escrow_resp["registered"], json!(true));
        assert_eq!(escrow_resp["funded"], json!(true));
        assert_eq!(escrow_resp["funding_input_tree"], json!("pool5_l1"));
        assert_eq!(escrow_resp["escrow_leaf_index"], json!("0"));
        let fiat_escrow_id = escrow_resp["escrow_id"].as_str().unwrap().to_string();
        let fiat_escrow_id_bytes = hex_decode_fixed::<32>(&fiat_escrow_id).unwrap();
        assert_eq!(funding_stmt.cm_out0, fiat_escrow_id_bytes);
        {
            // The lock spent the funding deposit off DRGPOOL5: both nullifiers are cross-layer, the
            // escrow note and change sit in the spine tree, and the record is persisted.
            let st = state.lock().unwrap();
            assert!(st.cross_layer_spent_l1.contains(&funding_stmt.nf0));
            assert!(st.cross_layer_spent_l1.contains(&funding_stmt.nf1));
            assert_eq!(st.spine.tree.len(), 2);
            let on_disk = load_persisted_ledger_strict(&st.state_dir).unwrap();
            assert_eq!(on_disk.fiat_escrows.len(), 1);
            assert!(!on_disk.fiat_escrows[0].claimed);
            assert_eq!(on_disk.fiat_escrows[0].funding_input_tree, "pool5_l1");
        }
        // The same funding cannot lock a second escrow: its nullifiers are spent.
        let (code, resp) = handle_fiat_escrow(&state, &escrow_body(fiat_salt, Some(&funding)));
        assert_eq!(code, 409, "{resp}");

        let spec = PqTlsnFiatPaymentSpec {
            expected_status: "COMPLETED".into(),
            expected_recipient_iban_hash: iban_hash.into(),
            min_amount_cents: 2500,
            escrow_usdc_amount: 25_000_000,
        };
        let template_d = spec.template_digest();
        let context_d = spec.context_digest(&fiat_escrow_id_bytes, &usdc_id);
        let sid = [0xA1u8; 32];
        let tid = [0xA2u8; 32];

        let make_endorsements = |stmt: &PqTlsnWireStatement, leaf_num: u32| -> Value {
            let dig = stmt.digest();
            let sig0 = seat0.sign(leaf_num, &dig, &[0xB0u8; 20]).unwrap();
            let sig2 = seat2.sign(leaf_num, &dig, &[0xB2u8; 20]).unwrap();
            json!([
                {
                    "seat": 0,
                    "scheme": "jorts_ev80",
                    "height": notary_height,
                    "public_key_b64": BASE64.encode(&pk0),
                    "signature_b64": BASE64.encode(&sig0),
                },
                {
                    "seat": 2,
                    "scheme": "jorts_ev80",
                    "height": notary_height,
                    "public_key_b64": BASE64.encode(&pk2),
                    "signature_b64": BASE64.encode(&sig2),
                },
            ])
        };

        let (circuit_a, worker_pk) = {
            let st = state.lock().unwrap();
            (
                st.onion_ingress.setup_client_circuit(11, 10, 512).unwrap(),
                st.onion_ingress.worker_public_key().clone(),
            )
        };
        let circuit_b = {
            let st = state.lock().unwrap();
            st.onion_ingress.setup_client_circuit(12, 11, 512).unwrap()
        };

        // 3a. Classical TLS 1.3 group (`GROUP_SECP256R1`) over LIVE `/v1/onion/submit` MUST be rejected
        //     and MUST NOT burn `(sid, tid)`!
        let bad_tls_stmt = PqTlsnWireStatement {
            sid,
            context: context_d,
            time_unix: 1_750_000_000,
            group: GROUP_SECP256R1,
            suite: TLS13_CHACHA20_POLY1305_SHA256,
            server_id,
            template: template_d,
            req_commit: [0x61u8; 32],
            sats_commit: [0x62u8; 32],
            seat_keys,
            share_root,
            engine: PQTLSN_ENGINE_AUTHENTICATED,
            binding: 2,
            split: 1,
            seats: 3,
            threshold: 2,
            transcript_id: tid,
            release: PqTlsnWireRelease::Relayed {
                resp_commit: [0x77u8; 32],
            },
        };
        let bad_fiat_req = serde_json::to_vec(&json!({
            "escrow_id": fiat_escrow_id,
            "wire_statement_b64": BASE64.encode(bad_tls_stmt.to_bytes()),
            "recipient_descriptor_b64": BASE64.encode(taker_desc.encode()),
            "endorsements": make_endorsements(&bad_tls_stmt, 1),
            "payment_status": "COMPLETED",
            "payment_recipient_iban_hash": iban_hash,
            "payment_amount_cents": "2500",
        }))
        .unwrap();
        let pkt_a = seal_onion_blind_submission(
            &circuit_a,
            &worker_pk,
            10,
            OnionBlindRouteKind::PqTlsnFiatCoReceipt,
            ONION_MAX_REPLY_PAYLOAD_LEN,
            &bad_fiat_req,
        )
        .unwrap();
        let pkt_a_wire_b64 = BASE64.encode(pkt_a.packet.to_wire());
        let resp_bad = http_json(
            &agent,
            "POST",
            &format!("{base}/v1/onion/submit"),
            Some(json!({
                "mode": "compact_forward_3hop",
                "packet_wire_b64": pkt_a_wire_b64,
            })),
        )
        .unwrap();
        let bwd_bad = AffineBackwardPacket::from_wire(
            AffineSurbMode::SingleMac,
            &BASE64.decode(resp_bad["reply_packet_wire_b64"].as_str().unwrap()).unwrap(),
        )
        .unwrap();
        let inner_bad: Value =
            serde_json::from_slice(&open_onion_blind_reply(&circuit_a, &pkt_a.surb_state, &bwd_bad).unwrap())
                .unwrap();
        assert_eq!(inner_bad["http_status"], json!(400), "classical TLS must be rejected");

        // 3a'. A statement notarized by a committee of the caller's choosing (valid signatures, but
        //      not the daemon's pinned seats) is refused, and does not burn `(sid, tid)`.
        {
            let rogue: Vec<JortsEv80SigningKey> = (0..3u8)
                .map(|i| JortsEv80SigningKey::generate([0x11 * (i + 1); 32], [0xA0 + i; 20], 4))
                .collect();
            let rogue_pks: Vec<_> = rogue.iter().map(|k| k.public_key()).collect();
            let rogue_stmt = PqTlsnWireStatement {
                seat_keys: pqtlsn_seat_keys_digest(&[&rogue_pks[0], &rogue_pks[1], &rogue_pks[2]]),
                group: GROUP_MLKEM1024,
                ..bad_tls_stmt
            };
            let dig = rogue_stmt.digest();
            let rogue_endorsements: Vec<Value> = [0usize, 2]
                .iter()
                .map(|&i| {
                    json!({
                        "seat": i,
                        "scheme": "jorts_ev80",
                        "height": 4,
                        "public_key_b64": BASE64.encode(&rogue_pks[i]),
                        "signature_b64": BASE64.encode(rogue[i].sign(1, &dig, &[0xB0u8; 20]).unwrap()),
                    })
                })
                .collect();
            let (code, resp) = handle_pqtlsn_fiat_coreceipt(
                &state,
                &json!({
                    "escrow_id": fiat_escrow_id,
                    "wire_statement_b64": BASE64.encode(rogue_stmt.to_bytes()),
                    "recipient_descriptor_b64": BASE64.encode(taker_desc.encode()),
                    "endorsements": rogue_endorsements,
                    "payment_status": "COMPLETED",
                    "payment_recipient_iban_hash": iban_hash,
                    "payment_amount_cents": "2500",
                }),
            );
            assert_eq!(code, 400, "{resp}");
            assert!(resp["error"].as_str().unwrap().contains("pinned committee"), "{resp}");
        }

        // 3b. Valid PQ `GROUP_MLKEM1024` statement with SAME `(sid, tid)` at tick 11 (`B(t2)`) succeeds
        //     end-to-end over HTTP `/v1/onion/submit`!
        let good_tls_stmt = PqTlsnWireStatement {
            sid,
            context: context_d,
            time_unix: 1_750_000_000,
            group: GROUP_MLKEM1024,
            suite: TLS13_CHACHA20_POLY1305_SHA256,
            server_id,
            template: template_d,
            req_commit: [0x61u8; 32],
            sats_commit: [0x62u8; 32],
            seat_keys,
            share_root,
            engine: PQTLSN_ENGINE_AUTHENTICATED,
            binding: 2,
            split: 1,
            seats: 3,
            threshold: 2,
            transcript_id: tid,
            release: PqTlsnWireRelease::Relayed {
                resp_commit: [0x78u8; 32],
            },
        };
        let good_fiat_req = serde_json::to_vec(&json!({
            "escrow_id": fiat_escrow_id,
            "wire_statement_b64": BASE64.encode(good_tls_stmt.to_bytes()),
            "recipient_descriptor_b64": BASE64.encode(taker_desc.encode()),
            "endorsements": make_endorsements(&good_tls_stmt, 2),
            "payment_status": "COMPLETED",
            "payment_recipient_iban_hash": iban_hash,
            "payment_amount_cents": "2500",
        }))
        .unwrap();
        let pkt_b = seal_onion_blind_submission(
            &circuit_b,
            &worker_pk,
            11,
            OnionBlindRouteKind::PqTlsnFiatCoReceipt,
            ONION_MAX_REPLY_PAYLOAD_LEN,
            &good_fiat_req,
        )
        .unwrap();
        let resp_ok = http_json(
            &agent,
            "POST",
            &format!("{base}/v1/onion/submit"),
            Some(json!({
                "mode": "compact_forward_3hop",
                "packet_wire_b64": BASE64.encode(pkt_b.packet.to_wire()),
            })),
        )
        .unwrap();
        let bwd_ok = AffineBackwardPacket::from_wire(
            AffineSurbMode::SingleMac,
            &BASE64.decode(resp_ok["reply_packet_wire_b64"].as_str().unwrap()).unwrap(),
        )
        .unwrap();
        let inner_ok: Value =
            serde_json::from_slice(&open_onion_blind_reply(&circuit_b, &pkt_b.surb_state, &bwd_ok).unwrap())
                .unwrap();
        assert_eq!(inner_ok["http_status"], json!(200), "live PQ-TLSn fiat failed: {inner_ok}");
        assert_eq!(inner_ok["body"]["settled"], json!(true));
        assert_eq!(inner_ok["body"]["route"], json!("pqtlsn_fiat_coreceipt"));
        assert_eq!(inner_ok["body"]["proceeds_leaf_index"], json!("2"));

        // 3b'. Restart: the settled escrow comes back claimed from `ledger.json`, and a fresh
        //      session endorsed by the same pinned seats is refused.
        {
            let mut st = state.lock().unwrap();
            let reloaded = load_persisted_ledger_strict(&st.state_dir).unwrap();
            assert_eq!(reloaded.fiat_escrows.len(), 1);
            assert!(reloaded.fiat_escrows[0].claimed);
            assert_eq!(reloaded.fiat_escrows[0].proceeds_leaf_index, Some(2));
            let cfg = st.cfg.clone();
            let mut onion = OnionBlindRelayerIngress::new(777);
            let rebuilt = rebuild_state_from_ledger(&cfg, &reloaded, &mut onion).unwrap();
            st.ledger = reloaded;
            st.spent_nullifiers = rebuilt.spent_nullifiers;
            st.cross_layer_spent_l1 = rebuilt.cross_layer_spent_l1;
            st.spine = rebuilt.spine;
            st.fiat_replay_guard = rebuilt.fiat_replay_guard;
        }
        let again_stmt = PqTlsnWireStatement {
            sid: [0xC1u8; 32],
            transcript_id: [0xC2u8; 32],
            ..good_tls_stmt.clone()
        };
        let (code, resp) = handle_pqtlsn_fiat_coreceipt(
            &state,
            &json!({
                "escrow_id": fiat_escrow_id,
                "wire_statement_b64": BASE64.encode(again_stmt.to_bytes()),
                "recipient_descriptor_b64": BASE64.encode(taker_desc.encode()),
                "endorsements": make_endorsements(&again_stmt, 3),
                "payment_status": "COMPLETED",
                "payment_recipient_iban_hash": iban_hash,
                "payment_amount_cents": "2500",
            }),
        );
        assert_eq!(code, 409, "settled escrow must stay settled across restart: {resp}");

        // 3c. `#6`: Multi-tick replay `A(t1=10) -> B(t2=11) -> A(t1=10)` MUST be rejected by sliding ring!
        assert!(
            http_json(
                &agent,
                "POST",
                &format!("{base}/v1/onion/submit"),
                Some(json!({
                    "mode": "compact_forward_3hop",
                    "packet_wire_b64": pkt_a_wire_b64,
                })),
            )
            .is_err(),
            "replayed onion packet A(t1) after B(t2) must be rejected"
        );

        // 4. `#2, #10, #33`: LIVE `/v1/intent/swap` proof enforcement + LIVE Dark-CoW netting!
        let alice_vault = WasmPool5Vault::open([0xA1u8; 32], None).unwrap();
        let alice_desc = alice_vault.descriptor();
        let bob_vault = WasmPool5Vault::open([0xB2u8; 32], None).unwrap();
        let bob_desc = bob_vault.descriptor();

        let alice_in = DrgPool5Note::standard(usdc_id, 10_000_000, alice_desc.owner_root, [0x11u8; 24]);
        let bob_in = DrgPool5Note::standard(wsol_id, 50_000_000, bob_desc.owner_root, [0x22u8; 24]);
        let (a_idx, b_idx, pool_root_cow, a_path, b_path) = {
            let mut st = state.lock().unwrap();
            let (ai, _) = st.record_leaf(alice_in.commitment()).unwrap();
            let (bi, rt) = st.record_leaf(bob_in.commitment()).unwrap();
            let (ap, _) = st.tree.opening(ai).unwrap();
            let (bp, _) = st.tree.opening(bi).unwrap();
            st.save_ledger().unwrap();
            (ai, bi, rt, ap, bp)
        };

        let alice_terms = ShieldedCoReceiptTerms {
            sell_mint: usdc_id,
            buy_mint: wsol_id,
            total_sell: 10_000_000,
            start_min_buy: 50_000_000,
            end_min_buy: 50_000_000,
            auction_start_slot: 1,
            auction_end_slot: 100,
            expiry_slot: 10_000,
            min_lot: 1_000_000,
            receive_precommit: alice_desc.owner_root,
            owner_root: alice_desc.owner_root,
            predicate_vk_digest: [0u8; 32],
            linked_context_digest: [0u8; 32],
            nonce: [0x51u8; 32],
        };
        let alice_fs = [0x52u8; 32];
        let alice_os = [0x53u8; 24];

        // 4a. Missing `coreceipt_proof` MUST be rejected (HTTP 400)!
        assert!(
            http_json(
                &agent,
                "POST",
                &format!("{base}/v1/intent/swap"),
                Some(json!({
                    "receive_descriptor": BASE64.encode(alice_desc.encode()),
                    "sell_asset": "usdc",
                    "buy_asset": "wsol",
                    "terms_bytes": BASE64.encode(alice_terms.encode()),
                    "fill_secret": hex_encode(&alice_fs),
                    "order_salt": hex_encode(&alice_os),
                    "allow_dark_cow_netting": true,
                    "settlement_mode": "dark_cow_netting",
                })),
            )
            .is_err(),
            "swap without coreceipt_proof must be rejected"
        );

        let prove_spend_json = |vault: &WasmPool5Vault,
                                owner_root: [u8; 32],
                                note: DrgPool5Note,
                                idx: u32,
                                path: Vec<QuadStep>,
                                terms: &ShieldedCoReceiptTerms,
                                fill_secret: &[u8; 32],
                                order_salt: [u8; 24],
                                asset: [u8; 32],
                                tier: SolanaSecurityTier,
                                ent: [u8; 32]|
         -> Value {
            let req = Pool5SpendRequest::create_coreceipt_order(
                Pool5DepthMode::ProductionD12,
                tier,
                pool_root_cow,
                pool_scope,
                [
                    Pool5VaultInput {
                        note,
                        is_dummy: false,
                        leaf_idx: u64::from(idx),
                        path,
                    },
                    Pool5VaultInput::dummy(POOL_DEPTH, owner_root, [0x77u8; 24]),
                ],
                terms,
                fill_secret,
                order_salt,
                DrgPool5Note::standard(asset, 0, owner_root, [0x78u8; 24]),
                DrgPool5Note::standard(asset, 0, owner_root, [0x79u8; 24]),
                [0u8; 32],
            )
            .unwrap();
            let bundle = vault.prove_spend(&req, &ent).unwrap();
            let st_p = &bundle.statement;
            let pr = bundle.to_proved_slab();
            json!({
                "depth": POOL_DEPTH,
                "security_tier": tier.name(),
                "vk_digest": hex_encode(&pr.vk_digest),
                "statements_root": hex_encode(&pr.statements_root),
                "batch_count": pr.batch_count,
                "statement": {
                    "pool_root": hex_encode(&st_p.pool_root),
                    "pool_scope": hex_encode(&st_p.pool_scope),
                    "nf0": hex_encode(&st_p.nf0),
                    "nf1": hex_encode(&st_p.nf1),
                    "cm_out0": hex_encode(&st_p.cm_out[0]),
                    "cm_out1": hex_encode(&st_p.cm_out[1]),
                    "cm_out2": hex_encode(&st_p.cm_out[2]),
                    "pub_asset": hex_encode(&st_p.pub_asset),
                    "pub_out": st_p.pub_out.to_string(),
                    "binding": hex_encode(&st_p.binding),
                },
                "proof_bytes": BASE64.encode(&pr.proof_bytes),
            })
        };

        // 4b. `Everyday80` downgrade MUST be rejected (`#10`)!
        let alice_ev80 = prove_spend_json(
            &alice_vault,
            alice_desc.owner_root,
            alice_in,
            a_idx,
            a_path.clone(),
            &alice_terms,
            &alice_fs,
            alice_os,
            usdc_id,
            SolanaSecurityTier::Everyday80,
            [0xC1u8; 32],
        );
        assert!(
            http_json(
                &agent,
                "POST",
                &format!("{base}/v1/intent/swap"),
                Some(json!({
                    "receive_descriptor": BASE64.encode(alice_desc.encode()),
                    "sell_asset": "usdc",
                    "buy_asset": "wsol",
                    "terms_bytes": BASE64.encode(alice_terms.encode()),
                    "fill_secret": hex_encode(&alice_fs),
                    "order_salt": hex_encode(&alice_os),
                    "allow_dark_cow_netting": true,
                    "settlement_mode": "dark_cow_netting",
                    "coreceipt_proof": alice_ev80,
                })),
            )
            .is_err(),
            "Everyday80 coreceipt_proof must be rejected"
        );

        // 4c. Valid `Standard128` Alice (USDC->wSOL) queues, then Bob (wSOL->USDC) nets 100% Dark CoW!
        let alice_std = prove_spend_json(
            &alice_vault,
            alice_desc.owner_root,
            alice_in,
            a_idx,
            a_path,
            &alice_terms,
            &alice_fs,
            alice_os,
            usdc_id,
            SolanaSecurityTier::Standard128,
            [0xC2u8; 32],
        );
        let q_resp = http_json(
            &agent,
            "POST",
            &format!("{base}/v1/intent/swap"),
            Some(json!({
                "receive_descriptor": BASE64.encode(alice_desc.encode()),
                "sell_asset": "usdc",
                "buy_asset": "wsol",
                "terms_bytes": BASE64.encode(alice_terms.encode()),
                "fill_secret": hex_encode(&alice_fs),
                "order_salt": hex_encode(&alice_os),
                "allow_dark_cow_netting": true,
                "settlement_mode": "dark_cow_netting",
                "coreceipt_proof": alice_std,
            })),
        )
        .unwrap();
        assert_eq!(q_resp["settlement_route"], json!("dark_cow_queued"));

        let bob_terms = ShieldedCoReceiptTerms {
            sell_mint: wsol_id,
            buy_mint: usdc_id,
            total_sell: 50_000_000,
            start_min_buy: 10_000_000,
            end_min_buy: 10_000_000,
            auction_start_slot: 1,
            auction_end_slot: 100,
            expiry_slot: 10_000,
            min_lot: 1_000_000,
            receive_precommit: bob_desc.owner_root,
            owner_root: bob_desc.owner_root,
            predicate_vk_digest: [0u8; 32],
            linked_context_digest: [0u8; 32],
            nonce: [0x61u8; 32],
        };
        let bob_fs = [0x62u8; 32];
        let bob_os = [0x63u8; 24];
        let bob_std = prove_spend_json(
            &bob_vault,
            bob_desc.owner_root,
            bob_in,
            b_idx,
            b_path,
            &bob_terms,
            &bob_fs,
            bob_os,
            wsol_id,
            SolanaSecurityTier::Standard128,
            [0xC3u8; 32],
        );
        let match_resp = http_json(
            &agent,
            "POST",
            &format!("{base}/v1/intent/swap"),
            Some(json!({
                "receive_descriptor": BASE64.encode(bob_desc.encode()),
                "sell_asset": "wsol",
                "buy_asset": "usdc",
                "terms_bytes": BASE64.encode(bob_terms.encode()),
                "fill_secret": hex_encode(&bob_fs),
                "order_salt": hex_encode(&bob_os),
                "allow_dark_cow_netting": true,
                "settlement_mode": "dark_cow_netting",
                "coreceipt_proof": bob_std,
            })),
        )
        .unwrap();
        assert_eq!(match_resp["settlement_route"], json!("dark_cow_netted"));
        assert_eq!(match_resp["public_amm_volume"], json!("0"));
        assert_eq!(match_resp["sold_amount"], json!("50000000"));
        assert_eq!(match_resp["buy_delivered"], json!("10000000"));
        assert_eq!(match_resp["output_tree"], json!("layerless_spine"));
        assert_eq!(inner_ok["body"]["output_tree"], json!("layerless_spine"));

        // `DRGPOOL5` parity: the only L1 inserts in this flow are the fiat funding deposit and the
        // two deposits above. The fiat escrow and its change, the fiat proceeds, and both Dark CoW
        // proceeds settle outside `DRGPOOL5` and land in the spine mirror, in that order.
        let mut onchain = onchain_pool5_stand_in();
        let funding_deposit = hex_decode_fixed::<32>(&state.lock().unwrap().ledger.leaves[0].note_cm_hex).unwrap();
        onchain.insert_leaf(funding_deposit).unwrap();
        onchain.insert_leaf(alice_in.commitment()).unwrap();
        onchain.insert_leaf(bob_in.commitment()).unwrap();
        {
            let st = state.lock().unwrap();
            check_pool5_mirror_parity(&onchain, &st.tree).unwrap();
            assert_eq!(st.ledger.leaves.len(), 3);
            let spine_cms: Vec<Value> = st
                .ledger
                .spine_leaves
                .iter()
                .map(|e| json!(e.note_cm_hex))
                .collect();
            assert_eq!(
                spine_cms,
                vec![
                    json!(fiat_escrow_id),
                    json!(hex_encode(&funding_stmt.cm_out1)),
                    inner_ok["body"]["proceeds_cm"].clone(),
                    match_resp["buy_proceeds_cm"].clone(),
                    match_resp["peer_proceeds_cm"].clone(),
                ]
            );
            assert_eq!(inner_ok["body"]["proceeds_leaf_index"], json!("2"));
            assert_eq!(match_resp["proceeds_leaf_index"], json!("3"));
            assert_eq!(match_resp["peer_proceeds_leaf_index"], json!("4"));
            assert_eq!(st.ledger.spine_drgdisc2_memos_b64.len(), 3);
            assert!(st.ledger.drgdisc2_memos_b64.is_empty());
            let pos = st.fiat_escrow_pos(&fiat_escrow_id_bytes).unwrap();
            assert!(st.ledger.fiat_escrows[pos].claimed);
            // Netting consumed DRGPOOL5 notes inside the daemon: cross-layer spends.
            assert!(st
                .ledger
                .cross_layer_spent_l1_nullifiers
                .iter()
                .any(|r| r.route == "dark_cow_netting"));
        }

        // 5. `#8, #9`: Authenticated `/v1/admin/sanction` + mandatory PoI on `/v1/relay/joinsplit`!
        assert!(
            http_json(
                &agent,
                "POST",
                &format!("{base}/v1/admin/sanction"),
                Some(json!({"deposit_leaf_idx": "0"})),
            )
            .is_err(),
            "unauthenticated sanction call must be rejected"
        );
        let sanc_resp: Value = agent
            .post(&format!("{base}/v1/admin/sanction"))
            .set("Content-Type", "application/json")
            .set("Authorization", &format!("Bearer {admin_token}"))
            .send_json(json!({"deposit_leaf_idx": "0"}))
            .unwrap()
            .into_json()
            .unwrap();
        assert_eq!(sanc_resp["sanctioned"], json!(true));
        let expected_bad_gap_root = sanc_resp["bad_gap_root"].as_str().unwrap().to_string();

        // Missing `association_proofs` on `/v1/relay/joinsplit` MUST return 400!
        assert!(
            http_json(
                &agent,
                "POST",
                &format!("{base}/v1/relay/joinsplit"),
                Some(json!({
                    "poi_mode": "Both",
                })),
            )
            .is_err(),
            "joinsplit without mandatory association_proofs must be rejected"
        );

        // 6. `#13`: Anchored PayWord channel (`/v1/payword/open` + `/v1/payword/inference`)!
        let tab_id = [0x81u8; 32];
        let allow_id = [0x82u8; 32];
        let pw_seed = [0x83u8; 32];
        let pay_root = payword_iterate(&tab_id, &pool_scope, pw_seed, 16);
        let tick1_pre = payword_iterate(&tab_id, &pool_scope, pw_seed, 15);
        let tick1_frame = TabTickFrame {
            tab_id,
            allowance_id: allow_id,
            tick: 1,
            preimage: tick1_pre,
        };
        // Unanchored channel inference rejected (404).
        assert!(
            http_json(
                &agent,
                "POST",
                &format!("{base}/v1/payword/inference"),
                Some(json!({
                    "tick_frame": BASE64.encode(tick1_frame.to_wire_bytes()),
                    "tick": 1,
                    "tab_id": hex_encode(&tab_id),
                    "allowance_id": hex_encode(&allow_id),
                    "pay_root": hex_encode(&pay_root),
                    "chain_id": hex_encode(&pool_scope),
                    "max_ticks": 16,
                    "unit_price": "1000",
                    "ownerRoot5": hex_encode(&alice_desc.owner_root),
                    "model": TOY_AI_MODEL_NAME,
                    "prompt": "hello",
                })),
            )
            .is_err(),
            "unanchored PayWord tab must be rejected"
        );
        // Open anchored to Alice's deposited leaf `a_idx`.
        let open_pw = http_json(
            &agent,
            "POST",
            &format!("{base}/v1/payword/open"),
            Some(json!({
                "tab_id": hex_encode(&tab_id),
                "allowance_id": hex_encode(&allow_id),
                "pay_root": hex_encode(&pay_root),
                "chain_id": hex_encode(&pool_scope),
                "ownerRoot5": hex_encode(&alice_desc.owner_root),
                "funding_leaf_index": a_idx.to_string(),
                "funding_note_cm": hex_encode(&alice_in.commitment()),
                "max_ticks": 16,
                "unit_price": "1000",
            })),
        )
        .unwrap();
        assert_eq!(open_pw["opened"], json!(true));
        // Spoofed model name rejected (`#13`).
        assert!(
            http_json(
                &agent,
                "POST",
                &format!("{base}/v1/payword/inference"),
                Some(json!({
                    "tick_frame": BASE64.encode(tick1_frame.to_wire_bytes()),
                    "tick": 1,
                    "tab_id": hex_encode(&tab_id),
                    "allowance_id": hex_encode(&allow_id),
                    "pay_root": hex_encode(&pay_root),
                    "chain_id": hex_encode(&pool_scope),
                    "max_ticks": 16,
                    "unit_price": "1000",
                    "ownerRoot5": hex_encode(&alice_desc.owner_root),
                    "model": "Ternary-Bonsai-2-2B",
                    "prompt": "hello",
                })),
            )
            .is_err(),
            "spoofed model name must be rejected"
        );
        // Honest toy model succeeds & exports real sumcheck round polynomials.
        for tick in 1..=2 {
            let frame = TabTickFrame {
                tick,
                preimage: payword_iterate(&tab_id, &pool_scope, pw_seed, 16 - tick),
                ..tick1_frame
            };
            let ai_ok = http_json(
                &agent,
                "POST",
                &format!("{base}/v1/payword/inference"),
                Some(json!({
                    "tick_frame": BASE64.encode(frame.to_wire_bytes()),
                    "tick": tick,
                    "tab_id": hex_encode(&tab_id),
                    "allowance_id": hex_encode(&allow_id),
                    "pay_root": hex_encode(&pay_root),
                    "chain_id": hex_encode(&pool_scope),
                    "max_ticks": 16,
                    "unit_price": "1000",
                    "ownerRoot5": hex_encode(&alice_desc.owner_root),
                    "model": TOY_AI_MODEL_NAME,
                    "prompt": "hello",
                })),
            )
            .unwrap();
            assert_eq!(ai_ok["receipt_verified"], json!(true));
            assert!(ai_ok["receipt"]["sumcheck_round_polys"].is_array());
            assert_eq!(ai_ok["tick"], json!(tick));
            assert_eq!(ai_ok["receipt"]["tick"], json!(tick));
            assert_eq!(ai_ok["accrued_payout"], json!((tick * 1000).to_string()));
        }
        // Replay of tick 1 rejected!
        assert!(
            http_json(
                &agent,
                "POST",
                &format!("{base}/v1/payword/inference"),
                Some(json!({
                    "tick_frame": BASE64.encode(tick1_frame.to_wire_bytes()),
                    "tick": 1,
                    "tab_id": hex_encode(&tab_id),
                    "allowance_id": hex_encode(&allow_id),
                    "pay_root": hex_encode(&pay_root),
                    "chain_id": hex_encode(&pool_scope),
                    "max_ticks": 16,
                    "unit_price": "1000",
                    "ownerRoot5": hex_encode(&alice_desc.owner_root),
                    "model": TOY_AI_MODEL_NAME,
                    "prompt": "hello",
                })),
            )
            .is_err()
        );

        // 7. `#29`: Paged `/v1/sync?after=0&limit=1`!
        let page0 = http_json(&agent, "GET", &format!("{base}/v1/sync?after=0&limit=1"), None).unwrap();
        assert_eq!(page0["page_after"], json!(0));
        assert_eq!(page0["page_limit"], json!(1));
        assert_eq!(page0["paths"].as_object().unwrap().len(), 1);
        assert_eq!(page0["has_more"], json!(true));
        assert_eq!(page0["next_cursor"], json!(1));

        // 8. `#6, #9, #11, #13, #32`: Strict restart replay from persisted `ledger.json`!
        let cfg_clone = { state.lock().unwrap().cfg.clone() };
        let reloaded_ledger = load_persisted_ledger_strict(tmp.path()).unwrap();
        let mut reloaded_onion = OnionBlindRelayerIngress::new(777);
        let reloaded =
            rebuild_state_from_ledger(&cfg_clone, &reloaded_ledger, &mut reloaded_onion).unwrap();
        assert_eq!(hex_encode(&reloaded.bad_gap.root()), expected_bad_gap_root);
        assert!(reloaded.fiat_replay_guard.check_fresh(&sid, &tid).is_err());
        assert_eq!(reloaded.payword_tabs[&(tab_id, allow_id)].verifier.highest_tick(), 2);
        assert!(!reloaded_onion.export_worker_replay_entries().is_empty());
        let mut legacy = reloaded_ledger.clone();
        legacy.payword_channels[0].last_consumed_preimage_hex = None;
        let retired = rebuild_state_from_ledger(
            &cfg_clone, &legacy, &mut OnionBlindRelayerIngress::new(778),
        ).unwrap();
        assert!(!retired.payword_tabs.contains_key(&(tab_id, allow_id)));
        check_pool5_mirror_parity(&onchain, &reloaded.tree).unwrap();
        assert_eq!(reloaded.spine.tree.len(), 5);
        assert_eq!(reloaded.spine.tree.root(), state.lock().unwrap().spine.tree.root());
        assert_eq!(reloaded.cross_layer_spent_l1, state.lock().unwrap().cross_layer_spent_l1);
        assert!(reloaded_ledger.fiat_escrows.iter().all(|e| e.claimed));
    }

    #[test]
    fn flappy_bounty_route_verifies_lean_slbc_and_rejects_tamper_replay_unfunded() {
        use dsig_field::keccak::{round, RC12};

        let (_tmp, state) = test_daemon_state();
        let circ = flappy_run_slbc_circuit();
        let dungeon_root = [0x11u8; 32];
        let tape_commit = [0x22u8; 32];
        let causal_root = [0x33u8; 32];
        let bounty_app_tag = [0x44u8; 32];
        let winner_root = [0x55u8; 32];
        let note_cm = [0x66u8; 32];
        let prover_secret = [0x77u8; 32];
        let final_score = 1364u32;
        let ticks = 758u64;
        let crystals = 6u32;
        let portals = 2u32;
        let bounty_amount = 250_000_000u64;

        let le64 = |b: &[u8]| u64::from_le_bytes(b.try_into().unwrap());
        let ts256_trace = |pfx: &[u8], words: &[u64]| -> ([u64; 325], [u8; 32]) {
            let mut block = [0u8; 136];
            block[..pfx.len()].copy_from_slice(pfx);
            for (i, &w) in words.iter().enumerate() {
                let off = pfx.len() + 8 * i;
                block[off..off + 8].copy_from_slice(&w.to_le_bytes());
            }
            block[pfx.len() + words.len() * 8] ^= 0x1F;
            block[135] ^= 0x80;
            let mut st = [0u64; 25];
            for lane in 0..17 {
                st[lane] = le64(&block[8 * lane..8 * lane + 8]);
            }
            let mut tr = [0u64; 325];
            tr[..25].copy_from_slice(&st);
            for (r, &rc) in RC12.iter().enumerate() {
                round(&mut st, rc);
                tr[(r + 1) * 25..(r + 2) * 25].copy_from_slice(&st);
            }
            let mut dig = [0u8; 32];
            for i in 0..4 {
                dig[8 * i..8 * i + 8].copy_from_slice(&st[i].to_le_bytes());
            }
            (tr, dig)
        };

        let to_w4 = |a: &[u8; 32]| -> [u64; 4] { core::array::from_fn(|i| le64(&a[8 * i..8 * i + 8])) };
        let sec_w = to_w4(&prover_secret);
        let dr_w = to_w4(&dungeon_root);
        let tc_w = to_w4(&tape_commit);
        let cr_w = to_w4(&causal_root);
        let ba_w = to_w4(&bounty_app_tag);
        let wr_w = to_w4(&winner_root);

        let mut pk_in = [0u64; 8];
        pk_in[0..4].copy_from_slice(&sec_w);
        pk_in[4..8].copy_from_slice(&dr_w);
        let (pk_tr, prover_pk_commit) = ts256_trace(b"FDPK001", &pk_in);

        let mut s1_in = [0u64; 16];
        s1_in[0..4].copy_from_slice(&sec_w);
        s1_in[4..8].copy_from_slice(&dr_w);
        s1_in[8..12].copy_from_slice(&tc_w);
        s1_in[12..16].copy_from_slice(&cr_w);
        let (s1_tr, h1) = ts256_trace(b"FDRUN1A", &s1_in);

        let mut s2_in = [0u64; 16];
        s2_in[0..4].copy_from_slice(&to_w4(&h1));
        s2_in[4..8].copy_from_slice(&ba_w);
        s2_in[8..12].copy_from_slice(&wr_w);
        s2_in[12] = final_score as u64;
        s2_in[13] = ticks;
        s2_in[14] = (crystals as u64) | ((portals as u64) << 32);
        s2_in[15] = bounty_amount;
        let (s2_tr, attest) = ts256_trace(b"FDRUN1B", &s2_in);

        let mut pub_io = [0u64; 35];
        pub_io[0..4].copy_from_slice(&dr_w);
        pub_io[4..8].copy_from_slice(&tc_w);
        pub_io[8..12].copy_from_slice(&cr_w);
        pub_io[12..16].copy_from_slice(&ba_w);
        pub_io[16..20].copy_from_slice(&wr_w);
        pub_io[20..24].copy_from_slice(&to_w4(&prover_pk_commit));
        pub_io[24..28].copy_from_slice(&to_w4(&attest));
        pub_io[28] = final_score as u64;
        pub_io[29] = ticks;
        pub_io[30] = (crystals as u64) | ((portals as u64) << 32);
        pub_io[31] = bounty_amount;
        pub_io[32] = 1;
        pub_io[33] = 1;
        pub_io[34] = 1;

        let mut witness = Vec::with_capacity(circ.num_words());
        witness.extend_from_slice(&pub_io);
        witness.extend_from_slice(&sec_w);
        witness.push(u64::MAX << bounty_amount.trailing_zeros());
        witness.push(u64::MAX);
        witness.push(u64::MAX << ticks.trailing_zeros());
        witness.push(u64::MAX);
        witness.extend_from_slice(&pk_tr);
        witness.extend_from_slice(&s1_tr);
        witness.extend_from_slice(&s2_tr);

        let mut ctx = Vec::with_capacity(384);
        ctx.extend_from_slice(b"FLAPPY_DREGGON/RUN_SEAL/v2");
        ctx.extend_from_slice(&dungeon_root);
        ctx.extend_from_slice(&tape_commit);
        ctx.extend_from_slice(&causal_root);
        ctx.extend_from_slice(&(ticks - 1).to_le_bytes());
        for w in [0u64; 8] {
            ctx.extend_from_slice(&w.to_le_bytes());
        }
        ctx.extend_from_slice(&final_score.to_le_bytes());
        ctx.extend_from_slice(&ticks.to_le_bytes());
        ctx.extend_from_slice(&crystals.to_le_bytes());
        ctx.extend_from_slice(&portals.to_le_bytes());
        ctx.extend_from_slice(&[1, 1, 1]);
        ctx.extend_from_slice(&bounty_amount.to_le_bytes());
        ctx.extend_from_slice(&winner_root);
        ctx.extend_from_slice(&bounty_app_tag);
        ctx.extend_from_slice(&note_cm);
        ctx.extend_from_slice(&prover_pk_commit);
        ctx.extend_from_slice(&attest);

        let mut rng = XofRng::from_seed([0x88u8; 32]);
        let proof = MicroVoleithProver::prove_slab_circuit_with_rng(
            MicroVoleithProfile::Fast128,
            circ,
            &pub_io,
            &witness,
            &ctx,
            &mut rng,
        )
        .expect("Lean-SLBC prove ok");
        let proof_bytes = proof.to_bytes();

        let mut wire = Vec::with_capacity(420 + proof_bytes.len());
        wire.extend_from_slice(FLAPPY_FDRP_MAGIC);
        wire.push(MicroVoleithProfile::Fast128.id());
        wire.extend_from_slice(&dungeon_root);
        wire.extend_from_slice(&tape_commit);
        wire.extend_from_slice(&causal_root);
        wire.extend_from_slice(&(ticks - 1).to_le_bytes());
        for w in [0u64; 8] {
            wire.extend_from_slice(&w.to_le_bytes());
        }
        wire.extend_from_slice(&final_score.to_le_bytes());
        wire.extend_from_slice(&ticks.to_le_bytes());
        wire.extend_from_slice(&crystals.to_le_bytes());
        wire.extend_from_slice(&portals.to_le_bytes());
        wire.extend_from_slice(&[1, 1, 1]);
        wire.extend_from_slice(&bounty_amount.to_le_bytes());
        wire.extend_from_slice(&winner_root);
        wire.extend_from_slice(&bounty_app_tag);
        wire.extend_from_slice(&note_cm);
        wire.extend_from_slice(&prover_pk_commit);
        wire.extend_from_slice(&attest);
        wire.extend_from_slice(&(proof_bytes.len() as u32).to_le_bytes());
        wire.extend_from_slice(&proof_bytes);
        let wire_hex = hex_encode(&wire);

        // 1. Unfunded escrow MUST return HTTP 404!
        let (st_404, _) = handle_flappy_bounty(
            &state,
            &json!({"action": "claim", "proof_hex": wire_hex}),
        );
        assert_eq!(st_404, 404);

        // 2. Register funded escrow -> HTTP 200!
        let (st_reg, _) = handle_flappy_bounty(
            &state,
            &json!({
                "action": "create_escrow",
                "escrow_id_hex": hex_encode(&bounty_app_tag),
                "dungeon_root_hex": hex_encode(&dungeon_root),
                "prover_pk_commit_hex": hex_encode(&prover_pk_commit),
                "bounty_amount_str": bounty_amount.to_string(),
            }),
        );
        assert_eq!(st_reg, 200);

        // 3. Tampered score=9999 in wire proof MUST return HTTP 400!
        let mut bad_wire = wire.clone();
        bad_wire[177..181].copy_from_slice(&9999u32.to_le_bytes());
        let (st_bad, _) = handle_flappy_bounty(
            &state,
            &json!({"action": "claim", "proof_hex": hex_encode(&bad_wire)}),
        );
        assert_eq!(st_bad, 400);

        // 4. Genuine Lean-SLBC FDRP0002 claim settles -> HTTP 200!
        let (st_ok, resp_ok) = handle_flappy_bounty(
            &state,
            &json!({"action": "claim", "proof_hex": wire_hex}),
        );
        assert_eq!(st_ok, 200, "flappy bounty claim failed: {resp_ok}");
        assert_eq!(resp_ok["claimed"], json!(true));
        assert_eq!(resp_ok["final_score"], json!(final_score));

        // 5. Replay / double-claim MUST return HTTP 409!
        let (st_dup, _) = handle_flappy_bounty(
            &state,
            &json!({"action": "claim", "proof_hex": wire_hex}),
        );
        assert_eq!(st_dup, 409);
    }

    /// Stand-in for the on-chain `DRGPOOL5` account: a real `Pool5State` that only ever sees the
    /// inserts `DRGPOOL5` itself performs (deposits, `EXECUTE_POOL5_JOINSPLIT` outputs).
    fn onchain_pool5_stand_in() -> Pool5State<Box<[u8]>> {
        use dreggference_wire::anon_pool::ZK_RECEIPT_TIER_STANDARD128;
        use dreggference_wire::pool5::Pool5Params;
        Pool5State::new_boxed(&Pool5Params {
            pool_id: [0x11; 32],
            cluster_genesis: [0x33; 32],
            verifier_program: [0x55; 32],
            spend_vk_digest: [0x61; 32],
            coreceipt_fill_vk_digest: [0x62; 32],
            payword_vk_digest: [0x63; 32],
            joinsplit_vk_digest: [0x64; 32],
            depth: POOL_DEPTH as u8,
            bump: 255,
            min_security_tier: ZK_RECEIPT_TIER_STANDARD128,
        })
        .unwrap()
    }

    fn joinsplit_public(pool_root: [u8; 32], tag: u8, pool_scope: [u8; 32]) -> Pool5JoinSplitPublic {
        Pool5JoinSplitPublic {
            pool_root,
            pool_scope,
            nf0: [tag; 32],
            nf1: [tag ^ 0x80; 32],
            cm_out0: [tag.wrapping_add(1); 32],
            cm_out1: [tag.wrapping_add(2); 32],
            pub_asset: [0u8; 32],
            public_withdraw_amount: 0,
            relayer_fee: 0,
            relayer_recipient_binding: [0u8; 32],
            poi_link_commit0: [0u8; 32],
            poi_link_commit1: [0u8; 32],
        }
    }

    #[test]
    fn layerless_spine_joinsplit_outputs_keep_pool5_parity_across_restart() {
        let (dir, state) = test_daemon_state();
        let mut onchain = onchain_pool5_stand_in();
        let mut st = state.lock().unwrap();
        let pool_scope = hex_decode_fixed::<32>(&st.cfg.pool_scope_hex).unwrap();

        // Two deposits land in DRGPOOL5 and in the L1 mirror.
        for cm in [[0xA1u8; 32], [0xA2u8; 32]] {
            st.record_leaf(cm).unwrap();
            onchain.insert_leaf(cm).unwrap();
        }
        check_pool5_mirror_parity(&onchain, &st.tree).unwrap();
        let l1_root = st.tree.root();

        // A Layerless Spine JoinSplit spending those deposits: settled on ZkSpineVault only.
        let spine_js = joinsplit_public(l1_root, 0x10, pool_scope);
        assert_eq!(
            st.joinsplit_input_tree(&l1_root, JoinSplitSettlement::LayerlessSpine, None),
            Ok(LeafTree::Pool5L1)
        );
        assert_eq!(st.leaf_count_of(LeafTree::LayerlessSpine), 0);
        let (s0, s1, spine_root) = st
            .commit_joinsplit_outputs(
                JoinSplitSettlement::LayerlessSpine,
                LeafTree::Pool5L1,
                &spine_js,
                fixture_pair(LeafTree::LayerlessSpine),
                "spine-sig",
            )
            .unwrap();
        assert_eq!((s0, s1), (0, 1));

        // The old behaviour (outputs appended to the L1 mirror) is exactly what tripped the
        // startup parity rejection.
        let mut legacy_l1 = st.tree.clone();
        legacy_l1.insert(spine_js.cm_out0).unwrap();
        legacy_l1.insert(spine_js.cm_out1).unwrap();
        assert!(check_pool5_mirror_parity(&onchain, &legacy_l1).is_err());

        // L1 mirror untouched; spine mirror carries the outputs, its roots, and its memos.
        check_pool5_mirror_parity(&onchain, &st.tree).unwrap();
        assert_eq!(st.tree.root(), l1_root);
        assert_eq!(st.ledger.leaves.len(), 2);
        assert_eq!(st.ledger.spine_leaves.len(), 2);
        assert_eq!(st.ledger.spine_leaves[1].note_cm_hex, hex_encode(&spine_js.cm_out1));
        assert!(st.ledger.spine_leaves[0].discovery_v3.is_some());
        assert!(st.ledger.drgdisc2_memos_b64.is_empty());
        assert_eq!(st.spine.tree.root(), spine_root);
        assert!(st.spine.known_roots.contains(&spine_root));
        assert!(!st.known_roots.contains(&spine_root));
        assert!(st.spent_nullifiers.contains(&spine_js.nf0) && st.spent_nullifiers.contains(&spine_js.nf1));

        // A spine output is spendable on the spine against spine PoI roots, never on DRGPOOL5.
        assert_eq!(
            st.joinsplit_input_tree(&spine_root, JoinSplitSettlement::LayerlessSpine, None),
            Ok(LeafTree::LayerlessSpine)
        );
        assert!(st.joinsplit_input_tree(&spine_root, JoinSplitSettlement::DirectL1, None).is_err());
        assert_eq!(
            st.association_roots_of(LeafTree::LayerlessSpine),
            (st.spine.clean_assoc.root(), st.spine.bad_gap.root())
        );

        // A direct-L1 JoinSplit is inserted by DRGPOOL5 and so by the L1 mirror.
        let l1_js = joinsplit_public(l1_root, 0x20, pool_scope);
        let (d0, d1, l1_after) = st
            .commit_joinsplit_outputs(JoinSplitSettlement::DirectL1, LeafTree::Pool5L1, &l1_js, fixture_pair(LeafTree::Pool5L1), "l1-sig")
            .unwrap();
        assert_eq!((d0, d1), (2, 3));
        onchain.insert_leaf(l1_js.cm_out0).unwrap();
        onchain.insert_leaf(l1_js.cm_out1).unwrap();
        check_pool5_mirror_parity(&onchain, &st.tree).unwrap();
        assert_eq!(onchain.current_root(), l1_after);
        assert_eq!(st.spine.tree.len(), 2);

        // `/v1/sync` serves spine openings from the spine tree, separately from L1 openings.
        let spine_open0 = st.spine.tree.opening(0).unwrap().0;
        let l1_open0 = st.tree.opening(0).unwrap().0;
        let spine_assoc = st.spine.clean_assoc.inclusion_proof(0, spine_js.cm_out0).unwrap();
        drop(st);
        let (sync_st, sync) = handle_sync(&state, 0, DEFAULT_SYNC_PAGE_LIMIT);
        assert_eq!(sync_st, 200);
        assert_eq!(sync["leaf_count"], json!(4));
        assert_eq!(sync["pool_root"], json!(hex_encode(&l1_after)));
        assert_eq!(sync["paths"]["0"], quad_steps_to_json(&l1_open0));
        let spine_sync = &sync["spine_tree"];
        assert_eq!(spine_sync["leaf_count"], json!(2));
        assert_eq!(spine_sync["pool_root"], json!(hex_encode(&spine_root)));
        assert_eq!(spine_sync["paths"]["0"], quad_steps_to_json(&spine_open0));
        assert_ne!(spine_sync["paths"]["0"], sync["paths"]["0"]);
        assert_eq!(spine_sync["drgdisc3_pairs"][0]["first_leaf_index"], "0");
        assert_eq!(sync["drgdisc3_pairs"][0]["first_leaf_index"], "2");
        let w0 = &spine_sync["association_witnesses"][0];
        assert_eq!(w0["note_cm"], json!(hex_encode(&spine_js.cm_out0)));
        assert_eq!(w0["clean_path"], quad_steps_to_json(&spine_assoc.1));

        // Restart: replay `ledger.json`, then the same startup parity check `cmd_serve` runs.
        let reloaded_ledger = load_persisted_ledger_strict(dir.path()).unwrap();
        let cfg = state.lock().unwrap().cfg.clone();
        let mut onion = OnionBlindRelayerIngress::new(777);
        let rebuilt = rebuild_state_from_ledger(&cfg, &reloaded_ledger, &mut onion).unwrap();
        check_pool5_mirror_parity(&onchain, &rebuilt.tree).unwrap();
        assert_eq!(rebuilt.spine.tree.root(), spine_root);
        assert!(rebuilt.spine.known_roots.contains(&spine_root));
        assert!(!rebuilt.known_roots.contains(&spine_root));
        assert_eq!(rebuilt.spine.clean_assoc.root(), state.lock().unwrap().spine.clean_assoc.root());

    }

    #[test]
    fn failed_spine_joinsplit_commit_rolls_back_spine_and_l1_mirrors() {
        let (dir, state) = test_daemon_state();
        let mut st = state.lock().unwrap();
        let pool_scope = hex_decode_fixed::<32>(&st.cfg.pool_scope_hex).unwrap();
        st.record_leaf([0xB1; 32]).unwrap();
        let l1_root = st.tree.root();
        let spine_root_before = st.spine.tree.root();
        let ledger_before = serde_json::to_value(&st.ledger).unwrap();

        // Persisting into a missing directory fails after every in-memory insert has happened.
        st.state_dir = dir.path().join("missing");
        let js = joinsplit_public(l1_root, 0x30, pool_scope);
        let err = st
            .commit_joinsplit_outputs(
                JoinSplitSettlement::LayerlessSpine,
                LeafTree::Pool5L1,
                &js,
                fixture_pair(LeafTree::LayerlessSpine),
                "sig",
            )
            .unwrap_err();
        assert!(err.contains("ledger"), "{err}");

        assert_eq!(st.spine.tree.len(), 0);
        assert_eq!(st.spine.tree.root(), spine_root_before);
        assert_eq!(st.spine.known_roots.len(), 1);
        assert_eq!(st.tree.root(), l1_root);
        assert!(!st.spent_nullifiers.contains(&js.nf0));
        assert!(st.cross_layer_spent_l1.is_empty());
        assert_eq!(serde_json::to_value(&st.ledger).unwrap(), ledger_before);
    }

    /// JSON `joinsplit` object of a proven statement, as a wallet submits it.
    fn joinsplit_json(stmt: &Pool5JoinSplitPublic, proved: &ProvedSlab) -> Value {
        json!({
            "depth": POOL_DEPTH,
            "security_tier": "Standard128",
            "vk_digest": hex_encode(&proved.vk_digest),
            "statements_root": hex_encode(&proved.statements_root),
            "batch_count": proved.batch_count,
            "statement": {
                "pool_root": hex_encode(&stmt.pool_root),
                "pool_scope": hex_encode(&stmt.pool_scope),
                "nf0": hex_encode(&stmt.nf0),
                "nf1": hex_encode(&stmt.nf1),
                "cm_out0": hex_encode(&stmt.cm_out0),
                "cm_out1": hex_encode(&stmt.cm_out1),
                "pub_asset": hex_encode(&stmt.pub_asset),
                "public_withdraw_amount": stmt.public_withdraw_amount.to_string(),
                "relayer_fee": stmt.relayer_fee.to_string(),
                "relayer_recipient_binding": hex_encode(&stmt.relayer_recipient_binding),
                "poi_link_commit0": hex_encode(&stmt.poi_link_commit0),
                "poi_link_commit1": hex_encode(&stmt.poi_link_commit1),
            },
            "proof_bytes": BASE64.encode(&proved.proof_bytes),
        })
    }

    fn poi_proof_json(s: &Pool5PoiPublic, p: &MicroVoleithProof) -> Value {
        json!({
            "depth": POI_DEPTH,
            "profile": "Qrom128",
            "statement": {
                "pool_scope": hex_encode(&s.pool_scope),
                "bus_schema": s.bus_schema.to_string(),
                "poi_link_commit": hex_encode(&s.poi_link_commit),
                "clean_assoc_root": hex_encode(&s.clean_assoc_root),
                "bad_gap_root": hex_encode(&s.bad_gap_root),
                "mode": "Both",
            },
            "proof_bytes": BASE64.encode(p.to_bytes()),
        })
    }

    /// The `funding_joinsplit` a maker's wallet builds for a fiat escrow: a fresh `DRGPOOL5` deposit
    /// (recorded in the L1 mirror) worth `total_sell + 1_000`, spent by a real `Standard128`
    /// `Pool5JoinSplit` into `terms.initial_note(fill_secret, escrow_salt)` plus `1_000` of change,
    /// with both `Qrom128` PoI proofs against the current L1 association roots.
    fn funded_escrow_joinsplit(
        state: &Arc<Mutex<DaemonState>>,
        terms: &ShieldedCoReceiptTerms,
        fill_secret: &[u8; 32],
        escrow_salt: [u8; 24],
        seed: u8,
    ) -> (Value, Pool5JoinSplitPublic) {
        let sk = [seed; 32];
        let guard = [0u8; 32];
        let owner_root = pool5_owner_root(&pool5_pk_prf(&sk), &guard);
        let deposit = DrgPool5Note::standard(terms.sell_mint, terms.total_sell + 1_000, owner_root, [seed ^ 0x5A; 24]);
        let mut st = state.lock().unwrap();
        let pool_scope = hex_decode_fixed::<32>(&st.cfg.pool_scope_hex).unwrap();
        let relayer = st.relayer.pubkey().to_bytes();
        let (dep_idx, pool_root) = st.record_leaf(deposit.commitment()).unwrap();
        st.save_ledger().unwrap();
        let (path, _) = st.tree.opening(dep_idx).unwrap();
        let (clean_root, bad_root) = (st.clean_assoc.root(), st.bad_gap.root());
        let (assoc_idx, clean_path) = st
            .clean_assoc
            .inclusion_proof(u64::from(dep_idx), deposit.commitment())
            .unwrap();
        let (gap_lo, gap_hi, gap_slot, gap_path) = st.bad_gap.exclusion_proof(u64::from(dep_idx)).unwrap();
        drop(st);

        let (bus0, bus1) = ([seed ^ 0x11; 32], [seed ^ 0x22; 32]);
        let inp0 = Pool5JoinSplitInput {
            is_dummy: false,
            sk_spend: sk,
            guardian_policy_root: guard,
            note: deposit,
            leaf_idx: u64::from(dep_idx),
            path,
            bus_salt: bus0,
        };
        let mut inp1 = Pool5JoinSplitInput::dummy_from_os(POOL_DEPTH, sk, guard, terms.sell_mint).unwrap();
        inp1.bus_salt = bus1;
        let change = DrgPool5Note::standard(terms.sell_mint, 1_000, owner_root, [seed ^ 0x33; 24]);
        let memo_hash = pool5_joinsplit_memo_hash(&[]);
        let relayer_terms = Pool5JoinSplitRelayerTerms {
            recipient: [0u8; 32],
            relayer,
            relayer_fee: 0,
            public_withdraw_amount: 0,
            target_chain_scope: pool_scope,
            memo_hash,
        };
        let wit = Pool5JoinSplitWitness::atomic_coreceipt_with_relayer(
            POOL_DEPTH,
            pool_root,
            pool_scope,
            [inp0, inp1.clone()],
            terms,
            fill_secret,
            escrow_salt,
            change,
            relayer_terms,
        )
        .unwrap();
        let (stmt, _, proved) = prove_pool5_joinsplit(&wit, SolanaSecurityTier::Standard128).unwrap();
        let poi0 = Pool5PoiWitness {
            depth: POI_DEPTH,
            pool_scope,
            bus_schema: POOL5_POI_BUS_SCHEMA_V1,
            clean_assoc_root: clean_root,
            bad_gap_root: bad_root,
            mode: PoiMode::Both,
            is_dummy: false,
            note_cm: deposit.commitment(),
            deposit_leaf_idx: u64::from(dep_idx),
            bus_salt: bus0,
            assoc_leaf_idx: assoc_idx,
            clean_path,
            bad_gap_lo: gap_lo,
            bad_gap_hi: gap_hi,
            gap_slot_idx: gap_slot,
            gap_path,
        };
        let poi1 = Pool5PoiWitness::dummy_for_joinsplit(
            POI_DEPTH,
            pool_scope,
            clean_root,
            bad_root,
            PoiMode::Both,
            inp1.note.commitment(),
            inp1.leaf_idx,
            bus1,
        );
        let (s0, p0) = prove_poi_micro_voleith(&poi0, MicroVoleithProfile::Qrom128).unwrap();
        let (s1, p1) = prove_poi_micro_voleith(&poi1, MicroVoleithProfile::Qrom128).unwrap();
        let body = json!({
            "joinsplit": joinsplit_json(&stmt, &proved),
            "memo_hash": hex_encode(&memo_hash),
            "poi_mode": "Both",
            "association_proofs": [poi_proof_json(&s0, &p0), poi_proof_json(&s1, &p1)],
        });
        (body, stmt)
    }

    /// The devnet notary signing keys the daemon pinned in `state_dir`.
    fn devnet_notary_keys(state_dir: &Path) -> Vec<JortsEv80SigningKey> {
        (0..DEVNET_NOTARY_SEATS)
            .map(|i| {
                let seed = read_secret_keyfile_0600(&state_dir.join(format!("pqtlsn_notary_seat_{i}.key"))).unwrap();
                devnet_notary_signing_key(&seed)
            })
            .collect()
    }

    fn fixture_pair(tree: LeafTree) -> Box<DiscoveryPair> {
        use dreggference_wire::pool5_discovery::frame_v3;
        let mut envelope = vec![0; NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES];
        envelope[..8].copy_from_slice(b"DRGDISC2");
        let at = envelope.len() - 516;
        envelope[at..at + 4].copy_from_slice(&512u32.to_le_bytes());
        let tree_id = if tree == LeafTree::Pool5L1 { TREE_POOL5_L1 } else { TREE_LAYERLESS_SPINE };
        let frames = [0, 1].map(|slot| frame_v3(&envelope, tree_id, slot).unwrap());
        Box::new(DiscoveryPair {
            tx_signature: String::new(),
            memo_hash: hex_encode(&pool5_joinsplit_memo_hash(&[&frames[0], &frames[1]])),
            memos: frames.map(|frame| BASE64.encode(frame)),
        })
    }

    /// A relay body for `stmt` with a placeholder proof: every check that precedes host proof
    /// verification (depth, tier, leaf index, scope, input tree, nullifiers) runs on it.
    fn unproven_relay_body(stmt: &Pool5JoinSplitPublic, settlement: &str) -> Value {
        let tree = JoinSplitSettlement::parse(settlement).unwrap().output_tree();
        let pair = fixture_pair(tree);
        let proved = ProvedSlab {
            vk_digest: [0x99; 32],
            statements_root: [0x98; 32],
            batch_count: 1,
            security_tier: SolanaSecurityTier::Standard128.tag(),
            proof_bytes: vec![0u8; 8],
        };
        json!({
            "joinsplit": joinsplit_json(stmt, &proved),
            "memo_hash": pair.memo_hash,
            "drgdisc3_memos": pair.memos,
            "settlement_mode": settlement,
            "output_tree": tree.as_str(),
        })
    }

    #[test]
    fn discovery_v3_overlapping_spine_appends_roundtrip_in_leaf_order() {
        use dreggference_sdk::dreggfi_router::{seal_dreggfi_joinsplit_memo, DreggFiClientWallet};
        let (dir, state) = test_daemon_state();
        let mut st = state.lock().unwrap();
        let scope = hex_decode_fixed::<32>(&st.cfg.pool_scope_hex).unwrap();
        let recipient = DreggFiClientWallet::from_webauthn_prf([0x42; 32], None).unwrap();
        let asset = [0x11; 32];
        let guard = [0; 32];
        let sk = [0x52; 32];
        let payer = pool5_owner_root(&pool5_pk_prf(&sk), &guard);
        let deposits = [0x71u8, 0x72].map(|salt| DrgPool5Note::standard(asset, 100, payer, [salt; 24]));
        for d in &deposits {
            st.record_leaf(d.commitment()).unwrap();
        }
        let pool_root = st.tree.root();
        let (clean, gap) = st.association_roots_of(LeafTree::Pool5L1);
        // Both senders prove before either output is appended. The input
        // association snapshot remains current when only the spine advances.
        let bodies = [0usize, 1].map(|i| {
            let deposit = deposits[i];
            let notes = [0x91u8, 0xA1].map(|salt| {
                DrgPool5Note::standard(asset, 50, recipient.owner_root(), [salt + i as u8; 24])
            });
            let frames = [0, 1].map(|slot| {
                seal_dreggfi_joinsplit_memo(&recipient.descriptor(), &scope, &notes, TREE_LAYERLESS_SPINE, slot).unwrap()
            });
            let memo_hash = pool5_joinsplit_memo_hash(&[&frames[0], &frames[1]]);
            let cm = deposit.commitment();
            let (assoc_leaf_idx, clean_path) = st.clean_assoc.inclusion_proof(i as u64, cm).unwrap();
            let (bad_gap_lo, bad_gap_hi, gap_slot_idx, gap_path) = st.bad_gap.exclusion_proof(i as u64).unwrap();
            let bus_salt = [0x11 + i as u8; 32];
            let real = Pool5JoinSplitInput {
                is_dummy: false, sk_spend: sk, guardian_policy_root: guard,
                note: deposit, leaf_idx: i as u64, path: st.tree.opening(i as u32).unwrap().0, bus_salt,
            };
            let dummy = Pool5JoinSplitInput::dummy_from_os(POOL_DEPTH, sk, guard, asset).unwrap();
            let poi = [
                Pool5PoiWitness {
                    depth: POI_DEPTH, pool_scope: scope, bus_schema: POOL5_POI_BUS_SCHEMA_V1,
                    clean_assoc_root: clean, bad_gap_root: gap, mode: PoiMode::Both, is_dummy: false,
                    note_cm: cm, deposit_leaf_idx: i as u64, bus_salt, assoc_leaf_idx, clean_path,
                    bad_gap_lo, bad_gap_hi, gap_slot_idx, gap_path,
                },
                Pool5PoiWitness::dummy_for_joinsplit(
                    POI_DEPTH, scope, clean, gap, PoiMode::Both, dummy.note.commitment(), dummy.leaf_idx, dummy.bus_salt,
                ),
            ];
            let witness = Pool5JoinSplitWitness {
                depth: POOL_DEPTH, pool_root, pool_scope: scope, tx_asset_id: asset,
                inputs: [real, dummy], out_note0: notes[0], out_note1: notes[1],
                relayer_terms: Pool5JoinSplitRelayerTerms {
                    recipient: [0; 32], relayer: st.relayer.pubkey().to_bytes(), relayer_fee: 0,
                    public_withdraw_amount: 0, target_chain_scope: scope, memo_hash,
                },
            };
            let (stmt, _, proof) = prove_pool5_joinsplit(&witness, SolanaSecurityTier::Standard128).unwrap();
            let proofs = poi.map(|w| {
                let (s, p) = prove_poi_micro_voleith(&w, MicroVoleithProfile::Qrom128).unwrap();
                poi_proof_json(&s, &p)
            });
            json!({
                "joinsplit": joinsplit_json(&stmt, &proof),
                "output_tree": "layerless_spine",
                "drgdisc3_memos": [BASE64.encode(&frames[0]), BASE64.encode(&frames[1])],
                "memo_hash": hex_encode(&memo_hash),
                "poi_mode": "Both",
                "association_proofs": proofs,
            })
        });
        let settlement = JoinSplitSettlement::LayerlessSpine;
        let (req, _) = parse_relay_request(&bodies[0], settlement).unwrap();
        let mut mixed = bodies[0].clone();
        mixed["expected_leaf_index"] = json!(0);
        assert!(parse_relay_request(&mixed, settlement).is_err());
        mixed.as_object_mut().unwrap().remove("expected_leaf_index");
        mixed["drgdisc2_memos"] = json!([]);
        assert!(parse_relay_request(&mixed, settlement).is_err());
        let mut swapped = bodies[0].clone();
        swapped["drgdisc3_memos"].as_array_mut().unwrap().swap(0, 1);
        assert!(parse_relay_request(&swapped, settlement).is_err());
        let mut relabeled = bodies[0].clone();
        relabeled["output_tree"] = json!("pool5_l1");
        assert!(parse_relay_request(&relabeled, settlement).is_err());
        assert!(parse_relay_request(&bodies[0], JoinSplitSettlement::DirectL1).is_err());

        for (i, body) in bodies.iter().enumerate() {
            let (req, pair) = parse_relay_request(body, settlement).unwrap();
            let source = verify_joinsplit_request(&st, &req, body, settlement).unwrap();
            assert_eq!(source, LeafTree::Pool5L1);
            // Exercise the same post-confirmation commit without submitting a live transaction.
            let (first, last, _) = st.commit_joinsplit_outputs(
                settlement, source, &req.stmt, pair, &format!("spine-{i}"),
            ).unwrap();
            assert_eq!((first as usize, last as usize), (2 * i, 2 * i + 1));
            assert_eq!(st.association_roots_of(LeafTree::Pool5L1), (clean, gap));
        }
        assert_eq!(verify_joinsplit_request(&st, &req, &bodies[0], settlement).unwrap_err().0, 409);
        assert!(st.ledger.spine_drgdisc2_memos_b64.is_empty());
        let root = st.spine.tree.root();
        let cfg = st.cfg.clone();
        drop(st);

        for first in [0usize, 2] {
            let (_, page) = handle_sync(&state, first, 1);
            assert_eq!(page["drgdisc3_pairs"], json!([]));
            let spine = &page["spine_tree"];
            let pair = &spine["drgdisc3_pairs"][0];
            assert_eq!(pair["first_leaf_index"], first.to_string());
            assert_eq!(pair["tx_signature"], format!("spine-{}", first / 2));
            assert_eq!(pair["memos"], bodies[first / 2]["drgdisc3_memos"]);
            let cms = ["cm_out0", "cm_out1"].map(|key| hex_decode_fixed::<32>(pair[key].as_str().unwrap()).unwrap());
            let memos = [0, 1].map(|j| BASE64.decode(pair["memos"][j].as_str().unwrap()).unwrap());
            let paths = [first, first + 1].map(|j| parse_sync_path(&spine["paths"][j.to_string()]).unwrap());
            let hash = hex_decode_fixed::<32>(pair["memo_hash"].as_str().unwrap()).unwrap();
            let notes = recipient.scan_joinsplit_memos(
                &scope, TREE_LAYERLESS_SPINE, &root, first as u64, &cms, [&paths[0], &paths[1]],
                &hash, [&memos[0], &memos[1]],
            ).unwrap();
            assert_eq!(notes.len(), 2);
            for (slot, note) in notes.iter().enumerate() {
                let idx = (first + slot) as u64;
                assert_eq!(note.leaf_idx, idx);
                assert_eq!(note.nullifier, recipient.compute_nullifier(&cms[slot], idx, &scope));
            }
            let (_, next) = handle_sync(&state, first + 1, 1);
            assert_eq!(next["spine_tree"]["drgdisc3_pairs"], json!([]));
        }
        let mut ledger = load_persisted_ledger_strict(dir.path()).unwrap();
        let mut onion = OnionBlindRelayerIngress::new(777);
        assert_eq!(rebuild_state_from_ledger(&cfg, &ledger, &mut onion).unwrap().spine.tree.root(), root);
        ledger.spine_leaves[0].discovery_v3.as_mut().unwrap().memos.swap(0, 1);
        assert!(rebuild_state_from_ledger(&cfg, &ledger, &mut onion).is_err());
    }

    #[test]
    fn discovery_v3_direct_checks_confirmed_tree_before_publishing_positions() {
        let mut chain = onchain_pool5_stand_in();
        let tree = SparsePool5Tree::new(POOL_DEPTH).unwrap();
        let stmt = joinsplit_public(tree.root(), 0x33, [0x44; 32]);
        let program = Keypair::new().pubkey();
        let memo_hash = [0x44; 32];
        let event = format!(
            "Program data: {} {} {} {} {} {} {} {} {}",
            BASE64.encode(b"DRGDISC2"), BASE64.encode(memo_hash), BASE64.encode(stmt.cm_out0),
            BASE64.encode(stmt.cm_out1), BASE64.encode(0u32.to_le_bytes()),
            BASE64.encode(stmt.nf0), BASE64.encode(stmt.nf1),
            BASE64.encode(stmt.poi_link_commit0), BASE64.encode(stmt.poi_link_commit1),
        );
        let mut logs = vec![
            format!("Program {program} invoke [1]"),
            "Program Other invoke [2]".into(),
            event.clone(),
            "Program Other success".into(),
        ];
        assert!(!confirmed_joinsplit_event(&logs, &program, 0, &stmt, &memo_hash).unwrap());
        logs.push(event.clone());
        assert!(confirmed_joinsplit_event(&logs, &program, 0, &stmt, &memo_hash).unwrap());
        assert!(confirmed_joinsplit_event(&logs, &program, 1, &stmt, &memo_hash).is_err());
        assert!(confirmed_joinsplit_event(&logs, &program, 0, &stmt, &[0; 32]).is_err());
        logs.push(event);
        assert!(confirmed_joinsplit_event(&logs, &program, 0, &stmt, &memo_hash).is_err());
        assert!(check_l1_pair_placement(&tree, &stmt, &chain).is_err());
        chain.insert_leaf(stmt.cm_out0).unwrap();
        chain.insert_leaf(stmt.cm_out1).unwrap();
        check_l1_pair_placement(&tree, &stmt, &chain).unwrap();
        chain.insert_leaf([0x55; 32]).unwrap();
        check_l1_pair_placement(&tree, &stmt, &chain).unwrap();
        let mut concurrent = onchain_pool5_stand_in();
        concurrent.insert_leaf([0x55; 32]).unwrap();
        concurrent.insert_leaf(stmt.cm_out0).unwrap();
        concurrent.insert_leaf(stmt.cm_out1).unwrap();
        assert!(check_l1_pair_placement(&tree, &stmt, &concurrent).is_err());
    }

    #[test]
    fn spine_joinsplit_block_commits_both_nullifiers_and_replays_after_restart() {
        let vk = [0xA0u8; 32];
        let rules = SpineVaultRules {
            spine_id: [0x51; 32],
            agent_bushel_id: 7,
            agent_instance_id: 9,
            verifier_program: [0xE7; 32],
            outbox_vk_digest: [0x5C; 32],
            challenge_window_slots: MIN_SPINE_WINDOW_SLOTS,
            asserter_bond_lamports: MIN_ASSERTER_BOND_LAMPORTS,
            challenger_bond_lamports: MIN_CHALLENGER_RESPONSE_BOND,
            genesis_tip_root: [0x60; 32],
            admitted_lane_vk_root: AdmittedLaneVks::new(&[vk]).unwrap().root(),
            genesis_agent_state_root: [0x61; 32],
            outbox_rail: outbox_rail::POOL_QUAD,
        };
        let vault = ZkSpineVault::genesis(rules, 1).unwrap();
        let vault_addr = Keypair::new().pubkey();
        let (nf0, nf1, post) = ([0x31u8; 32], [0x32u8; 32], [0x33u8; 32]);
        let objects = spine_joinsplit_objects(vk, nf0, nf1, post);
        let mut nft = SpineNftTree::new();
        let mut outbox = dreggference_sdk::spine_vault::SpineOutbox::new(&vault_addr);
        let block = SpineBlock::build(vault_addr.as_array(), &vault, &objects, &[0u8; 32], &mut nft, &mut outbox)
            .expect("two-lane JoinSplit block");

        // Both inputs are lanes of the block and members of the nullifier tree.
        assert_eq!((block.lanes[0].nullifier, block.lanes[1].nullifier), (nf0, nf1));
        assert_eq!((block.lanes[0].vk_digest, block.lanes[1].vk_digest), (vk, vk));
        assert_eq!(block.lanes[0].post_agent_state, post);
        assert_eq!(block.lanes[1].prev_agent_state, post);
        assert_eq!(
            block.lanes[1].post_agent_state,
            keccak256_parts(&[b"DRGPOOL5/SPINE-JS-NF1/v1", &post, &nf0, &nf1])
        );
        assert!(nft.contains(&nf0) && nft.contains(&nf1));
        assert!(block.gap_witnesses[0].is_some() && block.gap_witnesses[1].is_some());
        // Neither nullifier can be inserted again, and one block cannot carry the same input twice.
        assert!(nft.clone().insert(&nf1).is_none());
        let twice = spine_joinsplit_objects(vk, nf0, nf0, post);
        let mut fresh = dreggference_sdk::spine_vault::SpineOutbox::new(&vault_addr);
        assert!(SpineBlock::build(vault_addr.as_array(), &vault, &twice, &[0u8; 32], &mut SpineNftTree::new(), &mut fresh)
            .is_none());

        // The confirmed insertions persist and replay into the same nullifier tree at startup.
        let (_dir, state) = test_daemon_state();
        let mut st = state.lock().unwrap();
        st.record_spine_nft_insertions(&[nf0, nf1]);
        let cfg = st.cfg.clone();
        let mut onion = OnionBlindRelayerIngress::new(777);
        let rebuilt = rebuild_state_from_ledger(&cfg, &st.ledger, &mut onion).unwrap();
        assert_eq!(rebuilt.spine_nft.state(), nft.state());
        st.ledger.spine_nft_nullifiers_hex.push(hex_encode(&nf1));
        assert!(rebuild_state_from_ledger(&cfg, &st.ledger, &mut onion).is_err());
    }

    #[test]
    fn cross_layer_l1_nullifiers_are_refused_on_every_route_and_survive_restart() {
        let (dir, state) = test_daemon_state();
        let (pool_scope, l1_root) = {
            let mut st = state.lock().unwrap();
            let scope = hex_decode_fixed::<32>(&st.cfg.pool_scope_hex).unwrap();
            // Two empty trees share a root: an undeclared spend against it is ambiguous.
            let empty = st.tree.root();
            assert!(st.joinsplit_input_tree(&empty, JoinSplitSettlement::LayerlessSpine, None).is_err());
            assert_eq!(
                st.joinsplit_input_tree(&empty, JoinSplitSettlement::LayerlessSpine, Some(LeafTree::LayerlessSpine)),
                Ok(LeafTree::LayerlessSpine)
            );
            st.record_leaf([0xC1; 32]).unwrap();
            st.record_leaf([0xC2; 32]).unwrap();
            (scope, st.tree.root())
        };

        // A Layerless Spine JoinSplit of two DRGPOOL5 notes: both nullifiers become cross-layer.
        let spine_js = joinsplit_public(l1_root, 0x40, pool_scope);
        {
            let mut st = state.lock().unwrap();
            assert_eq!(
                st.joinsplit_input_tree(&l1_root, JoinSplitSettlement::DirectL1, Some(LeafTree::LayerlessSpine))
                    .unwrap_err(),
                "joinsplit pool_root is not a layerless_spine root spendable by settlement_mode direct_l1"
            );
            st.commit_joinsplit_outputs(
                JoinSplitSettlement::LayerlessSpine,
                LeafTree::Pool5L1,
                &spine_js,
                fixture_pair(LeafTree::LayerlessSpine),
                "spine-sig",
            )
            .unwrap();
            assert!(st.cross_layer_spent_l1.contains(&spine_js.nf0) && st.cross_layer_spent_l1.contains(&spine_js.nf1));
            let routes: Vec<&str> = st.ledger.cross_layer_spent_l1_nullifiers.iter().map(|r| r.route.as_str()).collect();
            assert_eq!(routes, ["joinsplit_layerless_spine", "joinsplit_layerless_spine"]);
        }

        // `direct_l1` reusing either nullifier is refused as a cross-layer double spend, before any
        // proof work, and so is a second spine spend.
        let mut reuse = joinsplit_public(l1_root, 0x50, pool_scope);
        reuse.nf1 = spine_js.nf1;
        let (code, resp) = handle_relay_joinsplit(&state, &unproven_relay_body(&reuse, "direct_l1"));
        assert_eq!(code, 409, "{resp}");
        assert!(resp["error"].as_str().unwrap().contains("cross-layer"), "{resp}");
        let (code, resp) = handle_relay_joinsplit(&state, &unproven_relay_body(&reuse, "layerless_spine"));
        assert_eq!(code, 409, "{resp}");

        // A direct-L1 spend is recorded by DRGPOOL5 itself: spent, but not cross-layer; a spine
        // spend reusing it is refused as well.
        let l1_js = joinsplit_public(l1_root, 0x60, pool_scope);
        state
            .lock()
            .unwrap()
            .commit_joinsplit_outputs(JoinSplitSettlement::DirectL1, LeafTree::Pool5L1, &l1_js, fixture_pair(LeafTree::Pool5L1), "l1-sig")
            .unwrap();
        let mut back = joinsplit_public(l1_root, 0x70, pool_scope);
        back.nf0 = l1_js.nf0;
        let (code, resp) = handle_relay_joinsplit(&state, &unproven_relay_body(&back, "layerless_spine"));
        assert_eq!(code, 409, "{resp}");
        assert_eq!(resp["error"], json!("nullifier already spent"));
        {
            let st = state.lock().unwrap();
            assert!(!st.cross_layer_spent_l1.contains(&l1_js.nf0));
            assert_eq!(st.cross_layer_spent_l1.len(), 2);
        }

        // A declared input tree that does not hold `pool_root` is refused.
        let fresh = joinsplit_public(l1_root, 0x80, pool_scope);
        let mut body = unproven_relay_body(&fresh, "layerless_spine");
        body["input_tree"] = json!("layerless_spine");
        let (code, resp) = handle_relay_joinsplit(&state, &body);
        assert_eq!(code, 400, "{resp}");

        // Restart: the cross-layer set replays from `ledger.json`; a cross-layer nullifier missing
        // from the spent set is a corrupt ledger.
        let reloaded = load_persisted_ledger_strict(dir.path()).unwrap();
        let cfg = state.lock().unwrap().cfg.clone();
        let mut onion = OnionBlindRelayerIngress::new(777);
        let rebuilt = rebuild_state_from_ledger(&cfg, &reloaded, &mut onion).unwrap();
        assert_eq!(rebuilt.cross_layer_spent_l1, state.lock().unwrap().cross_layer_spent_l1);
        let mut tampered = reloaded.clone();
        tampered.spent_nullifiers_hex.retain(|h| *h != hex_encode(&spine_js.nf0));
        assert!(rebuild_state_from_ledger(&cfg, &tampered, &mut onion).is_err());
    }

    #[test]
    fn http_lab_routes_reach_the_protocol_lab_through_handle_connection() {
        let (_tmp, state) = test_daemon_state();
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let srv_state = Arc::clone(&state);
        let _srv = thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                let st = Arc::clone(&srv_state);
                thread::spawn(move || handle_connection(stream, st));
            }
        });
        let agent = ureq::AgentBuilder::new().timeout(Duration::from_secs(60)).build();
        let call = |method: &str, path: &str, body: Option<Value>| -> (u16, Value) {
            let req = agent.request(method, &format!("http://{addr}{path}"));
            let res = match body {
                Some(b) => req.send_json(b),
                None => req.call(),
            };
            match res {
                Ok(r) => (r.status(), r.into_json().unwrap()),
                Err(ureq::Error::Status(code, r)) => (code, r.into_json().unwrap()),
                Err(e) => panic!("transport error: {e}"),
            }
        };

        let (s, v) = call("GET", "/v1/lab/catalog", None);
        assert_eq!(s, 200, "{v}");
        assert!(v["routes"].as_array().unwrap().iter().any(|r| r["path"] == "/v1/lab/zolean/prove"));

        let (s, v) = call("POST", "/v1/lab/nope", Some(json!({})));
        assert_eq!(s, 404, "{v}");
        let (s, v) = call("POST", "/v1/lab/lair/step", Some(json!({"action": "bogus"})));
        assert_eq!(s, 400, "{v}");

        let (s, v) = call("POST", "/v1/lab/lair/step", Some(json!({"action": "lvar_narrow", "disjoint": true})));
        assert_eq!(s, 200, "{v}");
        assert_eq!(v["unsatisfiable"], json!(true));
        assert_eq!(v["route"], json!("/v1/lab/lair/step"));
        assert!(v["total_ms"].as_f64().is_some());

        let (s, v) = call("POST", "/v1/lab/ratchet-typo", None);
        assert_eq!(s, 404, "{v}");
    }
}
