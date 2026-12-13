// SPDX-License-Identifier: AGPL-3.0-or-later
//! Live Solana Devnet daemon (`dreggfi-devnetd`) for the post-quantum `DreggFi` stack:
//! - Strictly targets Solana Devnet (refusing Mainnet-Beta by both URL and `getGenesisHash`).
//! - Serves the CORS-enabled JSON routes (`API.md` + blind onion ingress + `DRGWIBE1` / `DRGRABE1`):
//!   `GET /v1/status`, `GET /v1/sync`, `POST /v1/faucet`, `POST /v1/intent/swap`,
//!   `POST /v1/relay/joinsplit`, `POST /v1/payword/inference`, `POST /v1/wibe/deposit`,
//!   `POST /v1/wibe/claim`, `POST /v1/rabe/memo`, and
//!   `POST /v1/onion/submit` (`dregg-onion` `ML-KEM-768 + Decaf448` 3-hop Sphinx unwrap +
//!   `180 B` `AffineSurbEnvelope` blind reply sealing with zero IP-to-nullifier correlation,
//!   plus `GET /health`).
//! - Executes real atomic `FLASH_BEGIN_CORECEIPT_FILL (99) -> SPL Token-Swap (wSOL <-> USDC) ->
//!   FLASH_SETTLE_CORECEIPT_FILL (100)` via Solana `v0` Address Lookup Tables on live Devnet.
//! - Supports both 1-tx `ZkSpineVault` Layerless Spine settlement (`ASSERT_SPINE_TIP`, opcode 80)
//!   and direct L1 `dsig_solana_sbf` + `EXECUTE_POOL5_JOINSPLIT` (opcode 103) settlement.
//! - Verifies `Pool5JoinSplit` (`Standard128`), `Pool5AssociationProof` (`Qrom128`), and
//!   `DTIK0001` PayWord ticks host-side before spending gas or serving `--prove=stapled`
//!   Four-Russians ternary sumcheck + 1-uniform VRF inference receipts.

#![deny(warnings)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use base64::engine::general_purpose::STANDARD as BASE64;
use base64::Engine;
use bonsai_model::four_russians_sumcheck::{
    fp_from_i64, fp_to_centered_i64, prove_matmul_sumcheck, prove_vrf_inverse_cdf,
    verify_matmul_sumcheck, verify_vrf_inverse_cdf, FourRussiansTranscript, Fp,
    PackedFourRussiansTernary, ProbMerkleSumTree, VrfServerCommitment, WeightCommitment,
};
use dregg_onion::hornet::CompactForwardPacket;
use dreggference_node::chain::{
    derive_ata, missing_ata_ixs, ChainClient, RpcChainClient, MAINNET_GENESIS_HASH,
};
use dreggference_sdk::coreceipt_flash::{
    build_atomic_flash_fill_instructions, ix_deposit_pool5_note, ix_execute_pool5_joinsplit,
    ix_init_pool5, pool5_asset_vault_pda, pool5_pda, pool5_token_vault_pda, JoinSplitSplAccounts,
};
use dreggference_sdk::dreggfi_router::{
    pad_onion_reply_plaintext, OnionBlindRelayerIngress, OnionBlindRouteKind,
    ONION_SURB_BYTES_1MAC,
};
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
    ShieldedCoReceiptTerms, CORECEIPT_ACTION_FILL,
};
use dreggference_wire::pool5::{
    pool5_nullifier, pool5_owner_root, pool5_pk_prf, pool5_scope, DrgPool5Note, Pool5SpendPublic,
    Pool5State, SparsePool5Tree,
};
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
    encrypt_witness_kem_os, extract_blinded_partial_os, run_wibe_dealer_free_dkg_with_rng,
    GateCondition, GatePredicateWitness, SecAccessPolicy, SecGatedProfile, WitnessKemCiphertext,
    WitnessKemMasterPk, WitnessKemParams, WitnessKemSeatShare, WIBE_BLINDED_SHARE_PAYLOAD_BYTES,
};
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_realcrypto::mlkem1024::EK_BYTES as MLKEM1024_EK_BYTES;
use dsig_slab::micro_voleith::{MicroVoleithProfile, MicroVoleithProof};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::prover::{verify_solana_slab_host_min_tier, ProvedSlab};
use dsig_solana_wire::wprg::VkView;
use panzk_passkey::prf_custody::{
    compute_owner_root, AuthmeshRabe1Envelope, NoteDiscoveryEnvelope, PrfDirectoryEntry,
    RABE1_FLAG_HAS_WIBE_FALLBACK,
};
use panzk_passkey_wasm::pool5::{
    pool5_spend_vk, seal_pool5_discovery_memo, Pool5DepthMode, Pool5WalletDescriptor,
    WasmPool5Vault,
};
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

const DEFAULT_RPC_URL: &str = "https://api.devnet.solana.com";
const DEFAULT_BIND: &str = "0.0.0.0:47920";
const WSOL_MINT_STR: &str = "So11111111111111111111111111111111111111112";
const DEVNET_DREGG_MINT_STR: &str = "3UMgqvvbR6HXDk5fB8heTz9KEYr8vYosNgbNtZHUesca";
const SPL_TOKEN_SWAP_PROGRAM_STR: &str = "SwaPpA9LAaLfeLi3a68M4DjnLqgtticKg6CnyNwgAC8";
const SPL_TOKEN_SWAP_FEE_OWNER_STR: &str = "HfoTxFR1Tm6kGmWgYWD6J7YHVy1UwqSULUGVLXkJqaKN";
const ALT_PROGRAM_STR: &str = "AddressLookupTab1e1111111111111111111111111";
const POOL_DEPTH: usize = 12;
const POI_DEPTH: usize = 6;
const MAX_HTTP_BODY: usize = 16 * 1024 * 1024;
const TOKEN_SWAP_ACCOUNT_LEN: usize = 324;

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
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct WibeEscrowRecord {
    escrow_id_hex: String,
    gate_id_hex: String,
    asset: String,
    amount: u64,
    escrow_leaf_index: u32,
    escrow_note_cm_hex: String,
    wibe_memo_hash_hex: String,
    l1_anchor_64b_hex: String,
    wibe_ct_b64: String,
    claimed: bool,
    claimed_leaf_indices: Vec<u32>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct GraduatedDirectoryRecord {
    gate_id_hex: String,
    dir_id_hex: String,
    pk_prf_hex: String,
    ek_1024_b64: String,
    guardian_policy_root_hex: String,
    owner_root_hex: String,
    graduated_at_leaf_index: u32,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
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
    graduated_directory: BTreeMap<String, GraduatedDirectoryRecord>,
}

impl Default for PersistedLedger {
    fn default() -> Self {
        Self {
            leaves: Vec::new(),
            drgdisc2_memos_b64: Vec::new(),
            spent_nullifiers_hex: Vec::new(),
            spine_tip_height: 0,
            recent_txs: Vec::new(),
            wibe_escrows: Vec::new(),
            drgrabe1_memos_b64: Vec::new(),
            graduated_directory: BTreeMap::new(),
        }
    }
}

struct WibeCohortState {
    params: WitnessKemParams,
    mpk: WitnessKemMasterPk,
    shares: Vec<WitnessKemSeatShare>,
}

impl WibeCohortState {
    fn deterministic_devnet(pool_id: &[u8; 32], spine_id: &[u8; 32]) -> Result<Self, String> {
        let mut seed_pre = Vec::with_capacity(28 + 64);
        seed_pre.extend_from_slice(b"DRG/DEVNET/WIBE1-COHORT/v1|");
        seed_pre.extend_from_slice(pool_id);
        seed_pre.extend_from_slice(spine_id);
        let mut crs_seed = [0u8; 32];
        turboshake256(&seed_pre, 0x1F, &mut crs_seed);
        let mut dkg_seed = [0u8; 32];
        seed_pre.extend_from_slice(b"|DKG");
        turboshake256(&seed_pre, 0x1F, &mut dkg_seed);

        let params = WitnessKemParams::setup(
            SecGatedProfile::Standard128,
            SecAccessPolicy::ExactThreshold {
                threshold: 2,
                num_seats: 3,
            },
            crs_seed,
        )
        .map_err(|e| format!("WitnessKemParams::setup: {e:?}"))?;
        let mut rng = XofRng::from_seed(dkg_seed);
        let (mpk, shares) = run_wibe_dealer_free_dkg_with_rng(&params, &mut rng)
            .map_err(|e| format!("run_wibe_dealer_free_dkg_with_rng: {e:?}"))?;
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
    max_ticks: u32,
    unit_price: u64,
    verifier: TabTickVerifier,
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
        let receipt = json!({
            "verified": true,
            "format": "DRGSTPL1",
            "prove_mode": "stapled",
            "security_tier": "Standard128",
            "model": model_name,
            "tick": tick,
            "weight_commitment": hex_encode(&self.weight_commit.root),
            "x_commit": hex_encode(&proof.x_commit),
            "y_commit": hex_encode(&proof.y_commit),
            "sumcheck_rounds": proof.round_polys.len(),
            "vrf_prob_root": hex_encode(&vrf_proof.prob_root),
            "vrf_total_mass": vrf_proof.total_mass.to_string(),
            "vrf_u_t": vrf_proof.u_t.to_string(),
            "selected_token_id": vrf_proof.token_id,
            "transcript_root": hex_encode(&transcript_root),
        });
        Ok((token_output, receipt, true))
    }
}

struct DaemonState {
    state_dir: PathBuf,
    cfg: DevnetConfig,
    relayer: Keypair,
    rpc: RpcChainClient,
    ledger: PersistedLedger,
    tree: SparsePool5Tree,
    known_roots: BTreeSet<[u8; 32]>,
    spent_nullifiers: BTreeSet<[u8; 32]>,
    clean_assoc: CleanAssociationTree,
    bad_gap: BadDepositGapTree,
    spine_nft: SpineNftTree,
    spine_outbox: dreggference_sdk::spine_vault::SpineOutbox,
    payword_tabs: BTreeMap<([u8; 32], [u8; 32]), PaywordTabState>,
    stapled_model: StapledAiModel,
    onion_ingress: OnionBlindRelayerIngress,
    wibe_cohort: WibeCohortState,
    submit_wibe_onchain: bool,
}

impl DaemonState {
    fn save_ledger(&self) -> Result<(), String> {
        let path = self.state_dir.join("ledger.json");
        let tmp = self.state_dir.join("ledger.json.tmp");
        let bytes = serde_json::to_vec_pretty(&self.ledger).map_err(|e| e.to_string())?;
        fs::write(&tmp, bytes).map_err(|e| e.to_string())?;
        fs::rename(&tmp, &path).map_err(|e| e.to_string())?;
        Ok(())
    }

    fn record_leaf(&mut self, cm: [u8; 32]) -> Result<(u32, [u8; 32]), String> {
        let (idx, root) = self
            .tree
            .insert(cm)
            .ok_or_else(|| "DRGPOOL5 tree full".to_string())?;
        self.known_roots.insert(root);
        self.clean_assoc
            .insert_clean(u64::from(idx), cm)
            .map_err(|e| format!("clean_assoc insert: {e:?}"))?;
        self.ledger.leaves.push(LeafEntry {
            leaf_index: idx,
            note_cm_hex: hex_encode(&cm),
        });
        Ok((idx, root))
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
    if genesis == MAINNET_GENESIS_HASH {
        return Err("Refusing Solana Mainnet-Beta genesis hash!".to_string());
    }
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
    let st = state.lock().unwrap();
    let slot = st.rpc.get_slot().unwrap_or(0);
    let wsol_id = Address::from_str(&st.cfg.wsol.mint).unwrap().to_bytes();
    let usdc_id = Address::from_str(&st.cfg.usdc.mint).unwrap().to_bytes();
    let dregg_id = Address::from_str(&st.cfg.dregg.mint).unwrap().to_bytes();
    (
        200,
        json!({
            "network": st.cfg.network,
            "rpc_url": st.cfg.rpc_url,
            "dreggfi_program_id": st.cfg.dreggfi_program_id,
            "dsig_verifier_program_id": st.cfg.dsig_verifier_program_id,
            "col_dispute_program_id": st.cfg.col_dispute_program_id,
            "pool5_pda": st.cfg.pool5_pda,
            "spine_vault_pda": st.cfg.spine_vault_pda,
            "amm_pool_pda": st.cfg.amm.swap_state,
            "assets": {
                "wsol": { "mint": st.cfg.wsol.mint, "asset_id": hex_encode(&wsol_id), "decimals": st.cfg.wsol.decimals },
                "usdc": { "mint": st.cfg.usdc.mint, "asset_id": hex_encode(&usdc_id), "decimals": st.cfg.usdc.decimals },
                "dregg": { "mint": st.cfg.dregg.mint, "asset_id": hex_encode(&dregg_id), "decimals": st.cfg.dregg.decimals },
            },
            "current_pool_root": hex_encode(&st.tree.root()),
            "pool_scope": st.cfg.pool_scope_hex,
            "pool_depth": st.cfg.pool_depth,
            "leaf_count": st.tree.len(),
            "spine_tip_height": st.ledger.spine_tip_height,
            "current_slot": slot.to_string(),
            "clean_assoc_root": hex_encode(&st.clean_assoc.root()),
            "onion_ingress": {
                "endpoint": "/v1/onion/submit",
                "worker_id": st.onion_ingress.worker_id(),
                "worker_mlkem768_ek_b64": BASE64.encode(st.onion_ingress.worker_public_key().mlkem768_ek),
                "worker_decaf448_pk_hex": hex_encode(&st.onion_ingress.worker_public_key().decaf448_pk.compress().0),
                "surb_mode": "SingleMac180B",
                "surb_bytes": ONION_SURB_BYTES_1MAC,
            },
            "wibe_cohort": {
                "format": "DRGWIBE1",
                "profile": "Ring71-WitnessKem128",
                "bkz_beta": st.wibe_cohort.params.bkz_beta,
                "threshold": st.wibe_cohort.params.sharing.policy.min_active_seats(),
                "num_seats": st.wibe_cohort.params.sharing.policy.num_seats(),
                "mpk_core_bytes": st.wibe_cohort.mpk.to_mpk_core_bytes().len(),
                "mpk_hash": hex_encode(&st.wibe_cohort.mpk.mpk_hash()),
                "pending_escrows": st.ledger.wibe_escrows.iter().filter(|e| !e.claimed).count(),
                "graduated_identities": st.ledger.graduated_directory.len(),
                "drgrabe1_memos": st.ledger.drgrabe1_memos_b64.len(),
            },
            "bad_gap_root": hex_encode(&st.bad_gap.root()),
            "relayer_pubkey": st.cfg.relayer_pubkey,
            "relayer_owner_root": st.cfg.relayer_owner_root_hex,
            "recent_txs": st.ledger.recent_txs,
        }),
    )
}

fn handle_sync(state: &Arc<Mutex<DaemonState>>, after: usize) -> (u16, Value) {
    let st = state.lock().unwrap();
    let mut paths_map = serde_json::Map::new();
    let mut assoc_witnesses = Vec::new();
    for entry in &st.ledger.leaves {
        if let Some((steps, _)) = st.tree.opening(entry.leaf_index) {
            paths_map.insert(entry.leaf_index.to_string(), quad_steps_to_json(&steps));
        }
        if let Ok(cm) = hex_decode_fixed::<32>(&entry.note_cm_hex) {
            if let (Ok((assoc_idx, clean_path)), Ok((lo, hi, gap_slot, gap_path))) = (
                st.clean_assoc
                    .inclusion_proof(u64::from(entry.leaf_index), cm),
                st.bad_gap.exclusion_proof(u64::from(entry.leaf_index)),
            ) {
                assoc_witnesses.push(json!({
                    "deposit_leaf_idx": entry.leaf_index.to_string(),
                    "note_cm": entry.note_cm_hex,
                    "assoc_leaf_idx": assoc_idx.to_string(),
                    "clean_path": quad_steps_to_json(&clean_path),
                    "bad_gap_lo": lo.to_string(),
                    "bad_gap_hi": hi.to_string(),
                    "gap_slot_idx": gap_slot.to_string(),
                    "gap_path": quad_steps_to_json(&gap_path),
                }));
            }
        }
    }
    let memos: Vec<&String> = st
        .ledger
        .drgdisc2_memos_b64
        .iter()
        .skip(after.min(st.ledger.drgdisc2_memos_b64.len()))
        .collect();
    (
        200,
        json!({
            "pool_root": hex_encode(&st.tree.root()),
            "current_pool_root": hex_encode(&st.tree.root()),
            "pool_scope": st.cfg.pool_scope_hex,
            "pool_depth": st.cfg.pool_depth,
            "leaf_count": st.tree.len(),
            "spine_tip_height": st.ledger.spine_tip_height,
            "clean_assoc_root": hex_encode(&st.clean_assoc.root()),
            "onion_ingress": {
                "endpoint": "/v1/onion/submit",
                "worker_id": st.onion_ingress.worker_id(),
                "worker_mlkem768_ek_b64": BASE64.encode(st.onion_ingress.worker_public_key().mlkem768_ek),
                "worker_decaf448_pk_hex": hex_encode(&st.onion_ingress.worker_public_key().decaf448_pk.compress().0),
                "surb_mode": "SingleMac180B",
                "surb_bytes": ONION_SURB_BYTES_1MAC,
            },
            "wibe_cohort": {
                "format": "DRGWIBE1",
                "profile": "Ring71-WitnessKem128",
                "bkz_beta": st.wibe_cohort.params.bkz_beta,
                "threshold": st.wibe_cohort.params.sharing.policy.min_active_seats(),
                "num_seats": st.wibe_cohort.params.sharing.policy.num_seats(),
                "mpk_core_bytes": st.wibe_cohort.mpk.to_mpk_core_bytes().len(),
                "mpk_hash": hex_encode(&st.wibe_cohort.mpk.mpk_hash()),
                "pending_escrows": st.ledger.wibe_escrows.iter().filter(|e| !e.claimed).count(),
                "graduated_identities": st.ledger.graduated_directory.len(),
                "drgrabe1_memos": st.ledger.drgrabe1_memos_b64.len(),
            },
            "bad_gap_root": hex_encode(&st.bad_gap.root()),
            "poi_depth": st.cfg.poi_depth,
            "drgdisc2_memos": memos,
            "drgrabe1_memos": st.ledger.drgrabe1_memos_b64,
            "wibe_escrows": st.ledger.wibe_escrows,
            "graduated_directory": st.ledger.graduated_directory,
            "paths": Value::Object(paths_map),
            "spent_nullifiers": st.ledger.spent_nullifiers_hex,
            "association_witnesses": assoc_witnesses,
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

    let mut st = state.lock().unwrap();
    let asset = match st.asset_cfg(asset_key) {
        Ok(a) => a.clone(),
        Err(e) => return (400, json!({"error": e})),
    };
    let program_id = Address::from_str(&st.cfg.dreggfi_program_id).unwrap();
    let pool_id = hex_decode_fixed::<32>(&st.cfg.pool_id_hex).unwrap();
    let mint = Address::from_str(&asset.mint).unwrap();
    let tok_prog = Address::from_str(&asset.token_program).unwrap();
    let relayer_pk = st.relayer.pubkey();
    let relayer_ata = derive_ata(&relayer_pk, &mint, &tok_prog);

    // Ensure relayer has sufficient balance (mint for Devnet USDC, wrap for wSOL).
    let mut ixs = Vec::new();
    if asset_key.eq_ignore_ascii_case("usdc") {
        let mint_ix = match spl_tok_ix::mint_to(&tok_prog, &mint, &relayer_ata, &relayer_pk, &[], amount) {
            Ok(ix) => ix,
            Err(e) => return (500, json!({"error": e.to_string()})),
        };
        ixs.push(mint_ix);
    } else if asset_key.eq_ignore_ascii_case("wsol") || asset_key.eq_ignore_ascii_case("sol") {
        let bal = st.rpc.get_token_balance(&relayer_ata).unwrap_or(0);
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

    let relayer_copy = st.relayer.insecure_clone();
    let receipt = match st.rpc.send_and_confirm(&ixs, &relayer_copy, &[&relayer_copy]) {
        Ok(r) => r,
        Err(e) => return (502, json!({"error": format!("Devnet DEPOSIT_POOL5_NOTE failed: {e}")})),
    };

    let cm = note.commitment();
    let (leaf_idx, pool_root) = match st.record_leaf(cm) {
        Ok(v) => v,
        Err(e) => return (500, json!({"error": e})),
    };
    let mut memo_b64 = None;
    if let Some(desc) = opt_descriptor {
        let mut seed = [0u8; 32];
        OsRng.fill_bytes(&mut seed);
        if let Ok(env) = seal_pool5_discovery_memo(
            &desc.ek_1024,
            &desc.dir_id,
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
    let _ = st.save_ledger();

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

    let mut st = state.lock().unwrap();
    let sell_cfg = match st.asset_cfg(sell_key) {
        Ok(a) => a.clone(),
        Err(e) => return (400, json!({"error": e})),
    };
    let buy_cfg = match st.asset_cfg(buy_key) {
        Ok(a) => a.clone(),
        Err(e) => return (400, json!({"error": e})),
    };
    let sell_mint = Address::from_str(&sell_cfg.mint).unwrap();
    let buy_mint = Address::from_str(&buy_cfg.mint).unwrap();
    if terms.sell_mint != sell_mint.to_bytes() || terms.buy_mint != buy_mint.to_bytes() {
        return (400, json!({"error": "terms sell_mint/buy_mint do not match requested assets"}));
    }

    // Host-verify attached `coreceipt_proof` (Pool5Spend proof) when provided.
    let mut spent_nfs_from_proof: Vec<[u8; 32]> = Vec::new();
    if let Some(cp) = body.get("coreceipt_proof").filter(|v| v.is_object()) {
        let depth = cp.get("depth").and_then(Value::as_u64).unwrap_or(POOL_DEPTH as u64) as usize;
        let Some(depth_mode) = Pool5DepthMode::from_depth(depth) else {
            return (400, json!({"error": "unsupported coreceipt_proof depth"}));
        };
        let tier_str = cp.get("security_tier").and_then(Value::as_str).unwrap_or("Standard128");
        let tier = match parse_security_tier(tier_str) {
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
        let (spend_vk_payload, expected_spend_vk) = pool5_spend_vk(depth_mode);
        if vk_d != *expected_spend_vk {
            return (400, json!({"error": "coreceipt_proof vk_digest does not match pinned pool5_spend VK"}));
        }
        let proved = ProvedSlab {
            vk_digest: vk_d,
            statements_root: st_r,
            batch_count: cp.get("batch_count").and_then(Value::as_u64).unwrap_or(1) as u16,
            security_tier: tier.tag(),
            proof_bytes,
        };
        if let Err(e) = verify_solana_slab_host_min_tier(spend_vk_payload, &proved, tier) {
            return (400, json!({"error": format!("coreceipt_proof host verification failed: {e:?}")}));
        }
        if let Some(stmt_obj) = cp.get("statement").and_then(Value::as_object) {
            if let Some(pr) = stmt_obj.get("pool_root").and_then(Value::as_str) {
                if let Ok(root) = hex_decode_fixed::<32>(pr) {
                    if !st.known_roots.contains(&root) {
                        return (400, json!({"error": "coreceipt_proof references unknown pool_root"}));
                    }
                }
            }
            for k in ["nf0", "nf1"] {
                if let Some(nf_s) = stmt_obj.get(k).and_then(Value::as_str) {
                    if let Ok(nf) = hex_decode_fixed::<32>(nf_s) {
                        if st.spent_nullifiers.contains(&nf) {
                            return (409, json!({"error": format!("nullifier {k} already spent")}));
                        }
                        spent_nfs_from_proof.push(nf);
                    }
                }
            }
            if let Some(ps) = stmt_obj.get("pool_scope").and_then(Value::as_str) {
                if ps != st.cfg.pool_scope_hex {
                    return (400, json!({"error": "coreceipt_proof pool_scope mismatch"}));
                }
            }
            // Verify statements_root matches Pool5SpendPublic if all fields present.
            if let (Some(nf0), Some(nf1), Some(c0), Some(c1), Some(c2), Some(pa), Some(po), Some(bd), Some(pr), Some(ps)) = (
                stmt_obj.get("nf0").and_then(Value::as_str).and_then(|s| hex_decode_fixed::<32>(s).ok()),
                stmt_obj.get("nf1").and_then(Value::as_str).and_then(|s| hex_decode_fixed::<32>(s).ok()),
                stmt_obj.get("cm_out0").and_then(Value::as_str).and_then(|s| hex_decode_fixed::<32>(s).ok()),
                stmt_obj.get("cm_out1").and_then(Value::as_str).and_then(|s| hex_decode_fixed::<32>(s).ok()),
                stmt_obj.get("cm_out2").and_then(Value::as_str).and_then(|s| hex_decode_fixed::<32>(s).ok()),
                stmt_obj.get("pub_asset").and_then(Value::as_str).and_then(|s| hex_decode_fixed::<32>(s).ok()),
                stmt_obj.get("pub_out").and_then(Value::as_str).and_then(|s| s.parse::<u64>().ok()),
                stmt_obj.get("binding").and_then(Value::as_str).and_then(|s| hex_decode_fixed::<32>(s).ok()),
                stmt_obj.get("pool_root").and_then(Value::as_str).and_then(|s| hex_decode_fixed::<32>(s).ok()),
                stmt_obj.get("pool_scope").and_then(Value::as_str).and_then(|s| hex_decode_fixed::<32>(s).ok()),
            ) {
                let sp = Pool5SpendPublic {
                    pool_root: pr,
                    pool_scope: ps,
                    nf0,
                    nf1,
                    cm_out: [c0, c1, c2],
                    pub_asset: pa,
                    pub_out: po,
                    binding: bd,
                };
                if sp.statements_root() != st_r {
                    return (400, json!({"error": "coreceipt_proof statements_root mismatch"}));
                }
            }
        }
    }

    // Quote live on-chain SPL Token-Swap wSOL <-> USDC pool reserves!
    let amm_wsol_vault = Address::from_str(&st.cfg.amm.wsol_vault).unwrap();
    let amm_usdc_vault = Address::from_str(&st.cfg.amm.usdc_vault).unwrap();
    let wsol_mint = Address::from_str(&st.cfg.wsol.mint).unwrap();
    let usdc_mint = Address::from_str(&st.cfg.usdc.mint).unwrap();
    let (amm_sell_vault, amm_buy_vault) = if sell_mint == wsol_mint && buy_mint == usdc_mint {
        (amm_wsol_vault, amm_usdc_vault)
    } else if sell_mint == usdc_mint && buy_mint == wsol_mint {
        (amm_usdc_vault, amm_wsol_vault)
    } else {
        return (400, json!({"error": "live AMM flash-swap pair must be wsol <-> usdc"}));
    };

    let reserve_in = match st.rpc.get_token_balance(&amm_sell_vault) {
        Ok(b) => b,
        Err(e) => return (502, json!({"error": format!("fetch AMM sell reserve: {e}")})),
    };
    let reserve_out = match st.rpc.get_token_balance(&amm_buy_vault) {
        Ok(b) => b,
        Err(e) => return (502, json!({"error": format!("fetch AMM buy reserve: {e}")})),
    };
    let sold_amount = terms.total_sell;
    let buy_delivered = match quote_token_swap_exact(reserve_in, reserve_out, sold_amount, &st.cfg.amm) {
        Ok(q) => q,
        Err(e) => return (400, json!({"error": format!("AMM quote failed: {e}")})),
    };
    let now_slot = st.rpc.get_slot().unwrap_or(terms.auction_start_slot);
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

    // Ensure order_note is in on-chain DRGPOOL5 (deposit order_note if caller didn't pre-deposit it).
    let program_id = Address::from_str(&st.cfg.dreggfi_program_id).unwrap();
    let verifier_id = Address::from_str(&st.cfg.dsig_verifier_program_id).unwrap();
    let pool_id = hex_decode_fixed::<32>(&st.cfg.pool_id_hex).unwrap();
    let pool_scope = hex_decode_fixed::<32>(&st.cfg.pool_scope_hex).unwrap();
    let tok_prog = Address::from_str(&sell_cfg.token_program).unwrap();
    let relayer_pk = st.relayer.pubkey();
    let solver_sell_tok = derive_ata(&relayer_pk, &sell_mint, &tok_prog);
    let solver_buy_tok = derive_ata(&relayer_pk, &buy_mint, &tok_prog);

    let (order_note, order_leaf_idx) = if let (Some(salt_hex), Some(idx_u64)) = (
        body.get("order_salt").and_then(Value::as_str),
        body.get("order_leaf_idx")
            .and_then(|v| v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok()))),
    ) {
        let salt = match hex_decode_fixed::<24>(salt_hex) {
            Ok(s) => s,
            Err(e) => return (400, json!({"error": format!("bad order_salt: {e}")})),
        };
        (terms.initial_note(&fill_secret, salt), idx_u64 as u32)
    } else {
        let mut order_salt = [0u8; 24];
        OsRng.fill_bytes(&mut order_salt);
        let note = terms.initial_note(&fill_secret, order_salt);
        let mut dep_ixs = Vec::new();
        if sell_mint == usdc_mint {
            if let Ok(m) = spl_tok_ix::mint_to(&tok_prog, &usdc_mint, &solver_sell_tok, &relayer_pk, &[], sold_amount) {
                dep_ixs.push(m);
            }
        } else {
            let bal = st.rpc.get_token_balance(&solver_sell_tok).unwrap_or(0);
            if bal < sold_amount {
                dep_ixs.push(system_ix::transfer(&relayer_pk, &solver_sell_tok, sold_amount - bal));
                if let Ok(sync) = spl_tok_ix::sync_native(&tok_prog, &solver_sell_tok) {
                    dep_ixs.push(sync);
                }
            }
        }
        dep_ixs.push(ix_compute_unit_limit(400_000));
        dep_ixs.push(ix_deposit_pool5_note(
            &program_id,
            &relayer_pk,
            &pool_id,
            &DepositPool5NoteArgs {
                note,
                decimals: sell_cfg.decimals,
            },
            Some((&solver_sell_tok, &tok_prog)),
        ));
        let relayer_copy = st.relayer.insecure_clone();
        if let Err(e) = st.rpc.send_and_confirm(&dep_ixs, &relayer_copy, &[&relayer_copy]) {
            return (502, json!({"error": format!("order_note deposit failed: {e}")}));
        }
        let (idx, _) = match st.record_leaf(note.commitment()) {
            Ok(v) => v,
            Err(e) => return (500, json!({"error": e})),
        };
        let _ = st.save_ledger();
        (note, idx)
    };

    let (order_path, pool_root) = match st.tree.opening(order_leaf_idx) {
        Some(v) => v,
        None => return (400, json!({"error": "order_leaf_idx out of range"})),
    };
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
    let (_fill_stmt, fill_proved) = match prove_coreceipt_fill(
        &fill_wit,
        SolanaSecurityTier::Everyday80,
        &entropy,
    ) {
        Ok(v) => v,
        Err(e) => return (500, json!({"error": format!("prove_coreceipt_fill: {e:?}")})),
    };

    let fill_vk_pda_str = match &st.cfg.coreceipt_fill_vk_pda {
        Some(s) => s.clone(),
        None => return (503, json!({"error": "coreceipt_fill_d12 VK not uploaded yet"})),
    };
    let fill_vk_pda = Address::from_str(&fill_vk_pda_str).unwrap();
    let (fill_vk_payload, _) = coreceipt_fill_d12_vk();
    let relayer_copy = st.relayer.insecure_clone();
    let rpc_url = st.cfg.rpc_url.clone();
    let stage_pda = match stage_and_crank_proof_devnet(
        &mut st.rpc,
        &rpc_url,
        &verifier_id,
        &relayer_copy,
        &fill_vk_pda,
        fill_vk_payload,
        &fill_proved.statements_root,
        ZK_RECEIPT_TIER,
        &fill_proved.proof_bytes,
        "coreceipt_fill_d12",
    ) {
        Ok(s) => s,
        Err(e) => return (502, json!({"error": format!("stage/crank CoReceiptFill failed: {e}")})),
    };

    // Build ONE atomic Solana v0 ALT tx:
    // [ComputeBudget(1_400_000), FLASH_BEGIN_CORECEIPT_FILL, SPL Token-Swap Swap, FLASH_SETTLE_CORECEIPT_FILL]
    let swap_prog = Address::from_str(&st.cfg.amm.swap_program).unwrap();
    let swap_state = Address::from_str(&st.cfg.amm.swap_state).unwrap();
    let swap_auth = Address::from_str(&st.cfg.amm.swap_authority).unwrap();
    let amm_lp_mint = Address::from_str(&st.cfg.amm.pool_mint).unwrap();
    let amm_fee_acct = Address::from_str(&st.cfg.amm.fee_account).unwrap();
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

    let alt_key = Address::from_str(&st.cfg.alt_address).unwrap();
    let alt_account = match load_alt_account(&st.rpc, &alt_key) {
        Ok(a) => a,
        Err(e) => return (502, json!({"error": format!("load ALT: {e}")})),
    };
    let sig = match send_v0_and_confirm(&rpc_url, &ixs, &relayer_copy, &[&relayer_copy], &[alt_account]) {
        Ok(s) => s,
        Err(e) => {
            // Reclaim ephemeral stage PDA rent cleanly before returning the error.
            let _ = st.rpc.send_and_confirm(
                &[ix_zk_close_stage(&verifier_id, &relayer_pk, &stage_pda)],
                &relayer_copy,
                &[&relayer_copy],
            );
            return (502, json!({"error": format!("atomic flash-swap v0 tx failed: {e}")}));
        }
    };

    // Update mirror state with spent nullifiers, BuyProceedsNote leaf, and sealed DRGDISC2 memo!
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
    let memo_env = match seal_pool5_discovery_memo(
        &desc.ek_1024,
        &desc.dir_id,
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
    let _ = st.save_ledger();

    (
        200,
        json!({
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

fn handle_relay_joinsplit(state: &Arc<Mutex<DaemonState>>, body: &Value) -> (u16, Value) {
    let js = match body.get("joinsplit") {
        Some(v) => v,
        None => return (400, json!({"error": "missing joinsplit object"})),
    };
    let depth = js.get("depth").and_then(Value::as_u64).unwrap_or(POOL_DEPTH as u64) as usize;
    let tier_str = js
        .get("security_tier")
        .and_then(Value::as_str)
        .unwrap_or("Standard128");
    let tier = match parse_security_tier(tier_str) {
        Ok(t) => t,
        Err(e) => return (400, json!({"error": e})),
    };
    let vk_digest = match js
        .get("vk_digest")
        .and_then(Value::as_str)
        .ok_or("missing joinsplit.vk_digest".to_string())
        .and_then(hex_decode_fixed::<32>)
    {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": e})),
    };
    let statements_root = match js
        .get("statements_root")
        .and_then(Value::as_str)
        .ok_or("missing joinsplit.statements_root".to_string())
        .and_then(hex_decode_fixed::<32>)
    {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": e})),
    };
    let proof_bytes = match js
        .get("proof_bytes")
        .and_then(Value::as_str)
        .ok_or("missing joinsplit.proof_bytes".to_string())
        .and_then(|b| BASE64.decode(b).map_err(|e| e.to_string()))
    {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": e})),
    };
    let stmt_obj = match js.get("statement") {
        Some(v) => v,
        None => return (400, json!({"error": "missing joinsplit.statement"})),
    };
    let get32 = |key: &str| -> Result<[u8; 32], String> {
        stmt_obj
            .get(key)
            .and_then(Value::as_str)
            .ok_or_else(|| format!("missing statement.{key}"))
            .and_then(hex_decode_fixed::<32>)
    };
    let getu64 = |obj: &Value, key: &str| -> Result<u64, String> {
        obj.get(key)
            .and_then(|v| v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok())))
            .ok_or_else(|| format!("missing/invalid {key}"))
    };
    let stmt = match (
        get32("pool_root"),
        get32("pool_scope"),
        get32("nf0"),
        get32("nf1"),
        get32("cm_out0"),
        get32("cm_out1"),
        get32("pub_asset"),
        getu64(stmt_obj, "public_withdraw_amount"),
        getu64(stmt_obj, "relayer_fee"),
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
        _ => return (400, json!({"error": "malformed joinsplit.statement fields"})),
    };

    let memo_hash = match body
        .get("memo_hash")
        .and_then(Value::as_str)
        .ok_or("missing memo_hash".to_string())
        .and_then(hex_decode_fixed::<32>)
    {
        Ok(v) => v,
        Err(e) => return (400, json!({"error": e})),
    };
    let memos_b64: Vec<String> = match body.get("drgdisc2_memos").and_then(Value::as_array) {
        Some(arr) => arr
            .iter()
            .filter_map(|v| v.as_str().map(ToString::to_string))
            .collect(),
        None => Vec::new(),
    };
    let mut memos_raw: Vec<Vec<u8>> = Vec::with_capacity(memos_b64.len());
    for m in &memos_b64 {
        match BASE64.decode(m) {
            Ok(b) => memos_raw.push(b),
            Err(e) => return (400, json!({"error": format!("invalid memo base64: {e}")})),
        }
    }
    let memo_refs: Vec<&[u8]> = memos_raw.iter().map(Vec::as_slice).collect();
    if pool5_joinsplit_memo_hash(&memo_refs) != memo_hash {
        return (400, json!({"error": "memo_hash does not match drgdisc2_memos"}));
    }

    let recipient = match body.get("recipient").and_then(Value::as_str) {
        Some(r) => match decode_bytes32(r) {
            Ok(b) => b,
            Err(e) => return (400, json!({"error": e})),
        },
        None => [0u8; 32],
    };
    let settlement_mode = body
        .get("settlement_mode")
        .and_then(Value::as_str)
        .unwrap_or("layerless_spine");
    if settlement_mode != "layerless_spine" && settlement_mode != "direct_l1" {
        return (400, json!({"error": "settlement_mode must be layerless_spine or direct_l1"}));
    }

    let mut st = state.lock().unwrap();
    if depth != st.cfg.pool_depth {
        return (400, json!({"error": format!("joinsplit depth {depth} != pool_depth {}", st.cfg.pool_depth)}));
    }
    if let Ok(exp_leaf) = getu64(body, "expected_leaf_index") {
        if exp_leaf != u64::from(st.tree.len()) {
            return (
                409,
                json!({
                    "error": format!(
                        "stale expected_leaf_index {exp_leaf}; current leaf_count is {} — resync and re-seal memos",
                        st.tree.len()
                    )
                }),
            );
        }
    }
    let pool_scope = hex_decode_fixed::<32>(&st.cfg.pool_scope_hex).unwrap();
    if stmt.pool_scope != pool_scope {
        return (400, json!({"error": "joinsplit pool_scope mismatch"}));
    }
    if !st.known_roots.contains(&stmt.pool_root) {
        return (400, json!({"error": "joinsplit references unknown pool_root"}));
    }
    if stmt.nf0 == stmt.nf1 {
        return (400, json!({"error": "duplicate nullifiers nf0 == nf1"}));
    }
    if st.spent_nullifiers.contains(&stmt.nf0) || st.spent_nullifiers.contains(&stmt.nf1) {
        return (409, json!({"error": "nullifier already spent"}));
    }

    let relayer_pk = st.relayer.pubkey();
    let relayer_terms = Pool5JoinSplitRelayerTerms {
        recipient,
        relayer: relayer_pk.to_bytes(),
        relayer_fee: stmt.relayer_fee,
        public_withdraw_amount: stmt.public_withdraw_amount,
        target_chain_scope: pool_scope,
        memo_hash,
    };
    if relayer_terms.binding() != stmt.relayer_recipient_binding {
        return (400, json!({"error": "relayer_recipient_binding mismatch"}));
    }
    let proved = ProvedSlab {
        vk_digest,
        statements_root,
        batch_count: js.get("batch_count").and_then(Value::as_u64).unwrap_or(1) as u16,
        security_tier: tier.tag(),
        proof_bytes,
    };
    if let Err(e) = verify_pool5_joinsplit(depth, &stmt, &relayer_terms, tier, &proved) {
        return (400, json!({"error": format!("Pool5JoinSplit host verification failed: {e:?}")}));
    }

    // Verify attached Zero-Wait Qrom128 Association-Set Proof-of-Innocence proofs + bus links!
    let mut poi_verified = false;
    if let Some(arr) = body.get("association_proofs").and_then(Value::as_array) {
        if !arr.is_empty() {
            if arr.len() != 2 {
                return (400, json!({"error": "association_proofs must contain exactly 2 proofs (one per JoinSplit input)"}));
            }
            let expected_links = [stmt.poi_link_commit0, stmt.poi_link_commit1];
            let expected_clean_root = st.clean_assoc.root();
            let expected_bad_root = st.bad_gap.root();
            let req_mode = body.get("poi_mode").and_then(|v| parse_poi_mode(v).ok());
            for (idx, item) in arr.iter().enumerate() {
                let p_depth = item.get("depth").and_then(Value::as_u64).unwrap_or(st.cfg.poi_depth as u64) as usize;
                let profile_str = item.get("profile").and_then(Value::as_str).unwrap_or("Qrom128");
                if profile_str != "Qrom128" {
                    return (400, json!({"error": "PoI profile must be Qrom128"}));
                }
                let ps = match item.get("statement") {
                    Some(v) => v,
                    None => return (400, json!({"error": "missing association_proof statement"})),
                };
                let p_scope = match ps.get("pool_scope").and_then(Value::as_str).and_then(|s| hex_decode_fixed::<32>(s).ok()) {
                    Some(v) if v == pool_scope => v,
                    _ => return (400, json!({"error": format!("PoI #{idx} pool_scope mismatch")})),
                };
                let p_schema = getu64(ps, "bus_schema").unwrap_or(0);
                if p_schema != POOL5_POI_BUS_SCHEMA_V1 {
                    return (400, json!({"error": format!("PoI #{idx} bus_schema mismatch")}));
                }
                let p_link = match ps.get("poi_link_commit").and_then(Value::as_str).and_then(|s| hex_decode_fixed::<32>(s).ok()) {
                    Some(v) if v == expected_links[idx] => v,
                    _ => return (400, json!({"error": format!("PoI #{idx} bus link commit does not match JoinSplit input {idx}")})),
                };
                let p_clean = match ps.get("clean_assoc_root").and_then(Value::as_str).and_then(|s| hex_decode_fixed::<32>(s).ok()) {
                    Some(v) if v == expected_clean_root => v,
                    _ => return (400, json!({"error": format!("PoI #{idx} clean_assoc_root mismatch")})),
                };
                let p_bad = match ps.get("bad_gap_root").and_then(Value::as_str).and_then(|s| hex_decode_fixed::<32>(s).ok()) {
                    Some(v) if v == expected_bad_root => v,
                    _ => return (400, json!({"error": format!("PoI #{idx} bad_gap_root mismatch")})),
                };
                let p_mode = match ps.get("mode").and_then(|v| parse_poi_mode(v).ok()) {
                    Some(m) => {
                        if let Some(rm) = req_mode {
                            if m != rm {
                                return (400, json!({"error": format!("PoI #{idx} mode mismatch")}));
                            }
                        }
                        m
                    }
                    None => return (400, json!({"error": format!("PoI #{idx} invalid mode")})),
                };
                let p_bytes = match item
                    .get("proof_bytes")
                    .and_then(Value::as_str)
                    .ok_or("missing PoI proof_bytes".to_string())
                    .and_then(|b| BASE64.decode(b).map_err(|e| e.to_string()))
                {
                    Ok(v) => v,
                    Err(e) => return (400, json!({"error": e})),
                };
                let mv_proof = match MicroVoleithProof::from_bytes(&p_bytes) {
                    Some(p) => p,
                    None => return (400, json!({"error": format!("PoI #{idx} malformed MicroVoleithProof")})),
                };
                let poi_stmt = Pool5PoiPublic {
                    pool_scope: p_scope,
                    bus_schema: p_schema,
                    poi_link_commit: p_link,
                    clean_assoc_root: p_clean,
                    bad_gap_root: p_bad,
                    mode: p_mode,
                };
                if let Err(e) = verify_poi_micro_voleith(
                    p_depth,
                    &poi_stmt,
                    MicroVoleithProfile::Qrom128,
                    &mv_proof,
                ) {
                    return (400, json!({"error": format!("PoI #{idx} verification failed: {e:?}")}));
                }
            }
            poi_verified = true;
        }
    }

    // Settle on LIVE Solana Devnet!
    let program_id = Address::from_str(&st.cfg.dreggfi_program_id).unwrap();
    let verifier_id = Address::from_str(&st.cfg.dsig_verifier_program_id).unwrap();
    let pool_id = hex_decode_fixed::<32>(&st.cfg.pool_id_hex).unwrap();
    let relayer_copy = st.relayer.insecure_clone();

    let tx_sig = if settlement_mode == "layerless_spine" {
        let spine_vault_addr = Address::from_str(&st.cfg.spine_vault_pda).unwrap();
        let vault_raw = match st.rpc.get_account_data(&spine_vault_addr) {
            Ok(Some(d)) => d,
            Ok(None) => return (502, json!({"error": "ZkSpineVault PDA missing on Devnet"})),
            Err(e) => return (502, json!({"error": format!("fetch ZkSpineVault: {e}")})),
        };
        let mut vault_state = match ZkSpineVault::unpack(&vault_raw) {
            Some(v) => v,
            None => return (502, json!({"error": "failed to unpack ZkSpineVault"})),
        };
        if vault_state.pending_tip_seq != 0 {
            let (pending_tip_addr, _) =
                spine_tip_pda(&program_id, &spine_vault_addr, vault_state.pending_tip_seq);
            let fin_ix =
                ix_finalize_spine_tip(&program_id, &spine_vault_addr, &pending_tip_addr, &relayer_pk);
            if let Err(e) = st.rpc.send_and_confirm(&[fin_ix], &relayer_copy, &[&relayer_copy]) {
                return (
                    409,
                    json!({"error": format!("prior spine tip {} still within challenge window: {e}", vault_state.pending_tip_seq)}),
                );
            }
            let refreshed = match st.rpc.get_account_data(&spine_vault_addr) {
                Ok(Some(d)) => d,
                _ => return (502, json!({"error": "failed to reload ZkSpineVault after finalize"})),
            };
            vault_state = match ZkSpineVault::unpack(&refreshed) {
                Some(v) => v,
                None => return (502, json!({"error": "failed to unpack ZkSpineVault after finalize"})),
            };
        }
        let post_agent = keccak256_parts(&[
            b"DRGPOOL5/SPINE-JS/v1",
            &stmt.cm_out0,
            &stmt.cm_out1,
            &memo_hash,
        ]);
        let obj = SpineObject {
            vk_digest,
            nullifier: stmt.nf0,
            post_agent_state: post_agent,
            payout: None,
        };
        let mut nft_clone = st.spine_nft.clone();
        let mut outbox_clone = st.spine_outbox.clone();
        let block = match SpineBlock::build(
            spine_vault_addr.as_array(),
            &vault_state,
            &[obj],
            &stmt.nf1,
            &mut nft_clone,
            &mut outbox_clone,
        ) {
            Some(b) => b,
            None => return (500, json!({"error": "failed to build Layerless SpineBlock"})),
        };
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
                st.ledger.spine_tip_height = vault_state.next_tip_seq + 1;
                r.signature
            }
            Err(e) => return (502, json!({"error": format!("ASSERT_SPINE_TIP on Devnet failed: {e}")})),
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
            Ok(r) => r.signature,
            Err(e) => return (502, json!({"error": format!("EXECUTE_POOL5_JOINSPLIT failed: {e}")})),
        }
    };

    // Commit nullifiers, output commitments, and discovery memos into daemon state.
    if st.spent_nullifiers.insert(stmt.nf0) {
        st.ledger.spent_nullifiers_hex.push(hex_encode(&stmt.nf0));
    }
    if st.spent_nullifiers.insert(stmt.nf1) {
        st.ledger.spent_nullifiers_hex.push(hex_encode(&stmt.nf1));
    }
    let _ = st.record_leaf(stmt.cm_out0);
    let _ = st.record_leaf(stmt.cm_out1);
    for m in memos_b64 {
        st.ledger.drgdisc2_memos_b64.push(m);
    }
    st.record_tx(&tx_sig, &format!("joinsplit_{settlement_mode}"));
    let _ = st.save_ledger();

    (
        200,
        json!({
            "tx_signature": tx_sig,
            "explorer_url": explorer_url(&tx_sig),
            "poi_verified": poi_verified,
            "settlement_mode": settlement_mode,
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
        .unwrap_or("Ternary-Bonsai-2-2B");
    let prompt = body.get("prompt").and_then(Value::as_str).unwrap_or("");

    let mut st = state.lock().unwrap();
    let key = (tab_id, allowance_id);
    if !st.payword_tabs.contains_key(&key) {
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
                max_ticks,
                unit_price,
                verifier,
            },
        );
    }
    let tab = st.payword_tabs.get_mut(&key).unwrap();
    if tab.pay_root != pay_root
        || tab.chain_id != chain_id
        || tab.max_ticks != max_ticks
        || tab.unit_price != unit_price
    {
        return (400, json!({"error": "PayWord channel parameters do not match previously registered tab"}));
    }
    let verified_tick = match tab.verifier.verify_tick(&frame) {
        Ok(t) => t,
        Err(e) => {
            return (
                400,
                json!({"error": format!("PayWord tick verification rejected (replay or invalid hash chain): {e:?}")}),
            );
        }
    };
    let accrued_payout = u64::from(verified_tick).saturating_mul(unit_price);

    let (token_output, mut receipt, receipt_verified) =
        match st
            .stapled_model
            .infer_stapled(model_name, prompt, verified_tick, &tab_id, &frame_bytes)
        {
            Ok(v) => v,
            Err(e) => return (500, json!({"error": format!("stapled inference failed: {e}")})),
        };
    if let Some(obj) = receipt.as_object_mut() {
        obj.insert("accrued_payout".into(), json!(accrued_payout.to_string()));
        obj.insert("tab_id".into(), json!(hex_encode(&tab_id)));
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

/// Blind `dregg-onion` (`ML-KEM-768 + Decaf448`) + `180 B` `AffineSurbEnvelope` ingress handler:
/// unwraps either a full 3-hop `CompactForwardPacket` (`mode = "compact_forward_3hop"`) or an
/// exit-hop hybrid worker-sealed payload (`mode = "worker_sealed"`), dispatches the decrypted
/// gasless `JoinSplit` or `CoReceipt` swap request with ZERO client IP or network identity,
/// and returns the settled tx receipt sealed inside the client's single-use `180 B` SURB.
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

    // Unwrap onion hops + hybrid ML-KEM-768 + Decaf448 worker payload, then drop state lock
    // BEFORE dispatching the inner relayer handler (zero client IP / socket metadata passed).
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
                st.onion_ingress.unwrap_3hop_forward(&mut pkt)
            };
            match unwrapped {
                Ok(f) => (f, true),
                Err(e) => return (400, json!({"error": format!("onion unwrap rejected: {e:?}")})),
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
                let st = state.lock().unwrap();
                st.onion_ingress
                    .unwrap_worker_sealed(tick_id, cohort_id, &raw_bytes)
            };
            match unwrapped {
                Ok(f) => (f, false),
                Err(e) => {
                    return (
                        400,
                        json!({"error": format!("worker_sealed decrypt rejected: {e:?}")}),
                    );
                }
            }
        }
        other => {
            return (
                400,
                json!({"error": format!("unsupported onion mode '{other}' (expected compact_forward_3hop or worker_sealed)")}),
            );
        }
    };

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
        OnionBlindRouteKind::PqTlsnFiatCoReceipt => (
            400,
            json!({"error": "PqTlsnFiatCoReceipt settlements are dispatched via LayerlessSpineHost/BushelHost"}),
        ),
        OnionBlindRouteKind::WibeClaim => handle_wibe_claim(state, &inner_json),
    };

    let reply_envelope = json!({
        "http_status": inner_status,
        "body": inner_resp,
    });
    let reply_bytes = match serde_json::to_vec(&reply_envelope) {
        Ok(b) => b,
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

    // Auto-graduation fast path: if recipient already graduated a verified `PrfDirectoryEntry` for
    // `gate_id`, bypass the `(t, N)` cohort completely and emit a `0`-cohort `2,126 B` `DRGDISC2` memo!
    if !force_wibe {
        if let Some(grad) = st.ledger.graduated_directory.get(&gate_id_hex).cloned() {
            let owner_root = match hex_decode_fixed::<32>(&grad.owner_root_hex) {
                Ok(v) => v,
                Err(e) => return (500, json!({"error": format!("corrupt graduated owner_root: {e}")})),
            };
            let dir_id = match hex_decode_fixed::<32>(&grad.dir_id_hex) {
                Ok(v) => v,
                Err(e) => return (500, json!({"error": format!("corrupt graduated dir_id: {e}")})),
            };
            let ek_raw = match BASE64.decode(&grad.ek_1024_b64) {
                Ok(b) if b.len() == MLKEM1024_EK_BYTES => b,
                _ => return (500, json!({"error": "corrupt graduated ek_1024"})),
            };
            let ek_1024: [u8; MLKEM1024_EK_BYTES] = ek_raw.try_into().unwrap();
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
            let env_bytes = match seal_pool5_discovery_memo(
                &ek_1024,
                &dir_id,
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
            let _ = st.save_ledger();
            return (
                200,
                json!({
                    "graduated": true,
                    "cohort_rounds": 0,
                    "memo_format": "DRGDISC2",
                    "memo_bytes": env_bytes.len(),
                    "drgdisc2_memo": memo_b64,
                    "gate_id": gate_id_hex,
                    "dir_id": grad.dir_id_hex,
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
    let mut claim_seed = [0u8; 32];
    let mut salt = [0u8; 24];
    OsRng.fill_bytes(&mut claim_seed);
    OsRng.fill_bytes(&mut salt);
    let sk_escrow = derive_wibe_escrow_spend_key(&claim_seed, &gate_id);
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

    let escrow_secret_json = json!({
        "claim_seed": hex_encode(&claim_seed),
        "sk_escrow": hex_encode(&sk_escrow),
        "escrow_leaf_index": leaf_idx,
        "asset": asset_key,
        "amount": amount.to_string(),
        "note_preimage_b64": BASE64.encode(escrow_note.preimage()),
        "auth_grant_b64": auth_grant_b64,
    });
    let secret_bytes = serde_json::to_vec(&escrow_secret_json).unwrap();
    let ct = match encrypt_witness_kem_os(
        &st.wibe_cohort.params,
        &st.wibe_cohort.mpk,
        &condition,
        &secret_bytes,
    ) {
        Ok(c) => c,
        Err(e) => return (500, json!({"error": format!("DRGWIBE1 encrypt failed: {e:?}")})),
    };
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
        amount,
        escrow_leaf_index: leaf_idx,
        escrow_note_cm_hex: hex_encode(&cm),
        wibe_memo_hash_hex: hex_encode(&wibe_memo_hash),
        l1_anchor_64b_hex: hex_encode(&l1_anchor_64b),
        wibe_ct_b64: wibe_ct_b64.clone(),
        claimed: false,
        claimed_leaf_indices: Vec::new(),
    });
    if let Some((rabe_b64, _, _)) = &attached_rabe1 {
        st.ledger.drgrabe1_memos_b64.push(rabe_b64.clone());
    }
    let _ = st.save_ledger();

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

            // 2. Parse and verify real `Pool5JoinSplit` sweep proof + `DRGDISC2` discovery memos!
            let js = match body.get("joinsplit") {
                Some(v) => v,
                None => return (400, json!({"error": "missing joinsplit proof"})),
            };
            let depth = js
                .get("depth")
                .and_then(Value::as_u64)
                .unwrap_or(POOL_DEPTH as u64) as usize;
            let tier = match parse_security_tier(
                js.get("security_tier")
                    .and_then(Value::as_str)
                    .unwrap_or("Standard128"),
            ) {
                Ok(t) => t,
                Err(e) => return (400, json!({"error": e})),
            };
            let stmt_v = match js.get("statement") {
                Some(v) => v,
                None => return (400, json!({"error": "missing joinsplit.statement"})),
            };
            let parse_stmt_32 = |field: &str| -> Result<[u8; 32], String> {
                stmt_v
                    .get(field)
                    .and_then(Value::as_str)
                    .ok_or_else(|| format!("missing joinsplit.statement.{field}"))
                    .and_then(hex_decode_fixed::<32>)
            };
            let parse_u64_field = |val: &Value, field: &str| -> u64 {
                val.get(field)
                    .and_then(|v| v.as_u64().or_else(|| v.as_str().and_then(|s| s.parse().ok())))
                    .unwrap_or(0)
            };
            let stmt = match (
                parse_stmt_32("pool_root"),
                parse_stmt_32("pool_scope"),
                parse_stmt_32("nf0"),
                parse_stmt_32("nf1"),
                parse_stmt_32("cm_out0"),
                parse_stmt_32("cm_out1"),
                parse_stmt_32("pub_asset"),
                parse_stmt_32("relayer_recipient_binding"),
                parse_stmt_32("poi_link_commit0"),
                parse_stmt_32("poi_link_commit1"),
            ) {
                (
                    Ok(pool_root),
                    Ok(pool_scope),
                    Ok(nf0),
                    Ok(nf1),
                    Ok(cm_out0),
                    Ok(cm_out1),
                    Ok(pub_asset),
                    Ok(relayer_recipient_binding),
                    Ok(poi_link_commit0),
                    Ok(poi_link_commit1),
                ) => Pool5JoinSplitPublic {
                    pool_root,
                    pool_scope,
                    nf0,
                    nf1,
                    cm_out0,
                    cm_out1,
                    pub_asset,
                    public_withdraw_amount: parse_u64_field(stmt_v, "public_withdraw_amount"),
                    relayer_fee: parse_u64_field(stmt_v, "relayer_fee"),
                    relayer_recipient_binding,
                    poi_link_commit0,
                    poi_link_commit1,
                },
                _ => return (400, json!({"error": "malformed joinsplit.statement fields"})),
            };
            let proof_bytes = match js
                .get("proof_bytes")
                .and_then(Value::as_str)
                .ok_or_else(|| "missing joinsplit.proof_bytes".to_string())
                .and_then(|s| BASE64.decode(s).map_err(|e| e.to_string()))
            {
                Ok(b) => b,
                Err(e) => return (400, json!({"error": e})),
            };
            let vk_digest = match js
                .get("vk_digest")
                .and_then(Value::as_str)
                .ok_or_else(|| "missing joinsplit.vk_digest".to_string())
                .and_then(hex_decode_fixed::<32>)
            {
                Ok(v) => v,
                Err(e) => return (400, json!({"error": e})),
            };
            let statements_root = match js
                .get("statements_root")
                .and_then(Value::as_str)
                .ok_or_else(|| "missing joinsplit.statements_root".to_string())
                .and_then(hex_decode_fixed::<32>)
            {
                Ok(v) => v,
                Err(e) => return (400, json!({"error": e})),
            };
            let batch_count = js.get("batch_count").and_then(Value::as_u64).unwrap_or(1) as u16;
            let proved = ProvedSlab {
                vk_digest,
                statements_root,
                batch_count,
                security_tier: tier as u8,
                proof_bytes,
            };

            let memos_b64: Vec<String> = match body.get("drgdisc2_memos").and_then(Value::as_array) {
                Some(arr) if !arr.is_empty() => arr
                    .iter()
                    .filter_map(|v| v.as_str().map(ToString::to_string))
                    .collect(),
                _ => return (400, json!({"error": "missing non-empty drgdisc2_memos"})),
            };
            let mut decoded_memos = Vec::with_capacity(memos_b64.len());
            for m in &memos_b64 {
                let raw = match BASE64.decode(m) {
                    Ok(b) => b,
                    Err(e) => return (400, json!({"error": format!("invalid drgdisc2_memo base64: {e}")})),
                };
                if NoteDiscoveryEnvelope::decode(&raw).is_err() {
                    return (400, json!({"error": "invalid DRGDISC2 note discovery envelope"}));
                }
                decoded_memos.push(raw);
            }
            let memo_refs: Vec<&[u8]> = decoded_memos.iter().map(Vec::as_slice).collect();
            let memo_hash = pool5_joinsplit_memo_hash(&memo_refs);
            if let Some(mh_hex) = body.get("memo_hash").and_then(Value::as_str) {
                match hex_decode_fixed::<32>(mh_hex) {
                    Ok(mh) if mh == memo_hash => {}
                    _ => return (400, json!({"error": "memo_hash does not match drgdisc2_memos"})),
                }
            }

            let relayer_pk_bytes = {
                let st = state.lock().unwrap();
                st.relayer.pubkey().to_bytes()
            };
            let relayer_terms = Pool5JoinSplitRelayerTerms {
                recipient: [0u8; 32],
                relayer: relayer_pk_bytes,
                relayer_fee: stmt.relayer_fee,
                public_withdraw_amount: stmt.public_withdraw_amount,
                target_chain_scope: stmt.pool_scope,
                memo_hash,
            };
            if let Err(e) = verify_pool5_joinsplit(depth, &stmt, &relayer_terms, tier, &proved) {
                return (
                    400,
                    json!({"error": format!("Pool5JoinSplit sweep verification failed: {e:?}")}),
                );
            }

            // 3. Atomically settle sweep into recipient's FaceID-PRF note + graduate `PrfDirectoryEntry`!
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
            if st.ledger.wibe_escrows[escrow_pos].claimed {
                return (409, json!({"error": "WIBE escrow already claimed"}));
            }
            if !st.known_roots.contains(&stmt.pool_root) {
                return (400, json!({"error": "joinsplit pool_root unknown"}));
            }
            if st.spent_nullifiers.contains(&stmt.nf0) || st.spent_nullifiers.contains(&stmt.nf1) {
                return (409, json!({"error": "escrow nullifier already spent"}));
            }

            let (idx0, _) = match st.record_leaf(stmt.cm_out0) {
                Ok(v) => v,
                Err(e) => return (500, json!({"error": e})),
            };
            let (idx1, pool_root) = match st.record_leaf(stmt.cm_out1) {
                Ok(v) => v,
                Err(e) => return (500, json!({"error": e})),
            };
            st.spent_nullifiers.insert(stmt.nf0);
            st.spent_nullifiers.insert(stmt.nf1);
            st.ledger.spent_nullifiers_hex.push(hex_encode(&stmt.nf0));
            st.ledger.spent_nullifiers_hex.push(hex_encode(&stmt.nf1));
            for m in memos_b64 {
                st.ledger.drgdisc2_memos_b64.push(m);
            }

            let gate_id_hex = st.ledger.wibe_escrows[escrow_pos].gate_id_hex.clone();
            st.ledger.wibe_escrows[escrow_pos].claimed = true;
            st.ledger.wibe_escrows[escrow_pos].claimed_leaf_indices = vec![idx0, idx1];
            st.ledger.graduated_directory.insert(
                gate_id_hex.clone(),
                GraduatedDirectoryRecord {
                    gate_id_hex: gate_id_hex.clone(),
                    dir_id_hex: hex_encode(&dir_id),
                    pk_prf_hex: hex_encode(&pk_prf),
                    ek_1024_b64: BASE64.encode(ek_1024),
                    guardian_policy_root_hex: hex_encode(&guardian_policy_root),
                    owner_root_hex: hex_encode(&recipient_owner_root),
                    graduated_at_leaf_index: idx0,
                },
            );
            let _ = st.save_ledger();

            (
                200,
                json!({
                    "action": "sweep_and_graduate",
                    "swept": true,
                    "graduated": true,
                    "escrow_id": escrow_id_hex,
                    "gate_id": gate_id_hex,
                    "dir_id": hex_encode(&dir_id),
                    "owner_root": hex_encode(&recipient_owner_root),
                    "out0_leaf_index": idx0.to_string(),
                    "out1_leaf_index": idx1.to_string(),
                    "pool_root": hex_encode(&pool_root),
                    "subsequent_send_mode": "DRGDISC2_0_COHORT_2126B",
                }),
            )
        }
        other => (
            400,
            json!({"error": format!("unsupported WIBE claim action '{other}' (expected extract_blinded_shares or sweep_and_graduate)")}),
        ),
    }
}

/// `POST /v1/rabe/memo`: validate and store a Zero-PKG `< 4 KB` `DRGRABE1` multi-slot policy KEM
/// envelope (`S = 1..12` slots, `2,158..3,940 B <= 4,096 B`) for `/v1/sync` distribution.
fn handle_rabe_memo(state: &Arc<Mutex<DaemonState>>, body: &Value) -> (u16, Value) {
    let b64 = match body.get("rabe1_memo_b64").and_then(Value::as_str) {
        Some(v) => v,
        None => return (400, json!({"error": "missing rabe1_memo_b64"})),
    };
    let raw = match BASE64.decode(b64) {
        Ok(b) => b,
        Err(e) => return (400, json!({"error": format!("invalid rabe1_memo_b64: {e}")})),
    };
    let env = match AuthmeshRabe1Envelope::decode(&raw) {
        Ok(e) => e,
        Err(e) => return (400, json!({"error": format!("invalid DRGRABE1 envelope: {e:?}")})),
    };
    let mut st = state.lock().unwrap();
    let idx = st.ledger.drgrabe1_memos_b64.len();
    st.ledger.drgrabe1_memos_b64.push(b64.to_string());
    let _ = st.save_ledger();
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
// HTTP/1.1 Server Loop
// -------------------------------------------------------------------------------------------------

fn write_http_json(stream: &mut TcpStream, status: u16, body: &Value) {
    let reason = match status {
        200 => "OK",
        204 => "No Content",
        400 => "Bad Request",
        404 => "Not Found",
        405 => "Method Not Allowed",
        409 => "Conflict",
        413 => "Payload Too Large",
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
         Access-Control-Allow-Origin: *\r\n\
         Access-Control-Allow-Methods: GET, POST, OPTIONS\r\n\
         Access-Control-Allow-Headers: Content-Type, Accept\r\n\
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

fn handle_connection(mut stream: TcpStream, state: Arc<Mutex<DaemonState>>) {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(30)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(180)));
    let mut reader = BufReader::new(match stream.try_clone() {
        Ok(s) => s,
        Err(_) => return,
    });
    let mut request_line = String::new();
    if reader.read_line(&mut request_line).unwrap_or(0) == 0 {
        return;
    }
    let parts: Vec<&str> = request_line.split_whitespace().collect();
    if parts.len() < 2 {
        write_http_json(&mut stream, 400, &json!({"error": "malformed HTTP request"}));
        return;
    }
    let method = parts[0];
    let target = parts[1];
    let mut content_len: usize = 0;
    loop {
        let mut line = String::new();
        if reader.read_line(&mut line).unwrap_or(0) == 0 {
            break;
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            break;
        }
        if let Some((k, v)) = trimmed.split_once(':') {
            if k.eq_ignore_ascii_case("content-length") {
                content_len = v.trim().parse().unwrap_or(0);
            }
        }
    }
    if method == "OPTIONS" {
        write_http_json(&mut stream, 204, &Value::Null);
        return;
    }
    if content_len > MAX_HTTP_BODY {
        write_http_json(&mut stream, 413, &json!({"error": "request body exceeds 16 MiB"}));
        return;
    }
    let mut raw_body = vec![0u8; content_len];
    if content_len > 0 && reader.read_exact(&mut raw_body).is_err() {
        write_http_json(&mut stream, 400, &json!({"error": "truncated request body"}));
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
            handle_sync(&state, after)
        }
        ("POST", "/v1/faucet")
        | ("POST", "/v1/intent/swap")
        | ("POST", "/v1/relay/joinsplit")
        | ("POST", "/v1/payword/inference")
        | ("POST", "/v1/wibe/deposit")
        | ("POST", "/v1/wibe/claim")
        | ("POST", "/v1/rabe/memo")
        | ("POST", "/v1/onion/submit") => match serde_json::from_slice::<Value>(&raw_body) {
            Ok(body) => match path {
                "/v1/faucet" => handle_faucet(&state, &body),
                "/v1/intent/swap" => handle_intent_swap(&state, &body),
                "/v1/relay/joinsplit" => handle_relay_joinsplit(&state, &body),
                "/v1/payword/inference" => handle_payword_inference(&state, &body),
                "/v1/wibe/deposit" => handle_wibe_deposit(&state, &body),
                "/v1/wibe/claim" => handle_wibe_claim(&state, &body),
                "/v1/rabe/memo" => handle_rabe_memo(&state, &body),
                "/v1/onion/submit" => handle_onion_submit(&state, &body),
                _ => unreachable!(),
            },
            Err(e) => (400, json!({"error": format!("invalid JSON body: {e}")})),
        },
        _ => (404, json!({"error": format!("unknown route {method} {path}")})),
    };
    if status >= 400 {
        eprintln!("[dreggfi-devnetd] HTTP {status} {method} {path}: {resp}");
    }
    write_http_json(&mut stream, status, &resp);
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
    let ledger: PersistedLedger = fs::read_to_string(state_dir.join("ledger.json"))
        .ok()
        .and_then(|s| serde_json::from_str(&s).ok())
        .unwrap_or_default();

    let mut tree = SparsePool5Tree::new(cfg.pool_depth).ok_or("invalid pool_depth")?;
    let mut known_roots = BTreeSet::new();
    known_roots.insert(tree.root());
    let mut clean_assoc = CleanAssociationTree::new(cfg.poi_depth).map_err(|e| format!("{e:?}"))?;
    let bad_gap = BadDepositGapTree::new(cfg.poi_depth).map_err(|e| format!("{e:?}"))?;
    for entry in &ledger.leaves {
        let cm = hex_decode_fixed::<32>(&entry.note_cm_hex)?;
        let (idx, root) = tree.insert(cm).ok_or("replay tree full")?;
        known_roots.insert(root);
        clean_assoc
            .insert_clean(u64::from(idx), cm)
            .map_err(|e| format!("{e:?}"))?;
    }
    let mut spent_nullifiers = BTreeSet::new();
    for hex_nf in &ledger.spent_nullifiers_hex {
        spent_nullifiers.insert(hex_decode_fixed::<32>(hex_nf)?);
    }

    // Verify on-chain Pool5State root matches our persisted mirror!
    let pool5_addr = Address::from_str(&cfg.pool5_pda).unwrap();
    if let Some(onchain_pool) = rpc.get_account_data(&pool5_addr).map_err(|e| e.to_string())? {
        if let Some(ps) = Pool5State::load(onchain_pool.as_slice()) {
            eprintln!(
                "[dreggfi-devnetd] Verified on-chain DRGPOOL5 {pool5_addr}: leaf_count={} root={}",
                ps.next_leaf_index(),
                hex_encode(&ps.current_root())
            );
            known_roots.insert(ps.current_root());
        }
    }

    let spine_vault_addr = Address::from_str(&cfg.spine_vault_pda).unwrap();
    let pool_id_bytes = hex_decode_fixed::<32>(&cfg.pool_id_hex)?;
    let spine_id_bytes = hex_decode_fixed::<32>(&cfg.spine_id_hex)?;
    let wibe_cohort = WibeCohortState::deterministic_devnet(&pool_id_bytes, &spine_id_bytes)?;
    let state = Arc::new(Mutex::new(DaemonState {
        state_dir: state_dir.to_path_buf(),
        cfg: cfg.clone(),
        relayer,
        rpc,
        ledger,
        tree,
        known_roots,
        spent_nullifiers,
        clean_assoc,
        bad_gap,
        spine_nft: SpineNftTree::new(),
        spine_outbox: dreggference_sdk::spine_vault::SpineOutbox::new(&spine_vault_addr),
        payword_tabs: BTreeMap::new(),
        stapled_model: StapledAiModel::new(),
        onion_ingress: OnionBlindRelayerIngress::new(777),
        wibe_cohort,
        submit_wibe_onchain: true,
    }));

    let listener = TcpListener::bind(bind).map_err(|e| format!("bind {bind}: {e}"))?;
    eprintln!(
        "[dreggfi-devnetd] LIVE on http://{bind} | network=solana-devnet | program={} | verifier={} | pool5={} | spine={} | amm={}",
        cfg.dreggfi_program_id,
        cfg.dsig_verifier_program_id,
        cfg.pool5_pda,
        cfg.spine_vault_pda,
        cfg.amm.swap_state,
    );
    for stream in listener.incoming().flatten() {
        let st = Arc::clone(&state);
        thread::spawn(move || handle_connection(stream, st));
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

    // 2. Shielded USDC & wSOL deposits into DRGPOOL5 via POST /v1/faucet!
    let usdc_faucet = http_json(
        &agent,
        "POST",
        &format!("{base}/v1/faucet"),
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
        &format!("{base}/v1/faucet"),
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

    // 3. Atomic zero-capital USDC -> wSOL CoReceipt Flash-Swap on Solana Devnet!
    let slot: u64 = http_json(&agent, "GET", &format!("{base}/v1/status"), None)?["current_slot"]
        .as_str()
        .unwrap()
        .parse()
        .unwrap();
    let mut fill_secret = [0u8; 32];
    let mut nonce = [0u8; 32];
    OsRng.fill_bytes(&mut fill_secret);
    OsRng.fill_bytes(&mut nonce);
    let swap_terms = ShieldedCoReceiptTerms {
        sell_mint: usdc_id,
        buy_mint: wsol_id,
        total_sell: 15_000_000,      // 15.00 USDC
        start_min_buy: 80_000_000,   // >= 0.08 wSOL slot-invariant floor
        end_min_buy: 80_000_000,
        auction_start_slot: slot,
        auction_end_slot: slot + 500,
        expiry_slot: slot + 12_000,
        min_lot: 1_000_000,
        receive_precommit: desc.receive_precommit,
        owner_root: desc.owner_root,
        predicate_vk_digest: [0u8; 32],
        linked_context_digest: [0u8; 32],
        nonce,
    };
    let swap_resp = http_json(
        &agent,
        "POST",
        &format!("{base}/v1/intent/swap"),
        Some(json!({
            "ownerRoot5": owner_hex,
            "receive_descriptor": desc_b64,
            "sell_asset": "usdc",
            "buy_asset": "wsol",
            "terms_bytes": BASE64.encode(swap_terms.encode()),
            "fill_secret": hex_encode(&fill_secret),
            "allow_dark_cow_netting": true,
            "settlement_mode": "atomic_flash_swap",
        })),
    )?;
    println!(
        "[SMOKE 2] Atomic FlashBegin -> SPL Token-Swap (USDC->wSOL) -> FlashSettle TX: {} | sold={} buy_delivered={} cm={}",
        swap_resp["explorer_url"], swap_resp["sold_amount"], swap_resp["buy_delivered"], swap_resp["buy_proceeds_cm"]
    );

    // 4. Gasless 2x2 Pool5JoinSplit + Zero-Wait Qrom128 PoI settled via 1-tx ZkSpineVault Layerless Spine!
    let sync = http_json(&agent, "GET", &format!("{base}/v1/sync?after=0"), None)?;
    let pool_root = hex_decode_fixed::<32>(sync["pool_root"].as_str().unwrap())?;
    let clean_root = hex_decode_fixed::<32>(sync["clean_assoc_root"].as_str().unwrap())?;
    let bad_root = hex_decode_fixed::<32>(sync["bad_gap_root"].as_str().unwrap())?;
    let poi_depth = sync["poi_depth"].as_u64().unwrap() as usize;
    let leaf_count = sync["leaf_count"].as_u64().unwrap();
    let usdc_leaf_idx: u64 = usdc_faucet["leaf_index"].as_str().unwrap().parse().unwrap();
    let usdc_note_raw = BASE64.decode(usdc_faucet["note_preimage"].as_str().unwrap()).unwrap();
    let usdc_note = DrgPool5Note::from_preimage(usdc_note_raw.as_slice().try_into().unwrap()).unwrap();
    let path0 = parse_sync_path(&sync["paths"][usdc_leaf_idx.to_string()])?;

    let sk_spend = dreggference_wire::pool5_joinsplit::pool5_sk_spend_domain(&prf);
    // Use custody spend key matching WasmPool5Vault::open (from panzk_passkey::prf_custody):
    let custody = panzk_passkey::prf_custody::FaceIdPrfCustody::from_prf_secret(prf).unwrap();
    let sk_real = *custody.sk_spend();
    let _ = sk_spend;
    let guard = desc.guardian_policy_root;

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
    let mut m_seed0 = [0u8; 32];
    let mut m_seed1 = [0u8; 32];
    OsRng.fill_bytes(&mut m_seed0);
    OsRng.fill_bytes(&mut m_seed1);
    let env0 = seal_pool5_discovery_memo(&desc.ek_1024, &desc.dir_id, &out0, leaf_count, b"js-out0", &m_seed0).unwrap();
    let env1 = seal_pool5_discovery_memo(&desc.ek_1024, &desc.dir_id, &out1, leaf_count + 1, b"js-out1", &m_seed1).unwrap();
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
            "drgdisc2_memos": [BASE64.encode(&env0), BASE64.encode(&env1)],
            "association_proofs": [poi_json(&poi_s0, &poi_p0), poi_json(&poi_s1, &poi_p1)],
            "poi_mode": "Both",
            "settlement_mode": "layerless_spine",
            "relayer_fee": "100000",
            "public_withdraw_amount": "0",
            "expected_leaf_index": leaf_count.to_string(),
        })),
    )?;
    println!(
        "[SMOKE 3+4] Gasless 2x2 JoinSplit + Qrom128 PoI + ZkSpineVault 1-tx Layerless Spine TX: {} | poi_verified={}",
        relay_resp["explorer_url"], relay_resp["poi_verified"]
    );

    // 5. PayWord verifiable --prove=stapled AI inference tick + replay rejection check!
    let mut tab_id = [0u8; 32];
    let mut allowance_id = [0u8; 32];
    let mut seed_pw = [0u8; 32];
    OsRng.fill_bytes(&mut tab_id);
    OsRng.fill_bytes(&mut allowance_id);
    OsRng.fill_bytes(&mut seed_pw);
    let max_ticks_pw: u32 = 64;
    let pay_root_pw = payword_iterate(&tab_id, &pool_scope, seed_pw, max_ticks_pw);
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
        "model": "Ternary-Bonsai-2-2B",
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
                 dreggfi-devnetd serve [--bind 0.0.0.0:47920] [--state-dir ...] [--relayer-keypair ...] [--rpc-url ...]\n  \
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
        };
        let tree = SparsePool5Tree::new(POOL_DEPTH).unwrap();
        let mut known_roots = BTreeSet::new();
        known_roots.insert(tree.root());
        let wibe_cohort = WibeCohortState::deterministic_devnet(&pool_id, &spine_id).unwrap();
        let rpc = RpcChainClient::new(DEFAULT_RPC_URL).unwrap();
        let state = Arc::new(Mutex::new(DaemonState {
            state_dir: dir.path().to_path_buf(),
            cfg,
            relayer,
            rpc,
            ledger: PersistedLedger::default(),
            tree,
            known_roots,
            spent_nullifiers: BTreeSet::new(),
            clean_assoc: CleanAssociationTree::new(POI_DEPTH).unwrap(),
            bad_gap: BadDepositGapTree::new(POI_DEPTH).unwrap(),
            spine_nft: SpineNftTree::new(),
            spine_outbox: dreggference_sdk::spine_vault::SpineOutbox::new(&spine_addr),
            payword_tabs: BTreeMap::new(),
            stapled_model: StapledAiModel::new(),
            onion_ingress: OnionBlindRelayerIngress::new(777),
            wibe_cohort,
            submit_wibe_onchain: false,
        }));
        (dir, state)
    }

    #[test]
    fn e2e_wibe_deposit_onion_claim_joinsplit_sweep_graduation_and_drgrabe1_policy() {
        let (_tmp, state) = test_daemon_state();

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

        // 2. Bob onboards with FaceID WebAuthn PRF, derives one-time `eph_root` (N=3 seats),
        //    and submits `POST /v1/wibe/claim` (`extract_blinded_shares`) OVER 3-hop `dregg-onion` SURB!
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

        // Wrap claim inside 3-hop Sphinx + 180 B SURB via `/v1/onion/submit`!
        let (circuit, worker_pk) = {
            let st = state.lock().unwrap();
            (
                st.onion_ingress.setup_client_circuit(7, 1, 256).unwrap(),
                st.onion_ingress.worker_public_key().clone(),
            )
        };
        let req_bytes = serde_json::to_vec(&claim_extract_req).unwrap();
        let onion_env = seal_onion_blind_submission(
            &circuit,
            &worker_pk,
            1,
            OnionBlindRouteKind::WibeClaim,
            196_608,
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
        let reply_env: Value = serde_json::from_slice(&reply_raw).unwrap();
        assert_eq!(reply_env["http_status"], json!(200), "inner claim: {reply_env}");
        let claim_resp = &reply_env["body"];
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

        // 4. Bob builds a REAL `Pool5JoinSplit` sweeping `escrow_note` -> Bob's `FaceIdPrfCustody` note
        //    and submits `action = "sweep_and_graduate"`!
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
        let env0 = seal_pool5_discovery_memo(
            &bob_dir.ek_1024,
            &bob_dir.dir_id,
            &bob_out0,
            escrow_leaf_idx + 1,
            b"wibe-swept",
            &[0x71u8; 32],
        )
        .unwrap();
        let env1 = seal_pool5_discovery_memo(
            &bob_dir.ek_1024,
            &bob_dir.dir_id,
            &bob_out1,
            escrow_leaf_idx + 2,
            b"wibe-zero",
            &[0x72u8; 32],
        )
        .unwrap();
        assert_eq!(env0.len(), NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES);
        let memo_hash = pool5_joinsplit_memo_hash(&[&env0, &env1]);
        let relayer_terms = Pool5JoinSplitRelayerTerms {
            recipient: [0u8; 32],
            relayer: relayer_pk_bytes,
            relayer_fee: 0,
            public_withdraw_amount: 0,
            target_chain_scope: pool_scope,
            memo_hash,
        };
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
        let (js_stmt, _, js_proved) =
            prove_pool5_joinsplit(&js_wit, SolanaSecurityTier::Everyday80).unwrap();

        let (sweep_st, sweep_resp) = handle_wibe_claim(
            &state,
            &json!({
                "action": "sweep_and_graduate",
                "escrow_id": escrow_id,
                "recipient_directory_entry": {
                    "dir_id": hex_encode(&bob_dir.dir_id),
                    "pk_prf": hex_encode(&bob_dir.pk_prf),
                    "ek_1024_b64": BASE64.encode(bob_dir.ek_1024),
                    "guardian_policy_root": hex_encode(&bob_guard_root),
                },
                "joinsplit": {
                    "depth": POOL_DEPTH,
                    "security_tier": "Everyday80",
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
                "drgdisc2_memos": [BASE64.encode(&env0), BASE64.encode(&env1)],
            }),
        );
        assert_eq!(sweep_st, 200, "sweep_and_graduate failed: {sweep_resp}");
        assert_eq!(sweep_resp["swept"], json!(true));
        assert_eq!(sweep_resp["graduated"], json!(true));

        // 5. Subsequent send to `github:emberian` AUTOMATICALLY graduates to `0`-cohort `2,126 B` `DRGDISC2`!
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
        assert!(opened_grad.len() >= 8 && &opened_grad[..8] == b"DRGPM5\x01\0");

        // 6. `DRGRABE1` `< 4 KB` Multi-Slot Policy Memo (S=4 roles, 2,644 B) + `DRGWIBE1` fallback!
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

        // Verify `/v1/sync` serves the `DRGRABE1` memo and all 4 roles + fallback decrypt cleanly!
        let (sync_st, sync_resp) = handle_sync(&state, 0);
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
}
