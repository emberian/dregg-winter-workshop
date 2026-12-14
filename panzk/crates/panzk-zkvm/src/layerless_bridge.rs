//! Sovereign `LayerlessSpineHost` ↔ `ZkSpineVault` / `DRGPOOL5` Cross-Anchor Bridge,
//! `FaceID-PRF` Unlinkable Intent Maker, and Gasless `DRGPOOL5` Relayer Engine.
//!
//! Connects the off-chain 3 ms `LayerlessSpineHost` (`CoReceipt`, `BatchCoReceipt`,
//! `DarkFbaSettlement`, and expressive `SemDsl` / `DRGLINK/BUS/v1` `commit48` membranes) to
//! external settlement & liquidity anchors (`DRGPOOL5` flash fills and `ZkSpineVault`
//! `prefix_spine_d4.slbc` outbox claims) without leaking `sk_spend` or linkable user identities.

use std::collections::{BTreeMap, HashSet};
use std::sync::OnceLock;

use dreggference_wire::coreceipt_flash::{
    bus_port_commitment, coreceipt_fill_binding, coreceipt_fill_bus_words_80b,
    coreceipt_fill_statements_root, CoReceiptBusLinkWitness, CoReceiptFillPublic,
    CoReceiptFillWitness, CoReceiptFlashError, FlashBeginCoReceiptFillArgs,
    FlashSettleCoReceiptFillArgs, PartialFillCoReceipt, ShieldedCoReceiptTerms,
    SpendPool5PrivateArgs, CORECEIPT_ACTION_FILL, SCHEMA_CORECEIPT_FILL_V1,
};
use dreggference_wire::pool5::{
    pool5_owner_root, pool5_pk_prf, pool5_spend_binding, DrgPool5Note, Pool5Error,
    Pool5InputWitness, Pool5SpendPublic, Pool5SpendWitness, SparsePool5Tree,
};
use dreggference_wire::spine_outbox::{
    encode_spine_claim_body, outbox_root32, payout_leaf, spine_outbox_witness,
    witness_public_words, SpineOutboxClaim, SpineOutboxTree, SPINE_CLAIM_EXTRA_BYTES,
};
use dsig_binfield::{BinDigest, BinZkProfile};
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_slab::blinded_port::PortSalt256;
use dsig_slab::slab_circuit::{
    prove_slab_circuit, verify_slab_circuit, LoadedSlabCircuit, SlabCircuitProof,
};
use dsig_slab::zk::ZkPcsMode;

use crate::bushel_host::{
    BushelHost, BushelId, CallAuthenticator, Digest50, FloorChecker, HostError, PrincipalId,
};
use crate::co_receipt::{
    assemble_batch_co_receipts_with_matcher_fee, assemble_co_receipt_turn,
    assemble_dark_fba_batch_co_receipts_with, pinned_leg_circuit, BatchEdge, CoReceipt,
    CoReceiptError, CounterpartyFill, MatcherFeeClaim,
};
use crate::dark_batch::DarkFbaSettlement;
use crate::layerless_spine::{SpineError, TurnEnvelope, TurnProof};
pub use crate::pool5_cell_port::{
    AssetFlowSummary, Pool5AssetRegistry, Pool5CellPortError, Pool5CellPortReceipt,
    Pool5CellValuePort, Pool5NoteSpendInput, UnifiedPool5CellLedger,
    SCHEMA_POOL5_CELL_VALUE_PORT_V1,
};

/// Canonical Lean-emitted `SLBC` bytes for `PanZk.Bushel.PrefixSpine.prefixSpineSlabCircuit 4`.
pub const PREFIX_SPINE_D4_SLBC_BYTES: &[u8] = include_bytes!("../descriptors/prefix_spine_d4.slbc");

const FACEID_SPEND_KEY_TAG: &[u8] = b"DRGPOOL5/SPEND/v1";
const FACEID_INTENT_TAG: &[u8] = b"DRGPOOL5/INTENT-UNLINK/v1";
const PROTOCOL_SPINE_OUTBOX_ZK: &[u8] = b"panzk-zkvm/zk-spine-vault/prefix-outbox/v1";

static PINNED_PREFIX_SPINE_D4: OnceLock<LoadedSlabCircuit> = OnceLock::new();

/// Load the canonical Lean-emitted `prefix_spine_d4.slbc` circuit backing `ZkSpineVault` Rail 2.
pub fn pinned_prefix_spine_d4_circuit() -> Result<&'static LoadedSlabCircuit, LayerlessBridgeError> {
    if let Some(c) = PINNED_PREFIX_SPINE_D4.get() {
        return Ok(c);
    }
    let parsed = LoadedSlabCircuit::from_slbc_bytes(PREFIX_SPINE_D4_SLBC_BYTES)
        .map_err(|e| LayerlessBridgeError::SpineOutbox(format!("prefix_spine_d4.slbc decode: {e:?}")))?;
    Ok(PINNED_PREFIX_SPINE_D4.get_or_init(|| parsed))
}

fn draw_os_bytes<const N: usize>() -> Result<[u8; N], LayerlessBridgeError> {
    let mut out = [0u8; N];
    XofRng::from_os()
        .map_err(|e| LayerlessBridgeError::OsEntropyUnavailable(format!("{e}")))?
        .fill(&mut out);
    if out.iter().all(|&b| b == 0) {
        out[0] = 1;
    }
    Ok(out)
}

/// Errors produced by `FaceIdPrfShieldedIdentity`, `GaslessPool5Relayer`, and `LayerlessBridgeSolver`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LayerlessBridgeError {
    OsEntropyUnavailable(String),
    CoReceipt(CoReceiptError),
    Pool5(Pool5Error),
    Flash(CoReceiptFlashError),
    Spine(SpineError),
    Host(HostError),
    RelayerRejected(&'static str),
    CrossAnchorBusMismatch(&'static str),
    SpineOutbox(String),
}

impl From<CoReceiptError> for LayerlessBridgeError {
    fn from(e: CoReceiptError) -> Self {
        Self::CoReceipt(e)
    }
}

impl From<Pool5Error> for LayerlessBridgeError {
    fn from(e: Pool5Error) -> Self {
        Self::Pool5(e)
    }
}

impl From<CoReceiptFlashError> for LayerlessBridgeError {
    fn from(e: CoReceiptFlashError) -> Self {
        Self::Flash(e)
    }
}

impl From<SpineError> for LayerlessBridgeError {
    fn from(e: SpineError) -> Self {
        Self::Spine(e)
    }
}

impl From<HostError> for LayerlessBridgeError {
    fn from(e: HostError) -> Self {
        Self::Host(e)
    }
}

// =================================================================================================
// 1. Unified `DRGLINK/BUS/v1` Cross-Anchor Link (`commit48` ↔ `commit256` ↔ `C_bus` 32B)
// =================================================================================================

/// Shared private `DRGLINK/BUS/v1` witness linking an off-chain `LayerlessSpineHost` `CoReceipt`
/// (`48`-byte `commit48`) to an on-chain Solana `DRGPOOL5` / `PQMMRA02` flash fill (`32`-byte `C_bus`).
///
/// Fields are private so commitments can never be caller-overwritten independently of the private
/// `(schema_id, payload_words, bus_salt)` witness; secret material is zeroized on drop and redacted
/// in `Debug`.
#[derive(Clone, PartialEq, Eq)]
pub struct CrossAnchorBusLink {
    schema_id: u64,
    payload_words: [u64; 4],
    bus_salt: [u64; 4],
    commit48: BinDigest,
    commit256: [u64; 4],
    lifted_commit48: BinDigest,
    pool5_c_bus32: Option<[u8; 32]>,
}

impl std::fmt::Debug for CrossAnchorBusLink {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CrossAnchorBusLink")
            .field("schema_id", &self.schema_id)
            .field("commit48", &self.commit48)
            .field("lifted_commit48", &self.lifted_commit48)
            .field("pool5_c_bus32", &self.pool5_c_bus32)
            .finish_non_exhaustive()
    }
}

impl Drop for CrossAnchorBusLink {
    fn drop(&mut self) {
        self.payload_words.fill(0);
        self.bus_salt.fill(0);
    }
}

impl CrossAnchorBusLink {
    /// Sample a fresh 256-bit `bus_salt` from `/dev/urandom` and bind `payload_words` + optional
    /// `DRGPOOL5` `(sell_mint, buy_mint, sold_amount, min_buy_required)`.
    pub fn from_os(
        schema_id: u64,
        payload_words: [u64; 4],
        pool5_fill_terms: Option<(&[u8; 32], &[u8; 32], u64, u64)>,
    ) -> Result<Self, LayerlessBridgeError> {
        let salt_bytes = draw_os_bytes::<32>()?;
        Self::with_salt_bytes(schema_id, payload_words, salt_bytes, pool5_fill_terms)
    }

    /// Deterministic constructor from explicit non-zero 32-byte `salt_bytes`.
    pub fn with_salt_bytes(
        schema_id: u64,
        payload_words: [u64; 4],
        salt_bytes: [u8; 32],
        pool5_fill_terms: Option<(&[u8; 32], &[u8; 32], u64, u64)>,
    ) -> Result<Self, LayerlessBridgeError> {
        if salt_bytes == [0u8; 32] {
            return Err(LayerlessBridgeError::CrossAnchorBusMismatch(
                "bus_salt must be non-zero",
            ));
        }
        let bus_salt: [u64; 4] = core::array::from_fn(|i| {
            u64::from_le_bytes(salt_bytes[8 * i..8 * (i + 1)].try_into().unwrap())
        });
        let commit48 = crate::drglink_bus_commit48(schema_id, payload_words, bus_salt);
        let commit256 = crate::bus_port_commit_256(schema_id, payload_words, bus_salt);
        let lifted_commit48 = crate::bus_commit256_to_digest48(schema_id, commit256);
        let pool5_c_bus32 = match pool5_fill_terms {
            None => None,
            Some((sell_mint, buy_mint, sold, min_buy)) => {
                let raw80 = coreceipt_fill_bus_words_80b(sell_mint, buy_mint, sold, min_buy);
                Some(
                    bus_port_commitment(SCHEMA_CORECEIPT_FILL_V1, &raw80, &salt_bytes).ok_or(
                        LayerlessBridgeError::CrossAnchorBusMismatch(
                            "failed to compute DRGPOOL5 C_bus",
                        ),
                    )?,
                )
            }
        };
        Ok(Self {
            schema_id,
            payload_words,
            bus_salt,
            commit48,
            commit256,
            lifted_commit48,
            pool5_c_bus32,
        })
    }

    pub fn schema_id(&self) -> u64 {
        self.schema_id
    }

    pub fn commit48(&self) -> &BinDigest {
        &self.commit48
    }

    pub fn commit256(&self) -> &[u64; 4] {
        &self.commit256
    }

    pub fn lifted_commit48(&self) -> &BinDigest {
        &self.lifted_commit48
    }

    pub fn pool5_c_bus32(&self) -> Option<[u8; 32]> {
        self.pool5_c_bus32
    }

    pub fn salt_bytes32(&self) -> [u8; 32] {
        let mut out = [0u8; 32];
        for (i, w) in self.bus_salt.iter().enumerate() {
            out[8 * i..8 * (i + 1)].copy_from_slice(&w.to_le_bytes());
        }
        out
    }

    /// Construct a [`CrossAnchorBusLink`] directly from a [`Pool5CellValuePort`] and its
    /// `DRGLINK/BUS/v1` `bus_salt`, verifying exact 48-byte `commit48` and 256-bit `commit256`
    /// agreement across the `Bushel`/`Cell` ↔ `DRGPOOL5` boundary.
    pub fn from_pool5_cell_port(
        port: &Pool5CellValuePort,
        bus_salt: [u8; 32],
    ) -> Result<Self, LayerlessBridgeError> {
        let link = Self::with_salt_bytes(port.bus_schema, port.payload_words, bus_salt, None)?;
        if link.commit48 != port.bus_commit48
            || link.commit256 != port.bus_commit256
            || link.lifted_commit48 != port.lifted_commit48
        {
            return Err(LayerlessBridgeError::CrossAnchorBusMismatch(
                "CrossAnchorBusLink does not match Pool5CellValuePort DRGLINK/BUS/v1 commitments",
            ));
        }
        Ok(link)
    }

    /// Construct a bridge-ready [`CrossAnchorBusLink`] from a [`Pool5CellValuePort`] PLUS its
    /// matching verified `DRGPOOL5` fill terms `(sell_mint, buy_mint, sold_amount, min_buy_required)`
    /// (`F-3`: populates `pool5_c_bus32` so `Pool5CellValuePort` can enter `bridge_cross_anchor_fill`!).
    pub fn from_pool5_cell_port_with_fill(
        port: &Pool5CellValuePort,
        bus_salt: [u8; 32],
        sell_mint: &[u8; 32],
        buy_mint: &[u8; 32],
        sold_amount: u64,
        min_buy_required: u64,
    ) -> Result<Self, LayerlessBridgeError> {
        let link = Self::with_salt_bytes(
            port.bus_schema,
            port.payload_words,
            bus_salt,
            Some((sell_mint, buy_mint, sold_amount, min_buy_required)),
        )?;
        if link.commit48 != port.bus_commit48
            || link.commit256 != port.bus_commit256
            || link.lifted_commit48 != port.lifted_commit48
        {
            return Err(LayerlessBridgeError::CrossAnchorBusMismatch(
                "CrossAnchorBusLink does not match Pool5CellValuePort DRGLINK/BUS/v1 commitments",
            ));
        }
        Ok(link)
    }

    /// Re-derive all four commitments from `(schema_id, payload_words, bus_salt)` and check exact
    /// agreement with `expected_pool5_terms`.
    pub fn verify_integrity(
        &self,
        expected_pool5_terms: Option<(&[u8; 32], &[u8; 32], u64, u64)>,
    ) -> Result<(), LayerlessBridgeError> {
        let salt_bytes = self.salt_bytes32();
        let rederived = Self::with_salt_bytes(
            self.schema_id,
            self.payload_words,
            salt_bytes,
            expected_pool5_terms,
        )?;
        if rederived != *self {
            return Err(LayerlessBridgeError::CrossAnchorBusMismatch(
                "CrossAnchorBusLink commitments do not match re-derived witness",
            ));
        }
        Ok(())
    }
}

// =================================================================================================
// 2. `FaceID-PRF` Shielded Identity & Gasless `DRGPOOL5` Relayer (In-Circuit `relayer_fee`)
// =================================================================================================

/// Ephemeral per-intent secrets derived from a user's `FaceID-PRF` root mixed with OS CSPRNG
/// entropy so multiple `CoReceipt`s from the same user are cryptographically unlinkable.
#[derive(Clone, PartialEq, Eq)]
pub struct UnlinkableIntentSecrets {
    pub ephemeral_principal: PrincipalId,
    pub fill_secret: [u8; 32],
    pub r_port: PortSalt256,
    pub r_bus: [u8; 32],
    pub order_nonce: [u8; 32],
}

impl std::fmt::Debug for UnlinkableIntentSecrets {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("UnlinkableIntentSecrets")
            .field("ephemeral_principal", &self.ephemeral_principal)
            .finish_non_exhaustive()
    }
}

impl Drop for UnlinkableIntentSecrets {
    fn drop(&mut self) {
        self.fill_secret.fill(0);
        self.r_port.fill(0);
        self.r_bus.fill(0);
    }
}

/// Local `WebAuthn prf` (`FaceID-PRF`) shielded custody handle.
///
/// Derives `sk_spend`, `pk_prf`, and two-branch `owner_root` bit-identically to
/// `panzk_passkey::prf_custody` and `dreggference_wire::pool5`, never exposing `sk_spend` outside
/// local witness synthesis.
pub struct FaceIdPrfShieldedIdentity {
    sk_spend: [u8; 32],
    pk_prf: [u8; 32],
    guardian_policy_root: [u8; 32],
    owner_root: [u8; 32],
}

impl Drop for FaceIdPrfShieldedIdentity {
    fn drop(&mut self) {
        self.sk_spend.fill(0);
    }
}

impl FaceIdPrfShieldedIdentity {
    /// Derive shielded custody keys from a 32-byte `WebAuthn prf` hardware secret `s_prf` and
    /// `(t, N)` vendor-diverse `guardian_policy_root`.
    pub fn from_webauthn_prf(s_prf: [u8; 32], guardian_policy_root: [u8; 32]) -> Self {
        let mut pre = [0u8; 17 + 32];
        pre[..17].copy_from_slice(FACEID_SPEND_KEY_TAG);
        pre[17..].copy_from_slice(&s_prf);
        let mut sk_spend = [0u8; 32];
        turboshake256(&pre, 0x1F, &mut sk_spend);
        pre.fill(0);
        let pk_prf = pool5_pk_prf(&sk_spend);
        let owner_root = pool5_owner_root(&pk_prf, &guardian_policy_root);
        Self {
            sk_spend,
            pk_prf,
            guardian_policy_root,
            owner_root,
        }
    }

    pub fn pk_prf(&self) -> [u8; 32] {
        self.pk_prf
    }

    pub fn guardian_policy_root(&self) -> [u8; 32] {
        self.guardian_policy_root
    }

    pub fn owner_root(&self) -> [u8; 32] {
        self.owner_root
    }

    /// Derive fresh unlinkable per-intent parameters mixing `self.sk_spend`, `intent_seq`, and
    /// `/dev/urandom` CSPRNG entropy.
    pub fn derive_unlinkable_intent(
        &self,
        intent_seq: u64,
    ) -> Result<UnlinkableIntentSecrets, LayerlessBridgeError> {
        let os_rand = draw_os_bytes::<32>()?;
        let seq_le = intent_seq.to_le_bytes();
        let mut rng = XofRng::bound(
            os_rand,
            FACEID_INTENT_TAG,
            &[&self.sk_spend, &seq_le],
            &[],
        );
        let mut p_bytes = [0u8; 8];
        rng.fill(&mut p_bytes);
        let ephemeral_principal = (u64::from_le_bytes(p_bytes) | 1) & 0x7FFF_FFFF_FFFF_FFFF;
        let mut fill_secret = [0u8; 32];
        let mut r_port = [0u8; 32];
        let mut r_bus = [0u8; 32];
        let mut order_nonce = [0u8; 32];
        rng.fill(&mut fill_secret);
        rng.fill(&mut r_port);
        rng.fill(&mut r_bus);
        rng.fill(&mut order_nonce);
        if r_port == [0u8; 32] {
            r_port[0] = 1;
        }
        if r_bus == [0u8; 32] {
            r_bus[0] = 1;
        }
        Ok(UnlinkableIntentSecrets {
            ephemeral_principal,
            fill_secret,
            r_port,
            r_bus,
            order_nonce,
        })
    }

    /// Prepare a gasless `DRGPOOL5` `2-in / 3-out` withdrawal order (`SPEND_POOL5_PRIVATE`, opcode `98`):
    /// - `cm_out[0]`: user's shielded change note (`note_in.amount - recipient_payout - relayer_fee`),
    /// - `cm_out[1]`: relayer's deterministic in-circuit `relayer_fee` shielded note (`relayer_owner_root`),
    /// - `pub_out`: `recipient_payout` cryptographically bound via `pool5_spend_binding` to
    ///   `(program_id, pool_id, recipient, recipient_tok, decimals, memo_hash)`.
    ///
    /// Returns `(order_for_relayer, circuit_witness_trace, user_change_note)` — ZERO `sk_spend` bytes
    /// leave `self` in `GaslessWithdrawalOrder`!
    #[allow(clippy::too_many_arguments)]
    pub fn prepare_gasless_withdrawal(
        &self,
        tree: &SparsePool5Tree,
        program_id: &[u8; 32],
        pool_id: &[u8; 32],
        pool_scope: &[u8; 32],
        note_in: DrgPool5Note,
        leaf_idx: u32,
        recipient: [u8; 32],
        recipient_tok: [u8; 32],
        decimals: u8,
        recipient_payout: u64,
        relayer_owner_root: [u8; 32],
        relayer_fee: u64,
        memo_hash: [u8; 32],
    ) -> Result<(GaslessWithdrawalOrder, Vec<u64>, DrgPool5Note), LayerlessBridgeError> {
        if recipient_payout == 0 {
            return Err(LayerlessBridgeError::RelayerRejected(
                "gasless withdrawal requires positive recipient_payout",
            ));
        }
        let total_deducted = recipient_payout
            .checked_add(relayer_fee)
            .ok_or(Pool5Error::Overflow)?;
        let change_amt = note_in
            .amount
            .checked_sub(total_deducted)
            .ok_or(Pool5Error::ConservationViolation)?;
        let (path0, pool_root) = tree
            .opening(leaf_idx)
            .ok_or(Pool5Error::LeafIndexOutOfRange)?;

        let change_salt = draw_os_bytes::<24>()?;
        let fee_salt = draw_os_bytes::<24>()?;
        let dummy_out_salt = draw_os_bytes::<24>()?;
        let dummy_in_salt = draw_os_bytes::<24>()?;

        let user_change_note =
            DrgPool5Note::standard(note_in.asset_id, change_amt, self.owner_root, change_salt);
        let relayer_fee_note = DrgPool5Note::standard(
            note_in.asset_id,
            relayer_fee,
            relayer_owner_root,
            fee_salt,
        );
        let zero_out_note =
            DrgPool5Note::standard(note_in.asset_id, 0, self.owner_root, dummy_out_salt);

        // Second input is a dummy input (`is_dummy = true`) with distinct salt so `nf0 != nf1`.
        let (dummy_path, _) = tree.opening(0).ok_or(Pool5Error::LeafIndexOutOfRange)?;
        let dummy_in_note =
            DrgPool5Note::standard(note_in.asset_id, 0, self.owner_root, dummy_in_salt);

        let binding = pool5_spend_binding(
            program_id,
            pool_id,
            &recipient,
            &recipient_tok,
            decimals,
            &memo_hash,
        );
        let wit = Pool5SpendWitness {
            depth: tree.depth(),
            pool_root,
            pool_scope: *pool_scope,
            tx_asset_id: note_in.asset_id,
            in_notes: [
                Pool5InputWitness {
                    note: note_in,
                    is_dummy: false,
                    leaf_idx: u64::from(leaf_idx),
                    sk_spend: self.sk_spend,
                    guardian_policy_root: self.guardian_policy_root,
                    path: path0,
                },
                Pool5InputWitness {
                    note: dummy_in_note,
                    is_dummy: true,
                    leaf_idx: 0,
                    sk_spend: self.sk_spend,
                    guardian_policy_root: self.guardian_policy_root,
                    path: dummy_path,
                },
            ],
            out_notes: [user_change_note, relayer_fee_note, zero_out_note],
            pub_out: recipient_payout,
            reveal_pub_asset_when_zero: false,
            binding,
        };
        let (stmt, trace) = wit.build_statement_and_trace()?;
        let args = SpendPool5PrivateArgs {
            pool_root: stmt.pool_root,
            nf0: stmt.nf0,
            nf1: stmt.nf1,
            cm_out: stmt.cm_out,
            pub_asset: stmt.pub_asset,
            pub_out: stmt.pub_out,
            memo_hash,
            decimals,
        };
        let order = GaslessWithdrawalOrder {
            args,
            public_statement: stmt,
            statements_root: stmt.statements_root(),
            recipient,
            recipient_tok,
            relayer_fee_note,
        };
        Ok((order, trace, user_change_note))
    }
}

/// Public gasless withdrawal bundle submitted to an untrusted [`GaslessPool5Relayer`].
/// Contains ZERO private spend keys or user identity links.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GaslessWithdrawalOrder {
    pub args: SpendPool5PrivateArgs,
    pub public_statement: Pool5SpendPublic,
    pub statements_root: [u8; 32],
    pub recipient: [u8; 32],
    pub recipient_tok: [u8; 32],
    pub relayer_fee_note: DrgPool5Note,
}

/// Verified relayer acceptance receipt confirming fee solvency and recipient lock.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AcceptedGaslessRelay {
    pub statements_root: [u8; 32],
    pub recipient: [u8; 32],
    pub recipient_payout: u64,
    pub earned_relayer_fee: u64,
    pub relayer_fee_cm: [u8; 32],
}

/// Untrusted gasless relayer that pays Solana host transaction fees in exchange for an in-circuit
/// `relayer_fee` shielded note (`cm_out[1]`) without ever learning `sk_spend` or being able to
/// redirect `recipient` / `recipient_tok`.
pub struct GaslessPool5Relayer {
    pub relayer_fee_payer: [u8; 32],
    pub relayer_owner_root: [u8; 32],
    min_fee_by_asset: BTreeMap<[u8; 32], u64>,
    seen_nullifiers: HashSet<[u8; 32]>,
    earned_notes: Vec<DrgPool5Note>,
}

impl GaslessPool5Relayer {
    pub fn new(relayer_fee_payer: [u8; 32], relayer_owner_root: [u8; 32]) -> Self {
        Self {
            relayer_fee_payer,
            relayer_owner_root,
            min_fee_by_asset: BTreeMap::new(),
            seen_nullifiers: HashSet::new(),
            earned_notes: Vec::new(),
        }
    }

    pub fn set_min_fee(&mut self, asset_id: [u8; 32], min_fee: u64) {
        self.min_fee_by_asset.insert(asset_id, min_fee);
    }

    pub fn earned_notes(&self) -> &[DrgPool5Note] {
        &self.earned_notes
    }

    /// Verify a user's [`GaslessWithdrawalOrder`] locally before paying host gas to stage & submit.
    pub fn validate_and_accept_withdrawal(
        &mut self,
        program_id: &[u8; 32],
        pool_id: &[u8; 32],
        pool_scope: &[u8; 32],
        known_roots: &[[u8; 32]],
        order: &GaslessWithdrawalOrder,
    ) -> Result<AcceptedGaslessRelay, LayerlessBridgeError> {
        if !known_roots.contains(&order.args.pool_root) {
            return Err(Pool5Error::UnknownRoot.into());
        }
        if order.args.nf0 == [0u8; 32] || order.args.nf1 == [0u8; 32] {
            return Err(Pool5Error::ZeroNullifier.into());
        }
        if order.args.nf0 == order.args.nf1 {
            return Err(Pool5Error::DuplicateNullifier.into());
        }
        if self.seen_nullifiers.contains(&order.args.nf0)
            || self.seen_nullifiers.contains(&order.args.nf1)
        {
            return Err(Pool5Error::NullifierAlreadySpent.into());
        }
        if !order.relayer_fee_note.is_standard()
            || order.relayer_fee_note.owner_root != self.relayer_owner_root
            || order.relayer_fee_note.asset_id != order.args.pub_asset
        {
            return Err(LayerlessBridgeError::RelayerRejected(
                "relayer_fee_note owner_root or asset_id mismatch",
            ));
        }
        let min_fee = self
            .min_fee_by_asset
            .get(&order.args.pub_asset)
            .copied()
            .unwrap_or(0);
        if order.relayer_fee_note.amount < min_fee {
            return Err(LayerlessBridgeError::RelayerRejected(
                "relayer_fee_note below minimum quoted relayer fee",
            ));
        }
        let fee_cm = order.relayer_fee_note.commitment();
        if fee_cm != order.args.cm_out[1] {
            return Err(LayerlessBridgeError::RelayerRejected(
                "relayer_fee_note commitment does not match cm_out[1]",
            ));
        }
        let expected_binding = pool5_spend_binding(
            program_id,
            pool_id,
            &order.recipient,
            &order.recipient_tok,
            order.args.decimals,
            &order.args.memo_hash,
        );
        let reconstructed = order.args.to_public(*pool_scope, expected_binding);
        if reconstructed != order.public_statement
            || reconstructed.statements_root() != order.statements_root
        {
            return Err(LayerlessBridgeError::RelayerRejected(
                "on-chain recipient binding statements_root mismatch",
            ));
        }
        self.seen_nullifiers.insert(order.args.nf0);
        self.seen_nullifiers.insert(order.args.nf1);
        self.earned_notes.push(order.relayer_fee_note);
        Ok(AcceptedGaslessRelay {
            statements_root: order.statements_root,
            recipient: order.recipient,
            recipient_payout: order.args.pub_out,
            earned_relayer_fee: order.relayer_fee_note.amount,
            relayer_fee_cm: fee_cm,
        })
    }

    /// Recompute the on-chain `statements_root` if a malicious relayer attempts to substitute
    /// `hijacked_recipient` or `hijacked_recipient_tok` when submitting `SPEND_POOL5_PRIVATE`.
    pub fn onchain_statements_root_for_recipient(
        program_id: &[u8; 32],
        pool_id: &[u8; 32],
        pool_scope: &[u8; 32],
        order: &GaslessWithdrawalOrder,
        candidate_recipient: &[u8; 32],
        candidate_recipient_tok: &[u8; 32],
    ) -> [u8; 32] {
        let binding = pool5_spend_binding(
            program_id,
            pool_id,
            candidate_recipient,
            candidate_recipient_tok,
            order.args.decimals,
            &order.args.memo_hash,
        );
        order.args.to_public(*pool_scope, binding).statements_root()
    }
}

// =================================================================================================
// 3. Sovereign `LayerlessBridgeSolver` (`LayerlessSpineHost` CoW Batch + `ZkSpineVault` / `DRGPOOL5`)
// =================================================================================================

/// Verified `ZkSpineVault` prefix-spine (`prefix_spine_d4.slbc`) outbox payout proof & claim wire body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkSpineOutboxSettlement {
    pub claim: SpineOutboxClaim,
    pub outbox_root32: [u8; 32],
    pub claim_ix_body: [u8; 72 + SPINE_CLAIM_EXTRA_BYTES],
    pub statements_root: [u8; 32],
    pub zk_slab_proof: SlabCircuitProof,
}

impl ZkSpineOutboxSettlement {
    /// Verify the hiding `ZkSlab` `prefix_spine_d4.slbc` outbox payout proof independently.
    pub fn verify(
        &self,
        program_id: &[u8; 32],
        profile: BinZkProfile,
        mode: ZkPcsMode,
    ) -> Result<(), LayerlessBridgeError> {
        if outbox_root32(&self.claim.outbox_root) != self.outbox_root32 {
            return Err(LayerlessBridgeError::SpineOutbox(
                "outbox_root32 does not match claim.outbox_root".into(),
            ));
        }
        if self.claim.statements_root(program_id) != self.statements_root {
            return Err(LayerlessBridgeError::SpineOutbox(
                "statements_root does not match SpineOutboxClaim".into(),
            ));
        }
        // `M-11`: re-encode and verify canonical `claim_ix_body` equality before proof verification!
        let expected_body = encode_spine_claim_body(&self.claim);
        if self.claim_ix_body != expected_body {
            return Err(LayerlessBridgeError::SpineOutbox(
                "claim_ix_body does not canonically encode claim".into(),
            ));
        }
        let circuit = pinned_prefix_spine_d4_circuit()?;
        let pub_io = self.claim.public_words(program_id);
        let ctx = [PROTOCOL_SPINE_OUTBOX_ZK, &self.claim_ix_body[..]].concat();
        verify_slab_circuit(circuit, &pub_io, &ctx, profile, mode, &self.zk_slab_proof)
            .map_err(|e| LayerlessBridgeError::SpineOutbox(format!("verify_slab_circuit: {e:?}")))
    }
}

/// Atomic cross-anchor liquidity settlement welding an off-chain `LayerlessSpineHost` `CoReceipt`
/// turn to a Solana `DRGPOOL5` rolling flash-fill (`opcodes 99..=100`) and an optional
/// `ZkSpineVault` prefix-spine outbox payout (`opcode 88`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CrossAnchorFillSettlement<P = ()> {
    pub spine_turn: TurnEnvelope<P>,
    pub traded_asset: BushelId,
    pub traded_amount: u64,
    pub bus_link: CrossAnchorBusLink,
    pub pool5_step: PartialFillCoReceipt,
    pub pool5_fill_public: CoReceiptFillPublic,
    pub pool5_fill_trace: Vec<u64>,
    pub flash_begin_args: FlashBeginCoReceiptFillArgs,
    pub flash_settle_args: FlashSettleCoReceiptFillArgs,
    pub spine_outbox: Option<ZkSpineOutboxSettlement>,
}

/// Solver & CoW Matcher bridging off-chain `LayerlessSpineHost` / `BushelHost` turns and on-chain
/// `ZkSpineVault` / `DRGPOOL5` liquidity anchors.
pub struct LayerlessBridgeSolver {
    pub solver_solana_pubkey: [u8; 32],
    pub native_spine_asset: BushelId,
}

impl LayerlessBridgeSolver {
    pub fn new(solver_solana_pubkey: [u8; 32], native_spine_asset: BushelId) -> Self {
        Self {
            solver_solana_pubkey,
            native_spine_asset,
        }
    }

    /// Match and clear a sealed uniform-price Dark FBA CoW batch (`DarkFbaSettlement`) natively
    /// off-chain, committing the verified `BatchCoReceipt` onto `bushel_host` and returning the
    /// `Large` [`TurnEnvelope`] ready for `LayerlessSpineHost::apply_checkpoint_block`.
    pub fn match_cow_dark_fba_on_host<A: CallAuthenticator, F: FloorChecker>(
        &self,
        bushel_host: &mut BushelHost<A, F>,
        edges: Vec<BatchEdge>,
        settlement: DarkFbaSettlement,
        anchor_tct_root: Digest50,
        era_idx: u8,
        burned_fee: u64,
    ) -> Result<TurnEnvelope<A::Folded>, LayerlessBridgeError> {
        let seed = draw_os_bytes::<32>()?;
        let turn: TurnEnvelope<A::Folded> = assemble_dark_fba_batch_co_receipts_with(
            edges,
            settlement,
            pinned_leg_circuit,
            anchor_tct_root,
            era_idx,
            self.native_spine_asset,
            burned_fee,
            seed,
        )?;
        let TurnProof::BatchCoReceipt(batch) = &turn.proof else {
            return Err(LayerlessBridgeError::CrossAnchorBusMismatch(
                "expected TurnProof::BatchCoReceipt",
            ));
        };
        let sub = bushel_host.accept_batch_co_receipt_with_anchor(
            batch,
            &anchor_tct_root,
            era_idx,
            self.native_spine_asset,
            burned_fee,
        )?;
        if sub.accepted().is_none() {
            return Err(LayerlessBridgeError::CrossAnchorBusMismatch(
                "BushelHost refused DarkFba BatchCoReceipt",
            ));
        }
        Ok(turn)
    }

    /// Match a `k`-party P2P CoW ring paying the matcher via [`MatcherFeeClaim`] and commit to `bushel_host`.
    pub fn match_cow_ring_with_matcher_fee<A: CallAuthenticator, F: FloorChecker>(
        &self,
        bushel_host: &mut BushelHost<A, F>,
        edges: Vec<BatchEdge>,
        clearing: Vec<u64>,
        matcher_fee: MatcherFeeClaim,
        anchor_tct_root: Digest50,
        era_idx: u8,
        burned_fee: u64,
    ) -> Result<TurnEnvelope<A::Folded>, LayerlessBridgeError> {
        let seed = draw_os_bytes::<32>()?;
        let turn: TurnEnvelope<A::Folded> = assemble_batch_co_receipts_with_matcher_fee(
            edges,
            clearing,
            matcher_fee,
            pinned_leg_circuit,
            anchor_tct_root,
            era_idx,
            self.native_spine_asset,
            burned_fee,
            seed,
        )?;
        let TurnProof::BatchCoReceipt(batch) = &turn.proof else {
            return Err(LayerlessBridgeError::CrossAnchorBusMismatch(
                "expected TurnProof::BatchCoReceipt",
            ));
        };
        let sub = bushel_host.accept_batch_co_receipt_with_anchor(
            batch,
            &anchor_tct_root,
            era_idx,
            self.native_spine_asset,
            burned_fee,
        )?;
        if sub.accepted().is_none() {
            return Err(LayerlessBridgeError::CrossAnchorBusMismatch(
                "BushelHost refused matcher-fee BatchCoReceipt",
            ));
        }
        Ok(turn)
    }

    /// Prove a `ZkSpineVault` prefix-spine (`prefix_spine_d4.slbc`) outbox payout claim
    /// failure-atomically (`outbox_tree` is mutated only after proving and self-verification succeed).
    #[allow(clippy::too_many_arguments)]
    pub fn prove_zk_spine_outbox_payout(
        &self,
        outbox_tree: &mut SpineOutboxTree,
        program_id: &[u8; 32],
        vault_pda: [u8; 32],
        recipient: [u8; 32],
        amount_lamports: u64,
        payout_nonce: [u8; 32],
        profile: BinZkProfile,
        mode: ZkPcsMode,
    ) -> Result<ZkSpineOutboxSettlement, LayerlessBridgeError> {
        let mut staged = outbox_tree.clone();
        let leaf = payout_leaf(&vault_pda, &recipient, amount_lamports, &payout_nonce);
        let slot = staged.push(leaf).ok_or_else(|| {
            LayerlessBridgeError::SpineOutbox("SpineOutboxTree is full".into())
        })?;
        let outbox_root = staged.root();
        let siblings = staged.siblings(slot).ok_or_else(|| {
            LayerlessBridgeError::SpineOutbox("missing SpineOutboxTree siblings".into())
        })?;
        let claim = SpineOutboxClaim {
            vault: vault_pda,
            outbox_root,
            recipient,
            amount_lamports,
            payout_nonce,
        };
        let salt = claim.salt(program_id);
        let trace = spine_outbox_witness(&leaf, slot, &siblings, &salt);
        let pub_words = claim.public_words(program_id);
        if witness_public_words(&trace) != Some(pub_words) {
            return Err(LayerlessBridgeError::SpineOutbox(
                "spine_outbox_witness public words mismatch".into(),
            ));
        }
        let circuit = pinned_prefix_spine_d4_circuit()?;
        let claim_ix_body = encode_spine_claim_body(&claim);
        let ctx = [PROTOCOL_SPINE_OUTBOX_ZK, &claim_ix_body[..]].concat();
        let seed = draw_os_bytes::<32>()?;
        let mut rng = XofRng::from_seed(seed);
        let zk_slab_proof = prove_slab_circuit(circuit, &pub_words, &trace, &ctx, profile, mode, &mut rng)
            .map_err(|e| LayerlessBridgeError::SpineOutbox(format!("prove_slab_circuit: {e:?}")))?;
        let settlement = ZkSpineOutboxSettlement {
            claim,
            outbox_root32: outbox_root32(&outbox_root),
            claim_ix_body,
            statements_root: claim.statements_root(program_id),
            zk_slab_proof,
        };
        settlement.verify(program_id, profile, mode)?;
        *outbox_tree = staged;
        Ok(settlement)
    }

    /// Weld an off-chain `LayerlessSpineHost` `CoReceipt` + `CounterpartyFill` (gated by an
    /// expressive `SemDsl` / `DRGLINK/BUS/v1` `commit48` predicate) to a Solana `DRGPOOL5`
    /// rolling flash-fill (`FLASH_BEGIN_CORECEIPT_FILL` + `FLASH_SETTLE_CORECEIPT_FILL`) and an
    /// optional `ZkSpineVault` outbox payout.
    ///
    /// Failure-atomic: validates `bus_link` integrity, `DRGPOOL5` fill constraints, `ZkSpineVault`
    /// outbox proof, and `AssembledCoReceipt` assembly BEFORE committing to `bushel_host`.
    #[allow(clippy::too_many_arguments)]
    pub fn bridge_cross_anchor_fill<A: CallAuthenticator, F: FloorChecker>(
        &self,
        bushel_host: &mut BushelHost<A, F>,
        co_receipt: CoReceipt,
        fill: CounterpartyFill,
        anchor_tct_root: Digest50,
        era_idx: u8,
        burned_fee: u64,
        native_fee_input: u64,
        bus_link: CrossAnchorBusLink,
        pool_tree: &SparsePool5Tree,
        program_id: &[u8; 32],
        pool_id: &[u8; 32],
        pool_scope: &[u8; 32],
        order_note: DrgPool5Note,
        order_leaf_idx: u32,
        terms: ShieldedCoReceiptTerms,
        fill_secret: [u8; 32],
        sold_amount: u64,
        buy_delivered: u64,
        sell_decimals: u8,
        buy_decimals: u8,
        now_slot: u64,
        spine_outbox: Option<ZkSpineOutboxSettlement>,
    ) -> Result<CrossAnchorFillSettlement<A::Folded>, LayerlessBridgeError> {
        let [d] = co_receipt.delta_a.as_slice() else {
            return Err(CoReceiptError::UnbalancedDeltas.into());
        };
        if (d.delta as i64) >= 0 || d.delta == (i64::MIN as u64) {
            return Err(CoReceiptError::NonNegatableDelta.into());
        }
        let traded_asset = d.asset;
        let traded_amount = 0u64.wrapping_sub(d.delta);
        // `H-9`: establish economic equality between off-chain co-receipt `traded_amount` and
        // Solana `DRGPOOL5` `sold_amount`, and require mandatory `SemBusPredicateDischarge`!
        if traded_amount != sold_amount {
            return Err(LayerlessBridgeError::CrossAnchorBusMismatch(
                "off-chain CoReceipt traded_amount does not equal DRGPOOL5 sold_amount",
            ));
        }
        let dis = fill.sem_bus_discharge.as_ref().ok_or(
            LayerlessBridgeError::CrossAnchorBusMismatch(
                "cross-anchor fill requires mandatory SemBusPredicateDischarge",
            ),
        )?;
        if &dis.commit48 != bus_link.commit48() && &dis.commit48 != bus_link.lifted_commit48() {
            return Err(LayerlessBridgeError::CrossAnchorBusMismatch(
                "CounterpartyFill SemBus commit48 does not match CrossAnchorBusLink",
            ));
        }
        let c_bus32 = bus_link.pool5_c_bus32().ok_or(
            LayerlessBridgeError::CrossAnchorBusMismatch(
                "CrossAnchorBusLink missing DRGPOOL5 C_bus commitment",
            ),
        )?;

        // 1. Evaluate & re-derive `DRGPOOL5` rolling flash-fill (`opcodes 99..=100`) and verify `bus_link`:
        let (path, pool_root) = pool_tree
            .opening(order_leaf_idx)
            .ok_or(Pool5Error::LeafIndexOutOfRange)?;
        let nf = dreggference_wire::pool5::pool5_nullifier(
            &dreggference_wire::coreceipt_flash::coreceipt_fill_key(&terms.app_tag(), &fill_secret),
            &order_note.commitment(),
            u64::from(order_leaf_idx),
            pool_scope,
        );
        let pool5_step = PartialFillCoReceipt::evaluate_step(
            &terms,
            &fill_secret,
            order_note.amount,
            sold_amount,
            buy_delivered,
            now_slot,
            &nf,
        )?;
        bus_link.verify_integrity(Some((
            &terms.sell_mint,
            &terms.buy_mint,
            sold_amount,
            pool5_step.min_buy_required,
        )))?;

        let buy_proceeds_cm = pool5_step.buy_proceeds_note.commitment();
        let remainder_cm = pool5_step
            .remainder_note
            .map_or([0u8; 32], |n| n.commitment());
        let fill_binding = coreceipt_fill_binding(
            program_id,
            pool_id,
            pool_scope,
            &terms.app_tag(),
            order_note.amount,
            sold_amount,
            &remainder_cm,
            &buy_proceeds_cm,
            &c_bus32,
            &self.solver_solana_pubkey,
        );
        let fill_wit = CoReceiptFillWitness {
            depth: pool_tree.depth(),
            pool_root,
            pool_scope: *pool_scope,
            action_mode: CORECEIPT_ACTION_FILL,
            note_in: order_note,
            leaf_idx: u64::from(order_leaf_idx),
            maker_owner_root: terms.owner_root,
            sk_spend: [0u8; 32],
            guardian_policy_root: [0u8; 32],
            fill_secret,
            path,
            out_amount: sold_amount,
            refund_salt: [0u8; 24],
            buy_mint: terms.buy_mint,
            min_buy_required: pool5_step.min_buy_required,
            buy_delivered,
            receive_precommit: terms.receive_precommit,
            bus_link: Some(CoReceiptBusLinkWitness {
                schema_id: SCHEMA_CORECEIPT_FILL_V1,
                bus_salt: bus_link.salt_bytes32(),
            }),
            binding: fill_binding,
        };
        let (pool5_fill_public, pool5_fill_trace) = fill_wit.build_statement_and_trace()?;
        if pool5_fill_public.bus_port_commit != c_bus32 {
            return Err(LayerlessBridgeError::CrossAnchorBusMismatch(
                "CoReceiptFillPublic.bus_port_commit != CrossAnchorBusLink.pool5_c_bus32",
            ));
        }
        let expected_stmts_root = coreceipt_fill_statements_root(
            program_id,
            pool_id,
            pool_scope,
            &pool_root,
            &nf,
            &terms.app_tag(),
            &terms.sell_mint,
            order_note.amount,
            sold_amount,
            &remainder_cm,
            SCHEMA_CORECEIPT_FILL_V1,
            &terms.buy_mint,
            pool5_step.min_buy_required,
            buy_delivered,
            &terms.receive_precommit,
            &buy_proceeds_cm,
            &c_bus32,
            &self.solver_solana_pubkey,
        );
        if pool5_fill_public.statements_root() != expected_stmts_root {
            return Err(LayerlessBridgeError::CrossAnchorBusMismatch(
                "on-chain coreceipt_fill_statements_root mismatch",
            ));
        }

        // 2. Verify optional `ZkSpineVault` outbox payout settlement BEFORE mutating `bushel_host`:
        let profile = co_receipt.profile;
        let mode = co_receipt.mode;
        if let Some(outbox) = &spine_outbox {
            outbox.verify(program_id, profile, mode)?;
        }

        // 3. Assemble off-chain `CoReceipt` turn and commit onto `bushel_host` LAST (failure-atomic!):
        let seed_cons = draw_os_bytes::<32>()?;
        let spine_turn: TurnEnvelope<A::Folded> = assemble_co_receipt_turn(
            co_receipt,
            fill,
            anchor_tct_root,
            era_idx,
            self.native_spine_asset,
            burned_fee,
            native_fee_input,
            seed_cons,
        )?;
        let TurnProof::CoReceipt(assembled) = &spine_turn.proof else {
            return Err(LayerlessBridgeError::CrossAnchorBusMismatch(
                "expected TurnProof::CoReceipt",
            ));
        };
        let sub = bushel_host.accept_co_receipt_with_anchor(
            assembled,
            &anchor_tct_root,
            era_idx,
            self.native_spine_asset,
            burned_fee,
        )?;
        if sub.accepted().is_none() {
            return Err(LayerlessBridgeError::CrossAnchorBusMismatch(
                "BushelHost refused cross-anchor AssembledCoReceipt",
            ));
        }

        let flash_begin_args = FlashBeginCoReceiptFillArgs {
            pool_root,
            nullifier: nf,
            terms,
            rem_sell_before: order_note.amount,
            sold_amount,
            buy_delivered,
            buy_proceeds_cm,
            remainder_cm,
            bus_port_commit: c_bus32,
            sell_decimals,
            mmr_link: None,
        };
        let flash_settle_args = FlashSettleCoReceiptFillArgs {
            buy_delivered,
            buy_decimals,
        };
        Ok(CrossAnchorFillSettlement {
            spine_turn,
            traded_asset,
            traded_amount,
            bus_link,
            pool5_step,
            pool5_fill_public,
            pool5_fill_trace,
            flash_begin_args,
            flash_settle_args,
            spine_outbox,
        })
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use dreggference_wire::pool5::pool5_scope;
    use dsig_dark_coord::dark_fba::{self, Custodian, Order, Outcome};
    use dsig_slab::blinded_port::sample_port_salt;
    use panzk_zktls::pqtlsn_bridge::{
        JortsEv80SigningKey, PqSeatPin, PqSeatScheme, PqTlsnCommittee, PqTlsnSeatEndorsement,
        PqTlsnWireRelease, PqTlsnWireStatement,
    };

    use super::*;
    use crate::bushel_host::{
        digest50, table_digest, AnchorView, MacKeyring, MetaState, OrderingDomain,
    };
    use crate::co_receipt::{
        create_co_receipt, create_co_receipt_with_sem_bus, fill_co_receipt,
        fill_co_receipt_with_sem_bus, pqtlsn_statement_commit48, verify_co_receipt_pair,
        AssembledCoReceipt, HolePredicate, SemBusDischargePayload, SemBusPredicateDischarge,
        SemBusPredicateKind, SemBusPredicatePin,
    };
    use crate::dark_batch::{
        dark_clearing_vector, DarkAuction, DarkFillOpening, DarkSettlementTerms,
    };
    use crate::defeasible_intent::{
        bit_of, policy_program, prove_defeasible_policy, wf_bits, PolicyFactInput,
        PolicyWindowInput, ATOM_KYC_TIER2, ATOM_MERKLE_ANCHOR_OK, ATOM_QUOTE_FRESH,
        DEFEASIBLE_POLICY_SEMBOOK, SCHEMA_DEFEASIBLE_POLICY_V1,
    };
    use crate::residual_membrane::{
        canonical_dark_fba_clearing_spec, canonical_vault_caveat_spec, capture_membrane,
        capture_semdsl_membrane, prove_semdsl_membrane_fill_with_mode,
    };
    use crate::zklean::{ZkLeanTables, DEFAULT_WIT};
    use crate::zolean::{
        BusPortDir, ZoleanBusWitness, ZoleanCert, ZoleanDomain, ZoleanWitness,
        ZOLEAN_PROP_BUS_SCHEMA,
    };

    #[derive(Clone, Copy)]
    struct AcceptFloor;
    impl FloorChecker for AcceptFloor {
        fn check(&self, _vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
            cert == floor
        }
    }

    fn make_host(profile: BinZkProfile) -> BushelHost<MacKeyring, AcceptFloor> {
        let meta = MetaState {
            vk: table_digest(&[]),
            floor_spec: [0u8; 50],
            controller: 101,
            default_domain: Some(OrderingDomain::LocalPeer),
            min_conservation_grade: crate::bushel_host::CertGrade::ImmediateZk,
            transfer_hook: None,
            method_table: Vec::new(),
            layout: [1u8; 50],
            layout_epoch: 0,
            ratchet_min_drop: None,
            current_measure: 0,
        };
        BushelHost::new(
            MacKeyring::new(),
            AcceptFloor,
            meta,
            AnchorView {
                root_era: 1,
                now_era: 1,
            },
        )
        .with_zk_profile(profile)
    }

    #[test]
    fn expressive_semdsl_defeasible_zolean_and_pqtlsn_membranes_gate_co_receipts() {
        let profile = BinZkProfile::Everyday80;
        let mode = ZkPcsMode::Uniform;
        let asset: BushelId = 0xA55E_0010;
        let (tables, spec) = canonical_vault_caveat_spec();
        let cap_b = capture_membrane(&tables, &spec, &[0, 0x3, 100], &[2_000, 2], [3, 5, 7, 11])
            .expect("capture base membrane");

        let fact_in = PolicyFactInput {
            base_facts: (bit_of(ATOM_KYC_TIER2)
                | bit_of(ATOM_QUOTE_FRESH)
                | bit_of(ATOM_MERKLE_ANCHOR_OK)) as u8,
            observed_slippage_bps: 12,
            max_slippage_bps: 50,
            now_slot_low: 100,
        };
        let win_in = PolicyWindowInput {
            expiry_slot_low: 500,
            fill_amount: 100,
            max_fill_amount: 1_000,
        };

        // 1. Arbitrary `SemDsl` (`SVB6` `.sembook`) residual membrane + wire roundtrip:
        let sem_cap = capture_semdsl_membrane(
            DEFEASIBLE_POLICY_SEMBOOK,
            0,
            16,
            SCHEMA_DEFEASIBLE_POLICY_V1,
            [0; 4],
            &[0x11, 0x22, 0x33, 0x44],
            [9, 8, 7, 6],
        )
        .expect("capture SemDsl membrane");
        let (sem_stmt, sem_proof) = prove_semdsl_membrane_fill_with_mode(
            &sem_cap,
            fact_in.pack(),
            win_in.pack(),
            profile,
            mode,
            [0x41; 32],
        )
        .expect("prove SemDsl membrane fill");
        let pin_sem = SemBusPredicatePin {
            bus_schema: SCHEMA_DEFEASIBLE_POLICY_V1,
            required_commit48: Some(sem_stmt.bus_commit48),
            kind: SemBusPredicateKind::SemDslBook {
                vk: sem_cap.vk_semdsl.clone(),
                required_pre_root: Some([0; 4]),
                bind_amount_to_arg0: false,
            },
        };
        let dis_sem = SemBusPredicateDischarge {
            commit48: sem_stmt.bus_commit48,
            payload: SemBusDischargePayload::SemDslBook {
                stmt: sem_stmt,
                proof: sem_proof,
            },
        };

        // 2. `DefeasibleReasonsAndIntention` 3-valued coalgebraic policy certificate:
        let def_cert = prove_defeasible_policy(fact_in, win_in, [0xAA, 0xBB, 0xCC, 0xDD], profile, [0x42; 32])
            .expect("prove DefeasiblePolicyCert");
        let pin_def = SemBusPredicatePin {
            bus_schema: SCHEMA_DEFEASIBLE_POLICY_V1,
            required_commit48: Some(def_cert.bus_commit48()),
            kind: SemBusPredicateKind::DefeasiblePolicy {
                required_supported_mask: bit_of(ATOM_KYC_TIER2),
            },
        };
        let dis_def = SemBusPredicateDischarge {
            commit48: def_cert.bus_commit48(),
            payload: SemBusDischargePayload::DefeasiblePolicy(Box::new(def_cert)),
        };

        // 3. Proof-carrying `.zolean` theorem (`zklean_semvm.sembook`, hiding ZK, exporting `commit48`):
        let parsed = ZkLeanTables::parse(DEFAULT_WIT).expect("parse default zlwit");
        let (env, mut zlwit) =
            ZoleanWitness::from_zlwit(&parsed, &BTreeSet::new()).expect("build zolean witness");
        let goal_hash = zlwit.compute_goal_hash().expect("goal hash");
        let goal_lo4: [u64; 4] = core::array::from_fn(|i| {
            u64::from_le_bytes(goal_hash[8 * i..8 * (i + 1)].try_into().unwrap())
        });
        let zbus = ZoleanBusWitness {
            direction: BusPortDir::Export,
            schema: ZOLEAN_PROP_BUS_SCHEMA,
            payload_words: goal_lo4,
            salt: [0x101, 0x202, 0x303, 0x404],
        };
        let zcommit48 = zbus.commit48();
        zlwit.bus_ports.push(zbus);
        let zcert = ZoleanCert::prove_zklean_zk(&env, &zlwit, profile, [0x43; 32])
            .expect("prove hiding ZoleanCert with Export bus port");
        let pin_zol = SemBusPredicatePin {
            bus_schema: ZOLEAN_PROP_BUS_SCHEMA,
            required_commit48: Some(zcommit48),
            kind: SemBusPredicateKind::ZoleanTheorem {
                domain: ZoleanDomain::ZkLean,
                env_root: env.env_root,
                goal_expr_hash: goal_hash,
            },
        };
        let dis_zol = SemBusPredicateDischarge {
            commit48: zcommit48,
            payload: SemBusDischargePayload::ZoleanTheorem(Box::new(zcert)),
        };

        // 4. Post-quantum `(2, 3)` `PqTlsnCommittee` (`pqtlsn/statement` v1 attested web fact):
        let kp0 = JortsEv80SigningKey::generate([0x11; 32], [0x21; 20], 2);
        let kp1 = JortsEv80SigningKey::generate([0x12; 32], [0x22; 20], 2);
        let kp2 = JortsEv80SigningKey::generate([0x13; 32], [0x23; 20], 2);
        let scheme = PqSeatScheme::JortsEv80 { height: 2 };
        let committee = PqTlsnCommittee::new(
            2,
            vec![
                PqSeatPin::from_public_key(scheme, &kp0.public_key()).unwrap(),
                PqSeatPin::from_public_key(scheme, &kp1.public_key()).unwrap(),
                PqSeatPin::from_public_key(scheme, &kp2.public_key()).unwrap(),
            ],
        )
        .unwrap();
        let server_id = [0x7E; 32];
        let template = [0x8F; 32];
        let wire_stmt = PqTlsnWireStatement {
            sid: [0x01; 32],
            context: [0x02; 32],
            time_unix: 1_797_200_000,
            group: 0x11EC,
            suite: 0x1303,
            server_id,
            template,
            req_commit: [0x03; 32],
            sats_commit: [0x04; 32],
            seat_keys: [0x05; 32],
            share_root: [0x06; 32],
            engine: 1,
            binding: 2,
            split: 1,
            seats: 3,
            threshold: 2,
            transcript_id: [0x07; 32],
            release: PqTlsnWireRelease::Relayed {
                resp_commit: [0x08; 32],
            },
        };
        let d_stmt = wire_stmt.digest();
        let endorsements = vec![
            PqTlsnSeatEndorsement {
                seat: 0,
                scheme,
                public_key: kp0.public_key().to_vec(),
                signature: kp0.sign(0, &d_stmt, &[0x31; 20]).unwrap(),
            },
            PqTlsnSeatEndorsement {
                seat: 2,
                scheme,
                public_key: kp2.public_key().to_vec(),
                signature: kp2.sign(0, &d_stmt, &[0x32; 20]).unwrap(),
            },
        ];
        let pq_commit48 = pqtlsn_statement_commit48(0x5051_544C_534E, &wire_stmt);
        let pin_pq = SemBusPredicatePin {
            bus_schema: 0x5051_544C_534E,
            required_commit48: Some(pq_commit48),
            kind: SemBusPredicateKind::PqTlsnFact {
                committee,
                expected_server_id: server_id,
                expected_template: Some(template),
                min_timestamp: 1_797_100_000,
                max_timestamp: 1_797_300_000,
            },
        };
        let dis_pq = SemBusPredicateDischarge {
            commit48: pq_commit48,
            payload: SemBusDischargePayload::PqTlsnFact {
                wire_statement: wire_stmt,
                endorsements,
            },
        };

        let mut host = make_host(profile);
        let mut rng = XofRng::from_seed([0x55; 32]);
        for (idx, (pin, dis)) in [
            (pin_sem, dis_sem),
            (pin_def, dis_def),
            (pin_zol, dis_zol),
            (pin_pq, dis_pq),
        ]
        .into_iter()
        .enumerate()
        {
            let tag = idx as u8;
            let r_port = sample_port_salt(&mut rng);
            let co = create_co_receipt_with_sem_bus(
                101,
                7,
                10 + u64::from(tag),
                digest50(b"sem.pre.a", &[&[tag]]),
                digest50(b"sem.post.a", &[&[tag]]),
                80_000,
                asset,
                100,
                200,
                &r_port,
                cap_b.vk_residual.clone(),
                Some(cap_b.c_membrane),
                HolePredicate::default(),
                Some(5),
                pin,
                profile,
                mode,
                [0x61 + tag; 32],
            )
            .expect("create CoReceipt with SemBusPredicatePin");

            let fill = fill_co_receipt_with_sem_bus(
                &co,
                202,
                digest50(b"sem.pre.b", &[&[tag]]),
                digest50(b"sem.post.b", &[&[tag]]),
                120_000,
                asset,
                100,
                200,
                &r_port,
                &cap_b,
                &[100, 1, 2],
                dis,
                [0x71 + tag; 32],
                [0x81 + tag; 32],
            )
            .expect("fill CoReceipt with SemBusPredicateDischarge");

            // Negative refuter: stripping `sem_bus_discharge` or corrupting `commit48` MUST fail!
            let mut stripped = fill.clone();
            stripped.sem_bus_discharge = None;
            assert!(verify_co_receipt_pair(&co, &stripped).is_err());

            let mut bad_c48 = fill.clone();
            bad_c48.sem_bus_discharge.as_mut().unwrap().commit48[47] ^= 0x01;
            assert!(verify_co_receipt_pair(&co, &bad_c48).is_err());

            let env: TurnEnvelope = assemble_co_receipt_turn(
                co,
                fill,
                [0xAA; 50],
                1,
                1,
                10,
                50,
                [0x91 + tag; 32],
            )
            .expect("assemble expressive CoReceipt turn");
            let TurnProof::CoReceipt(assembled) = &env.proof else {
                panic!("expected TurnProof::CoReceipt");
            };
            // Canonical settlement_wire roundtrip:
            let wire = assembled.to_wire_bytes();
            let decoded = AssembledCoReceipt::from_wire_bytes(&wire).expect("decode wire");
            assert_eq!(&decoded, assembled.as_ref());

            let sub = host
                .accept_co_receipt(&decoded)
                .expect("BushelHost accepts expressive SemBus CoReceipt");
            assert!(sub.accepted().is_some());
        }
        assert!(host.verify_log());
    }

    #[test]
    fn faceid_prf_gasless_relayer_withdrawal_pays_relayer_fee_and_blocks_recipient_hijack() {
        let user = FaceIdPrfShieldedIdentity::from_webauthn_prf([0x7A; 32], [0x8B; 32]);
        let relayer_id = FaceIdPrfShieldedIdentity::from_webauthn_prf([0x9C; 32], [0xAD; 32]);
        let i0 = user.derive_unlinkable_intent(0).unwrap();
        let i1 = user.derive_unlinkable_intent(1).unwrap();
        assert_ne!(i0.ephemeral_principal, i1.ephemeral_principal);
        assert_ne!(i0.fill_secret, i1.fill_secret);
        assert_ne!(i0.r_port, i1.r_port);

        let prog = [0x11; 32];
        let pool_id = [0x22; 32];
        let scope = pool5_scope(&prog, &[0x33; 32], &pool_id);
        let asset = [0x44; 32];
        let mut tree = SparsePool5Tree::new(2).unwrap();
        let note_in = DrgPool5Note::standard(asset, 10_000, user.owner_root(), [0x55; 24]);
        let (leaf_idx, root) = tree.insert(note_in.commitment()).unwrap();

        let recipient = [0x66; 32];
        let recipient_tok = [0x77; 32];
        let (order, trace, change_note) = user
            .prepare_gasless_withdrawal(
                &tree,
                &prog,
                &pool_id,
                &scope,
                note_in,
                leaf_idx,
                recipient,
                recipient_tok,
                6,
                7_500,
                relayer_id.owner_root(),
                250,
                [0xEE; 32],
            )
            .expect("prepare gasless withdrawal");
        assert_eq!(change_note.amount, 2_250);
        assert_eq!(order.relayer_fee_note.amount, 250);
        assert!(!trace.is_empty());

        let mut relayer = GaslessPool5Relayer::new([0xFE; 32], relayer_id.owner_root());
        relayer.set_min_fee(asset, 200);

        // Negative: relayer attempting to hijack `recipient` or `recipient_tok` changes statements_root!
        let hijack_root = GaslessPool5Relayer::onchain_statements_root_for_recipient(
            &prog,
            &pool_id,
            &scope,
            &order,
            &[0xFE; 32],
            &recipient_tok,
        );
        assert_ne!(hijack_root, order.statements_root);
        let hijack_tok_root = GaslessPool5Relayer::onchain_statements_root_for_recipient(
            &prog,
            &pool_id,
            &scope,
            &order,
            &recipient,
            &[0xFE; 32],
        );
        assert_ne!(hijack_tok_root, order.statements_root);

        // Positive: relayer validates fee note & recipient binding and accepts:
        let acc = relayer
            .validate_and_accept_withdrawal(&prog, &pool_id, &scope, &[root], &order)
            .expect("relayer accepts valid gasless withdrawal");
        assert_eq!(acc.recipient_payout, 7_500);
        assert_eq!(acc.earned_relayer_fee, 250);
        assert_eq!(relayer.earned_notes().len(), 1);

        // Replay of the same nullifiers is refused:
        assert_eq!(
            relayer.validate_and_accept_withdrawal(&prog, &pool_id, &scope, &[root], &order),
            Err(LayerlessBridgeError::Pool5(Pool5Error::NullifierAlreadySpent))
        );
    }

    #[test]
    fn dark_fba_cow_batch_on_spine_and_cross_anchor_pool5_zk_spine_vault_bridge_e2e() {
        let profile = BinZkProfile::Everyday80;
        let mode = ZkPcsMode::Uniform;
        let mut host = make_host(profile);
        let solver = LayerlessBridgeSolver::new([0x5E; 32], 0xA55E_0001);

        // Part A: Sealed 3-custodian uniform-price Dark FBA CoW batch cleared natively off-chain!
        const GOOD: BushelId = 0xA55E_0001;
        const QUOTE: BushelId = 0xA55E_0002;
        let buyer = FaceIdPrfShieldedIdentity::from_webauthn_prf([0xA1; 32], [0xB1; 32])
            .derive_unlinkable_intent(1)
            .unwrap();
        let seller = FaceIdPrfShieldedIdentity::from_webauthn_prf([0xA2; 32], [0xB2; 32])
            .derive_unlinkable_intent(1)
            .unwrap();
        let resting = 999u64;

        let mut rng = XofRng::from_seed([7; 32]);
        let epoch = [7, 9];
        let mut custodians: [Custodian; 3] = core::array::from_fn(|i| Custodian::new(i).unwrap());
        let mut manifest = Vec::new();
        let mut keys = Vec::new();
        for (slot, (buy, tick, quantity)) in [(true, 10, 2), (false, 2, 1), (false, 0, 0)]
            .into_iter()
            .enumerate()
        {
            let (m, packets, key) =
                dark_fba::submit(epoch, slot, Order { buy, tick, quantity }, &mut rng).unwrap();
            for (c, p) in custodians.iter_mut().zip(packets) {
                c.ingest(epoch, &m, p).unwrap();
            }
            manifest.push(m);
            keys.push(key);
        }
        let candidate = dark_fba::evaluate(epoch, custodians.each_ref(), &mut rng).unwrap();
        assert_eq!(candidate.public.outcome, Outcome { tick: 2, volume: 1 });
        let mut fba_proof = Vec::new();
        dark_fba::prove(&manifest, &candidate, &mut rng)
            .unwrap()
            .write_to(&mut fba_proof)
            .unwrap();
        let settlement = DarkFbaSettlement {
            auction: DarkAuction {
                epoch,
                terms: DarkSettlementTerms {
                    good_asset: GOOD,
                    quote_asset: QUOTE,
                    lot_size: 10,
                    tick_base: 100,
                    tick_step: 5,
                },
                manifest,
                owners: vec![buyer.ephemeral_principal, seller.ephemeral_principal, resting],
            },
            public: candidate.public.clone(),
            proof: fba_proof,
            openings: vec![
                DarkFillOpening {
                    slot: 0,
                    opening: keys[0].opening(),
                },
                DarkFillOpening {
                    slot: 1,
                    opening: keys[1].opening(),
                },
            ],
        };
        let clearing = dark_clearing_vector(&settlement.auction.id(), 110, settlement.public.outcome);

        // Capture Lean-emitted 10-hole `futamura_membrane_dark_fba_h10.slbc` membranes:
        // Seller requires `price > 109` (`ask >= 110`); Buyer requires `price < 151` (`bid <= 150`).
        // Notice BOTH compile to the exact same public `vk_residual` (zero limit-price leakage!).
        let (dt, ds) = canonical_dark_fba_clearing_spec();
        let seller_cap = capture_membrane(&dt, &ds, &[256], &[109, u64::MAX], [1, 2, 3, 4]).unwrap();
        let buyer_cap = capture_membrane(&dt, &ds, &[256], &[0, 151], [5, 6, 7, 8]).unwrap();
        assert_eq!(seller_cap.vk_residual.vk_digest, buyer_cap.vk_residual.vk_digest);

        let fba_pred = HolePredicate {
            require_accept_word: 1,
            max_secondary_output: None,
            port_amount_hole_idx: None,
        };
        // Edge 0: Buyer pays 110 QUOTE to Seller; Edge 1: Seller delivers 10 GOOD to Buyer.
        let co_quote = create_co_receipt(
            buyer.ephemeral_principal,
            7,
            1,
            digest50(b"fba.b.q.pre", &[&[1]]),
            digest50(b"fba.b.q.post", &[&[1]]),
            50_000,
            QUOTE,
            110,
            110,
            &buyer.r_port,
            seller_cap.vk_residual.clone(),
            Some(seller_cap.c_membrane),
            fba_pred,
            Some(4),
            profile,
            mode,
            [0xB1; 32],
        )
        .unwrap();
        let fill_quote = fill_co_receipt(
            &co_quote,
            seller.ephemeral_principal,
            digest50(b"fba.s.q.pre", &[&[1]]),
            digest50(b"fba.s.q.post", &[&[1]]),
            50_000,
            QUOTE,
            110,
            110,
            &buyer.r_port,
            &seller_cap,
            &clearing,
            [0xB2; 32],
            [0xB3; 32],
        )
        .unwrap();

        let co_good = create_co_receipt(
            seller.ephemeral_principal,
            7,
            2,
            digest50(b"fba.s.g.pre", &[&[2]]),
            digest50(b"fba.s.g.post", &[&[2]]),
            50_000,
            GOOD,
            10,
            110,
            &seller.r_port,
            buyer_cap.vk_residual.clone(),
            Some(buyer_cap.c_membrane),
            fba_pred,
            Some(4),
            profile,
            mode,
            [0xB4; 32],
        )
        .unwrap();
        let fill_good = fill_co_receipt(
            &co_good,
            buyer.ephemeral_principal,
            digest50(b"fba.b.g.pre", &[&[2]]),
            digest50(b"fba.b.g.post", &[&[2]]),
            50_000,
            GOOD,
            10,
            110,
            &seller.r_port,
            &buyer_cap,
            &clearing,
            [0xB5; 32],
            [0xB6; 32],
        )
        .unwrap();

        let cow_turn = solver
            .match_cow_dark_fba_on_host(
                &mut host,
                vec![
                    BatchEdge {
                        co_receipt: co_quote,
                        fill: fill_quote,
                    },
                    BatchEdge {
                        co_receipt: co_good,
                        fill: fill_good,
                    },
                ],
                settlement,
                [0xCC; 50],
                1,
                5,
            )
            .expect("Dark FBA CoW batch settles natively on host");
        assert!(matches!(cow_turn.proof, TurnProof::BatchCoReceipt(_)));

        // Part B: Cross-anchor residual fill across `LayerlessSpineHost` + `DRGPOOL5` + `ZkSpineVault`!
        let maker_id = FaceIdPrfShieldedIdentity::from_webauthn_prf([0xD1; 32], [0xD2; 32]);
        let maker_sec = maker_id.derive_unlinkable_intent(7).unwrap();
        let prog = [0x21; 32];
        let pool_id = [0x22; 32];
        let scope = pool5_scope(&prog, &[0x23; 32], &pool_id);
        let sell_mint = [0x31; 32];
        let buy_mint = [0x32; 32];

        let terms = ShieldedCoReceiptTerms {
            sell_mint,
            buy_mint,
            total_sell: 1_000,
            start_min_buy: 2_000,
            end_min_buy: 2_000,
            auction_start_slot: 10,
            auction_end_slot: 50,
            expiry_slot: 200,
            min_lot: 100,
            receive_precommit: maker_id.owner_root(),
            owner_root: maker_id.owner_root(),
            predicate_vk_digest: [0u8; 32],
            linked_context_digest: [0u8; 32],
            nonce: maker_sec.order_nonce,
        };
        let order_note = terms.initial_note(&maker_sec.fill_secret, [0x45; 24]);
        let mut pool_tree = SparsePool5Tree::new(2).unwrap();
        let (order_idx, _) = pool_tree.insert(order_note.commitment()).unwrap();

        let fact_in = PolicyFactInput {
            base_facts: (bit_of(ATOM_KYC_TIER2)
                | bit_of(ATOM_QUOTE_FRESH)
                | bit_of(ATOM_MERKLE_ANCHOR_OK)) as u8,
            observed_slippage_bps: 5,
            max_slippage_bps: 25,
            now_slot_low: 30,
        };
        let win_in = PolicyWindowInput {
            expiry_slot_low: 200,
            fill_amount: 400,
            max_fill_amount: 1_000,
        };
        let bus_salt_bytes = [0x9E; 32];
        let bus_salt_words: [u64; 4] = core::array::from_fn(|i| {
            u64::from_le_bytes(bus_salt_bytes[8 * i..8 * (i + 1)].try_into().unwrap())
        });
        let def_cert =
            prove_defeasible_policy(fact_in, win_in, bus_salt_words, profile, [0x44; 32]).unwrap();
        let a0 = fact_in.pack();
        let a1 = win_in.pack();
        let (supported, possible) = wf_bits(&policy_program(a0, a1));
        let cross_bus = CrossAnchorBusLink::with_salt_bytes(
            SCHEMA_DEFEASIBLE_POLICY_V1,
            [a0, a1, supported, possible],
            bus_salt_bytes,
            Some((&sell_mint, &buy_mint, 400, 800)),
        )
        .unwrap();
        assert_eq!(cross_bus.lifted_commit48(), &def_cert.bus_commit48());
        let (vt, vs) = canonical_vault_caveat_spec();
        let solver_cap = capture_membrane(&vt, &vs, &[0, 0x3, 100], &[5_000, 2], [9, 9, 9, 9]).unwrap();
        let pin = SemBusPredicatePin {
            bus_schema: SCHEMA_DEFEASIBLE_POLICY_V1,
            required_commit48: Some(def_cert.bus_commit48()),
            kind: SemBusPredicateKind::DefeasiblePolicy {
                required_supported_mask: bit_of(ATOM_KYC_TIER2),
            },
        };
        let dis = SemBusPredicateDischarge {
            commit48: def_cert.bus_commit48(),
            payload: SemBusDischargePayload::DefeasiblePolicy(Box::new(def_cert)),
        };
        let co = create_co_receipt_with_sem_bus(
            maker_sec.ephemeral_principal,
            7,
            77,
            digest50(b"xa.a.pre", &[&[1]]),
            digest50(b"xa.a.post", &[&[1]]),
            90_000,
            GOOD,
            400,
            800,
            &maker_sec.r_port,
            solver_cap.vk_residual.clone(),
            Some(solver_cap.c_membrane),
            HolePredicate::default(),
            Some(4),
            pin,
            profile,
            mode,
            [0xE1; 32],
        )
        .unwrap();
        let fill = fill_co_receipt_with_sem_bus(
            &co,
            707,
            digest50(b"xa.b.pre", &[&[1]]),
            digest50(b"xa.b.post", &[&[1]]),
            90_000,
            GOOD,
            400,
            800,
            &maker_sec.r_port,
            &solver_cap,
            &[400, 1, 2],
            dis,
            [0xE2; 32],
            [0xE3; 32],
        )
        .unwrap();

        let mut outbox_tree = SpineOutboxTree::new();
        let outbox_settlement = solver
            .prove_zk_spine_outbox_payout(
                &mut outbox_tree,
                &prog,
                [0x81; 32],
                [0x82; 32],
                400_000,
                [0x83; 32],
                profile,
                mode,
            )
            .expect("prove ZkSpineVault prefix_spine_d4.slbc outbox payout");

        let bridged = solver
            .bridge_cross_anchor_fill(
                &mut host,
                co,
                fill,
                [0xDD; 50],
                1,
                5,
                50,
                cross_bus,
                &pool_tree,
                &prog,
                &pool_id,
                &scope,
                order_note,
                order_idx,
                terms,
                maker_sec.fill_secret,
                400,
                815, // 15 units of price improvement delivered directly to maker's BuyProceedsNote!
                6,
                6,
                30,
                Some(outbox_settlement),
            )
            .expect("cross-anchor fill bridges LayerlessSpineHost + DRGPOOL5 + ZkSpineVault");

        assert_eq!(bridged.traded_amount, 400);
        assert_eq!(bridged.pool5_step.buy_proceeds_note.amount, 815);
        assert_eq!(bridged.pool5_step.rem_after, 600);
        assert!(bridged.pool5_step.remainder_note.is_some());
        assert!(bridged.spine_outbox.is_some());
        assert!(host.verify_log());
    }
}
