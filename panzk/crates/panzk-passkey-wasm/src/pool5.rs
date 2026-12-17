//! Browser WASM `DRGPOOL5` + `ShieldedCoReceipt` + `FaceIdPrfCustody` wallet lifecycle,
//! `DRGDISC2` padded FIPS 203 `ML-KEM-1024` note discovery (ephemeral 16-bit blinded FMD hints),
//! and in-WASM `pool5SpendWprg` (`d = 12` production `11,982`-word and `d = 2` fast `5,082`-word)
//! `dsig-solana-wire` HVZK prover and local self-verifier.
//!
//! # Zero-IndexedDB-Secret Architecture
//! * A browser client passes one 32-byte hardware `WebAuthn prf` output (`CTAP2 hmac-secret`)
//!   into [`WasmPool5Vault::open`]. Every secret key (`sk_spend`, `nk_view`, `dk_mlkem1024`,
//!   `sk_payword`, `sk_jorts`) is derived purely via RFC 9861 `TurboSHAKE256` (`0x1F`) inside
//!   WASM linear memory, wrapped in [`Zeroizing`], and NEVER exported across the WASM boundary.
//! * Only public wallet descriptors ([`Pool5WalletDescriptor`]: `pk_prf`, `guardian_policy_root`,
//!   two-branch `owner_root`, `receive_precommit`, `dir_id`, `ek_1024`) leave the vault.
//! * `DRGDISC2` `512 B`-bucket-padded `ML-KEM-1024` note memos are batch-scanned inside WASM,
//!   filtering out `99.9985%` of foreign memos in `O(1)` via unlinkable 16-bit ephemeral FMD hints
//!   before decapsulation, verifying note ownership, and computing each discovered note's exact
//!   `135 B` [`DrgPool5Note::commitment`] and `111 B` deployment-bound [`pool5_nullifier`].
//! * Spend proofs synthesize the exact single-source Lean-emitted `pool5SpendWprg` witness
//!   (`PanZk.Pool.Pool5Spend.pool5SpendCircuit`), generate the `dsig-solana-wire` HVZK proof
//!   (`Everyday80` or `Standard128`), locally verify it against the pinned VK digest before
//!   submission, and scrub the secret witness trace before returning.

use std::io::Read;
use std::sync::OnceLock;

use dreggference_wire::coreceipt_flash::{ShieldedCoReceiptTerms, coreceipt_fill_key};
use dreggference_wire::pool5::{
    DrgPool5Note, POOL5_DEPTH12_WORDS, POOL5_JOINSPLIT_PUB_WORDS, POOL5_NOTE_PREIMAGE_LEN,
    POOL5_SPEND_PUB_WORDS, Pool5InputWitness, Pool5JoinSplitInput, Pool5JoinSplitPublic,
    Pool5JoinSplitRelayerTerms, Pool5JoinSplitWitness, Pool5SpendPublic, Pool5SpendWitness,
    pool5_nullifier, pool5_spend_words, synthesize_pool5_joinsplit_witness,
};
use dreggference_wire::pool5_payword::Pool5PayWordChannelTerms;
use dreggference_wire::pool_spend::QuadStep;
use dsig_realcrypto::mlkem1024::{CT_BYTES as MLKEM1024_CT_BYTES, EK_BYTES as MLKEM1024_EK_BYTES};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::prover::{
    ProvedSlab, encode_vk_payload, prove_solana_slab_with_tier, verify_solana_slab_host_min_tier,
};
use dsig_solana_wire::wire::ERR_TIER_DOWNGRADE;
use flate2::read::GzDecoder;
use panzk_passkey::delegation::ct_eq_32;
use panzk_passkey::prf_custody::{
    ACTION_HINT_NONCE_BYTES, ACTION_HINT_SEALED_LEN, FaceIdPrfCustody, GuardianPolicy,
    MAX_NOTE_DISCOVERY_PLAINTEXT, NOTE_DISCOVERY_MAGIC, NoteDiscoveryEnvelope, PrfDirectoryEntry,
    ScopedViewingKey, ViewingKeyScope, compute_dir_id, compute_ephemeral_hint_tag,
    compute_owner_root, seal_note_discovery_with_host_entropy,
};
use zeroize::{Zeroize, Zeroizing};

#[cfg(feature = "evm-proof")]
mod evm_delivery;

/// Canonical magic header of a structured `DRGPOOL5` discovery memo plaintext inside `DRGDISC1`.
pub const POOL5_MEMO_MAGIC: &[u8; 8] = b"DRGPM5\x01\0";
/// Pool-scope-bound magic header (`DRGPM5\x02\0 || pool_scope(32) || note_preimage(135) || leaf_idx(8)`).
pub const POOL5_MEMO_MAGIC_SCOPED: &[u8; 8] = b"DRGPM5\x02\0";
/// Fixed prefix length of a legacy [`Pool5DiscoveryMemo`] (`magic(8) || note_preimage(135) || leaf_idx(8)`).
pub const POOL5_MEMO_FIXED_LEN: usize = 8 + POOL5_NOTE_PREIMAGE_LEN + 8;
/// Fixed prefix length of a pool-scope-bound [`Pool5DiscoveryMemo`] (`magic(8) || pool_scope(32) || note_preimage(135) || leaf_idx(8)`).
pub const POOL5_MEMO_SCOPED_FIXED_LEN: usize = 8 + 32 + POOL5_NOTE_PREIMAGE_LEN + 8;
/// Exact encoded byte length of [`Pool5WalletDescriptor`] (`5 * 32 + 1,568 = 1,728 B`).
pub const POOL5_DESCRIPTOR_LEN: usize = 32 * 5 + MLKEM1024_EK_BYTES;
/// Exact encoded byte length of one [`QuadStep`] (`position(1) || siblings(3 * 32) = 97 B`).
pub const QUAD_STEP_ENCODED_LEN: usize = 1 + 3 * 32;

/// Single-source Lean-emitted (`PanZk.Pool.Pool5Spend.pool5SpendWprg`) depth-12 `WPRG` v1
/// circuit (`11,982` words, `12,067` AND rows), gzip-compressed (`373 KiB`).
static POOL5_SPEND_D12_WPRG_GZ: &[u8] =
    include_bytes!("../../../../dreggference/crates/dreggference-wire/artifacts/pool5_spend_d12.wprg.gz");

/// Single-source Lean-emitted (`PanZk.Pool.Pool5Spend.pool5SpendCircuit 2`) depth-2 fast-mode
/// `WPRG` v1 circuit (`5,082` words, `5,047` AND rows), gzip-compressed (`160 KiB`).
static POOL5_SPEND_D2_WPRG_GZ: &[u8] =
    include_bytes!("../../../../dreggference/crates/dreggference-wire/artifacts/pool5_spend_d2.wprg.gz");

static VK_CACHE_D12: OnceLock<(Vec<u8>, [u8; 32])> = OnceLock::new();
static VK_CACHE_D2: OnceLock<(Vec<u8>, [u8; 32])> = OnceLock::new();

/// Single-source Lean-emitted (`PanZk.Pool.Pool5JoinSplitAndPoi.pool5JoinSplitWprg 12`)
/// depth-12 `2-in / 2-out` gasless JoinSplit `WPRG` v1 circuit (`12,992` words, `42` public words).
static POOL5_JOINSPLIT_D12_WPRG_GZ: &[u8] =
    include_bytes!("../../../../dreggference/crates/dreggference-wire/artifacts/pool5_joinsplit_d12.wprg.gz");

/// Single-source Lean-emitted (`PanZk.Pool.Pool5JoinSplitAndPoi.pool5JoinSplitWprg 2`)
/// depth-2 fast-mode `2-in / 2-out` gasless JoinSplit `WPRG` v1 circuit (`6,092` words, `42` public words).
static POOL5_JOINSPLIT_D2_WPRG_GZ: &[u8] =
    include_bytes!("../../../../dreggference/crates/dreggference-wire/artifacts/pool5_joinsplit_d2.wprg.gz");

static JS_VK_CACHE_D12: OnceLock<(Vec<u8>, [u8; 32])> = OnceLock::new();
static JS_VK_CACHE_D2: OnceLock<(Vec<u8>, [u8; 32])> = OnceLock::new();

/// Supported 4-ary `DRGPOOL5` Merkle tree depths for in-WASM `pool5SpendWprg` proving.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Pool5DepthMode {
    /// Fast depth-2 4-ary pool (`16` leaves, `5,082` words, `5,047` AND rows, `word_vars = 13`).
    FastD2 = 2,
    /// Production depth-12 4-ary pool (`16,777,216` leaves, `11,982` words, `12,067` AND rows, `word_vars = 14`).
    ProductionD12 = 12,
}

impl Pool5DepthMode {
    #[inline]
    pub const fn depth(self) -> usize {
        self as usize
    }

    #[inline]
    pub const fn expected_words(self) -> usize {
        pool5_spend_words(self.depth())
    }

    #[inline]
    pub const fn from_depth(depth: usize) -> Option<Self> {
        match depth {
            2 => Some(Self::FastD2),
            12 => Some(Self::ProductionD12),
            _ => None,
        }
    }
}

const _: () = {
    assert!(Pool5DepthMode::ProductionD12.expected_words() == POOL5_DEPTH12_WORDS);
    assert!(POOL5_DEPTH12_WORDS == 11_992);
    assert!(Pool5DepthMode::FastD2.expected_words() == 5_092);
    assert!(POOL5_MEMO_FIXED_LEN == 151);
};

fn inflate_vk_payload(gz_bytes: &[u8], expected_raw_len: usize) -> (Vec<u8>, [u8; 32]) {
    let mut dec = GzDecoder::new(gz_bytes);
    let mut wprg = Vec::with_capacity(expected_raw_len);
    dec.read_to_end(&mut wprg)
        .expect("embedded Lean pool5SpendWprg gzip must decompress");
    encode_vk_payload(&wprg, &[], &[])
}

/// Lazily decompress and return the cached `(vk_payload, vk_digest)` for `mode`.
pub fn pool5_spend_vk(mode: Pool5DepthMode) -> &'static (Vec<u8>, [u8; 32]) {
    match mode {
        Pool5DepthMode::ProductionD12 => {
            VK_CACHE_D12.get_or_init(|| inflate_vk_payload(POOL5_SPEND_D12_WPRG_GZ, 2_600_000))
        }
        Pool5DepthMode::FastD2 => {
            VK_CACHE_D2.get_or_init(|| inflate_vk_payload(POOL5_SPEND_D2_WPRG_GZ, 1_107_000))
        }
    }
}

/// Canonical `32 B` `dsig-solana-sbf` `vk_digest` of the Lean-emitted `pool5SpendWprg` for `mode`.
pub fn pool5_spend_vk_digest(mode: Pool5DepthMode) -> [u8; 32] {
    pool5_spend_vk(mode).1
}

/// Lazily decompress and return the cached `(vk_payload, vk_digest)` of `pool5JoinSplitWprg` for `mode`.
pub fn pool5_joinsplit_vk(mode: Pool5DepthMode) -> &'static (Vec<u8>, [u8; 32]) {
    match mode {
        Pool5DepthMode::ProductionD12 => {
            JS_VK_CACHE_D12.get_or_init(|| inflate_vk_payload(POOL5_JOINSPLIT_D12_WPRG_GZ, 2_825_000))
        }
        Pool5DepthMode::FastD2 => {
            JS_VK_CACHE_D2.get_or_init(|| inflate_vk_payload(POOL5_JOINSPLIT_D2_WPRG_GZ, 1_330_000))
        }
    }
}

/// Canonical `32 B` `vk_digest` of the Lean-emitted `pool5JoinSplitWprg` for `mode`.
pub fn pool5_joinsplit_vk_digest(mode: Pool5DepthMode) -> [u8; 32] {
    pool5_joinsplit_vk(mode).1
}

/// Host proofs use the flat key and the host transcript; Solana proofs use the form Solana pools
/// register (`POOL5_JOINSPLIT_SOLANA_FORM`, banked) and the digest OP_FREEZE_VK binds. Select the
/// target before proving, never rewrite a digest on a finished proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JoinSplitTarget {
    Host,
    Solana,
}

impl JoinSplitTarget {
    pub fn vk_digest(self, mode: Pool5DepthMode) -> [u8; 32] {
        use dreggference_wire::pool5_joinsplit::{pool5_joinsplit_sbf_vk, POOL5_JOINSPLIT_SOLANA_FORM};
        match self {
            Self::Host => pool5_joinsplit_vk(mode).1,
            Self::Solana => {
                pool5_joinsplit_sbf_vk(mode.depth(), POOL5_JOINSPLIT_SOLANA_FORM)
                    .expect("dreggference-wire ships the Solana JoinSplit form at depths 2 and 12")
                    .1
            }
        }
    }
}

/// Public shareable wallet descriptor derived from [`WasmPool5Vault`] (contains zero secret keys).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pool5WalletDescriptor {
    /// Pure-hash spend public key `TurboSHAKE256("DRGPOOL5/PK/v1" || sk_spend)`.
    pub pk_prf: [u8; 32],
    /// `(t, N)` vendor-diverse [`GuardianPolicy`] root (`[0u8; 32]` when no Branch-1 policy is bound).
    pub guardian_policy_root: [u8; 32],
    /// Two-branch `DRGPOOL5` ownership commitment `TurboSHAKE256("DRGOWN/v1" || pk_prf || guardian_policy_root)`.
    pub owner_root: [u8; 32],
    /// Shielded proceeds destination root for `ShieldedCoReceipt` fills and `PayWord` channel refunds.
    pub receive_precommit: [u8; 32],
    /// Compact `32 B` content-addressed directory handle (`1` QR code).
    pub dir_id: [u8; 32],
    /// Public `1,568 B` FIPS 203 `ML-KEM-1024` encapsulation key for private note discovery.
    pub ek_1024: [u8; MLKEM1024_EK_BYTES],
}

impl Pool5WalletDescriptor {
    /// Verify `owner_root == compute_owner_root(pk_prf, guardian_policy_root)`,
    /// `dir_id == compute_dir_id(pk_prf, ek_1024)`, and FIPS 203 `ek_1024` modulus validity.
    pub fn verify(&self) -> Result<(), String> {
        let entry = PrfDirectoryEntry {
            dir_id: self.dir_id,
            pk_prf: self.pk_prf,
            ek_1024: self.ek_1024,
        };
        entry.verify().map_err(|e| format!("{e:?}"))?;
        let expected_owner = compute_owner_root(&self.pk_prf, &self.guardian_policy_root);
        if !ct_eq_32(&expected_owner, &self.owner_root) {
            return Err("descriptor owner_root does not match (pk_prf, guardian_policy_root)".into());
        }
        let expected_dir = compute_dir_id(&self.pk_prf, &self.ek_1024);
        if !ct_eq_32(&expected_dir, &self.dir_id) {
            return Err("descriptor dir_id mismatch".into());
        }
        Ok(())
    }

    /// Encode into exact `1,728 B` canonical wire bytes.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(POOL5_DESCRIPTOR_LEN);
        out.extend_from_slice(&self.pk_prf);
        out.extend_from_slice(&self.guardian_policy_root);
        out.extend_from_slice(&self.owner_root);
        out.extend_from_slice(&self.receive_precommit);
        out.extend_from_slice(&self.dir_id);
        out.extend_from_slice(&self.ek_1024);
        out
    }

    /// Decode from `1,728 B` canonical wire bytes and validate all bindings.
    pub fn decode(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() != POOL5_DESCRIPTOR_LEN {
            return Err(format!(
                "Pool5WalletDescriptor must be {POOL5_DESCRIPTOR_LEN} bytes, got {}",
                bytes.len()
            ));
        }
        let desc = Self {
            pk_prf: bytes[0..32].try_into().unwrap(),
            guardian_policy_root: bytes[32..64].try_into().unwrap(),
            owner_root: bytes[64..96].try_into().unwrap(),
            receive_precommit: bytes[96..128].try_into().unwrap(),
            dir_id: bytes[128..160].try_into().unwrap(),
            ek_1024: bytes[160..POOL5_DESCRIPTOR_LEN].try_into().unwrap(),
        };
        desc.verify()?;
        Ok(desc)
    }
}

/// Structured plaintext carried inside a `DRGDISC1` `ML-KEM-1024` note-discovery envelope:
/// `magic (8) || note_preimage (135) || leaf_idx (8 LE) || app_metadata (optional)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pool5DiscoveryMemo {
    pub note: DrgPool5Note,
    pub leaf_idx: u64,
    /// Optional typed application payload (e.g., `280 B` [`ShieldedCoReceiptTerms::encode`]).
    pub app_metadata: Vec<u8>,
}

impl Pool5DiscoveryMemo {
    pub fn encode(&self) -> Result<Vec<u8>, String> {
        let total = POOL5_MEMO_FIXED_LEN + self.app_metadata.len();
        if total > MAX_NOTE_DISCOVERY_PLAINTEXT {
            return Err(format!(
                "DRGPOOL5 discovery memo length {total} exceeds max {MAX_NOTE_DISCOVERY_PLAINTEXT}"
            ));
        }
        let mut out = Vec::with_capacity(total);
        out.extend_from_slice(POOL5_MEMO_MAGIC);
        out.extend_from_slice(&self.note.preimage());
        out.extend_from_slice(&self.leaf_idx.to_le_bytes());
        out.extend_from_slice(&self.app_metadata);
        Ok(out)
    }

    pub fn decode_with_scope(bytes: &[u8]) -> Result<(Option<[u8; 32]>, Self), String> {
        if bytes.len() >= POOL5_MEMO_SCOPED_FIXED_LEN && &bytes[0..8] == POOL5_MEMO_MAGIC_SCOPED {
            let scope: [u8; 32] = bytes[8..40].try_into().unwrap();
            let pre: &[u8; POOL5_NOTE_PREIMAGE_LEN] = bytes[40..40 + POOL5_NOTE_PREIMAGE_LEN]
                .try_into()
                .unwrap();
            let note = DrgPool5Note::from_preimage(pre)
                .ok_or_else(|| "invalid 135 B DRGPN5 note preimage in scoped memo".to_string())?;
            let leaf_idx = u64::from_le_bytes(
                bytes[40 + POOL5_NOTE_PREIMAGE_LEN..POOL5_MEMO_SCOPED_FIXED_LEN]
                    .try_into()
                    .unwrap(),
            );
            return Ok((
                Some(scope),
                Self {
                    note,
                    leaf_idx,
                    app_metadata: bytes[POOL5_MEMO_SCOPED_FIXED_LEN..].to_vec(),
                },
            ));
        }
        Self::decode(bytes).map(|m| (None, m))
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() < POOL5_MEMO_FIXED_LEN || &bytes[0..8] != POOL5_MEMO_MAGIC {
            return Err("malformed DRGPM5 note discovery memo".into());
        }
        let pre: &[u8; POOL5_NOTE_PREIMAGE_LEN] = bytes[8..8 + POOL5_NOTE_PREIMAGE_LEN]
            .try_into()
            .unwrap();
        let note = DrgPool5Note::from_preimage(pre)
            .ok_or_else(|| "invalid 135 B DRGPN5 note preimage in memo".to_string())?;
        let leaf_idx = u64::from_le_bytes(
            bytes[8 + POOL5_NOTE_PREIMAGE_LEN..POOL5_MEMO_FIXED_LEN]
                .try_into()
                .unwrap(),
        );
        Ok(Self {
            note,
            leaf_idx,
            app_metadata: bytes[POOL5_MEMO_FIXED_LEN..].to_vec(),
        })
    }
}

/// Seal one of two ordinary output notes without predicting its position.
/// Both commitments and the destination tree (0 L1, 1 Spine) are bound
/// inside each envelope. Hash the complete ordered frames in the proof.
pub fn seal_pool5_joinsplit_memo(
    recipient_ek_1024: &[u8; MLKEM1024_EK_BYTES],
    recipient_dir_id: &[u8; 32],
    pool_scope: &[u8; 32],
    notes: &[DrgPool5Note; 2],
    tree: u8,
    slot: u8,
    encaps_seed: &[u8; 32],
) -> Result<Vec<u8>, String> {
    use dreggference_wire::pool5_discovery::{frame_v3, v3_plaintext};

    let pt = v3_plaintext(pool_scope, notes, tree, slot)
        .ok_or("invalid JoinSplit discovery context")?;
    let env = seal_note_discovery_with_host_entropy(
        recipient_ek_1024, recipient_dir_id, &pt, encaps_seed,
    )
    .and_then(|env| env.encode())
    .map_err(|e| format!("{e:?}"))?;
    frame_v3(&env, tree, slot).ok_or_else(|| "invalid JoinSplit discovery frame".into())
}

/// Encrypt a pool-scope-bound [`DrgPool5Note`] (`DRGPM5\x02\0`) into a serialized `DRGDISC2`
/// FIPS 203 `ML-KEM-1024` + `TurboSHAKE256` Encrypt-then-MAC note-discovery envelope.
pub fn seal_pool5_discovery_memo_scoped(
    recipient_ek_1024: &[u8; MLKEM1024_EK_BYTES],
    recipient_dir_id: &[u8; 32],
    pool_scope: &[u8; 32],
    note: &DrgPool5Note,
    leaf_idx: u64,
    app_metadata: &[u8],
    encaps_seed: &[u8; 32],
) -> Result<Vec<u8>, String> {
    let total = POOL5_MEMO_SCOPED_FIXED_LEN + app_metadata.len();
    if total > MAX_NOTE_DISCOVERY_PLAINTEXT {
        return Err(format!(
            "DRGPOOL5 scoped discovery memo length {total} exceeds max {MAX_NOTE_DISCOVERY_PLAINTEXT}"
        ));
    }
    let mut pt = Zeroizing::new(Vec::with_capacity(total));
    pt.extend_from_slice(POOL5_MEMO_MAGIC_SCOPED);
    pt.extend_from_slice(pool_scope);
    pt.extend_from_slice(&note.preimage());
    pt.extend_from_slice(&leaf_idx.to_le_bytes());
    pt.extend_from_slice(app_metadata);
    let env = seal_note_discovery_with_host_entropy(recipient_ek_1024, recipient_dir_id, &pt, encaps_seed)
        .map_err(|e| format!("{e:?}"))?;
    env.encode().map_err(|e| format!("{e:?}"))
}

/// Encrypt a [`DrgPool5Note`] (+ `leaf_idx` + optional `app_metadata`) into a serialized
/// `DRGDISC1` FIPS 203 `ML-KEM-1024` + `TurboSHAKE256` Encrypt-then-MAC note-discovery envelope.
pub fn seal_pool5_discovery_memo(
    recipient_ek_1024: &[u8; MLKEM1024_EK_BYTES],
    recipient_dir_id: &[u8; 32],
    note: &DrgPool5Note,
    leaf_idx: u64,
    app_metadata: &[u8],
    encaps_seed: &[u8; 32],
) -> Result<Vec<u8>, String> {
    let memo = Pool5DiscoveryMemo {
        note: *note,
        leaf_idx,
        app_metadata: app_metadata.to_vec(),
    };
    let pt = Zeroizing::new(memo.encode()?);
    let env = seal_note_discovery_with_host_entropy(recipient_ek_1024, recipient_dir_id, &pt, encaps_seed)
        .map_err(|e| format!("{e:?}"))?;
    env.encode().map_err(|e| format!("{e:?}"))
}

/// Authenticated incoming `DRGPOOL5` note recovered by [`WasmPool5Vault::scan_pool5_discovery_memos`],
/// complete with its `135 B` single-block commitment and `111 B` deployment-bound nullifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiscoveredPool5Note {
    /// Zero-based index of the matching envelope in the caller's batch slice.
    pub memo_index: usize,
    /// Decrypted `135 B` `DRGPOOL5` note.
    pub note: DrgPool5Note,
    /// Leaf slot in the 4-ary `DRGPOOL5` Merkle tree.
    pub leaf_idx: u64,
    /// Exact `32 B` `135 B` single-block `TurboSHAKE256` commitment (`note.commitment()`).
    pub commitment: [u8; 32],
    /// Exact `32 B` `111 B` single-block deployment-bound nullifier (`pool5_nullifier`).
    pub nullifier: [u8; 32],
    /// Optional authenticated trailing application metadata (e.g., `ShieldedCoReceiptTerms`).
    pub app_metadata: Vec<u8>,
}

/// One input note supplied to [`WasmPool5Vault::prove_spend`] (secret `sk_spend` and
/// `guardian_policy_root` are injected strictly inside WASM linear memory by the vault).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pool5VaultInput {
    pub note: DrgPool5Note,
    pub is_dummy: bool,
    pub leaf_idx: u64,
    pub path: Vec<QuadStep>,
}

impl Pool5VaultInput {
    /// Construct a dummy padding input slot (contributes `0` to conservation, skips Merkle check).
    pub fn dummy(depth: usize, owner_root: [u8; 32], salt: [u8; 24]) -> Self {
        Self {
            note: DrgPool5Note::standard([0u8; 32], 0, owner_root, salt),
            is_dummy: true,
            leaf_idx: 0,
            path: vec![
                QuadStep {
                    position: 0,
                    siblings: [[0u8; 32]; 3],
                };
                depth
            ],
        }
    }
}

/// Complete `2-in / 3-out` `DRGPOOL5` shielded spend request for [`WasmPool5Vault::prove_spend`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pool5SpendRequest {
    pub mode: Pool5DepthMode,
    pub tier: SolanaSecurityTier,
    pub pool_root: [u8; 32],
    pub pool_scope: [u8; 32],
    pub tx_asset_id: [u8; 32],
    pub inputs: [Pool5VaultInput; 2],
    pub outputs: [DrgPool5Note; 3],
    pub pub_out: u64,
    pub reveal_pub_asset_when_zero: bool,
    pub binding: [u8; 32],
}

impl Pool5SpendRequest {
    /// Construct a shielded `ShieldedCoReceipt` order-creation spend (output 0 is the `135 B`
    /// `DRGCOREC/v1` active order note bound to `(fill_secret, terms.owner_root)`, output 1 is
    /// maker change, output 2 is optional relayer fee).
    #[allow(clippy::too_many_arguments)]
    pub fn create_coreceipt_order(
        mode: Pool5DepthMode,
        tier: SolanaSecurityTier,
        pool_root: [u8; 32],
        pool_scope: [u8; 32],
        inputs: [Pool5VaultInput; 2],
        terms: &ShieldedCoReceiptTerms,
        fill_secret: &[u8; 32],
        order_salt: [u8; 24],
        change_note: DrgPool5Note,
        fee_note: DrgPool5Note,
        binding: [u8; 32],
    ) -> Result<Self, String> {
        terms.validate().map_err(|e| format!("invalid ShieldedCoReceiptTerms: {e:?}"))?;
        let order_note = terms.initial_note(fill_secret, order_salt);
        Ok(Self {
            mode,
            tier,
            pool_root,
            pool_scope,
            tx_asset_id: terms.sell_mint,
            inputs,
            outputs: [order_note, change_note, fee_note],
            pub_out: 0,
            reveal_pub_asset_when_zero: false,
            binding,
        })
    }

    /// Reserve exactly the full tick budget under the registered D2/D12
    /// PayWord settlement profile. Independently verify deployment and owners.
    #[allow(clippy::too_many_arguments)]
    pub fn fund_registered_payword_channel(
        mode: Pool5DepthMode,
        tier: SolanaSecurityTier,
        pool_root: [u8; 32],
        pool_scope: [u8; 32],
        asset_id: [u8; 32],
        inputs: [Pool5VaultInput; 2],
        pw_terms: &Pool5PayWordChannelTerms,
        chan_secret: &[u8; 32],
        channel_salt: [u8; 24],
        change_note: DrgPool5Note,
        fee_note: DrgPool5Note,
        binding: [u8; 32],
    ) -> Result<Self, String> {
        let amount = pw_terms.registered_amount().map_err(|e| format!("PayWord funding: {e:?}"))?;
        Ok(Self::fund_payword_channel(
            mode, tier, pool_root, pool_scope, asset_id, inputs, amount, pw_terms,
            chan_secret, channel_salt, change_note, fee_note, binding,
        ))
    }

    /// Generic channel-note builder. It does not validate a settlement
    /// circuit's tick cap or the supplied amount. Use
    /// [`Self::fund_registered_payword_channel`] for the registered profile.
    #[allow(clippy::too_many_arguments)]
    pub fn fund_payword_channel(
        mode: Pool5DepthMode,
        tier: SolanaSecurityTier,
        pool_root: [u8; 32],
        pool_scope: [u8; 32],
        asset_id: [u8; 32],
        inputs: [Pool5VaultInput; 2],
        channel_amount: u64,
        pw_terms: &Pool5PayWordChannelTerms,
        chan_secret: &[u8; 32],
        channel_salt: [u8; 24],
        change_note: DrgPool5Note,
        fee_note: DrgPool5Note,
        binding: [u8; 32],
    ) -> Self {
        let channel_note = pw_terms.channel_note(asset_id, channel_amount, chan_secret, channel_salt);
        Self {
            mode,
            tier,
            pool_root,
            pool_scope,
            tx_asset_id: asset_id,
            inputs,
            outputs: [channel_note, change_note, fee_note],
            pub_out: 0,
            reveal_pub_asset_when_zero: false,
            binding,
        }
    }
}

/// Verified `DRGPOOL5` `dsig-solana-wire` HVZK proof bundle ready for Solana `PQVERF02` staged /
/// ephemeral verification (`OP_INIT_STAGE` -> `OP_WRITE_STAGE` -> `OP_FREEZE_STAGE` ->
/// `OP_VERIFY_CRANK` -> `OP_FINALIZE_EPHEMERAL_CLOSE` + `SPEND_POOL5_PRIVATE`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pool5ProofBundle {
    pub mode: Pool5DepthMode,
    pub tier: SolanaSecurityTier,
    pub statement: Pool5SpendPublic,
    pub vk_digest: [u8; 32],
    pub statements_root: [u8; 32],
    pub proof_bytes: Vec<u8>,
}

impl Pool5ProofBundle {
    /// Convert into a `dsig_solana_wire::prover::ProvedSlab` for direct SDK/verifier interoperability.
    pub fn to_proved_slab(&self) -> ProvedSlab {
        ProvedSlab {
            proof_bytes: self.proof_bytes.clone(),
            vk_digest: self.vk_digest,
            statements_root: self.statements_root,
            batch_count: 1,
            security_tier: self.tier.tag(),
        }
    }

    /// Verify this proof bundle locally against the pinned Lean-emitted `pool5SpendWprg` VK while
    /// enforcing `self.tier >= min_tier` (refusing any `Everyday80 -> Standard128` downgrade!).
    pub fn verify(&self, min_tier: SolanaSecurityTier) -> Result<SolanaSecurityTier, String> {
        verify_pool5_proof(
            self.mode,
            &self.statement,
            self.tier,
            min_tier,
            &self.proof_bytes,
        )
    }
}

/// Zeroizing WASM linear-memory vault handle wrapping [`FaceIdPrfCustody`] for `DRGPOOL5` &
/// `ShieldedCoReceipt` operations. Never exposes `sk_spend`, `nk_view`, or `dk_mlkem1024`.
pub struct WasmPool5Vault {
    custody: FaceIdPrfCustody,
    guardian_policy_root: [u8; 32],
}

impl WasmPool5Vault {
    /// Unlock a zeroizing `DRGPOOL5` vault from a 32-byte `WebAuthn prf` output and an optional
    /// `(t, N)` vendor-diverse [`GuardianPolicy`].
    pub fn open(
        prf_secret: [u8; 32],
        guardian_policy: Option<&GuardianPolicy>,
    ) -> Result<Self, String> {
        let guard_root = match guardian_policy {
            Some(p) => p.policy_root().map_err(|e| format!("{e:?}"))?,
            None => [0u8; 32],
        };
        Self::open_with_policy_root(prf_secret, guard_root)
    }

    /// Unlock a zeroizing `DRGPOOL5` vault from a 32-byte `WebAuthn prf` output and an already
    /// computed `32 B` `guardian_policy_root` (`[0u8; 32]` if none).
    pub fn open_with_policy_root(
        prf_secret: [u8; 32],
        guardian_policy_root: [u8; 32],
    ) -> Result<Self, String> {
        let custody =
            FaceIdPrfCustody::from_prf_secret(prf_secret).map_err(|e| format!("{e:?}"))?;
        Ok(Self {
            custody,
            guardian_policy_root,
        })
    }

    /// Public wallet descriptor (`pk_prf`, `guardian_policy_root`, `owner_root`,
    /// `receive_precommit`, `dir_id`, `ek_1024`). Contains ZERO secret material.
    pub fn descriptor(&self) -> Pool5WalletDescriptor {
        let owner_root = self.owner_root();
        Pool5WalletDescriptor {
            pk_prf: self.custody.pk_prf(),
            guardian_policy_root: self.guardian_policy_root,
            owner_root,
            receive_precommit: owner_root,
            dir_id: self.custody.dir_id(),
            ek_1024: *self.custody.mlkem1024_encapsulation_key(),
        }
    }

    /// Public directory entry `(dir_id, pk_prf, ek_1024)` for on-chain/DA publication.
    pub fn directory_entry(&self) -> PrfDirectoryEntry {
        self.custody.directory_entry()
    }

    /// Two-branch `DRGPOOL5` `owner_root = TurboSHAKE256("DRGOWN/v1" || pk_prf || guardian_policy_root)`.
    #[inline]
    pub fn owner_root(&self) -> [u8; 32] {
        self.custody.owner_root(&self.guardian_policy_root)
    }

    #[cfg(feature = "evm-proof")]
    fn fill_evm_credentials(
        &self,
        witness: &mut dreggference_wire::pool5_joinsplit_evm::Pool5JoinSplitEvmWitness,
    ) {
        for input in &mut witness.inputs {
            input.sk_spend = *self.custody.sk_spend();
            input.guardian_policy_root = self.guardian_policy_root;
        }
    }

    /// Preview the public statement of a depth-16 EVM payment before consenting
    /// to a quote. The statement includes both nullifiers, including the dummy
    /// if present. No proof, credentials or witness trace leave the vault.
    #[cfg(feature = "evm-proof")]
    pub fn preview_evm_joinsplit(
        &self,
        mut witness: dreggference_wire::pool5_joinsplit_evm::Pool5JoinSplitEvmWitness,
    ) -> Result<dreggference_wire::pool5_joinsplit_evm::Pool5JoinSplitEvmPublic, String> {
        self.fill_evm_credentials(&mut witness);
        let (statement, _, _) = witness.build_quarter_trace().map_err(|e| format!("{e:?}"))?;
        Ok(statement)
    }

    /// Fill both input credentials inside the vault and self-check the native EVM
    /// statement before releasing it. Input credentials are wiped by Drop.
    #[cfg(feature = "evm-proof")]
    pub fn prove_evm_joinsplit(
        &self,
        mut witness: dreggference_wire::pool5_joinsplit_evm::Pool5JoinSplitEvmWitness,
        schedule: dreggference_wire::evm_joinsplit::Schedule,
        entropy: [u8; 32],
    ) -> Result<(dreggference_wire::pool5_joinsplit_evm::Pool5JoinSplitEvmPublic, Vec<u8>), String> {
        use dreggference_wire::evm_joinsplit::{prove_with_entropy, verify_with_schedule};
        self.fill_evm_credentials(&mut witness);
        let (statement, proof) = prove_with_entropy(&witness, schedule, entropy)?;
        if !verify_with_schedule(&statement, &proof, schedule) {
            return Err("EVM JoinSplit self-check failed".into());
        }
        Ok((statement, proof))
    }

    /// Local research protocol. Keep the credentials inside custody just
    /// as for the ordinary proof and verify before releasing any bytes.
    #[cfg(feature = "evm-row-lab")]
    pub fn prove_evm_row_lab(
        &self,
        mut witness: dreggference_wire::pool5_joinsplit_evm::Pool5JoinSplitEvmWitness,
        schedule: dreggference_wire::evm_joinsplit::Schedule,
        entropy: [u8; 32],
    ) -> Result<(dreggference_wire::pool5_joinsplit_evm::Pool5JoinSplitEvmPublic, Vec<u8>), String> {
        self.fill_evm_credentials(&mut witness);
        dreggference_wire::evm_joinsplit::prove_row_lab(&witness, schedule, entropy)
    }

    /// Shielded `receive_precommit` committed on `ShieldedCoReceipt` / `PayWord` proceeds notes.
    #[inline]
    pub fn receive_precommit(&self) -> [u8; 32] {
        self.owner_root()
    }

    /// Derive an isolated `32 B` per-note selective audit viewing key scoped strictly to `note_cm`.
    pub fn derive_note_viewing_key(&self, note_cm: &[u8; 32]) -> Zeroizing<[u8; 32]> {
        self.custody.derive_note_viewing_key(note_cm)
    }

    /// Export a domain-separated read-only [`ScopedViewingKey`] (`vk_audit`, derived under
    /// `"DRGPOOL5/VIEW-AUDIT/v1"`) for an auditor or tax tool without ever exposing `sk_spend`
    /// or `nk_view` outside WASM linear memory.
    pub fn export_scoped_viewing_key(
        &self,
        scope: ViewingKeyScope,
    ) -> Result<ScopedViewingKey, String> {
        self.custody
            .derive_scoped_viewing_key(scope)
            .map_err(|e| format!("{e:?}"))
    }

    /// Prove a `2-in / 2-out` gasless `DRGPOOL5` `JoinSplit` (in-circuit `relayer_fee` +
    /// `relayer_recipient_binding` + random-nullifier dummy padding + optional typed `out_note0`
    /// `app_tag` + `DRGLINK/BUS/v1` PoI commitments) inside WASM linear memory without exporting
    /// `sk_spend`.
    #[allow(clippy::too_many_arguments)]
    pub fn prove_joinsplit(
        &self,
        mode: Pool5DepthMode,
        tier: SolanaSecurityTier,
        pool_root: [u8; 32],
        pool_scope: [u8; 32],
        tx_asset_id: [u8; 32],
        inputs: [Pool5VaultInput; 2],
        bus_salts: [[u8; 32]; 2],
        out_note0: DrgPool5Note,
        out_note1: DrgPool5Note,
        relayer_terms: Pool5JoinSplitRelayerTerms,
        entropy: &[u8; 32],
    ) -> Result<(Pool5JoinSplitPublic, [DrgPool5Note; 2], ProvedSlab), String> {
        self.prove_joinsplit_for(
            JoinSplitTarget::Host, mode, tier, pool_root, pool_scope, tx_asset_id,
            inputs, bus_salts, out_note0, out_note1, relayer_terms, entropy,
        )
    }

    /// As `prove_joinsplit`, using the verification key policy of the destination.
    #[allow(clippy::too_many_arguments)]
    pub fn prove_joinsplit_for(
        &self,
        target: JoinSplitTarget,
        mode: Pool5DepthMode,
        tier: SolanaSecurityTier,
        pool_root: [u8; 32],
        pool_scope: [u8; 32],
        tx_asset_id: [u8; 32],
        inputs: [Pool5VaultInput; 2],
        bus_salts: [[u8; 32]; 2],
        out_note0: DrgPool5Note,
        out_note1: DrgPool5Note,
        relayer_terms: Pool5JoinSplitRelayerTerms,
        entropy: &[u8; 32],
    ) -> Result<(Pool5JoinSplitPublic, [DrgPool5Note; 2], ProvedSlab), String> {
        if target == JoinSplitTarget::Solana
            && !matches!(tier, SolanaSecurityTier::Everyday80 | SolanaSecurityTier::Standard128)
        {
            return Err("Unsupported Solana JoinSplit tier".into());
        }
        let sk = *self.custody.sk_spend();
        let guard = self.guardian_policy_root;
        let js_inputs = [
            Pool5JoinSplitInput {
                is_dummy: inputs[0].is_dummy,
                sk_spend: sk,
                guardian_policy_root: guard,
                note: inputs[0].note,
                leaf_idx: inputs[0].leaf_idx,
                path: inputs[0].path.clone(),
                bus_salt: bus_salts[0],
            },
            Pool5JoinSplitInput {
                is_dummy: inputs[1].is_dummy,
                sk_spend: sk,
                guardian_policy_root: guard,
                note: inputs[1].note,
                leaf_idx: inputs[1].leaf_idx,
                path: inputs[1].path.clone(),
                bus_salt: bus_salts[1],
            },
        ];
        let wit = Pool5JoinSplitWitness {
            depth: mode.depth(),
            pool_root,
            pool_scope,
            tx_asset_id,
            inputs: js_inputs,
            out_note0,
            out_note1,
            relayer_terms,
        };
        if ct_eq_32(entropy, &[0u8; 32]) {
            return Err("JoinSplit proving entropy must be non-zero".into());
        }
        if target == JoinSplitTarget::Solana {
            // The form Solana pools register (banked); proves and checks against that key.
            return dreggference_wire::pool5_joinsplit::prove_pool5_joinsplit_sbf(
                &wit,
                dreggference_wire::pool5_joinsplit::POOL5_JOINSPLIT_SOLANA_FORM,
                tier,
                entropy,
            )
            .map_err(|e| format!("{e:?}"));
        }
        let (stmt, out_notes, mut trace) =
            synthesize_pool5_joinsplit_witness(&wit).map_err(|e| format!("{e:?}"))?;
        let (vk_payload, vk_digest) = pool5_joinsplit_vk(mode);
        let pub_raw = stmt.public_words();
        let mut pub_words = [(0u16, 0u64); POOL5_JOINSPLIT_PUB_WORDS];
        for (i, &w) in pub_raw.iter().enumerate() {
            pub_words[i] = (i as u16, w);
        }
        let proved = prove_solana_slab_with_tier(vk_payload, &trace, &pub_words, tier, entropy);
        trace.zeroize();
        if proved.vk_digest != *vk_digest || proved.statements_root != stmt.statements_root() {
            return Err("JoinSplit VK digest or statements_root mismatch".into());
        }
        verify_solana_slab_host_min_tier(vk_payload, &proved, tier)
            .map_err(|e| format!("JoinSplit local self-verification failed: {e:?}"))?;
        Ok((stmt, out_notes, proved))
    }

    /// Encrypt and authenticate (`DRGHINT2` Encrypt-then-MAC, `88 B`) a `32 B` self-recovery
    /// action hint bound to `note_cm` using 16 bytes of non-zero host/OS nonce entropy (`M2`).
    pub fn seal_action_hint_with_nonce(
        &self,
        note_cm: &[u8; 32],
        hint_payload: &[u8; 32],
        nonce: &[u8; ACTION_HINT_NONCE_BYTES],
    ) -> Result<[u8; ACTION_HINT_SEALED_LEN], String> {
        self.custody
            .seal_action_hint_with_nonce(note_cm, hint_payload, nonce)
            .map_err(|e| format!("{e:?}"))
    }

    /// Encrypt and authenticate (`DRGHINT2`, `88 B`) a `32 B` self-recovery action hint using OS CSPRNG.
    pub fn seal_action_hint(
        &self,
        note_cm: &[u8; 32],
        hint_payload: &[u8; 32],
    ) -> Result<[u8; ACTION_HINT_SEALED_LEN], String> {
        self.custody
            .seal_action_hint(note_cm, hint_payload)
            .map_err(|e| format!("{e:?}"))
    }

    /// Verify MAC and recover a `32 B` self-recovery action hint bound to `note_cm` (`M2`).
    pub fn open_action_hint(
        &self,
        note_cm: &[u8; 32],
        sealed_hint: &[u8; ACTION_HINT_SEALED_LEN],
    ) -> Result<Zeroizing<[u8; 32]>, String> {
        self.custody
            .open_action_hint(note_cm, sealed_hint)
            .map_err(|e| format!("{e:?}"))
    }

    /// Compute the deployment-bound `111 B` single-block `DRGPOOL5` nullifier for one of this
    /// vault's notes strictly inside WASM linear memory without exporting `sk_spend`.
    pub fn compute_nullifier(
        &self,
        note_cm: &[u8; 32],
        leaf_idx: u64,
        pool_scope: &[u8; 32],
    ) -> [u8; 32] {
        pool5_nullifier(self.custody.sk_spend(), note_cm, leaf_idx, pool_scope)
    }

    /// Scan one ordered output pair against a trusted append and snapshot.
    /// The caller authenticates the event and root in the correct domain.
    /// This verifies both inclusions before exposing a position or nullifier.
    #[allow(clippy::too_many_arguments)]
    pub fn scan_pool5_joinsplit_memos(
        &self,
        pool_scope: &[u8; 32],
        tree: u8,
        root: &[u8; 32],
        first_index: u64,
        commitments: &[[u8; 32]; 2],
        paths: [&[QuadStep]; 2],
        memo_hash: &[u8; 32],
        envelopes: [&[u8]; 2],
    ) -> Result<Vec<DiscoveredPool5Note>, String> {
        let opened = dreggference_wire::pool5_discovery::open_v3_pair(
            pool_scope, tree, root, first_index, commitments, paths, memo_hash, envelopes,
            |raw| self.custody.open_note_discovery(&NoteDiscoveryEnvelope::decode(raw).ok()?).ok(),
        )?;
        let owner = self.owner_root();
        Ok(opened.into_iter()
            .filter(|(_, _, note)| ct_eq_32(&note.owner_root, &owner))
            .map(|(memo_index, leaf_idx, note)| {
                let commitment = commitments[memo_index];
                DiscoveredPool5Note {
                    memo_index,
                    note,
                    leaf_idx,
                    commitment,
                    nullifier: pool5_nullifier(self.custody.sk_spend(), &commitment, leaf_idx, pool_scope),
                    app_metadata: Vec::new(),
                }
            })
            .collect())
    }

    /// Batch-scan serialized `DRGDISC2` `512 B`-padded `ML-KEM-1024` note-discovery envelopes:
    /// 1. Fast-skips `99.9985%` of foreign envelopes via the unlinkable 16-bit ephemeral FMD hint
    ///    tag `compute_ephemeral_hint_tag(&my_dir_id, &kem_ct)` (`0` KEM work on non-matching hints!).
    /// 2. Decapsulates + verifies the `32 B` keyed `TurboSHAKE256` MAC tag + canonical `512 B` padding.
    /// 3. Decodes the `135 B` [`DrgPool5Note`] + `leaf_idx` + optional `app_metadata`, and verifies
    ///    ownership (either `note.owner_root == my_owner_root` for standard/PayWord notes, or
    ///    `ShieldedCoReceiptTerms(280 B) || fill_secret(32 B)` binding `note.owner_root` for active
    ///    `ShieldedCoReceipt` orders).
    /// 4. Computes each discovered note's exact `135 B` `commitment()` and canonical `111 B` `nullifier`.
    pub fn scan_pool5_discovery_memos(
        &self,
        pool_scope: &[u8; 32],
        envelopes: &[&[u8]],
    ) -> Vec<DiscoveredPool5Note> {
        let my_dir_id = self.custody.dir_id();
        let my_owner_root = self.owner_root();
        let mut discovered = Vec::new();
        let mut seen_notes: std::collections::BTreeSet<(u64, [u8; 32], [u8; 32])> =
            std::collections::BTreeSet::new();
        for (memo_index, raw) in envelopes.iter().enumerate() {
            // Fast-path ephemeral FMD hint pre-filter before full decoding or ML-KEM-1024 decapsulation.
            if raw.len() < NoteDiscoveryEnvelope::HEADER_BYTES || &raw[0..8] != NOTE_DISCOVERY_MAGIC {
                continue;
            }
            let hint_tag = [raw[8], raw[9]];
            let kem_ct: &[u8; MLKEM1024_CT_BYTES] = match raw[10..10 + MLKEM1024_CT_BYTES].try_into() {
                Ok(s) => s,
                Err(_) => continue,
            };
            let expected_hint = compute_ephemeral_hint_tag(&my_dir_id, kem_ct);
            if ((hint_tag[0] ^ expected_hint[0]) | (hint_tag[1] ^ expected_hint[1])) != 0 {
                continue;
            }
            let Ok(env) = NoteDiscoveryEnvelope::decode(raw) else {
                continue;
            };
            let Ok(pt) = self.custody.open_note_discovery(&env) else {
                continue;
            };
            let Ok((memo_scope, memo)) = Pool5DiscoveryMemo::decode_with_scope(&pt) else {
                continue;
            };
            if let Some(bound_scope) = memo_scope {
                if !ct_eq_32(&bound_scope, pool_scope) {
                    continue;
                }
            }
            let commitment = memo.note.commitment();
            let nullifier = if ct_eq_32(&memo.note.owner_root, &my_owner_root) {
                pool5_nullifier(self.custody.sk_spend(), &commitment, memo.leaf_idx, pool_scope)
            } else if memo.app_metadata.len() == ShieldedCoReceiptTerms::LEN + 32 {
                let Some(terms) =
                    ShieldedCoReceiptTerms::decode(&memo.app_metadata[..ShieldedCoReceiptTerms::LEN])
                else {
                    continue;
                };
                let fill_secret: [u8; 32] = memo.app_metadata[ShieldedCoReceiptTerms::LEN..]
                    .try_into()
                    .unwrap();
                if !ct_eq_32(&terms.owner_root, &my_owner_root)
                    || !ct_eq_32(&memo.note.app_tag, &terms.app_tag())
                    || !ct_eq_32(&memo.note.owner_root, &terms.note_owner_root(&fill_secret))
                {
                    continue;
                }
                let fill_key = coreceipt_fill_key(&memo.note.app_tag, &fill_secret);
                pool5_nullifier(&fill_key, &commitment, memo.leaf_idx, pool_scope)
            } else {
                continue;
            };
            if !seen_notes.insert((memo.leaf_idx, commitment, nullifier)) {
                continue;
            }
            discovered.push(DiscoveredPool5Note {
                memo_index,
                note: memo.note,
                leaf_idx: memo.leaf_idx,
                commitment,
                nullifier,
                app_metadata: memo.app_metadata,
            });
        }
        discovered
    }

    /// Synthesize the exact `pool5SpendWprg` witness (`11,982` words for `d = 12`, `5,082` words
    /// for `d = 2`) using this vault's in-memory `sk_spend`, generate the `dsig-solana-wire` HVZK
    /// proof bytes (`Everyday80` or `Standard128`), locally verify the proof before returning, and
    /// zeroize the witness trace.
    pub fn prove_spend(
        &self,
        req: &Pool5SpendRequest,
        entropy: &[u8; 32],
    ) -> Result<Pool5ProofBundle, String> {
        let sk = *self.custody.sk_spend();
        let mut wit = Pool5SpendWitness {
            depth: req.mode.depth(),
            pool_root: req.pool_root,
            pool_scope: req.pool_scope,
            tx_asset_id: req.tx_asset_id,
            in_notes: [
                Pool5InputWitness {
                    note: req.inputs[0].note,
                    is_dummy: req.inputs[0].is_dummy,
                    leaf_idx: req.inputs[0].leaf_idx,
                    sk_spend: sk,
                    guardian_policy_root: self.guardian_policy_root,
                    path: req.inputs[0].path.clone(),
                },
                Pool5InputWitness {
                    note: req.inputs[1].note,
                    is_dummy: req.inputs[1].is_dummy,
                    leaf_idx: req.inputs[1].leaf_idx,
                    sk_spend: sk,
                    guardian_policy_root: self.guardian_policy_root,
                    path: req.inputs[1].path.clone(),
                },
            ],
            out_notes: req.outputs,
            pub_out: req.pub_out,
            reveal_pub_asset_when_zero: req.reveal_pub_asset_when_zero,
            binding: req.binding,
        };
        let res = prove_pool5_witness(req.mode, req.tier, &wit, entropy);
        wit.in_notes[0].sk_spend.zeroize();
        wit.in_notes[1].sk_spend.zeroize();
        res
    }
}

/// Synthesize the exact `pool5SpendWprg` witness trace from an explicit [`Pool5SpendWitness`],
/// generate a `dsig-solana-wire` HVZK proof (`Everyday80` or `Standard128`), locally self-verify
/// it against the pinned Lean-emitted VK, and zeroize the witness trace before returning.
pub fn prove_pool5_witness(
    mode: Pool5DepthMode,
    tier: SolanaSecurityTier,
    wit: &Pool5SpendWitness,
    entropy: &[u8; 32],
) -> Result<Pool5ProofBundle, String> {
    if ct_eq_32(entropy, &[0u8; 32]) {
        return Err("prover entropy must be non-zero (supply 32 bytes from crypto.getRandomValues)".into());
    }
    if wit.depth != mode.depth() {
        return Err(format!(
            "Pool5SpendWitness depth {} does not match selected mode depth {}",
            wit.depth,
            mode.depth()
        ));
    }
    let (statement, mut trace) = wit
        .build_statement_and_trace()
        .map_err(|e| format!("DRGPOOL5 witness validation failed: {e:?}"))?;
    if trace.len() != mode.expected_words() {
        trace.zeroize();
        return Err(format!(
            "unexpected trace word count {} != {}",
            trace.len(),
            mode.expected_words()
        ));
    }

    let (vk_payload, vk_digest) = pool5_spend_vk(mode);
    let pub_words_raw = statement.public_words();
    let mut pub_words: [(u16, u64); POOL5_SPEND_PUB_WORDS] = [(0, 0); POOL5_SPEND_PUB_WORDS];
    for (i, &w) in pub_words_raw.iter().enumerate() {
        pub_words[i] = (i as u16, w);
    }

    let proved = prove_solana_slab_with_tier(vk_payload, &trace, &pub_words, tier, entropy);
    trace.zeroize();

    if proved.vk_digest != *vk_digest {
        return Err("internal VK digest mismatch".into());
    }
    let expected_stmts_root = statement.statements_root();
    if proved.statements_root != expected_stmts_root {
        return Err("statement statements_root mismatch against Pool5SpendPublic".into());
    }

    // Local self-verification before submission!
    verify_solana_slab_host_min_tier(vk_payload, &proved, tier)
        .map_err(|code| format!("local DRGPOOL5 proof self-verification failed (err={code})"))?;

    Ok(Pool5ProofBundle {
        mode,
        tier,
        statement,
        vk_digest: proved.vk_digest,
        statements_root: proved.statements_root,
        proof_bytes: proved.proof_bytes,
    })
}

/// Verify a serialized `DRGPOOL5` `dsig-solana-wire` proof against `statement` and the pinned
/// Lean-emitted `pool5SpendWprg` VK for `mode`, enforcing `tier >= min_tier` (refusing any
/// `Everyday80 -> Standard128` downgrade!).
pub fn verify_pool5_proof(
    mode: Pool5DepthMode,
    statement: &Pool5SpendPublic,
    tier: SolanaSecurityTier,
    min_tier: SolanaSecurityTier,
    proof_bytes: &[u8],
) -> Result<SolanaSecurityTier, String> {
    if !tier.satisfies(min_tier) {
        return Err(format!(
            "DRGPOOL5 tier downgrade refused (err={ERR_TIER_DOWNGRADE}): got {tier:?}, require >= {min_tier:?}"
        ));
    }
    let (vk_payload, vk_digest) = pool5_spend_vk(mode);
    let proved = ProvedSlab {
        proof_bytes: proof_bytes.to_vec(),
        vk_digest: *vk_digest,
        statements_root: statement.statements_root(),
        batch_count: 1,
        security_tier: tier.tag(),
    };
    verify_solana_slab_host_min_tier(vk_payload, &proved, min_tier).map_err(|code| {
        if code == ERR_TIER_DOWNGRADE {
            format!("DRGPOOL5 tier downgrade refused (err={code})")
        } else {
            format!("DRGPOOL5 proof verification rejected (err={code})")
        }
    })
}

/// Decode `depth` packed [`QuadStep`]s (`depth * 97 B`: `[position: u8 | siblings: 3 * 32 B]`).
pub fn decode_quad_path(bytes: &[u8], depth: usize) -> Result<Vec<QuadStep>, String> {
    if bytes.len() != depth * QUAD_STEP_ENCODED_LEN {
        return Err(format!(
            "quad path length {} != {} * {QUAD_STEP_ENCODED_LEN}",
            bytes.len(),
            depth
        ));
    }
    let mut path = Vec::with_capacity(depth);
    for ch in bytes.chunks_exact(QUAD_STEP_ENCODED_LEN) {
        let position = ch[0];
        if position > 3 {
            return Err(format!("invalid 4-ary position {position} (expected 0..=3)"));
        }
        let siblings = [
            ch[1..33].try_into().unwrap(),
            ch[33..65].try_into().unwrap(),
            ch[65..97].try_into().unwrap(),
        ];
        path.push(QuadStep { position, siblings });
    }
    Ok(path)
}

/// Encode a slice of [`QuadStep`]s into `path.len() * 97` packed bytes.
pub fn encode_quad_path(path: &[QuadStep]) -> Vec<u8> {
    let mut out = Vec::with_capacity(path.len() * QUAD_STEP_ENCODED_LEN);
    for s in path {
        out.push(s.position);
        out.extend_from_slice(&s.siblings[0]);
        out.extend_from_slice(&s.siblings[1]);
        out.extend_from_slice(&s.siblings[2]);
    }
    out
}

/// Optional `wasm-bindgen` bindings exposing [`WasmPool5Vault`], `DRGDISC1` note discovery, and
/// `DRGPOOL5` proving/verification directly to JavaScript / TypeScript bundlers when built with
/// `--features wasm-bindgen`.
#[cfg(feature = "wasm-bindgen")]
pub mod bindgen {
    use wasm_bindgen::prelude::*;

    use super::*;

    #[wasm_bindgen]
    pub struct JsPool5Vault {
        inner: WasmPool5Vault,
    }

    #[wasm_bindgen]
    impl JsPool5Vault {
        /// Unlock from a 32-byte `WebAuthn prf` output and a 32-byte `guardian_policy_root`
        /// (`[0; 32]` if none).
        #[wasm_bindgen(constructor)]
        pub fn new(prf_secret: &[u8], guardian_policy_root: &[u8]) -> Result<JsPool5Vault, JsValue> {
            let prf: [u8; 32] = prf_secret
                .try_into()
                .map_err(|_| JsValue::from_str("prf_secret must be 32 bytes"))?;
            let gr: [u8; 32] = guardian_policy_root
                .try_into()
                .map_err(|_| JsValue::from_str("guardian_policy_root must be 32 bytes"))?;
            let inner = WasmPool5Vault::open_with_policy_root(prf, gr)
                .map_err(|e| JsValue::from_str(&e))?;
            Ok(JsPool5Vault { inner })
        }

        /// Encoded `1,728 B` public [`Pool5WalletDescriptor`] (`0` secret material).
        pub fn descriptor_bytes(&self) -> Vec<u8> {
            self.inner.descriptor().encode()
        }

        /// Two-branch `32 B` `owner_root`.
        pub fn owner_root(&self) -> Vec<u8> {
            self.inner.owner_root().to_vec()
        }

        /// Shielded `32 B` `receive_precommit`.
        pub fn receive_precommit(&self) -> Vec<u8> {
            self.inner.receive_precommit().to_vec()
        }

        /// Compute deployment-bound `111 B`-preimage `32 B` nullifier inside WASM linear memory.
        pub fn compute_nullifier(
            &self,
            note_cm: &[u8],
            leaf_idx: u64,
            pool_scope: &[u8],
        ) -> Result<Vec<u8>, JsValue> {
            let cm: [u8; 32] = note_cm
                .try_into()
                .map_err(|_| JsValue::from_str("note_cm must be 32 bytes"))?;
            let scope: [u8; 32] = pool_scope
                .try_into()
                .map_err(|_| JsValue::from_str("pool_scope must be 32 bytes"))?;
            Ok(self.inner.compute_nullifier(&cm, leaf_idx, &scope).to_vec())
        }
    }

    #[wasm_bindgen]
    pub fn seal_pool5_discovery_memo_js(
        recipient_ek_1024: &[u8],
        recipient_dir_id: &[u8],
        note_preimage: &[u8],
        leaf_idx: u64,
        app_metadata: &[u8],
        encaps_seed: &[u8],
    ) -> Result<Vec<u8>, JsValue> {
        let ek: [u8; MLKEM1024_EK_BYTES] = recipient_ek_1024
            .try_into()
            .map_err(|_| JsValue::from_str("ek_1024 must be 1,568 bytes"))?;
        let dir_id: [u8; 32] = recipient_dir_id
            .try_into()
            .map_err(|_| JsValue::from_str("dir_id must be 32 bytes"))?;
        let pre: [u8; POOL5_NOTE_PREIMAGE_LEN] = note_preimage
            .try_into()
            .map_err(|_| JsValue::from_str("note_preimage must be 135 bytes"))?;
        let note = DrgPool5Note::from_preimage(&pre)
            .ok_or_else(|| JsValue::from_str("malformed 135 B DRGPN5 note preimage"))?;
        let seed: [u8; 32] = encaps_seed
            .try_into()
            .map_err(|_| JsValue::from_str("encaps_seed must be 32 bytes"))?;
        seal_pool5_discovery_memo(&ek, &dir_id, &note, leaf_idx, app_metadata, &seed)
            .map_err(|e| JsValue::from_str(&e))
    }

    #[wasm_bindgen]
    pub fn pool5_vk_digest_js(depth: u8) -> Result<Vec<u8>, JsValue> {
        let mode = Pool5DepthMode::from_depth(usize::from(depth))
            .ok_or_else(|| JsValue::from_str("depth must be 2 or 12"))?;
        Ok(pool5_spend_vk_digest(mode).to_vec())
    }
}

#[cfg(feature = "evm-p3")]
impl WasmPool5Vault {
    /// The same compiled program identity used by the S03 router.
    pub fn evm_p3_program() -> [u8; 32] {
        dreggference_p3::transfer_key()
    }

    /// No opening or spend credential is exported. ExitP returns its EVM
    /// body, S03 the tagged envelope. The caller explicitly selects a route.
    pub fn prove_evm_p3(
        &self,
        mut witness: dreggference_p3::Witness,
        entropy: &[u8; 32],
        exit_p: bool,
    ) -> Result<(dreggference_p3::Statement, Vec<u8>), String> {
        use dreggference_p3 as p3;
        self.fill_evm_credentials(&mut witness);
        if exit_p {
            let (statement, packet) = p3::prove_exit(&witness, *entropy)?;
            let body = p3::exit_evm_body(&statement, &packet)?;
            Ok((statement, body))
        } else {
            let (statement, packet) = p3::prove_s03(&witness, entropy).map_err(|error| {
                if error.starts_with("mask rank check refused this packet:") {
                    "Local disclosure check declined this proof"
                } else {
                    "Direct Plonky3 generation failed"
                }
            })?;
            let public = statement.fields().concat().try_into().unwrap();
            p3::verify_s03(&public, &packet)?;
            Ok((statement, packet))
        }
    }
}
