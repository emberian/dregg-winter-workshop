// SPDX-License-Identifier: AGPL-3.0-or-later
//! A shielded account's notes as their owner holds them: the account's key, offers, payments to an address, and what a spend is of.
//! [`super::shielded_amm`] is the account that takes them, and `shielded_spend` proves the spends.
//!
//! The browser wallet (`dreggference/web/wallet-ext`) includes this file, so the notes, the tags and the bindings it shows its user are
//! those a receiver checks. It needs hashes alone, no prover.

use dreggference_wire::pool_spend::{QuadStep, quad_path_root};
use dreggference_wire::pool5::{DrgPool5Note, POOL5_NOTE_PREIMAGE_LEN, POOL5_QUAD_DEPTH, Pool5NoteTree, pool5_nullifier, pool5_owner_root, pool5_pk_prf};
use dsig_binfield::BinZkProfile;
use dsig_field::keccak::{hash_node, shake256_parts, turboshake256};
use dsig_realcrypto::mlkem_diversified::{Address, CT_BYTES, Wallet, encapsulate};
use zeroize::Zeroizing;

use super::step::Root;
use super::{Asset, Digest, Key, NATIVE};
use crate::bushel_host::digest50;

pub type Hash = [u8; 32];

/// `"DRGSWAP/1"` (Lean `termsTagBytes`).
pub const TERMS_TAG: &[u8] = b"DRGSWAP/1";

pub fn words(b: &Hash) -> Root {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

pub fn bytes(w: &Root) -> Hash {
    std::array::from_fn(|i| w[i / 8].to_le_bytes()[i % 8])
}

pub fn hash32(tag: &[u8], parts: &[&[u8]]) -> Hash {
    digest50(tag, parts)[..32].try_into().expect("32 bytes")
}

/// The id of an asset inside a note.
pub fn note_asset(a: Asset) -> Hash {
    bytes(&[a, 0, 0, 0])
}

/// Decode a canonical `DRGPOOL5` note `asset_id` back into its ledger [`Asset`].
/// Returns `None` if any trailing byte (`8..32`) is non-zero.
pub fn asset_of_note(id: &Hash) -> Option<Asset> {
    (id[8..] == [0u8; 24]).then(|| u64::from_le_bytes(id[..8].try_into().expect("8 bytes")))
}

/// Sentinel [`ShieldedKey::asset`] value for a **Unified Multi-Asset Shielded Pool (MASP)**
/// holding SOL (`NATIVE`) + arbitrary bridged SPL / Token-2022 / ERC-20 assets + `DRGRIGHT/v1`
/// sub-assets inside one shared commitment tree and `GlobalNullifiers` anonymity set.
///
/// Cryptographic domain separation (`MASP-4`):
/// - Legacy two-asset accounts (`asset != 0`) commit under [`VK_LEGACY_TAG`]
///   (`b"solana-squared.vk.shielded/v5"`), preserving 100% wire compatibility with existing L1 SBF vaults.
/// - Unified MASP accounts (`asset == 0`) commit under the explicit, disjoint version tag
///   [`VK_MASP_TAG`] (`b"solana-squared.vk.shielded-masp/v1"`), so a legacy native-only
///   `vk.shielded/v5` account can NEVER be reinterpreted as a MASP account and vice versa.
pub const MASP_ASSET: Asset = NATIVE;

/// Domain tag for legacy 2-asset shielded accounts (`asset != 0`).
pub const VK_LEGACY_TAG: &[u8] = b"solana-squared.vk.shielded/v5";

/// Explicit domain-separated version tag for Unified MASP accounts (`asset == MASP_ASSET`).
pub const VK_MASP_TAG: &[u8] = b"solana-squared.vk.shielded-masp/v1";

/// Top-16-bit asset class tag for bridged EVM / ERC-20 tokens (`0x4552`, `"ER"`), unconditionally
/// disjoint from native SOL (`0x0000`), bridged Solana SPL/Token-2022 (`L1_CLASS = 0x351D`), and
/// `DRGRIGHT/v1` sub-assets (bit 63 = `1`).
pub const ERC20_CLASS: u64 = 0x4552;

/// Derive a domain-separated [`Asset`] ID for a bridged ERC-20 contract on `chain_id`, hashing the
/// full `(chain_id, 20-byte contract)` so two distinct contracts with identical low 64 bits never alias.
pub fn erc20_asset(chain_id: u64, contract: &[u8; 20]) -> Asset {
    let h = hash32(b"DRG-ERC20/v1", &[&chain_id.to_le_bytes(), contract]);
    let lo = u64::from_le_bytes(h[..8].try_into().expect("8 bytes"));
    (lo & 0xffff_ffff_ffff) | (ERC20_CLASS << 48)
}

/// Whether `a` belongs to the bridged ERC-20 asset class (`ERC20_CLASS = 0x4552`).
pub fn is_erc20_asset(a: Asset) -> bool {
    (a >> 48) == ERC20_CLASS
}

// --- The account ---

/// What a shielded account is under.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShieldedKey {
    /// The one asset beside lamports.
    pub asset: Asset,
    /// The account of the public pool it trades with.
    pub pool: Key,
    /// What rounding may leave of lamports and of the asset in one swap. It stays in the account's port and is nobody's.
    pub slack: [u64; 2],
    /// The least lamports and the least tokens a swap trades with the pool: the price of a few units is all rounding (Lean
    /// `tooth_price_of_a_dust_order`), and what the batch's proposer takes weighs on it.
    pub floor: u64,
    /// Slots of a nullifier epoch (`super::routed_nullifiers`).
    pub epoch_slots: u64,
    /// How a note leaves once the ledger has ended. `None`: the key names no verifier, and no note of the account leaves a frozen vault by a proof
    /// (`dsig_solana_wire::note_out` reads a way out among the key's parts). The ledger cannot see Solana, so no genesis refuses such a key: a holder's
    /// wallet is where it shows.
    pub out: Option<WayOut>,
}

/// How a note leaves an account whose ledger has ended and whose vault on Solana is frozen: its owner shows the vault a spend, proved for
/// the slab verifier there (`dsig_solana_wire::note_out`, Lean `PanZk.Zkvm.ShieldedFrozenExit`). The vault reads these from the key, and takes
/// no other program's word. Whoever holds notes under a key checks them: the program is the verifier, and the digest is the spend circuit's
/// ([`SPEND_KEY_SBF`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WayOut {
    /// The address of the verifier program.
    pub verifier: Hash,
    /// The digest that program seals the spend circuit's key under.
    pub key: Hash,
    /// The least tier of a proof, by the verifier's number: 1 for `Everyday80`, 2 for `Standard128`.
    pub tier: u8,
    /// Every leg is shown the vault as well and not the last alone, for it settles by proofs and takes nobody's word (`dsig_solana_wire::claim_run::shielded`). Then spends and
    /// clearings are proved for the verifier program, and the key names the circuits as that program has them.
    pub legs: bool,
}

/// Initial and maximum Merkle depth of every shielded account's global dynamic-depth sorted-gap
/// nullifier tree (Lean `PanZk.Pool.GlobalNullifiers`, `dsig_solana_wire::note_out`).
/// Starts at `2^16 = 65,536` leaves and doubles automatically in `O(1)` up to `2^40` leaves
/// (`1,099,511,627,775` nullifiers) without changing the account's key.
pub const NULLIFIER_START_DEPTH: usize = 16;
pub const NULLIFIER_MAX_DEPTH: usize = 40;

/// How far, in units of what it asked for, the rate may be past the limit of an intent of which something is not filled (Lean `near`).
pub const NEAR: u64 = 1 << 12;
/// In parts of 10,000, how much less than the account's own price those are paid at most who give what the pool gives (Lean `Priced`): the
/// two directions meet between what the pool asks and what it pays.
pub const SPREAD: u64 = 300;

/// The digests of the circuits of a spend and of a clearing, for who holds neither circuit. The tests of `prover-wasm` and of `shielded_amm` hold these,
/// [`SPEND_KEY_SBF`] and [`CLEAR_KEY_SBF`] against the circuits.
pub const CIRCUITS: [Digest; 2] = [
    [
        0xfe, 0x0a, 0xd5, 0x38, 0x3a, 0x72, 0x78, 0x71, 0x40, 0x00, 0x19, 0xb9, 0x72, 0x1c, 0x29, 0x40, 0x4b,
        0x45, 0xbe, 0x48, 0x6e, 0x96, 0x80, 0x82, 0xa9, 0xf7, 0x1c, 0xa0, 0xb9, 0x7e, 0x6c, 0x26, 0x2d, 0x89,
        0xa3, 0x26, 0x55, 0xc0, 0x6d, 0xdf, 0xb1, 0x4f, 0x12, 0xe5, 0xa3, 0x60, 0x47, 0x8f, 0x74, 0xdf,
    ],
    [
        0xcc, 0x2c, 0x92, 0x33, 0xac, 0x01, 0x4a, 0xc2, 0xa6, 0x24, 0x16, 0x61, 0x70, 0x9f, 0x54, 0x63, 0x89,
        0x77, 0x91, 0xbf, 0x0e, 0xd2, 0xc1, 0x71, 0x2f, 0x67, 0x11, 0xac, 0xc5, 0x83, 0x9a, 0x9c, 0x2d, 0xae,
        0xf3, 0xce, 0x82, 0x35, 0xb6, 0x37, 0xe1, 0xc5, 0x26, 0x49, 0x19, 0x81, 0x39, 0xd2, 0xab, 0x3b,
    ],
];

impl WayOut {
    /// By the verifier program at `verifier`, under the spend circuit's key, at `tier` or above.
    pub fn by(verifier: Hash, tier: u8) -> Self {
        WayOut { verifier, key: SPEND_KEY_SBF, tier, legs: false }
    }

    /// The same, where every leg is shown the vault.
    pub fn for_legs(self) -> Self {
        WayOut { legs: true, ..self }
    }
}

/// The digest that the slab verifier on Solana seals the spend circuit's key under ([`WayOut::key`]), for who holds no circuit. The tests of
/// `shielded_amm` hold it against the circuit.
pub const SPEND_KEY_SBF: Hash = [
    0x79, 0x95, 0x01, 0x38, 0x63, 0x59, 0x19, 0x51, 0x3c, 0x65, 0x6f, 0xaa, 0x47, 0x0b, 0x91, 0xff, 0x52, 0xbe, 0x1c, 0x9f, 0xde, 0xba, 0x1b, 0x11,
    0xb9, 0xb7, 0xac, 0xd1, 0xfb, 0x14, 0x2e, 0xc9,
];

/// The digest that it seals the key of a clearing of six intents under, `SwapClear.clearKey 6`.
pub const CLEAR_KEY_SBF: Hash = [
    0x11, 0x67, 0xb1, 0xf2, 0x18, 0x13, 0x75, 0x26, 0x4a, 0x1d, 0xd6, 0x13, 0xde, 0x8c, 0xa0, 0x1d, 0xbe, 0xda, 0x0f, 0xda, 0x04, 0x40, 0x7c, 0x1f,
    0x88, 0x8e, 0x1c, 0x0d, 0xce, 0xb4, 0xb8, 0xa2,
];

/// Pinned by the L1 checker and re-derived from the emitted charged settlement in flow_settle.
pub const FLOW_KEY_SBF: Hash = [
    0xac, 0xf2, 0x0a, 0x30, 0x6c, 0xba, 0x4b, 0x89, 0x74, 0xdc, 0x24, 0x58, 0xed, 0x31, 0x2d, 0xf0,
    0x70, 0x9f, 0x17, 0xf6, 0x53, 0x5e, 0x29, 0x62, 0x4b, 0x96, 0x51, 0xa7, 0x57, 0x8d, 0x11, 0x82,
];

/// The digest of the banked `8-to-1` dust consolidation circuit (`PoolBanked.pool5ConsolidateBanked 12`).
/// Verified against `shielded_consolidate::consolidate_circuit().digest50()` by unit tests.
pub const CONSOLIDATE_CIRCUIT: Digest = [
    0xb3, 0x74, 0x87, 0x9e, 0x71, 0x5b, 0x57, 0xfb, 0x45, 0x79, 0x13, 0xbc, 0x20, 0x1a, 0xdd, 0xe9, 0x1a,
    0x4c, 0xf0, 0xbd, 0xe6, 0x2d, 0xae, 0xaa, 0x22, 0x4a, 0xe2, 0xcc, 0xc7, 0x95, 0xfd, 0x02, 0xff, 0xb9,
    0x92, 0x8f, 0xb4, 0xc0, 0x06, 0x7a, 0x98, 0x72, 0xb2, 0x91, 0x7a, 0x44, 0x26, 0x74, 0x02, 0x25,
];

/// Depth-12 banked keys for the two smaller widths, checked against the emitted
/// circuits alongside the legacy eight-slot pin.
pub const CONSOLIDATE_TWO_CIRCUIT: Digest = [
    0x3b, 0x5f, 0x1e, 0x3a, 0x4b, 0x97, 0xd3, 0x45, 0xe9, 0x18, 0x26, 0xfc, 0x53, 0xc8, 0xed, 0xe9, 0xd7,
    0xd7, 0xaf, 0x20, 0x45, 0x0a, 0x90, 0x3a, 0xae, 0x1c, 0x2d, 0x5c, 0xe6, 0x92, 0xba, 0x64, 0x71, 0x60,
    0x5b, 0x44, 0xb4, 0x87, 0x65, 0x5f, 0xad, 0xc0, 0xa8, 0x0f, 0x43, 0x82, 0x47, 0xad, 0x70, 0x2c,
];

pub const CONSOLIDATE_FOUR_CIRCUIT: Digest = [
    0x2f, 0x69, 0x56, 0xc0, 0x41, 0x54, 0x6a, 0x52, 0x9f, 0x7e, 0x96, 0x50, 0x7e, 0xcf, 0xa7, 0x21, 0x8f,
    0x80, 0xdc, 0x91, 0xa6, 0x6b, 0x49, 0xfa, 0x15, 0x89, 0xdd, 0xb2, 0x5f, 0x74, 0x9d, 0xd6, 0x61, 0x5e,
    0x65, 0x60, 0xd8, 0x6e, 0xb9, 0x89, 0x77, 0xe5, 0x1f, 0x44, 0x9c, 0x4f, 0x9f, 0x61, 0x5f, 0x93,
];

/// The digest of a key on Solana where a [`Digest`] is asked for.
pub fn wide_circuit(d: &Hash) -> Digest {
    std::array::from_fn(|i| d.get(i).copied().unwrap_or(0))
}

impl ShieldedKey {
    /// Construct a Unified Multi-Asset Shielded Pool (MASP) key holding SOL + arbitrary
    /// bridged SPL / Token-2022 / ERC-20 assets + `DRGRIGHT/v1` sub-assets in one shared
    /// commitment & `GlobalNullifiers` anonymity set.
    pub fn masp(pool: Key, slack: [u64; 2], floor: u64, epoch_slots: u64, out: Option<WayOut>) -> Self {
        ShieldedKey { asset: MASP_ASSET, pool, slack, floor, epoch_slots, out }
    }

    /// Whether this account is a Unified Multi-Asset Shielded Pool (MASP).
    pub fn is_masp(&self) -> bool {
        self.asset == MASP_ASSET
    }

    /// Whether this shielded account accepts notes of `asset`.
    /// Unified MASP accounts accept every canonical ledger asset; legacy accounts accept
    /// `[NATIVE, self.asset]`.
    pub fn allows_asset(&self, asset: Asset) -> bool {
        self.is_masp() || asset == NATIVE || asset == self.asset
    }

    /// What the key's digest is of, in order, for the digests of the spend circuit and the clearing circuit: those two, the pool, nine words,
    /// and the way out. A frozen vault is shown these (`dsig_solana_wire::note_out::KEY`). Where every leg is shown it, the two circuits are those that the verifier program
    /// has ([`WayOut::legs`]).
    pub fn parts(&self, circuits: [&Digest; 2]) -> [Vec<u8>; 5] {
        let w = [self.asset, self.slack[0], self.slack[1], self.floor, self.epoch_slots, NULLIFIER_START_DEPTH as u64, NULLIFIER_MAX_DEPTH as u64, NEAR, SPREAD]
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .collect();
        let sealed = self.out.map(|o| [&o.key, &CLEAR_KEY_SBF].map(wide_circuit));
        let circuits = sealed.as_ref().filter(|_| self.on_l1()).map_or(circuits, |s| s.each_ref());
        let way = self.out.map_or(Vec::new(), |o| [&o.verifier[..], &o.key, &[o.tier]].concat());
        [circuits[0].to_vec(), circuits[1].to_vec(), self.pool.to_vec(), w, way]
    }

    /// The key's digest, for the digests of the spend circuit and the clearing circuit.
    /// Uses [`VK_MASP_TAG`] (`solana-squared.vk.shielded-masp/v1`) when `self.is_masp()`, and
    /// [`VK_LEGACY_TAG`] (`solana-squared.vk.shielded/v5`) for legacy 2-asset accounts.
    pub fn digest_of(&self, circuits: [&Digest; 2]) -> Digest {
        let tag = if self.is_masp() { VK_MASP_TAG } else { VK_LEGACY_TAG };
        digest50(tag, &self.parts(circuits).each_ref().map(|p| &p[..]))
    }

    /// Whether every leg of the account is shown the vault ([`WayOut::legs`]).
    pub fn on_l1(&self) -> bool {
        self.out.is_some_and(|o| o.legs)
    }

    /// The key's digest, by the circuits' of [`CIRCUITS`].
    pub fn digest(&self) -> Digest {
        self.digest_of(CIRCUITS.each_ref())
    }

    /// The digest by which a [`Job`] names the circuit that spends the account's notes.
    pub fn spend_circuit(&self) -> Digest {
        self.out.filter(|o| o.legs).map_or(CIRCUITS[0], |o| wide_circuit(&o.key))
    }

    /// The original eight-slot consolidation key.
    pub fn consolidate_circuit(&self) -> Digest {
        CONSOLIDATE_CIRCUIT
    }

    /// The banked key matching this job's number of active notes.
    pub fn consolidate_circuit_for(&self, count: usize) -> Option<Digest> {
        use dreggference_wire::pool5::ConsolidateWidth;
        Some(match ConsolidateWidth::for_inputs(count)? {
            ConsolidateWidth::Two => CONSOLIDATE_TWO_CIRCUIT,
            ConsolidateWidth::Four => CONSOLIDATE_FOUR_CIRCUIT,
            ConsolidateWidth::Eight => self.consolidate_circuit(),
        })
    }

    /// The nullifier epoch of a slot.
    pub fn epoch(&self, slot: u64) -> u64 {
        slot / self.epoch_slots.max(1)
    }
}

/// What an account's notes are scoped to: the ledger and the account.
pub fn scope(inst: &Root, address: &Root) -> Hash {
    hash32(b"solana-squared.shielded-scope/v1", &[&bytes(inst), &bytes(address)])
}

/// What a swap's intents are bound to: the account, its key and the last slot they are good in.
pub fn swap_binding(scope: &Hash, key: &Digest, until: u64) -> Hash {
    hash32(b"solana-squared.intent/v1", &[scope, key, &until.to_le_bytes()])
}

/// What a renewal is bound to: the account.
pub fn renew_binding(scope: &Hash) -> Hash {
    hash32(b"solana-squared.shielded-renew/v1", &[scope])
}

/// What an `8-to-1` dust consolidation is bound to: the account.
pub fn consolidate_binding(scope: &Hash) -> Hash {
    hash32(b"solana-squared.shielded-consolidate/v1", &[scope])
}

pub fn exit_binding(scope: &Hash, to: &Root, lamports: u64, fee: u64) -> Hash {
    hash32(b"solana-squared.shielded-exit/v1", &[scope, &bytes(to), &lamports.to_le_bytes(), &fee.to_le_bytes()])
}

/// Domain-separated binding for a non-native asset leaving a frozen MASP vault (`note_out::masp_exit_binding`).
pub fn masp_exit_binding(vault: &Hash, scope: &Hash, to: &Hash, asset: Asset, out: u64) -> Hash {
    hash32(b"solana-squared.masp-frozen-exit/v1", &[vault, scope, to, &asset.to_le_bytes(), &out.to_le_bytes()])
}

/// The salt of a transaction that makes `notes`: whoever pays for them signs its digest.
pub fn shield_salt(notes: &[DrgPool5Note], nonce: u64) -> Root {
    let cms: Vec<Hash> = notes.iter().map(DrgPool5Note::commitment).collect();
    words(&hash32(b"solana-squared.shield/v1", &[cms.as_flattened(), &nonce.to_le_bytes()]))
}

/// What a payment to other accounts of the ledger is bound to: the transaction, which names them, and all that goes out of the notes.
pub fn pay_binding(scope: &Hash, tx: &Root, out: u64) -> Hash {
    hash32(b"solana-squared.shielded-pay/v1", &[scope, &bytes(tx), &out.to_le_bytes()])
}

/// Owner-bound privacy crowd rule for a confidential flow-curve order.
/// Bound cryptographically into `Pool5Spend.binding` via [`flow_order_digest`],
/// so no sequencer, producer, or relay can alter or spoof it.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FlowOrderCrowd {
    /// Default non-public order: counts toward `K = 3` non-public orders and requires
    /// at least 3 non-public orders in the sum. Uses legacy `flow-ciphertext/v1` digest.
    #[default]
    Private = 0,
    /// Owner explicitly consented to trade now even with fewer than 3 non-public orders
    /// ("trade now though the others in the batch may work out your order"). Still counts
    /// as a non-public order and requires at least 2 total orders; opens in a `< 3` non-public
    /// sum only when every other non-public order in the sum also chose `TradeNow`.
    TradeNow = 1,
    /// Standing maker whose terms are public (e.g. `seed-demo --keep`): does not count
    /// toward the non-public order threshold `K = 3`.
    PublicMaker = 2,
}

impl FlowOrderCrowd {
    pub const fn is_default(self) -> bool {
        matches!(self, Self::Private)
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Private => "private",
            Self::TradeNow => "trade_now",
            Self::PublicMaker => "public_maker",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "private" => Some(Self::Private),
            "trade_now" => Some(Self::TradeNow),
            "public_maker" => Some(Self::PublicMaker),
            _ => None,
        }
    }
}

/// What the spend that makes a flow curve's escrow is bound to: the account, the venue, the last slot the order is good in, and its ciphertext (`FlowOrderCiphertext::to_bytes`).
/// So the spend is good for nothing but this order: not for a renewal, which would leave the escrow in the account's tree where nothing spends it.
pub fn flow_order_binding(scope: &Hash, venue_id: &Hash, until: u64, ciphertext_bytes: &[u8]) -> Hash {
    flow_order_binding_with(scope, venue_id, until, ciphertext_bytes, FlowOrderCrowd::Private)
}

/// The same, binding the owner's explicit [`FlowOrderCrowd`] rule into the ciphertext commitment.
pub fn flow_order_binding_with(scope: &Hash, venue_id: &Hash, until: u64, ciphertext_bytes: &[u8], crowd: FlowOrderCrowd) -> Hash {
    flow_order_binding_of(scope, venue_id, until, &flow_order_digest(ciphertext_bytes, crowd))
}

/// Recover the [`FlowOrderCrowd`] bound by `binding` for `(scope, venue_id, until, ciphertext_bytes)`, if valid.
pub fn flow_order_crowd_from_binding(scope: &Hash, venue_id: &Hash, until: u64, ciphertext_bytes: &[u8], binding: &Hash) -> Option<FlowOrderCrowd> {
    [FlowOrderCrowd::Private, FlowOrderCrowd::TradeNow, FlowOrderCrowd::PublicMaker]
        .into_iter()
        .find(|&crowd| flow_order_binding_with(scope, venue_id, until, ciphertext_bytes, crowd) == *binding)
}

/// The same, by the ciphertext's digest: a leg that pays the order names no more of it.
pub fn flow_order_binding_of(scope: &Hash, venue_id: &Hash, until: u64, ciphertext: &Hash) -> Hash {
    hash32(b"solana-squared.flow-order/v2", &[scope, venue_id, &until.to_le_bytes(), ciphertext])
}

/// Domain-separated ciphertext digest binding `crowd` into `solana-squared.flow-order/v2`
/// without altering the L1 `Body::Flow` binding check.
pub fn flow_order_digest(wire: &[u8], crowd: FlowOrderCrowd) -> Hash {
    match crowd {
        FlowOrderCrowd::Private => flow_ciphertext_digest(wire),
        FlowOrderCrowd::TradeNow => hash32(b"solana-squared.flow-ciphertext/v1/trade-now", &[wire]),
        FlowOrderCrowd::PublicMaker => hash32(b"solana-squared.flow-ciphertext/v1/public-maker", &[wire]),
    }
}

pub fn flow_ciphertext_digest(wire: &[u8]) -> Hash {
    hash32(b"solana-squared.flow-ciphertext/v1", &[wire])
}

/// What the settlement of a flow curve's orders is good for: this account.
pub fn flow_settle_binding(scope: &Hash) -> Hash {
    hash32(b"solana-squared.flow-settle/v1", &[scope])
}

/// What a keeperless owner self-settlement proof is bound to: this account (`PanZk.Pool.FlowSelfSettle`).
pub fn flow_self_settle_binding(scope: &Hash) -> Hash {
    hash32(b"solana-squared.flow-self-settle/v1", &[scope])
}

/// What a flow-order ciphertext admission proof is bound to (`PanZk.Pool.FlowOrderAdmission`).
pub fn flow_admit_binding(venue_id: &Hash, escrow_cm: &Hash, digest: &Hash, ciphertext_digest: &Hash) -> Hash {
    hash32(b"solana-squared.flow-admit/v1", &[venue_id, escrow_cm, digest, ciphertext_digest])
}

// --- The escrows that wait for their owners ---

/// Levels of the tree of cleared escrows that nobody has settled: as many as the tree of notes has leaves for, since each becomes notes of it.
pub const PENDING_DEPTH: usize = 2 * POOL5_QUAD_DEPTH;

/// The leaf of an escrow and what its batch cleared at (`FlowClear::to_bytes`).
pub fn pending_leaf(escrow: &Hash, clear: &[u8; 33]) -> Digest {
    digest50(b"solana-squared.flow-waiting/v1", &[escrow, clear])
}

/// The level above `row`, whose missing places have `empty`.
fn pending_above(row: &[Digest], empty: &Digest) -> Vec<Digest> {
    row.chunks(2).map(|p| hash_node(&p[0], p.get(1).unwrap_or(empty))).collect()
}

/// The root over `leaves`, which are in the order of their escrows, and the siblings of the leaf `at`, from the lowest.
fn pending_climb(leaves: &[Digest], at: usize) -> (Digest, Vec<Digest>) {
    let (mut row, mut empty, mut path) = (leaves.to_vec(), [0; 50], Vec::with_capacity(PENDING_DEPTH));
    for level in 0..PENDING_DEPTH {
        path.push(row.get((at >> level) ^ 1).copied().unwrap_or(empty));
        row = pending_above(&row, &empty);
        empty = hash_node(&empty, &empty);
    }
    (row.first().copied().unwrap_or(empty), path)
}

/// The digest of the notes' tree as it grows ([`nullifiers_commitment_of_shown`]'s first 50 bytes): `base` where no escrow waits, and else that and the root of
/// those that do. One escrow is shown of it by [`pending_path`], in as many hashes as the tree is deep.
pub fn pending_growing(base: &Digest, leaves: &[Digest]) -> Digest {
    pending_root(leaves).map_or(*base, |root| digest50(b"solana-squared.flow-pending/v2", &[base, &root]))
}

/// The root of the pending keeperless flow-order tree, or `None` when no escrows wait.
pub fn pending_root(leaves: &[Digest]) -> Option<Digest> {
    (!leaves.is_empty()).then(|| pending_climb(leaves, 0).0)
}

/// The siblings of the leaf `at`, from the lowest.
pub fn pending_path(leaves: &[Digest], at: usize) -> Option<Vec<Digest>> {
    (at < leaves.len()).then(|| pending_climb(leaves, at).1)
}

/// Extract and authenticate the 50-byte `GlobalVerifier` commitment from a shielded account's
/// `shown` bytes (`notes_hex`) against its certified ledger `account` root (`GlobalSync`).
pub fn nullifiers_commitment_of_shown(shown: &[u8], account: &Root) -> Option<Digest> {
    let (growing, rest) = shown.split_at_checked(50)?;
    let (n, rest) = rest.split_first_chunk::<2>()?;
    let (anchors, rest) = rest.split_at_checked(32 * usize::from(u16::from_le_bytes(*n)))?;
    if rest.len() != 66 {
        return None;
    }
    let (depth_b, rest) = rest.split_at(8);
    let (root, next_b) = rest.split_at(50);
    let depth = usize::try_from(u64::from_le_bytes(depth_b.try_into().ok()?)).ok()?;
    let next = u64::from_le_bytes(next_b.try_into().ok()?);
    if !(NULLIFIER_START_DEPTH..=NULLIFIER_MAX_DEPTH).contains(&depth) || next == 0 || next > (1u64 << depth) {
        return None;
    }
    let nullifiers = digest50(b"solana-squared.global-nullifiers/v1", &[depth_b, root, next_b]);
    let root_bytes = bytes(account);
    (digest50(b"solana-squared.shielded/v3", &[growing, anchors, &nullifiers])[..32] == root_bytes)
        .then_some(nullifiers)
}

// --- Notes ---

/// A note and what spends it.
#[derive(Clone, Copy, Debug)]
pub struct Owned {
    pub note: DrgPool5Note,
    pub key: Hash,
    /// The root of the owner's guardian policy.
    pub guard: Hash,
}

/// Who owns the notes that `key` spends.
pub fn owner_of(key: &Hash, guard: &Hash) -> Hash {
    pool5_owner_root(&pool5_pk_prf(key), guard)
}

/// Encrypt a cleared note's amount for the payee who can open its ML-KEM record. The commitment
/// covers the asset, amount, owner and salt, giving distinct notes distinct nonces under this key.
pub fn seal_flow_amount(note: &DrgPool5Note) -> Result<[u8; 24], String> {
    use chacha20poly1305::{KeyInit, XChaCha20Poly1305, aead::{Aead, Payload}};
    let cm = note.commitment();
    let key = Zeroizing::new(hash32(b"solana-squared.flow-amount-key/v1", &[&note.salt]));
    let cipher = XChaCha20Poly1305::new((&*key).into());
    cipher.encrypt(cm.first_chunk::<24>().unwrap().into(), Payload { msg: &note.amount.to_le_bytes(), aad: &cm })
        .map_err(|_| "Flow amount encryption failed.".to_string())?.try_into().map_err(|_| "Invalid flow amount length.".into())
}

/// What a batch pays: who gives `[0]` lamports is paid `[1]` tokens, and who gives `[3]` tokens is paid `[2]` lamports (Lean `SwapClear.Rate`).
pub type Rate = [u64; 4];

/// What an owner asks: `amount` of one asset for at least `least` of the other, or a part of it for the same part. Whoever clears a batch is
/// told it; a receiver is not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Offer {
    /// Gives tokens for lamports; otherwise lamports for tokens.
    pub sell: bool,
    pub amount: u64,
    pub least: u64,
    /// Who the payout note is of.
    pub owner: Hash,
    pub salt_in: [u8; 24],
    pub salt_out: [u8; 24],
}

impl Offer {
    /// `[give, want]` note asset IDs for an arbitrary distinct asset pair `pair = [a, b]`.
    pub fn assets_pair(&self, pair: [Asset; 2]) -> [Hash; 2] {
        let mut a = pair.map(note_asset);
        if self.sell {
            a.reverse();
        }
        a
    }

    /// The intent note for an arbitrary distinct pair `pair = [a, b]` (Lean `Intent.note`).
    pub fn note_for(&self, pair: [Asset; 2]) -> DrgPool5Note {
        let [give, want] = self.assets_pair(pair);
        let mut app_tag = [0; 32];
        turboshake256(&[TERMS_TAG, &self.owner, &self.least.to_le_bytes(), &self.salt_out, &want].concat(), 0x1f, &mut app_tag);
        DrgPool5Note { asset_id: give, amount: self.amount, owner_root: self.owner, app_tag, salt: self.salt_in }
    }

    /// The intent note (Lean `Intent.note`).
    pub fn note(&self, asset: Asset) -> DrgPool5Note {
        self.note_for([NATIVE, asset])
    }

    /// The payout note for an arbitrary pair `pair = [a, b]` (Lean `Intent.payout`).
    pub fn payout_for(&self, pair: [Asset; 2], paid: u64) -> DrgPool5Note {
        DrgPool5Note::standard(self.assets_pair(pair)[1], paid, self.owner, self.salt_out)
    }

    /// The note `paid` is paid by (Lean `Intent.payout`).
    pub fn payout(&self, asset: Asset, paid: u64) -> DrgPool5Note {
        self.payout_for([NATIVE, asset], paid)
    }

    /// The remainder note for an arbitrary pair `pair = [a, b]` when partially filled (Lean `Intent.back`).
    pub fn back_for(&self, pair: [Asset; 2], left: u64) -> DrgPool5Note {
        DrgPool5Note::standard(self.assets_pair(pair)[0], left, self.owner, self.salt_in)
    }

    /// The note of what is left of the offer when it is filled in part (Lean `Intent.back`).
    pub fn back(&self, asset: Asset, left: u64) -> DrgPool5Note {
        self.back_for([NATIVE, asset], left)
    }

    /// What `take` of it is paid (Lean `Rate.pays`).
    pub fn pays(&self, rate: &Rate, take: u64) -> Option<u64> {
        let [a, b, c, d] = rate.map(u128::from);
        let (n, d) = if self.sell { (c, d) } else { (b, a) };
        u64::try_from((u128::from(take) * n).checked_div(d)?).ok()
    }

    /// An offer whose payout note is `payout`. What it is paid and what is left are told in its record by the salts, so the salt of the note
    /// that comes back is made of the payout's: whoever finds the payout finds both ([`NoteRecord::open_swap`]).
    pub fn to(payout: &DrgPool5Note, sell: bool, amount: u64, least: u64) -> Offer {
        Offer { sell, amount, least, owner: payout.owner_root, salt_in: back_salt(&payout.salt), salt_out: payout.salt }
    }
}

/// The salt of what comes back of an offer whose payout has the salt `out`.
pub fn back_salt(out: &[u8; 24]) -> [u8; 24] {
    hash32(b"solana-squared.back-salt/v1", &[out])[..24].try_into().expect("24 bytes")
}

/// What an offer was paid and what is left of it, for its owner and for the nodes that had the offer: under a key made of the payout's salt, which is in no public word
/// and is a term of the offer. So whoever makes or checks the batch reads it, as it reads the offer.
/// Sealing is opening.
pub fn seal_paid(salt_out: &[u8; 24], told: [u8; 16]) -> [u8; 16] {
    let pad = hash32(b"solana-squared.paid/v1", &[salt_out]);
    std::array::from_fn(|i| told[i] ^ pad[i])
}

pub fn told_paid(paid: u64, left: u64) -> [u8; 16] {
    std::array::from_fn(|i| if i < 8 { paid.to_le_bytes()[i] } else { left.to_le_bytes()[i - 8] })
}

// --- Paying a note to an address ---

/// A note paid to a diversified ML-KEM-1024 address: the encapsulation, and the note's asset and amount under its key. The salt is
/// drawn from the key and the owner root is the address's, so whoever decapsulates has the whole note, and checks it against the
/// commitment, which is public.
#[derive(Clone, Debug)]
pub struct NoteRecord {
    pub kem: Box<[u8; CT_BYTES]>,
    pub body: [u8; 40],
    pub cm: Hash,
}

/// The salt and the pad of the body, from the encapsulated key.
fn record_keys(k: &[u8; 32]) -> ([u8; 24], [u8; 40]) {
    let mut out = [0u8; 64];
    shake256_parts(&[b"solana-squared.note-record/v1", k], &mut out);
    (out[..24].try_into().expect("24 bytes"), out[24..].try_into().expect("40 bytes"))
}

/// Pay `amount` of `asset` to `addr`: the note, and the record its owner finds it by. `m` is the payer's fresh randomness.
pub fn pay_to(addr: &Address, asset: Asset, amount: u64, m: &[u8; 32]) -> Result<(DrgPool5Note, NoteRecord), String> {
    pay_of(addr, note_asset(asset), amount, m)
}

/// [`pay_to`], of an asset by its id inside a note.
pub fn pay_of(addr: &Address, asset_id: Hash, amount: u64, m: &[u8; 32]) -> Result<(DrgPool5Note, NoteRecord), String> {
    let (k, kem) = encapsulate(addr, m).map_err(|e| format!("an address: {e:?}"))?;
    let (salt, pad) = record_keys(&k);
    let note = DrgPool5Note::standard(asset_id, amount, addr.owner_root(), salt);
    let mut body = [0u8; 40];
    body[..32].copy_from_slice(&note.asset_id);
    body[32..].copy_from_slice(&amount.to_le_bytes());
    body.iter_mut().zip(pad).for_each(|(b, p)| *b ^= p);
    Ok((note, NoteRecord { kem: Box::new(kem), body, cm: note.commitment() }))
}

impl NoteRecord {
    /// The note, when it is paid to an address of `wallet`: `sk` is the key whose `pool5_pk_prf` the wallet was made with, and the
    /// guardian root is the address's (Lean `accepted_payment_owner_branch`).
    pub fn open(&self, wallet: &Wallet, sk: &Hash) -> Option<Owned> {
        let o = self.read(wallet, sk)?;
        (o.note.commitment() == self.cm).then_some(o)
    }

    /// The payout of a swap, and what came back of its offer, if anything did. `assets` are the account's two. The record is made before anybody knows
    /// what is paid: when the payout is made `cm` is its commitment, and `sealed` tells its owner the amounts ([`seal_paid`]).
    pub fn open_swap(&self, wallet: &Wallet, sk: &Hash, sealed: &[u8; 16], assets: [Asset; 2]) -> Option<(Owned, Option<Owned>)> {
        let mut o = self.read(wallet, sk)?;
        let told = seal_paid(&o.note.salt, *sealed);
        let [paid, left] = [0, 8].map(|i| u64::from_le_bytes(told[i..i + 8].try_into().expect("8 bytes")));
        o.note.amount = paid;
        if o.note.commitment() != self.cm {
            return None;
        }
        let gave = assets.into_iter().map(note_asset).find(|a| *a != o.note.asset_id)?;
        let back = Owned { note: DrgPool5Note::standard(gave, left, o.note.owner_root, back_salt(&o.note.salt)), ..o };
        Some((o, (left != 0).then_some(back)))
    }

    /// Open a versioned payout memo and check the resulting note against the published commitment.
    pub fn open_payout(&self, wallet: &Wallet, sk: &Hash, memo: &[u8], assets: [Asset; 2]) -> Vec<Owned> {
        use chacha20poly1305::{KeyInit, XChaCha20Poly1305, aead::{Aead, Payload}};
        if let Ok(legacy) = <&[u8; 16]>::try_from(memo) {
            return self.open_swap(wallet, sk, legacy, assets).into_iter()
                .flat_map(|(paid, back)| [Some(paid), back]).flatten().collect();
        }
        if memo.len() != 24 { return Vec::new(); }
        let Some(mut owned) = self.read(wallet, sk) else { return Vec::new() };
        let key = Zeroizing::new(hash32(b"solana-squared.flow-amount-key/v1", &[&owned.note.salt]));
        let cipher = XChaCha20Poly1305::new((&*key).into());
        let Ok(raw) = cipher.decrypt(self.cm.first_chunk::<24>().unwrap().into(), Payload { msg: memo, aad: &self.cm }) else { return Vec::new() };
        let Some(amount) = raw.first_chunk::<8>() else { return Vec::new() };
        owned.note.amount = u64::from_le_bytes(*amount);
        for asset in assets {
            owned.note.asset_id = note_asset(asset);
            if owned.note.commitment() == self.cm { return vec![owned]; }
        }
        Vec::new()
    }

    /// What the record says, before anything is checked.
    fn read(&self, wallet: &Wallet, sk: &Hash) -> Option<Owned> {
        let (d, k) = wallet.decapsulate(&self.kem)?;
        let (salt, pad) = record_keys(&k);
        let body: [u8; 40] = std::array::from_fn(|i| self.body[i] ^ pad[i]);
        let guard = wallet.guardian_root(&d);
        let amount = u64::from_le_bytes(body[32..].try_into().expect("8 bytes"));
        let note = DrgPool5Note::standard(body[..32].try_into().expect("32 bytes"), amount, owner_of(sk, &guard), salt);
        Some(Owned { note, key: *sk, guard })
    }
}

/// The notes of `records` paid to addresses of `wallet`, each with its position and what spends it.
pub fn receive(wallet: &Wallet, sk: &Hash, records: &[NoteRecord]) -> Vec<(usize, Owned)> {
    records.iter().enumerate().filter_map(|(i, r)| Some((i, r.open(wallet, sk)?))).collect()
}

// --- A spend, before it is proved ---

/// A real second input note spent alongside [`Spending::owned`] in a 2-input `Pool5Spend`.
#[derive(Clone, Debug)]
pub struct SecondInput {
    pub owned: Owned,
    pub at: u64,
    pub path: Vec<QuadStep>,
}

/// All that a proof of a spend is made from.
#[derive(Clone, Debug)]
pub struct Spending {
    pub scope: Hash,
    pub binding: Hash,
    /// What is spent, where it is in the account's tree, and the tree's root.
    pub owned: Owned,
    pub at: u64,
    pub path: Vec<QuadStep>,
    /// Optional real second input note (`in_notes[1]`) of the same asset, at a distinct leaf index under `root`.
    pub second: Option<SecondInput>,
    pub root: Hash,
    /// What it becomes, all of the note's asset, and the lamports that leave.
    pub made: [DrgPool5Note; 3],
    pub out: u64,
}

impl Spending {
    /// Spend `owned`, at `at` in `tree` (`u32` position wrapper; accepts both fixed-depth and dynamic trees).
    pub fn new<T: Pool5NoteTree + ?Sized>(
        scope: Hash, binding: Hash, owned: &Owned, at: u32, tree: &T, made: [DrgPool5Note; 3], out: u64,
    ) -> Option<Self> {
        Self::new_at(scope, binding, owned, u64::from(at), tree, made, out)
    }

    /// Spend `owned`, at full 64-bit position `at` in `tree`. `None` when it is not there.
    pub fn new_at<T: Pool5NoteTree + ?Sized>(
        scope: Hash, binding: Hash, owned: &Owned, at: u64, tree: &T, made: [DrgPool5Note; 3], out: u64,
    ) -> Option<Self> {
        let (path, root) = tree.opening(at)?;
        let s = Spending { scope, binding, owned: *owned, at, path, second: None, root, made, out };
        (quad_path_root(&owned.note.commitment(), &s.path) == root).then_some(s)
    }

    /// Spend `owned`, at full 64-bit position `at` against a retained historical `prefix_len` root of `tree`.
    pub fn new_at_prefix<T: Pool5NoteTree + ?Sized>(
        scope: Hash, binding: Hash, owned: &Owned, at: u64, prefix_len: u64, tree: &T, made: [DrgPool5Note; 3], out: u64,
    ) -> Option<Self> {
        let (path, root) = tree.opening_at(at, prefix_len)?;
        let s = Spending { scope, binding, owned: *owned, at, path, second: None, root, made, out };
        (quad_path_root(&owned.note.commitment(), &s.path) == root).then_some(s)
    }

    /// Attach a real second input note at `at` in `tree` (`u32` position wrapper).
    pub fn with_second<T: Pool5NoteTree + ?Sized>(self, owned: &Owned, at: u32, tree: &T) -> Option<Self> {
        self.with_second_at(owned, u64::from(at), tree)
    }

    /// Attach a real second input note at full 64-bit position `at` in `tree` (`in_notes[1]`).
    /// `None` if a second input is already set, `owned` is of another asset, `at == self.at`, or `tree` does not open `owned` under `self.root`.
    pub fn with_second_at<T: Pool5NoteTree + ?Sized>(mut self, owned: &Owned, at: u64, tree: &T) -> Option<Self> {
        if self.second.is_some() || owned.note.asset_id != self.owned.note.asset_id || at == self.at {
            return None;
        }
        let (path, root) = tree.opening(at)?;
        if root != self.root || path.len() != self.path.len() || quad_path_root(&owned.note.commitment(), &path) != root {
            return None;
        }
        self.second = Some(SecondInput { owned: *owned, at, path });
        Some(self)
    }

    /// Attach a real second input note at full 64-bit position `at` against a retained historical `prefix_len` root of `tree`.
    pub fn with_second_at_prefix<T: Pool5NoteTree + ?Sized>(
        mut self, owned: &Owned, at: u64, prefix_len: u64, tree: &T,
    ) -> Option<Self> {
        if self.second.is_some() || owned.note.asset_id != self.owned.note.asset_id || at == self.at {
            return None;
        }
        let (path, root) = tree.opening_at(at, prefix_len)?;
        if root != self.root || path.len() != self.path.len() || quad_path_root(&owned.note.commitment(), &path) != root {
            return None;
        }
        self.second = Some(SecondInput { owned: *owned, at, path });
        Some(self)
    }

    /// Total input value across the 1 or 2 real input notes.
    pub fn input_amount(&self) -> Option<u64> {
        match &self.second {
            None => Some(self.owned.note.amount),
            Some(sec) => self.owned.note.amount.checked_add(sec.owned.note.amount),
        }
    }

    /// The nullifier the first note is spent under.
    pub fn nullifier(&self) -> Hash {
        pool5_nullifier(&self.owned.key, &self.owned.note.commitment(), self.at, &self.scope)
    }

    /// The nullifier the real second input note is spent under, if one is attached.
    pub fn second_nullifier(&self) -> Option<Hash> {
        self.second.as_ref().map(|sec| pool5_nullifier(&sec.owned.key, &sec.owned.note.commitment(), sec.at, &self.scope))
    }
}

/// The notes an intent for arbitrary pair `pair` makes from a total input amount `total_in` of `asset_id`.
pub fn intent_notes_for_from_total(pair: [Asset; 2], asset_id: Hash, total_in: u64, offer: &Offer, (owner, salt): (Hash, [u8; 24])) -> Option<[DrgPool5Note; 3]> {
    let intent = offer.note_for(pair);
    let left = total_in.checked_sub(offer.amount).filter(|_| intent.asset_id == asset_id)?;
    let mut none = salt;
    none[0] ^= 1;
    Some([intent, DrgPool5Note::standard(intent.asset_id, left, owner, salt), DrgPool5Note::standard(intent.asset_id, 0, owner, none)])
}

/// The notes an intent for arbitrary pair `pair` makes from one owned note.
pub fn intent_notes_for(pair: [Asset; 2], owned: &Owned, offer: &Offer, change: (Hash, [u8; 24])) -> Option<[DrgPool5Note; 3]> {
    intent_notes_for_from_total(pair, owned.note.asset_id, owned.note.amount, offer, change)
}

/// The notes an intent makes from a total input amount `total_in` of `asset_id`.
pub fn intent_notes_from_total(asset: Asset, asset_id: Hash, total_in: u64, offer: &Offer, change: (Hash, [u8; 24])) -> Option<[DrgPool5Note; 3]> {
    intent_notes_for_from_total([NATIVE, asset], asset_id, total_in, offer, change)
}

/// The notes an intent makes: the intent note, the change under `change` (its owner and salt), and an empty one. `None` when the note
/// has less than the offer, or another asset.
pub fn intent_notes(asset: Asset, owned: &Owned, offer: &Offer, change: (Hash, [u8; 24])) -> Option<[DrgPool5Note; 3]> {
    intent_notes_from_total(asset, owned.note.asset_id, owned.note.amount, offer, change)
}

/// The notes an exit/payment of `out` units of ANY `asset_id` makes from a total input amount `total_in`.
pub fn exit_notes_of_from_total(asset_id: Hash, total_in: u64, out: u64, (owner, salt): (Hash, [u8; 24])) -> Option<[DrgPool5Note; 3]> {
    let left = total_in.checked_sub(out)?;
    Some(std::array::from_fn(|i| {
        let mut s = salt;
        s[0] ^= i as u8;
        DrgPool5Note::standard(asset_id, if i == 0 { left } else { 0 }, owner, s)
    }))
}

/// The notes an exit/payment of `out` units of `owned`'s asset makes: the change under `change`, and two empty ones.
pub fn exit_notes_of(owned: &Owned, out: u64, change: (Hash, [u8; 24])) -> Option<[DrgPool5Note; 3]> {
    exit_notes_of_from_total(owned.note.asset_id, owned.note.amount, out, change)
}

/// The notes an exit of `out` lamports makes from a total input amount `total_in` of `asset_id`.
pub fn exit_notes_from_total(asset_id: Hash, total_in: u64, out: u64, change: (Hash, [u8; 24])) -> Option<[DrgPool5Note; 3]> {
    (asset_id == note_asset(NATIVE)).then(|| exit_notes_of_from_total(asset_id, total_in, out, change)).flatten()
}

/// The notes an exit of `out` lamports makes: the change under `change`, and two empty ones.
pub fn exit_notes(owned: &Owned, out: u64, change: (Hash, [u8; 24])) -> Option<[DrgPool5Note; 3]> {
    exit_notes_from_total(owned.note.asset_id, owned.note.amount, out, change)
}

/// The notes a renewal makes from a total input amount `total_in` of `asset_id`.
pub fn renew_notes_from_total(asset_id: Hash, total_in: u64, amount: u64, keep: (Hash, [u8; 24]), rest: (Hash, [u8; 24])) -> Option<[DrgPool5Note; 3]> {
    let left = total_in.checked_sub(amount)?;
    let mut none = rest.1;
    none[0] ^= 1;
    let note = |n, (owner, salt)| DrgPool5Note::standard(asset_id, n, owner, salt);
    Some([note(amount, keep), note(left, rest), note(0, (rest.0, none))])
}

/// The notes a renewal makes of all of a note: one of `amount` and the rest, under `keep` and `rest` (each an owner and a salt), and an empty one.
/// `None` when the note has less.
pub fn renew_notes(owned: &Owned, amount: u64, keep: (Hash, [u8; 24]), rest: (Hash, [u8; 24])) -> Option<[DrgPool5Note; 3]> {
    renew_notes_from_total(owned.note.asset_id, owned.note.amount, amount, keep, rest)
}

/// The notes a dark Hint-MLWE flow-curve escrow spend makes from a total input amount `total_in` of `asset_id`.
pub fn flow_order_notes_from_total(
    asset_id: Hash,
    total_in: u64,
    escrow_amount: u64,
    escrow_app_tag: Hash,
    escrow_owner: Hash,
    escrow_salt: [u8; 24],
    (change_owner, change_salt): (Hash, [u8; 24]),
) -> Option<[DrgPool5Note; 3]> {
    let left = total_in.checked_sub(escrow_amount)?;
    let mut none = change_salt;
    none[0] ^= 1;
    let escrow = DrgPool5Note {
        asset_id,
        amount: escrow_amount,
        owner_root: escrow_owner,
        app_tag: escrow_app_tag,
        salt: escrow_salt,
    };
    Some([
        escrow,
        DrgPool5Note::standard(asset_id, left, change_owner, change_salt),
        DrgPool5Note::standard(asset_id, 0, change_owner, none),
    ])
}

/// The notes a dark Hint-MLWE flow-curve escrow spend makes: the funded escrow note bound to
/// `escrow_app_tag` (`flow_escrow_app_tag`), the change note under `change`, and an empty note.
pub fn flow_order_notes(
    owned: &Owned,
    escrow_amount: u64,
    escrow_app_tag: Hash,
    escrow_owner: Hash,
    escrow_salt: [u8; 24],
    change: (Hash, [u8; 24]),
) -> Option<[DrgPool5Note; 3]> {
    flow_order_notes_from_total(owned.note.asset_id, owned.note.amount, escrow_amount, escrow_app_tag, escrow_owner, escrow_salt, change)
}

/// A spend for a prover elsewhere on the owner's device, as the wallet hands it to `prover.wasm`. It has the owner's key.
#[derive(Clone, Debug)]
pub struct Job {
    pub profile: BinZkProfile,
    /// The proof's randomness.
    pub seed: Hash,
    /// The digest of the circuit the account's key names.
    pub circuit: Digest,
    pub spending: Spending,
}

const JOB_TAG: &[u8; 8] = b"SSQSPND1";
const JOB_TAG_V2: &[u8; 8] = b"SSQSPND2";
/// The profiles a ledger may ask for, by their number in a job.
pub const PROFILES: [BinZkProfile; 2] = [BinZkProfile::Everyday80, BinZkProfile::Standard128];

impl Job {
    pub fn to_bytes(&self) -> Option<Zeroizing<Vec<u8>>> {
        let s = &self.spending;
        // At its whole size at once: no copy with the key is left behind.
        // 1-input (`SSQSPND1`) is 1,955 B; 2-input (`SSQSPND2`) is 3,310 B (both fit in 4,096 B).
        if s.path.len() != POOL5_QUAD_DEPTH {
            return None;
        }
        let at = u32::try_from(s.at).ok()?;
        let mut b = Zeroizing::new(Vec::with_capacity(4096));
        b.extend(if s.second.is_some() { JOB_TAG_V2 } else { JOB_TAG });
        b.push(PROFILES.iter().position(|p| *p == self.profile)? as u8);
        b.extend(self.seed);
        b.extend(self.circuit);
        [&s.scope, &s.binding, &s.owned.key, &s.owned.guard, &s.root].into_iter().for_each(|h| b.extend(h));
        b.extend(at.to_le_bytes());
        b.extend(s.out.to_le_bytes());
        [&s.owned.note, &s.made[0], &s.made[1], &s.made[2]].into_iter().for_each(|n| b.extend(n.preimage()));
        s.path.iter().for_each(|p| b.extend(p.siblings.as_flattened()));
        if let Some(sec) = &s.second {
            if sec.path.len() != POOL5_QUAD_DEPTH {
                return None;
            }
            let s_at = u32::try_from(sec.at).ok()?;
            b.extend(sec.owned.key);
            b.extend(sec.owned.guard);
            b.extend(s_at.to_le_bytes());
            b.extend(sec.owned.note.preimage());
            sec.path.iter().for_each(|p| b.extend(p.siblings.as_flattened()));
        }
        Some(b)
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        struct Reader<'a>(&'a [u8]);
        impl Reader<'_> {
            fn take<const N: usize>(&mut self) -> Option<[u8; N]> {
                let (a, rest) = self.0.split_first_chunk::<N>()?;
                self.0 = rest;
                Some(*a)
            }
            fn note(&mut self) -> Option<DrgPool5Note> {
                DrgPool5Note::from_preimage(&self.take::<POOL5_NOTE_PREIMAGE_LEN>()?)
            }
        }
        let (has_second, rest) = if let Some(r) = b.strip_prefix(JOB_TAG_V2) {
            (true, r)
        } else {
            (false, b.strip_prefix(JOB_TAG)?)
        };
        let mut r = Reader(rest);
        let profile = *PROFILES.get(r.take::<1>()?[0] as usize)?;
        let (seed, circuit) = (r.take()?, r.take()?);
        let (scope, binding, key, guard, root) = (r.take()?, r.take()?, r.take()?, r.take()?, r.take()?);
        let (at, out) = (u32::from_le_bytes(r.take()?), u64::from_le_bytes(r.take()?));
        let owned = Owned { note: r.note()?, key, guard };
        let made = [r.note()?, r.note()?, r.note()?];
        let step = |r: &mut Reader<'_>, leaf_at: u32, l: usize| Some(QuadStep { position: (leaf_at >> (2 * l)) as u8 & 3, siblings: [r.take()?, r.take()?, r.take()?] });
        let path = (0..POOL5_QUAD_DEPTH).map(|l| step(&mut r, at, l)).collect::<Option<_>>()?;
        let second = if has_second {
            let (s_key, s_guard) = (r.take()?, r.take()?);
            let s_at = u32::from_le_bytes(r.take()?);
            let s_note = r.note()?;
            let s_path = (0..POOL5_QUAD_DEPTH).map(|l| step(&mut r, s_at, l)).collect::<Option<_>>()?;
            if s_at == at || s_note.asset_id != owned.note.asset_id {
                return None;
            }
            Some(SecondInput { owned: Owned { note: s_note, key: s_key, guard: s_guard }, at: u64::from(s_at), path: s_path })
        } else {
            None
        };
        r.0.is_empty().then_some(Job { profile, seed, circuit, spending: Spending { scope, binding, owned, at: u64::from(at), path, second, root, made, out } })
    }
}

// --- An 8-to-1 dust consolidation, before it is proved ---

/// Maximum number of active notes merged in one `Pool5Consolidate` proof (`8`).
pub const CONSOLIDATE_MAX_INPUTS: usize = dreggference_wire::pool5::POOL5_CONSOLIDATE_INPUTS;

/// One active input note of an `8-to-1` dust consolidation.
#[derive(Clone, Debug)]
pub struct ConsolidateInput {
    pub note: DrgPool5Note,
    pub guard: Hash,
    pub at: u32,
    pub path: Vec<QuadStep>,
}

/// All that an `8-to-1` `Pool5Consolidate` proof is made from (`2..=8` active notes sharing `sk_spend` and `tx_asset_id`).
#[derive(Clone, Debug)]
pub struct Consolidating {
    pub scope: Hash,
    pub binding: Hash,
    pub root: Hash,
    pub sk_spend: Hash,
    pub tx_asset_id: Hash,
    pub inputs: Vec<ConsolidateInput>,
    pub out_guard: Hash,
    pub out_salt: [u8; 24],
}

impl Consolidating {
    /// Merge `2..=8` owned standard notes of the same asset and spend key into one fresh standard note
    /// under `(sk_spend, out_guard, out_salt)`. `None` if any note is invalid, missing from `tree`, or overflows `u64`, and
    /// where `tree` has grown past depth 12: the circuit reads paths of that depth alone.
    pub fn new<T: Pool5NoteTree + ?Sized>(
        scope: Hash,
        binding: Hash,
        owned_inputs: &[(&Owned, u32)],
        tree: &T,
        out_guard: Hash,
        out_salt: [u8; 24],
    ) -> Option<Self> {
        if !(2..=CONSOLIDATE_MAX_INPUTS).contains(&owned_inputs.len()) {
            return None;
        }
        let first = owned_inputs[0].0;
        let (sk_spend, tx_asset_id) = (first.key, first.note.asset_id);
        let root = tree.opening(owned_inputs[0].1.into())?.1;
        let mut inputs = Vec::with_capacity(owned_inputs.len());
        let mut total = 0u64;
        for (i, &(owned, at)) in owned_inputs.iter().enumerate() {
            if owned.key != sk_spend || owned.note.asset_id != tx_asset_id || !owned.note.is_standard() {
                return None;
            }
            if owned.note.owner_root != owner_of(&sk_spend, &owned.guard) {
                return None;
            }
            if owned_inputs[..i].iter().any(|&(_, prev_at)| prev_at == at) {
                return None;
            }
            total = total.checked_add(owned.note.amount)?;
            let (path, r) = tree.opening(at.into())?;
            if path.len() != POOL5_QUAD_DEPTH || r != root || quad_path_root(&owned.note.commitment(), &path) != root {
                return None;
            }
            inputs.push(ConsolidateInput { note: owned.note, guard: owned.guard, at, path });
        }
        Some(Consolidating { scope, binding, root, sk_spend, tx_asset_id, inputs, out_guard, out_salt })
    }

    /// Total consolidated value across all active input notes.
    pub fn total_amount(&self) -> Option<u64> {
        self.inputs.iter().try_fold(0u64, |acc, inp| acc.checked_add(inp.note.amount))
    }

    /// The single consolidated standard output note.
    pub fn out_note(&self) -> Option<DrgPool5Note> {
        Some(DrgPool5Note::standard(self.tx_asset_id, self.total_amount()?, owner_of(&self.sk_spend, &self.out_guard), self.out_salt))
    }

    /// Active nullifiers in input slot order.
    pub fn nullifiers(&self) -> Vec<Hash> {
        self.inputs.iter().map(|inp| pool5_nullifier(&self.sk_spend, &inp.note.commitment(), inp.at.into(), &self.scope)).collect()
    }

    /// The notes two by two, the last alone when their number is odd, each pair as a spend of nothing that is never made: what their innocence before a
    /// gated venue is proved from (`credentials::admission_for_merge`). The nullifiers of the pairs are [`Self::nullifiers`], in order.
    pub fn pairs(&self) -> Vec<Spending> {
        let owned = |i: &ConsolidateInput| Owned { note: i.note, key: self.sk_spend, guard: i.guard };
        let nothing = DrgPool5Note::standard(self.tx_asset_id, 0, owner_of(&self.sk_spend, &self.out_guard), self.out_salt);
        self.inputs
            .chunks(2)
            .map(|c| Spending {
                scope: self.scope,
                binding: self.binding,
                owned: owned(&c[0]),
                at: u64::from(c[0].at),
                path: c[0].path.clone(),
                second: c.get(1).map(|i| SecondInput { owned: owned(i), at: u64::from(i.at), path: i.path.clone() }),
                root: self.root,
                made: [nothing; 3],
                out: 0,
            })
            .collect()
    }
}

/// An `8-to-1` dust consolidation job for `prover.wasm`. Carries `sk_spend`.
#[derive(Clone, Debug)]
pub struct ConsolidateJob {
    pub profile: BinZkProfile,
    pub seed: Hash,
    pub circuit: Digest,
    pub consolidating: Consolidating,
}

impl ConsolidateJob {
    pub const TAG: &'static [u8; 8] = b"SSQCONS1";

    pub fn to_bytes(&self) -> Option<Zeroizing<Vec<u8>>> {
        let c = &self.consolidating;
        if !(2..=CONSOLIDATE_MAX_INPUTS).contains(&c.inputs.len()) {
            return None;
        }
        let per_input = 32 + 4 + POOL5_NOTE_PREIMAGE_LEN + POOL5_QUAD_DEPTH * 96;
        let cap = 8 + 1 + 32 + 50 + 32 * 6 + 24 + 1 + c.inputs.len() * per_input;
        let mut b = Zeroizing::new(Vec::with_capacity(cap));
        b.extend(Self::TAG);
        b.push(PROFILES.iter().position(|p| *p == self.profile)? as u8);
        b.extend(self.seed);
        b.extend(self.circuit);
        [&c.scope, &c.binding, &c.root, &c.sk_spend, &c.tx_asset_id, &c.out_guard].into_iter().for_each(|h| b.extend(h));
        b.extend(c.out_salt);
        b.push(c.inputs.len() as u8);
        for inp in &c.inputs {
            if inp.path.len() != POOL5_QUAD_DEPTH {
                return None;
            }
            b.extend(inp.guard);
            b.extend(inp.at.to_le_bytes());
            b.extend(inp.note.preimage());
            inp.path.iter().for_each(|p| b.extend(p.siblings.as_flattened()));
        }
        Some(b)
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        struct Reader<'a>(&'a [u8]);
        impl Reader<'_> {
            fn take<const N: usize>(&mut self) -> Option<[u8; N]> {
                let (a, rest) = self.0.split_first_chunk::<N>()?;
                self.0 = rest;
                Some(*a)
            }
            fn note(&mut self) -> Option<DrgPool5Note> {
                DrgPool5Note::from_preimage(&self.take::<POOL5_NOTE_PREIMAGE_LEN>()?)
            }
        }
        let mut r = Reader(b.strip_prefix(Self::TAG)?);
        let profile = *PROFILES.get(r.take::<1>()?[0] as usize)?;
        let (seed, circuit) = (r.take()?, r.take()?);
        let (scope, binding, root, sk_spend, tx_asset_id, out_guard) = (r.take()?, r.take()?, r.take()?, r.take()?, r.take()?, r.take()?);
        let out_salt = r.take::<24>()?;
        let count = usize::from(r.take::<1>()?[0]);
        if !(2..=CONSOLIDATE_MAX_INPUTS).contains(&count) {
            return None;
        }
        let mut inputs = Vec::with_capacity(count);
        let mut total = 0u64;
        for _ in 0..count {
            let guard = r.take()?;
            let at = u32::from_le_bytes(r.take()?);
            let note = r.note()?;
            let step = |r: &mut Reader<'_>, l: usize| Some(QuadStep { position: (at >> (2 * l)) as u8 & 3, siblings: [r.take()?, r.take()?, r.take()?] });
            let path = (0..POOL5_QUAD_DEPTH).map(|l| step(&mut r, l)).collect::<Option<Vec<_>>>()?;
            if note.asset_id != tx_asset_id || !note.is_standard() || note.owner_root != owner_of(&sk_spend, &guard) {
                return None;
            }
            if inputs.iter().any(|prev: &ConsolidateInput| prev.at == at) {
                return None;
            }
            if quad_path_root(&note.commitment(), &path) != root {
                return None;
            }
            total = total.checked_add(note.amount)?;
            inputs.push(ConsolidateInput { note, guard, at, path });
        }
        let _ = total;
        r.0.is_empty().then_some(ConsolidateJob {
            profile,
            seed,
            circuit,
            consolidating: Consolidating { scope, binding, root, sk_spend, tx_asset_id, inputs, out_guard, out_salt },
        })
    }
}

#[path = "shielded_sync.rs"]
pub mod sync;
