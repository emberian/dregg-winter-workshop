// SPDX-License-Identifier: AGPL-3.0-or-later
//! Custody of assets on several chains by a person's own post-quantum devices.
//!
//! A wallet is a [`Charter`], which never changes, and a [`State`], which changes by [`Turn`]s. No key in either
//! belongs to a coordinator, and nobody holds a share of a device's key. `README.md` has the design and its limits;
//! the machine is specified in Lean, `PanZk.Bushel.WalletAuthority`, where the floor and the ways out are proved.
//!
//! * [`quorum`]: monotone gates over ML-DSA-65 keys and trees of one-time WOTS+C leaves.
//! * [`effect`], [`decode_solana`], [`decode_evm`]: what a transaction does, read from the bytes that are signed.
//! * [`policy`]: the charter, the devices and the limits.
//! * [`floor`]: the state, and the caps over a sliding window that allowances count against.
//! * [`recovery`]: the clock, guardians' claims and vetoes.
//! * [`turn`]: who must sign a turn, and what it does.
//! * [`settle`]: a turn as a leg of a ledger that checks proofs, or as a voucher for a chain that checks one signature.
//! * [`pq_threshold`]: Regime A Module-LWE (`O(1)` 9,256 B) and Regime B puncturable WOTS+C (`ThresholdScheme`) vouchers.
//! * [`prestaged`]: 1-slot pre-staged encrypted envelope tickets with asymmetric slot adjacency and spend-floor decoding.

pub mod anonymous_recovery;
pub mod belt;
pub mod decode_evm;
pub mod decode_solana;
pub mod effect;
pub mod floor;
pub mod policy;
pub mod port;
pub mod pq_threshold;
pub mod prestaged;
pub mod quorum;
pub mod recovery;
pub mod settle;
pub mod turn;
mod wire;

pub use effect::{Asset, Party, Payload, SemanticEffect};
pub use floor::State;
pub use policy::{AssetLimit, Charter, Keys, Limits};
pub use quorum::{
    Approval, Authority, Gate, Node, OneTimeSigner, Proof, ZkPasskeyApproval, prove_zk_passkey_turn,
    zk_passkey_authority, zk_passkey_turn_challenge,
};
pub use turn::{Admission, ColdAct, Envelope, Turn};

pub use panzk_zkvm::solana_squared::Digest;

/// Why a turn, a transaction or a configuration is refused.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum Refusal {
    #[error("the charter: {0}")]
    Charter(&'static str),
    #[error("the keyset: {0}")]
    Keys(&'static str),
    #[error("the limits: {0}")]
    Limits(&'static str),
    #[error("the approval: {0}")]
    Approval(&'static str),
    #[error("the gate of this turn is not open to its signers")]
    GateClosed,
    #[error("the signatures' aggregate: {0}")]
    Aggregate(String),
    #[error("malformed transaction: {0}")]
    Malformed(String),
    #[error("nothing here can say what this does: {0}")]
    Unknown(&'static str),
    #[error("an instruction for an account that is not the wallet's")]
    Foreign,
    #[error("a system account's owner or size would change")]
    OwnerReassignment,
    #[error("an authority over an account changes outside a cold turn")]
    AuthorityChange,
    #[error("an allowance without a bound")]
    UnboundedAllowance,
    #[error("a live allowance is there already: revoke it first")]
    AllowanceLive,
    #[error("a signed permit can still be redeemed until {0}")]
    PermitRedeemable(u64),
    #[error("the permit's deadline is not within the bound")]
    PermitDeadline,
    #[error("the asset has no limit")]
    UnlistedAsset,
    #[error("the hot tier may not deal with this party")]
    NotPinned,
    #[error("over the cap of a transaction: {got} > {cap}")]
    TxCap { got: u128, cap: u128 },
    #[error("over the cap of the window: {got} > {cap}")]
    WindowCap { got: u128, cap: u128 },
    #[error("no such allowance")]
    NoAllowance,
    #[error("a price or balance is missing")]
    Unquoted,
    #[error("the least output is below the slippage floor")]
    Slippage,
    #[error("the value left, {left}, is below the drawdown floor, {floor}")]
    Drawdown { left: u128, floor: u128 },
    #[error("arithmetic overflow")]
    Overflow,
    #[error("frozen until {0}")]
    Frozen(u64),
    #[error("an exit pays only the haven")]
    NotHaven,
    #[error("the recovery: {0}")]
    Recovery(&'static str),
    #[error("the clock: {0}")]
    Clock(&'static str),
    #[error("the ledger's leg: {0}")]
    Leg(&'static str),
    #[error("the voucher: {0}")]
    Voucher(&'static str),
    #[error("the durable latch: {0}")]
    Latch(String),
}
