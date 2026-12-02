//! Closed, zero-free-text typed action schema and deterministic dCBOR tree
//! automaton (`DcborTreeAut`) for Solana AI agent vaults.
//!
//! No arbitrary instructions, no arbitrary accounts, no free-text strings,
//! and no raw byte blobs are accepted anywhere in the action grammar.

use dsig_field::dcbor::{self, Cbor};
use serde::{Deserialize, Serialize};
use thiserror::Error;

/// Maximum number of distinct portfolio assets tracked by a vault.
pub const MAX_ASSETS: usize = 8;
/// Maximum number of owner-pinned liquidity pools per vault.
pub const MAX_PINNED_POOLS: usize = 16;
/// Maximum number of linear risk polytope rows (`A_i · x' <= b_i`) per vault.
pub const MAX_POLYTOPE_ROWS: usize = 16;
/// Basis-point denominator (`10_000 = 100%`).
pub const BPS_DENOM: u64 = 10_000;
/// Fixed-point price denominator (`1_000_000` atomic units per 1.0 reference unit).
pub const PRICE_SCALE: u128 = 1_000_000;

/// Maximum accepted canonical dCBOR payload length for a single action.
pub const MAX_ACTION_DCBOR_BYTES: usize = 128;

/// Closed action enum tag values (shared byte-for-byte with the on-chain SBF program).
pub const TAG_SWAP_PINNED: u8 = 0;
pub const TAG_REBALANCE_POLYTOPE: u8 = 1;
pub const TAG_EMERGENCY_PAUSE: u8 = 2;

/// Fixed binary wire length for `SwapPinned` and `RebalancePolytope`:
/// `tag(1) + pool_idx(1) + in_asset(1) + out_asset(1) + amount_in(8) + min_amount_out(8) + max_slippage_bps(2) + deadline_slot(8) + nonce(8) = 38`.
pub const SWAP_ACTION_WIRE_LEN: usize = 38;
/// Fixed binary wire length for `EmergencyPause`:
/// `tag(1) + deadline_slot(8) + nonce(8) = 17`.
pub const PAUSE_ACTION_WIRE_LEN: usize = 17;

/// Closed, zero-free-text typed action submitted by a sandboxed agent.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum AgentVaultAction {
    /// Execute a bounded swap over an owner-pinned pool index.
    SwapPinned {
        pool_idx: u8,
        in_asset: u8,
        out_asset: u8,
        amount_in: u64,
        min_amount_out: u64,
        max_slippage_bps: u16,
        deadline_slot: u64,
        nonce: u64,
    },
    /// Execute a bounded rebalance leg over an owner-pinned pool with explicit
    /// polytope dual feasibility witness.
    RebalancePolytope {
        pool_idx: u8,
        in_asset: u8,
        out_asset: u8,
        amount_in: u64,
        min_amount_out: u64,
        max_slippage_bps: u16,
        deadline_slot: u64,
        nonce: u64,
    },
    /// Halt trading on the vault until the owner explicitly unpauses via
    /// owner-signed policy update.
    EmergencyPause {
        deadline_slot: u64,
        nonce: u64,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum SchemaError {
    #[error("action payload exceeds {MAX_ACTION_DCBOR_BYTES}-byte limit")]
    PayloadTooLarge,
    #[error("malformed or non-canonical dCBOR encoding")]
    InvalidDcbor,
    #[error("free-text or raw-byte node rejected by closed action automaton")]
    FreeTextOrBytesForbidden,
    #[error("unexpected CBOR node kind rejected by closed action automaton")]
    UnexpectedNodeKind,
    #[error("unknown action tag {0}")]
    UnknownActionTag(u64),
    #[error("invalid arity {got} for action tag {tag} (expected {expected})")]
    InvalidArity { tag: u8, expected: usize, got: usize },
    #[error("field '{field}' value {value} exceeds closed bound {max}")]
    BoundExceeded {
        field: &'static str,
        value: u64,
        max: u64,
    },
    #[error("invalid wire encoding length {0}")]
    InvalidWireLength(usize),
}

/// Bottom-up tree states for [`DcborTreeAut`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TreeState {
    /// Unsigned integer within `0..=u64::MAX`.
    Uint(u64),
    /// Validated closed `AgentVaultAction` root node.
    ActionRoot(u8),
}

/// Deterministic bottom-up tree automaton (`DcborTreeAut`) enforcing the closed
/// zero-free-text action grammar over canonical RFC 8949 §4.2 dCBOR ASTs.
///
/// Any `Cbor::Text`, `Cbor::Bytes`, `Cbor::Nint`, `Cbor::Map`, nested array,
/// unknown tag, wrong arity, or out-of-range index/bps field is rejected
/// unconditionally before any policy logic runs.
#[derive(Clone, Copy, Debug, Default)]
pub struct DcborTreeAut;

impl DcborTreeAut {
    /// Validate a decoded canonical `Cbor` tree against the closed action grammar.
    pub fn accept(node: &Cbor) -> Result<(), SchemaError> {
        match Self::eval(node)? {
            TreeState::ActionRoot(_) => Ok(()),
            TreeState::Uint(_) => Err(SchemaError::UnexpectedNodeKind),
        }
    }

    fn eval(node: &Cbor) -> Result<TreeState, SchemaError> {
        match node {
            Cbor::Text(_) | Cbor::Bytes(_) => Err(SchemaError::FreeTextOrBytesForbidden),
            Cbor::Nint(_) | Cbor::Map(_) => Err(SchemaError::UnexpectedNodeKind),
            Cbor::Uint(v) => Ok(TreeState::Uint(*v)),
            Cbor::Array(items) => {
                // Reject nested arrays or non-integer children immediately.
                let mut vals = Vec::with_capacity(items.len());
                for child in items {
                    match Self::eval(child)? {
                        TreeState::Uint(v) => vals.push(v),
                        TreeState::ActionRoot(_) => return Err(SchemaError::UnexpectedNodeKind),
                    }
                }
                let (&tag_u64, rest) = vals
                    .split_first()
                    .ok_or(SchemaError::UnexpectedNodeKind)?;
                match tag_u64 {
                    0 | 1 => {
                        let tag = tag_u64 as u8;
                        if rest.len() != 8 {
                            return Err(SchemaError::InvalidArity {
                                tag,
                                expected: 9,
                                got: vals.len(),
                            });
                        }
                        check_bound("pool_idx", rest[0], (MAX_PINNED_POOLS - 1) as u64)?;
                        check_bound("in_asset", rest[1], (MAX_ASSETS - 1) as u64)?;
                        check_bound("out_asset", rest[2], (MAX_ASSETS - 1) as u64)?;
                        check_bound("max_slippage_bps", rest[5], BPS_DENOM)?;
                        Ok(TreeState::ActionRoot(tag))
                    }
                    2 => {
                        if rest.len() != 2 {
                            return Err(SchemaError::InvalidArity {
                                tag: TAG_EMERGENCY_PAUSE,
                                expected: 3,
                                got: vals.len(),
                            });
                        }
                        Ok(TreeState::ActionRoot(TAG_EMERGENCY_PAUSE))
                    }
                    other => Err(SchemaError::UnknownActionTag(other)),
                }
            }
        }
    }
}

fn check_bound(field: &'static str, value: u64, max: u64) -> Result<(), SchemaError> {
    if value > max {
        return Err(SchemaError::BoundExceeded { field, value, max });
    }
    Ok(())
}

impl AgentVaultAction {
    /// Numeric action tag (`0 = SwapPinned`, `1 = RebalancePolytope`, `2 = EmergencyPause`).
    pub const fn tag(&self) -> u8 {
        match self {
            AgentVaultAction::SwapPinned { .. } => TAG_SWAP_PINNED,
            AgentVaultAction::RebalancePolytope { .. } => TAG_REBALANCE_POLYTOPE,
            AgentVaultAction::EmergencyPause { .. } => TAG_EMERGENCY_PAUSE,
        }
    }

    pub const fn deadline_slot(&self) -> u64 {
        match self {
            AgentVaultAction::SwapPinned { deadline_slot, .. }
            | AgentVaultAction::RebalancePolytope { deadline_slot, .. }
            | AgentVaultAction::EmergencyPause { deadline_slot, .. } => *deadline_slot,
        }
    }

    pub const fn nonce(&self) -> u64 {
        match self {
            AgentVaultAction::SwapPinned { nonce, .. }
            | AgentVaultAction::RebalancePolytope { nonce, .. }
            | AgentVaultAction::EmergencyPause { nonce, .. } => *nonce,
        }
    }

    /// Encode this action into its canonical dCBOR representation.
    pub fn to_dcbor_bytes(&self) -> Vec<u8> {
        let cbor = match *self {
            AgentVaultAction::SwapPinned {
                pool_idx,
                in_asset,
                out_asset,
                amount_in,
                min_amount_out,
                max_slippage_bps,
                deadline_slot,
                nonce,
            } => Cbor::Array(vec![
                Cbor::Uint(TAG_SWAP_PINNED as u64),
                Cbor::Uint(pool_idx as u64),
                Cbor::Uint(in_asset as u64),
                Cbor::Uint(out_asset as u64),
                Cbor::Uint(amount_in),
                Cbor::Uint(min_amount_out),
                Cbor::Uint(max_slippage_bps as u64),
                Cbor::Uint(deadline_slot),
                Cbor::Uint(nonce),
            ]),
            AgentVaultAction::RebalancePolytope {
                pool_idx,
                in_asset,
                out_asset,
                amount_in,
                min_amount_out,
                max_slippage_bps,
                deadline_slot,
                nonce,
            } => Cbor::Array(vec![
                Cbor::Uint(TAG_REBALANCE_POLYTOPE as u64),
                Cbor::Uint(pool_idx as u64),
                Cbor::Uint(in_asset as u64),
                Cbor::Uint(out_asset as u64),
                Cbor::Uint(amount_in),
                Cbor::Uint(min_amount_out),
                Cbor::Uint(max_slippage_bps as u64),
                Cbor::Uint(deadline_slot),
                Cbor::Uint(nonce),
            ]),
            AgentVaultAction::EmergencyPause {
                deadline_slot,
                nonce,
            } => Cbor::Array(vec![
                Cbor::Uint(TAG_EMERGENCY_PAUSE as u64),
                Cbor::Uint(deadline_slot),
                Cbor::Uint(nonce),
            ]),
        };
        dcbor::encode_to_vec(&cbor)
    }

    /// Strictly decode an action from canonical dCBOR bytes, running
    /// [`DcborTreeAut::accept`] before constructing the typed enum.
    pub fn from_dcbor_bytes(bytes: &[u8]) -> Result<Self, SchemaError> {
        if bytes.len() > MAX_ACTION_DCBOR_BYTES {
            return Err(SchemaError::PayloadTooLarge);
        }
        let node = dcbor::decode(bytes).ok_or(SchemaError::InvalidDcbor)?;
        DcborTreeAut::accept(&node)?;
        let Cbor::Array(items) = node else {
            return Err(SchemaError::UnexpectedNodeKind);
        };
        let u = |idx: usize| -> Result<u64, SchemaError> {
            match items.get(idx) {
                Some(Cbor::Uint(v)) => Ok(*v),
                _ => Err(SchemaError::UnexpectedNodeKind),
            }
        };
        match u(0)? as u8 {
            TAG_SWAP_PINNED => Ok(AgentVaultAction::SwapPinned {
                pool_idx: u(1)? as u8,
                in_asset: u(2)? as u8,
                out_asset: u(3)? as u8,
                amount_in: u(4)?,
                min_amount_out: u(5)?,
                max_slippage_bps: u(6)? as u16,
                deadline_slot: u(7)?,
                nonce: u(8)?,
            }),
            TAG_REBALANCE_POLYTOPE => Ok(AgentVaultAction::RebalancePolytope {
                pool_idx: u(1)? as u8,
                in_asset: u(2)? as u8,
                out_asset: u(3)? as u8,
                amount_in: u(4)?,
                min_amount_out: u(5)?,
                max_slippage_bps: u(6)? as u16,
                deadline_slot: u(7)?,
                nonce: u(8)?,
            }),
            TAG_EMERGENCY_PAUSE => Ok(AgentVaultAction::EmergencyPause {
                deadline_slot: u(1)?,
                nonce: u(2)?,
            }),
            other => Err(SchemaError::UnknownActionTag(other as u64)),
        }
    }

    /// Encode this action into its canonical fixed-width little-endian wire
    /// format matching the on-chain Solana SBF vault instruction layout.
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        match *self {
            AgentVaultAction::SwapPinned {
                pool_idx,
                in_asset,
                out_asset,
                amount_in,
                min_amount_out,
                max_slippage_bps,
                deadline_slot,
                nonce,
            } => encode_swap_wire(
                TAG_SWAP_PINNED,
                pool_idx,
                in_asset,
                out_asset,
                amount_in,
                min_amount_out,
                max_slippage_bps,
                deadline_slot,
                nonce,
            ),
            AgentVaultAction::RebalancePolytope {
                pool_idx,
                in_asset,
                out_asset,
                amount_in,
                min_amount_out,
                max_slippage_bps,
                deadline_slot,
                nonce,
            } => encode_swap_wire(
                TAG_REBALANCE_POLYTOPE,
                pool_idx,
                in_asset,
                out_asset,
                amount_in,
                min_amount_out,
                max_slippage_bps,
                deadline_slot,
                nonce,
            ),
            AgentVaultAction::EmergencyPause {
                deadline_slot,
                nonce,
            } => {
                let mut out = Vec::with_capacity(PAUSE_ACTION_WIRE_LEN);
                out.push(TAG_EMERGENCY_PAUSE);
                out.extend_from_slice(&deadline_slot.to_le_bytes());
                out.extend_from_slice(&nonce.to_le_bytes());
                out
            }
        }
    }

    /// Decode an action from its exact fixed-width little-endian wire format,
    /// rejecting unknown tags, bound violations, and trailing bytes.
    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, SchemaError> {
        let (&tag, rest) = bytes
            .split_first()
            .ok_or(SchemaError::InvalidWireLength(0))?;
        match tag {
            TAG_SWAP_PINNED | TAG_REBALANCE_POLYTOPE => {
                if bytes.len() != SWAP_ACTION_WIRE_LEN {
                    return Err(SchemaError::InvalidWireLength(bytes.len()));
                }
                let pool_idx = rest[0];
                let in_asset = rest[1];
                let out_asset = rest[2];
                check_bound("pool_idx", pool_idx as u64, (MAX_PINNED_POOLS - 1) as u64)?;
                check_bound("in_asset", in_asset as u64, (MAX_ASSETS - 1) as u64)?;
                check_bound("out_asset", out_asset as u64, (MAX_ASSETS - 1) as u64)?;
                let amount_in = u64::from_le_bytes(rest[3..11].try_into().expect("8"));
                let min_amount_out = u64::from_le_bytes(rest[11..19].try_into().expect("8"));
                let max_slippage_bps = u16::from_le_bytes(rest[19..21].try_into().expect("2"));
                check_bound("max_slippage_bps", max_slippage_bps as u64, BPS_DENOM)?;
                let deadline_slot = u64::from_le_bytes(rest[21..29].try_into().expect("8"));
                let nonce = u64::from_le_bytes(rest[29..37].try_into().expect("8"));
                if tag == TAG_SWAP_PINNED {
                    Ok(AgentVaultAction::SwapPinned {
                        pool_idx,
                        in_asset,
                        out_asset,
                        amount_in,
                        min_amount_out,
                        max_slippage_bps,
                        deadline_slot,
                        nonce,
                    })
                } else {
                    Ok(AgentVaultAction::RebalancePolytope {
                        pool_idx,
                        in_asset,
                        out_asset,
                        amount_in,
                        min_amount_out,
                        max_slippage_bps,
                        deadline_slot,
                        nonce,
                    })
                }
            }
            TAG_EMERGENCY_PAUSE => {
                if bytes.len() != PAUSE_ACTION_WIRE_LEN {
                    return Err(SchemaError::InvalidWireLength(bytes.len()));
                }
                let deadline_slot = u64::from_le_bytes(rest[0..8].try_into().expect("8"));
                let nonce = u64::from_le_bytes(rest[8..16].try_into().expect("8"));
                Ok(AgentVaultAction::EmergencyPause {
                    deadline_slot,
                    nonce,
                })
            }
            other => Err(SchemaError::UnknownActionTag(other as u64)),
        }
    }

    /// Canonical BLAKE3 digest of this action's fixed-width wire encoding.
    pub fn action_digest(&self) -> [u8; 32] {
        *blake3::hash(&self.to_wire_bytes()).as_bytes()
    }
}

#[allow(clippy::too_many_arguments)]
fn encode_swap_wire(
    tag: u8,
    pool_idx: u8,
    in_asset: u8,
    out_asset: u8,
    amount_in: u64,
    min_amount_out: u64,
    max_slippage_bps: u16,
    deadline_slot: u64,
    nonce: u64,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(SWAP_ACTION_WIRE_LEN);
    out.push(tag);
    out.push(pool_idx);
    out.push(in_asset);
    out.push(out_asset);
    out.extend_from_slice(&amount_in.to_le_bytes());
    out.extend_from_slice(&min_amount_out.to_le_bytes());
    out.extend_from_slice(&max_slippage_bps.to_le_bytes());
    out.extend_from_slice(&deadline_slot.to_le_bytes());
    out.extend_from_slice(&nonce.to_le_bytes());
    out
}
