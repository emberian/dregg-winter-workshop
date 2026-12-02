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

/// Instruction discriminator matching `dreggference-agent-vault::wire::IX_EXECUTE_TYPED_ACTION`.
pub const IX_EXECUTE_TYPED_ACTION: u8 = 2;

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
    #[error("unexpected instruction opcode {got} (expected {expected})")]
    InvalidInstructionOpcode { got: u8, expected: u8 },
    #[error("polytope witness length mismatch ({slacks} slacks vs {dual_weights} dual weights)")]
    WitnessLengthMismatch { slacks: usize, dual_weights: usize },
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

/// Canonical Solana SBF instruction payload matching
/// `dreggference-agent-vault::wire::ExecuteTypedActionArgs` byte-for-byte.
///
/// Encoded layout (`240 + 24 * num_rows` bytes):
/// - `[0]`: `IX_EXECUTE_TYPED_ACTION` (`2u8`)
/// - `[1..5]`: `action_kind`, `pool_idx`, `in_asset`, `out_asset` (`4 * u8`)
/// - `[5..29]`: `amount_in`, `min_amount_out`, `executed_amount_out` (`3 * u64` LE)
/// - `[29..31]`: `max_slippage_bps` (`u16` LE)
/// - `[31..47]`: `deadline_slot`, `nonce` (`2 * u64` LE)
/// - `[47..79]`: `pool_id` (`[u8; 32]`)
/// - `[79..143]`: `pre_balances` (`[u64; MAX_ASSETS]` LE)
/// - `[143..207]`: `oracle_prices` (`[u64; MAX_ASSETS]` LE)
/// - `[207]`: `num_rows` (`u8`, `<= MAX_POLYTOPE_ROWS`)
/// - `[208 .. 208 + 16*num_rows]`: `slacks` (`[i128; num_rows]` LE)
/// - next `8*num_rows` bytes: `dual_weights` (`[u64; num_rows]` LE)
/// - final `32` bytes: `dual_dot_b_minus_s`, `dual_dot_at_y_x` (`2 * i128` LE)
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExecuteTypedActionWire {
    pub action_kind: u8,
    pub pool_idx: u8,
    pub in_asset: u8,
    pub out_asset: u8,
    pub amount_in: u64,
    pub min_amount_out: u64,
    pub executed_amount_out: u64,
    pub max_slippage_bps: u16,
    pub deadline_slot: u64,
    pub nonce: u64,
    pub pool_id: [u8; 32],
    pub pre_balances: [u64; MAX_ASSETS],
    pub oracle_prices: [u64; MAX_ASSETS],
    pub slacks: Vec<i128>,
    pub dual_weights: Vec<u64>,
    pub dual_dot_b_minus_s: i128,
    pub dual_dot_at_y_x: i128,
}

impl ExecuteTypedActionWire {
    /// Construct an `ExecuteTypedActionWire` from a validated typed action,
    /// market context, and convex polytope witness.
    #[allow(clippy::too_many_arguments)]
    pub fn from_action_parts(
        action: AgentVaultAction,
        pool_id: Option<[u8; 32]>,
        pre_balances: [u64; MAX_ASSETS],
        oracle_prices: [u64; MAX_ASSETS],
        executed_amount_out: u64,
        slacks: Vec<i128>,
        dual_weights: Vec<u64>,
        dual_dot_b_minus_s: i128,
        dual_dot_at_y_x: i128,
    ) -> Self {
        match action {
            AgentVaultAction::SwapPinned {
                pool_idx,
                in_asset,
                out_asset,
                amount_in,
                min_amount_out,
                max_slippage_bps,
                deadline_slot,
                nonce,
            } => Self {
                action_kind: TAG_SWAP_PINNED,
                pool_idx,
                in_asset,
                out_asset,
                amount_in,
                min_amount_out,
                executed_amount_out,
                max_slippage_bps,
                deadline_slot,
                nonce,
                pool_id: pool_id.unwrap_or([0u8; 32]),
                pre_balances,
                oracle_prices,
                slacks,
                dual_weights,
                dual_dot_b_minus_s,
                dual_dot_at_y_x,
            },
            AgentVaultAction::RebalancePolytope {
                pool_idx,
                in_asset,
                out_asset,
                amount_in,
                min_amount_out,
                max_slippage_bps,
                deadline_slot,
                nonce,
            } => Self {
                action_kind: TAG_REBALANCE_POLYTOPE,
                pool_idx,
                in_asset,
                out_asset,
                amount_in,
                min_amount_out,
                executed_amount_out,
                max_slippage_bps,
                deadline_slot,
                nonce,
                pool_id: pool_id.unwrap_or([0u8; 32]),
                pre_balances,
                oracle_prices,
                slacks,
                dual_weights,
                dual_dot_b_minus_s,
                dual_dot_at_y_x,
            },
            AgentVaultAction::EmergencyPause {
                deadline_slot,
                nonce,
            } => Self {
                action_kind: TAG_EMERGENCY_PAUSE,
                pool_idx: 0,
                in_asset: 0,
                out_asset: 0,
                amount_in: 0,
                min_amount_out: 0,
                executed_amount_out: 0,
                max_slippage_bps: 0,
                deadline_slot,
                nonce,
                pool_id: [0u8; 32],
                pre_balances,
                oracle_prices,
                slacks,
                dual_weights,
                dual_dot_b_minus_s,
                dual_dot_at_y_x,
            },
        }
    }

    /// Encode with leading `IX_EXECUTE_TYPED_ACTION` (`2u8`) opcode matching
    /// `dreggference-agent-vault::wire::ExecuteTypedActionArgs::encode`.
    pub fn encode(&self) -> Result<Vec<u8>, SchemaError> {
        if self.action_kind > TAG_EMERGENCY_PAUSE {
            return Err(SchemaError::UnknownActionTag(self.action_kind as u64));
        }
        if self.slacks.len() != self.dual_weights.len() {
            return Err(SchemaError::WitnessLengthMismatch {
                slacks: self.slacks.len(),
                dual_weights: self.dual_weights.len(),
            });
        }
        check_bound("num_rows", self.slacks.len() as u64, MAX_POLYTOPE_ROWS as u64)?;
        let mut out = Vec::with_capacity(
            1 + 4
                + 24
                + 2
                + 16
                + 32
                + MAX_ASSETS * 16
                + 1
                + self.slacks.len() * 16
                + self.dual_weights.len() * 8
                + 32,
        );
        out.push(IX_EXECUTE_TYPED_ACTION);
        out.push(self.action_kind);
        out.push(self.pool_idx);
        out.push(self.in_asset);
        out.push(self.out_asset);
        out.extend_from_slice(&self.amount_in.to_le_bytes());
        out.extend_from_slice(&self.min_amount_out.to_le_bytes());
        out.extend_from_slice(&self.executed_amount_out.to_le_bytes());
        out.extend_from_slice(&self.max_slippage_bps.to_le_bytes());
        out.extend_from_slice(&self.deadline_slot.to_le_bytes());
        out.extend_from_slice(&self.nonce.to_le_bytes());
        out.extend_from_slice(&self.pool_id);
        for b in &self.pre_balances {
            out.extend_from_slice(&b.to_le_bytes());
        }
        for p in &self.oracle_prices {
            out.extend_from_slice(&p.to_le_bytes());
        }
        out.push(self.slacks.len() as u8);
        for s in &self.slacks {
            out.extend_from_slice(&s.to_le_bytes());
        }
        for y in &self.dual_weights {
            out.extend_from_slice(&y.to_le_bytes());
        }
        out.extend_from_slice(&self.dual_dot_b_minus_s.to_le_bytes());
        out.extend_from_slice(&self.dual_dot_at_y_x.to_le_bytes());
        Ok(out)
    }

    /// Decode a full Solana instruction starting with `IX_EXECUTE_TYPED_ACTION` (`2u8`).
    pub fn decode_instruction(bytes: &[u8]) -> Result<Self, SchemaError> {
        let (&op, body) = bytes
            .split_first()
            .ok_or(SchemaError::InvalidWireLength(0))?;
        if op != IX_EXECUTE_TYPED_ACTION {
            return Err(SchemaError::InvalidInstructionOpcode {
                got: op,
                expected: IX_EXECUTE_TYPED_ACTION,
            });
        }
        Self::decode_body(body)
    }

    /// Decode the post-opcode instruction body, matching
    /// `dreggference-agent-vault::wire::ExecuteTypedActionArgs::decode` byte-for-byte.
    pub fn decode_body(mut cur: &[u8]) -> Result<Self, SchemaError> {
        fn take<'a>(c: &mut &'a [u8], n: usize, total_len: usize) -> Result<&'a [u8], SchemaError> {
            if c.len() < n {
                return Err(SchemaError::InvalidWireLength(total_len));
            }
            let (h, t) = c.split_at(n);
            *c = t;
            Ok(h)
        }
        let total_len = cur.len();
        let action_kind = take(&mut cur, 1, total_len)?[0];
        if action_kind > TAG_EMERGENCY_PAUSE {
            return Err(SchemaError::UnknownActionTag(action_kind as u64));
        }
        let pool_idx = take(&mut cur, 1, total_len)?[0];
        let in_asset = take(&mut cur, 1, total_len)?[0];
        let out_asset = take(&mut cur, 1, total_len)?[0];
        let amount_in = u64::from_le_bytes(take(&mut cur, 8, total_len)?.try_into().expect("8"));
        let min_amount_out =
            u64::from_le_bytes(take(&mut cur, 8, total_len)?.try_into().expect("8"));
        let executed_amount_out =
            u64::from_le_bytes(take(&mut cur, 8, total_len)?.try_into().expect("8"));
        let max_slippage_bps =
            u16::from_le_bytes(take(&mut cur, 2, total_len)?.try_into().expect("2"));
        let deadline_slot =
            u64::from_le_bytes(take(&mut cur, 8, total_len)?.try_into().expect("8"));
        let nonce = u64::from_le_bytes(take(&mut cur, 8, total_len)?.try_into().expect("8"));
        let pool_id: [u8; 32] = take(&mut cur, 32, total_len)?.try_into().expect("32");
        let mut pre_balances = [0u64; MAX_ASSETS];
        for slot in &mut pre_balances {
            *slot = u64::from_le_bytes(take(&mut cur, 8, total_len)?.try_into().expect("8"));
        }
        let mut oracle_prices = [0u64; MAX_ASSETS];
        for slot in &mut oracle_prices {
            *slot = u64::from_le_bytes(take(&mut cur, 8, total_len)?.try_into().expect("8"));
        }
        let num_rows = take(&mut cur, 1, total_len)?[0] as usize;
        check_bound("num_rows", num_rows as u64, MAX_POLYTOPE_ROWS as u64)?;
        let mut slacks = Vec::with_capacity(num_rows);
        for _ in 0..num_rows {
            slacks.push(i128::from_le_bytes(
                take(&mut cur, 16, total_len)?.try_into().expect("16"),
            ));
        }
        let mut dual_weights = Vec::with_capacity(num_rows);
        for _ in 0..num_rows {
            dual_weights.push(u64::from_le_bytes(
                take(&mut cur, 8, total_len)?.try_into().expect("8"),
            ));
        }
        let dual_dot_b_minus_s =
            i128::from_le_bytes(take(&mut cur, 16, total_len)?.try_into().expect("16"));
        let dual_dot_at_y_x =
            i128::from_le_bytes(take(&mut cur, 16, total_len)?.try_into().expect("16"));
        if !cur.is_empty() {
            return Err(SchemaError::InvalidWireLength(total_len));
        }
        Ok(Self {
            action_kind,
            pool_idx,
            in_asset,
            out_asset,
            amount_in,
            min_amount_out,
            executed_amount_out,
            max_slippage_bps,
            deadline_slot,
            nonce,
            pool_id,
            pre_balances,
            oracle_prices,
            slacks,
            dual_weights,
            dual_dot_b_minus_s,
            dual_dot_at_y_x,
        })
    }
}
