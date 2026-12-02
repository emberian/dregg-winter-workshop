# `dreggference-agent-vault`: Solana SBF Compute Unit Benchmarks & Security Specification

`dreggference-agent-vault` is a `#![no_std]` + `alloc`, zero-Anchor `pinocchio` Solana SBF program enforcing deterministic capability, velocity, cumulative drawdown, and convex risk-polytope (`A x' <= b`) invariants for AI agent vaults.

## Security Model (Compromised-Agent Threat Model)

Every invariant enforced by the paired off-chain `keygate` broker policy engine (`keygate-solana-policy` + `keygate-broker::SolanaVaultSigner`) and this on-chain Solana SBF vault program holds mathematically **even when the LLM agent is 100% compromised by prompt injection**:

1. **Non-Possession of Private Keys**: The sandboxed agent never accesses Ed25519 private keys and never constructs arbitrary Solana instructions, arbitrary accounts, or free-text memos/calldata. It submits only closed, zero-free-text typed actions (`SwapPinned`, `RebalancePolytope`, `EmergencyPause`).
2. **Owner-Only Policy Authority**: `UpdatePolicy` strictly requires the vault `owner` signature (`VaultError::UnauthorizedOwner = 6004`). A compromised agent or broker signer cannot relax drawdown caps, add honeypot pools, or remove polytope rows.
3. **Pinned Pool Registry & Exact Oracle Slippage Floor**: Every swap/rebalance must reference an owner-pinned `(pool_idx, pool_id, in_asset, out_asset, max_slippage_bps)` entry and satisfy the overflow-proof `u128` exact ceil slippage floor against reference oracle prices:
   `min_amount_out * price_out >= ceil(amount_in * price_in * (10_000 - max_slippage_bps) / 10_000)`.
4. **Cumulative Drawdown & Epoch Velocity Caps**: Even a slow-bleed attack executing repeated tiny swaps across epochs (each individually below the per-pool slippage cap) is halted deterministically when post-trade NAV falls below `ceil(high_water_mark_usd * (10_000 - max_drawdown_bps) / 10_000)` (`VaultError::CumulativeDrawdownBreached = 6017`), where `high_water_mark_usd` ratchets upward on gains and never lowers on losses. Per-epoch cumulative notional spend is bounded by `epoch_spend_cap` (`VaultError::EpochSpendCapExceeded = 6016`).
5. **Convex Risk Polytope (`A x' <= b`) & Farkas/Slack Witness**: Every post-trade balance vector `x'` over up to 8 assets is checked in overflow-safe `i128` arithmetic against up to 16 signed linear constraints `A_i · x' <= b_i` (position concentration caps, minimum stablecoin floors, leverage/collateral ratios, gross risk budgets), verifying:
   - Exact primal slack witness: `slacks[i] == b_i - (A x')_i >= 0` (`VaultError::PolytopeBreached = 6018`, `VaultError::ForgedSlackWitness = 6019`),
   - Exact Farkas dual consistency identity for non-negative dual weights `y >= 0`: `y^T (b - s) == (A^T y)^T x'` (`VaultError::ForgedDualWitness = 6020`), with at least one active dual weight required on `RebalancePolytope` (`VaultError::MissingDualWeight = 6024`).
6. **Replay & Expiry Protection**: Strict monotonic sequence (`nonce == config.nonce + 1`) and Solana `Clock` slot deadline (`clock.slot <= deadline_slot`).

## On-Chain Account Layout

| Account | PDA Seeds | Fixed Size |
|---|---|---|
| `AgentVaultConfig` | `["agent-vault", owner, vault_seed.to_le_bytes()]` | `2,064` bytes |

- Supports up to `8` assets, `16` owner-pinned pools (`36` bytes each), and `16` linear risk polytope rows (`80` bytes each, `i64` coefficients + `i128` RHS).
- Compiled SBF binary (`target/deploy/dreggference_agent_vault.so`): **`62 KB`**, zero stack-frame overflows (all SBF frames well below the 4,096-byte limit).

## Real SBF Compute Unit Benchmarks (`LiteSVM`, Agave SBF v4.0.0)

Measured directly against the compiled `target/deploy/dreggference_agent_vault.so` binary over **8 active portfolio assets** (`tests/svm_agent_vault.rs::cu_benchmark_init_update_and_execute_4_8_16_polytope_rows`):

| Polytope Constraints (`M × 8`) | `InitVault` | `ExecuteTypedAction` (`SwapPinned`) | `ExecuteTypedAction` (`RebalancePolytope`) | `UpdatePolicy` | Target Budget (`< 60,000 CU`) |
|---:|---:|---:|---:|---:|:---:|
| **4 rows** | **7,082 CU** | **13,879 CU** | **13,889 CU** | **5,009 CU** | Pass (`23.1%` of budget) |
| **8 rows** | **11,270 CU** | **20,647 CU** | **20,657 CU** | **7,881 CU** | Pass (`34.4%` of budget) |
| **16 rows** | **16,647 CU** | **34,173 CU** | **34,183 CU** | **13,626 CU** | Pass (`57.0%` of budget) |

Scaling is strictly linear at **~1,691 CU per additional 8-asset polytope constraint row** (covering both primal `A_i · x' <= b_i` slack verification and the Farkas dual inner-product identity `y^T (b - s) == (A^T y)^T x'` in checked `i128` math).

## Adversarial SBF Verification Suite

All negative tests execute transactions against the real compiled `.so` in `LiteSVM`:

- `rejects_honeypot_pool_not_in_registry`: Rejects both mismatched `pool_id` pubkeys and out-of-range `pool_idx` (`VaultError::PoolNotPinned = 6010`).
- `rejects_slow_bleed_cumulative_drawdown`: Halts repeated small-loss swaps spaced across epochs once cumulative NAV breaches `max_drawdown_bps` below the ratcheted high-water mark (`VaultError::CumulativeDrawdownBreached = 6017`).
- `rejects_polytope_concentration_breach`: Rejects post-trade portfolios violating a linear concentration cap (`VaultError::PolytopeBreached = 6018`).
- `rejects_broker_attempting_policy_escalation`: Rejects a compromised `broker_signer` attempting `UpdatePolicy` (`VaultError::UnauthorizedOwner = 6004`) and unauthorized third parties calling `ExecuteTypedAction` (`VaultError::UnauthorizedBroker = 6005`).
- `rejects_forged_slack_or_overflow_witness`: Rejects tampered slack values (`VaultError::ForgedSlackWitness = 6019`), forged dual sums (`VaultError::ForgedDualWitness = 6020`), all-zero dual weights on rebalance (`VaultError::MissingDualWeight = 6024`), and crafted `i128` overflow dual weights (`VaultError::ArithmeticOverflow = 6021`).
- `rejects_expired_deadline_or_replayed_nonce`: Rejects expired slot deadlines (`VaultError::DeadlineExpired = 6009`), replayed nonces (`VaultError::StaleNonce = 6008`), and per-epoch spend cap breaches (`VaultError::EpochSpendCapExceeded = 6016`), while confirming clean epoch rollover.

## Reproduction

```bash
# Build the Solana SBF .so binary
cargo-build-sbf --manifest-path crates/dreggference-agent-vault/Cargo.toml

# Run all LiteSVM SBF execution tests & exact CU benchmarks
cargo test -p dreggference-agent-vault --test svm_agent_vault -- --nocapture
```
