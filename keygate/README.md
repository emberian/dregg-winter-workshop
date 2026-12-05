# keygate

[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-34d399?style=flat-square)](LICENSE-APACHE)

A non-possession credential broker and process-isolated signing boundary in Rust for autonomous agents using HTTPS/LLM API keys, service tokens, and Solana Ed25519 keys.

Agents never hold raw API secrets or private signing keys and never assemble arbitrary upstream requests or raw Solana instructions. Sealed secrets stay in `SecretBytes` (`zeroize` on drop, redacted `Debug`, no `Serialize`) inside a hardened broker process that enforces attenuated macaroons, closed deterministic CBOR action schemas, owner-signed spending and allowlist limits, `< 17 ms` post-quantum verbatim-hygiene guardrails, `fdatasync` audit-before-effect journaling, and `< 100 µs` stream revocation.

- **Protocol & operational contract:** [`SPEC.md`](SPEC.md)
- **Security audit ledger & benchmarks:** [`HARDENING.md`](HARDENING.md)

## Architecture

### Closed-Action Solana Vault Signing (`keygate-solana-policy`, `keygate-broker::solana_vault`)
- **Closed deterministic CBOR grammar (`DcborTreeAut`):** Agents submit only canonical, zero-free-text typed actions (`SwapPinned`, `Rebalance`, `EmergencyPause`). Arbitrary instructions, unknown CBOR tags, unpinned pools, and free-text memos are rejected before policy evaluation.
- **Owner-signed limits (`PolicyEngine`):** Bound to `(vault_id, owner_pubkey, broker_pubkey)`, enforcing pinned DEX pool allowlists, exact integer slippage floors (`ceil_bps_floor`), monotonic high-water-mark cumulative drawdown floors, per-action notional caps (`div_ceil` USD rounding), sliding-window slot velocity caps, epoch spend caps, and per-asset concentration bounds in overflow-safe `i128` arithmetic.
- **Policy-rotation lock & audit-before-effect (`SolanaVaultSigner`):** `PreparedAction` pins `policy_version`, `policy_hash`, pre-balances, oracle prices, and `executed_amount_out` so `commit()` refuses stale actions after a policy update. Every signature is released only after persisting an `fdatasync`ed record to the `0600` audit log.

### Off-Chain Inference-Channel Signing (`TAG_SIGN_CHANNEL_STATE = 4`)
An agent paying a worker across many prompts through a [`dreggference`](https://github.com/emberian/dreggference) `DRGCHN01` channel needs the user's Ed25519 signature on each state update. `keygate` derives and retains that key internally and signs only the 127-byte channel state message `"DRGCHN/STATE/v1" || channel_id || seq || cum_fee || settled_mmr_root || receipt_leaf` (which cannot parse as a Solana transaction message).

Over a Unix socket, the broker checks the owner-signed channel policy (including the single authorized caller UID) and refuses unless:
- `seq` strictly advances (`1 <= seq - last_seq <= 2^20`);
- `cum_fee == last_cum_fee + delta_fee <= deposit_cap` and `delta_fee <= max_fee_per_prompt`;
- cumulative fees signed within `window_secs` on the broker's clock stay within `window_fee_cap`;
- `settled_freivalds_ok` is set.

Each signature waits for an `fdatasync`ed audit entry and durable ledger replacement so restarts preserve state.

```sh
keygate channel key --key-id "$KEY_ID"                      # operator: channel user pubkey
keygate channel sign-policy ... < owner-seed.hex            # owner, offline
keygate channel set-policy --policy-file policy.hex         # operator
# Or authorize with a WebAuthn passkey instead of an Ed25519 owner seed (SPEC 1.7):
keygate channel passkey-pin --credential-pubkey "$P256_HEX" --rp-id-hash "$RP_HASH" --origin "$ORIGIN" \
  --deposit-cap 1000000 --max-fee-per-prompt 100 --max-window-secs 3600 --window-fee-cap 500   # operator, once
keygate channel passkey-enroll --passkey-id "$PID" --channel-id "$ID" --key-id "$KEY_ID" --agent-uid "$UID" \
  --epoch 1 --deposit-cap 800000 --max-fee-per-prompt 100 --window-secs 3600 --window-fee-cap 500 \
  --authenticator-data "$AUTH_HEX" --client-data-json "$CDJ_HEX" --signature "$SIG_HEX"          # operator, per tap
keygate channel sign --channel-id "$ID" --seq 1 --cum-fee 7 --delta-fee 7 \
  --mmr-root "$ROOT" --receipt-leaf "$LEAF" --settled-freivalds-ok  # agent
```

### `< 17 ms` Post-Quantum `AKIA` Guardrails (`keygate-broker::guardrail`)
`Caveat::GuardrailPolicy` (macaroon binary tag 12, canonical `97 B`) binds `(policy_id, descriptor_pin, verifier_pk)` to any attenuated token (`--guardrail-policy`, `--guardrail-descriptor-pin`, `--guardrail-pk`). `PqGuardrailVerifier` checks `KGR1` receipts (`~198 KiB` decoded, up to `128 B` checked body) pairing a Lean-pinned [`dsig-v2`](https://github.com/emberian/dsig-v2) `NfaAbsenceCircuit::akia()` HVZK WHIR proof with a post-quantum `dsig-agg` XMSS signature in **`16.51 ms` median** (`15.55 ms` end-to-end) inside `Broker::prepare` before ticketing, budget reservation, or upstream network I/O. Missing, oversized (`> 128 B`), or misconfigured receipts fail closed.

### Stream Revocation, Response Guard & Worker Sandboxing
- **Zero-polling stream revocation:** An in-memory `AtomicU64` / `tokio::sync::watch` epoch map severs active SSE and chunked HTTP streams on `revoke`, token expiry, or `SIGTERM` (`< 100 µs` wake, `463 µs` median debug end-to-end, `0` disk reads/s). Key rotation via `set` bumps the version without cutting healthy in-flight streams unless `--cut-existing` is passed.
- **Retry journal & cross-chunk response guard:** A durable ticket journal fails closed on `Uncertain` outcomes to prevent silent double-spends. A suffix-automaton filter (`29–42 MiB/s` per core) withholds any 16 consecutive bytes of active or retired secrets (plus URL/JSON encodings) until explicit `keygate forget`.
- **OS hardening & sandboxed JS workers (`keygate-worker`):**
  - **Linux:** `PR_SET_DUMPABLE = 0`, `RLIMIT_CORE = 0`, `umask 077`, separated-UID `broker.lock`, and Bubblewrap (`bwrap`) + `prlimit` user/PID/network-namespace jails with pinned binary SHA-256 verification (`--check-toolchain-only`). Multi-UID isolation is tested in [`scripts/multiuid-acceptance.sh`](scripts/multiuid-acceptance.sh).
  - **macOS (Darwin):** `ptrace(PT_DENY_ATTACH)`, `RLIMIT_CORE = 0`, `umask 077`, and Seatbelt `sandbox-exec` jails with pinned `--sandbox-exec-bin` / `--sandbox-exec-sha256` checks.

## Measured Performance

| Operation | Measured Result | Notes |
| --- | ---: | --- |
| PQ `AKIA` NFA-absence + XMSS verify (`KGR1`) | **`16.51 ms`** median (`15.55 ms` e2e) | Release build, `~198 KiB` receipt (`<= 128 B` body) |
| Stream revocation wake | **`< 100 µs`** (`463 µs` debug e2e) | In-memory epoch watch; `0` disk I/O on active streams |
| Response-guard scan throughput | **`29–42 MiB/s`** per core | Release build; `50 µs–17 ms` automaton build (`<= 64 KiB` cap) |
| Linux `bwrap` tmpfs `ENOSPC` durability | `799` audit + `405` tickets to full disk | Zero torn records, zero false charges, clean replay |

## Run Locally

```sh
# 1. Closed-action Solana vault and DRGCHN01 channel signing tests
cargo test --release -p keygate-solana-policy && cargo test --release -p keygate-broker --test solana_vault --test channel_vault --test passkey_channel

# 2. Post-quantum AKIA NFA-absence + XMSS guardrail admission tests
cargo test --release -p keygate-broker --test pq_guardrail

# 3. Build the broker CLI and run OS worker sandbox tests (Bubblewrap on Linux, Seatbelt on macOS)
cargo build --release --locked -p keygate && cargo test -p keygate --test worker
```

On Linux, `scripts/multiuid-acceptance.sh ./target/release/keygate` exercises unprivileged multi-UID isolation.

## Workspace Map

| Path | Role |
| --- | --- |
| `crates/keygate-solana-policy/` | Closed dCBOR `DcborTreeAut`, owner-signed spend/velocity/drawdown/allowlist `PolicyEngine`, and `DRGCHN01` channel state grammar |
| `crates/keygate-broker/` | Async broker engine, `SolanaVaultSigner`, durable channel signer, `PqGuardrailVerifier` (`KGR1`), HTTP/Unix gateways, OS hardening |
| `crates/keygate-core/` | Secret sealing, `SecretBytes`, attenuated macaroons (`GuardrailPolicy`), suffix-automaton response guard, ticket journal, `0600` audit log |
| `crates/keygate/` | `keygate` CLI (`init`, `serve`, `set`, `mint`, `revoke`, `forget`, `channel`) and `keygate-worker` Bubblewrap/Seatbelt supervisor |
| `SPEC.md`, `HARDENING.md` | Full operational specification, security review records, and benchmark details |

## Assumptions & Scope

- **Off-chain signing boundary:** `keygate-solana-policy` and `SolanaVaultSigner` enforce policy and produce signatures inside the broker process; callers supply authenticated balance/price snapshots and handle Solana RPC submission. On `DRGCHN01` channels, a compromised agent cannot extract the key, but can request channel updates up to the configured per-prompt, velocity, and deposit caps (`settled_freivalds_ok` is caller-asserted).
- **Dedicated OS user:** Run `keygate serve` under its own OS user (`deployment = "separated"`, the default). Any process sharing the broker UID can read the master key; `separated` mode rejects co-UID callers and plain-HTTP upstreams (`deployment = "development"` is for local testing only).
- **Verbatim-hygiene guardrail scope:** The single-window `AKIA` circuit checks bodies up to `128 B` and matches literal public prefixes (`AKIA`). It catches accidental verbatim leaks without showing plaintext to an auditor, not adversarial re-encoding or splitting; credential non-exfiltration comes from non-possession.
- **Response guard, metering & retries:** The suffix automaton is defense in depth (catches `>= 16`-byte literal runs and fixed URL/JSON encodings; shorter fragments or arbitrary encodings pass). Spend metering applies to text-only requests across Anthropic Messages, OpenAI Chat Completions, and OpenAI Responses. Exact retries of `Uncertain` operations require retaining the original token and request ID; see [`SPEC.md`](SPEC.md).

## Sibling Repositories

| Repository | Role | Live Page |
| --- | --- | --- |
| [**`dreggference`**](https://github.com/emberian/dreggference) | Solana SBF confidential AI inference channels (`DRGCHN01`) & `PTJ1` single-column fraud court | [Explorer](https://emberian.github.io/dreggference/) |
| [**`hfhss`**](https://github.com/emberian/hfhss) | `StreamReinsPIRe-PTQ1`, `Dark-PoUW` / `LPN-PoUW`, `Ext2` 3PC, VDPF splines, `C127` GLU, and `ErasureReceipt`s | [Live Verifier](https://emberian.github.io/hfhss/) |
| [**`llama-dark-pouw`**](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw) | Metal & Vulkan GPU miner/runtime for `PTQ1_0` Matrix-LWE, `LPN-PoUW`, and zero-custodian RLWE over 27B ternary models | — |
| [**`dsig-v2`**](https://github.com/emberian/dsig-v2) | Native `Circle-P256`, `GF(2^64)` binary spine, `WRegion`/Law #1 coprocessors, `Radix8-Ajtai`/`TTRP-PikkuFold`, and Shielded Dark FBA | [Overview](https://emberian.github.io/dsig-v2/) |
| [**`panzk`**](https://github.com/emberian/panzk) | Pancake semantic zkVM, `Circle-P256` + `GF(2^64)` passkeys, `zkTLS` receipts, and zero-copy parsers | [Overview](https://emberian.github.io/panzk/) |
| [**`qsag`**](https://github.com/emberian/qsag) | Native `sol_keccak256` Solana PQ treasury, `Cut-the-Hash` signing, Beam `Hem` / `QSAGIVC2`, and 19-chain migration | [Overview](https://emberian.github.io/qsag/) |
| **`keygate`** *(this repo)* | Non-possession credential broker, policy-gated Solana & channel signing, and PQ output guardrails | — |
| [**`zkml-research`**](https://github.com/emberian/zkml-research) | Open research notes, measurements, and verdicts on verifiable ML and encrypted inference | [Index](https://emberian.github.io/zkml-research/) |
| [**`aikwua`**](https://github.com/emberian/aikwua) | Survey and hiding PQ telemetry-chain proof demo for verifying AI datacenter compute | — |

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).
