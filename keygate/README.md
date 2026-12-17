# keygate

[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-34d399?style=flat-square)](LICENSE-APACHE)

A non-possession credential broker and process-isolated signing boundary in Rust for autonomous agents using HTTPS/LLM API keys, service tokens, and Solana Ed25519 keys.

Agents never hold raw API secrets or private signing keys and never assemble arbitrary upstream requests or raw Solana instructions. Sealed secrets stay in `SecretBytes` (`zeroize` on drop, redacted `Debug`, no `Serialize`) inside a hardened broker process that releases them only on attenuated Authmesh grants, closed deterministic CBOR action schemas, owner-signed spending and allowlist limits, `< 17 ms` post-quantum verbatim-hygiene guardrails, `fdatasync` audit-before-effect journaling, and `< 100 µs` stream revocation.

- **Protocol & operational contract:** [`SPEC.md`](SPEC.md)
- **Security audit ledger & benchmarks:** [`HARDENING.md`](HARDENING.md)

## Architecture

### Closed-Action Solana Vault Signing (`keygate-solana-policy`, `keygate-broker::solana_vault`)
- **Closed deterministic CBOR grammar (`DcborTreeAut`):** Agents submit only canonical, zero-free-text typed actions (`SwapPinned`, `Rebalance`, `EmergencyPause`). Arbitrary instructions, unknown CBOR tags, unpinned pools, and free-text memos are rejected before policy evaluation.
- **Owner-signed limits (`PolicyEngine`):** Bound to `(vault_id, owner_pubkey, broker_pubkey)`, enforcing pinned DEX pool allowlists, exact integer slippage floors (`ceil_bps_floor`), monotonic high-water-mark cumulative drawdown floors, per-action notional caps (`div_ceil` USD rounding), sliding-window slot velocity caps, epoch spend caps, and per-asset concentration bounds in overflow-safe `i128` arithmetic.
- **Policy-rotation lock & audit-before-effect (`SolanaVaultSigner`):** `PreparedAction` pins `policy_version`, `policy_hash`, pre-balances, oracle prices, and `executed_amount_out` so `commit()` refuses stale actions after a policy update. Every signature is released only after persisting an `fdatasync`ed record to the `0600` audit log.

### Off-Chain Inference-Tab PayWord Tick Release (`TAG_RELEASE_TAB_TICK = 4`)
An agent paying a worker across many prompts through a [`dreggference`](https://github.com/emberian/dreggference) `DRGTAB01` (`dregg-tab`) post-quantum PayWord escrow needs the next `108 B` `DTIK0001` hash-chain preimage (`H^{max_ticks - tick}(pay_seed)`) for each settled tick. `keygate` derives and retains the tab's `pay_seed` internally (never exporting it) and releases only canonical `DTIK0001` / `DVCH0001` PayWord frames bound to the escrow's `chain_id` and `pay_root` (zero per-tick Ed25519 signatures).

Over a Unix socket, the broker checks the owner-signed `DRGTAB01` tab policy (including the single authorized caller UID) and refuses unless:
- `tick` strictly advances (`1 <= delta_ticks == tick - last_tick <= 4096`) and stays within `max_ticks`;
- `delta_fee == delta_ticks * unit_price <= max_fee_per_prompt` and `cum_fee == last_cum_fee + delta_fee <= deposit_cap`;
- cumulative fees released within `window_secs` on the broker's clock stay within `window_fee_cap`;
- `settled_freivalds_ok` is set.

Each tick release waits for an `fdatasync`ed audit entry, a durable `FsBeltWal` (`QSAGBLT1`) latch write, and atomic ledger replacement so restarts preserve monotonic state.

```sh
keygate channel key --key-id "$KEY_ID"                                          # operator: broker tab authority pubkey
keygate channel settle-dom --program-id "$PROGRAM_HEX" --genesis-hash "$GENESIS_HEX"   # offline: one program on one cluster
keygate channel pay-root --key-id "$KEY_ID" --tab-id "$ID" --chain-id "$CHAIN" \
  --settle-dom "$SETTLE" --max-ticks 1000                                       # operator: PayWord root for that deployment
keygate channel sign-policy ... --settle-dom "$SETTLE" --expiry-epoch "$LAST_DAY" < owner-seed.hex   # owner, offline
keygate channel set-policy --policy-file policy.hex    # operator; the owner's key must be in [broker] channel_owner_pubkeys
# Or authorize with a WebAuthn passkey AND a post-quantum Baggy key instead of an Ed25519 owner seed
# (SPEC 1.7). The passkey alone never authorizes an enrollment:
# The root's id must be in [broker] channel_passkey_roots before it can be pinned (offline):
keygate channel passkey-root-id --credential-pubkey "$P256_HEX" \
  --pq-pk-seed "$BAGGY_PK_SEED" --pq-pk-root "$BAGGY_PK_ROOT"
keygate channel passkey-pin --credential-pubkey "$P256_HEX" --rp-id-hash "$RP_HASH" --origin "$ORIGIN" \
  --pq-pk-seed "$BAGGY_PK_SEED" --pq-pk-root "$BAGGY_PK_ROOT" \
  --deposit-cap 1000000 --max-fee-per-prompt 100 --max-window-secs 3600 --window-fee-cap 500   # operator, once
keygate channel passkey-enroll --passkey-id "$ROOT_ID" --channel-id "$ID" --allowance-id "$ALLOW" \
  --chain-id "$CHAIN" --settle-dom "$SETTLE" --key-id "$KEY_ID" --agent-uid "$UID" \
  --epoch 1 --expiry-epoch "$LAST_DAY" \
  --max-ticks 1000 --unit-price 10 --deposit-cap 800000 --max-fee-per-prompt 100 \
  --window-secs 3600 --window-fee-cap 500 \
  --authenticator-data "$AUTH_HEX" --client-data-json "$CDJ_HEX" --signature "$SIG_HEX" \
  --pq-signature-file pq.sig                                                    # operator, per tap
keygate channel release-tick --tab-id "$ID" --tick 1 --delta-ticks 1 \
  --cum-fee 10 --delta-fee 10 --settled-freivalds-ok                            # agent
```

### `< 17 ms` Post-Quantum `AKIA` Guardrails (`keygate-broker::guardrail`)
`Caveat::GuardrailPolicy` (token caveat body tag 12, canonical `97 B`, discharged by the broker per call) binds `(policy_id, descriptor_pin, verifier_pk)` to any attenuated token (`--guardrail-policy`, `--guardrail-descriptor-pin`, `--guardrail-pk`). `PqGuardrailVerifier` checks `KGR1` receipts (`~198 KiB` decoded, up to `128 B` checked body) pairing a Lean-pinned [`dsig-v2`](https://github.com/emberian/dsig-v2) `NfaAbsenceCircuit::akia()` HVZK WHIR proof with a post-quantum `dsig-agg` XMSS signature in **`16.51 ms` median** (`15.55 ms` end-to-end) inside `Broker::prepare` before ticketing, budget reservation, or upstream network I/O. Missing, oversized (`> 128 B`), or misconfigured receipts fail closed.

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
# 1. Closed-action Solana vault and DRGTAB01 PayWord tab release tests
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
| `crates/keygate-solana-policy/` | Closed dCBOR `DcborTreeAut`, owner-signed spend/velocity/drawdown/allowlist `PolicyEngine`, and `DRGTAB01` (`dregg-tab`) PayWord tab grammar |
| `crates/keygate-broker/` | Async broker engine, `SolanaVaultSigner`, durable `DRGTAB01` PayWord tab releaser, `PqGuardrailVerifier` (`KGR1`), HTTP/Unix gateways, OS hardening |
| `crates/keygate-core/` | Secret sealing, `SecretBytes`, Authmesh grant tokens (`token`, released through `dregg-authmesh`), suffix-automaton response guard, ticket journal, `0600` audit log |
| `crates/keygate/` | `keygate` CLI (`init`, `serve`, `set`, `mint`, `revoke`, `forget`, `channel`) and `keygate-worker` Bubblewrap/Seatbelt supervisor |
| `SPEC.md`, `HARDENING.md` | Full operational specification, security review records, and benchmark details |

## Assumptions & Scope

- **Off-chain signing & PayWord release boundary:** `keygate-solana-policy` and `SolanaVaultSigner` enforce policy and produce signatures inside the broker process; callers supply authenticated balance/price snapshots and handle Solana RPC submission. On `DRGTAB01` tabs, a compromised agent cannot extract `pay_seed`, but can request PayWord tick preimages up to the configured per-prompt, velocity, and deposit caps (`settled_freivalds_ok` is caller-asserted).
- **Dedicated OS user:** Run `keygate serve` under its own OS user (`deployment = "separated"`, the default). Any process sharing the broker UID can read the master key; `separated` mode rejects co-UID callers and plain-HTTP upstreams (`deployment = "development"` is for local testing only).
- **Verbatim-hygiene guardrail scope:** The single-window `AKIA` circuit checks bodies up to `128 B` and matches literal public prefixes (`AKIA`). It catches accidental verbatim leaks without showing plaintext to an auditor, not adversarial re-encoding or splitting; credential non-exfiltration comes from non-possession.
- **Response guard, metering & retries:** The suffix automaton is defense in depth (catches `>= 16`-byte literal runs and fixed URL/JSON encodings; shorter fragments or arbitrary encodings pass). Spend metering applies to text-only requests across Anthropic Messages, OpenAI Chat Completions, and OpenAI Responses. Exact retries of `Uncertain` operations require retaining the original token and request ID; see [`SPEC.md`](SPEC.md).

## Sibling Repositories

| Repository | Role | Live Page |
| --- | --- | --- |
| [**`dreggference`**](https://github.com/emberian/dreggference) | Solana SBF confidential AI inference tabs (`DRGTAB01`) & `PTJ1` single-column fraud court | [Explorer](https://emberian.github.io/dreggference/) |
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
