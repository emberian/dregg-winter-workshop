# `keygate` — Non-Possession Solana AI Agent Vaults, `< 30 ms` PQ Guardrails & OS-Isolated Credential Broker

[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-34d399?style=flat-square)](LICENSE-APACHE)

`keygate` is a Rust credential broker and non-possession signing boundary (`MIT OR Apache-2.0`) designed for autonomous AI agents operating with API secrets, Git/service tokens, and Solana treasury vaults.

An untrusted or prompt-injected AI agent **never possesses raw API keys or Ed25519 private keys** and **never constructs arbitrary upstream requests or raw Solana instructions**. Instead, the broker holds sealed secrets inside a hardened OS boundary, validates attenuable macaroons + `< 30 ms` post-quantum zero-knowledge guardrails + closed dCBOR action grammars + convex risk polytopes, durably journals every operation (`fdatasync` audit-before-effect), and cuts active SSE streams in microseconds on revocation or expiry.

---

## Why `keygate` exists

1. **Giving an AI agent a raw API key or Solana hot-wallet key turns any prompt injection into total compromise.** `keygate` separates custody from agency: secrets stay in `SecretBytes` (`zeroize` on `Drop`, redacted `Debug`, no `Display`/`Serialize`) inside a non-dumpable broker process.
2. **Regex prompt filters and free-text tool calls are easily bypassed.** For HTTPS/LLM traffic, `keygate` enforces Lean-pinned post-quantum zero-knowledge NFA-absence receipts (`KGR1`) at admission (`16.51 ms` median). For Solana agent vaults, `keygate-solana-policy` restricts agents to a closed 3-tag deterministic CBOR tree automaton (`DcborTreeAut`) checked against an owner-signed convex risk polytope (`A x' <= b`) with explicit Farkas dual & primal slack witnesses.
3. **Streamed APIs and crash recovery create silent double-spend and secret-echo hazards.** `keygate` uses a durable ticket journal for exact retries (`Uncertain` outcomes fail closed), zero-disk-polling in-memory stream revocation (`< 100 µs` wake), and a cross-chunk suffix-automaton response guard that withholds credential reflections even across retired/rotated secrets.

---

## What actually ships today

### 1. Non-Possession Solana AI Agent Vault Boundary (`keygate-solana-policy`, `keygate-broker::solana_vault`)
- **Closed dCBOR action automaton (`DcborTreeAut`)**: accepts only three canonical, zero-free-text typed actions (`TAG_SWAP_PINNED`, `TAG_REBALANCE_POLYTOPE`, `TAG_EMERGENCY_PAUSE`). Arbitrary instructions, unknown CBOR tags, unpinned pools, and free-text memos are rejected before policy evaluation.
- **Deterministic mathematical risk invariants (`PolicyEngine`)**:
  - Owner-signed `SignedVaultPolicy` bound to `vault_id`, `owner_pubkey`, and `broker_pubkey`.
  - Pinned DEX pool allowlist + exact integer oracle slippage floor (`ceil_bps_floor`).
  - Monotonically ratcheted high-water-mark cumulative drawdown limit (blocks slow-bleed drains).
  - Sliding-window slot velocity cap + epoch spend cap (blocks burst drains).
  - Convex risk polytope `A x' <= b` over up to `MAX_ASSETS` portfolio balances with explicit primal slack & Farkas dual witness (`PolytopeWitness`).
  - Policy-drift lock: `PreparedAction` binds `policy_version`, `policy_hash`, `pre_balances`, `oracle_prices`, and `executed_amount_out`, and `PolicyEngine::commit()` refuses stale prepared actions after any owner-signed policy update (`rejects_stale_prepared_action_after_policy_update`).
- **Audit-before-effect `ExecuteTypedActionArgs` signing (`SolanaVaultSigner`)**: persists an `fdatasync`ed `AuditEvent::Begin` to the `0600` audit log *before* committing policy state or emitting & Ed25519-signing canonical `ExecuteTypedActionWire` instruction bytes (`IX_EXECUTE_TYPED_ACTION = 2u8`, matching [`dreggference-agent-vault`](https://github.com/emberian/dreggference) byte-for-byte) using the isolated key in `SecretBytes`.

### 2. `< 30 ms` Post-Quantum Guardrail Admission (`keygate-broker::guardrail`)
- **`Caveat::GuardrailPolicy`** (macaroon binary tag 12, canonical 97 B) binds `(policy_id, descriptor_pin, verifier_pk)` to any attenuated token (`--guardrail-policy`, `--guardrail-descriptor-pin`, `--guardrail-pk`).
- **`PqGuardrailVerifier`** verifies `KGR1` receipts (`~198 KiB` decoded, up to `128 B` checked body per window) combining a Lean-pinned [`dsig-v2`](https://github.com/emberian/dsig-v2) `NfaAbsenceCircuit::akia()` HVZK WHIR PIOP proof with a post-quantum [`dsig-agg`](https://github.com/emberian/dsig-v2) XMSS signature—executed inside `Broker::prepare` *before* ticketing, budget reservation, `AuditEvent::Begin`, or upstream network I/O. Fails closed when absent or misconfigured.
- **Measured release latency (`71e03b1`)**: **`16.51 ms` median** / **`15.55 ms` e2e** verification (`< 30 ms` target).

### 3. Hardened Credential Broker, Microsecond Revocation & Darwin/Linux Sandboxing
- **Zero-polling stream revocation**: in-memory `AtomicU64` / `tokio::sync::watch` epoch map cuts active SSE/chunked streams on `revoke`, token expiry, or `SIGTERM` (`< 100 µs` wake, `463 µs` median debug e2e, `0` disk reads/sec on streams). Routine `set` rotation bumps key version without severing healthy in-flight streams unless `--cut-existing` is passed.
- **Cross-chunk response guard**: suffix automaton (`29–42 MiB/s` per core) withholds any 16 consecutive bytes of active or retired secrets (plus URL/JSON re-encodings) until explicit `keygate forget`.
- **Cross-platform OS hardening & worker jails**:
  - **Linux**: `PR_SET_DUMPABLE = 0`, `RLIMIT_CORE = 0`, `umask 077`, separated-UID `broker.lock`, Bubblewrap (`bwrap`) + `prlimit` user/PID/network-namespace JavaScript worker jail with pinned binary SHA-256 checks (`keygate-worker --check-toolchain-only`), real 192 KiB tmpfs `ENOSPC` test, and real multi-UID user-namespace acceptance (`scripts/multiuid-acceptance.sh`).
  - **macOS (Darwin)**: `ptrace(PT_DENY_ATTACH)`, `RLIMIT_CORE = 0`, `umask 077`, and Seatbelt `sandbox-exec` worker sandboxing with pinned `--sandbox-exec-bin` / `--sandbox-exec-sha256` verification.

---

## Measured Benchmarks & Security Hardening

Three independent security hardening rounds (`46/46` mutation checks caught, `6/6` third-round reproducers inverted) are logged finding-by-finding in [`HARDENING.md`](HARDENING.md):

| Quantity | Measured Result | Notes |
| --- | ---: | --- |
| **PQ AKIA NFA-absence + XMSS guardrail verify** | **`16.51 ms`** median (`15.55 ms` e2e) | Release build, `~198 KiB` `KGR1` receipt (`< 30 ms` target) |
| **Stream revocation wake (in-memory)** | **`< 100 µs`** (`463 µs` median debug e2e) | `0` disk reads/decrypts per second on active SSE streams |
| **Response guard scan throughput** | **`29–42 MiB/s`** per core | Release build; `50 µs`–`17 ms` automaton build up to `64 KiB` cap |
| **Full-filesystem `ENOSPC` resilience (Linux `bwrap`)** | `799` audit + `405` tickets → `ENOSPC` | Zero torn records, zero false charges, clean replay on recovery |
| **Hardening test suite (`HARDENING.md` + new suites)** | `163+` core/broker/CLI + `10` vault/PQ tests | `cargo clippy --workspace --all-targets -- -D warnings` clean |

---

## Run in 3 Commands

```sh
# 1. Run non-possession Solana Agent Vault policy, drawdown/velocity, polytope & broker signing tests
cargo test --release -p keygate-solana-policy && cargo test --release -p keygate-broker --test solana_vault

# 2. Run < 30 ms post-quantum AKIA NFA-absence + XMSS guardrail HTTP & Unix socket tests
cargo test --release -p keygate-broker --test pq_guardrail

# 3. Build the hardened broker CLI and inspect Darwin/Linux deployment commands
cargo build --release --locked -p keygate && ./target/release/keygate --help
```

*(On Linux, run `scripts/multiuid-acceptance.sh ./target/release/keygate` to test genuine multi-UID kernel isolation without root, and `cargo test -p keygate --test worker` to exercise Bubblewrap on Linux or Seatbelt `sandbox-exec` on macOS.)*

---

## Honest Threat Model & Explicit Boundaries

1. **Solana Agent Vault on-chain settlement scope:** `SolanaVaultSigner` enforces the non-possession policy engine (including `policy_version`/`policy_hash` lock across `prepare`/`commit`) and directly emits & Ed25519-signs canonical `ExecuteTypedActionArgs` instruction wire bytes matching [`dreggference-agent-vault`](https://github.com/emberian/dreggference) byte-for-byte. However, RPC transaction submission lies with the caller, and `dreggference-agent-vault` is currently a Pinocchio SBF policy-guard PDA that validates signed state transitions without executing live SPL Token / DEX CPI or reading on-chain oracle accounts yet.
2. **OS boundary requirement:** Run `keygate serve` under a dedicated OS user (`deployment = "separated"`, the default). Any process sharing the broker's UID can read the master key; `separated` mode refuses co-UID callers and plain-HTTP upstreams (`deployment = "development"` is for local testing only).
3. **PQ guardrail body window:** The single-window `AKIA` NFA-absence circuit checks bodies up to `AKIA_MAX_BODY_BYTES = 128` bytes (larger bodies are rejected fail-closed under that policy so no trailing bytes go unchecked).
4. **Response guard scope:** Defense in depth—catches any 16 consecutive bytes of a secret or fixed URL/JSON re-encodings; shorter fragments, base64, hex, or arbitrary encodings pass.
5. **Spend caps & provider dialects:** Spend bounds hold strictly for text-only requests on priced rows (unmetered server-side tools/media are refused unless opted in). Supported dialects: Anthropic Messages, OpenAI Chat Completions, and OpenAI Responses (not URL-path model APIs such as Gemini `generateContent` or Bedrock).
6. **Retry semantics:** Retain the original token and request ID for exact retries of `uncertain` operations; a refreshed or attenuated token creates a new ticket without inheriting no-resend protection. See [`SPEC.md`](SPEC.md) for the full operational contract.

---

## Workspace Map

| Crate / File | Role |
| --- | --- |
| `crates/keygate-solana-policy` | Closed dCBOR `DcborTreeAut`, `VaultPolicy`, drawdown/velocity engine & convex risk polytope `A x' <= b` |
| `crates/keygate-broker` | Async broker engine, `SolanaVaultSigner`, `PqGuardrailVerifier` (`KGR1`), Unix socket & HTTP gateway, Darwin/Linux hardening |
| `crates/keygate-core` | Sealing, `SecretBytes`, attenuable macaroons (`GuardrailPolicy`), suffix-automaton guard, durable ticket journal & `0600` audit log |
| `crates/keygate` | `keygate` CLI (`init`, `serve`, `set`, `mint`, `revoke`, `forget`) & `keygate-worker` (Bubblewrap / Seatbelt JS handler supervisor) |
| `SPEC.md`, `HARDENING.md` | Full design contract, 3-round security audit ledger & measured benchmarks |

---

## Constellation

| Repository | Role | Live Page |
| --- | --- | --- |
| [**`dreggference`**](https://github.com/emberian/dreggference) | Solana SBF confidential inference marketplace, Dark FBA (`FBA1`), `PTJ1` fraud disputes & Agent Vault | [Explorer](https://emberian.github.io/dreggference/) |
| [**`hfhss`**](https://github.com/emberian/hfhss) | Dark-PoUW blind encrypted inference, `Ext2` 3PC nonlinearities, `1,072 B` `ErasureReceipt`s & Lean proofs | [Live Verifier](https://emberian.github.io/hfhss/) |
| [**`llama-dark-pouw`**](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw) | Metal & Vulkan GPU miner/runtime for `PTQ1_0` Matrix-LWE & `LPN-PoUW` over 27B ternary models | — |
| [**`dsig-v2`**](https://github.com/emberian/dsig-v2) | Law #1 Lean-emitted ZK coprocessors, shared bit-table spine & 3-custodian `Ext5` Dark FBA | [Overview](https://emberian.github.io/dsig-v2/) |
| [**`panzk`**](https://github.com/emberian/panzk) | Pancake semantic zkVM + zero-knowledge WebAuthn ES256 passkey verifier (`113–132 ms` setup) | [Overview](https://emberian.github.io/panzk/) |
| [**`qsag`**](https://github.com/emberian/qsag) | PQ threshold signing (`Cut-the-Hash`), `< 4.1 ms` Beam aggregation (`Hem` / `QSAGIVC2`) & 19-chain migration | [Overview](https://emberian.github.io/qsag/) |
| **`keygate`** *(this repo)* | Non-possession credential broker, Solana Agent Vault risk-polytope engine & `< 30 ms` PQ guardrails | — |

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option.
