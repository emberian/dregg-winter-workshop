# `keygate` — Non-Possession Credential Broker, Isolated Solana Signing & `< 30 ms` PQ Guardrails

[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-34d399?style=flat-square)](LICENSE-APACHE)

`keygate` is a Rust credential broker and non-possession signing boundary (`MIT OR Apache-2.0`) designed for autonomous AI agents operating with HTTPS/LLM API secrets, Git/service tokens, and Solana signing keys.

An untrusted or prompt-injected AI agent **never possesses raw API keys or Ed25519 private keys** and **never constructs arbitrary upstream requests or raw Solana instructions**. Instead, the broker holds sealed secrets inside a hardened OS boundary, enforces attenuable macaroons + `< 30 ms` post-quantum zero-knowledge guardrails + strict typed Solana spending/allowlist limits, durably journals every operation (`fdatasync` audit-before-effect), and cuts active SSE streams in microseconds on revocation or expiry.

---

## Why `keygate` exists

1. **Giving an AI agent a raw API key or Solana hot-wallet key turns any prompt injection into total compromise.** `keygate` separates custody from agency: secrets stay in `SecretBytes` (`zeroize` on `Drop`, redacted `Debug`, no `Display`/`Serialize`) inside a non-dumpable broker process.
2. **Adversarial safety comes from non-possession and closed action schemas, not outbound text filters.** For Solana signing, `keygate-solana-policy` restricts vault agents to a closed 3-tag deterministic CBOR action grammar (`DcborTreeAut`) checked against owner-signed spending caps, slippage floors, drawdown limits, and pool allowlists inside the isolated broker process. For short HTTPS/LLM requests (`<= 128 B`), `keygate` also verifies `< 30 ms` post-quantum zero-knowledge NFA-absence receipts (`KGR1`, `16.51 ms` median) at admission for **accidental verbatim-prefix hygiene** over public patterns (`AKIA`)—never as an adversarial non-exfiltration boundary (which non-possession provides instead).
3. **Streamed APIs and crash recovery create silent double-spend and secret-echo hazards.** `keygate` uses a durable ticket journal for exact retries (`Uncertain` outcomes fail closed), zero-disk-polling in-memory stream revocation (`< 100 µs` wake), and a cross-chunk suffix-automaton response guard that withholds credential reflections even across retired/rotated secrets.

---

## What actually ships today

### 1. Process-Isolated Non-Possession Solana Signing & Spending Limits (`keygate-solana-policy`, `keygate-broker::solana_vault`)
- **Zero key possession & closed typed actions (`DcborTreeAut`)**: the sandboxed agent never sees the Ed25519 signing seed (`SecretBytes`) and submits only canonical, zero-free-text typed actions (`SwapPinned`, `Rebalance`, `EmergencyPause`). Arbitrary instructions, unknown CBOR tags, unpinned pools, and free-text memos are rejected before policy evaluation.
- **Owner-signed spending, velocity, drawdown & allowlist caps (`PolicyEngine`)**:
  - Owner-signed policy bound to `vault_id`, `owner_pubkey`, and `broker_pubkey`.
  - Pinned DEX pool allowlist + exact integer slippage floor (`ceil_bps_floor`).
  - Monotonically ratcheted high-water-mark cumulative drawdown floor (blocks slow-bleed drains).
  - Per-action notional cap, sliding-window slot velocity cap, epoch spend cap, and per-asset position/concentration limits checked in overflow-safe `i128` arithmetic.
  - Policy-update lock: `PreparedAction` binds `policy_version`, `policy_hash`, `pre_balances`, `oracle_prices`, and `executed_amount_out`, so `PolicyEngine::commit()` refuses stale prepared actions whenever the owner rotates limits (`rejects_stale_prepared_action_after_policy_update`).
- **Audit-before-effect signing (`SolanaVaultSigner`)**: persists an `fdatasync`ed audit record to the `0600` audit log *before* committing policy state or signing the canonical action payload with the isolated Ed25519 key in `SecretBytes`.

### 2. Inference-Channel Signing (`TAG_SIGN_CHANNEL_STATE = 4`)

An agent that buys many prompts from one worker through a `DRGCHN01` payment channel needs the channel user's Ed25519 signature after each response. keygate holds that key (derived from the master key; never imported or exported) and signs one thing: the next channel state, `"DRGCHN/STATE/v1" || channel_id || seq || cum_fee || settled_mmr_root || receipt_leaf` (127 bytes, which cannot parse as a Solana transaction message).

The agent submits a closed canonical dCBOR action over the Unix socket. The channel's owner-signed policy names the one uid that may ask, and the broker refuses unless:

- `seq` is strictly greater than the last signed one (by at most 2^20);
- `cum_fee == last_cum_fee + delta_fee <= deposit_cap` and `delta_fee <= max_fee_per_prompt`;
- fees signed within `window_secs`, on the broker's clock, stay within `window_fee_cap`;
- `settled_freivalds_ok` is set.

Each signature is released only after an `fdatasync`ed audit record and a durable replacement of the channel's ledger, so a restart forgets nothing.

A hijacked agent holds no key, but it can still ask: it can pay the channel's own worker up to the per-prompt, velocity and deposit caps. `settled_freivalds_ok` is its own statement that it verified the response; the broker has nothing to check it against.

```sh
keygate channel key --key-id $KEY_ID                       # operator: the channel user's pubkey
keygate channel sign-policy ... < owner-seed.hex           # owner, offline
keygate channel set-policy --policy-file policy.hex        # operator
keygate channel sign --channel-id $ID --seq 1 --cum-fee 7 --delta-fee 7 \
  --mmr-root $ROOT --receipt-leaf $LEAF --settled-freivalds-ok   # agent
```

### 3. `< 30 ms` Post-Quantum Guardrail Admission (`keygate-broker::guardrail`)
- **`Caveat::GuardrailPolicy`** (macaroon binary tag 12, canonical 97 B) binds `(policy_id, descriptor_pin, verifier_pk)` to any attenuated token (`--guardrail-policy`, `--guardrail-descriptor-pin`, `--guardrail-pk`).
- **`PqGuardrailVerifier`** verifies `KGR1` receipts (`~198 KiB` decoded, up to `128 B` checked body per window) combining a Lean-pinned [`dsig-v2`](https://github.com/emberian/dsig-v2) `NfaAbsenceCircuit::akia()` HVZK WHIR PIOP proof with a post-quantum [`dsig-agg`](https://github.com/emberian/dsig-v2) XMSS signature—executed inside `Broker::prepare` *before* ticketing, budget reservation, `AuditEvent::Begin`, or upstream network I/O. Fails closed when absent, oversized (`> 128 B`), or misconfigured.
- **Scope (verbatim hygiene, not adversarial DLP)**: a public literal-prefix NFA (`AKIA`, `128 B` window) catches accidental verbatim prefixes of public credential formats without exposing plaintext to an external prover/auditor; it is **not** an adversarial non-exfiltration boundary (an injected caller can re-encode or split data, and private secrets cannot be placed in a public NFA—`keygate` prevents credential exfiltration via non-possession instead).
- **Measured release latency (`71e03b1`)**: **`16.51 ms` median** / **`15.55 ms` e2e** verification (`< 30 ms` target).

### 4. Hardened Credential Broker, Microsecond Revocation & Darwin/Linux Sandboxing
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
| **Hardening test suite (`HARDENING.md` + new suites)** | `163+` core/broker/CLI + `12` Solana/PQ tests | `cargo clippy --workspace --all-targets -- -D warnings` clean |

---

## Run in 3 Commands

```sh
# 1. Run non-possession Solana signing, spend/velocity/drawdown & allowlist broker tests
cargo test --release -p keygate-solana-policy && cargo test --release -p keygate-broker --test solana_vault --test channel_vault

# 2. Run < 30 ms post-quantum AKIA NFA-absence + XMSS guardrail HTTP & Unix socket tests
cargo test --release -p keygate-broker --test pq_guardrail

# 3. Build the hardened broker CLI and inspect Darwin/Linux deployment commands
cargo build --release --locked -p keygate && ./target/release/keygate --help
```

*(On Linux, run `scripts/multiuid-acceptance.sh ./target/release/keygate` to test genuine multi-UID kernel isolation without root, and `cargo test -p keygate --test worker` to exercise Bubblewrap on Linux or Seatbelt `sandbox-exec` on macOS.)*

---

## Honest Threat Model & Explicit Boundaries

1. **Solana signing boundary:** `keygate-solana-policy` + `SolanaVaultSigner` operate as an **off-chain process-isolated signing & policy boundary** inside `keygate-broker` (enforcing closed typed actions, spending/velocity/drawdown caps, pool allowlists, `policy_version`/`policy_hash` commit locks, and audit-before-effect). Callers supply authenticated balance/price snapshots and handle RPC submission; keygate itself does not submit Solana RPC transactions or replace on-chain program custody.
2. **OS boundary requirement:** Run `keygate serve` under a dedicated OS user (`deployment = "separated"`, the default). Any process sharing the broker's UID can read the master key; `separated` mode refuses co-UID callers and plain-HTTP upstreams (`deployment = "development"` is for local testing only).
3. **PQ guardrail scope & `128 B` window:** The single-window `AKIA` NFA-absence circuit checks bodies up to `AKIA_MAX_BODY_BYTES = 128` bytes (larger bodies are rejected fail-closed under that policy so no trailing bytes go unchecked). Because the NFA is public and matches literal prefixes (`AKIA`), it provides **accidental verbatim-prefix hygiene over public patterns**, not an adversarial non-exfiltration boundary: an injected agent can base64/hex-encode or split strings across calls, and private secret values cannot be embedded in a public circuit. Real secret non-exfiltration in `keygate` comes from the non-possession custody boundary.
4. **Response guard scope:** Defense in depth—catches any 16 consecutive bytes of a secret or fixed URL/JSON re-encodings; shorter fragments, base64, hex, or arbitrary encodings pass.
5. **Spend caps & provider dialects:** Spend bounds hold strictly for text-only requests on priced rows (unmetered server-side tools/media are refused unless opted in). Supported dialects: Anthropic Messages, OpenAI Chat Completions, and OpenAI Responses (not URL-path model APIs such as Gemini `generateContent` or Bedrock).
6. **Retry semantics:** Retain the original token and request ID for exact retries of `uncertain` operations; a refreshed or attenuated token creates a new ticket without inheriting no-resend protection. See [`SPEC.md`](SPEC.md) for the full operational contract.

---

## Workspace Map

| Crate / File | Role |
| --- | --- |
| `crates/keygate-solana-policy` | Closed dCBOR `DcborTreeAut`, owner-signed policy, spend/velocity/drawdown caps & pool allowlists; inference-channel state grammar and policy |
| `crates/keygate-broker` | Async broker engine, `SolanaVaultSigner`, durable channel signer, `PqGuardrailVerifier` (`KGR1`), Unix socket & HTTP gateway, Darwin/Linux hardening |
| `crates/keygate-core` | Sealing, `SecretBytes`, attenuable macaroons (`GuardrailPolicy`), suffix-automaton guard, durable ticket journal & `0600` audit log |
| `crates/keygate` | `keygate` CLI (`init`, `serve`, `set`, `mint`, `revoke`, `forget`, `channel`) & `keygate-worker` (Bubblewrap / Seatbelt JS handler supervisor) |
| `SPEC.md`, `HARDENING.md` | Full design contract, 3-round security audit ledger & measured benchmarks |

---

## Constellation

| Repository | Role | Live Page |
| --- | --- | --- |
| [**`dreggference`**](https://github.com/emberian/dreggference) | Solana SBF confidential inference marketplace, Dark FBA (`FBA1`) & `PTJ1` single-column fraud court | [Explorer](https://emberian.github.io/dreggference/) |
| [**`hfhss`**](https://github.com/emberian/hfhss) | Dark-PoUW blind encrypted inference, `Ext2` 3PC, smudging-free threshold decrypt & `1,072 B` `ErasureReceipt`s | [Live Verifier](https://emberian.github.io/hfhss/) |
| [**`llama-dark-pouw`**](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw) | Metal & Vulkan GPU miner/runtime for `PTQ1_0` Matrix-LWE & `LPN-PoUW` over 27B ternary models | — |
| [**`dsig-v2`**](https://github.com/emberian/dsig-v2) | Law #1 Lean-emitted ZK coprocessors, shared bit-table spine & 3-custodian `Ext5` Dark FBA | [Overview](https://emberian.github.io/dsig-v2/) |
| [**`panzk`**](https://github.com/emberian/panzk) | Pancake semantic zkVM + zero-knowledge WebAuthn ES256 passkey verifier (`113–132 ms` setup) | [Overview](https://emberian.github.io/panzk/) |
| [**`qsag`**](https://github.com/emberian/qsag) | PQ threshold signing (`Cut-the-Hash`), `< 4.1 ms` Beam aggregation (`Hem` / `QSAGIVC2`) & 19-chain migration | [Overview](https://emberian.github.io/qsag/) |
| **`keygate`** *(this repo)* | Non-possession credential broker, isolated Solana signing with spend/allowlist caps & `< 30 ms` PQ guardrails | — |

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option.
