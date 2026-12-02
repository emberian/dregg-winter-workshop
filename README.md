# `dreggference` — Confidential AI Pool, Sealed-Bid Dark FBA & Objective Slashing on Solana

[![Live Devnet Explorer](https://img.shields.io/badge/Live_Explorer-emberian.github.io%2Fdreggference-38bdf8?style=flat-square)](https://emberian.github.io/dreggference/)
[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-34d399?style=flat-square)](LICENSE-APACHE)

> **Interactive Devnet Explorer, Browser Wallet Workbench & In-Browser Cryptographic Verifier:** [emberian.github.io/dreggference](https://emberian.github.io/dreggference/) · **Contracts Guide:** [`docs/CONTRACTS_INTEGRATION_GUIDE.md`](docs/CONTRACTS_INTEGRATION_GUIDE.md) · **Dark FBA Guide:** [`docs/DARK_FBA_GUIDE.md`](docs/DARK_FBA_GUIDE.md) · **Security Model:** [`docs/SECURITY_MODEL.md`](docs/SECURITY_MODEL.md) · **Formal Verification:** [`docs/FORMAL_VERIFICATION.md`](docs/FORMAL_VERIFICATION.md) · **Validator Smoke:** [`docs/VALIDATOR_SMOKE.md`](docs/VALIDATOR_SMOKE.md)

`dreggference` is a zero-Anchor Pinocchio Solana SBF protocol suite (`MIT OR Apache-2.0`) providing three pure-cryptography on-chain settlement and dispute primitives—backed by Lean 4 (`0 sorry`) formal proofs, real compiled Solana `.so` LiteSVM benchmarks, and a 100% client-side browser explorer & wallet workbench:

1. **`dreggference-program` (Confidential AI Bulletin Board, `$DREGG` Bond Vault & PQ Verifier Primitive):**
   - **Confidential AI On-Chain Verification (Real Today on Bonsai-27B):** Permissionless encrypted prompt/response escrow (`X25519 + TurboSHAKE256 AEAD`), optimistic settlement backed by Token-2022 `$DREGG` (`XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump`) Sybil-capped custodian bond vaults (`70/15/15` USDC/SOL split; `85/15/0` `0%` treasury surcharge in `$DREGG`), **`DPWT` inadmissible-block slashing** (`~295k CU`), **`1,072 B` 3-custodian strict Ed25519-attested `ErasureReceipt` court** (`~206k CU` via native `Ed25519SigVerify` precompile + strict compressed-point/torsion checks), plus **`REFUND_SLASHED_JOB`** escrow recovery.
   - **On-Chain Post-Quantum `Ring71 + OuterLab` Verifier Primitive:** Stateful Agave SBF verifier (**`22` txs**, `<= 1.0M CU/tx`, zero BN254, zero trusted setup, `100%` rent reclaimed) for compact `dsig-v2` PIOP / custody / receipt proofs whose witness compiles into `OuterLab` (verified on `r1`, `n0 = 16` in SBF; full 64-layer 27B transformer folding into `OuterLab` is explicit future work).
2. **`dreggference-darkfba` (`FBA1` MEV-Immune Sealed-Bid Frequent Batch Auctions):** Orders stay sealed across 3 `$DREGG`-bonded custodians in `Ext5` (`304`-bit SPDZ MAC) MPC before clearing (eliminating pre-trade front-running and sandwiching); at settlement, the anonymized `3 B` order tape (zero trader pubkeys) is published on-chain so **1 single Solana tx (`31,178 CU`, `1,014 B`)** checks Farkas primal-dual optimality across `256` orders (`171,993 CU` staged up to `2,000` orders). Permanent hiding of unfilled orders after settlement requires wrapping the Farkas check in a ZK proof.
3. **`dreggference-col-dispute` (`PTJ1` Single-Column `PTQ1_0` Fraud Court):** Proves a single-trit matmul fraud in a signed `4 × 34,816` Ternary Bonsai 2.5 27B output matrix over `mod Q5 = 771,400,770,593` in **`133,567 CU`** (`277 B` tx) using a reusable `1,160 B` authenticated `K = 5120` column cache (byte-exact with `hfhss` `BonsaiAuditReceipt`).

---

## Why `dreggference` exists

- **Public AI APIs and plaintext "decentralized inference" leak every prompt; TEEs rely on opaque silicon trust.** `dreggference` keeps heavy encrypted inference ([`hfhss`](https://github.com/emberian/hfhss) / [`llama-dark-pouw`](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw)) and proving ([`dsig-v2`](https://github.com/emberian/dsig-v2)) off-chain while keeping escrow coordination, `$DREGG` economic slashing, `1,072 B` 3-of-3 erasure verification, and single-column `PTJ1` fraud arbitration permissionless on Solana SBF—zero TEEs, zero BN254 trusted setup.
- **Public mempools leak trading intent before execution.** `dreggference-darkfba` pairs with `dsig-dark-coord`'s 3-custodian `Ext5` MPC so no single custodian sees limit orders before batch freeze, then settles with mathematically optimal Farkas LP clearing on Solana in `31.2k CU`.

---

## Measured Solana SBF Benchmarks (Real Compiled `.so` Binaries in LiteSVM)

| Program / Operation | SBF Compute Units | Signed Tx / Wire | Reference Doc |
| --- | ---: | ---: | --- |
| **`dreggference-darkfba` `op2` (256 orders, inline reveal + Farkas clear)** | **`31,178 CU`** | **`1,014 B`** (`1` tx, `77 B` state) | [`docs/DARKFBA_AND_DISPUTE_CU.md`](docs/DARKFBA_AND_DISPUTE_CU.md) |
| **`dreggference-darkfba` `op1` (256 orders, explicit fills inline / staged)** | **`24,999 CU`** | `755 B` / `242 B` | [`docs/DARKFBA_AND_DISPUTE_CU.md`](docs/DARKFBA_AND_DISPUTE_CU.md) |
| **`dreggference-darkfba` `op1` (2,000 orders, 32.7M lots, staged)** | **`171,993 CU`** | `242 B` | [`docs/DARKFBA_AND_DISPUTE_CU.md`](docs/DARKFBA_AND_DISPUTE_CU.md) |
| **`dreggference-col-dispute` `PTJ1` (`4 × 34,816` Bonsai cell, cached col)** | **`133,564` / `133,567 CU`** | `277 B` (`1,160 B` col cache) | [`docs/DARKFBA_AND_DISPUTE_CU.md`](docs/DARKFBA_AND_DISPUTE_CU.md) |
| **`dreggference-program` Fast Optimistic Lifecycle (`3` txs)** | **`32,485 CU`** | `<= 600 B` inline or `32 B` CID | [`docs/CU_BENCHMARKS.md`](docs/CU_BENCHMARKS.md) |
| **`dreggference-program` `submit_erasure_receipt` (`1,072 B`, 3× strict Ed25519)** | **`206,338 CU`** (precompile + strict point/torsion checks) | `1,072 B` chained + 3× Ed25519 | [`docs/LOCALNET_E2E.md`](docs/LOCALNET_E2E.md) |
| **`dreggference-program` `DPWT` `dispute_winning_tile` (`H_128` inadmissible block)** | **`~295,358 CU`** (`330,040 CU` incl. upload/close) | `1` tx objective slash | [`docs/LOCALNET_E2E.md`](docs/LOCALNET_E2E.md) |
| **`dreggference-program` PQ `Ring71 + OuterLab` Verifier Primitive (`r1`, `n0=16`, `22` steps)** | **`960,064 CU`** peak (`15.05M` total) | `<= 1.0M CU/tx` (`100%` rent reclaimed) | [`docs/LOCALNET_E2E.md`](docs/LOCALNET_E2E.md) |

*(Cold `dreggference-col-dispute` 40-tile authentication of a `K = 5120` column against `Ptq1WeightTree` takes `13,463,220 CU` across 40 txs, amortized across all subsequent jobs/tokens sharing that column.)*

### Lean 4 Formal Assurance (`lean/Dreggference/`, `0 sorry`)
Built offline on `leanprover/lean4:v4.36.0` with **`0 sorry`, `0 admit`, `0 native_decide`** and `#guard_msgs`-pinned `#print axioms` across all 24 apex theorems & falsifiers:
- **`DarkFbaFarkas.lean`**: exact market clearing, individual rationality, strict ITM 100% fill, Weak & Strong LP duality (`Surplus(alt) <= Surplus(fills)`), plus MEV-underfill falsifier.
- **`ColDispute.lean`**: exact `PTQ1_0` trit bounds `{-1, 0, +1}`, zero `i128`/`i64` overflow across `K ∈ {5120, 17408, 34816}`, honest miner never slashed, forged cell deterministically slashed.
- **`VaultInvariants.lean`**: exact `u64` lamport conservation (`70/15/15`, `85/15/0`, `50/50`), unbond slash non-evasion, single-slash isolation, Sybil capture bounds, and `1-of-3` honest custodian erasure bijection.
- **`OuterLabState.lean`**: chunked-vs-monolithic equivalence and computable post-freeze anti-TOCTOU collision extractor *(note cross-job statement binding gap in SBF below)*.

---

## Visual Architecture Posters ([`posters/`](posters/README.md))

| Poster | Preview & Vector PDF |
| --- | --- |
| **01 · `$DREGG` Tokenomics & Slashing** (`70/15/15` vs `85/15/0`, Sybil-capped bonds, `50/50` slash) | [PNG](posters/01-tokenomics.png) · [PDF](posters/01-tokenomics.pdf) · [Typst](posters/01-tokenomics.typ) |
| **02 · On-Chain Solana SBF Flows** (`PromptJob`, `FBA1`, `PTJ1`, `1,072 B` `ErasureReceipt`, `Ring71 + OuterLab`) | [PNG](posters/02-onchain-flows.png) · [PDF](posters/02-onchain-flows.pdf) · [Typst](posters/02-onchain-flows.typ) |
| **03 · Off-Chain Cryptography** (`Dark-PoUW`, `LPN-PoUW`, `Ext2` 3PC, `Ext5` Dark FBA, `C127` Matrix-FHE) | [PNG](posters/03-offchain-crypto.png) · [PDF](posters/03-offchain-crypto.pdf) · [Typst](posters/03-offchain-crypto.typ) |

---

## Live Browser Explorer & Wallet Workbench ([emberian.github.io/dreggference](https://emberian.github.io/dreggference/))

Zero-build static explorer shipped in `docs/` (and `web/`), verified live in headless Chromium at `1360×900` and `390×844` (`0` errors, `0px` overflow):
- **Wallet Standard + Legacy Adapter**: supports Talisman (`window.talismanSol`), Phantom, Solflare, and Backpack (preferring `solana:devnet`, hard-blocking `mainnet-beta`), plus a **1-click ephemeral Devnet burner Ed25519 keypair** and Wallet Debug inspector.
- **Configurable Prompt & Response Padding Policy**: `128 B / 256 B / 512 B` fixed inline buckets + output-token buckets (`32/64/128/256`) + timing-jitter policy with live metadata-leakage breakdown.
- **Pure-JS Client-Side `DFCT`/`DFRS` Crypto & Verifiers**: bit-exact `Ed25519` + `X25519` + `TurboSHAKE256` AEAD matching `dreggference-node/src/crypto.rs`, plus offline real-fixture verifiers for `Ring71 + OuterLab`, 256-order Dark FBA Farkas LP, and `1,072 B` attested `ErasureReceipt`.

---

## Run in 3 Commands

```sh
# 1. Run pure #![no_std] cryptographic, LiteSVM SBF & multi-process node tests
cargo test --release -p dreggference-wire && cargo test --release -p dreggference-node

# 2. Build & verify Dark FBA (31,178 CU) and Bonsai single-column PTJ1 dispute (133,567 CU) SBF binaries
cargo-build-sbf --manifest-path crates/dreggference-darkfba/Cargo.toml && cargo-build-sbf --manifest-path crates/dreggference-col-dispute/Cargo.toml && uv run --no-project --python 3.12 --with solders==0.29.0 python -B crates/dreggference-darkfba/tests/test_sbf.py

# 3. Verify Lean 4 formal proofs offline (0 sorry, 0 native_decide)
cd lean && lake build
```

*(For the live `solana-test-validator` deployment & multi-process HTTP/TCP peer-mesh smoke test, run `./scripts/localnet_validator_smoke.sh` — recorded Program IDs, binary SHA-256s, and confirmed transaction signatures in [`docs/VALIDATOR_SMOKE.md`](docs/VALIDATOR_SMOKE.md), plus [`docs/DEVNET_PREVIEW.md`](docs/DEVNET_PREVIEW.md) and [`docs/LOCALNET_E2E.md`](docs/LOCALNET_E2E.md).)*

---

## Honest Threat Model & Research-Preview Boundaries

Read [`docs/SECURITY_MODEL.md`](docs/SECURITY_MODEL.md) in full before integrating. Every open boundary is stated plainly:

1. **Research-preview / localnet & Devnet only:** Zero programs are deployed to Solana Mainnet-Beta; CLI, explorer, and scripts hard-block `mainnet-beta`.
2. **MEV-Immune Sealed-Bid `Dark FBA` & Post-Clear Tape:** Orders stay sealed across 3 `$DREGG`-bonded custodians in `Ext5` (`304`-bit SPDZ MAC) MPC before clearing (eliminating pre-trade front-running and sandwiching); at settlement (`op1`/`op2`), the **anonymized `3 B` order tape (zero trader pubkeys, including unfilled resting orders)** is published on-chain so 1 single Solana tx (`~31k CU`) checks Farkas primal-dual optimality across `256` orders (up to `2,000` staged). Permanent hiding of unfilled orders after settlement requires wrapping the Farkas check in a ZK proof.
3. **Honest `1,072 B` `ErasureReceipt` boundary:** No cryptography can stop a single dishonest host from copying its own RAM before zeroizing. Under 3-of-3 secret sharing, the `prev_commits`-chained, 3-of-3 strict Ed25519-attested receipt proves (a) live-state SPDZ unlearning consistency and (b) information-theoretic unrecoverability whenever **≥ 1 of 3 custodians** honestly deletes & refreshes `ρ`.
4. **Honest `Ring71 + OuterLab` verifier scope:** `Ring71 + OuterLab` on Solana SBF (`22` txs, zero BN254, zero trusted setup, `100%` rent reclaimed) is a stateful post-quantum verifier primitive for compact `dsig-v2` PIOP / custody / receipt proofs whose witness compiles into `OuterLab` (verified on `r1`, `n0 = 16` in SBF; `n0 = 900` `r2` exceeds Solana's `256 KiB` heap). Full 64-layer 27B transformer folding into `OuterLab` is explicit future work — real Bonsai-27B confidential AI verification today uses optimistic `$DREGG` bonds + `PTJ1` single-column slashing (`~133k CU`) + `DPWT` inadmissible-block slashing (`~295k CU`) + `1,072 B` attested `ErasureReceipt`.
5. **Open SBF composition & worker backend boundaries (tracked in [`docs/SECURITY_MODEL.md`](docs/SECURITY_MODEL.md) §5):**
   - `EagerPqVfhe` cross-job statement binding inside `handle_verify_ring71_step` (binding `job_id || model_root || H(prompt) || H(response)` directly into `OuterLabStatement` rather than trusting responder-chosen `settled_root`).
   - Wiring authenticated `dreggference-col-dispute` (`PTJ1`) fraud verdicts into automatic `$DREGG` bond slashing inside `dreggference-program` (alongside existing `DPWT` `InadmissiblePtq1Block` slashing) and locking all 3 committee custodian bonds at `post_response`. *(Token-2022 mint extension & `src != dst` aliasing checks in `cpi.rs`, `REFUND_SLASHED_JOB`, and strict Ed25519 point/torsion checks are already landed.)*
   - `dreggference-node worker` defaults to **`--backend llama-dark-pouw`** (real `llama-dark-pouw` GGUF inference), offers **`--backend ptq1-matrix`** (real `K = 5120` `PTQ1_0` tiled matmul + `PTJ1` witness emission), and gates the non-LLM CI/localnet protocol harness strictly behind **`--backend mock-echo --allow-mock-echo`** (`MockEchoWorker`).

---

## Workspace Map

| Path | Target | Role |
| --- | --- | --- |
| `crates/dreggference-program` | Solana SBF (Pinocchio) | Confidential AI bulletin board, `$DREGG` bond vaults, `1,072 B` erasure court, `Ring71 + OuterLab` verifier primitive |
| `crates/dreggference-darkfba` | Solana SBF (`18 KiB`) | `FBA1` 256-order single-packet (`31,178 CU`) & 2,000-order staged Farkas LP clearing verifier |
| `crates/dreggference-col-dispute` | Solana SBF (`32 KiB`) | `PTJ1` single-column `PTQ1_0` Bonsai fraud court (`133,567 CU` cached cell) |
| `crates/dreggference-wire` | `#![no_std]` + `alloc` | `Fp61`, `B61Ext5`, `Ring71`, `TurboSHAKE256`, `OuterLabVerifyState`, `ErasureReceipt`, `WinningTileProof` |
| `crates/dreggference-sdk`, `crates/dreggference-node` | Host Rust / Tokio | Typed PDA builders, LiteSVM E2E tests, 3-custodian & worker node (`DirShareBus` & HTTP `PeerHttpServer`) |
| `lean/Dreggference/` | Lean 4.36 (`0 sorry`) | Formal proofs of `OuterLabState`, `ColDispute`, `DarkFbaFarkas`, and `VaultInvariants` |
| `docs/`, `web/`, `posters/` | Static HTML/JS + Typst + MD | GitHub Pages Devnet explorer + wallet workbench, 3 Typst architecture posters, security model, Dark FBA & integration guides |

---

## Constellation

| Repository | Role | Live Page |
| --- | --- | --- |
| **`dreggference`** *(this repo)* | Solana SBF confidential inference marketplace, Dark FBA (`FBA1`) & `PTJ1` single-column fraud court | [Explorer](https://emberian.github.io/dreggference/) |
| [**`hfhss`**](https://github.com/emberian/hfhss) | Dark-PoUW blind encrypted inference, `Ext2` 3PC, smudging-free threshold decrypt & `1,072 B` `ErasureReceipt`s | [Live Verifier](https://emberian.github.io/hfhss/) |
| [**`llama-dark-pouw`**](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw) | Metal & Vulkan GPU miner/runtime for `PTQ1_0` Matrix-LWE & `LPN-PoUW` over 27B ternary models | — |
| [**`dsig-v2`**](https://github.com/emberian/dsig-v2) | Law #1 Lean-emitted ZK coprocessors, shared bit-table spine & 3-custodian `Ext5` Dark FBA | [Overview](https://emberian.github.io/dsig-v2/) |
| [**`panzk`**](https://github.com/emberian/panzk) | Pancake semantic zkVM + zero-knowledge WebAuthn ES256 passkey verifier (`113–132 ms` setup) | [Overview](https://emberian.github.io/panzk/) |
| [**`qsag`**](https://github.com/emberian/qsag) | PQ threshold signing (`Cut-the-Hash`), `< 4.1 ms` Beam aggregation (`Hem` / `QSAGIVC2`) & 19-chain migration | [Overview](https://emberian.github.io/qsag/) |
| [**`keygate`**](https://github.com/emberian/keygate) | Non-possession credential broker, isolated Solana signing with spend/allowlist caps & `< 30 ms` PQ guardrails | — |

## License

Dual-licensed under [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT).
