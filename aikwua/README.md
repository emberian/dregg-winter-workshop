# aikwua

[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-38bdf8?style=flat-square)](LICENSE-APACHE)

**AI kW usage agreements:** a technical survey of proposals for verifying AI datacenter compute (location, workload classification, compute envelopes, model identity, and completeness) paired with a hiding post-quantum telemetry state-chain proof built in Rust and Lean 4 over [`dsig-v2`](https://github.com/emberian/dsig-v2).

- **Landscape synthesis & research mapping:** [`notes/landscape-and-mapping.md`](notes/landscape-and-mapping.md)
- **Topic surveys:** [`notes/survey-lucid-plans-treaty.md`](notes/survey-lucid-plans-treaty.md) (Lucid Computing, AI 2040 Plan A / Plan S, Amodo Design, treaties), [`notes/survey-hardware.md`](notes/survey-hardware.md) (hardware mechanisms, location, TEE/GPU attestation, workload classifiers), [`notes/survey-computation.md`](notes/survey-computation.md) (training/inference verification, model identity, logging)
- **Exploratory probes:** [`notes/probe-witness-encryption.md`](notes/probe-witness-encryption.md) (Praxis witness encryption), [`notes/probe-garbled-ram.md`](notes/probe-garbled-ram.md)

The telemetry proof system ships with two first-class security tiers wired directly to `Dsig.ConcreteSecurity.SecurityTier`: **`Everyday80`** (`>= 80`-bit QROM at `2^40`, `>= 104`-bit classical ROM, default) and **`Standard128`** (`>= 128`-bit QROM at `2^64`, `>= 200`-bit classical ROM, reference).

## Construction

### Anti-Kleptographic PQ Enrollment (`lean/Aikwua/AntiKleptoPq.lean`, `crates/aikwua-telemetry/src/pq_meter.rs`)
Rather than unilateral randomized ECDSA (`ES256`, which exposes a 256-bit/batch nonce subliminal channel), each meter enrolls a static FIPS 204 ML-DSA-65 public-key leaf `(tr, Com(A), t_1)` paired with its enclave secret `sk` (`enrolled_pk_leaf`), eliminating `165 / 175` Keccak-f permutations (`17.5×` dynamic reduction, `staticPk_keccak_reduction`). Each epoch's attestation is deterministically co-committed with a fresh host boundary-diode challenge (`host_nonce_commit`), giving unique attestation tags (`subliminal_channel_capacity_zero`).

### Hiding Cumulative ZK State Chain (`lean/Aikwua/StateChain*.lean`, `crates/aikwua-telemetry/src/state_chain.rs`)
A single Lean-emitted 6-table canonical dCBOR descriptor ([`crates/aikwua-telemetry/artifacts/state_chain.dsig.cbor`](crates/aikwua-telemetry/artifacts/state_chain.dsig.cbor), `119,082 B`, pinned identically across Lean and Rust to `dsig-v2 @ 0150c03`) proves an epoch transition `S_{e-1} -> S_e` in hiding mode (`dsig_piop::prove_zk_with_tier` / `verify_zk_closed_with_tier`):

```text
enrolled_pk_leaf   = Poseidon2(DOM_ENROLL, meter_id, tr[0..2], Com(A)[0..2], t_1[0..2], sk[0..2])
batch_commit       = Poseidon2Sponge_8(DOM_BATCH, meter_id, epoch, pack32(power_0 ‖ link_0 ‖ ...))
attestation_commit = Poseidon2(DOM_ATTEST, sk[0..2], host_nonce_commit[0..4], batch_commit[0..4], epoch + 2^24 * meter_id)
prev_state_commit  = Poseidon2(DOM_STATE, meter_id, prev_epoch, prev_energy, prev_high, enrolled_pk_leaf[0..4], prev_salt[0..2])
next_state_commit  = Poseidon2(DOM_STATE, meter_id, epoch, next_energy, next_high, enrolled_pk_leaf[0..4], next_salt[0..2])
epoch_nullifier    = Poseidon2(DOM_NULL, meter_id, epoch, sk[0..2], prev_salt[0..2])
```

The verifier sees only 24 public scalars (`meter_id`, `epoch`, cumulative caps, commitments, and `epoch_nullifier`); all 128 per-window `(power, link)` samples, batch subtotals, cumulative totals, blinding salts, and key preimages remain private witness. Each transition enforces:
1. All 128 private samples satisfy `Within demoParams` (`power <= 200`, and no run of 5 consecutive intervals with `link > 64`), compiled to an 11-state DFA (`envDfa_accepts_iff`).
2. Strict epoch progression (`epoch = prev_epoch + 1`) and unique replay-blocking `epoch_nullifier`.
3. Exact cumulative energy and high-link accumulation bounded by `max_total_energy` and `max_total_high_links`.
4. Width-16 Poseidon2 consistency across `enrolled_pk_leaf`, `batch_commit`, `attestation_commit`, `prev_state_commit`, and `next_state_commit`.

`stateChainDescriptor_sound` extracts all 128 private samples, state transitions, and key preimages explicitly via `extractStateChainWitness`, and `stateChain_multi_epoch_sound` inducts from `genesisState` across arbitrary multi-epoch chains.

### Survey & Research Mapping (`notes/`)
[`notes/landscape-and-mapping.md`](notes/landscape-and-mapping.md) organizes existing hardware, attestation, workload-classification, training/inference verification, logging, and treaty proposals around five questions (**where**, **how much**, **what workload**, **which model**, **who and how**) and maps where cryptographic proofs, exact integer recomputation, verified recorders, and open silicon designs bear on each bottleneck.

## Measured Benchmarks

Measured on a 32-core x86-64 Linux host (`RUSTFLAGS='-C target-cpu=native' cargo run --release -p aikwua-telemetry --example prove_batch 5`, median of 5 runs after WHIR schedule cache warmup, 128 private samples per epoch):

| Profile | Security Target | Proof Size | Witness | Prove (Median) | Verify (Median) | Peak RSS |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| **`Everyday80`** *(default)* | `>= 80`-bit QROM (`2^40`), `>= 104`-bit ROM (`2^64`) | **`230,303 B`** (`224.9 KiB`) | `0.43 ms` | **`876 ms`** | **`19.9 ms`** | `84.6 MB` |
| **`Standard128`** *(reference)* | `>= 128`-bit QROM (`2^64`), `>= 200`-bit ROM (`2^64`) | **`331,631 B`** (`323.9 KiB`) | `0.20 ms` | **`843 ms`** | **`12.5 ms`** | `84.6 MB` |

Tests in [`crates/aikwua-telemetry/tests/`](crates/aikwua-telemetry/tests/) cross-check the emitted DFA transition table against `Within` on `20,000` batches and exact boundary cases (`4` vs `5` high intervals, power `200` vs `201`), exercise 3-epoch hiding `EpochLedger` chains (`S_0 -> S_1 -> S_2 -> S_3`) under both tiers, and reject cross-tier substitutions, epoch replays, budget overruns, and tampered commitments. [`lean/Axioms.lean`](lean/Axioms.lean) audits theorem axioms, and [`scripts/dsig_pin_drift.py`](scripts/dsig_pin_drift.py) checks Lean/Rust pin alignment (`38` files, `0` drift).

## Run Locally

```sh
# 1. Run unit, DFA boundary, tamper-rejection, and 3-epoch hiding state-chain proof tests
RUSTFLAGS='-C target-cpu=native' cargo test --release -p aikwua-telemetry

# 2. Benchmark hiding single-epoch proofs under Everyday80 and Standard128 (5 runs)
RUSTFLAGS='-C target-cpu=native' cargo run --release -p aikwua-telemetry --example prove_batch 5

# 3. Build Lean 4 proofs, audit axioms, and verify emitted descriptor artifacts byte-for-byte
(cd lean && lake build Aikwua aikwua-emit && lake env lean Axioms.lean && lake exe aikwua-emit state-chain --check ../crates/aikwua-telemetry/artifacts/state_chain.dsig.cbor)
```

To verify zero drift between Lean and Rust `dsig-v2` pins: `python3 scripts/dsig_pin_drift.py <path-to-dsig-v2>`.

## Repository Map

| Path | Role |
| --- | --- |
| `crates/aikwua-telemetry/` | Hiding cumulative state-chain prover/verifier (`EpochLedger`), PQ meter enrollment, pinned `.dsig.cbor` artifacts, tests, and `prove_batch` |
| `lean/Aikwua/` | `Envelope`, `EnvelopeDescriptor`, `AntiKleptoPq`, `SecurityTiers`, `StateChain`, `StateChainDescriptor`, and `StateChainSound` |
| `lean/Emit.lean`, `lean/Axioms.lean` | Canonical dCBOR emitter (`aikwua-emit`) and axiom check |
| `notes/`, `probe/` | Landscape synthesis (`landscape-and-mapping.md`), cited topic surveys (`survey-*.md`), and witness-encryption / garbled-RAM probes |
| `scripts/dsig_pin_drift.py` | Verifies Lean and Rust `dsig-v2` import-closure pin alignment |

## Assumptions & Scope

- **Upstream hiding PIOP refinement:** Lean theorems here prove `Sat stateChainDescriptor ⇒ StateChainSpec`, multi-epoch induction, zero-subliminal tag uniqueness, and deployed `Everyday80`/`Standard128` WHIR schedule bounds. Composed HVZK and byte-level Rust `verify_zk ⇒ Sat` refinement remain open upstream in `dsig-v2`.
- **ML-DSA-65 enrollment vs. external signature check:** `EnrolledStaticPk` binds `(tr, Com(A), t_1)` and `sk` inside the state chain with deterministic 2-of-2 Poseidon2 attestation; verifying an external FIPS 204 ML-DSA-65 signature over the enrolled leaf in-circuit is a separate composition.
- **Physical measurement boundary:** Cryptographic proofs establish that reported batches stayed inside the declared envelope; non-extraction of the meter secret `sk`, sensor calibration, and complete physical coverage remain hardware and deployment premises.
- **Illustrative envelope constants:** The `power <= 200` / max-4-run `link > 64` rule demonstrates exact automaton-to-specification semantics; empirical workload separation is not measured here.

## Sibling Repositories

| Repository | Role | Live Page |
| --- | --- | --- |
| [**`dreggference`**](https://github.com/emberian/dreggference) | Solana SBF confidential AI inference channels (DRGCHN01) & PTJ1 single-column fraud court | [Explorer](https://emberian.github.io/dreggference/) |
| [**`hfhss`**](https://github.com/emberian/hfhss) | `StreamReinsPIRe-PTQ1`, `Dark-PoUW` / `LPN-PoUW`, `Ext2` 3PC, VDPF splines, `C127` GLU, and `ErasureReceipt`s | [Live Verifier](https://emberian.github.io/hfhss/) |
| [**`llama-dark-pouw`**](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw) | Metal & Vulkan GPU miner/runtime for `PTQ1_0` Matrix-LWE, `LPN-PoUW`, and zero-custodian RLWE over 27B ternary models | — |
| [**`dsig-v2`**](https://github.com/emberian/dsig-v2) | Native `Circle-P256`, `GF(2^64)` binary spine, `WRegion`/Law #1 coprocessors, `Radix8-Ajtai`/`TTRP-PikkuFold`, and Shielded Dark FBA | [Overview](https://emberian.github.io/dsig-v2/) |
| [**`panzk`**](https://github.com/emberian/panzk) | Pancake semantic zkVM, `Circle-P256` + `GF(2^64)` passkeys, `zkTLS` receipts, and zero-copy parsers | [Overview](https://emberian.github.io/panzk/) |
| [**`qsag`**](https://github.com/emberian/qsag) | Native `sol_keccak256` Solana PQ treasury, `Cut-the-Hash` signing, Beam `Hem` / `QSAGIVC2`, and 19-chain migration | [Overview](https://emberian.github.io/qsag/) |
| [**`keygate`**](https://github.com/emberian/keygate) | Non-possession credential broker, policy-gated Solana & channel signing, and PQ output guardrails | — |
| [**`zkml-research`**](https://github.com/emberian/zkml-research) | Open research notes, measurements, and verdicts on verifiable ML and encrypted inference | [Index](https://emberian.github.io/zkml-research/) |
| **`aikwua`** *(this repo)* | AI datacenter compute verification survey and hiding PQ telemetry state-chain proof demo | — |

## License

Dual-licensed under [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT).
