# aikwua

[![License](https://img.shields.io/badge/license-AGPL--3.0--or--later-38bdf8?style=flat-square)](../LICENSE)

**AI kW usage agreements:** a technical survey of proposals for verifying AI datacenter compute (location, workload classification, compute envelopes, model identity, and completeness) paired with a hiding post-quantum telemetry state-chain proof built in Rust and Lean 4 over [`dsig-v2`](https://github.com/emberian/dsig-v2).

- **Landscape synthesis & research mapping:** [`notes/landscape-and-mapping.md`](notes/landscape-and-mapping.md)
- **Topic surveys:** [`notes/survey-lucid-plans-treaty.md`](notes/survey-lucid-plans-treaty.md) (Lucid Computing, AI 2040 Plan A / Plan S, Amodo Design, treaties), [`notes/survey-hardware.md`](notes/survey-hardware.md) (hardware mechanisms, location, TEE/GPU attestation, workload classifiers), [`notes/survey-computation.md`](notes/survey-computation.md) (training/inference verification, model identity, logging)
- **Exploratory probes:** [`notes/probe-witness-encryption.md`](notes/probe-witness-encryption.md) (Praxis witness encryption), [`notes/probe-garbled-ram.md`](notes/probe-garbled-ram.md)

The telemetry proof system ships with two security tiers, whose opening schedules are rows of the checked tables in `Dsig.ConcreteSecurity` (`Aikwua.SecurityTiers`): **`Everyday80`** (`80`-bit QROM at `2^40` quantum queries, default) and **`Standard128`** (`128`-bit QROM at `2^64`, reference).

## Construction

### Meter Enrollment and Attestation (`lean/Aikwua/AntiKleptoPq.lean`, `crates/aikwua-telemetry/src/pq_meter.rs`)
A meter that signs with randomized ECDSA (`ES256`) can hide 256 bits a batch in its nonces. Here a meter has a 192-bit secret `sk` and is enrolled by a hash of it (`enrolled_pk_leaf`), and each epoch's attestation is a keyed hash of the batch, the epoch and a host boundary-diode challenge (`host_nonce_commit`). For fixed inputs there is one tag (`attestation_tag_unique`).

**No signature is made or checked.** The leaf also has twelve words for a static FIPS 204 ML-DSA-65 key, `(tr, Com(A), t_1)`, beside the secret, for a verifier of such signatures that is not built. `enroll_from_seed`, which the tests and the benchmark use, fills the key's bytes from a seed, so nobody has a signing half of it. What enrolling those words would save that verifier is counted: 165 of the 175 Keccak-f permutations of a signature's check depend on the key alone (`staticPk_keccak_reduction`).

**The meter still has a channel.** It chooses the salt of each `next_state_commit`, which is public. A meter that means to leak can choose the salt so that the commitment says something, and nothing here limits that (`next_salt_is_free`). Closing it takes a salt that the host has a part in.

### Hiding Cumulative ZK State Chain (`lean/Aikwua/StateChain*.lean`, `crates/aikwua-telemetry/src/state_chain.rs`)
A Lean-emitted word circuit (`crates/aikwua-telemetry/artifacts/state_chain.slbc`, 189,537 B, 4,041 words) proves an epoch transition `S_{e-1} -> S_e` with `dsig-slab`'s hiding prover. `H` is `TurboSHAKE256` over a tag and 64-bit words, 32 bytes out, one block a call:

```text
enrolled_pk_leaf   = H("AKW3KEY", meter_id, tr[0..4], Com(A)[0..4], t_1[0..4], sk[0..3])
batch_commit       = h_4, h_0 = (meter_id, epoch, 0, 0), h_{k+1} = H("AKW3BAT", h_k, samples[32k..32k+32])
attestation_commit = H("AKW3ATT", sk[0..3], host_nonce_commit[0..4], batch_commit[0..4], epoch, meter_id)
prev_state_commit  = H("AKW3STA", meter_id, prev_epoch, prev_energy, prev_high, enrolled_pk_leaf[0..4], prev_salt[0..4])
next_state_commit  = H("AKW3STA", meter_id, epoch, next_energy, next_high, enrolled_pk_leaf[0..4], next_salt[0..4])
epoch_nullifier    = H("AKW3NUL", meter_id, epoch, sk[0..3], prev_salt[0..4])
```

The verifier sees only 28 public words (`meter_id`, `epoch`, cumulative caps, commitments, and `epoch_nullifier`); all 128 per-window `(power, link)` samples, batch subtotals, cumulative totals, blinding salts, and key preimages remain private witness. Each transition enforces:
1. All 128 private samples satisfy `Within demoParams` (`power <= 200`, and no run of 5 consecutive intervals with `link > 64`): eight words a sample, the run kept in unary.
2. Strict epoch progression (`epoch = prev_epoch + 1`) and unique replay-blocking `epoch_nullifier`.
3. Exact cumulative energy and high-link accumulation bounded by `max_total_energy` and `max_total_high_links`.
4. The digests above: `enrolled_pk_leaf`, `batch_commit`, `attestation_commit`, `prev_state_commit`, and `next_state_commit`.

`stateChain_sound` proves every clause of `StateChainSpec` for the transition read off any trace the circuit accepts (`extract`). `stateChain_links` says that two accepted transitions whose commitments meet share their state, or their two hash inputs collide, and `stateChain_multi_epoch_sound` inducts from `genesisState` across arbitrary multi-epoch chains.

### Survey & Research Mapping (`notes/`)
[`notes/landscape-and-mapping.md`](notes/landscape-and-mapping.md) organizes existing hardware, attestation, workload-classification, training/inference verification, logging, and treaty proposals around five questions (**where**, **how much**, **what workload**, **which model**, **who and how**) and maps where cryptographic proofs, exact integer recomputation, verified recorders, and open silicon designs bear on each bottleneck.

## Measured Benchmarks

Measured on a shared 16-vCPU x86-64 server that was running other builds (`prove_batch 21`, 16 threads, median of 21 runs, 128 private samples per epoch):

| Profile | Security Target | Proof Size | Witness | Prove (Median) | Verify (Median) | Peak RSS |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| **`Everyday80`** *(default)* | `80`-bit QROM (`2^40`) | **`75,976 B`** | `0.02 ms` | **`53 ms`** | **`5.2 ms`** | `41 MB` |
| **`Standard128`** *(reference)* | `128`-bit QROM (`2^64`) | **`135,864 B`** | `0.02 ms` | **`54 ms`** | **`7.9 ms`** | `41 MB` |

A proof's size varies by a few hundred bytes from run to run.

Tests in [`crates/aikwua-telemetry/tests/`](crates/aikwua-telemetry/tests/) check the emitted circuit against `Within` on `2,000` batches and exact boundary cases (`4` vs `5` high intervals, power `200` vs `201`), refuse a bent claim in every public word and private input, exercise 3-epoch hiding `EpochLedger` chains (`S_0 -> S_1 -> S_2 -> S_3`) under both tiers, and reject cross-tier substitutions, epoch replays, budget overruns, and tampered commitments. [`lean/Axioms.lean`](lean/Axioms.lean) audits theorem axioms. The Lean package and the Rust crate both take `dsig-v2` from this tree.

## Run Locally

```sh
# 1. Run unit, DFA boundary, tamper-rejection, and 3-epoch hiding state-chain proof tests
RUSTFLAGS='-C target-cpu=native' cargo test --release --manifest-path crates/aikwua-telemetry/Cargo.toml

# 2. Benchmark hiding single-epoch proofs under Everyday80 and Standard128 (5 runs)
RUSTFLAGS='-C target-cpu=native' cargo run --release --manifest-path crates/aikwua-telemetry/Cargo.toml --example prove_batch 5

# 3. Build Lean 4 proofs, audit axioms, and verify the emitted circuit byte-for-byte
(cd lean && lake build Aikwua aikwua-emit && lake env lean Axioms.lean && lake exe aikwua-emit state-chain --check ../crates/aikwua-telemetry/artifacts/state_chain.slbc)
```

## Repository Map

| Path | Role |
| --- | --- |
| `crates/aikwua-telemetry/` | Hiding cumulative state-chain prover/verifier (`EpochLedger`), meter enrollment, emitted circuits, tests, and `prove_batch` |
| `lean/Aikwua/` | `Envelope`, `EnvelopeDescriptor`, `AntiKleptoPq`, `SecurityTiers`, `StateChain`, and `StateChainSlab` |
| `lean/Emit.lean`, `lean/Axioms.lean` | Emitter (`aikwua-emit`) and axiom check |
| `notes/`, `probe/` | Landscape synthesis (`landscape-and-mapping.md`), cited topic surveys (`survey-*.md`), and witness-encryption / garbled-RAM probes |

## Assumptions & Scope

- **The proof system is `dsig-slab`'s:** the Lean theorems here are about the circuit (`Sat stateChainCircuit ⇒ StateChainSpec`), multi-epoch induction, tag uniqueness and the opening's rows. That an accepted proof has a satisfying trace, and that it hides it, are statements about the prover and verifier in `dsig-v2`.
- **What identifies a meter:** whoever knows `sk` can attest for it. The verifier learns that the prover knew the secret under `enrolled_pk_leaf`; who enrolled that leaf, and where the secret is, is outside the proof.
- **Physical measurement boundary:** Cryptographic proofs establish that reported batches stayed inside the declared envelope; non-extraction of the meter secret `sk`, sensor calibration, and complete physical coverage remain hardware and deployment premises.
- **Illustrative envelope constants:** The `power <= 200` / max-4-run `link > 64` rule demonstrates exact automaton-to-specification semantics; empirical workload separation is not measured here.

## Sibling Repositories

| Repository | Role | Live Page |
| --- | --- | --- |
| [**`dreggference`**](https://github.com/emberian/dreggference) | Solana SBF confidential AI inference channels (DRGCHN01) & `Dispute58` single-column fraud court | [Explorer](https://emberian.github.io/dreggference/) |
| [**`hfhss`**](https://github.com/emberian/hfhss) | `StreamReinsPIRe-PTQ1`, `Dark-PoUW` / `LPN-PoUW`, `Ext2` 3PC, VDPF splines, `C127` GLU, and `ErasureReceipt`s | [Live Verifier](https://emberian.github.io/hfhss/) |
| [**`llama-dark-pouw`**](https://github.com/emberian/llama-dark-pouw/tree/dark-pouw) | Metal & Vulkan GPU miner/runtime for `PTQ1_0` Matrix-LWE, `LPN-PoUW`, and zero-custodian RLWE over 27B ternary models | — |
| [**`dsig-v2`**](https://github.com/emberian/dsig-v2) | Native `Circle-P256`, `GF(2^64)` binary spine, `WRegion`/Law #1 coprocessors, `Radix8-Ajtai`/`TTRP-PikkuFold`, and Shielded Dark FBA | [Overview](https://emberian.github.io/dsig-v2/) |
| [**`panzk`**](https://github.com/emberian/panzk) | Pancake semantic zkVM, `Circle-P256` + `GF(2^64)` passkeys, `zkTLS` receipts, and zero-copy parsers | [Overview](https://emberian.github.io/panzk/) |
| [**`qsag`**](https://github.com/emberian/qsag) | Native `sol_keccak256` Solana PQ treasury, `Cut-the-Hash` signing, Beam `Hem` / `QSAGIVC2`, and 19-chain migration | [Overview](https://emberian.github.io/qsag/) |
| [**`keygate`**](https://github.com/emberian/keygate) | Non-possession credential broker, policy-gated Solana & channel signing, and PQ output guardrails | — |
| [**`zkml-research`**](https://github.com/emberian/zkml-research) | Open research notes, measurements, and verdicts on verifiable ML and encrypted inference | [Index](https://emberian.github.io/zkml-research/) |
| **`aikwua`** *(this repo)* | AI datacenter compute verification survey and hiding PQ telemetry state-chain proof demo | — |

## License

Licensed under [AGPL-3.0-or-later](../LICENSE).
