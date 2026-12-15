# Dregg Winter Workshop — Protocol, Mycelial Seam & Distributed-Semantics Atlas

**Updated:** `2026-12-14`
**Authoritative Interactive Atlas:** [`docs/map/map.html`](./map.html) *(100% self-contained single-file HTML; open locally in any browser — zero external CDN fonts or scripts)*

[Start here · Why can we prove `sem_vm` but still need more to settle DreggOS?](./map.html#proof-to-settlement) Follow one execution from its local proof to the three missing connections on Ethereum and Solana.

[Where do the bytes go?](../foundations/proof-design-map.md) compares encrypted inference, shielded notes, SemVM, lattice proofs and shared openings.

[Can Bob collect the stipend?](../manual/one-turn.md) follows the manual's treasury through delegation, cancellation, a checkpoint and an upgrade.

> **Note on retired documents:** The stale Dec 8 Typst atlas (`docs/atlas/p01..p18.typ`, `atlas.pdf`) and Dec 8 protocol index (`docs/DRG_PROTOCOL_INDEX.md`) have been retired in favor of the single living atlas in [`docs/map/map.html`](./map.html). The Dec 11 point-in-time construction surveys remain archived in [`docs/map/survey/`](./survey/) for historical diffing.

---

## What Is Inside [`docs/map/map.html`](./map.html)

1. **Tab 1 — Whole-System Architecture & The 5 Orthogonal Roles (Shortcut `1`)**
   - Interactive 5-stratum SVG protocol diagram covering **29 core modules** across all seven workshop repositories/subsystems: **Proof & Streaming-VOLE Core (`dsig-v2`)**, **Semantic zkVM, 5-Axis Bushel, Recursion & `.zolean` Inductives (`panzk`)**, **4-Tier Escrow-Free PQ Encryption, Web2 Proofs, Onion SURBs, Stateless Accumulators & Dark Coordination (`pqtlsn` + `dregg-onion` + `dsig-dark-coord` + `dsig-sheetpan`)**, **User Vats, CapTP/Xanadu, Oblivious Naming, Public & Confidential AI, and Playable `60 Hz` Flappy DREGGon (`dreggference` + `hfhss` + `dark-pouw`)**, and **Hired Ordering Domains (`LocalPeer`, Solana `SBPFv3`, Zero-Mathlib `emberian/jaune` Cancun EVM)**.
   - Click any diagram node to open the **Node Inspector Drawer** with exact roles, security tiers, measured timings/byte sizes, Lean 4 `#assert_std_axioms` / `#tooth` chains, and clickable repo-relative paths.
   - Complete **5 Orthogonal Roles** table (`ProtocolClass`, `Cell`, `Vat`, `OrderingDomain`, `Kernel & Bus`), canonical membrane vocabulary (**Anchorcalls** = downcalls `DreggOS → Anchor chain`, **Powercalls** = upcalls `Host smart contracts → DreggOS portal`, **Soonvars** = `PendingHole` / unresolved pipelined promise slots), live closure ledger for the **5-Axis `PanZk/Bushel` Overhaul** (`CellAnchorRecord`, `IssuerHook`, `PendingHoleMap` + `NotifyCap`, `CoreCalculus ↔ UmemPcm` deduplication, `protocol_class` Lean 4 elaborator, `Pool5CellBridge`), and the **7 enlightened keepers**.

2. **Tab 2 — Open-World Distributed Semantics ("Hold a Vertex, Not the Complex", Shortcut `2`)**
   - Grounded in [`docs/foundations/open-world.md`](../foundations/open-world.md), `Sheaf of Verifiers`, `ObservationDescent`, and `THE-CELL-IS-NOT-THE-BOX`:
     - Displayed / local-cone simplicial-epistemic site (`codata SST`, Winskel event structures / blocklace, `forallAlong`);
     - **Sheaf of Verifiers** (stalks `𝒱(party)`, `48 B` `DRGLINK/BUS/v1` overlap restrictions, `DagPcd` gluing, real Lean vs. aspirational cohomology honesty boundary);
     - **The 5 Open-World Laws + Reactivity & Relativistic Time**: negative knowledge = closed-world certificate (`StatelessGapAccumulator`, `BadDepositGapTree`, `SortedGapTree`), exchange = filled `@confluent` square vs. conflict hole, forgetting = interface-preserving collapse (`DagPcd`, `HierarchicalClockWheel`), Milner Bigraph Place-vs-Link mobility & forgetful functor `Φ : Positional → Epistemic` (`CapTpVat` transitive revocable membranes & `ConservationFloor` border wormholes), open membership + Lawvere-metric `ε` `pRHL` & finite `TraceCollision` reductions, and non-blocking **Soonvars** (`PendingHoleMap` + `NotifyCap` CapTP pipelining), **Anchorcalls** (downcalls to hired chains), and **Powercalls** (upcalls from host contracts into `DreggOS` portals).

3. **Tab 3 — Interactive Protocol Flows & Executable-Style Pseudocode (8 Walkthroughs, Shortcut `3`)**
   - **(A)** Pure P2P `CapTP / OCapN` & Project Xanadu Multiverse Vat Mesh (`0` Chain, transitive revocable membranes, 3-party `ML-DSA-44` `WormholeHandoff`, **Soonvar** promise pipelining + `14.67 ms` `Qrom148` `DagPcd` diamond verify, `245 ns/tick` Xanadu `PayWord` transclusion, `O(1)` timeline forks + `ConservationFloor` wormholes, `Pool5CellBridge` `135 B` `DRGPN5 ↔ Cell DeltaVec`);
   - **(B)** `DreggFi` Browser Cipherclerk, `Ring71` PTLCs, five-network Dark CoW and the Solana and EVM interfaces. The diagram combines independent benchmarks, SDK simulations and local contract tests. A local EVM target fill from a synthetic Solana order is public. The origin remains simulated.
   - **(C)** `Dreggference` Public Bonded Inference (`--prove=stapled` `DRGSTPL1`, `0-ULP` Ziv `bf16`, `Dispute58`, `Dark-PoUW` `DPWT`) & `1–4 kHz` Causal Silent-VOLE Streamer (`0.938 ns` `SlidingReactionBitmap512`, `3,562.6 Hz` 16-body rigid-contact KKT physics) + Playable `60 Hz` Flappy DREGGon WASM (`427 KiB`, `40 µs/frame` VOLE, `34.9 ms` `Qrom128` run proof, Fog-of-War Dungeon Mapmaker);
   - **(D)** Confidential AI: 1-Server (`BsgsSubringEngine` `8×4` EpochPIR, `C127` `Celeritas`/`Argand` FHE, `0`-round `RLWE-IPFE`) vs. `(t, N)` MPC + `0-of-N` ZK (`Algebraic3` Silent-PCG `2B` + `1 TiB MaliciousTreeRam` DORAM → `coAkita71` `ConfidentialStapledReceipt`);
   - **(E)** `pqtlsn` 1-RTT `ConciseSats0Gram` Web2/Fiat Proof (`IND-1CCA` FO-elimination, KRRW18 DPF, `0 B` `SATS_0` init, `1.100×` growth across `16×` RAM) → Fiat `CoReceipt` E2E Settlement + `dregg-onion` `DRGHOR03` (`ML-KEM-768 + Decaf448`, `180 B` `AffineSurbEnvelope` blind ingress);
   - **(F)** Decentralized `ProofWorkpool` (`VrfWorkLeaseBook` hedged leases + `pq_adaptor_sig` `0`-gas swap + diverse `(t, N)` blind proving), `.zolean` Zero-Rehash SWAR Custom Inductives (`#IND/#CTOR/#REC`, `R_17..R_23`, `615 ms` prove / `23.8 ms` verify), & `protocol_class` Elab + `MetaBushel` `FloorLive`;
   - **(G)** 4-Tier Escrow-Free PQ Encryption & Key-Distribution Matrix (`EpochPIR -> DRGDISC2` `1.6 KB`, `DRGRABE1 <= 3,940 B` zero-PKG Shared-U policy KEM, `DRGWIBE1 Q = ∞` `(t, N)` blind witness-KEM + `64 B` fault slash + 1st-claim `DRGDISC2` graduation, `DRGBLE1` 3-choice Cuckoo `Ring71` Module-BLE + `96 B` escrow anchor plus three LNP-Lite proofs) + 1-Step Zero-Reveal `ObliviousNaming` (`37.5 ms` prove / `6.0 ms` verify, `7.6–13.2 ms` 2-phase gap-verified EpochPIR, L1 `forced_box`, Sprague–Miller `PetnameBook`);
   - **(H)** Stateless `192 KiB` Utreexo-GapRoot + `4,096`-Delta-Ring (`StatelessGapAccumulator` witness fast-forward & `2^b` prefix shards), Varghese `4 × 64` Hierarchical Clock Wheels (`O(1)` schedule & `0 B` whole-bucket eviction), & `32 B` Positive-Heartbeat `UniformBlindVC` Credential Leases.

4. **Tab 4 — Complete Construction & Assurance Matrix (Shortcut `4`)**
   - Searchable, filterable matrix across **31 modules** spanning `dsig-v2`, `panzk`, `dreggference`, `hfhss`, `dark-pouw`, `dregg-onion` / `dragons-breath`, `pqtlsn`, and `emberian/jaune` with measured timings, wire sizes, security tiers, Lean 4 `#assert_std_axioms` / `#tooth` mechanization depth, and exact repo paths.

5. **Tab 5 — Mycelial Wiring & Cross-Crate Seam Map (Shortcut `5`)**
   - Interactive SVG cross-repository wiring topology and filterable seam ledger (`All`, `Welded` [11 tested connections], `Proof wired` [2 awaiting settlement], `Ready for Next Pass` [7 next-pass integration seams], plus domain filters) mapping how `DRGLINK/BUS/v1`, `Pool5CellBridge`, `DaIntermediatedBleEscrow`, `AffineSurbEnvelope`, `PqTlsnFact`, `StatelessGapAccumulator`, `HierarchicalClockWheel`, `PikkuFoldKeccak`, `PqPtlc`, `ObliviousDirectory`, `StreamingVoleSession`, `DRGWIBE1`/`DRGRABE1`, and `.zolean` Custom Inductives link crates across the workshop.

---

## Reproduce the views locally

- [Open workshop costs](workshop-costs.html) offline. Vary ETH, SOL and packet bids, then inspect [recorded measurements](../notes/verification-costs.md#reproduce) and [floor tables](../notes/workshop-floors.md#reproduction). Run `python3 -B dreggference/scripts/workshop_costs.py --atlas docs/map/workshop-costs.html` to refresh it.
- [Solana explorer](../../dreggference/web/README.md#protocol-explorer) opens a historical Devnet swap at `/explorer/`. Refresh requires network access. See [durable account costs](../notes/solana-invoice.md) and [checking an interrupted send](../../dreggference/web/README.md#check-an-interrupted-send).
- [Ethereum explorer](../../dreggference/web/README.md#ethereum-settlement-explorer) replays local Osaka measurements at `/explorer/evm/`.

## Integration review · December 14

Green edges in Tab 5 identify tested component connections. Amber covers partial integrations too. A path through several green edges can still depend on simulated venues, local ledgers or different proof statements.

- [Lair](../../panzk/crates/panzk-zkvm/src/lair.rs) hosts Bushel, CapTP, a SoonTable and an optional Pool5 ledger. See [one paid inference in a Lair](../foundations/paid-resumption.md) for how to compare authorization, scheduling, resumption and payment. A local timeout can release a waiting agent while its escrow remains unsettled. Optimization bounties need a concrete floor checker that measures improvement and verifies preservation. The [trait defaults](../../panzk/crates/panzk-zkvm/src/bushel_host.rs) return zero and false respectively.
- The [browser Lab](../../dreggference/web/src/lab.ts) accepts prepared onion, WIBE and RABE requests. Its [daemon](../../dreggference/crates/dreggference-node/src/protocol_lab/mod.rs) runs BLE and naming demos in isolation. The [game](../../dreggference/flappy-dreggon/app.js) submits a bounty proof to [devnetd](../../dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs), which records a local claim and nullifier. A spendable payout needs separate evidence.
- [BLE escrow](../../dsig-v2/crates/dsig-dark-coord/src/cuckoo_module_ble.rs) verifies a ciphertext and a `DaEscrowReceipt` against the anchor. Count the receipt with `wire_bytes()` and include the ciphertext separately. The 96 B anchor counts only the note commitment and data root.
- [Solana Op 91](../../dreggference/crates/dreggference-program/src/spine_vault.rs) consumes a direct validity stage or pairs an accumulator with a second verified whole-tip stage. The [EVM bridge](../../dreggference/lean/Dreggference/Evm/DreggFiSpineBridge.lean) calls a verifier for an admitted key. The [JoinSplit experiments](../../dreggference/evm/COMPARISON.md) measure a different claim. Verifying a WHIR opening and public inputs leaves private constraints and settlement to check.

### Isolated EVM receipt costs

Local Osaka Anvil, one transaction per fixture, with the [verifier runtime](../../dreggference/evm/artifacts/MANIFEST.txt) installed directly. For each [fixture](../../dreggference/evm/artifacts/kats/), call `verifyReceipt(bytes32,bytes32,bytes)` with the two words from `.meta.bin` and proof from `.bin`. The gas includes transaction data and excludes deployment and the bridge. The [Foundry bridge test](../../dreggference/evm/test/PikkuFoldVerifier.t.sol) exercises the larger flow separately.

| Fixture | Proof bytes | Calldata bytes | Gas |
| --- | ---: | ---: | ---: |
| `s128_lrp_v4` | 12,366 | 12,516 | 11,664,286 |
| `s128_ttrp_v4` | 12,366 | 12,516 | 11,660,081 |
| `s128_bridge_tip_dom1` | 12,366 | 12,516 | 11,666,989 |
| `s128_lrp_n28` | 17,070 | 17,220 | 12,949,738 |

## Selected construction baselines from the December 11–13 survey

- **Unified Hiding Proofs, Ultrafast VOLE & Causal Streaming:** Replaced unverified Ligero default with `ZKU1` `UniformPlan` (`J = 16`, `pad_null ≥ 5`, executable `UniformZkByteVerify.lean` + `[CWYZ26]` BaseFold list-decoding + whole-proof `pRHL` HVZK + `358 ms` RX 6750 XT Vulkan GPU); `MicroVoleithProver` (`1.17 ms` `Fast128`, `1.88 ms` `Qrom128`, plus browser WASM `+simd128` `2.16×` speedup cutting `2×` `Qrom128` PoI to `610.1 ms` warm); `MicroPaymentFolder` (`0.053 ms/pay`); and `StreamingVoleSession` (`0.938 ns` `SlidingReactionBitmap512`, `Rmfe96_320` + `Word64` QuickSilver, `3,562.6 Hz` / `280.7 µs/tick` 16-body rigid-contact KKT physics, `StreamingVoleAndKkt.lean` `19/19`) powering playable `60 Hz` **Flappy DREGGon** (`427 KiB` WASM, `40 µs/frame` VOLE, `34.9 ms` `Qrom128` run proof, Fog-of-War Dungeon Mapmaker, `DRGPOOL5` bounty binding).
- **Unbounded-Hop `Ring71` PTLCs & 4-Tier Escrow-Free PQ Encryption / Naming:**
  - `pq_ptlc.rs` (`beta = 769`, `0` norm growth for `H = ∞`, `5`-network Dark CoW cycle clearing, `PqPtlcUnboundedHops.lean` `17/17` `#assert_std_axioms`);
  - 1-Step Zero-Reveal Coordinator-Free `ObliviousNaming` (`ObliviousNaming.lean` `29/29`, `oblivious_name_v1.slbc` `1,976` words / `1,993` AND rows, `37.5 ms` prove / `6.0 ms` verify, `7.6–13.2 ms` 2-phase `BsgsSubringEngine` gap-verified EpochPIR lookup, L1 `forced_box`, Sprague–Miller `PetnameBook`);
  - 4-Tier Escrow-Free PQ Encryption Matrix: `EpochPIR -> DRGDISC2` (`1.6 KB`), `DRGRABE1` zero-PKG Shared-U policy KEM (`2,158–3,940 B <= 4,096 B` for `1..12` roles), `DRGWIBE1` `Q = ∞` `(t, N)` blind witness-KEM (`22,984 B` `mpk`, `18,212 B` `ct`, `64 B` zero-NIZK `seed_i` fault slash, 1st-claim `DRGDISC2` graduation, `WitnessKemAndPolicyRabe.lean` `17/17` + `AuthmeshPolicyGate` `4/4`), and `DRGBLE1` 3-choice Cuckoo `Ring71` Module-BLE (`1.75 MiB` raw `ct`, `3.12 ms` decrypt, `DaIntermediatedBleEscrow` using a `96 B` anchor, ciphertext and an LNP-Lite receipt covering all three Cuckoo paths, `CuckooModuleBleRbe.lean` `31/31`).
- **Zero-Chain P2P CapTP/Xanadu Mesh, 5-Axis Bushel Overhaul & `DRGPOOL5 ↔ Cell` Bridge:**
  - `captp_vat.rs` + `CapTpVatMesh.lean` (`19/19`): bidirectional transitive revocable membranes, 3-party `ML-DSA-44` `WormholeHandoff`, `14.67 ms` `Qrom148` `DagPcd` diamond verify, `245 ns/tick` Xanadu `PayWord` transclusion, and `O(1)` multiverse forks with `ConservationFloor` border wormholes;
  - 5-Axis `PanZk/Bushel` overhaul (`Spec`/`Meta`/`IdealVatWorld`/`ProtocolClassElab` `17/17`, deleting `SurfaceSyntax.lean`): per-cell `CellAnchorRecord` (`OrderingDomain`), `SVB6` `IssuerHook`, non-blocking `PendingHoleMap` + `NotifyCap`, and `Pool5CellBridge` (`16/16`, `pool5_cell_port.rs`) coupling real `135 B` `DRGPN5` notes to `Cell` `DeltaVec` ports over `48 B` `DRGLINK/BUS/v1`;
  - `.zolean` Zero-Rehash SWAR Custom User Inductives (`InductiveKernelCheck.lean` `18/18`, `R_17..R_23`, `0` multipliers, `0` sponges in `R_17..R_20`, 2-word 128-bit SWAR `LevelNorm`, `615 ms` prove / `23.8 ms` verify `Standard128`).
- **Stateless Accumulators, Clock Wheels & EVM / Solana Anchors**
  - `StatelessGapAccumulator` (`48 B` root + `192 KiB` `4,096`-delta-ring + client witness fast-forward + `2^b` prefix shards), Varghese `4 × 64` `HierarchicalClockWheel` / `MortalClockWheel` (`O(1)` bucket eviction), & `32 B` `IssuerEraHeartbeat` `UniformBlindVC` leases (`StatelessGapAndClockWheel.lean` `20/20`);
  - The [Jaune EVM artifact manifest](../../dreggference/evm/artifacts/MANIFEST.txt) lists runtime sizes including `PikkuFoldVerifier` (16,740 B), `DreggFiSpineBridge` (19,240 B), `DreggFiVault` (23,975 B) and `DreggPortal` (9,456 B). The vault has 601 B left under EIP-170.
  - `dreggfi-devnetd` serves browser routes including `/v1/onion/submit`, `/v1/wibe/{deposit,claim}` and `/v1/rabe/memo`. Solana instruction 91 belongs to the separate Spine program.
