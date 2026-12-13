# Dregg Winter Workshop — Protocol & Distributed-Semantics Atlas

**Updated:** `2026-12-13`  
**Authoritative Interactive Atlas:** [`docs/map/map.html`](./map.html) *(100% self-contained single-file HTML; open locally in any browser — zero external CDN fonts or scripts)*

> **Note on retired documents:** The stale Dec 8 Typst atlas (`docs/atlas/p01..p18.typ`, `atlas.pdf`) and Dec 8 protocol index (`docs/DRG_PROTOCOL_INDEX.md`) have been retired in favor of the single living atlas in [`docs/map/map.html`](./map.html). The Dec 11 point-in-time construction surveys remain archived in [`docs/map/survey/`](./survey/) for historical diffing.

---

## What Is Inside [`docs/map/map.html`](./map.html)

1. **Tab 1 — Whole-System Architecture & The 5 Orthogonal Roles**
   - Interactive layered SVG protocol diagram spanning all seven workshop strata: **Proof Core (`dsig-v2`)**, **Semantic zkVM, Recursion & Theorem Proving (`panzk`)**, **Verifiable & Confidential AI (`dreggference` + `hfhss` + `dark-pouw`)**, **PQ Web, Onion & Dark Coordination (`pqtlsn` + `dregg-onion` + `dsig-dark-coord`)**, **Interchain `DreggFi`, Browser Cipherclerk & Sovereign OS (`dreggference/web`, Solana `SBPFv3`, `emberian/jaune` EVM)**, and **Distributed Semantics (`open-world.md` + Sheaf of Verifiers)**.
   - Click any diagram node to open the **Node Inspector Drawer** with exact roles, security tiers, measured timings/byte sizes, Lean 4 theorem chains, and repo-relative file paths.
   - Complete **5 Orthogonal Roles** table (`ProtocolClass`, `Cell`, `Vat`, `OrderingDomain`, `Composition/Reactivity`), explicit critique of what `PanZk/Bushel` currently conflates (World A vs. World B schism, `MetaState.anchorDomain` class-vs-cell bug, "chain as vat" category error, head-of-line blocking), and the **7 enlightened keepers** to extract onto `sem_vm`.

2. **Tab 2 — Open-World Distributed Semantics ("Hold a Vertex, Not the Complex")**
   - Grounded in [`docs/foundations/open-world.md`](../foundations/open-world.md), `Sheaf of Verifiers`, `ObservationDescent`, and `THE-CELL-IS-NOT-THE-BOX`:
     - Displayed / local-cone simplicial-epistemic site (`codata SST`, Winskel event structures / blocklace, `forallAlong`);
     - **Sheaf of Verifiers** (stalks `𝒱(party)`, `DRGLINK/BUS/v1` overlap restrictions, `DagPcd` gluing, real Lean vs. aspirational cohomology honesty boundary);
     - **The 5 Open-World Laws**: (1) Negative knowledge = closed-world certificate (`NecessityState`, `MortalNullifierRing`, `BadDepositGapTree`), (2) Exchange = filled directed-homotopy square (`@confluent` CALM) vs. conflict hole, (3) Forgetting = interface-preserving collapse (`DagPcd` / checkpoints / `forget_refused_when_needed`), (4) Milner Bigraph Place-vs-Link mobility & forgetful functor `Φ : Positional → Epistemic`, and (5) Open membership + Lawvere-metric `ε` `pRHL` & finite `TraceCollision` reductions;
     - **Reactivity & CapTP Pipelining**: `NotifyCap` bit-subset lattice, *"to react is to spend the hole"* (`Promise`/`Notify`/`React` in `MortalNullifierRing`), and relativistic time typing (`causal_after(dagNode)` vs. `frame_within(anchor, era, ±δ)`).

3. **Tab 3 — Interactive Protocol Flows & Executable-Style Pseudocode (6 Walkthroughs)**
   - **(A)** Pure P2P `ZkPromise` Pipelining & Causal-Cone `DagPcd` (`0` Chain, `Qrom148` up to `2^20` nodes);
   - **(B)** `DreggFi` Browser Cipherclerk (`7.37 MB` WASM, FaceID WebAuthn `prf`, `DRGDISC2` FMD) → Dark CoW / Zero-Capital `CoReceipt` Flash-Swap (`FlashBegin → Swap → FlashSettle`) → Solana `SBPFv3` & `emberian/jaune` EVM (`DreggFiVault.bin`, `DreggFiSpineBridge.bin`);
   - **(C)** `Dreggference` Public Bonded Inference (`--prove=stapled` `DRGSTPL1`, `four_russians_sumcheck`, `DRGVTOK2` 1-uniform VRF, `PayWord` `DTIK0001` / Opcode `102`, `Dispute58` court + `10/90` slash, `Dark-PoUW` `DPWT`);
   - **(D)** Confidential AI: 1-Server (`BsgsSubringEngine` `8×4` EpochPIR, `C127` `Celeritas`/`Argand` FHE, `0`-round `RLWE-IPFE`) vs. `(t, N)` MPC + `0-of-N` ZK (`Algebraic3` Silent-PCG `2B` + `1 TiB MaliciousTreeRam` DORAM → `< 64 KiB` `coAkita71` `ConfidentialStapledReceipt`);
   - **(E)** `pqtlsn` 1-RTT `ConciseSats0Gram` Web2/Fiat Proof (`IND-1CCA` FO-elimination, KRRW18 DPF, `0 B` `SATS_0` init, `1.100×` growth across `16×` memory) → `CoReceipt` Settlement + `dregg-onion` `DRGHOR03` (`ML-KEM-768 + Decaf448`, `180 B` `AffineSurbEnvelope`);
   - **(F)** Decentralized `ProofWorkpool` (`VrfWorkLeaseBook` hedged leases + `pq_adaptor_sig` atomic proof-for-payment + `(t, N)` diverse blind delegated `coAkita71`/`coZoda` proving) & `.zolean` `MetaBushel` `FloorLive` Non-Bricking Upgrade.

4. **Tab 4 — Complete Workshop Construction & Assurance Matrix (Dec 13 Live Truth)**
   - Searchable, filterable matrix across every subsystem (`dsig-v2`, `panzk`, `dreggference`, `hfhss`, `dark-pouw`, `dregg-onion` / `dragons-breath`, `pqtlsn`) showing proof algebra, security tier (`Qrom148` / `Qrom128` / `Standard128` / `Everyday80`), live measured speed & byte size, Lean 4 mechanization depth (`#assert_std_axioms` / executable byte-verifier / spec model / open gaps), and exact repo-relative file paths.

---

## Major Landings Since the Dec 11 Survey (`9a122570` → Dec 13)

- **Unified Hiding Binary Proofs (`ZKU1` `UniformPlan`):** Replaced unverified default Ligero with `UniformPlan` (`J = 16`, `pad_null ≥ 5`), mechanized `[CWYZ26]` multi-round BaseFold list-decoding (`DsigProximity.QuerySoundness`), whole-proof `pRHL` two-witness HVZK (`UniformZkWholeProofHvzk.lean`), composed `ZKU1 → ∃ w, SlabCircuit.Sat` extraction (`UniformZkVerifySound.lean`), executable byte-level Lean verifier (`UniformZkByteVerify.lean` + compiled Rust↔Lean KATs), `Qrom148` (`+20b` headroom for `2^20`-node `DagPcd`), and bit-exact Vulkan 1.2 SPIR-V GPU proving (`358 ms` `SemVm::prove_zk_vulkan` `Standard128`).
- **Ultraspeed Small Circuits & Zero-Hash Folding:** `MicroVoleithProver` (`1.17 ms` `Fast128`, `1.88 ms` `Qrom128`), `MicroPaymentFolder` (`0.053 ms/pay` zero-hash `Ring71` folding), `#![no_std]` Solana `SBPFv3` `4 KB` v1 staging + `TTRP-PikkuFold` (`14` txs = `$0.0105` `Standard128`) & `OuterLab` (`38` txs = `$0.0285` `Standard128`), plus `PrefixBinPcs`, `144 B` `TensorZoda`, `IntervalRobpW2`, `AjtaiVerkle71`, and `CanopyVcr`.
- **Closed Recursion, `RV64IM` & `.zolean`:** Closed depth-2 `Qrom148` `FixedPointSemVmVerifier` + `GigacircuitSparseRam` + `MegacircuitSharder` + `DagPcdEngine`, `RV64IM + seL4 GptCNode + Mmap` (`321 ms` prove / `32 ms` verify), `PancakeSemVmWeld` (`325 ms` prove / `23 ms` verify), and hardened `.zolean` / `zkHol` (`ProofCompiler.lean`, `CertValidator.lean`, `SpongeInjOn` finite collision reductions).
- **Collaborative coSNARKs & Confidential AI:** `coAkita71` (`< 64 KiB` `Standard128`, shifted-box `pRHL` + 32-bit signed range gate), `coZoda` (`CoZodaStatement` + `RmfeBinExt320`), `Algebraic3` Silent-PCG `Ternary-Bonsai-2-2B` (`1.88 s`, `121 MiB` 24L = `363×` cut) + `1 TiB MaliciousTreeRam` DORAM welded into `51.6–55.9 KiB` `0-of-N` ZK `ConfidentialStapledReceipt`s, plus `C127` `Celeritas`/`Argand` FHE (`52×–94×` twiddle cut, `3.0×` KS cut) and ADPS16 BKZ-gated `RLWE-IPFE`, `SecGatedRelease`, `pq_vdf`, `CircuitPsi`, and `ProofWorkpool`.
- **Interchain `DreggFi` & Browser Cipherclerk:** `dreggference/web/` (`7.37 MB` `dreggfi_vault.wasm`, FaceID `prf` `2.5 ms`, `DRGDISC2` `1.2 ms` scan, scoped `vk_audit`), `DRGPOOL5` (`Pool5Spend`, gasless `2×2` `Pool5JoinSplit` + linked `MicroVoleith` PoI, `Pool5Consolidate`, Opcode `102` `Pool5PayWord`), `dreggfi_router` (Dark CoW + bucketed splitting), and zero-`solc` Lean-emitted Cancun EVM bytecode via `emberian/jaune` (`DreggFiVault.bin` `22,477 B`, `DreggFiSpineBridge.bin` `15,737 B`, `KeccakReceiptVerifier.bin` `2,630 B`).
