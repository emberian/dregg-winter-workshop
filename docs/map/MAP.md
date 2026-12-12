# Map of the workshop's constructions

Drafted 2026-12-11 from the seven surveys in `docs/map/survey/`, which were read at commit `9a122570`.
Every claim ends with its source, written as `(survey-file §section)`. The section numbers are each
survey's own: `§1.14` means construction 14 of that survey's section 1; `§3.4` means observation 4 of
its section 3. `consumers-and-paths` uses `C1..C27` for constructions and `P1..P18` for paths;
`fp61-and-descriptors` numbers its observations `O1..O13`; `lean-assumption-ledger` uses `L1..L16` for its
ledger rows and Appendices A–D for the other Lean trees. "Not established" means the surveys do not settle
the point. Where a source file was opened to settle a disagreement between surveys, section 7 says so.

**Reviewed at `f2033804` (later the same day).** The surveys were taken while the affine fold was landing,
so four of their findings had moved by the time this was read back against the tree. They are corrected in
place and marked "at `f2033804`": the opening's Lean elaborates again and its spec lock passes (section 4.2);
`BCIKS20_UniqueDecodingBaseFoldSound` is gone from every Lean file (section 4.1); the sheetpan Lean states
`STEP_Q = 116`, matching the Rust (section 4.2); `BinPcsPlan.Row` has ten fields (section 7). Two findings
are newer than the surveys: sheetpan's step and IVC tests failed on `main` from `dac2c327` until `e2ae7a47`
(section 4.2), and
none of the constructions section 5 proposes to retire is on the gate's protected list (section 5).

Names used throughout:

- **`Fp61`** is the prime `2^61 - 2^54 + 1`. It is not the Mersenne prime `2^61 - 1`. **`Ext5`** is
  `Fp61[X]/(X^5 - X - 5)`, about `2^305` elements (fields-and-openings §1.1, §1.2).
- **`GF(2^64)`** is the binary field used for table words (polynomial basis). **`BinExt`** is `GF(2^320)`,
  built as `GF(2^64)[Y]/(Y^5+Y^2+1)`, the binary challenge field (fields-and-openings §1.3, §1.4).
- A **slab** is one committed bit table, packed 64 bits per word, on which any number of
  **coprocessors** (sub-protocols for one relation each) run and hand back evaluation claims. One opening
  then settles all of the claims. "Spine" is the slab's old name, still used in labels and Lean
  (slab-and-coprocessors §0).
- **`BinPcs`** is the transparent (non-hiding) opening of the slab's table (fields-and-openings §1.14).
- A **descriptor** is a constraint system authored in Lean and shipped as pinned canonical CBOR bytes
  (fp61-and-descriptors §0).
- **`SLBC`** is the Lean-emitted binary circuit format (64-bit word AND rows, multiplications, lookups).
  **`WPRG`** is the Lean-emitted word-circuit format (fp61-and-descriptors §0; panzk-machines-and-apps §1.3).
- **E80 / S128** are the `Everyday80` and `Standard128` profiles. The same two names mean different
  parameters in each proof system (section 5, row 14).
- **Lean status markers** used in sections 2 and 5:
  **proto** = a soundness or zero-knowledge theorem about the protocol exists, in a Lean model;
  **rel** = Lean states only the relation the construction must establish (often about Lean-emitted bytes);
  **mirror** = Lean models the arithmetic or parameters, and Rust agrees with it only by hand, by tests or by
  pinned text; **none**; **extracted** = Lean is about Rust extracted by Aeneas (qsag only). Every Lean
  model except qsag's extracted functions is a hand-written mirror of the Rust; no theorem links any model
  to the Rust that runs (lean-assumption-ledger §2 L16).
- **Use markers**: **P** a non-test caller on a deployed path; **T** tests, examples or benches only;
  **N** no caller found; **?** not established.

---

## 1. The picture in one page

There are **seven proof-system families** with code in the tree. Two further proof techniques appear
only in passing and were not surveyed: ZKBoo / MPC-in-the-head over `GF(p^5)` in `qsag-cred`'s
`blind_vc`, and Galois-ring VOLE checks in `gr128_flow_fba` (consumers-and-paths C21;
fp61-and-descriptors §1.27).

| | family | field (table / challenge) | hash and Merkle | commitment | where it runs | what sits on it |
|---|---|---|---|---|---|---|
| B | binary slab | `GF(2^64)` words / `GF(2^320)` | TurboSHAKE256, 50-byte (and 32-byte) Octopus Merkle trees | `BinPcs` (transparent); ZK-Ligero, coset ZK-BaseFold, Diamond `zk_pcs`/`zk_bitpcs` (hiding) | off chain | panzk machines and step relations, onion stamps, cap-fold, sheetpan IVC, `dsig-agg` signature aggregation, passkey binary half |
| F | `Fp61` + WHIR | `Fp61` / `Ext5` | same TurboSHAKE256 Merkle and transcript; Poseidon2 in circuits | WHIR (single, pair, staggered, Round-0), hiding WHIR | off chain | three provers: descriptor PIOP (`dsig-piop`), open-hypergraph optic prover, dark-coord Spartan; guardrail, zkstripe, certs, realcrypto, zkML |
| L | Ring71 lattice | `Fp61[X]/Phi_71 = GF(p61^70)`; Tier-0 `R_243`; PikkuFold `R_q49` | `dsig_field` transcript (PikkuFold: SHA-256) | Akita 2-tier, OuterLab (LaBRADOR), LNP-Lite | off chain | wraps that replace the slab's opening: Akita `SPA1`, `SLB1`, `SLBZ`/`SLZ2`, `SLBA` |
| C | Circle-P256 | circle group of `F_p256`; `Fp256` / `Fp256Ext2` | not established | hiding Circle-BaseFold | off chain | P-256 ECDSA for the passkey |
| S | SolanaKeccakSlab | Wiedemann tower `GF(2^16) ⊂ GF(2^64) ⊂ GF(2^192)` | Keccak-256 (`sol_keccak256`), 32-byte Merkle | unique-decoding ZK BaseFold, E80 only | on chain (Solana) | pool spend, spine-vault object lanes, outbox payouts |
| Q | qsag Hem | Goldilocks `Fp5 = F_p[X]/(X^5-3)` | TurboShake400 or Poseidon2Gl24; cSHAKE256 roots | WHIR (Johnson radius) | off chain | K-to-1 hash-signature aggregation, zk-Hem v2, committee batching |
| V | VOLE-in-the-head | `GF(2^320)` MACs | not established | VOLE commitments | off chain | app-glue (M3); no production caller |

Sources: fields-and-openings §1.1–1.9; wraps-recursion-chain §1.1–1.6, §1.18–1.26;
fp61-and-descriptors §1.3, §1.17, §1.25, §1.27; panzk-machines-and-apps §1.10.

```
                     Lean emitters  ──  .dsig.cbor ─────────────┐      SLBC / WPRG / SVB5 / gates / XOR-AND
                                                                │                 │
   [F] Fp61/Ext5 + WHIR  ── BitZ bridge (Ext5 claim on bits) ──►│──►  [B] binary slab  ── same SLBC bytes ──► [S] SolanaKeccakSlab
       dsig-piop                                                │      dsig-slab, keccak-gkr,               (on chain; own decoder,
       hypergraph optic   ◄── ring switch (WHIR-committed bits ─┘      twist, agg, sheetpan                  own field and hash)
       dark-coord Spartan      -> GF(2^320) claim; Keccak discharge)        │
             │                                                              ├─ claim batch + parity bridge ──► [L] Akita (SPA1)
             └── ZKU2: WHIR Round-0 + Ring71 LaBRADOR tail ──► [L]          └─ claim batch + ring switch to GF(2^162) ──► [L] SLB1 / SLBZ
   [C] Circle-P256  ◄── 3x GF(2^128) MAC over 768 interface bits ──►  [B] XorAndZkCo   (the passkey)
   [Q] qsag Fp5 + WHIR       no bridge to any other family
   [V] VOLE-in-the-head      bridge to [F] only in realcrypto's P-256 link tests
```

The bridges, in words:

1. **BitZ bridge, `F` claim into `B`.** An `Ext5` claim on bits committed in `BinPcs` becomes masked
   integer sums proved in the exponent of a generator of `GF(2^320)^*`, ending in one `GF(2^320)` claim on
   the same commitment. It runs an `Fp61` descriptor on slab bit columns (`dsig_slab::piop`). The plain
   bridge is not zero knowledge; the ZK bridge has no production caller (fields-and-openings §1.22, §1.24;
   fp61-and-descriptors §2.3).
2. **Ring switch over WHIR, `F` commitment into `B` claims.** Bits committed once in hiding WHIR yield
   both an `Ext5` and a `GF(2^320)` value. It is used by `dsig-agg`'s symphony tick to discharge Keccak
   boundary claims (fields-and-openings §1.20, §1.21; fp61-and-descriptors §1.12).
3. **Wraps, `B` into `L`.** Akita replaces the slab's opening by a Ring71 commitment through a parity
   bridge. `SLB1`/`SLBZ` use a ring switch to `GF(2^162)` and an `R_243` Tier-0 commitment
   (wraps-recursion-chain §1.8–1.11).
4. **`ZKU2`, `F` into `L`.** An opt-in tail of the unified hiding PIOP closes WHIR Round-0 with a Ring71
   LaBRADOR proof, documented as not 128-bit QROM (fp61-and-descriptors §1.10).
5. **MAC link, `B` with `C`.** The passkey's binary half and its Circle-P256 half are tied by a 3-repetition
   `GF(2^128)` MAC over 768 interface bits (panzk-machines-and-apps §1.19).
6. **Shared circuit bytes, `B` with `S`.** The same `SLBC` and `WPRG` bytes are proved by the slab and by
   the on-chain verifier. Each side has its own decoder. No proof crosses (wraps-recursion-chain §2, §3.1).
7. **Lean-only bridge, `F` with `B`.** `SlabExtractorBridge` composes the `Fp61` hiding-PIOP extractor with
   the slab circuit relation through `SlabPiopCompilation`, a hypothesis that nothing constructs
   (lean-assumption-ledger §2 L6).

---

## 2. The grid

Each cell lists constructions as `name [use; Lean]`. Cells the surveys leave empty are marked "—".

### Field
- **B**: `GF(2^64)` [P; mirror: lawful field, `GF64Words` transcribes the Rust multiply] · `BinExt = GF(2^320)` [P; mirror: irreducibility proved, Rust product checked only by KATs] · Wiedemann tower in `dsig-binfield` [?; none] (fields-and-openings §1.3–1.5)
- **F**: `Fp61`, `Ext5` [P; mirror: `p61_isPrime`, `Ext5Field.irreducible_m5`; `BitVecReducer` transcribes Rust `reduce122`] (fp61-and-descriptors §1.1)
- **L**: `Ring71 = Fp61[X]/Phi_71` [P via `SLBZ`; mirror: `Phi71Field.irreducible_m71`] · `R_243` Tier-0 [P via `SLBZ`] · `R_q49` (PikkuFold) [N] · `Ring64` [T, `cfg(test)`] (wraps-recursion-chain §1.1, §1.6, §1.10)
- **C**: `F_p256` circle group, `Fp256Ext2` [P; mirror: group law, `g96` order in `CircleP256.lean`] (fp61-and-descriptors §1.25)
- **S**: tower `GF(2^16) ⊂ GF(2^64) ⊂ GF(2^192)` [P; none] (wraps-recursion-chain §1.18)
- **Q**: Goldilocks `Fp5` [P; extracted: Fp5 arithmetic] (wraps-recursion-chain §1.24; lean-assumption-ledger App. C §C.3)
- **V**: `GF(2^320)` MACs [N; mirror: `BinExtVole`] (panzk-machines-and-apps §1.10)

### Hash and Merkle
- **B and F share** `dsig-field`: TurboSHAKE256 Merkle (50 B; 32 B for E80 hiding openings), Fiat–Shamir `Transcript` / `BinTranscript`, `XofRng`, TurboSHAKE proof of work [P; none: the opening theorem takes `merkleCollision` as a free `Prop`; every ZK theorem is in the interactive model] (fields-and-openings §1.6, §1.8, §1.9; lean-assumption-ledger §2 L2)
- **F**: Poseidon2 width 16 over `Fp61`, two Rust copies (`dsig-field`, `dsig-dark-coord`) [P; mirror: dark-coord constants checked against Lean `Guardrail.permute`] (fp61-and-descriptors §1.2)
- **L**: `dsig_field` transcript for Ring71 challenges [P] · SHA-256 Fiat–Shamir in PikkuFold [N] (wraps-recursion-chain §1.1, §1.6)
- **C**: TurboSHAKE proof of work shared with B [P] (fields-and-openings §1.6)
- **S**: Keccak-256 Merkle, 36-byte transcript, PoW; statement MMR [P; none] (wraps-recursion-chain §1.19, §1.23)
- **Q**: TurboShake400 / Poseidon2Gl24; 400-bit sponge; cSHAKE256 roots [P; extracted: Keccak round and sponge, Merkle pair ordering] (wraps-recursion-chain §1.24, §1.26; lean-assumption-ledger App. C §C.3)
- **V**: —

### Commitment and opening
- **B**: `BinPcs` transparent, affine fold at the Johnson radius [P; proto, under hypothesis `CWYZ26_AffineBaseFoldSound`, in list form; plan rows checked by kernel] · ZK-Ligero `ZKO2`, the default hiding-slab opening [P; none] · coset ZK-BaseFold `ZKB1` [P (onion stamps, cap-fold, umem); proto for zero knowledge only, round 0, no soundness] · `zk_pcs` (Diamond) [P via hiding Keccak GKR; proto for zero knowledge only] · `zk_bitpcs` [P via hiding Keccak GKR; proto: ZK bijection plus a partial `zkBitPcs_opening_sound`] · umem snapshot commitments (`ZkBaseFold` [P], `ZkBitPcs` [T]) (fields-and-openings §1.14–1.19; slab-and-coprocessors §1.13)
- **F**: WHIR single [P; mirror: schedule arithmetic over a free `U`] · WHIR pair / staggered [P for bus-carrying hiding descriptors; mirror for `PAIR_PLANS`, runtime schedules unpinned] · Round-0 [P? used by `ZKU2`] · hiding WHIR [P; none for hiding] (fp61-and-descriptors §1.3–1.5; fp61-and-descriptors §3 O3)
- **L**: Akita 2-tier [T (sheetpan tip, `sem_vm` backend); proto only with the lattice extractor as hypothesis] · LNP-Lite [P via `SLBZ`; proto: HVZK simulatable under hypotheses] · `R_243` Tier-0 [P via `SLBZ`] (wraps-recursion-chain §1.2, §1.4, §1.10)
- **C**: hiding Circle-BaseFold [P; mirror: Johnson, RBR, QROM, ROM hypotheses never discharged] (fp61-and-descriptors §1.25; lean-assumption-ledger §2 L8)
- **S**: `SolanaKeccakBaseFold` [P; none] (wraps-recursion-chain §1.20)
- **Q**: WHIR over `Fp5` [P; proto for a Lean model verifier, under `hRoots`, `hMerkle`, with a Fiat–Shamir transform different from Rust's] (lean-assumption-ledger App. C §A, §C)
- **V**: VOLE commitments [N; mirror: `VoleQsRbr` parameter conditions] (panzk-machines-and-apps §1.10)

### Claim reduction
- **B**: claim batch [P; proto `claim_batch_sound`, consumed by nothing] · tiling [P, transparent only; proto: identity] · char-2 masked sum-check [P; proto: simulator bijection] · `MaskBank` [P] · Frigo–shelat trace packing [P; proto for the coset use only] · hiding masked batch in `zk.rs` [P; none] · grand-product GKR `bitz_gkr` [P; proto for zero knowledge only] · BitZ bridge, plain [P; mirror: masked round only] · BitZ bridge, ZK [N; proto: composed HVZK] (fields-and-openings §1.12, §1.13, §1.17, §1.22–1.24; slab-and-coprocessors §1.1, §1.2, §1.4)
- **F**: plain PIOP [T (M1 SHA-256 on the slab), and `dsig-satkat`; proto `piop_sound`, ideal PCS] · hiding PIOP [P; proto `piop_zk_sound`, no composed ZK theorem] · unified linked `ZKU1`/`ZKU2` [T; none] · Libra mask [P; proto: bijection] · ring switch over WHIR [P (symphony tick); proto: fixed-coin bijections, composition not mechanised] · optic reverse-adjoint sum-check [P (panzk); proto per layer only] (fp61-and-descriptors §1.2, §1.8–1.10, §1.12, §1.17)
- **L**: OuterLab [P via `SLBZ`; mirror of `build_next_lane`; JL and forking lemmas not proved] · parity bridge [T; proto `blinded_bridge_sound`] · ring switch to `GF(2^162)` [P via `SLBZ`; proto `LaBinius71Reduction`] (wraps-recursion-chain §1.3, §1.8, §1.10)
- **C**: ZK Quad-GKR [P; rel: the ECDSA theorem is about a Lean statement, not the Rust template] (fp61-and-descriptors §1.25)
- **S**: outer and inner sum-check, Shout GKR, Galois–Vandermonde ring switch [P; none] (wraps-recursion-chain §1.21)
- **Q**: front R1CS sum-checks [?; none: missing from the language the Lean proves] (lean-assumption-ledger App. C §A)
- **V**: batched Quicksilver check [N; mirror] (panzk-machines-and-apps §1.10)

### Relation or coprocessor
- **B**: `Wiring` [P; proto] · `WordWiring` [P, one caller; none] · `WiringZk` [P; none] · pointer link / hiding pointer link [T (`sem_vm`); proto, up to the masked sum-check] · adjacent and aligned links [T; proto `PortChecks`] · channel `ChannelCo` [P? (`sorted_gap_nft`); rel] · `ChannelZkCo` [T; rel] · public-table Shout [N; none] · self-Shout / hiding self-Shout [P (`slab_circuit`); rel] · Twist memory [P (panzk umem); proto transparent only] · word AND family [P; rel] · integer multiplication [P; rel] · `BinExtMulCo` [T; proto] · `SimdBinExtMulCo`, `BinExtMulZkCo` [T; none] · gate circuit `CircuitCo` [T; proto] · Keccak-p GKR, transparent [P (`dsig-agg`, sheetpan); mirror: RMFE packing identity only] · `KeccakCo`, `KeccakSponge1BlockCo` [P; none] · hiding Keccak GKR [? (symphony tick only); none] · `dsig-agg` sponge wiring [?; rel `wiringStmt_sound`, sum-check not modelled] · XOR-AND `XorAndCo`/`XorAndZkCo` [P (passkey); rel for SHA-256, sum-checks not proved] (slab-and-coprocessors §1.5–1.23; panzk-machines-and-apps §1.9)
- **F**: descriptor gates, LogUp pulls, LinMem buses (inside the PIOP) [P] · Shout over `Fp61`, Optic+Shout [P (panzk zkML, kernels); rel `shoutOneHotRead_sound` about a model] · veiled regions, umem ports [P (`catena_umem`); none] (fp61-and-descriptors §1.7, §1.18, §1.19)
- **L**: — (the lattice proves linear relations and norms)
- **C**: 3-MSM and ECDSA relation, assembled in Rust [P; rel about a Lean statement, outside the Law-1 gate] (fp61-and-descriptors §1.25, §3 O9)
- **S**: AND rows, public `ShoutRead`, `IntMul` glue rows [P; none] (wraps-recursion-chain §1.21)
- **Q**: R1CS plus Poseidon2 S-box plus LogUp [?; none: `hCodeSound` open] (wraps-recursion-chain §1.25; lean-assumption-ledger App. C §B)
- **V**: XOR-AND satisfaction [N] (panzk-machines-and-apps §1.10)

### Constraint format
- **B**: `SLBC` v1/v2 [P; rel: codec round trip proved, Rust lowering modelled "by inspection"] · `WPRG`, two encodings under one magic [P; round trip covers the Lean 36-byte encoding only] · gate text table [T] · XOR-AND text [P] · `SVB5`/`SVE1` books and entries [T; Lean-emitted, pins kept by hand] (slab-and-coprocessors §1.17, §1.19; panzk-machines-and-apps §1.1, §1.3, §3.5)
- **F**: canonical dCBOR descriptor [P; rel: `Sat` is the spec; `dsig-emit --check` compares bytes; 242 `sat` KAT lines] · R1CS tape (dark-coord) [P; rel] · hypergraph bundles [P] (fp61-and-descriptors §1.7; lean-assumption-ledger App. A §C)
- **L**: consumes `SLBC` (`SLZ2`) (wraps-recursion-chain §1.11)
- **C**: `QuadProgram` built in Rust [P; none] (fp61-and-descriptors §1.25)
- **S**: own `WPRG` and `SLBC` readers, lowered to `SLIR` [P; none] (wraps-recursion-chain §1.21)
- **Q**: not established
- **V**: `panzk_xorand::Circuit` [N] (panzk-machines-and-apps §1.16)

### Machine
- **B**: `sem_vm` [T; proto `book_sound` under `hExec`, `hArena`, `hHash`] · W, the single-circuit word runtime [P (tab step); rel] · M1 [T] · M2 [T] · zkHOL, ZkLean checker machines [P (upgrade floor in `spined`); rel about emitted circuits] · Twist umem chains [P] (panzk-machines-and-apps §1.1, §1.4–1.6, §1.14; slab-and-coprocessors §1.14)
- **F**: hypergraph veiled regions with umem ports [P; none] (fp61-and-descriptors §1.19)
- **V**: M3 app-glue [T; none] (panzk-machines-and-apps §1.16)
- **L, C, S, Q**: —

### Compiler
- **B**: `SemReg.compile` [T; proto `compile_refines`] · Bushel compiler to `WPRG` [P; proto] · Pancake `compileWordRegion` to `WPRG` [P; proto] · `WRegion`/`FutamuraSlabEmit` to `SLBC` [P (residual membranes); proto; Rust specializer mirrors by hand] · passkey `glue_gen` (Rust) [P; compared to the Lean artifact by 8 random evaluations] · sheetpan in-circuit verifier `EvalVm` (Rust) [T; none: `hlink`] (panzk-machines-and-apps §1.2, §1.7, §1.8, §1.13, §1.19; wraps-recursion-chain §1.14)
- **F**: `compileRegionW` to a descriptor [N for Rust ("no Rust loads the Fp61 descriptors"); proto] · weld `lowerChecked` to a hypergraph [P via `dsigc`; proto through a hand mirror] · `dsig-catena` [N as a crate dependency; outputs reach panzk as pinned bundles] · `MultiBackendPiop`, `Rvsdg` [N; Lean only] (fp61-and-descriptors §1.15, §1.16; panzk-machines-and-apps §1.7)
- **V**: app-glue Rust compiler [T; none] (panzk-machines-and-apps §1.16)
- **L, C, S, Q**: —

### Program or statement
- **B**: `SLBC` statements: onion stamp, cap-fold, prefix-spine climb, permuted conservation, salted cell op, residual membranes, receipt circuits, sorted-gap lanes, certs ranked reasons and bisim, blinded-port legs [P; rel per artifact] · tab step `WPRG` [P] · conservation kernel `WPRG` [P, also on S] · zkTLS gadgets [?; rel per gadget, chaining in Rust] · WebAuthn `SLBC` [N] · leanXMSS / SPHINCS / XMSS / QUASI verification [?; mirror of parameters, pinned] (panzk-machines-and-apps §1.11–1.13, §1.17; slab-and-coprocessors §1.25, §1.26)
- **F**: realcrypto SHA-256 [P via the slab] · AES-GCM, P-256, ML-DSA-65 [T; rel] · guardrail turn [P (keygate); rel, chain theorem vacuous] · NFA absence [P (keygate); rel] · zkstripe [T] · aikwua telemetry [N] · kernel receipts, chained training [P] · certs Datalog, Horn, Farkas, ... [?; rel] (fp61-and-descriptors §1.20–1.24; consumers-and-paths C16, C22)
- **C**: passkey-linked ECDSA [P] (fp61-and-descriptors §1.25)
- **S**: `poolSpendCircuit` [P; rel about the emitted artifact] · `prefixSpineSlabCircuit 4` [P; rel] (consumers-and-paths C11, C14)
- **Q**: Hem K-to-1 aggregation [P (`qsag-quorum`, CLI)] · zk-Hem multisig, migration [?] (wraps-recursion-chain §1.24, §1.25)
- **L, V**: —

### Wrap, recursion, aggregation
- **B**: sheetpan IVC step `SSP1` [T; proto conditional on `hlink`, the unproved in-circuit verifier] · sorted-gap NFT block `SNB1` [P (panzk light client, inferred); rel] · `dsig-agg` wired Keccak aggregation (tick, leanXMSS) [?] · slab-circuit batch [P] (wraps-recursion-chain §1.14, §1.16; slab-and-coprocessors §1.24, §1.25)
- **F**: two-phase link [T] · dark-coord collaborative prover [P (`dark_batch`)] (fp61-and-descriptors §2.8, §1.27)
- **L**: Akita `SPA1` [T] · `SLB1` [T] · `SLBZ`/`SLZ2` [P (cap-fold, zklean, zkhol, layerless spine, settlement wire)] · `SLBA` [T] · `fold_ring71` [T, `cfg(test)`] · PikkuFold [N] (wraps-recursion-chain §1.5, §1.6, §1.9–1.12)
- **S**: statement batching `B ≤ 8` [P] (wraps-recursion-chain §1.21)
- **Q**: Hem aggregate, `HierarchicalHemAggregate`, `QSAGIVC2` (batching, not recursion) [P / T] (wraps-recursion-chain §1.26, §3.8)
- **C, V**: —

### On chain
- **S**: `dsig-solana-sbf` (frozen VK accounts, verify crank, `PQVERF02` receipt) [P] · statement MMR [P] (wraps-recursion-chain §1.22, §1.23)
- No proof system: `qsag-solana-sbf` treasury (hash signatures), the `Dispute58` court, tab escrow, ML-DSA-44 and Ed448 cranks (wraps-recursion-chain §1.27; consumers-and-paths C4–C9)

### Host protocol
- **B**: onion stamps, cap-fold, blinded port, sheetpan block bundle [T], Bushel host and layerless spine [P], passkey delegation [P], zkTLS host protocols [?] (consumers-and-paths C17, C21; wraps-recursion-chain §1.17; panzk-machines-and-apps §1.18–1.21)
- **F**: guardrail envelope [P], zkstripe receipts [T], dual committed seam [T], symphony tick Keccak discharge [?] (fp61-and-descriptors §1.14, §1.24; slab-and-coprocessors §1.24, §1.27)
- **C**: passkey composition [P] (panzk-machines-and-apps §1.19)
- **S**: spine vault, pool spend, outbox [P] (consumers-and-paths C11, C13, C14)

---

## 3. End-to-end paths

From consumers-and-paths §2. "Est." is what establishes the claim: **proof**, **check** (probabilistic),
**court** (bonded claim answered or slashed), **sig** (signatures).

| # | path | claim | est. | verified where | level (where stated) | assumes | weakest link |
|---|---|---|---|---|---|---|---|
| P1 | pool spend on chain | spender owns an unspent note | proof: S, Lean-emitted `WPRG`, `PQVERF02` | on chain | ≥ 81.29 q / 109.99 c, E80 only (`dsig-solana-wire/src/pcs.rs:19-27`) | Keccak/TurboSHAKE, prover HVZK, a relayer | the single E80 tier; unlinkability needs a relayer (consumers-and-paths §2 P1, §3.12) |
| P1b | qsag-funded deposit | deposit paid by a treasury spend | sig: Jorts threshold | on chain | E80-1TX default, no bit figure | 2-of-3 committee | committee threshold (consumers-and-paths §2 P1b) |
| P2 | pool open (node) | passkey holder delegates one tab scope | proof: passkey (B + C) + Baggy sig | worker node | E80 ≥ 80 q; S128 128 q (`zk_passkey.rs:12-17`) | P-256 classical; a pool tree the program does not create | E80 admitted; the `DRGPOOL2` tree has no on-chain counterpart (consumers-and-paths §2 P2) |
| P3 | spine-vault tip | 64 lanes fold correctly | court; fault 3 by proof (S) | on chain | lanes E80; optimistic part unstated | a watcher in the window; data availability | the watcher and data availability (consumers-and-paths §2 P3) |
| P3b | outbox payout | payout leaf under the root | proof: S | on chain | E80 | the tip that set the root | inherits P3 (consumers-and-paths §2 P3b) |
| P4 | tab tick | payer released Δ ticks | hash chain | on chain | 128 q / 256 c, derived (atlas p16) | Keccak preimage | client release discipline (consumers-and-paths §2 P4) |
| P4b | pay-channel settle | voucher for this amount | Merkle PayWord | on chain | as P4 | worker's close watcher | the 10 s watcher (consumers-and-paths §2 P4b) |
| P5 | inference response | `b*` is the correct product | check: Freivalds sketch + signed receipt | client | miss ≤ 2^-116; privacy E80 84.2 q | sketch built from the registered `W` | privacy at E80; registrar trust on the PIR path (consumers-and-paths §2 P5) |
| P6 | receipt dispute | the signed cell is wrong | court (`Dispute58`) or one-tx recomputation | on chain | exact; Lean `dispute58_two_round_cheater_always_slashed` | a challenger in time | bond floor is a constant, never the tab's value (consumers-and-paths §2 P6, §3.1) |
| P7 | Ed448 fraud slash | operator equivocated | sig: Ed448 + ML-DSA-44 cranks | on chain | Ed448 224 c / 0 q | ML-DSA pin | crank cost (consumers-and-paths §2 P7) |
| P8 | discovery advert | live bonded operator | sig | client | none stated | honest RPC | not wired into worker lists (consumers-and-paths §2 P8) |
| P9 | keygate signing | action authorized by policy | sig + macaroon + optional F proof | broker process | passkey E80/S128; Baggy `SHA3_128F` | broker host | one Ed25519 key in one process (consumers-and-paths §2 P9, §3.6) |
| P10 | passkey as credential | an ES256 assertion exists | proof: B + C | keygate, node | E80/S128 | ES256 classical | P-256 (consumers-and-paths §2 P10) |
| P11 | zkTLS | server sent this record | proof: B (S128 default) + notaries + co-sign | oracle verifier | S128 or E80 | `t` honest notaries | classical handshake; no consumer in that area (consumers-and-paths §2 P11) |
| P12 | onion stamp | relay paid once | proof: B (S128, coset BaseFold) + ML-DSA-44 | relay | S128 | mint honesty | it pins coset ZK-BaseFold, still analysed at unique decoding; the transparent opening moved to the affine fold at `267f0a22` and the hiding one is queued to follow, which will change its proof bytes (consumers-and-paths §2 P12, inferred there) |
| P13 | 3PC inference | output correct, inputs private | MPC with MACs | custodians | MAC < 2^-121.97; 40-bit masks | ≤ 1 of 3 corrupt | 40-bit masks; test-only caller (consumers-and-paths §2 P13) |
| P14 | single-server FHE | GEMM stages correct | check: ring Freivalds | client | Freivalds < 2^-112 | RLWE | key switching unchecked; no caller (consumers-and-paths §2 P14) |
| P15 | Dragon's Breath | product is `X·W` | check: spark Freivalds | client | 80.9 q E80 | LPN, TEE triad | LPN cost model (consumers-and-paths §2 P15) |
| P16 | aikwua telemetry | meter stayed in envelope | proof: F | any verifier | E80 | Poseidon2 | archived, stale pin (consumers-and-paths §2 P16) |
| P17 | cap-fold presentation | capability descends from root | proof: B (S128) | Bushel host | S128 | registry root authentic | the registry root (consumers-and-paths §2 P17) |
| P18 | off-chain settlement | vault and bond ops applied | the daemon's own run + sheetpan nullifier proofs | node / light client | none stated | the daemon host | the daemon, unjournaled proofs (consumers-and-paths §2 P18) |

Three facts cut across the paths:

- **The weakest proof on the money path is the on-chain one.** Every on-chain ZK consumer is at E80,
  while off-chain consumers of the same Lean circuits run S128 (consumers-and-paths §3.3).
- **No off-chain proof, wrap or recursion reaches the chain.** Sheetpan reaches it only optimistically,
  through fraud proofs that re-implement the nullifier tree with another hash (wraps-recursion-chain §3.1, §3.2).
- **The Lean ideal-world carrier composes with the slab, not with the verifier the chain runs**
  (consumers-and-paths §2 "Seams", §3.4).

---

## 4. What the theorems rest on

### 4.1 Named assumptions

| assumption | consumed by | discharged? | known satisfiable? |
|---|---|---|---|
| `CWYZ26_AffineBaseFoldSound` (list bound, fold MCA, good-fiber density) | every `BinPcs` opening theorem, `spine_binPcs_sound` | no: a preprint's Lemma 3.2 and Thm 4.10 on `GF(2^64)` subspace codes | only by a query phase that accepts nothing (lean-assumption-ledger §2 L1) |
| `BCIKS20_UniqueDecodingBaseFoldSound` | nothing at `f2033804`: `ff05ca5d` replaced it by the row above in `Batch`, `BinPcsBridge`, `BinPcsPlan` and panzk `SheetpanStepSound`. The hiding openings are still analysed at unique decoding, in Rust only | n/a | it was satisfiable only by the reject-all phase (lean-assumption-ledger §2 L1′) |
| `merkleCollision : Prop`, `¬ merkleCollision` | every `BinPcs` theorem | no; the collision term is only arithmetic in the envelope | free `Prop` (lean-assumption-ledger §2 L2) |
| `baseFoldAccepts` | `binPcsVerifyAt` | instantiated by the computing query phase `BinPcsVerify.baseFoldOf` in `verify_opening_sound` (section 4.2); otherwise constrained only by L1 | n/a (lean-assumption-ledger §2 L3) |
| `contract` (coprocessor claims ⇒ relation) | `spine_binPcs_sound`, `slabSpine_sound`, sheetpan | **never instantiated** | only by `relation := True` (lean-assumption-ledger §2 L5) |
| `SlabPlan.Lowers` (Rust lowering) | slab circuit and sheetpan theorems | "by inspection" | not shown (lean-assumption-ledger App. A §B) |
| `SlabPiopCompilation` (Fp61 assignment decodes to a slab table) | `slab_circuit_knowledge_soundness_bridge`, panzk refinement | **never constructed** | not shown (lean-assumption-ledger §2 L6) |
| WHIR `Unmodelled` fields with BCIKS20, DKT26, ACFY24, PoW, CDHZ25, ROM, pair hypotheses | every shipped WHIR theorem, tiers | proximity: DKT26 for ArkLib codes in `lean-arklib`, UD from BCIKS20 Thm 4.1 in `lean-real`; neither importable by the main tree; ACFY24, PoW, CDHZ25, ROM never | toy consistency witness only (lean-assumption-ledger §2 L7, App. D §B) |
| Circle hypotheses (Johnson, RBR, QROM, ROM) | Circle-P256 schedules | no | consistency witness (lean-assumption-ledger §2 L8) |
| staggered WHIR hypotheses | joint P-256 opening | no | not checked (lean-assumption-ledger §2 L9) |
| HashSig: quantum Avg-Search, reduction loss | leanXMSS / SPHINCS parameters | no | not shown (lean-assumption-ledger §2 L10) |
| `RightInverse` (Diamond Lemma 4.4) | ZK-BaseFold, `zk_bitpcs`, spine simulators | **yes**, for the novel basis | yes (lean-assumption-ledger §2 L11) |
| `hring` (ring-switch identity) | `zk_bitpcs_simulator` | **yes** | yes (lean-assumption-ledger §2 L12) |
| `Spans` / `JointSpans` | spine simulators | checked at run time by the verifier | yes (lean-assumption-ledger §2 L13) |
| ideal PCS inside `RunGood` | every PIOP soundness theorem | not composed with any WHIR theorem | n/a (lean-assumption-ledger §2 L15) |
| `hExec`, `hArena` (free `heap`), `hHash` (free `sponge`), `AdjFact`, `AlignedFact`, `hcov` | `book_sound`, `book_sound_ports` | no accept ⇒ fact theorem; `sponge` never instantiated with Keccak; `heap` not tied to `pre_root` | yes, by kernel-checked teeth; load-bearing by negative teeth (lean-assumption-ledger App. B B-1..B-6) |
| idealised final PCS claim in `BinExtRecursion` | `field_rows_rejected` | not composed with any opening | modelling choice (lean-assumption-ledger App. B B-4) |
| `hP`, `hsplit`, `hco`, `hlink` (sheetpan step contract) | `receipt_ivc_knowledge_sound` | no; `hlink` is the in-circuit verifier | not shown (lean-assumption-ledger App. B B-11..B-14) |
| `PanSemArticleModel`, residual axioms, `hInj`, article checks | HOL4 ↔ Pancake bridge | run-time checks only | in a hand-built model only (lean-assumption-ledger App. B B-19..B-22) |
| `IntegrityCarriers`, `HidingCarriers` | Bushel refinement contract | tautological instance; no instance | trivially (lean-assumption-ledger App. B B-26, B-27) |
| `hRoots`, `hMerkle` (qsag) | deployed qsag QROM theorems | no | not shown for a real 400-bit Merkle (lean-assumption-ledger App. C §B) |
| `hCodeSound` (qsag migration) | migration theorem | no | it is the whole circuit-correctness obligation (lean-assumption-ledger App. C §B) |
| `SigningPrimitiveBounds` | qsag EUF-CMA bounds | by design, never | meaningful for restricted classes (lean-assumption-ledger App. C §B) |
| `CodeDistance` (RAA) | hfhss RAA settlement rows | only for the repetition code; false for RAA at identity permutations | (lean-assumption-ledger App. C §B) |
| `hUnforgeable` (perfect Ed448), `hNoFault`, `PrimeModSpec`, `hNodeCF` | court twins, kron projection | no; `PrimeModSpec` never built; `hNodeCF` uninhabitable | (lean-assumption-ledger App. D §B) |
| `KeccakPermutationRelation` (ML-DSA) | ML-DSA theorems | **yes**, derived from `Sat` of the pinned K descriptor | yes (lean-assumption-ledger App. A §B) |
| Poseidon2-over-`p61` binding of the NFA commitment | NFA-absence meaning | not stated anywhere | implicit (lean-assumption-ledger App. A §B) |

No `axiom` and no `sorry` in any tree except qsag's challenge stubs (132 by design) and 212 in
`qsag/aeneas`, which is outside every gate (lean-assumption-ledger §2 "Axioms and sorry").

### 4.2 Breaks in the chain

**Steps that run in Rust with no Lean model:**

- Keccak-p GKR layers (only the RMFE packing identity) and the hiding Keccak GKR (slab-and-coprocessors §1.20, §1.22).
- The `zk_pcs` soundness, ZK-BaseFold soundness, all of ZK-Ligero, and the hiding spine's masked batch sum-check (fields-and-openings §3.8; slab-and-coprocessors §1.4).
- Public Shout; the self-Shout, word-AND, intmul and channel protocols, whose relations only are stated; `KeccakSponge1BlockCo`'s pad check; the SIMD rank-1 collapse; `SimdBinExtMulCo`; ZK Twist and umem chains; the `dsig-agg` wiring sum-check (slab-and-coprocessors §3.3).
- The unified linked PIOP `ZKU1`/`ZKU2` (fp61-and-descriptors §3 O4).
- The hypergraph `verify_optic_adjoint` and veiled regions (fp61-and-descriptors §1.17, §1.19).
- The whole on-chain verifier: tower field, `SLIR` lowering, ring switch, BaseFold (wraps-recursion-chain §1.18–1.21).
- The sheetpan in-circuit verifier, about 10k lines of hand-laid Rust (wraps-recursion-chain §3.3).
- The SLBA aggregation; zkTLS gadget chaining; the passkey glue regenerator (wraps-recursion-chain §1.12; panzk-machines-and-apps §1.17, §1.19).

**Models with no link to what runs:**

- `binPcsVerifyAt` for `pcs.rs` before `Dsig.Spine.BinPcsVerify` (2026-12-11); only the plan table is compared, and only as text (fields-and-openings §2).
  That module computes the transparent `verify` (query and Merkle phase included) on the Rust's bytes at
  plan-table rows, agrees with it on the 51 cases of `dsig-kats` (`BinPcsVerifyKat`), and proves that its
  accept is a `binPcsVerifyAt` accept at the transcript's coins (`verify_accept_binPcsVerifyAt`). The hiding
  openings, the external-PoW path and parameters off the plan table have no such model.
- The PIOP `ZkVerifier` for `zk.rs`, which differs on small tables (`n + 2` vs `max(n+2, 5)` blinded variables) (lean-assumption-ledger §3.2).
- WHIR's bounds, which are about a free `U`, never the verifier (lean-assumption-ledger App. D §C.3).
- The passkey's composed theorem, which is about a VOLE binary half and a WHIR P-256 opening; the shipped
  passkey uses neither (panzk-machines-and-apps §3.1).
- The sheetpan Lean pinned `Q = 208` while the working tree set `STEP_Q = 116` (wraps-recursion-chain §3.5). At `f2033804` `SheetpanIvcBridge.lean` states `STEP_Q = 116`; the agreement is still by hand.
- The Dreggference models of wire state machines, with Rust named only in docstrings (lean-assumption-ledger App. D §C.6).
- The qsag Lean verifier and Fiat–Shamir model, which differ from the shipped verifier; the extracted whole
  verifier is off the production path (lean-assumption-ledger App. C §C).

**Theorems that should compose and have no connecting statement:**

- Coprocessor sum-checks → `contract` → `spine_binPcs_sound` (lean-assumption-ledger §3.1 item 1).
- `claim_batch_sound` and `tiled_claim_iff` → `binPcs_opening_sound`. The deployed path, claims → batch →
  opening, has no end-to-end statement (lean-assumption-ledger §3.1 item 2, §5 O2).
- `slab_unsat_opening_bound` composes with the idealised `spine_sound`, not the `BinPcs` model (lean-assumption-ledger §3.1 item 3).
- Descriptor `Sat` theorems never cite `piop_sound`, and `piop_sound` is never composed with WHIR (lean-assumption-ledger §3.2).
- `sem_vm`: verifier → link facts, word coprocessor → `hsat`, field coprocessor → PCS, `keccakSponge64_sound` → `hHash` (lean-assumption-ledger App. B §C).
- Pancake `emitted_*` with the HOL4 bridge (lean-assumption-ledger App. B §C).
- WHIR proximity in `lean-arklib`/`lean-real` → the main tree, which cannot import them (lean-assumption-ledger App. D §C.1).
- `ZkPoolSpend` → any proof-system soundness (lean-assumption-ledger App. D §C.4).
- The court twins → `court_no_framing_reduction` (lean-assumption-ledger App. D §C.5).
- `BinPcs` Fiat–Shamir: the QROM envelope is applied as a definition with no named hypothesis, unlike WHIR's `CDHZ25_QromEnvelope` (lean-assumption-ledger §5 O6).

**Statements provable without their hypotheses.** These have a conclusion `Collision H ∨ P`, where `Collision`
is a `Prop` over an infinite domain and a finite digest, so it always holds:

- dsig: `guardrailChain_sound`, `guardrailTurnExt5_merkle_inductive_step`, `guardrailTurnExt5_rollback_extract`,
  `commitment_binding`, `nullifier_binding`, `rollback_reveals_committed_secret`, `judge_slash_is_committed_secret`,
  `membraneCommitment_binding`, `membraneFill_verified_sound` (lean-assumption-ledger App. A §E.1).
- Spec and Dreggference: `merkle_opening_binding_or_collision`, `honest_worker_framing_immunity` (both copies),
  `honest_miner_never_slashed` (lean-assumption-ledger App. D §E1).
- The AxiomAudit "vacuity: clean" check passes all of them (lean-assumption-ledger §5 O3).
- Related: `flatSpineStep_implies_chained_steps` holds by definition; `angelic_witness_sound` has a decorative
  existential; `zkPoolSpend_requires_pinned_verifier_and_vk` reads back a definition
  (lean-assumption-ledger App. B E-5, E-7; App. D E9).

**At the survey commit the opening chain did not elaborate** (the edited `Batch.lean` had removed names that
`BinPcsBridge`, `BinPcsPlan`, `SheetpanIvcBridge` and panzk `SheetpanStepSound` still used, and
`BinPcsShipped.lean` failed its spec lock; lean-assumption-ledger §3.1 item 6, §5 O1). That was the affine
fold in flight. At `f2033804` the spec lock passes, and `lake build Dsig` (753 jobs) and `lake build PanZk.Zkvm.SheetpanStepSound` (84 jobs) both complete on bb2's shared tree after a fresh sync of the sources.

**Sheetpan's step and IVC were red on `main` from `dac2c327` to `e2ae7a47`.** `dac2c327` replaced the
Keccak GKR layer protocol (RMFE-packed layers, no wiring sum-check) and changed the `GkrProof` wire format;
sheetpan's in-circuit Keccak verifier and its hand-laid zero proof still spoke the old one
(`spine_block_e2e` failed in 0.01 s at `circuit_layout.rs:940`). The crate compiled, so only its tests
showed it. `e2ae7a47` ports the in-circuit verifier to the new layers (`dsig-sheetpan/src/keccak_gkr.rs`),
with a test that compares each layer against the native `verify_layer` and refuses four kinds of tampering.
It is still the hand-laid Rust verifier of the bullet above, with no Lean model.

---

## 5. The same idea, several times

How to read "retire" below. Checked at `f2033804`: none of the constructions a row proposes to retire
(public Shout, `ChannelZkCo`, M1, M2, M3 + `panzk-voleith`, `SLB1`, Akita, `DRGPOOL2`, the Rust-built
XOR-AND ChaCha circuit) and neither `fold_ring71` nor PikkuFold is among the 23 entries of
`protected_constructions` in `scripts/lean_spec_locks.json`. That list is hfhss's FHE, C127 and PoUW
constructions, `dark-ram`, the bonsai crates, `dsig-catena`, `PrefixUmem`, `CommonsMind` and Catena Umem.
The list is a floor, not the rule: a whole construction with no caller is research in this workshop, and
whether it leaves the tree is ember's decision each time. So read "retire" as "leaves the production
tier"; superseded twins of a living construction (`SLB1` under `SLBZ`, M1 under M2) are the only rows
where it means deletion without a further question.

| # | idea | versions and users | what actually differs | verdict |
|---|---|---|---|---|
| 1 | binary openings | `BinPcs` (transparent; slab, keccak-gkr, agg, sheetpan) · ZK-Ligero (default hiding slab, E80) · coset ZK-BaseFold (stamps, cap-fold, umem) · `zk_pcs` + `zk_bitpcs` (hiding Keccak GKR, BitZ ZK) (fields-and-openings §1.14–1.19, §3.2) | fold (affine vs scalar), radius (Johnson vs unique decoding), symbol field (`GF(2^64)` vs `BinExt`), verifier cost (Ligero linear vs polylog), analysis: exact integers checked by kernel vs `f64` vs hard-coded constants with no code; Ligero credits grinding fully in the QROM (fields-and-openings §3.3) | **Converge the hiding openings, undecided which one.** The surveys establish that the default hiding opening (Ligero) is the least checked: no Lean, no accounting code, full grinding credit that puts Standard128 at about 256.5 RBR bits against the 264 the others are held to (fields-and-openings §3.2, §3.3). They do not establish the cost of moving the default to ZK-BaseFold. Decide by measuring prover time and proof size of the slab under ZK-BaseFold, and by whether `ZkBaseFold` can get a soundness theorem. Keep `BinPcs` (transparent role) separate on purpose. |
| 2 | on-chain vs off-chain BaseFold | `SolanaKeccakBaseFold` (unique decoding, 190 q, Keccak-256, `GF(2^192)`) vs `BinPcs` (wraps-recursion-chain §1.20, §3.1) | field, hash, radius, tier | **Keep parallel**: the chain's constraints (syscall hash, compute units) are the stated reason for its own constants (wraps-recursion-chain §1.20). Its E80 tier is the weak link of P1/P3 (consumers-and-paths §3.3). |
| 3 | ways to connect two tables | public wiring (`Wiring`, `WordWiring`, `WiringZk`), pointer link (± ZK), adjacent, aligned, channel (± ZK), public Shout (± ZK), self-Shout (± ZK), Twist, `dsig-agg` descriptor wiring, blinded-port hash anchor; sheetpan `bshout` (slab-and-coprocessors §3.1) | encoding of one-hotness; verifier cost; transparent vs hiding; Lean depth | **Retire public `ShoutCo`/`ShoutZkCo`** once `self_shout.rs` no longer borrows its helpers (it has no caller, slab-and-coprocessors §1.11; not on the protected list). **Retire `ChannelZkCo`**: test-only (slab-and-coprocessors §1.10). Others: see rows 4 and 5. |
| 4 | lookup protocols | pointer link (Hotwire; `sem_vm`; Lean protocol proof) · self-Shout (base-4, Hamming guard; `slab_circuit`; relation only) · public Shout (no caller) · sheetpan `bshout` · `Fp61` Shout (hypergraph) · descriptor LogUp pulls (slab-and-coprocessors §3.2; fp61-and-descriptors §1.18) | one-hot check; field | **Converge self-Shout onto the pointer link, undecided.** The pointer-link header says the arena is a one-part, one-column target, and only the pointer link has a protocol proof (slab-and-coprocessors §3.2). Not established: the cost of the pointer link for `slab_circuit`'s shared-address tables, or whether it covers `SLBC`'s `ShoutRead`. Keep the `Fp61` and binary versions parallel (different fields). |
| 5 | public linear wiring | slab `Wiring` + `KeccakSponge1BlockCo` + links vs `dsig-agg::wiring` (descriptor-derived, own Lean, KAT against Lean) (slab-and-coprocessors §3.5) | sum-check, Lean, callers; `dsig-agg` does not depend on `dsig-slab` | **Undecided.** Converging means moving `dsig-agg` onto the slab. Decide by whether the slab's sponge wiring can carry the Lean-derived descriptor equations and their KAT. |
| 6 | Keccak proofs | `KeccakCo` (slab GKR) · `prove_committed_with` (own `BinPcs`, `dsig-agg`) · hiding Keccak GKR (own layer protocol, `dsig-agg` only) · Keccak-p as `WPRG` AND rows (`sem_vm` ZK) · as `SLBC` rows (blinded port) · ML-DSA Keccak-f inside a descriptor (slab-and-coprocessors §3.4; lean-assumption-ledger App. A §B) | transparent GKR vs hiding GKR vs AND rows; no Lean for GKR soundness | **Undecided.** The hiding slab has no Keccak coprocessor, so hiding Keccak there costs AND rows (slab-and-coprocessors §3.4, §3.6). Decide by measuring a hiding GKR coprocessor on the slab against AND rows. The second spine inside `dsig-keccak-gkr` follows row 13. |
| 7 | cross-field Keccak seams | symphony-tick discharge (ring switch) · `dsig-ring-switch::seam` · `KeccakCo + Ext5Claim` (slab-and-coprocessors §1.24) | direction and ZK status | **Undecided**; tied to row 10. |
| 8 | machines | `sem_vm` (no caller) · W (tab step) · M1, M2 · M3 app-glue on VOLE · zkHOL, ZkLean (panzk-machines-and-apps §3.4) | regions, calls, memory, hiding support | **Retire M1** (superseded by M2 on the same program, except for its `Backend::Fp` demo) and **M2** once its three bundles move: both test-only, `sem_vm` designated successor (panzk-machines-and-apps §1.5, §1.6). **Retire M3 + `panzk-voleith`**: no production caller, VOLE removed from the passkey (panzk-machines-and-apps §1.10, §1.16). **Keep W** until `sem_vm`'s hiding mode supports the 12-11 features (panzk-machines-and-apps §3.2). zkHOL vs ZkLean undecided. |
| 9 | constraint and region formats | `Fp61` descriptor · `SLBC` · `WPRG` (two encodings, one magic) · gate text · XOR-AND text · R1CS tape · hypergraph bundles · `SVB5` · `SLIR` · Circle `QuadProgram` in Rust; Region IR with three back ends (59-bit weld, 64-bit descriptor, exact `SLBC`); two Lean compilers into `WordCircuit` (fp61-and-descriptors §1.7, §1.15, §3 O2; panzk-machines-and-apps §3.3, §3.5) | field, word width, who emits | **Converge the two `WPRG` encodings into one** (V2-9/V2-10): the round-trip theorem covers one (panzk-machines-and-apps §3.5). **Move Circle `QuadProgram` into Lean** (Law #1, fp61-and-descriptors §3 O9). The rest: undecided; one format per field family is what the surveys support. |
| 10 | cross-field bridges | ring switch over WHIR · BitZ plain · BitZ ZK (no caller) · parity bridge · ring switch to `GF(2^162)` · `labinius71` own `prove_ring_switch_with_leaves` (fields-and-openings §3.4; fp61-and-descriptors §3 O7) | direction, ZK, target field | **Undecided.** BitZ ZK holds the only composed HVZK Lean theorem and has no caller (fields-and-openings §3.9). Decide by whether any path needs hiding on the `Fp61`-on-slab segment (not established, fp61-and-descriptors §2.3). |
| 11 | `Fp61` provers | `dsig-piop` · hypergraph optic (production panzk, no protocol theorem) · dark-coord Spartan (fp61-and-descriptors §3 O1) | front end (descriptor vs hypergraph vs R1CS tape); each wires Libra and WHIR itself | **Converge the hypergraph prover onto descriptors or a `Claims`-style seam**, as the survey proposes, since `compileRegionW` exists for word regions (fp61-and-descriptors §3 O1, inferred there). Dark-coord: keep (collaborative proving is its reason). |
| 12 | lattice wraps | Akita `SPA1` · `SLB1` · `SLBZ`/`SLZ2` · `SLBA` · `fold_ring71` · PikkuFold (wraps-recursion-chain §3.6, §3.7) | Tier-0, bridge, hiding | **Retire `SLB1`**: `SLBZ` supersedes it (wraps-recursion-chain §3.6). **Retire Akita** once the sheetpan tip and `sem_vm` backend move to `SLBZ`: Akita leaks the Hamming weight and is not hiding. `fold_ring71`, PikkuFold: no caller and not on the protected list, but each is a construction of its own (lattice folding), so they stay unless ember says otherwise. |
| 13 | spines | slab spine · `dsig-keccak-gkr::prove_committed_with` (all of `dsig-agg`) · `dsig-twist::layout` (slab-and-coprocessors §1.3, §3.5) | one-coprocessor commit-and-open vs general | **Undecided.** Decide by moving `dsig-agg` aggregation onto the slab (same question as row 5). |
| 14 | security profiles | WHIR tiers (16-bit PoW) · `BinZkProfile` (20-bit) · `BinTarget` (`Classical128`, `Qrom128`) · Ring71 tier (Core-SVP) · Solana E80 only · Circle profiles · passkey profiles · qsag treasury parameter sets (fields-and-openings §3.4; wraps-recursion-chain §3.4, §1.27) | how each is computed: exact integers (BinPcs), `f64` (ZK openings), constants (Ligero, Solana), calculators (WHIR), lattice estimators | **Converge the computation, not the names**: one envelope with a named QROM hypothesis for every opening. The surveys show the gap (Ligero's full grinding credit, `BinPcs` with no FS binder); not established: whether one envelope fits all. Rename where one name means two levels. |
| 15 | Merkle and hash conventions | TurboSHAKE256 50 B / 32 B · Keccak-256 on chain · SHA-256 (court, PikkuFold) · BLAKE3 (`DRGPOOL2`) · Poseidon2 (two Rust copies) · cSHAKE256 (qsag) · `digest50` domain `0x1B` vs `0x1F` (wraps-recursion-chain §3.13; panzk-machines-and-apps §2) | domain, width | **Undecided**; each chain-facing choice is forced by Solana. Poseidon2's two copies: converge (no check ties them, fp61-and-descriptors §3 O10). |
| 16 | nullifier trees and pools | sorted-gap tree off chain (400-bit, TurboShake12, Lean-emitted) vs on-chain fraud-proof tree (256-bit, keccak256, Rust only) · pools `DRGPOOL4` (on chain) vs `DRGPOOL2` (node only) (wraps-recursion-chain §3.11; consumers-and-paths §3.2) | hash, key width, tree arity | **Converge the nullifier tree on one hash**: the consumers survey names it the prerequisite for any proof replacing spine faults (consumers-and-paths §2 "Where a ... proof could replace"). **Retire `DRGPOOL2`** or give it an on-chain circuit: the wire says no spend circuit exists. |
| 17 | masked sum-check | Libra (prime) vs char-2 mask; `LimbMaskBank` vs `MaskBank` (fields-and-openings §1.11–1.13) | characteristic | **Keep parallel**: Libra refuses characteristic 2 (fields-and-openings §1.11). |
| 18 | round-message formats | evaluations (`dsig-field`), coefficients `(c0,c2,c3)` (`bitz_gkr`), `(c0,c2)`/`(e0,e1)` (`BinPcs`) (fields-and-openings §1.10) | encoding | **Undecided**: not established that any of them causes a defect. |
| 19 | SHA-256 in circuit | `Fp61` descriptor (also on slab), XOR-AND, word rows (fp61-and-descriptors §1.22; panzk-machines-and-apps §3.8) | field, granularity | **Undecided**; passkey and XOR-AND circuits "not a fit" for `sem_vm` (panzk-machines-and-apps §3.10). |
| 20 | ChaCha20-Poly1305 | zkTLS Lean gadgets, `panzk-xorand` Rust-built, reference `aead.rs` (panzk-machines-and-apps §3.8) | Lean vs Rust-authored | **Retire the Rust-built XOR-AND circuit** with M3 (its only user is app-glue, row 8). |
| 21 | P-256 ECDSA | `Fp61` descriptor (tests only), Circle-P256 (production), VOLE binary half (removed) (fp61-and-descriptors §1.22, §3 O8) | field, Lean | **Undecided.** The descriptor has Lean `Sat` theorems and no caller; Circle-P256 is deployed with its circuit built in Rust. Decide by whether Circle-P256 gets a Lean-emitted circuit. |
| 22 | MAC challenge derivation | three copies (`circle-p256`, `realcrypto`, `panzk-passkey`) (fp61-and-descriptors §1.25) | none intended | **Converge to one**: no cross-test was found. |
| 23 | pre-decrypt Freivalds checks | client sketch, C127 ring-Freivalds, zero-custodian Q5 lift, Dragon's Breath spark (consumers-and-paths C1) | field and setting | **Keep parallel**: different schemes and fields; not established that sharing code is possible. |
| 24 | court theorems | `Spec/Dispute58` and `Dreggference/ColDispute` twins, different types and hypotheses (lean-assumption-ledger App. D §C.5) | `hNoFault` | **Converge on the game-based `court_no_framing_reduction`**; nothing ties the twins to it. |
| 25 | Lean compilers into `WordCircuit` | `SemReg.compile` vs `compileWordRegion` (panzk-machines-and-apps §3.3) | cost model; source language | **Undecided**: the `semWrap`/`decodeSemBook` plan does not exist yet. |
| 26 | "recursion" | sheetpan (real), qsag "recursive" (batching), `BinExtRecursion` (definitional) (wraps-recursion-chain §3.8; lean-assumption-ledger App. B E-5) | | **Rename** the qsag and `BinExtRecursion` uses; the survey shows they are not recursion. |

Twenty-six repeated ideas in all.

---

## 6. Seams

Places where two constructions must agree with nothing checking, or where the join is weaker than either side.

**Constants and encodings that agree by hand:**

1. `BinTarget` has opposite byte codes in `transcript_tag` (`Classical128 = 0`) and `settlement_wire` (`Qrom128 = 0`) (fields-and-openings §2).
2. `challenge_rounds_of` in Rust vs Lean `BinPcsShape.challengeRounds`: checked only through printed text; `ZkBaseFold` uses another constant with no Lean (fields-and-openings §3.6).
3. `TRACE_AUX_WORDS = 330` / `SLAB_TRACE_AUX_WORDS = 335`, shared by two trace layouts and the slab (fields-and-openings §3.6).
4. The GPU Ligero encoder must stay bit-identical to the CPU one; a differential test is the only check (fields-and-openings §3.6).
5. `ROW_VARS = 11` and the stacked boundary layout across keccak-gkr, `KeccakCo`, sponge, `dsig-agg` wiring, and a separate Lean number (slab-and-coprocessors §2).
6. `SLBC` v2 block expansion order vs the Rust loader: "by inspection" (slab-and-coprocessors §2).
7. `sem_vm`'s 15 SHA-256 pins, maintained by hand; the emitter has no `--check` (panzk-machines-and-apps §2).
8. `hcov` placement in `ExecLookup`, a Rust property argued in prose; a layout change reopens it (panzk-machines-and-apps §2).
9. `TAB_STEP_NVARS = 22`, app-glue wire offsets, `anon_pool.rs`'s bit-identity claim by comment (panzk-machines-and-apps §3.7).
10. `PQVERF02` layout and stage offsets, re-declared in `anon_pool.rs` with no dependency edge; qsag vault layout; pool VK digest (consumers-and-paths §2 "Seams", §3.7).
11. `SPINE_LANES = 64` mirrors `SEAL_LANE` by comment (wraps-recursion-chain §2).
12. Sheetpan `STEP_Q`/`STEP_POW_BITS` restated as numbers in Lean (wraps-recursion-chain §2).
13. `SecurityTier` byte: Ring71 `0 = Everyday80`, Solana `TIER_EVERYDAY80 = 1` (wraps-recursion-chain §2).
14. MAC challenge derivation in three copies; Poseidon2 constants in two; blinding shape `n + 2` vs `max(n+2, 5)` (fp61-and-descriptors §2.13).
15. Four zkTLS `WPRG`s, the on-chain `prefix_spine_d4.slbc`, and the zkHOL/ZkLean artifacts have no regenerate-and-compare path (panzk-machines-and-apps §3.6).
16. `lean-arklib` on Lean `v4.33.1` builds a dsig tree that moved to `v4.37.0-rc2`; no gate builds it (fp61-and-descriptors §3 O11; lean-assumption-ledger App. D E6).
17. An `SLBC` circuit valid off chain may be refused at `OP_FREEZE_VK` (narrower limits); the outbox VK size against `MAX_VK_BYTES` is unresolved (wraps-recursion-chain §2, §3.10).
18. The two sorted-gap trees and the two pools (section 5 row 16).

**Guarantees weaker at the join than on either side:**

19. A slab proof at `Classical128` with a BitZ coprocessor carries a `Qrom128` mask sub-opening; the Keccak-GKR ZK path is QROM-128 inside an E80 slab (fields-and-openings §3.7).
20. `dsig-twist` umem uses ZK-BaseFold while the slab table defaults to Ligero: two hiding openings, two analyses, one proof (fields-and-openings §3.7).
21. The Akita wrap is E80 lattice on a `Classical128` binary front; docs say 128 (wraps-recursion-chain §3.4).
22. `ZKU2`'s Ring71 tail is below the QROM target, rejected by default verifiers (fp61-and-descriptors §3 O4).
23. The `Fp61` PIOP on the slab uses the plain PIOP and a non-HVZK BitZ bridge (fp61-and-descriptors §2.3).
24. Every coprocessor's Schwartz–Zippel error is stated in its own header with its own convention; no file sums them with the opening's (slab-and-coprocessors §3.8).
25. The spine does not bind coprocessor configuration; each coprocessor must absorb its own (checked only for `slab_circuit`) (slab-and-coprocessors §3.7).
26. Tiling and every 12-11 `sem_vm` feature stop at the hiding mode (slab-and-coprocessors §3.6; panzk-machines-and-apps §3.2).
27. The passkey's interface between halves is composed in Lean for a different binary half (panzk-machines-and-apps §2).
28. The slab's off-chain consumers (onion stamps, cap-fold) pin `CosetBaseFold`, which did not move with the transparent opening: two proximity analyses now sit under one name, "the slab's opening" (consumers-and-paths §3.9).
29. The guardrail broker recomputes the commitment from the body, so the proof's hiding buys nothing there (consumers-and-paths C16, inferred).
30. "One opening per commitment" is assumed by WHIR hiding, `zk_pcs`, and veiled regions, and is load-bearing for `CarriedCommitment` (fp61-and-descriptors §3 O12; fields-and-openings §1.15).
31. Optimistic spine tips: the step proof is 22 word variables against an on-chain limit of 13 (consumers-and-paths §2 "Where a ... proof could replace").

---

## 7. Where the surveys disagree

**Between surveys, settled by opening a source file:**

1. **Ring71's prime and Akita's challenge field.** wraps-recursion-chain §1.1 writes `p61 = 2^61 - 1` and
   §1.2 writes "`Ext5 = GF(2^320)`". The other surveys define `Fp61 = 2^61 - 2^54 + 1` and `Ext5` as its
   degree-5 extension (fields-and-openings §1.1; fp61-and-descriptors §0). I opened
   `dsig-v2/crates/dsig-lattice-pcs/src/ring71.rs`: it imports `dsig_field::fp::{Fp, P}`, which is
   `(1 << 61) - (1 << 54) + 1` (`dsig-field/src/fp.rs:14`), and its header says `p61 - 1 = 2^54 127`. The
   opening sum-check `sumcheck.rs` imports `dsig_field::ext5::Ext5`. **Ring71 is over `Fp61`, and Akita's
   `Ext5` is the prime extension.** A code comment at `ring71.rs:1365` writes `p = 2^61 - 1`; it is wrong in
   the source, not only in the survey. The Mersenne `M61` exists separately in `dsig-vulkan` GEMM and hfhss
   (fp61-and-descriptors §1.1).
2. **The passkey's binary half.** fp61-and-descriptors §1.22 and its application table say VOLE-in-the-head.
   panzk-machines-and-apps §1.19 and consumers-and-paths C12 say `XorAndZkCo` on the ZK slab with ZK-Ligero.
   `panzk/crates/panzk-passkey/Cargo.toml` lists `dsig-slab`, `panzk-xorand`, `dsig-circle-p256` and no
   `panzk-voleith`. **The panzk and consumers surveys are right**; the fp61 survey cited
   `p256_link.rs:4-8`, a stale doc.
3. **`BinPcsPlan.Row` field count at HEAD.** fields-and-openings §3.1 says 8 fields; lean-assumption-ledger
   §5 O1 says 7. `git show HEAD:` of the file shows 7 (`bitVars`, `target`, `logInvRate`, `folds`,
   `finalVars`, `powBits`, `queries`). **The ledger is right** for that commit. At `f2033804` `Row` has ten
   fields: the affine fold added `agreement`, `mcaM` and `mcaD`.
4. **WHIR Everyday80 round-by-round bound.** fields-and-openings §1.28 cites Lean `2^-169`;
   fp61-and-descriptors §1.5 cites Rust `2^-168`. `params.rs` sets the minimum at 168 bits and documents
   the threshold as `rbr >= 168.35` bits; `SecurityTier.lean` states `2^-169` in its header and
   `minRbrBits := 168`. **Both describe one threshold of 168.35 bits, rounded in opposite directions.**

**Between surveys, settled by the better-read survey:**

5. **The hiding slab's opening soundness.** slab-and-coprocessors §1.4 cites `zkBitPcs_opening_sound` as
   the soundness of the hiding slab's opening (read by name). fields-and-openings §1.16, §1.18, §1.19 read
   `dsig-slab/src/zk.rs` and find the hiding slab opens with ZK-Ligero (default) or coset ZK-BaseFold, and
   imports only `LANE_VARS` from `zk_bitpcs`. **Neither of the slab's hiding openings has a soundness
   theorem** (fields-and-openings §3.8).
6. **Is `sem_vm`'s pointer link in production?** slab-and-coprocessors §1.6 says "production in `sem_vm`";
   panzk-machines-and-apps §1.1 finds `sem_vm` has no production caller. Both read their facts; the grid
   uses T.
7. **ML-DSA's Keccak discharge.** fp61-and-descriptors §1.11 left open which statement holds; the ledger
   shows `KeccakPermutationRelation` is derived from `Sat` of the pinned K descriptor (lean-assumption-ledger
   App. A §B). The README's "discharge remains open" is stale.

**Surveys against older documents** (the surveys establish each):

8. `notes/theorem-chain.md` (2026-11-29) is stale in both directions. Since closed: binary opening soundness
   as a model, ML-DSA Keccak, `RowSat` hoisted, 242 `sat` KAT lines, Lemma 4.4 and `hring`, qsag
   `SeededScheduleCert`, the HOL4 port equation. New and not in it: `SlabPiopCompilation`, CWYZ26, the vacuous
   `Collision ∨` family, the HEAD spec-lock failure (lean-assumption-ledger §5 O8).
9. `GROUNDING.md` L2 says PIOP soundness is kernel-checked; `sha256_circuit.rs:13-16` says it is not
   mechanised. Both are true of different links (lean-assumption-ledger §5 O4).
10. The atlas: p04 composes the ideal world with the slab while the chain runs the Solana verifier; p02's
    `bond ≥ valueAtRisk` is not enforced on the inference path; p03's `mpcThreshold` custody is one Ed25519
    key (consumers-and-paths §3.1, §3.4, §3.6).
11. `panzk/docs/ZKVM_INVENTORY.md`: V2-1 resolved but still listed; V2-8 to V2-12 still open
    (panzk-machines-and-apps §3.11; lean-assumption-ledger App. B E-9).
12. READMEs and crate docs: `README.md` names deleted `dsig-spine` and condenser files; `GROUNDING.md`
    lists `OPEN_MOVES` the gate no longer has; `dsig-catena/src/lib.rs` describes a deleted `lower.rs`
    (fp61-and-descriptors §3 O5). `pcs.rs:4-7` says hiding tables use WHIR; `dsig-ring-switch/src/lib.rs`
    says no ZK bridge exists; `dsig-slab/src/lib.rs` says the spine Lean does not model `BinPcs`
    (fields-and-openings §3.5). `dsig-lattice-pcs`, `wrap.rs` and `notes/compress.md` say 128-bit where
    the code uses the 86-bit-quantum tier (wraps-recursion-chain §3.4). `pouw_receipt.rs` and the Dragon's
    Breath README describe on-chain consumers that do not exist (consumers-and-paths §3.5).
13. Lean doc drift: `PointerLinkSound.lean` describes a coin-order defect the Rust has fixed
    (slab-and-coprocessors §1.6); "seven books" vs 13 (panzk-machines-and-apps §1.1); `SortedGapNftSlabEmit`
    names the wrong crate (wraps-recursion-chain §3.11); `Spec/Top.lean` and others name `v4.36.0`
    (lean-assumption-ledger App. D E10).

**Not resolved:**

14. Whether the pinned outbox VK fits `MAX_VK_BYTES`: the comment says 1,487,244 bytes against a 1 MiB cap,
    and a test freezes it; the test was not run (wraps-recursion-chain §3.10).
15. The security level of an E80 passkey proof. consumers-and-paths P2 quotes `zk_passkey.rs` (≥ 80 q at
    `2^40`); its binary half is ZK-Ligero, whose E80 header claims ≥ 91 q with full grinding credit
    (fields-and-openings §1.19, §3.3). With grinding halved, the binary half's figure is not established.

---

## 8. How it could be organised

Three candidate principles, presented evenly. None is recommended.

### A. By proof system: seven self-contained stacks

Each family (B, F, L, C, S, Q, V) owns its field, hash, opening, formats and accounting, and every
bridge is an explicit, named seam crate with its own Lean statement.

- **Keeps**: every family as it is; the on-chain verifier's independence; Circle-P256 and qsag untouched.
- **Merges**: duplicates inside a family: the binary hiding openings (row 1), the lookups (row 4), the
  `Fp61` provers (row 11), the lattice wraps (row 12), the spines (row 13).
- **Retires**: within-family dead ends: public Shout, `ChannelZkCo`, M1, M2, M3 + VOLE, `SLB1`, Akita.
- **Costs**: one seam theorem per bridge (seven bridges in section 1); the `dsig-slab` dependency on the
  crate named for the crossing would move (fp61-and-descriptors §3 O7).
- **Puts at risk**: the cross-family repeats (Keccak five ways, SHA-256 three ways, ChaCha three ways)
  stay, since each family keeps its own; the on-chain and off-chain trees stay different.

### B. By layer, one construction per layer

One field pair per characteristic, one hash convention, one opening per role (transparent, hiding,
on-chain), one claim batch, one lookup, one way to connect tables per kind of fact, one circuit format per
field, one machine.

- **Keeps**: `BinPcs`, one hiding opening, the claim batch, the pointer link, `SLBC`, `sem_vm`, the descriptor
  PIOP, `SLBZ`.
- **Merges**: `dsig-agg`'s second spine and sponge wiring into the slab (rows 5, 13); Keccak into one
  coprocessor per mode (row 6); `WPRG`'s two encodings (row 9); W into `sem_vm`; the hypergraph prover onto
  descriptors (row 11); the nullifier trees on one hash (row 16).
- **Retires**: every losing twin in section 5.
- **Costs**: `sem_vm` must first carry the hiding features and the step relations (panzk-machines-and-apps
  §3.10); every consumer of a retired format must move; the on-chain verifier cannot share field or hash
  with the slab (wraps-recursion-chain §3.1), so "one opening" breaks at the chain anyway.
- **Puts at risk**: production paths during migration (tab step, conservation kernel, passkey); research
  constructions that the workshop keeps on purpose.

### C. By security tier and path

Organise around the paths of section 3: a money path (on chain), an off-chain verified path, and a research
tier. Each path fixes one profile, one opening and one chain of Lean statements from the claim to the bytes.

- **Keeps**: whatever each production path uses now; the Solana verifier as the money-path proof system.
- **Merges**: the profile names and their computation (row 14); the pool trees and nullifier trees (row 16)
  so the money path has one; the Lean chain for each path into one composed statement (section 4.2).
- **Retires**: from the production tiers, anything with no caller; it moves to the research tier rather than
  being deleted.
- **Costs**: the money path would need a tier above E80 on chain (consumers-and-paths §3.3), which is a new
  parameter set in `dsig-solana-wire`; each path needs its missing composition theorems (claims → batch →
  opening; `piop_sound` → descriptor theorems; verifier → link facts).
- **Puts at risk**: duplication across paths stays (the chain and off-chain circuits remain two proof systems,
  consumers-and-paths §2 "Seams"); the research tier can drift further from the production code.

---

## 9. What the surveys did not reach

- **Opening and fields**: `dsig-whir` and `dsig-keccak-gkr` internals; the bodies of `zk_basefold.rs`,
  `zk_ligero.rs`, `bitz_gkr.rs`, `sparse_gkr.rs`, `ext.rs`, `tower.rs`, `clmul.rs`; the Lean proofs themselves
  (statements only); the Lean models of `Fp61`/`Ext5`; `HalfDimRingSwitch`, `PadsInterpolation`,
  `BitzMaskedRound` (fields-and-openings header).
- **Slab**: bodies of `word_ops.rs`, `binext_mul.rs`, `intmul.rs`, `channel.rs`, `shout.rs`, `self_shout.rs`,
  `wiring.rs`, `dsig-twist` protocol/zk/umem, keccak-gkr layer/zk, `dsig-agg` wiring/quasi/guardrail/threshold;
  27 `Twist*.lean` beyond docs; whether each coprocessor absorbs its public configuration
  (slab-and-coprocessors header, §3.7).
- **`Fp61` family**: `lean/Dsig/Emit/**` statements; `Hypergraph`, `DarkCoord`, `ZkStripe` Lean; prover bodies
  (`zk.rs`, `unified.rs`, `pair.rs`, weld, dark FBA, `gr128_flow_fba`, ECDSA); `notes/law1-inventory.md`;
  whether `panzk-zkvm` needs hiding on its `Fp61` SHA-256 segment (fp61-and-descriptors "Not reached").
- **Wraps and chain**: bodies of `labinius71.rs`, `outer_lab.rs`, `lnp_lite.rs`, `pikkufold.rs`, the sheetpan
  in-circuit verifier, the Solana cursor verifier; qsag `zk_hem/v2/*` and its Lean; `Ring71Crt*`
  (wraps-recursion-chain header).
- **panzk**: `HolMeta` (63 files), `OpenTheory`, `Tactics`; proof bodies of Compile, Pancake, Bushel, ZkHol,
  ZkLean; `bushel_host.rs`, `layerless_spine.rs`, `co_receipt.rs` beyond spot checks; security accounting of
  `sem_vm`'s profiles (panzk-machines-and-apps §4).
- **Consumers**: qsag beyond core, cred and solana-sbf; `qsag/aeneas`; `share-fountain`, `dark-ram`,
  `dark-pcg-custody`, bonsai crates; `dark-3pc-core`, `dark-nonlin` internals; dragons-breath and aikwua Lean;
  `veil/CommonsMind/SpineRespondOrSlash.lean`; the C++ worker (consumers-and-paths header).
- **Lean ledger**: qsag Custody, Machine, Oracle, Credentials, Threshold internals; hfhss older islands and
  bodies of StreamReinsPire, Dec5Cryptanalysis, ConsensusTicketSound, C127; panzk Bushel internals; nothing was
  built, so every "would not elaborate" is inferred (lean-assumption-ledger header, App. C, App. D).
- **Not asked of any survey**: Circle-P256's Merkle hash; VOLE-in-the-head's Fiat–Shamir hash; qsag's
  constraint format; ZKBoo / MPC-in-the-head in `blind_vc`; `dsig-vulkan` beyond headers; measured prover costs
  for any construction (needed to decide rows 1, 4, 6 of section 5).
