# `dsig-v2` Grounding & Architectural Specification

This document records the primary mathematical and systems inventory unified in `dsig-v2`, the concrete flaws retired from earlier prototypes, and the non-negotiable soundness invariants enforced across `lean/` and `crates/`.

---

## 1. Primary-Source Lineage & Upgrades

| Domain | Prior Prototype Pattern | Concrete Flaw / Ceiling Retired | `dsig-v2` Construction |
|---|---|---|---|
| **Kripke, Modal Fixpoints & ATL** | Dense $O(|W|^2)$ Boolean relation matrices; `Classical.choose` witness helpers; $N^{\text{depth}}$ nested parity ranks. | Exponential/quadratic unrolling; omitted-world and duplicate-neighbor-pull soundness bugs when `out_deg` is unbound. | **`Dsig.Kripke`**: Sparse indexed-adjacency frames anchored to caller-supplied wide commitments; strict target-order $\Box_a \varphi$ non-omission; `Before` rank descent ($\mu$), post-fixpoint closure ($\nu$), single-word Jurdziński `ParityProgress` (`O(|V| ⌈d/2⌉)`), and 2-player `AtlAndTropical`. |
| **Automata, Parsers & Datalog** | Unit-capacity `Shape A` `exactPublicRows` (`1 + k·n` instance blowup, failing on repeated transitions); unproved `TreeAut` `annotate_complete`; positional Datalog strata; canonical JSON string-escaping bloat. | `Shape A` caps trace length and leaks transition counts; sibling VPA subtrees `[a][b]` allow frame swaps without call epochs; JSON aliases numbers and bloats descriptors `3.4×–5.2×`. | **`Dsig.Automata` + `Dsig.Datalog` + `Dsig.Emit.Dcbor`**: `Shape B` multiplicity `LogUp`; Blum `call_epoch`-tagged `DetVpa`; `dCBOR` (`RFC 8949 §4.2`) codec with kernel-proved `decode_encode` & canonical uniqueness; `DcborTreeAut` (`annotate_complete`); checked SCC stratification. |
| **Open Composition & Hypergraph Adjoints** | Bespoke per-pair `*Weld.lean` glue; full-wire witness commitment on layered/recurrent graphs; toy expression ASTs. | Ad-hoc welds miss cross-port collisions or wrap mod $p_{61}$; committing internal linear wires wastes `10×–16×` memory. | **`Dsig.Category` + `dsig-hypergraph`**: Kirchhoff fractional-bus open cospans (`SafeResourceGrade` `< p61`), flat CSR open hypergraphs, functorial `Optic` reverse-adjoint sumchecks, and `Shout` one-hot lookups. |
| **QROM Commitments & Keccak GKR** | `[BCIKS20]` $O(m^7 n^2)$ bound forcing all WHIR rounds into `<1` bit/query unique decoding (`1.58 MiB`); simulating bitwise Keccak over odd prime fields (`225 perms/s`); unmasked PIOP sumchecks; `1600`-bit MPC state opening leaking `SK.seed`. | Overcounted Steiner Merkle siblings; `5:1` `Ext5`-vs-`Fp` leaf asymmetry ignored; full-state Keccak MPC opening allows inverse-permutation key recovery. | **`dsig-whir` + `dsig-binfield` + `dsig-piop` + `dsig-agg`**: `[DKT26]` Thm 5.12 linear-$n$ Johnson + non-uniform folds (`~281–310 KiB` at $n=20$); `Libra` sumcheck HVZK; `CLMUL` Wiedemann `GF(2^256)`/`GF(2^320)` binary tower + 1-bit-per-bit `BinPcs`; `open_prefix` capacity-hiding threshold `leanSPHINCS`. |
| **Dark Coordination & Dispatch** | Gate-level Boolean `ZKBoo` MPC transcripts (`0.713 GB` at $N=64$); grid-enumerated `lexMin`; unanchored `GuardedHole` `Nat` tags; nonconvex dark dual claims. | `0.713 GB` proofs fail L1/L2 block budgets; nonconvex unit commitment has a nonzero Lagrangian duality gap (`#tooth`). | **`Dsig.DarkCoord` + `dsig-dark-coord`**: `< 500 KiB` WHIR-backed 64-tick KKT + monotone-crossing clearing proof, `ScoreV2-Q` wash invariance, sequential rational-face `lexMin`, wide-anchor `GuardedHole` ports, and convex dual-decomposition dispatch. |

---

## 2. Four-Rung Assurance & Reality-Contact Laws

1. **Law `L0` (Caller-Supplied Wide Anchors — Wound #22)**: Every top-level verifier takes caller-supplied `expected_vk` and full-width `TurboSHAKE256` commitments—never reading verification keys from the proof envelope or projecting roots to a single limb.
2. **Law `#1` (Zero Hand-Authored Rust Constraints)**: Polynomial gates, `LogUp` pulls, `LinMem` buses, and `Before` bounds are loaded exclusively from pinned `.dsig.cbor` descriptors emitted by `lake exe dsig-emit` and guarded by `law1_ast_gate`.
3. **Constructive Straight-Line QROM Accounting (`Dsig.Crypto.StraightLineExtractor`)**: Algebraic PIOP soundness is proved over ideal functional oracles (`RatProb` root bounds) and lifted via deterministic `QueryLog` straight-line extraction (`[CDHZ25]` + Carolan–Majenz `[CM26]` compressed-permutation sponge bound), with zero `P ∨ CommitCollision` pigeonhole disjuncts.
4. **Rung-2 `#tooth` Anti-Vacuity**: Every headline soundness theorem and Rust verifier check is paired with an executed mutant/cheater witness proved rejected by the checker.
