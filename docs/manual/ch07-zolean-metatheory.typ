#import "_style.typ": *
#import "_diagrams.typ": *

= Proof-Carrying Metatheory: `.zolean`, SWAR Custom Inductives, and Reflective Tactics

A proof-carrying upgrade floor (`MetaBushel.upgradeVk`), a permissionless `MeasureRatchet`, or a contract-side `Powercall` theorem check requires verifying an arbitrary Lean 4 proposition inside a succinct zero-knowledge proof—without shipping the Lean compiler inside every verifier and without revealing proprietary proof terms. *`.zolean`* compiles Lean 4's Calculus of Inductive Constructions (CIC) kernel directly into a single-source `SVB6` `.sembook` executed on `sem_vm` under hiding `ZKU1` openings.

== Holographic `EnvRoot`, the 24-Region CIC Kernel, and the HOL Bridge

Passing an entire ambient mathematical library linearly through public inputs scales as $O(|"env"| dot 2^|"lparams"|)$, drowning small proofs in environment setup costs. `.zolean` replaces linear environment ingestion with a single `48 B` holographic `TurboShake12` commitment `EnvRoot` over a Merkle-consed declaration and expression DAG (`domEnvRoot = "ZLENVRT1"`, `domEnvLeaf = "ZLENVLF1"`, `domExprNode = "ZLEXPND1"`, `domLvlNode = "ZLLVLND1"`). Uncited library declarations cost zero circuit rows, and uninspected subterms travel as $O(1)$ lazy `OpaqueSubterm` handles that short-circuit reflexivity and congruence steps.

Three structural invariants protect the kernel by construction:
1. *Standard axiom whitelist (`StdAxiomKind`):* An explicit three-constructor enumeration admits strictly `propext`, `Classical.choice`, and `Quot.sound` with their closed canonical kernel types (`stdAxiomSpec_closed`). Every whitelisted axiom has `piArity >= 2`, whereas `sorryAx : ∀ α : Sort u, α` has `piArity = 1`, proving unconditionally that `sorryAx` can never enter `EnvRoot` (`tooth_sorryAx_refused`).
2. *Strict rank well-foundedness:* Every certified `Level`, `Expr`, `Fact`, `HolNode`, `HolMemo`, and `HolStep` enforces `child_rank < my_rank` and `premise_rank < my_rank`, rendering cyclic or self-referential derivations (`A :- B, B :- A`) provably unsatisfiable (`tooth_cyclic_derivation_unsat`, `tooth_self_loop_unsat`).
3. *Closed constructor normal-form reflection (`isCtorNF`):* Reflected runtime `CodeTerm`s are authenticated strictly as closed applications of `ConstKind.ctor` entries in `EnvRoot`, rejecting unreduced $beta$/$delta$-redexes and defined constants with zero `native_decide` trust extension.

To avoid padding wide inference rules across narrow structural checks, `zklean_semvm.sembook` factors the CIC typechecker into 24 narrow ragged regions: `R_0..R_16` implement the core CIC kernel (including `R_8` `CiteEnvCanon`, with structural equality `R_eq_struct` taking just `27` words per fact versus `284` in earlier flat slabs—a `10.5x` width cut), while `R_17..R_23` check user-submitted universe-polymorphic custom inductives. Complementarily, the 12-region universal rule-hiding `zkhol_semvm.sembook` replaces `7.97 MB` unrolled HOL proofs and exports certified propositions across `48 B` `DRGLINK/BUS/v1` (`ZOLEAN_PROP_BUS_SCHEMA = "PROPV1"`) into `zkLean` via `ModusPonens`.

== Zero-Rehash 128-Bit SWAR Custom Inductives (`R_17..R_23`)

Checking user-declared universe-polymorphic inductives inside a zkVM normally explodes circuit width because `Level.leq u v` must hold across all $2^k$ zero-assignments of `imax` expressions. `InductiveKernelCheck` eliminates loops and branching completely via a two-word 128-bit SWAR normal-form algebra (`Swar128 = (nfLo, nfHi) : BitVec 64 × BitVec 64`) packing `20 × 6`-bit lanes (`10` lanes + `4` zero pad bits per 64-bit word), covering all $2^3 = 8$ `imax` zero-sets for up to 3 universe parameters.

Let `evenMask60 = 0x003F_03F0_3F03_F03F` isolate the five even 6-bit lanes `{0, 2, 4, 6, 8}`, and let `borrowGuard60 = 0x0040_0400_4004_0040` set the single guard bit immediately above each even lane (the LSB of odd slots `{1, 3, 5, 7, 9}`, @fig-swar64-layout). Five-lane unsigned comparison executes in one straight-line subtraction with zero inter-lane borrow:
$ "swarEvenLeq"(a_E, b_E) := (((b_E | "borrowGuard60") - a_E) \& "borrowGuard60") == "borrowGuard60". $
Each even lane computes $(64 + b_i) - a_i in [1, 127]$: bit 6 remains `1` if and only if $a_i <= b_i$. Applying `swarEvenLeq` to the even and odd halves of both 64-bit words decides full polymorphic `Level.leq u v` (`swar128Leq`) with zero loops and zero branches (`level_leq_iff_swar128Leq`). Exact zero (`Level.isZero`) takes 2 operations (`(nfLo | nfHi) == 0`), and `Level.isNeverZero` takes 1 operation (`(nfLo & 0x3F) != 0`).

#figure(
  kind: image,
  stack(dir: ttb, spacing: 6pt,
    bitfield-ruler((
      (6, [`L0`], [`ev`], rgb("#eaf0f6")),
      (6, [`G1`], [`b6`], rgb("#fdf8f2")),
      (6, [`L2`], [`ev`], rgb("#eaf0f6")),
      (6, [`G3`], [`b18`], rgb("#fdf8f2")),
      (6, [`L4`], [`ev`], rgb("#eaf0f6")),
      (6, [`G5`], [`b30`], rgb("#fdf8f2")),
      (6, [`L6`], [`ev`], rgb("#eaf0f6")),
      (6, [`G7`], [`b42`], rgb("#fdf8f2")),
      (6, [`L8`], [`ev`], rgb("#eaf0f6")),
      (6, [`G9`], [`b54`], rgb("#fdf8f2")),
      (4, [`0`], [], luma(238)),
    ), unit-name: "b", total-width-cm: 15.8),
    align(center, text(size: 7.7pt, fill: luma(60))[
      Half-word `nfLo` (or `nfHi`) masked for `swarEvenLeq`: `5 × 6`-bit even lanes (`evenMask60`) interleaved with `5` borrow-guard odd slots (`borrowGuard60` bits `6, 18, 30, 42, 54`) + `4` zero pad bits (`64 b` total; `20 × 6`-bit lanes across `Swar128`).
    ]),
  ),
  caption: [Bit layout of a 64-bit `Swar128` half-word during `swarEvenLeq`. Separating active 6-bit lanes with 1-bit borrow guards in the adjacent odd slots allows five unsigned `<=` comparisons in a single 64-bit subtraction with zero inter-lane carry.],
) <fig-swar64-layout>

The seven custom-inductive extension regions (`R_17: ind_swar_lvl`, `R_18: ind_expr_pos`, `R_19: ind_check_ctor`, `R_20: ind_check_minor_rhs`, `R_21: ind_check_rec_inst`, `R_22: ind_merkle_fold`, `R_23: custom_ind_root`) use zero multipliers and zero hash sponges across the AST/level checks (`R_17..R_20`), reusing already-authenticated `exprCertArr` and `lvlCertArr` DAG pointers:
- *Constant-ID namespace isolation:* Custom inductive blocks receive constant IDs `>= customIndConstIdBase = 2^48`, preventing shadowing of base `EnvRoot` axioms or types in $O(1)$ while allowing later custom blocks to reference earlier verified custom blocks `< indId`.
- *Linear strict positivity (`checkStrictPosFuel`):* Verifies every recursive occurrence of $I$ in constructor fields lies strictly to the right of arrows ($Pi y s, I "params" "idx"$), rejecting negative occurrences (`(Bad -> False) -> Bad`), alias wrappers (`Hide Bad`), and `OpaqueSubterm` smuggling.
- *Universe bounds and `Prop` large-elimination guard:* Enforces `swar128Leq u_j u_res` on every constructor field when `not swar128IsZero u_res`, and mirrors Lean 4's `smallOnlyOf` rule identically so `Prop` inductives admit large elimination if and only if they have `0` constructors or `1` constructor whose every field lies in `Prop` or appears as a result index.
- *Canonical recursor & $iota$-reduction synthesis:* Synthesizes canonical recursor types `(params, motive, minors, indices, major)` and proves the emitted `RecRule` $iota$-reduction equations inside `DefEq` (`recursorSynth_iota_sound`).

#spec-card(
  "Zero-Rehash Custom Inductives (zklean_semvm.sembook R_17..R_23)",
  tag: "Swar128 / customIndConstIdBase = 2^48",
  purpose: [Certify user-declared universe-polymorphic inductive types, constructors, and recursor $iota$-rules in zero knowledge with zero AST re-hashing and zero multipliers.],
  inputs: [Already-authenticated `exprCertArr`/`lvlCertArr` DAG pointers, custom block ID `>= 2^48`, `Swar128` universe normal forms, constructor list, and recursor rules.],
  outputs: [Updated custom inductive Merkle root (`R_23`) extending `EnvRoot` with sound, strictly positive inductive and recursor declarations.],
  law: [(1) `level_leq_iff_swar128Leq`; (2) `inductiveCheck_strict_positivity_sound`; (3) `inductiveCheck_prop_large_elim_guard_sound`; (4) `recursorSynth_iota_sound`.],
  refusals: [Negative recursion (`(Bad -> False) -> Bad`), alias/`OpaqueSubterm` smuggling, `Type 1` fields inside `Type 0` inductives (`tooth_universe_bump_smuggling_rejected`), large elimination on multi-constructor `Prop` inductives (`tooth_prop_two_ctor_large_elim_rejected`, `tooth_r21_smallOnly_nonzero_motive_traps`).],
  proof: [PanZk/ZkLean/InductiveKernelCheck.lean · PanZk/ZkLean/ZkLeanInductiveSound.lean],
)

== `ProofCompiler`, Untrusted `.export` Loading, and Four Reflective Tactics

Offline, `zolean_export.rs` parses standard `lean4export` text files (`#NS`, `#NI`, `#U*`, `#E*`, `#RR`, `#AX`, `#DEF`, `#THM`, `#IND`, `#CTOR`, `#REC`) through a search-free DAG-memoized derivation compiler (`ZoleanDerivationCompiler`). The parser and witness optimizer are completely *untrusted*—soundness rests solely on the verified `zklean_semvm.sembook` binary authenticated by its `48 B` digest pin (`SemVmBookPins.lean`).

`ProofCompiler` compresses `.zolean` witnesses along two orthogonal halves:
- *Half B (universal `book_digest` preserved):* Four semantics-preserving passes leave `zklean_semvm.sembook`, `EnvRoot`, and `goal_expr_hash` untouched: (1) bottom-up structural hash-consing; (2) `CertCut` computational reflection collapsing `Nat.add`/`Nat.mul` chains to single-row `R_14` steps and replacing closed sub-proofs via `CiteEnv` or `BusImportHyp`; (3) elimination of reflexive `TyConv`/`Symm`/`Trans`/`CongApp` scaffolding; and (4) `Prop`-irrelevant minimum-cost sub-DAG quotienting (`quotientPropDag`) plus backward reachability pruning.
- *Half A (`OneTimeFutamuraBridge`):* Specializes frequent public policies (such as the `44`-row, `0`-`IntMul` `futamura_upgrade_policy.sembook`) into a compact `SemVmBook` linked once to a hiding `.zolean` meta-implication `FastCheckOk -> Goal` across `DRGLINK/BUS/v1`.

=== Four Pre-Verified Reflective Tactic Engines (`reflective_tactics.sembook`)

Replaying SAT, integer linear arithmetic, polynomial ideal, or congruence-closure derivations as explicit CIC proof terms inflates witness size by orders of magnitude. Instead, the 15-region `reflective_tactics.sembook` verifies compact domain-specific certificates natively inside `sem_vm` and exports the resulting theorem across `R_11: bus_export` (`PROPV1`) into `zklean_semvm.sembook` (@fig-zolean-tactic-arch):

1. *`R_lrat_rup` (`R_1..R_4`):* Zero-hash, zero-mutable-RAM generation-stamped LRAT RUP SAT refutation checker (`lratRupBook_sound`, `lratRupBook_u64_roundtrip_forall_sound`).
2. *`R_farkas_lia` (`R_5..R_6`):* Integer Linear Arithmetic Farkas refutation checker using 31-bit signed `SignedCoeff` magnitudes (`farkasLiaBook_sound`).
3. *`R_pac_grobner` (`R_7..R_9, R_13..R_14`):* Characteristic-safe $ZZ[x_0..x_3]$ polynomial ideal membership supporting both exact sparse-merge mode (`subMode = 0`, `pacMergeBook_sound`) and 4-prime 61-bit CRT Horner mode (`subMode = 1`, `pacCrt4Book_sound`, over $2^(61)-1$, $2^(61)-31$, $2^(61)-45$, $2^(61)-229$).
4. *`R_cc_node` (`R_10`):* Zero-hash ranked Union-Find congruence closure (`ccBook_sound`, `ccBook_defEq_sound`).

#figure(
  diagram(
    spacing: (18pt, 16pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((0, 0), fill: rgb("#f1f5f9"), inset: 5.5pt, corner-radius: 4pt, width: 116pt)[
      #set par(justify: false, leading: 0.42em)
      *Untrusted `.export`*\
      #text(size: 7.1pt)[`#AX #DEF #THM`\ `#IND #CTOR #REC`\ + `ProofCompiler`]
    ],
    node((0, 1), fill: rgb("#fdf8f2"), inset: 5.5pt, corner-radius: 4pt, width: 116pt)[
      #set par(justify: false, leading: 0.42em)
      *Reflective Tactics*\
      #text(size: 7.1pt)[`R_lrat_rup` · `R_farkas_lia`\ `R_pac_grobner` · `R_cc_node`\ (`reflective_tactics`)]
    ],
    node((1, 1), fill: rgb("#fbf5ec"), inset: 5.5pt, corner-radius: 4pt, width: 92pt)[
      #set par(justify: false, leading: 0.42em)
      *`DRGLINK/BUS/v1`*\
      #text(size: 7.0pt)[`48 B` `PROPV1`\ `R_11: bus_export`]
    ],
    node((2, 0), fill: rgb("#eef4fa"), inset: 6pt, corner-radius: 4pt, width: 136pt)[
      #set par(justify: false, leading: 0.42em)
      *`zklean_semvm.sembook`*\
      #text(size: 7.1pt)[
        • `R_0..R_16`: CIC + `EnvRoot`\
        • `R_17..R_23`: `Swar128` Inductives\
        • `BusImportHyp` / `ModusPonens`
      ]
    ],
    node((2, 1), fill: rgb("#f3f7ee"), inset: 5.5pt, corner-radius: 4pt, width: 136pt)[
      #set par(justify: false, leading: 0.42em)
      *Hiding `ZKU1` Receipt*\
      #text(size: 7.1pt)[Certifies `Goal` under `EnvRoot`\ (`0` leaked proof terms)]
    ],
    edge((0, 0), (2, 0), "->", label: text(size: 7.0pt)[ranked DAG witness]),
    edge((0, 1), (1, 1), "->"),
    edge((1, 1), (2, 0), "->", stroke: 0.85pt + rgb("#7a4b1e")),
    edge((2, 0), (2, 1), "->", stroke: 0.85pt + rgb("#2f6b3c"), label-side: right, label: text(size: 7.0pt, fill: rgb("#2f6b3c"))[`ZKU1`]),
  ),
  caption: [`.zolean` verification pipeline. Untrusted `.export` derivations, custom inductives, and `reflective_tactics.sembook` certificates link across `48 B` `DRGLINK/BUS/v1` (`PROPV1`) into the pinned 24-region `zklean_semvm.sembook` kernel.],
) <fig-zolean-tactic-arch>

== Sealed Kernel Teeth and Measured `Standard128` Benchmarks

Hostile auditing of the low-level `sem_vm` regions uncovered three subtle word-level boundary bugs that are now permanently sealed in `zklean_semvm.sembook` and pinned by mechanized `#tooth` refuters over `evalSrc`:

#tooth-box(
  "Sealed .zolean Kernel Boundaries (R_10, R_14, and R_6)",
  [1. *`R_10` `HashEquiv` relocated-cell bypass:* `R_10` unconditionally opens `eL` via `CallOk ⟨12, lhs, ...⟩` before comparing `readHash4 mem (eL + 2) = readHash4 mem (eR + 2)` (`tooth_hashEquiv_mismatched_hash_rejected_by_R10`), preventing an unopened left-hand node from matching relocated hash cells.\
  2. *`R_14` `Nat.mul` 64-bit overflow mask:* Checking only `prodHi & 1 == 0` allowed even nonzero high words such as $2^(63) times 4$ (`prodLo = 0, prodHi = 2`) to slip through as `0`. `R_14` now asserts full `prodHi == 0`, pinned by `tooth_r14_nat_mul_even_prodHi_traps`, `tooth_r14_nat_mul_odd_prodHi_traps`, and `tooth_r14_nat_mul_u64max_traps`.\
  3. *`R_6` `bvar`/`fvar` wraparound:* Computing `index + 1` in 64-bit arithmetic let `bvar (2^64 - 1)` wrap to `0` and pass as closed; `R_6` traps directly on `bvar >= 65535` and `fvar = 0xFFFF_FFFF`.],
  src: "PanZk/ZkLean/ZkLeanStructuralSound.lean",
)

The table below summarizes reproducible `Standard128` (`ZkPcsMode::Uniform`, zero synthetic `EnvRoot` axioms) proving and verification latency across standalone CIC exports, reflective LRAT linking, and custom inductives:

#manual-table(
  (180pt, 72pt, 72pt, 1fr),
  [*Workload (`Standard128`, Hiding `ZKU1`)*], [*Prove*], [*Verify*], [*Engine / Active Regions*],
  [`one_add_one` (`.export` CIC theorem)], [`1.72 s`], [`21.5 ms`], [`zklean_semvm.sembook` (`R_0..R_16`)],
  [`∀ x : UInt64, u64_roundtrip x` (standalone)], [`0.83 s`], [—], [`R_lrat_rup` (`reflective_tactics.sembook`)],
  [`∀ x : UInt64, u64_roundtrip x` (linked `.zolean`)], [`1.59 s`], [`25.1 ms`], [`R_lrat_rup` $->$ `PROPV1` $->$ `zklean_semvm`],
  [Custom inductive (`#IND/#CTOR/#REC`)], [`615 ms`], [`23.8 ms`], [`zklean_semvm.sembook` (`R_17..R_23`)],
)
