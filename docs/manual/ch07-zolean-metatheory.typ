#import "_style.typ": *
#import "_diagrams.typ": *

#let dm(s) = text(font: "DejaVu Sans Mono", size: 6.4pt, s)
#show figure.caption: set par(justify: false)

= Proof-carrying metatheory <ch-zolean>

Suppose a class accepts an upgrade only if its new implementation preserves withdrawals. A contributor offers a faster implementation and a proof. Which code does the proof describe? Which operations count as withdrawals? Does the theorem assume a lemma the class has never accepted? A receiver can settle these questions before looking at the proof. It chooses the goal, the definitions under which to interpret it, the permitted checker and the evidence it will accept for any premises.

A `.zolean` receipt certifies execution of a particular checking program on `sem_vm`. The `ZkLean` book implements rules of a Lean-style Calculus of Inductive Constructions (#link(<appD-cic>)[Appendix D.1]). The `ZkHol` book checks higher-order logic. Both support hiding proofs. Neither requires the receiver to run the elaborator or inspect a private proof term. The assurance depends on the chosen environment, the book's rules, the proof system and the discharge of imports. The same theorem can have several receipts, and a single receipt can contribute to many later proofs.

== Two designs and their costs

A *judge server* could run Lean and sign an acceptance message. Every receiver would then delegate judgment to the operator, including the choice of binary and library. A contributor with a valuable proof term would also have to disclose it to that operator.

Another design compiles the kernel to RISC-V and proves the resulting execution. This preserves the instruction-level behavior of a selected binary. Its trace includes the allocator, hash-table probes and expression traversal used to find a derivation. With `.zolean` the producer can do that search locally. It supplies a ranked graph of judgments to a specialized book and opens the library entries each judgment needs. This choice moves work into specifying and justifying the checking rules. #link(<ch-compiler>)[Chapter 17] follows the compilation of the underlying SemVM operations.

== Holographic environments

An `EnvRoot` commits to a Lean environment in six 64-bit words. A `DeclTyping` leaf authenticates a constant's type. Unfolding a definition additionally needs a `DeclDelta` leaf. Other leaves describe recursor computation (`RecRuleSchema`), the natural-number primitives (`NatConfig`) and opaque syntax (`OpaqueSubterm`). An opaque handle carries an expression hash and a summary. A consumer that only compares hashes can leave the interior unopened.

`HolographicEnv` hashes a tagged eight-word leaf with `ts12`, folds the resulting four-word hashes in a binary Merkle tree and binds the root, count and depth with two domain-separated hashes. The last word stores the depth in its low byte. Leaves use `ZLENVLF1`, expressions `ZLEXPND1` and levels `ZLLVLND1`. An alignment leaf (`EmptyPad`) has zero hash and cannot serve as a declaration.

#example-box("Citing two lemmas from a large environment")[
  Suppose a tree has $2^(14)$ leaves. To cite the types of `Nat.add_comm` and `Nat.succ_le_succ` the witness supplies two typing leaves and two 14-step paths. `R_2` checks the openings with the help of `R_1`, which climbs the tree. `R_0` checks the outer commitment, including depth byte `0x0e`. Sibling hashes summarize the other 16,382 entries. The checker never reads their bodies. Adding a third citation costs another opening. Enlarging the tree can lengthen every path.
]

A path authenticates the declaration under the selected root. How did the receiver come to accept that root? Lean computes the roots that receivers pin. `zolean-genesis-emit` lowers the public constants of an interface, has `checkDecl` admit each, and publishes the type of every constant, the value of every definition and the rules of every recursor at the levels 0 and 1. `EnvEntry.check` compares each entry with the environment before `holographicEnvRoot` hashes it. For the treasury's floor the Lean kernel evaluates that comparison (`HolographicVault.entries_ok`). The emitter writes the environment in two export formats. Before `emit-all` installs the files, `zolean-genesis.sh` refuses any axiom and has `con-ron --verified` and `nanoda` check the NDJSON export.

The theorem for a receiver starts from what it can see (`HolographicEnv.receiver_sound`). It requires `entriesOk` for the environment and `exprBounded64` for the goal. This entry check refuses a `NatConfig` leaf. It computes the settled root for that statement and finds it in the output of an accepted run at `R_0`. Then the goal has a closed term over the environment, or the blocks of the run and of that computation contain one of the hash events below. The header is private and no assumption is made of it: `R_0` compares all six words of both digests, so the settled root fixes them. It fixes the bus accumulator too, and a run with a port would have needed a hash equal to zero to match that of a closed proof. `envTable_opens_iff` says which leaves a run can open under the root: exactly the blocks of the canonical entries, provided the entries fit and the covered hashes neither collide nor vanish.

A prover builds the same tree in Rust. An interface file gives a `HolographicEnv`, and `genesis_env` returns it only if its root is the pinned one. The loader `from_trusted_lean_export` builds from a supported export, with `propext`, `Classical.choice` and `Quot.sound` admitted by their types and `sorryAx` refused. It checks no body and no recursor, so its root is worth what the kernel that accepted the file is worth.

Within a derivation, every premise has a lower rank than its conclusion. A cycle would require a strictly decreasing sequence back to its starting rank.

Some receivers have to know which terms a goal is about. The statement that admits an upgrade is a constant applied to closed terms, such as a program and its key, and the receiver holds a digest of each. A certificate entered at `R_15` answers that. A header names the constant, the number of arguments (one to twelve) and their hashes, last argument first. The region takes the arguments off the goal one at a time, reads two fields of each argument's certified row, its normal-form bit and its hash, and calls `R_0` on the same goal in the same run. Two table lookups per argument suffice here, one for the application and one for the argument. The earlier rows have checked the interior. The bit allows only applications and registered constructors with empty universe lists (`isCtorNF`). A redex, a `let`, a variable or a constant with a definition does not have it, even when it computes to a term that does, and the run stops.

The receiver computes the goal's hash from the constant and the digests. In `zkLeanSemBook_reflect_built_sound`, a successful run at `R_15` with zero ports and matching environment and goal hashes in the theorem header gives constructor normal forms with those digests and a proof of the goal, or a hash event as described below. The receiver need not supply the reflection header. The reflected upgrade gate of `MetaBushel` takes one argument. `UpgradeFloorGate` finds the code whose statement has the certified goal hash and checks the reflection. The floor checker requires that code to match the one named by the method table. The example language has 625 codes, four instructions chosen from five, for a tab with a phase and a budget. The circuits of a treasury have their own statement (`VaultFloor`).

== A typechecker cut into regions

A flat circuit for a typechecker has one row layout wide enough for its most complicated rule. Every fact then pays for the widest rule, even a trivial "this variable has the type in the context" step. With *ragged regions*, `sem_vm` can check a fact in a region sized for its family of rules. `zklean_semvm.sembook` has 25 regions (`zkLeanSemBook_ids`, @tbl-zolean-regions). `R_0` through `R_16` implement the CIC kernel over the committed environment. `R_17` through `R_23` check user-declared inductive types. `R_24` checks the tree of bus ports.

#figure(
  kind: table,
  align(left, manual-table(
    (64pt, 128pt, 1fr),
    [*Region*], [*Name in the book*], [*What it checks*],
    [`R_0`], [`zklean_root`], [Public `EnvRoot`, goal hash, and ordered bus commitments.],
    [`R_1`–`R_2`], [`merkle_climb`, `merkle_open`], [Authentication paths into `EnvRoot` and the leaf at the bottom.],
    [`R_3`, `R_24`], [`bus_port_chain`, `port_tree`], [The `DRGLINK/BUS/v1` port chain, and the Merkle tree of the ports.],
    [`R_4`], [`check_table`], [One row of an in-proof table (levels, expressions, facts used more than once): the rule region its item names accepts it, and the next row is called.],
    [`R_5`], [`check_lvl`], [Universe level nodes.],
    [`R_6`–`R_7`], [`check_expr_leaf`, `check_expr_node`], [Expression leaves (`bvar`, `fvar`, `sort`, `const`) and interior nodes.],
    [`R_8`], [`check_cite_and_ctx`], [Citations into the environment and context lookups, including the canonical-universe-list path used by `CiteEnvCanon` facts.],
    [`R_9`], [`check_eq_struct`], [Structural equality of certified expressions.],
    [`R_10`], [`check_cong_subst_app`], [Congruence, substitution, application typing, and hash-equivalence (sub-rule 10).],
    [`R_11`], [`check_bind_iota`], [Binder rules and recursor $iota$-reduction.],
    [`R_12`–`R_13`], [`open_entry`, `get_premise`], [Open a table entry and fetch a lower-ranked premise.],
    [`R_14`], [`check_nat_mul`], [Kernel `Nat` arithmetic on 64-bit literals.],
    [`R_15`], [`reflect_goal`], [The goal is a named constant applied to closed constructor normal forms with named hashes.],
    [`R_16`], [`check_lvl_list_eq`], [Equality of universe instantiation lists.],
    [`R_17`–`R_23`], [`ind_*`, `custom_ind_root`], [User-declared inductive blocks (see the custom-inductive section).],
  )),
  caption: [The 25 regions of `zklean_semvm.sembook`.],
) <tbl-zolean-regions>

@fig-zolean-regions shows how the regions fit together. A derivation is a ranked DAG of facts. Each fact names its rule, and the row that checks it opens its premises from the certified table through `R_12` and `R_13`. Citations climb into `EnvRoot` through `R_1` and `R_2`. A custom inductive block enters through the seven `ind_*` regions and extends the environment with a new root computed in `R_23`.

#figure(
  kind: image,
  supplement: [Figure],
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let bw = 1.6
    let bh = 0.92
    let gap = 0.1
    let groups = (
      ("env", rgb("#eaf0f6"), rgb("#1f4e78")),
      ("syn", rgb("#f3f7ee"), rgb("#2f6b3c")),
      ("fact", rgb("#fdf8f2"), rgb("#7a4b1e")),
      ("ind", rgb("#f6f2fa"), rgb("#5b3a7a")),
    )
    let rbox(x, y, r, name, g) = {
      let (gn, fillc, strokec) = groups.at(g)
      rect((x, y), (x + bw, y + bh), radius: 0.08, fill: fillc, stroke: 0.6pt + strokec)
      content((x + bw / 2, y + bh - 0.24), text(size: 7.4pt, weight: "bold", fill: strokec)[#r])
      content((x + bw / 2, y + 0.32), box(width: (bw - 0.08) * 1cm, align(center, {
        set par(justify: false, leading: 0.32em)
        text(font: "DejaVu Sans Mono", size: 5.4pt, name.replace("_", "_\u{200b}"))
      })))
    }
    // Row 1: R_0..R_7 and R_24 (environment, bus, syntax)
    let row1 = (
      ("R_0", "zklean_root", 0), ("R_1", "merkle_climb", 0), ("R_2", "merkle_open", 0),
      ("R_3", "bus_port_chain", 0), ("R_4", "check_table", 0), ("R_5", "check_lvl", 1),
      ("R_6", "check_expr_leaf", 1), ("R_7", "check_expr_node", 1),
      ("R_24", "port_tree", 0),
    )
    let y1 = 4.1
    for (i, r) in row1.enumerate() {
      rbox(0.35 + i * (bw + gap), y1, r.at(0), r.at(1), r.at(2))
    }
    // Row 2: R_8..R_16 (facts)
    let row2 = (
      ("R_8", "check_cite_and_ctx", 2), ("R_9", "check_eq_struct", 2), ("R_10", "check_cong_subst_app", 2),
      ("R_11", "check_bind_iota", 2), ("R_12", "open_entry", 2), ("R_13", "get_premise", 2),
      ("R_14", "check_nat_mul", 2), ("R_15", "reflect_goal", 2), ("R_16", "check_lvl_list_eq", 1),
    )
    let y2 = 2.55
    for (i, r) in row2.enumerate() {
      rbox(0.35 + i * (bw + gap) + 0.0, y2, r.at(0), r.at(1), r.at(2))
    }
    // Row 3: R_17..R_23 (custom inductives)
    let row3 = (
      ("R_17", "ind_swar_lvl", 3), ("R_18", "ind_expr_pos", 3), ("R_19", "ind_check_ctor", 3),
      ("R_20", "ind_check_minor_rhs", 3), ("R_21", "ind_check_rec_inst", 3), ("R_22", "ind_merkle_fold", 3),
      ("R_23", "custom_ind_root", 3),
    )
    let y3 = 0.55
    let x3 = 0.35 + 0.9
    for (i, r) in row3.enumerate() {
      let x = x3 + i * (bw + 0.3)
      rbox(x, y3, r.at(0), r.at(1), r.at(2))
      if i < 6 {
        line((x + bw + 0.02, y3 + bh / 2), (x + bw + 0.28, y3 + bh / 2), stroke: 0.75pt + rgb("#5b3a7a"), mark: (end: ">", fill: rgb("#5b3a7a"), scale: 0.6))
      }
    }
    // Row labels
    content((7.9, y2 - 0.25), text(size: 6.8pt, style: "italic", fill: luma(65))[Each derivation row opens lower-ranked premises through #dm("R_12") and #dm("R_13")])
    content((7.9, y3 - 0.32), text(size: 6.8pt, style: "italic", fill: luma(65))[Custom block checks levels, positivity, constructors, minors, recursor, fold, new root])
    // Arrow from R_23 up to R_0 (new EnvRoot)
    let xr23 = x3 + 6 * (bw + 0.3) + bw
    let xr0 = 0.35
    line((xr23 + 0.05, y3 + bh / 2), (15.75, y3 + bh / 2), (15.75, y1 + bh + 0.3), (xr0 + bw / 2, y1 + bh + 0.3), (xr0 + bw / 2, y1 + bh + 0.02),
      stroke: (paint: rgb("#5b3a7a"), thickness: 0.7pt, dash: "dashed"), mark: (end: ">", fill: rgb("#5b3a7a"), scale: 0.6))
    content((8.0, y1 + bh + 0.48), text(size: 6.8pt, fill: rgb("#5b3a7a"))[extended #dm("EnvRoot") (custom IDs $>= 2^(48)$)])
  }),
  caption: [The 25 regions of `zklean_semvm.sembook`. Rows 1 and 2 check the environment, syntax, bus ports and kernel judgments. Row 3 checks custom inductive blocks and computes the extended environment root.],
) <fig-zolean-regions>

#invariant-box(
  "What an accepted run proves",
  [`zkLeanSemBook_regions_sound` starts from a successful run at `R_0` with *zero bus ports*. The header commits to a tree of depth below 30 whose entries hold of `env`, and it carries a hash of the requested goal. The theorem gives the settled-root equation and a term `pf` with `LowTyped ⟨env, []⟩ [] pf goal`, subject to three possible hash events among the blocks of the run and statement. Two blocks may collide, a block may hash to zero, or a digest may begin with the expression-node tag followed by a word below $2^32$. The proof proceeds by rank. `R_13` supplies only smaller-ranked facts. `zkLeanSemBook_trace_typed` uses the same zero-port premise for a committed trace and adds the case where a link check passes on few of its coins.],
  src: "PanZk/ZkLean/ZkLeanWholeBook.lean · PanZk/ZkLean/ZkLeanTraceSound.lean",
)

Rust uses “closed” in a wider sense. `ZoleanCert::verify_closed` checks the expected environment and goal, rejects `ImportHyp` ports and custom inductive declarations, and allows `Export` ports. `verify_reflected` checks the domain and reflected entry before calling it. An export-only certificate can therefore pass the Rust check while falling outside the zero-port theorems. A receiver relying on those theorems should require an empty `bus_port_commits` list and bind the corresponding settled root.

#counterexample-box(
  "Three region boundaries that admitted forgeries",
  [In `R_6`, a de Bruijn index was checked for closedness by computing `index + 1` in 64-bit arithmetic, so `bvar (2^64 - 1)` wrapped to zero and was certified as a closed term. The region now requires `index < 65535` for `bvar` and `index < 0xFFFFFFFF` for `fvar` before the increment (`zlCheckExprLeafSrc_index_bounds`). In `R_14`, a 64-bit `Nat.mul` checked only the low bit of the high product word, so an overflowing product such as $2^(63) dot 4$, whose high word is `2`, passed as zero. The region now requires all 64 bits of `prodHi` to be zero, so a product that does not fit 64 bits traps whatever its low word is (`tooth_r14_nat_mul_overflow_traps`). In `R_10`, the hash-equivalence sub-rule compared two nodes' stored hashes without always opening the left node, so an unopened cell relocated to a matching hash could pass. The region now opens both sides unconditionally before comparing.],
  src: "PanZk/ZkLean/ZkLeanRefusals.lean · PanZk/ZkLean/SemVmBookLeafBounds.lean",
)

=== The HOL bridge

The 12 regions of `zkhol_semvm.sembook` check typed terms, substitution records, hypotheses and inference steps under a HOL theory root. A HOL conclusion enters the Lean book as a declaration. The receiver translates the sequent it holds into a proposition: `bool` is `Prop`, a function type is a $Pi$, equality is `Eq`, hypotheses are premises. It checks the HOL certificate against that sequent. Rust's `admit_hol_theorem` returns a `DeclTyping` entry tagged `Axiom` for the translation. The caller adds it to the environment. Any closed Lean certificate over the extended environment may cite it.

The step rests on a theorem about derivations. `HolToLean.deriv_to_lean` turns each of the eleven cases of `Deriv`, including weakening, into a step of the Lean typing judgment, so an accepted run gives a proof term of the translated proposition, or a hash event among the blocks hashed (`zkHolRun_admits`). It uses five facts about `Eq`: reflexivity, transport, congruence, and function and propositional extensionality.

A theory with axioms needs their translations to hold as well. For HOL4's first theories they do. The constants of `bool` are read as Lean's connectives: `!` at a type is `fun P => ∀ x, P x`, and `@` is a choice function. Numbers are Lean's, and `one`, products, sums and options are subtypes, which is how HOL makes a type too. Under that reading each of the thirteen axioms at the root of HOL4 is a theorem over the five facts and choice, excluded middle by Diaconescu's argument. So are the 28 statements about those types that the fourteen theories from `min` to `option` take without proof. The certified kernel checks the proofs (`HolBaseSound.baseEnv_checked`).

Everything else those theories assume is a definition. Where a constant $c$ with $c = t$ stands at some type, the translation has $t$ at that type (`HolToLean.withDef`), and the equation holds because both sides become one expression. The declared proposition therefore says in Lean's own connectives what HOL's says through its definitions: that a lexicographic product of two well-founded relations is well-founded comes out as 132 distinct subterms, with `WF` and `LEX` nowhere among them. A definition may use only constants made before it, and no type variable that its constant's type lacks (`DefsOk`); the receiver refuses others. It names, for each axiom slot of the theory, the base axiom or the definition that stands there, and computes the theory root itself. For a run over this base with well-typed carriers, `reductionOk` and a fresh name, `hol4Run_admits` gives a checked theorem declaration subject to the hash exceptions. The library test replayed 954 exports. Five went through both books (`panzk/docs/WORKLOADS.md`).

== Universe levels in two machine words

The universe-polymorphic definition `List.{u} : Type u -> Type u` works at every universe `u`. The kernel must decide inequalities such as `Level.leq (max u 1) (succ u)` *for every assignment* of natural numbers to the parameters. How can a bounded circuit check infinitely many assignments?

The key is the zero test in `imax` (#link(<appD-cic>)[Appendix D.1]). Once we know which parameters are zero, each level is a maximum of constants and parameters plus offsets. For three parameters there are $2^3=8$ *zero-sets*. In mask $m$, bit $p$ marks parameter $p$ as zero. For each mask record a tuple $chevron.l hat(c), k_0, k_1, k_2 chevron.r$. Evaluate the level with all live parameters set to one to obtain $hat(c)$. A nonzero $k_p$ represents a term $sigma_p + k_p - 1$. A zero $k_p$ contributes no term. For any assignment $sigma$ matching the mask, take the maximum of $hat(c)$ and all contributing terms.

We can omit the offsets of zeroed parameters. The all-zero mask needs one coordinate, the three masks with one live parameter need two each, the three with two live parameters need three each, and the last mask needs four. That gives $1+6+9+4=20$ coordinates. Each takes six bits. `Swar128` packs ten lanes per word with four bits to spare. `nfLo` holds the coordinates of masks 7, 6, 5, 3 and 4, starting at lane 0. `nfHi` holds masks 2, 1 and 0. Lane 0 is the value when all parameters are zero, so `Level.isNeverZero` becomes `(nfLo & 0x3F) != 0` and `Level.isZero` becomes `(nfLo | nfHi) == 0`.

The checker compares twenty pairs of unsigned six-bit lanes. `swarEvenLeq` compares the five even lanes of a word in one subtraction (@fig-swar64-layout). It sets a guard bit above each selected lane of $b_E$, subtracts $a_E$ and tests whether every guard survives. The test is

$ "swarEvenLeq"(a_E, b_E) := (((b_E | "borrowGuard60") - a_E) \& "borrowGuard60") = "borrowGuard60", $

with `evenMask60 = 0x003F_03F0_3F03_F03F` selecting lanes 0, 2, 4, 6, 8 and `borrowGuard60 = 0x0040_0400_4004_0040` setting bits 6, 18, 30, 42, 54. Each lane computes $(64 + b_i) - a_i$, which lies in $[1, 127]$, so it never borrows past its own guard bit, and the guard bit stays set exactly when $a_i <= b_i$. The odd lanes are compared the same way after a 6-bit shift. Across the two words, four subtractions decide `Level.leq` for every assignment of up to three parameters (`level_leq_iff_swar128Leq`, under the side conditions that the parameters are among the first three and that the level's value at all-ones is below 64, so no lane overflows).

#figure(
  kind: image,
  supplement: [Figure],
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
      Each odd slot lends its low bit to guard the preceding even lane. The top four bits are zero.
    ]),
  ),
  caption: [Bit layout of a `Swar128` half-word during `swarEvenLeq`. The odd slots double as borrow guards, so five unsigned comparisons share one 64-bit subtraction.],
) <fig-swar64-layout>

#example-box([Deciding `max u 1 <= succ u` in four subtractions])[
  Take `u` as parameter 0. In every mask that sets `u` to zero, `max u 1` has constant value `1` and tuple $chevron.l 1, 0, 0, 0 chevron.r$. Where `u` is live it is at least `1`, so `max u 1 = u`, giving $chevron.l 1, 1, 0, 0 chevron.r$. For `succ u`, the zeroed sets give $chevron.l 1, 0, 0, 0 chevron.r$ and the live sets give $chevron.l 2, 2, 0, 0 chevron.r$, since `succ` adds one to $hat(c)$ and to every non-zero $k_p$.

  Packing the lanes (lane 0 first) gives `nfLo = [1,1,1,1,0,1,0,1,1,0]` = `0x1040040041041` for `max u 1` and `[1,2,2,1,0,1,0,2,2,0]` = `0x2080040042081` for `succ u`. The even lanes of the first are $a_E$ = `0x1000000001001` and of the second $b_E$ = `0x2000000002001`. Setting guards gives $b_E | "borrowGuard60"$ = `0x42040040042041`. Subtracting $a_E$ gives `0x41040040041040`, whose lanes are `64, 65, 64, 64, 65`. Masking with the guard pattern returns `0x40040040040040`, equal to `borrowGuard60`, so all five even lanes satisfy $a_i <= b_i$. The odd lanes and both halves of `nfHi` pass the same way, and `swar128Leq` returns `true`.

  The reverse comparison `succ u <= max u 1` fails in every lane where `succ u` holds a `2` and `max u 1` a `1`, lanes 1, 2, 7, and 8 of `nfLo` among them. In the odd-lane subtraction, lane 1 computes $(64 + 1) - 2 = 63$, its guard bit clears (as does lane 7's), and the masked odd-lane result is `0x40000040040000`. The check returns `false`.
]

== User-declared inductive types

An escrow proof may introduce a new state type. Its recursor can distinguish open, locked and settled accounts. Accepting the declaration requires checking positivity, universe bounds and recursor rules (#link(<appD-positivity>)[Appendix D.2]).

`R_23` checks `customIndConstIdBase <= indId < recId`. References to other declarations must precede the block. `R_18` disallows opaque handles in constructor types. A recursive occurrence at the final codomain of a field can pass. An occurrence to the left of an arrow fails strict positivity.

`R_17` computes the level words. Unless the result sort is identically `Prop`, `R_19` compares each field sort with it using `swar128LeqSP`. A field in `Type 1` exceeds a result in `Type 0`. A proposition admits large elimination only for an empty type or a single constructor whose fields are propositions or appear as result indices. For small elimination `R_21` requires motive universe zero.

The canonical recursor takes parameters, motive, minor premises, indices and major premise in order. `R_20` and `R_21` check the submitted rules against the expected $iota$-reductions.

Each of these regions has a theorem about itself. No theorem yet puts them together, as `zkLeanSemBook_regions_sound` does for the other entries of the book, to say what an accepted declaration and a goal over it prove. So `verify_closed` refuses such a certificate, and with it every receiver that installs or pays by one. Whoever wants to look at one calls `verify_with_declared_inductive`.

#example-box([Submitting a custom `MyNat` and computing with it])[
  Consider `CustomMyNat : Type` with constructors `zero` and `succ : CustomMyNat → CustomMyNat`. The field of `succ` has the same sort as the result. Its whole type is the recursive occurrence, so positivity passes. `R_19` checks the result type of each constructor.

  The synthesized recursor has the type
  ```lean
  CustomMyNat.rec : (motive : CustomMyNat → Sort u) → motive zero →
    ((n : CustomMyNat) → motive n → motive (succ n)) → (t : CustomMyNat) → motive t
  ```
  Applied to `zero` the recursor returns the first minor premise. Applied to `succ n` it returns the second minor premise applied to `n` and the recursive result at `n`. Choose the constant motive `Nat`, base case zero and a step that increments the recursive result twice. The recursor computes four on `succ (succ zero)`. The test also checks `CustomBox`, large elimination for `CustomPropUnit` and an escrow recursor returning 42 on `Locked 42 100`.

]

#spec-card(
  "Custom inductive blocks (R_17..R_23)",
  tag: "Swar128 · customIndConstIdBase = 2^48",
  purpose: [Check a single inductive type, its constructors and its recursor.],
  inputs: [Authenticated syntax, `Swar128` levels, constructors and recursor rules.],
  outputs: [Merkle fold of the accepted declarations (`R_22`) and the extended root (`R_23`).],
  law: [`level_leq_iff_swar128Leq`. For blocks accepted by `checkCustomInductive`, positivity, `swarSmallOnlyOf = smallOnlyOf` and `recursorSynth_iota_sound`. The VM proofs cover individual regions.],
  refusals: [Negative occurrences, hidden or forward references, invalid universes, noncanonical rules or more than four recursor instantiations.],
  proof: [PanZk/ZkLean/InductiveKernelCheck.lean · PanZk/ZkLean/ZkLeanInductiveSound.lean · zolean_export.rs (custom inductive end-to-end test)],
)

== Witness compression

In a proof of $(Q and Q) and (Q and Q)$ the two branches might each recompute $Q$. A checker can share a proof of $Q$ once the local context and proposition agree. If the next type depends on the *value* of an argument, its concrete term may also matter. This distinction drives both proof compilers.

=== A compiler for checked judgments

`ProofCompiler.lean` starts with a typing certificate `c`. The baseline is a direct encoding of that derivation. `compileTyCertWith` tries to eliminate redundant conversions and group a function with its successive arguments into an application spine. Conversions are typed, $Gamma tack a equiv b : A$, and the typing of each reduction step contains the steps before it, so the certificate written as a tree grows exponentially with the length of a computation. Equations are therefore nodes of the same table as typings, cited by index, and each judgment is checked once. A reflection rule may also replace a subproof with a compact certificate when the corresponding checker has a soundness argument.

An output slot records a context, an optional term and a type. An absent term can express that some proof exists. `shareExact` compares all three fields, so a slot with an absent term stays distinct from one supplying a dependent argument. After remapping indices it replays the candidate. `shareExact_checkedRoot` preserves the complete root judgment of this pass, including failure.

#invariant-box(
  "The compiler's cost guarantee",
  [If `checkTy` returns the input proof and requested type in the empty context, `compileTyCertWith_complete` gives acceptance of the compiled certificate for that type. `compileKnownProof_cost_nonincreasing` bounds `compiledCertCost` by the baseline sum of rule costs. `compileTyCertWith_cost_le` bounds the table by the cost of the certificate read as a tree.],
  src: "PanZk/ZkLean/ProofCompiler.lean",
)

The upgrade proofs are too large to walk as trees. `compileShared` visits each shared part of a certificate once and checks the result (`compileShared_checks`); it runs neither the scaffolding nor the spine pass. It takes `floor_self` from 3,905 nodes to 3,789 and `floor_upgraded` from 5,085 to 4,896, with the environment fixed and no reflection cuts.

=== A compiler for the SemVM witness

The Rust `ProofCompiler` in `proof_compiler.rs` works directly on `ZoleanWitness` under a fixed book, `EnvRoot` and goal. It interns equal syntax, replaces eligible arithmetic conversions with `R_14` facts, removes redundant steps and makes up to four passes sharing exact fact tuples and interchangeable proofs at supported uses. It prunes unreachable facts, expressions and levels. A registered `CertCut` can propose an authenticated citation or a bus hypothesis. The latter still requires a matching export. The receiver checks the resulting proof against its own request.

A separate specialization, `OneTimeFutamuraBridge`, compiles an upgrade predicate into a book with 20 `WordAnd` rows and no `IntMul` rows. The demonstration also checks a reusable implication, a per-instance `FastCheckOk` certificate and the linked goal. Its fixture supplies axiom entries for the implication and the fast fact. The 20 rows measure the specialized predicate alone. Deploying that link requires justifying those entries under the receiver's policy.

=== When a smaller witness changes the circuit

The direct Slab emitter flattens a typed certificate, one row for each judgment and context. It visits each certificate node once, then evaluates every row program on the finished tables and refuses to write a table with a wrong row. For costly repetitions under several binders, the producer tries binding the closed term once by a `let` outside them.

#manual-table(
  (1fr, 100pt, 100pt),
  [*Upgrade witness*], [*Facts*], [*Declared slots*],
  [`floor_self`], [9,462], [16,384],
  [`floor_upgraded`], [12,015], [16,384],
  [`bad_weak_refined`], [12,068], [16,384],
)

A conversion that carries its type needs more rows than one that does not: with untyped conversion these witnesses had 4,090, 4,925 and 4,965 facts. The types are what makes the judgment mean anything (`PanZk/ZkLean/TypedConvTeeth.lean` describes the untyped derivation of `False` and checks where its typed versions stop). The Rust consumer of the regenerated witnesses rejects the weak statement under the strong floor. That statement checks under its own weaker policy. Receipt length depends on the padded layout. `lake exe zklean-upgrade-emit --check ../crates/panzk-zkvm/artifacts` compares the three regenerated witnesses and their public interfaces with the files the Rust consumer reads.

== Incremental certification <sec-zolean-incremental>

What can a verifier keep after answering the first request? While constructing a proof it can retain checked rows. Once a proof has been sealed, a downstream verifier may have access only to its public exports. Each case admits a different reuse rule.

=== Extending an open derivation

In Lean, `SharedCert.Prefix` holds valid slots under one context of declarations and one reflection table. `link?` evaluates a standalone certificate, remaps indices into the prefix and rechecks the new suffix. The extension must preserve the standalone root and stay within its structural cost. The receiver compares every requested type with its own root in the empty local context. It can request the same type twice. Swapping two distinct roots fails.

#example-box("Sharing across two upgrade proofs")[
  After `floor_self` the compiler has 3,789 checked nodes. The standalone `floor_upgraded` has 4,896. Appending it adds 4,020, because 876 are already there. Requesting `floor_self` again adds zero. `SharedCert.composed` relates successive extensions to replay of their concatenation. `Extension.sound` supplies a proof of the requested goal.
]

In HOL, `CheckedDag` owns the checked base, including term and memo tables, with a fixed list of axioms. New steps can refer only to earlier indices. Therefore appending a suffix cannot change the premises used by the old steps. `PanZk.ZkHol.Incremental.append_exact` states the resulting Boolean equality

$ "checkDag"("extend"(D, S)) = "checkDag"(D) and "delta"(D, S). $

`delta_sound` derives each accepted sequent relative to the original axioms. Rust checks a suffix in one or two pieces and discards the entire suffix on failure. In article order, a replay of 221 exports from seven OpenTheory articles needed a median of 47 new steps per export after base admission. This measures checking an open graph. Extending a private table changes its commitment, so a previously issued hiding receipt cannot simply acquire those steps.

=== Reusing sealed Lean proofs

A receiver creates a `TheoremDag` for one environment and proof policy. It verifies each ordinary zkLean theorem against the goal it requested and discharges every `PROPV1` import from earlier accepted exports. A terminal proof needs no export. A proof that exports its conclusion can itself have imports. Reusing a commitment as an import costs no new node in the verification budget. Publishing a duplicate export fails.

```rust
let mut dag = TheoremDag::hiding(env, BinZkProfile::Everyday80);
dag.verify(&p, &hypothesis)?;
dag.verify(&p_implies_q, &implication)?;
drop((hypothesis, implication));
dag.verify(&q, &terminal)?;
dag.verify(&q, &exportable)?;
```

The corpus example starts with the 262-entry prefix before `ZoleanCorpus.lemma1`. Two producers establish `ChainP` and `ChainP → ChainQ`. The receiver keeps a 48-byte port commitment and a 48-byte goal digest per export, plus the map and verification context. It drops both parent buffers before accepting either child. Both children prove `ChainQ`. The second publishes a fresh export. Swapping the two known imports in the proof fails. A failed check changes neither the exports nor the accepted count.

These 96 bytes per export are useful to the receiver that checked the parents. A new receiver must verify the dependencies or have a justified checkpoint. Repeated commitments can reveal a shared dependency. Resource accounting uses a separate graph of SemVM transitions. Reusing a proposition conveys no additional right to spend or deliver a pending call.

== Reflective tactic engines

Searching for a SAT refutation or a polynomial identity can be much more expensive than checking a proposed solution. The 16 regions of `reflective_tactics.sembook` check four families of certificates. A receiver starts from its own problem, say a CNF or a linear system, lays it out as cells and hashes them together with the header words that say how to read them. Two different problems can have the same cells. Six integers can be two inequalities in two unknowns or six bounds in none, so the split has to be hashed too. The root region hashes what the checker read in the same way (`R_15`, `R_12`) and settles that digest, or with export a salted commitment to a proposition carrying it (`R_11`). Given a problem that fits its encoding and a matching mode and settled root, `reflectiveReceipt_sound` and `reflectiveExport_sound` give the certified property, unless two blocks hashed by the run or the receiver collide. An exported proposition still has to be connected to the requested goal (@fig-zolean-tactic-arch).

=== SAT refutations with generation stamps

An LRAT step (#link(<appD-lrat-rup>)[Appendix D.3]) justifies a new clause by reverse unit propagation. Assume the clause false, propagate through listed earlier clauses and reach a conflict. A fresh assignment for every step appears to require clearing a table. Instead, each `RupAssignMeta` word carries a 24-bit step identifier, a 24-bit variable, a sign bit and a two-bit justification kind. Only entries stamped with the current step count. Incrementing the identifier makes the previous assignment inaccessible.

The example unpacks a 64-bit integer into eight little-endian bytes and repacks them. Its negation asks whether any output bit differs. The CNF has 258 variables and 643 clauses, including ten gate clauses for each bit, two unit clauses and one final disjunction. `lratRupBook_u64_roundtrip_forall_sound` connects a checked refutation of this formula to the round trip for every `UInt64`. The linked benchmark calls `verify_conditional`. Its slot 0 still assumes the implication from the reflected predicate to the precise exported Lean goal.

=== Linear arithmetic, polynomial identities, and congruence closure

`farkas_lia` checks a nonnegative linear combination of inequalities whose left sides cancel while the right side becomes negative. A `SignedCoeff` has a sign bit and a 31-bit magnitude. Multiplication checks the high product word for overflow.

The sparse mode of `pac_grobner` checks $p = sum_i c_i g_i$ in $ZZ[x_0, ..., x_3]$ by merging sorted monomial lists, and `pacMergeBook_sound` produces the cofactors $c_i$. Horner mode checks an identity at a supplied point modulo four primes. The bounds give equality over the integers at that point. The digest binds the point, and the proposition concerns that point alone.

#counterexample-box(
  "Four primes at one point",
  [Take generator $t$, cofactor $2$ and goal $t+2$. At $t=2$ both $2t$ and $t+2$ evaluate to four, even over the integers. At zero their constant terms disagree, so $t+2$ cannot belong to the ideal generated by $t$. `verify_pac_ideal_membership_zk` compares the proof with the digest of the sparse-mode problem, so a proof of the one-point identity is refused. A separate host builder checks a univariate coefficient identity before emitting several CRT evaluations and rejects this example.],
  src: "panzk-zkvm/src/reflective_tactics.rs",
)

`cc_node` checks equalities using a ranked union-find forest. A node represents itself, cites a hypothesis or identifies applications whose functions and arguments already agree. Ranks decrease along justification edges. For kernel conversion the nodes need a typed interpretation and the hypotheses must give definitional equalities at matching types.

#figure(
  kind: image,
  supplement: [Figure],
  diagram(
    spacing: (18pt, 16pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((0, 0), fill: rgb("#f1f5f9"), inset: 5.5pt, corner-radius: 4pt, width: 116pt)[
      #set par(justify: false, leading: 0.42em)
      *Untrusted export*\
      #text(size: 7.1pt)[#dm("#AX #DEF #THM #IND #CTOR #REC")\ + `ProofCompiler`]
    ],
    node((0, 1), fill: rgb("#fdf8f2"), inset: 5.5pt, corner-radius: 4pt, width: 116pt)[
      #set par(justify: false, leading: 0.42em)
      *Reflective tactics*\
      #text(size: 7.1pt)[#dm("lrat_rup · farkas_lia")\ #dm("pac_grobner · cc_node")]
    ],
    node((1, 1), fill: rgb("#fbf5ec"), inset: 5.5pt, corner-radius: 4pt, width: 92pt)[
      #set par(justify: false, leading: 0.42em)
      *`DRGLINK/BUS/v1`*\
      #text(size: 7.0pt)[48 B port, `PROPV1`\ via `bus_export`]
    ],
    node((2, 0), fill: rgb("#eef4fa"), inset: 6pt, corner-radius: 4pt, width: 136pt)[
      #set par(justify: false, leading: 0.42em)
      *`zklean_semvm.sembook`*\
      #text(size: 7.1pt)[
        `R_0`–`R_16` CIC over `EnvRoot`\
        `R_17`–`R_23` custom inductives\
        bus hypotheses, modus ponens
      ]
    ],
    node((2, 1), fill: rgb("#f3f7ee"), inset: 5.5pt, corner-radius: 4pt, width: 136pt)[
      #set par(justify: false, leading: 0.42em)
      *Hiding `ZKU1` receipt*\
      #text(size: 7.1pt)[`EnvRoot` and goal\ check both imports]
    ],
    edge((0, 0), (2, 0), "->", label: text(size: 7.0pt)[ranked DAG witness]),
    edge((0, 1), (1, 1), "->"),
    edge((1, 1), (2, 0), "->", stroke: 0.85pt + rgb("#7a4b1e")),
    edge((2, 0), (2, 1), "->", stroke: 0.85pt + rgb("#2f6b3c"), label-side: right, label: text(size: 7.0pt, fill: rgb("#2f6b3c"))[`ZKU1`]),
  ),
  caption: [The producer supplies syntax and a derivation to the kernel. A tactic export supplies one premise of modus ponens. The receiver must also discharge the bridge implication.],
) <fig-zolean-tactic-arch>

#block(breakable: false, spec-card(
  "Reflective tactic book",
  tag: "reflective_tactics.sembook · PROPV1",
  purpose: [Check SAT, linear-arithmetic, polynomial-ideal, and congruence certificates natively and export the proved proposition to the kernel.],
  inputs: [Stamped LRAT steps, nonnegative Farkas multipliers below $2^30$, sparse polynomial terms, CRT evaluations or a ranked union-find forest.],
  outputs: [The problem digest, or a settled root binding the mode and a `48 B` commitment to the proposition (`PROPV1` in the link).],
  law: [`reflectiveReceipt_sound`, `reflectiveExport_sound`, and per checker `lratRupBook_sound`, `lratRupBook_u64_roundtrip_forall_sound`, `farkasLiaBook_sound`, `pacMergeBook_sound`, `pacCrt4Book_sound`, `ccBook_sound`, `ccBook_defEq_sound`.],
  refusals: [Stale or forged stamps, non-conflicting RUP step, out-of-range Farkas multiplier or overflowing sum, single-point evaluation offered as ideal membership, non-descending `ccRank`.],
  proof: [PanZk/ZkLean/ReflectiveTacticBooks.lean · PanZk/ZkLean/ReflectiveTacticReceipt.lean · reflective_tactics.rs],
))

== Measured latency

A producer searching for a smaller proof starts with a receiver-supplied `Claim`. The search in `zolean/search.rs` accepts padded hiding certificates for ordinary theorem entries with no bus ports. Every candidate must match the domain, root, goal, profile and an allowed public capacity. A new derivation is admissible under that policy. Changing the checker or the theory requires fresh justification.

The following local measurements were made on 2026-12-15 with `Everyday80` on arm64 macOS with two workers. Conversion became typed a week later. The three Slab witnesses above grew by a factor of two to three. Both books have changed since these measurements. The Lean example checks $1+1=2$ under a trusted `Init` prefix. In HOL let $P(n)$ mean that a prime at least $n$ exists. The producer specializes an approved result under the pinned prime library and can compose two equalities before transporting the proof or transport it twice.

#manual-table(
  (1fr, 72pt, 76pt, 80pt),
  [*Goal and candidate*], [*Produce*], [*Check*], [*Receipt*],
  [Lean export, small], [3.665 s], [32.985 ms], [782,440 B],
  [Lean compiled, small], [3.550 s], [32.303 ms], [780,152 B],
  [Lean compiled, wide], [7.454 s], [34.336 ms], [838,656 B],
  [$P(2026)$, transitivity, small], [0.909 s], [14.534 ms], [451,488 B],
  [$P(2026)$, two transports, small], [0.857 s], [14.209 ms], [450,704 B],
)

Production begins with a prepared derivation and ends with serialization. Checking is the median of five decodes and verifications with the expected statement already loaded. The Lean optimizer removed seven of the 715 facts that the witness had then. Changing the capacity affected these times more than eliminating those facts. Fresh proof randomness and timing noise can change the ranking. The measurements in `docs/notes/math-certificates.md` exclude theory loading and report elapsed time on the local host.

== Admitting a new verifier <sec-agile>

An account settles under a verifier. Next year somebody finds a faster one, over another field, with another hash and another layout of the state. Who may put it in force? If the owner's key may, whoever steals the key can put in a verifier that accepts everything. If nobody may, the account is stuck with this year's cryptography.

Let the account say, once, what every verifier of it must keep. Then take a new one on a kernel proof that it does.

=== What an account is, whatever checks it

`AgileVerifier` splits an account in two. Its *identity* is its ports, meaning the assets and meters through which value moves, a way out, and the assumptions that it permits. Its *implementation* of the moment is a program that verifies, a key, how the state is committed, how the state is read as port values, and what every state keeps. The chain holds the identity's hash and the implementation's. Only the second can change.

A verifier is a small program over words with bounded loops. Its hash $H$, its arithmetic unit, its signature check and any outside verifier are *variables* of the statement:

```text
AdmitsVerifier ports exit permitted code vk rounds bound com view inv labels :=
  Within labels permitted ∧
  ∀ H alu sg ex, Lawful alu → Holds labels → Cage ∧ FireExit
```

Why quantify over the hash? A proof about Keccak would say nothing when Keccak is replaced. A proof for every $H$ cannot use that $H$ is hard to collide. So the statement says what is true of all of them: an accepted proof keeps the floor, *or* two different blocks with one hash are named. Then the one place where the hash's strength is assumed is outside the theorem, and it is the same for every verifier.

- `Cage` is soundness, round by round. Among any `bound + 1` distinct challenges of a round, one leaves the verifier sound.
- `FireExit` is liveness. For each state satisfying the invariant and each context, there is a step that releases every asset. Given the required authorizations, the prover can win against every sequence of challenges.

Without the second, the verifier that accepts nothing would be admitted. It is perfectly sound (`dead_verifier_refuted`).

=== The trust base travels with the verifier

Some verifiers lean on something that the kernel cannot see, such as another proof system. They carry a *label*: outside verifier $k$ accepts exactly what this program accepts. `Holds` assumes the labels that are named, and `Within` asks that the identity permits each of them, with that very program. An account that permits none takes only what is proved from nothing. An unpermitted label is refused, and so is a permitted one that is taken to stand for something else (`unpermitted_label_refuted`, `relabelled_refuted`).

#example-box("Three verifiers of one account")[
  An account has two assets and a guard key. `direct` opens a hash chain and checks each port. `tree` keeps the same state in a tree of another layout. `fold` is a protocol of two rounds: it combines the ports' equations with random challenges and checks one.

  All three are admitted for the one identity with no label. For `fold` nothing had to be proved about accounts. `fold_refines` says that as a proof system it can prove whatever `tree` accepts and has at most one bad challenge per round. `admits_of_refines` puts any such system under any account that admits `tree`.

  To go from `direct` to `tree` the account proves `Migrates` about a migration verifier. Its soundness condition requires a new state that meets the new invariant and reads the same at every port, or a hash clash. It must also be possible to migrate.
]

Replace the verifier a hundred times. Begin with an admitted verifier and a state that meets its invariant. Assume lawful arithmetic and the labels of every verifier that the account takes. Fix the set of recorded hash queries. `QueryCover` says that two distinct blocks can share a digest only if both were queried.

Under these conditions `genealogy_chain_sound` proves that the final verifier is admitted for the same identity. Its root opens to a state reached within the floor, unless a step or upgrade drew a bad challenge or two distinct queried blocks share a digest. The latter case identifies a node of a commitment in the tracked history.

The ledger gives each unqueried block its own encoding, separate from the answers to queries (`book_query_cover`). For a deferred change of layout, `replacements_keep_the_identity` tracks the layout in which the root was last written. A bad challenge remains possible only for a history outside the one-message case.

=== What the kernel proof is worth

A certificate says that a derivation exists. Does the statement hold? For the environment in which these statements are exported there is an answer without a hypothesis. A set model of three universes gives every constant a value, and there a derivation of `AdmitsVerifier` that types only `Prop`, `Type` and `Type 1` makes Lean's own `AdmitsVerifier` true (`agile_admits_consistent_below_three`). The checker refuses a derivation that types a higher sort.

The kernel does not prove its own consistency by this, and nothing needs it to. A receiver trusts one fixed kernel for good. A larger circuit is one more arithmetical statement, and no stronger kernel is wanted for it (`NextSizeUpgrade`).

The Rust offer builder in `solana_squared/agile/offers.rs` divides the verifier statements among 18 theorem shards. Each expression table must fit in 65,535 entries. A fold admission uses four shards. The last imports `tree_admitted`, `fold_sound` and `fold_complete`. The node checks their port links in dependency order. In Lean, `agileShards_lowTyped_sound` composes closed proofs of implications using earlier proved goals. Applying it to such a receipt also requires establishing those implications for the port-bearing runs.

=== Paying whoever makes it cheaper

`Ratchets` requires the two circuits to accept exactly the same input and output pairs, allowing each its own private wires. The replacement must strictly reduce constraint rows, counting one per product and two per sum. Neither the number of gate evaluations nor the number of private wire reads may increase (`ParetoRatchetFloor.lean`, `ratchets_iff`). The bounty account also checks `direct` so that the owner can compute the wires. It pays the reward per row saved, capped by the remaining bounty.

#invariant-box(
  "The principal is not the bounty",
  [Prizes come out of the bounty. The updates accepted are those of the first circuit, so one floor proof about it does for all that follow. Total prizes are bounded by the reward for the net rows saved. If the first circuit is direct and admitted, the principal covers the cap and the released count plus that cap fits in 64 bits, the owner can compute the private wires of a positive payment from the counts before and after it. A cheaper circuit that asks for two secret factors can satisfy `Ratchets` and still fail the directness check.],
  src: "PanZk/ZkLean/ParetoBountyAccount.lean (books, keeps_floor, owner_finds_the_way_out, prizes_bounded, no_bounce), DirectCircuit.lean (direct_wires, locked_ratchets)",
)

The certificate does not say who found the circuit. Whoever sees it first can hand it in.

== A repository of mathematical proofs <sec-zolean-repository>

Suppose another producer finds a cheaper proof of $P(2026)$. How can a library keep both receipts, a reader substitute one for the other and a storage provider recover exactly the first one? The `proof_repository` example gives these choices separate identifiers.

#manual-table(
  (90pt, 1fr),
  [*Identifier*], [*What the digest binds*],
  [Theorem], [Closed domain, verifier book digest, theory or environment root and requested goal.],
  [Permit], [Theorem ID, profile and exact public capacity including region widths, arena and hash capacities and fuel. A receiver chooses a set of permits.],
  [Realization], [SHA-256 of the complete receipt. A separate manifest ID identifies the encoded storage groups.],
  [Release], [Admission policy, sorted parent IDs, count and Merkle root of sorted triples of theorem, receipt and manifest IDs.],
)

A release can fork. In the example two branches inherit a Lean proof. One adds $P(2026)$ and the other adds a bundle of eight conclusions for 2026 through 2033. Merging in either order yields the same release ID. A second proof of the bundle brings the collection to four receipts for three theorems. `advance` checks exact inclusion against previously trusted parents and verifies new evidence. `audit` follows history and checks all artifacts. `resolve` needs only one available, verified realization of the requested theorem.

A release parent records publication history. A proof parent supplies a premise. `ProofAnchor` can establish membership in a published catalog, and `ApprovedUnion` checks the union of admitted catalogs. `ProofRepository.lean` proves inheritance of admission in the abstract model unless a commitment opens to distinct catalogs. A fresh theorem still needs admission under the reader's policy. The example runs that verifier on the host.

=== Linking conclusions from independent producers

The HOL linker takes two sealed inputs, $P(2026)$ and the eight-conclusion bundle. It reconstructs a local theory whose two assumptions match the full parent sequents in order, including their hypothesis lists. Selector 7 projects $P(2033)$. Pairing this with the first input gives the ordered result $(P(2026), P(2033))$.

A receiver can replay the public projection and pairing or verify a new receipt under the two-assumption root. `verify_closed` excludes open bus imports. The local theory still includes both assumptions. To obtain the result under the original library the receiver checks both parents and matches their sequents. Replacing the bundle with a second approved realization worked without reissuing the link. Changing selector 7 to 6 failed.

#example-box("One bundle, two projections and one join")[
  The `hol_diamond` example uses the bundle alone as rank 0. Ranks 1 and 2 each import rank 0, selecting indices 0 and 7 respectively. Rank 3 imports ranks 1 and 2 in order. The verifier checks the shared parent once, rejects cycles and requires every rank to contribute to the requested result. One cold run checked all four receipts, 1,985,808 bytes, in 67.68 ms excluding plan construction. Swapping the two projections failed. Substituting the other bundle succeeded with the same plan ID.
]

A cold reader of this diamond needs all four proofs. #link(<ch-recursion>)[Chapter 18] examines the stronger requirement of accepting a descendant from prior joins after the original leaves have disappeared.

== Planning evidence and delivery <sec-zolean-planning>

The `evidence_plans` example chooses one admitted producer for each missing output and charges shared dependencies once. It records ordered imports, including repetitions, and rejects a dependency on a pending ancestor. The planner enumerates small catalogs. The receiver runs the checker for the entire candidate plan.

For the same ordered HOL pair, the receiver can permit the public recipe, require sealed links or insist on two separately proved projections. In the `Everyday80` example each policy selected the smallest admissible set of receipts that passed verification.

#manual-table(
  (77pt, 1fr, 92pt),
  [*Policy*], [*Receipts and inference*], [*Payload*],
  [Public], [Single proof and bundle, with public projection and pairing], [992,832 B],
  [Sealed], [Single proof, bundle and conditional link], [1,491,048 B],
  [Diamond], [Bundle, two projections and a join], [1,985,808 B],
)

Substituting the smaller single proof in the bundle position failed. Retrying with a second bundle succeeded at 1,987,384 bytes. Corrupting the join too left no valid diamond. These totals exclude failed attempts and transport. #link(<ch-recursion>)[Chapter 18] shows how a second request can change the cheapest plan. For its two competing sets, the 54,792-byte difference disappears under coded pickup. Both require 4,195,072 reply bytes.

For $R$ readers each checking $K$ times, let $A$ include one production or the whole search, plus publication. Let $V$ be the cost of one verification, $t$ the transfer cost per byte, $B$ the missing pickup bytes per reader and $D$ the per-reader reconstruction cost. The serial cost model is
$ A + R (K V + t B + D). $
For a posted receipt, production and publication are sunk costs. A retained authenticated group can reduce $B$ for one realization only.

In a separate `Everyday80` search for $P(2026)$, small transitivity cost 51.26 ms more to produce than small equality transport and saved 0.1605 ms per check. At a hypothetical 80 ns per byte with whole-object slots sized to each proof, choosing transitivity in advance broke even at 77 readers. Paying for all four trials took 4,995 readers against the same baseline. A second run favored transitivity at one reader. Public shapes, timing, repeated commitments and selection across trials can disclose information. Hiding of an individual witness supplies no joint privacy argument for the search.

=== Paying for a theorem and recovering its bytes

The repository uses four groups of eight encoded rows per receipt. Any two intact groups supply the 16 rows needed to reconstruct it. The reader checks the manifest, padding and re-encoding, compares the receipt digest and verifies the theorem. Losing a group can leave enough rows for recovery. Losing a replica of the two-server pickup protocol is a different failure.

In the local paid proof delivery example, two receipts for $P(2026)$ had different digests. The first earned 4,000,000 lamports and the second earned zero. After removal of the direct copies, group 2 alone failed. Adding group 3 recovered the exact winner and earned a separate 1,000,000-lamport recovery award. Both recipients spent their awards. Repeating recovery earned zero. A request for 2027 or a changed library root failed.

The sponsor verified HOL on the host and controlled the escrow keys. LiteSVM checked signed transfers in one local bank. Both loopback replicas held every group. The exercise establishes pickup and payment within those conditions. Continued custody, independent operators and collection without sponsor cooperation require additional mechanisms.
