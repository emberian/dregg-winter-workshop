#import "_style.typ": *
#import "_diagrams.typ": *

#let dm(s) = text(font: "DejaVu Sans Mono", size: 6.4pt, s)
#show figure.caption: set par(justify: false)

= Proof-carrying metatheory <ch-zolean>

Several mechanisms in earlier chapters end in the same request: *check this Lean 4 theorem*. A `MetaBushel` upgrade floor (Chapter 3) admits a new class verifying key only with a proof that the new class refines the old one. A `MeasureRatchet` pays a bounty only for a proof that an optimization preserves its specification. A contract-side `Powercall` (Chapter 5) may require a theorem about its own arguments before it moves value. In each case the verifier is a chain program or a remote peer that cannot run the Lean toolchain, and the prover may not want to publish the proof term, which can be the valuable part.

`.zolean` answers that request with a succinct zero-knowledge proof that a Lean 4 kernel accepted a declaration. It compiles the checking rules of Lean's Calculus of Inductive Constructions (#link(<appD-cic>)[Appendix D.1]) into a `SemVmBook`, a program of narrow regions executed on `sem_vm` (Chapter 6), and proves its run under hiding `ZKU1` openings. This chapter starts from the two designs that come to mind first and explains why neither works, then walks through the pieces: a holographic environment commitment, a 24-region kernel book, a two-word encoding of universe levels, a checker for user-declared inductive types, a witness optimizer, and four reflective tactic engines.

== Two designs that do not work

The first design is a *judge server*. A bounty contract trusts a well-known service that runs `lean` on submitted proofs and signs "accepted". It is cheap and it works until someone has a reason to bribe, censor, or impersonate the judge. Every verifier of the bounty now trusts the operator's key, the binary it runs, and the honesty of whoever administers the box. The prover must also hand the full proof term to the judge. For a protocol whose point is that no single operator holds authority, a signature from one server is the wrong primitive.

The second design is to *compile the Lean kernel to RISC-V and prove its execution* in a general-purpose zkVM. This removes the judge, and the benchmark suite in the repository uses exactly such systems (a `lean-succinct` checker and an SP1-based Lean checker) as its comparison targets. The cost is structural. A generic zkVM proves every instruction of the kernel binary: the pointer chasing of expression traversal, every allocation, every hash-map probe in the definitional-equality cache, and every hash computed to intern an expression. Those are exactly the operations a proof system handles worst. The environment is a second problem. A theorem about natural numbers depends on hundreds of library declarations, and a generic checker must load and hash them all inside the proof before checking a single line of the theorem. Proving times measured in minutes on GPU hardware are the result, and proof size and latency both grow with the library rather than with the theorem.

`.zolean` removes both costs. The environment is committed once, as a Merkle root, so a proof pays only for the declarations it actually cites. The kernel is not a binary executed instruction by instruction. It is a set of typing rules, each compiled to a narrow arithmetic region that checks one rule application. The untrusted host does the search (elaboration, reduction strategy, hash-consing) and hands the circuit a ranked derivation that only needs to be checked.

== Holographic environments

An `EnvRoot` is a `48 B` commitment to a Lean environment. Each declaration contributes one or more leaves of the form $"ts12"("ZLENVLF1" || "kind" || ...)$, where `ts12` is `TurboSHAKE128` over eight 64-bit words and `kind` is one of `DeclTyping` (a constant and its type), `DeclDelta` (a definition's body), `RecRuleSchema` (a recursor rule), `NatConfig`, or `OpaqueSubterm`; unused slots hold the all-zero `EmptyPad` leaf. Leaves are folded into a binary tree with $"ts12"(l || r)$ nodes. The root is then hashed twice under the `"ZLENVRT1"` domain, once with the depth, the leaf count, and the four root words, and once more with the domain flipped and the first output word mixed in. The result is six words. The Merkle depth is written into the low byte of the last word, so a proof against a tree of the wrong height is rejected before any path is opened. Expression and level nodes have their own domain tags (`"ZLEXPND1"`, `"ZLLVLND1"`), so a hash of an expression can never be presented as a hash of a declaration.

The point of the commitment is that *uncited declarations cost nothing*. A proof that cites `Nat.add_comm` opens one `DeclTyping` leaf and climbs one Merkle path; the other declarations of the library contribute zero rows. Subterms that the checker never needs to inspect, such as the body of a lemma used only by its type, travel as `OpaqueSubterm` handles: a hash and a type, which reflexivity and congruence steps can compare without unfolding.

#example-box("Citing one lemma from a large environment")[
  Suppose the environment holds $2^(14)$ leaves, so the tree has depth 14 and the depth byte of `EnvRoot` is `0x0e`. A theorem's derivation cites `Nat.add_comm` and `Nat.succ_le_succ`. The witness supplies two `DeclTyping` leaves and two 14-step authentication paths. Region `R_1` (`merkle_climb`) checks each path one level per row, region `R_2` (`merkle_open`) checks that the leaf at the bottom hashes to the claimed declaration, and region `R_0` (`zklean_root`) checks that the climb ends at the public `EnvRoot` with depth byte `0x0e`. The other 16,382 leaves of the environment never enter the proof. Citing a third lemma adds one more path, not one more library.
]

How an `EnvRoot` is built from a Lean export file matters, because the root is only as trustworthy as the declarations hashed into it. `zolean_export.rs` offers two loaders. The *trusted* loader (`from_trusted_lean_export`, with prefix variants that stop before a named declaration) checks only that every explicit axiom is one of `propext`, `Classical.choice`, or `Quot.sound`, and refuses `sorryAx`; it accepts the bodies of theorems, definitions, opaque constants, and inductive blocks as given. It is appropriate for a library whose export was produced by an honest Lean toolchain, such as the core prelude pinned by a project.

The *checked* loader (`from_untrusted_export_checked`) is for exports supplied by strangers. For each `#DEF`, `#THM`, and `#OPAQUE` it typechecks the value against the declared type in the preceding prefix and executes the resulting witness on `zklean_semvm`, at the all-zero universe instantiation. For each `#IND` it requires a safe, single-type, non-nested block and checks strict positivity of every constructor field and the shape of every constructor's result. A `#CTOR` is accepted only if its parent `#IND` was validated. For `#REC` the checked loader verifies only that the parent was validated and that the number of rules equals the number of constructors; it does not check the rules' right-hand sides. Recursor rules for user-submitted types are certified in circuit by the custom-inductive regions later in this chapter, so an untrusted export that needs a new inductive should submit it through that path.

Three invariants of the kernel hold regardless of the witness. The axiom whitelist `StdAxiomKind` has three constructors with closed canonical types, each of `piArity >= 2`; `sorryAx : ∀ α : Sort u, α` has `piArity = 1`, so it can never be registered under any whitelisted kind. Every certified level, expression, and derivation fact carries a rank, and every premise's rank must be less than its conclusion's, so a cyclic derivation in which `A` justifies `B` and `B` justifies `A` cannot be satisfied. Reflected runtime values are accepted only as closed applications of constructors registered in `EnvRoot` (`isCtorNF`), so an unreduced redex or a defined constant cannot pose as a value, and no `native_decide`-style trust extension is needed.

== A typechecker cut into regions

A flat circuit for a typechecker has one row layout wide enough for its most complicated rule. Every fact then pays for the widest rule, even a trivial "this variable has the type in the context" step. `sem_vm` instead runs *ragged regions*: each typing rule is its own small program, and a derivation fact is checked by whichever region implements its rule. `zklean_semvm.sembook` has 24 such regions (@tbl-zolean-regions). `R_0` through `R_16` implement the CIC kernel over the committed environment; `R_17` through `R_23` check user-declared inductive types.

#figure(
  kind: table,
  align(left, manual-table(
    (64pt, 128pt, 1fr),
    [*Region*], [*Name in the book*], [*What it checks*],
    [`R_0`], [`zklean_root`], [Public `EnvRoot`, goal hash, and bus port; the run's root.],
    [`R_1`–`R_2`], [`merkle_climb`, `merkle_open`], [Authentication paths into `EnvRoot` and the leaf at the bottom.],
    [`R_3`–`R_4`], [`bus_port_chain`, `build_table_tree`], [The `DRGLINK/BUS/v1` port chain; the in-proof table of certified objects.],
    [`R_5`], [`check_lvl`], [Universe level nodes.],
    [`R_6`–`R_7`], [`check_expr_leaf`, `check_expr_node`], [Expression leaves (`bvar`, `fvar`, `sort`, `const`) and interior nodes.],
    [`R_8`], [`check_cite_and_ctx`], [Citations into the environment and context lookups, including the canonical-universe-list path used by `CiteEnvCanon` facts.],
    [`R_9`], [`check_eq_struct`], [Structural equality of certified expressions.],
    [`R_10`], [`check_cong_subst_app`], [Congruence, substitution, application typing, and hash-equivalence (sub-rule 10).],
    [`R_11`], [`check_bind_iota`], [Binder rules and recursor $iota$-reduction.],
    [`R_12`–`R_13`], [`open_entry`, `get_premise`], [Opening a table entry; fetching a lower-ranked premise.],
    [`R_14`], [`check_nat_mul`], [Kernel `Nat` arithmetic on 64-bit literals.],
    [`R_15`], [`reflect_upgrade`], [The reflected upgrade-policy statement used by `MetaBushel`.],
    [`R_16`], [`check_lvl_list_eq`], [Equality of universe instantiation lists.],
    [`R_17`–`R_23`], [`ind_*`, `custom_ind_root`], [User-declared inductive blocks (see the custom-inductive section).],
  )),
  caption: [The 24 regions of `zklean_semvm.sembook`.],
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
    // Row 1: R_0..R_7 (environment, bus, syntax)
    let row1 = (
      ("R_0", "zklean_root", 0), ("R_1", "merkle_climb", 0), ("R_2", "merkle_open", 0),
      ("R_3", "bus_port_chain", 0), ("R_4", "build_table_tree", 0), ("R_5", "check_lvl", 1),
      ("R_6", "check_expr_leaf", 1), ("R_7", "check_expr_node", 1),
    )
    let y1 = 4.1
    for (i, r) in row1.enumerate() {
      rbox(0.35 + i * (bw + gap) + 0.85, y1, r.at(0), r.at(1), r.at(2))
    }
    // Row 2: R_8..R_16 (facts)
    let row2 = (
      ("R_8", "check_cite_and_ctx", 2), ("R_9", "check_eq_struct", 2), ("R_10", "check_cong_subst_app", 2),
      ("R_11", "check_bind_iota", 2), ("R_12", "open_entry", 2), ("R_13", "get_premise", 2),
      ("R_14", "check_nat_mul", 2), ("R_15", "reflect_upgrade", 2), ("R_16", "check_lvl_list_eq", 1),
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
    content((0.15, y1 + bh / 2), anchor: "west", text(size: 6.6pt, fill: luma(60))[env /\ syntax])
    content((7.9, y2 - 0.25), text(size: 6.8pt, style: "italic", fill: luma(65))[derivation facts: each row opens lower-ranked premises through #dm("R_12") and #dm("R_13")])
    content((7.9, y3 - 0.32), text(size: 6.8pt, style: "italic", fill: luma(65))[custom block: levels, positivity, constructors, minors, recursor, fold, new root])
    // Arrow from R_23 up to R_0 (new EnvRoot)
    let xr23 = x3 + 6 * (bw + 0.3) + bw
    let xr0 = 0.35 + 0.85
    line((xr23 + 0.05, y3 + bh / 2), (15.55, y3 + bh / 2), (15.55, y1 + bh + 0.3), (xr0 + bw / 2, y1 + bh + 0.3), (xr0 + bw / 2, y1 + bh + 0.02),
      stroke: (paint: rgb("#5b3a7a"), thickness: 0.7pt, dash: "dashed"), mark: (end: ">", fill: rgb("#5b3a7a"), scale: 0.6))
    content((8.0, y1 + bh + 0.48), text(size: 6.8pt, fill: rgb("#5b3a7a"))[extended #dm("EnvRoot") (custom IDs $>= 2^(48)$)])
  }),
  caption: [The 24 regions of `zklean_semvm.sembook`. Rows 1 and 2 are the kernel over a committed environment; row 3 is the custom-inductive pipeline whose final region folds a validated block into an extended environment root.],
) <fig-zolean-regions>

Ragged regions put each boundary condition in one place, and three of those boundaries were found wrong in adversarial review and are now fixed and pinned by theorems.

#counterexample-box(
  "Three region boundaries that admitted forgeries",
  [In `R_6`, a de Bruijn index was checked for closedness by computing `index + 1` in 64-bit arithmetic, so `bvar (2^64 - 1)` wrapped to zero and was certified as a closed term. The region now requires `index < 65535` for `bvar` and `index < 0xFFFFFFFF` for `fvar` before the increment (`zlCheckExprLeafSrc_index_bounds`). In `R_14`, a 64-bit `Nat.mul` checked only the low bit of the high product word, so an overflowing product such as $2^(63) dot 4$, whose high word is `2`, passed as zero; the region now requires all 64 bits of `prodHi` to be zero, and negative tests cover $2^(63) dot 4$, $2^(63) dot 2$, and the square of `u64::MAX` (`zlCheckNatMulSrc_eval_sound`). In `R_10`, the hash-equivalence sub-rule compared two nodes' stored hashes without always opening the left node, so an unopened cell relocated to a matching hash could pass; the region now opens both sides unconditionally before comparing.],
  src: "PanZk/ZkLean/ZkLeanStructuralSound.lean · PanZk/ZkLean/SemVmBookLeafBounds.lean",
)

=== The HOL bridge

Some upgrade policies are stated and proved in a higher-order-logic fragment that is simpler than CIC. `zkhol_semvm.sembook` checks those with 12 regions (`hol_root`, `merkle_climb`, `merkle_open`, `hol_build_tree`, `hol_node`, `hol_sort`, `hol_memo`, `hol_step`, `hol_eq_parts`, `hol_env_entry`, `hol_env_sort`, `hol_bus_port_chain`), and it hides which inference rules a proof used. It replaced an unrolled circuit, `zkhol_upgrade.slbc`, of `7.97 MB`; the current books are `572,463 B` (`zkhol_semvm.sembook`) and `931,547 B` (`zklean_semvm.sembook`). A proposition proved in HOL is exported on a `48 B` `DRGLINK/BUS/v1` port with schema `ZOLEAN_PROP_BUS_SCHEMA = 0x5052_4F50_5631` (`"PROPV1"`), and a `.zolean` derivation imports it as a hypothesis. The import is sound in the sense of `modusPonens_busLink48_sound_on`: if the HOL book proved `P` and the CIC book proved `P -> Q` with `P` taken from the bus, then the linked pair proves `Q`.

== Universe levels in two machine words

Lean definitions can be universe-polymorphic: `List.{u} : Type u -> Type u` works at every universe `u`. The kernel must therefore decide inequalities such as `Level.leq (max u 1) (succ u)` *for every assignment* of natural numbers to the parameters. A symbolic decision procedure branches on the shape of both levels, and a circuit pays for every branch it might take. Enumerating assignments is hopeless, since there are infinitely many.

The escape is that the only operator that inspects its arguments is `imax`, and it only asks whether its second argument is zero (#link(<appD-cic>)[Appendix D.1]). Once we know which parameters are zero, every level is a maximum of terms of the form "parameter plus constant" and "constant", and those compare coordinate-wise. With at most three parameters there are $2^3 = 8$ *zero-sets*. For each zero-set $m$ (bit $p$ set means parameter $p$ is zero), the level is summarized by a tuple $chevron.l hat(c), k_0, k_1, k_2 chevron.r$: $hat(c)$ is the level's value when the zeroed parameters are `0` and the others are `1`, and $k_p$ is `0` if parameter $p$ does not occur and otherwise records a term $sigma_p + k_p - 1$. The level's value is then $max(hat(c), max_p (sigma_p + k_p - 1))$. Coordinates that a zero-set forces to zero are dropped, which leaves exactly 20 coordinates across the eight tuples: 1 for the all-zero set, 2 for each set with one live parameter, 3 for each set with two, and 4 for the set with none zeroed.

Each coordinate is a 6-bit lane, and twenty lanes fit in two 64-bit words with four spare bits each, `Swar128 = (nfLo, nfHi)`. The packing is fixed: `nfLo` holds, from lane 0, the coordinates of zero-sets 7, 6, 5, 3, and 4, and `nfHi` holds those of zero-sets 2, 1, and 0. Lane 0 is the level's value when every parameter is zero, so `Level.isNeverZero` is one test, `(nfLo & 0x3F) != 0`, and `Level.isZero` is `(nfLo | nfHi) == 0`.

Comparing two levels is now twenty independent unsigned comparisons of 6-bit lanes, and those can run in parallel inside one subtraction if no lane borrows from its neighbour. `swarEvenLeq` compares the five even lanes of a word at once (@fig-swar64-layout). It sets a guard bit just above each even lane in the subtrahend's operand, subtracts, and checks that every guard bit survived:
$ "swarEvenLeq"(a_E, b_E) := (((b_E | "borrowGuard60") - a_E) \& "borrowGuard60") = "borrowGuard60", $
with `evenMask60 = 0x003F_03F0_3F03_F03F` selecting lanes 0, 2, 4, 6, 8 and `borrowGuard60 = 0x0040_0400_4004_0040` setting bits 6, 18, 30, 42, 54. Each lane computes $(64 + b_i) - a_i$, which lies in $[1, 127]$, so it never borrows past its own guard bit, and the guard bit stays set exactly when $a_i <= b_i$. The odd lanes are compared the same way after a 6-bit shift. Two words, two halves each: four subtractions decide `Level.leq` for every assignment of up to three parameters (`level_leq_iff_swar128Leq`, under the side conditions that the parameters are among the first three and that the level's value at all-ones is below 64, so no lane overflows).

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
      One 64-bit half-word during `swarEvenLeq`: five even 6-bit lanes, a guard bit in the low bit of each odd slot, four zero pad bits.
    ]),
  ),
  caption: [Bit layout of a `Swar128` half-word during `swarEvenLeq`. The odd slots double as borrow guards, so five unsigned comparisons share one 64-bit subtraction.],
) <fig-swar64-layout>

#example-box([Deciding `max u 1 <= succ u` in four subtractions])[
  Take `u` as parameter 0 and let a second parameter `v` exist but not occur. For `max u 1`: in every zero-set where `u` is zeroed the value is the constant `1`, giving $chevron.l 1, 0, 0, 0 chevron.r$; where `u` is live, `max u 1 = u` because a live parameter is at least `1`, giving $chevron.l 1, 1, 0, 0 chevron.r$. For `succ u`, the zeroed sets give $chevron.l 1, 0, 0, 0 chevron.r$ and the live sets give $chevron.l 2, 2, 0, 0 chevron.r$, since `succ` adds one to $hat(c)$ and to every non-zero $k_p$.

  Packing the lanes (lane 0 first) gives `nfLo = [1,1,1,1,0,1,0,1,1,0]` = `0x1040040041041` for `max u 1` and `[1,2,2,1,0,1,0,2,2,0]` = `0x2080040042081` for `succ u`. The even lanes of the first are $a_E$ = `0x1000000001001` and of the second $b_E$ = `0x2000000002001`. Setting guards gives $b_E | "borrowGuard60"$ = `0x42040040042041`; subtracting $a_E$ gives `0x41040040041040`, whose lanes are `64, 65, 64, 64, 65`. Masking with the guard pattern returns `0x40040040040040`, equal to `borrowGuard60`, so all five even lanes satisfy $a_i <= b_i$. The odd lanes and both halves of `nfHi` pass the same way, and `swar128Leq` returns `true`.

  The reverse comparison `succ u <= max u 1` fails in every lane where `succ u` holds a `2` and `max u 1` a `1`, lanes 1, 2, 7, and 8 of `nfLo` among them. In the odd-lane subtraction, lane 1 computes $(64 + 1) - 2 = 63$, its guard bit clears (as does lane 7's), the masked odd-lane result is `0x40000040040000` instead of `borrowGuard60`, and the check returns `false` without any branch.
]

== User-declared inductive types

A Lean development that defines its own data types—an escrow state machine, a protocol message type, a tree—needs the kernel to accept those definitions. The kernel's checks for an inductive declaration are where Lean's soundness is most delicate (#link(<appD-positivity>)[Appendix D.2]): a negative occurrence proves `False`, a universe bump smuggles a large type into a small universe, large elimination from a two-constructor `Prop` proves `0 = 1`, and a wrong recursor rule makes the system compute nonsense. Regions `R_17` to `R_23` perform those checks on a submitted block, using the expression and level certificates the kernel regions have already authenticated, so the block's syntax is never re-hashed.

Identity comes first. Custom constants receive identifiers at or above `customIndConstIdBase = 2^48`, so a submitted block cannot shadow a constant already in the base `EnvRoot`, which all live below that line. Within the custom range, `R_18` forbids any reference from a constructor to a constant whose identifier is at or above the block's own `indId`, and forbids `OpaqueSubterm` handles in constructor types altogether. Later blocks may therefore build on earlier verified blocks, whose identifiers are smaller, but a block cannot refer forward to one that has not been checked, and it cannot hide part of a constructor's type behind an unopened hash. `R_23` checks `customIndConstIdBase <= indId < recId` and allows at most four recursor instantiations per block.

Strict positivity (`R_18`) is a single pass over each constructor field with fuel equal to the field's $Pi$-arity, so its cost is linear in the size of the field type. It requires every occurrence of the inductive being defined to appear only as the final codomain of a field, never to the left of an arrow, and never inside an alias that would hide such an occurrence. Universe checks (`R_17`) apply `swar128Leq` to each constructor field's sort against the inductive's result sort whenever that result sort can be non-zero, so a field of type `Type 1` inside an inductive declared in `Type 0` is rejected. The `Prop` elimination guard computes `swarSmallOnlyOf`, proved equal to Lean's `smallOnlyOf`. It allows a `Prop` inductive to eliminate into arbitrary sorts only if it has no constructors, or one constructor whose fields all lie in `Prop` or appear as indices of the result. `R_21` enforces it as a hard constraint: if the block is small-only, the recursor's motive universe must be zero. Finally the checker synthesizes the canonical recursor, with parameters, motive, minor premises, indices, and major premise in that order, and `R_20` and `R_21` check that every `RecRule` right-hand side is exactly the $iota$-reduction the recursor must perform (`recursorSynth_iota_sound`). `R_22` folds the accepted declarations into a Merkle tree and `R_23` produces the extended root.

#example-box([Submitting a custom `MyNat` and computing with it])[
  The end-to-end custom-inductive test submits four blocks. One is `CustomMyNat` with constructors `zero : CustomMyNat` and `succ : CustomMyNat -> CustomMyNat`, living in `Type` with no universe parameters. Its constant identifiers are allocated above $2^(48)$, with the recursor's identifier above the type's.

  `R_17` compares the sort of `succ`'s single field, `Type`, with the result sort `Type`: both levels have the constant normal form whose every lane holds the same value, so `swar128Leq` passes. `R_18` walks the field type `CustomMyNat`: the inductive appears as the whole field, which is the codomain position, so positivity passes; no constant at or above `indId` other than the type itself occurs. `R_19` checks that both constructors return `CustomMyNat` applied to the block's parameters (none here). The type is not a `Prop`, so the elimination guard places no restriction on the motive.

  The synthesized recursor has the type
  ```lean
  CustomMyNat.rec : (motive : CustomMyNat → Sort u) → motive zero →
    ((n : CustomMyNat) → motive n → motive (succ n)) → (t : CustomMyNat) → motive t
  ```
  and `R_20`/`R_21` check its two rules: applied to `zero` it returns the first minor premise, and applied to `succ n` it returns the second minor premise applied to `n` and the recursive call on `n`. With the block folded into the environment, the test's theorem about `double (succ (succ zero))` checks by $delta$-unfolding `double` and one $iota$-step per constructor of the argument, all in the ordinary kernel regions. The same test also submits a parameterized `CustomBox (α)`, a one-constructor `CustomPropUnit : Prop` that is permitted large elimination, and an escrow state type with an $iota$-computed theorem.
]

#spec-card(
  "Custom inductive blocks (R_17..R_23)",
  tag: "Swar128 · customIndConstIdBase = 2^48",
  purpose: [Admit user-declared, universe-polymorphic inductive types with their constructors and canonical recursors into an extended `EnvRoot`, in zero knowledge and without re-hashing syntax.],
  inputs: [Authenticated expression and level certificate pointers; `indId >= 2^48`; `Swar128` normal forms; constructor list; recursor rules.],
  outputs: [Merkle fold of the accepted declarations (`R_22`) and the extended root (`R_23`).],
  law: [`level_leq_iff_swar128Leq`; strict positivity soundness; `swarSmallOnlyOf = smallOnlyOf` with the motive-universe guard; `recursorSynth_iota_sound`; references only to identifiers below `indId`.],
  refusals: [Negative or aliased recursive occurrences, `OpaqueSubterm` in a constructor type, forward references, a field sort above the result sort, large elimination from a small-only `Prop`, a recursor rule that differs from the canonical $iota$-reduction, more than four recursor instantiations.],
  proof: [PanZk/ZkLean/InductiveKernelCheck.lean · PanZk/ZkLean/ZkLeanInductiveSound.lean · zolean_export.rs (custom inductive end-to-end test)],
)

== Witness compression

The host turns a Lean export into a witness: a ranked DAG of facts, each naming its rule and its premises. `zolean_export.rs` parses the standard `lean4export` text format (`#NS`, `#NI`, `#U*`, `#E*`, `#AX`, `#DEF`, `#THM`, `#IND`, `#CTOR`, `#REC`, `#RR`) and a search-free derivation compiler memoizes every sub-derivation. None of this is trusted. Soundness rests only on the `zklean_semvm.sembook` binary, identified by its `48 B` digest pin, so the host may transform the witness in any way that still checks.

That freedom is what `ProofCompiler` uses. The first path (called Half B in the code) keeps the book, `EnvRoot`, and the goal hash unchanged and shrinks the witness alone. It hash-conses structurally equal subterms so that each is certified once. It then applies `CertCut`, which replaces chains of `Nat.add` and `Nat.mul` unfoldings with single `R_14` steps backed by a proved equivalence, and replaces closed sub-proofs with citations into the environment or hypotheses imported from the bus. A scaffolding pass removes redundant conversions, symmetries, transitivities, and congruences that the kernel would accept but does not need. Up to four rounds of `quotientPropDag` then exploit proof irrelevance: any two proofs of the same proposition are interchangeable, so each `Prop`-valued sub-DAG is replaced by its cheapest equivalent. A final reachability pass discards facts the goal no longer depends on. The test suite requires at least a 3× reduction in total rows without `CertCut`, and at least 8× fewer facts and 5× fewer rows with it.

#pseudocode("ProofCompiler universal path (Half B)")[
  fn compile(dag, env\_root, goal):\
  #h(1.2em);dag = hash\_cons(dag)              \/\/ one certificate per distinct subterm\
  #h(1.2em);dag = cert\_cut(dag)                \/\/ Nat chains -> single R\_14 rows; closed lemmas -> cite\
  #h(1.2em);dag = elim\_scaffolding(dag)        \/\/ drop TyConv\/Symm\/Trans\/CongApp detours\
  #h(1.2em);repeat up to 4 times:\
  #h(2.4em);dag = quotient\_prop\_dag(dag)      \/\/ proof irrelevance: cheapest proof per Prop\
  #h(1.2em);dag = prune\_unreachable(dag, goal)\
  #h(1.2em);assert book\_digest, env\_root, goal unchanged\
  #h(1.2em);return dag
]

The second path (Half A, `OneTimeFutamuraBridge`) is a first Futamura projection. A policy that is checked over and over, such as the upgrade policy of a popular `MetaBushel`, does not need a general typechecker each time. The policy is specialized once into a small dedicated `SemVmBook`; the upgrade policy book is `44` `WordAnd` rows with no integer multiplications. A one-time `.zolean` proof then establishes, across `DRGLINK/BUS/v1`, that the specialized book's acceptance implies the policy theorem (`FastCheckOk -> Goal`). Every later upgrade runs only the 44-row book and inherits the general kernel's guarantee through the bus link.

== Reflective tactic engines

Some proofs are mostly search: a SAT refutation of a bit-blasted statement, a linear-arithmetic infeasibility, a polynomial identity, a chain of equalities. Lean's `decide`-style tactics produce enormous CIC terms for such proofs, and replaying those terms through the kernel regions would cost far more than checking a compact certificate directly. `reflective_tactics.sembook` checks four kinds of certificate natively and exports the resulting proposition across `R_11` (`bus_export`) with schema `PROPV1`, where the kernel imports it as a hypothesis (@fig-zolean-tactic-arch). The book has 15 regions: `reflective_root`, `lrat_root`, `rup_assign`, `rup_clause_scan`, `lrat_rup`, `farkas_lia`, `farkas_col`, `pac_grobner`, `pac_merge`, `pac_crt4_horner`, `cc_node`, `bus_export`, `stmt_fold`, `pac_merge_driver`, and `pac_crt4_sum`.

=== SAT refutations with generation stamps

An LRAT certificate (#link(<appD-lrat-rup>)[Appendix D.3]) proves a CNF unsatisfiable by a sequence of clauses, each justified by reverse unit propagation: assume the clause false, propagate through listed earlier clauses, and reach a conflict. The obvious implementation keeps an assignment array and clears it between steps. In a circuit, mutable memory that must be reset is expensive, and hashing the assignment to authenticate it is worse. The LRAT region keeps no mutable state. Each assignment entry is a `RupAssignMeta` word packing a 24-bit step identifier, a 24-bit variable, a sign bit, and a 2-bit justification kind. An entry counts only if its step identifier matches the current step, so "clearing" the assignment is just incrementing the step counter, and lookups use keyed table reads with no hashing.

The benchmark statement `∀ x : UInt64, u64_roundtrip x` says that unpacking a 64-bit integer into eight little-endian bytes and repacking them returns the original. Bit-blasted, its negation is a CNF of `258` variables and `643` clauses: two unit clauses, ten gate clauses for each of the 64 output bits, and one large disjunction asserting that some bit differs. The LRAT refutation of that CNF, checked in `lrat_rup` and exported on the bus, proves the universally quantified statement over all $2^(64)$ inputs.

=== Linear arithmetic, polynomial identities, and congruence closure

`R_farkas_lia` checks Farkas certificates for integer linear infeasibility: a non-negative combination of the hypotheses whose left-hand side cancels and whose right-hand side is a negative constant. Coefficients are `SignedCoeff` words, a sign bit and a 31-bit magnitude, and every multiplication checks that its high word is zero, the same discipline as the `R_14` fix above.

`R_pac_grobner` checks that a polynomial lies in an ideal by verifying an explicit identity $p = sum_i c_i g_i$ over $ZZ[x_0, ..., x_3]$. Its first mode computes both sides exactly as sorted sparse coefficient lists and merges them. That mode is exact but its cost grows with the number of monomials. The second mode evaluates both sides at `max_deg + 1` distinct points modulo four primes, $2^(61) - 1$, $2^(61) - 31$, $2^(61) - 45$, and $2^(61) - 229$, using Horner's rule. After the four variables are substituted into a single variable $t$, two univariate polynomials of degree at most `max_deg` that agree at `max_deg + 1` points are identical, and a bound on the coefficients' $ell_1$ norm below the product of the four primes (which exceeds $2^(243)$) guarantees that the residues determine the integer coefficients uniquely. The host first verifies the identity exactly over $ZZ[t]$ and derives the evaluation points from a `ts12` Fiat–Shamir chain in $[0, 2^(15))$, so the prover cannot choose them.

`R_cc_node` checks congruence-closure certificates for chains of equalities between applications. The certificate is a union-find forest: each node points to a parent whose `ccRank` is lower, so the forest has no cycles and every path to a root terminates. No hashing is needed, because the nodes are already certified expressions.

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
        `R_0`–`R_16`: CIC over `EnvRoot`\
        `R_17`–`R_23`: custom inductives\
        bus hypotheses, modus ponens
      ]
    ],
    node((2, 1), fill: rgb("#f3f7ee"), inset: 5.5pt, corner-radius: 4pt, width: 136pt)[
      #set par(justify: false, leading: 0.42em)
      *Hiding `ZKU1` receipt*\
      #text(size: 7.1pt)[goal holds under `EnvRoot`;\ no proof term revealed]
    ],
    edge((0, 0), (2, 0), "->", label: text(size: 7.0pt)[ranked DAG witness]),
    edge((0, 1), (1, 1), "->"),
    edge((1, 1), (2, 0), "->", stroke: 0.85pt + rgb("#7a4b1e")),
    edge((2, 0), (2, 1), "->", stroke: 0.85pt + rgb("#2f6b3c"), label-side: right, label: text(size: 7.0pt, fill: rgb("#2f6b3c"))[`ZKU1`]),
  ),
  caption: [`.zolean` verification pipeline. Untrusted export derivations, custom inductive blocks, and reflective-tactic certificates are linked across `DRGLINK/BUS/v1` into the pinned 24-region kernel book.],
) <fig-zolean-tactic-arch>

#spec-card(
  "Reflective tactic book",
  tag: "reflective_tactics.sembook · PROPV1",
  purpose: [Check SAT, linear-arithmetic, polynomial-ideal, and congruence certificates natively and export the proved proposition to the kernel.],
  inputs: [LRAT step list with `RupAssignMeta` stamps; Farkas multipliers as `SignedCoeff`; ideal cofactors with mode 0 (sparse merge) or mode 1 (CRT4 Horner); ranked union-find forest.],
  outputs: [A `48 B` bus commitment to the proved statement under schema `PROPV1`.],
  law: [`lratRupBook_sound`, `lratRupBook_u64_roundtrip_forall_sound`, `farkasLiaBook_sound`, `pacMergeBook_sound`, `pacCrt4Book_sound`, `ccBook_sound`, `ccBook_defEq_sound`.],
  refusals: [Stale or forged stamps, non-conflicting RUP step, Farkas product overflow, CRT $ell_1$ bound violation, non-descending `ccRank`.],
  proof: [PanZk/ZkLean/ReflectiveTacticBooks.lean · PanZk/ZkLean/ReflectiveTacticLratU64.lean · reflective_tactics.rs],
)

== Measured latency

The repository's reproducible benchmark (`examples/zklean_reproducible_bench.rs`) proves each workload at the `Standard128` profile with hiding `ZKU1` and no synthetic environment axioms, and prints prove and verify times. The table records one run; the benchmark prints its numbers rather than storing them, so a reader should rerun it rather than treat these as fixed.

#manual-table(
  (180pt, 64pt, 64pt, 1fr),
  [*Workload (`Standard128`, hiding `ZKU1`)*], [*Prove*], [*Verify*], [*Regions exercised*],
  [`one_add_one` (exported CIC theorem)], [`1.72 s`], [`21.5 ms`], [`zklean_semvm.sembook`, `R_0`–`R_16`],
  [`∀ x : UInt64, u64_roundtrip x`, standalone], [`0.83 s`], [—], [`lrat_rup` in `reflective_tactics.sembook`],
  [`∀ x : UInt64, u64_roundtrip x`, linked], [`1.59 s`], [`25.1 ms`], [`lrat_rup` $->$ `PROPV1` $->$ `zklean_semvm`],
  [Custom inductive block], [`615 ms`], [`23.8 ms`], [`zklean_semvm.sembook`, `R_17`–`R_23`],
)

The verify column is what a chain program or remote peer pays. It is tens of milliseconds whether the theorem was a one-line arithmetic fact, a SAT refutation over all 64-bit integers, or a new inductive type, because the receipt's size depends on the book and not on the library the proof drew from.
