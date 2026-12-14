#import "_style.typ": *
#import "_diagrams.typ": *

= Foundations of dependent type checking, SAT certificates, and exact numerics <app-cic-numerics>

Three specialized areas underpin `.zolean` (Chapter 7), `reflective_tactics.sembook`, verifiable machine learning, and real-time physics (Chapter 11): the type theory of Lean 4's Calculus of Inductive Constructions (CIC), checkable SAT unsatisfiability certificates (`LRAT`/`RUP`), and bit-exact floating-point and contact mechanics arithmetic. This appendix introduces each from first principles with concrete counterexamples and small hand-checkable traces.

== The Calculus of Inductive Constructions and universe arithmetic <appD-cic>

Lean 4's kernel implements the *Calculus of Inductive Constructions (CIC)* (`[MU21]`): a dependently typed lambda calculus in which propositions are types (`P : Prop`) and proofs are programs (`h : P`) inhabiting those types (the Curry–Howard correspondence). Checking a mathematical proof therefore reduces to running one small, deterministic *typechecker* over a proof term—no search, no heuristics, and no theorem-proving tactics appear inside the kernel.

Four core constructs form the expression language checked by `.zolean`'s `R_0..R_16`:
- *Universes (`Sort u`):* Every type itself has a type. To avoid Russell's paradox (`Type : Type` proves `False`), types sit in a stratified hierarchy: `Prop = Sort 0`, `Type 0 = Sort 1`, `Type 1 = Sort 2`, and in general `Type u = Sort (u + 1)`.
- *Dependent products (`∀ x : A, B x` or `Π x : A, B x`):* Functions whose return type `B x` may depend on the input value `x`. When `x` does not appear in `B`, this specializes to ordinary function space `A -> B` (and logical implication).
- *Abstraction and application:* `fun x : A => body` introduces a function; `f a` applies `f : Π x : A, B x` to `a : A`, yielding type `B[a / x]`.
- *Definitional equality (`DefEq`):* Two types are interchangeable during typechecking if they reduce to the same term under $beta$-reduction (`(fun x => e) a ~> e[a/x]`), $delta$-unfolding (expanding definitions), $iota$-reduction (evaluating recursors on constructors), and $zeta$-reduction (`let` substitution).

=== Impredicative `imax` and universe polymorphism

A function type `Π x : A, B x` where `A : Sort u` and `B x : Sort v` lives in universe `Sort (imax u v)`, where the *impredicative maximum* operator is defined by
$ "imax"(u, v) = cases(0 &"if" v = 0, max(u, v) &"if" v > 0). $
Why `imax` instead of plain `max`? Suppose `P : Type 0 -> Prop` is a predicate over all types (so `A = Type 0 : Sort 2`, `v = 0`). Because `v = 0`, `imax 2 0 = 0`, keeping `∀ α : Type 0, P α` inside `Prop = Sort 0`! That impredicativity allows higher-order logic inside `Prop` while preventing larger `Type` universes from collapsing into smaller `Type` universes when `v > 0`.

When a theorem or inductive type is *universe-polymorphic* over parameters $u_1, ..., u_k$, the kernel must verify inequalities `Level.leq u v` across *all* assignments of $u_1, ..., u_k in NN$. Notice that `imax` only branches on whether a parameter is `0` or `> 0`: for $k <= 3$ parameters, there are just $2^3 = 8$ zero-subsets! `.zolean`'s `Swar128` representation (Chapter 7) evaluates the normal form of `u` and `v` across all zero-sets into `20 × 6`-bit packed lanes so `Level.leq u v` executes as a single loop-free, branch-free subtraction with borrow guards.

#example-box("Branchless Swar128 borrow-guard comparison across packed 6-bit lanes")[
  To see how `swarEvenLeq` compares five 6-bit lanes in one integer subtraction with zero inter-lane borrow, illustrate two even lanes packed into bits `0..5` (lane 0) and `12..17` (lane 2), with guard bits at bit `6` and bit `18` (`guardMask = 0x040040`, setting value `64` immediately above each lane):
  - *Passing comparison `a = [5, 10] <= b = [9, 12]` (`a = 0x00a005`, `b = 0x00c009`):*
    Setting guards gives `b | guardMask = 0x04c049`. Subtracting `a` yields lane 0 = $(64 + 9) - 5 = 68 = "0x44"$ (bit 6 stays `1`!) and lane 2 = $(64 + 12) - 10 = 66 = "0x42"$ (bit 18 stays `1`!). Masking with `guardMask` returns `0x040040 == guardMask` $->$ `true`.
  - *Failing comparison `a = [5, 14]` vs. `b = [9, 10]` (`a = 0x00e005`, `b = 0x00a009`):*
    `b | guardMask = 0x04a049`. Subtracting `a` yields `0x03c044`: lane 0 computes `68` (guard bit 6 = `1`, `5 <= 9`), while lane 2 computes $(64 + 10) - 14 = 60 = "0x3c"$ (consuming its guard bit so bit 18 flips to `0`, yet never borrowing out of bit 18 into any higher lane!). Masking with `guardMask` gives `0x000040 != 0x040040` $->$ `false`, catching the violation in one straight-line instruction.
]

== Strict positivity, Prop elimination, and recursor iota-reduction <appD-positivity>

Adding user-defined `inductive` data types (`Nat`, `List`, `Eq`, or protocol state machines) gives CIC expressive power, yet two subtle restrictions are mandatory to keep the logic consistent. Both are enforced directly in `.zolean`'s custom-inductive regions `R_17..R_23` (Chapter 7).

=== Why non-positive inductives prove `False`

An inductive type `I` is *strictly positive* if every recursive mention of `I` inside the arguments of its constructors occurs only to the *right* of function arrows (never as the input domain of an arrow, such as `(I -> False) -> I`). Dropping strict positivity immediately turns the typechecker into an inconsistent system that proves `False` in six lines:

#example-box("Six-line proof of False from a negative inductive type")[
  Suppose the kernel permitted the following non-positive declaration, where `Bad` sits to the *left* of an arrow inside `Bad.mk`:
  ```lean
  inductive Bad : Prop
    | mk : (Bad → False) → Bad

  def selfApply (b : Bad) : False :=
    match b with
    | Bad.mk f => f b

  def omega : Bad := Bad.mk selfApply
  theorem absurd : False := selfApply omega
  ```
  Every line typechecks cleanly without a single axiom! Trace what happens when you unfold `absurd` via recursor $iota$-reduction:
  $ "selfApply" ("Bad.mk" "selfApply") arrow.r.bar_iota "selfApply" ("Bad.mk" "selfApply") arrow.r.bar_iota dots $
  The term reduces to itself forever (Curry's paradox, mirroring untyped lambda calculus's $Omega = (lambda x. thick x x)(lambda x. thick x x)$), inhabiting `False` with an infinite loop! That is why `.zolean` regions `R_18..R_19` (`checkStrictPosFuel`) check that every recursive occurrence of `I` lies to the right of arrows—and also block hiding `I` inside an alias definition (`Hide Bad`) or an unopened `OpaqueSubterm`.
]

=== Why multi-constructor `Prop` types cannot eliminate into `Type u`

In Lean 4, `Prop` satisfies *Proof Irrelevance*: any two proofs `h1, h2 : P` of the same proposition `P : Prop` are definitionally equal (`h1 = h2`). Proof irrelevance is essential for mathematical ergonomics and lets `.zolean`'s `ProofCompiler` quotient `Prop`-irrelevant sub-DAGs to minimum cost (`quotientPropDag`). Combining proof irrelevance with unrestricted *large elimination* (pattern-matching a `Prop` value to compute a `Type 0` value such as a `Nat`), however, immediately proves `0 = 1`:

#example-box("Five-line proof of 0 = 1 from unrestricted Prop large elimination")[
  Suppose `PBool : Prop` had two constructors (`ptrue` and `pfalse`) and the kernel allowed eliminating `PBool` into `Nat : Type 0`:
  ```lean
  inductive PBool : Prop | ptrue | pfalse
  def toNat : PBool → Nat | .ptrue => 0 | .pfalse => 1
  -- By Proof Irrelevance in Prop, all proofs of PBool are equal:
  theorem p_eq : PBool.ptrue = PBool.pfalse := rfl
  theorem zero_eq_one : (0 : Nat) = 1 := congrArg toNat p_eq
  ```
  Evaluating `toNat PBool.ptrue` gives `0` while `toNat PBool.pfalse` gives `1`, contradicting `PBool.ptrue = PBool.pfalse`!
]

Lean 4 and `.zolean`'s `smallOnlyOf` rule (`R_21`) therefore allow a `Prop` inductive to eliminate into `Type u` *only* when it cannot distinguish two distinct proofs: either it has `0` constructors (such as `False`, where elimination holds vacuously) or it has `1` constructor whose every non-index field also lives in `Prop` (such as `Eq`, `And`, or well-founded `Acc`). Any multi-constructor `Prop` (such as `Or` or `Exists`) is restricted to `smallOnly = true` and may eliminate only into `Prop`.

=== Recursor $iota$-reduction synthesis

Once an inductive type passes positivity, universe bounds, and the `Prop` elimination gate (@fig-appD-ind-gate), the kernel generates its canonical recursor `I.rec` taking `(params, motive, minors, indices, major)` together with one $iota$-reduction rule (`RecRule`) per constructor `c_j`: applying `I.rec` to a constructor application `c_j args` reduces directly to the corresponding minor premise `minor_j` applied to `args` and the recursive calls on any recursive fields (`recursorSynth_iota_sound`).

#example-box([Tracing $iota$-reduction on `Nat.rec` to compute `1 + 1 = 2`])[
  In Lean 4's kernel, natural numbers are an inductive type with two constructors (`zero : Nat` and `succ : Nat -> Nat`), and addition is defined via the recursor `Nat.rec`:
  - `Nat.rec m z s Nat.zero` $arrow.r.bar_iota$ `z`
  - `Nat.rec m z s (Nat.succ k)` $arrow.r.bar_iota$ `s k (Nat.rec m z s k)`

  Define `add a b := Nat.rec (fun _ => Nat) a (fun _ ih => Nat.succ ih) b`. Evaluating `add 1 1` (where `1 = Nat.succ Nat.zero`) fires two $iota$-reductions:
  1. `Nat.rec ... 1 s (Nat.succ Nat.zero)` $arrow.r.bar_iota$ `Nat.succ (Nat.rec ... 1 s Nat.zero)`
  2. `Nat.succ (Nat.rec ... 1 s Nat.zero)` $arrow.r.bar_iota$ `Nat.succ 1 = 2`.
  Hence `rfl : add 1 1 = 2` checks purely by $delta$-unfolding and $iota$-reduction—with zero built-in integer arithmetic axioms in the core kernel! For large 64-bit numbers, `.zolean`'s `CertCut` reflection pass (Chapter 7) accelerates these chains into single-row `R_14` steps backed by a proved equivalence theorem.
]

#figure(
  diagram(
    spacing: (14pt, 14pt),
    node-stroke: 0.7pt + luma(60),
    edge-stroke: 0.8pt + rgb("#1f4e78"),
    node((0, 0), fill: rgb("#eaf0f6"), inset: 5.5pt, corner-radius: 4pt, width: 102pt)[
      #set par(justify: false, leading: 0.42em)
      *1. Positivity*\
      #text(size: 7.0pt)[`R_18..R_19`: $I$ only right\ of arrows; no aliases]
    ],
    node((1, 0), fill: rgb("#f5f8fc"), inset: 5.5pt, corner-radius: 4pt, width: 102pt)[
      #set par(justify: false, leading: 0.42em)
      *2. `Swar128` Levels*\
      #text(size: 7.0pt)[`R_17`: `swar128Leq`\ across all `imax` sets]
    ],
    node((2, 0), fill: rgb("#fdf8f2"), inset: 5.5pt, corner-radius: 4pt, width: 104pt)[
      #set par(justify: false, leading: 0.42em)
      *3. `Prop` Gate*\
      #text(size: 7.0pt)[`R_21`: `smallOnlyOf`\ blocks `0 = 1` elim]
    ],
    node((3, 0), fill: rgb("#f3faf4"), inset: 5.5pt, corner-radius: 4pt, width: 102pt)[
      #set par(justify: false, leading: 0.42em)
      *4. `I.rec` & $iota$-Rules*\
      #text(size: 7.0pt)[`R_20, R_22..R_23`:\ emit `RecRule` + root]
    ],
    edge((0, 0), (1, 0), "->"),
    edge((1, 0), (2, 0), "->"),
    edge((2, 0), (3, 0), "->"),
    node((0, 1), fill: rgb("#fcf6f6"), inset: 4.5pt, corner-radius: 4pt, width: 102pt)[
      #set par(justify: false)
      #align(center, text(size: 6.8pt, fill: rgb("#8a2424"))[Reject `(Bad->False)->Bad`])
    ],
    node((1, 1), fill: rgb("#fcf6f6"), inset: 4.5pt, corner-radius: 4pt, width: 102pt)[
      #set par(justify: false)
      #align(center, text(size: 6.8pt, fill: rgb("#8a2424"))[Reject `Type 1` in `Type 0`])
    ],
    node((2, 1), fill: rgb("#fcf6f6"), inset: 4.5pt, corner-radius: 4pt, width: 104pt)[
      #set par(justify: false)
      #align(center, text(size: 6.8pt, fill: rgb("#8a2424"))[Trap large elim on `PBool`])
    ],
    edge((0, 0), (0, 1), "->", stroke: 0.7pt + rgb("#8a2424")),
    edge((1, 0), (1, 1), "->", stroke: 0.7pt + rgb("#8a2424")),
    edge((2, 0), (2, 1), "->", stroke: 0.7pt + rgb("#8a2424")),
  ),
  caption: [Acceptance pipeline for user-declared custom inductives in `.zolean` (`zklean_semvm.sembook` `R_17..R_23`). Each gate blocks a classical soundness paradox before synthesizing canonical recursor $iota$-reduction rules.],
) <fig-appD-ind-gate>

== Tseitin bitblasting and LRAT / Reverse Unit Propagation (RUP) <appD-lrat-rup>

Suppose we want to prove a bitvector theorem such as `∀ x : UInt64, u64_roundtrip x` (Chapter 7). Checking all $2^(64)$ inputs is impossible, and building a raw CIC term by hand is enormous. Instead, we *bitblast* the negated property (`∃ x, ¬ u64_roundtrip x`) into a Boolean formula in Conjunctive Normal Form (CNF—a conjunction of clauses, each a disjunction of literals $x_i$ or $not x_i$) using the *Tseitin transformation*: assign one fresh Boolean variable $t_g$ to the output of every logic gate and emit 3–4 tiny clauses encoding its truth table (for example, $t = a and b$ becomes $(not t or a) and (not t or b) and (t or not a or not b)$). The resulting CNF has size linear in the circuit and is *unsatisfiable* (UNSAT) if and only if the original universal theorem holds for all $2^(64)$ inputs!

#example-box("Tseitin bitblasting of y = (a AND b) XOR c into 7 linear CNF clauses")[
  Expanding a deep chain of `XOR` gates directly into CNF by distributivity blows up exponentially ($2^(n-1)$ clauses for an $n$-bit parity chain). Tseitin avoids blowup by introducing one helper variable $t_1$ for the `AND` gate ($t_1 <-> a and b$) and $t_2$ for the `XOR` gate ($t_2 <-> t_1 xor c$):
  - *Gate 1 ($t_1 <-> a and b$, 3 clauses):* $(not t_1 or a)$, $(not t_1 or b)$, $(t_1 or not a or not b)$.
  - *Gate 2 ($t_2 <-> t_1 xor c$, 4 clauses):* $(not t_2 or t_1 or c)$, $(not t_2 or not t_1 or not c)$, $(t_2 or not t_1 or c)$, $(t_2 or t_1 or not c)$.
  Only `7` clauses of width `<= 3` encode the entire 2-gate circuit, and asserting `y = 0` adds a single unit clause $(not t_2)$. Every 64-bit arithmetic identity bitblasts linearly at this exact rate of 3–4 clauses per gate.
]

Finding an UNSAT proof requires a complex CDCL SAT solver, yet *checking* an UNSAT proof is remarkably simple thanks to *Reverse Unit Propagation (RUP)* and *LRAT* (`[HKB17]`). A new clause $C = (ell_1 or ... or ell_k)$ is *RUP-implied* by the current clause database $cal(F)$ if assuming the negation of $C$—setting $not ell_1, ..., not ell_k$ true—triggers a chain of forced *unit propagations* (clauses with all literals falsified except one, forcing that last literal true) that ends in a *conflict* (a clause with every literal falsified). Because any satisfying assignment of $cal(F)$ that falsified $C$ would trigger the exact same contradiction, $cal(F)$ entails $C$!

In an *LRAT* certificate, every derived clause carries an explicit list of *hint clause IDs* specifying the exact order in which to inspect unit clauses—eliminating all searching and backtracking inside the checker. Once the empty clause $bot$ is derived by RUP, the original CNF is proved unsatisfiable.

#example-box("Four-clause RUP/LRAT UNSAT trace")[
  Consider the four-clause CNF database $cal(F)$ over variables $x_1, x_2, x_3$:
  $ C_1 = (x_1 or x_2), quad C_2 = (not x_1 or x_3), quad C_3 = (not x_2 or x_3), quad C_4 = (not x_3). $
  Verify the two-line LRAT certificate deriving $bot$ (@fig-appD-rup-kulisch):
  1. *Step 1 — Derive $C_5 = (x_3)$ with hints `[2, 3, 1]`:*
     - Negate target $C_5$: assign $x_3 = "false"$ (i.e., $not x_3$ holds).
     - Inspect hint $C_2 = (not x_1 or x_3)$: since $x_3$ is false, unit propagation forces *$x_1 = "false"$*.
     - Inspect hint $C_3 = (not x_2 or x_3)$: since $x_3$ is false, unit propagation forces *$x_2 = "false"$*.
     - Inspect hint $C_1 = (x_1 or x_2)$: both $x_1$ and $x_2$ are false $->$ *Conflict!* Thus $C_5 = (x_3)$ is soundly added to $cal(F)$.
  2. *Step 2 — Derive empty clause $C_6 = bot$ with hints `[4, 5]`:*
     - Negating $bot$ adds zero assumptions.
     - Inspect hint $C_4 = (not x_3)$: unit clause forces *$x_3 = "false"$*.
     - Inspect hint $C_5 = (x_3)$: falsified $->$ *Conflict!* Database $cal(F)$ is UNSAT!

  Inside `.zolean`'s `R_lrat_rup` (`reflective_tactics.sembook`), each variable stores a monotonic `generation` timestamp rather than a boolean array: starting a new RUP check simply increments `gen += 1` in $O(1)$ without zeroing memory or hashing, certifying `∀ x : UInt64, u64_roundtrip x` in `0.83 s` standalone (`25.1 ms` linked `.zolean` verify).
]

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    // Left Panel: 4-clause RUP trace
    rect((0.0, 0.2), (7.55, 5.15), radius: 0.14, fill: rgb("#f5f8fc"), stroke: 0.75pt + rgb("#1f4e78"))
    content((3.77, 4.82), text(size: 8.0pt, weight: "bold", fill: rgb("#163857"))[(a) 4-Clause LRAT / RUP Conflict Graph])
    line((0.3, 4.55), (7.25, 4.55), stroke: 0.4pt + rgb("#c5d5e6"))

    rect((2.15, 3.80), (5.40, 4.32), radius: 0.08, fill: rgb("#fdf8f2"), stroke: 0.7pt + rgb("#7a4b1e"))
    content((3.77, 4.06), text(size: 7.3pt, weight: "bold")[Assume $not C_5$: $x_3 = "false"$])

    rect((0.40, 2.55), (3.45, 3.25), radius: 0.08, fill: white, stroke: 0.65pt + rgb("#1f4e78"))
    content((1.92, 2.90), align(center, text(size: 7.0pt)[Hint $C_2: (not x_1 or x_3)$\ $=> x_1 = "false"$]))

    rect((4.10, 2.55), (7.15, 3.25), radius: 0.08, fill: white, stroke: 0.65pt + rgb("#1f4e78"))
    content((5.62, 2.90), align(center, text(size: 7.0pt)[Hint $C_3: (not x_2 or x_3)$\ $=> x_2 = "false"$]))

    line((3.0, 3.80), (2.1, 3.25), stroke: 0.8pt + rgb("#1f4e78"), mark: (end: ">", fill: rgb("#1f4e78")))
    line((4.55, 3.80), (5.45, 3.25), stroke: 0.8pt + rgb("#1f4e78"), mark: (end: ">", fill: rgb("#1f4e78")))

    rect((0.60, 1.45), (6.95, 2.12), radius: 0.08, fill: rgb("#fcf6f6"), stroke: 0.75pt + rgb("#8a2424"))
    content((3.77, 1.78), box(width: 6.1cm, align(center, text(size: 6.8pt, weight: "bold", fill: rgb("#8a2424"))[Hint $C_1: (x_1 or x_2)$ falsified $->$ derive $C_5 = (x_3)$])))

    line((1.92, 2.55), (2.8, 2.12), stroke: 0.8pt + rgb("#8a2424"), mark: (end: ">", fill: rgb("#8a2424")))
    line((5.62, 2.55), (4.75, 2.12), stroke: 0.8pt + rgb("#8a2424"), mark: (end: ">", fill: rgb("#8a2424")))

    rect((0.40, 0.42), (7.15, 1.08), radius: 0.08, fill: rgb("#f3faf4"), stroke: 0.8pt + rgb("#2f6b3c"))
    content((3.77, 0.75), box(width: 6.5cm, { set par(justify: false, leading: 0.36em); align(center, text(size: 6.5pt, weight: "bold", fill: rgb("#1e4d28"))[Step 2 (hints `[4, 5]`):\ $C_4 = (not x_3)$ + $C_5 = (x_3) => bot$ (UNSAT)]) }))
    line((3.77, 1.45), (3.77, 1.08), stroke: 0.8pt + rgb("#2f6b3c"), mark: (end: ">", fill: rgb("#2f6b3c")))

    // Right Panel: 640-bit Kulisch / Ziv Super-Accumulator
    rect((8.05, 0.2), (15.8, 5.15), radius: 0.14, fill: rgb("#fdf8f2"), stroke: 0.75pt + rgb("#7a4b1e"))
    content((11.92, 4.82), text(size: 8.0pt, weight: "bold", fill: rgb("#5c3612"))[(b) Kulisch / Ziv 640-Bit Exact Accumulator])
    line((8.35, 4.55), (15.5, 4.55), stroke: 0.4pt + rgb("#dcc0a3"))

    content((11.92, 4.25), text(size: 7.0pt, fill: luma(55))[Every `BF16` product $a_i dot b_i$ (`16b` exact mantissa, `9b` exp)])
    rect((8.55, 3.55), (11.55, 4.02), radius: 0.06, fill: rgb("#eaf0f6"), stroke: 0.65pt + rgb("#1f4e78"))
    content((10.05, 3.78), text(size: 6.8pt, weight: "bold")[Product $a_i b_i$ (exp $e_i$)])
    rect((12.30, 3.55), (15.30, 4.02), radius: 0.06, fill: rgb("#f6f2fa"), stroke: 0.65pt + rgb("#4a2d70"))
    content((13.80, 3.78), text(size: 6.8pt, weight: "bold")[Product $a_j b_j$ (exp $e_j$)])

    // 10 x 64-bit fixed-point register strip
    let rx0 = 8.42
    let rw = 0.70
    for w in range(10) {
      let col = if w == 2 or w == 3 { rgb("#eaf0f6") } else if w == 7 or w == 8 { rgb("#f6f2fa") } else { white }
      rect((rx0 + w * rw, 2.08), (rx0 + (w + 1) * rw, 2.72), fill: col, stroke: 0.55pt + rgb("#7a4b1e"))
      content((rx0 + (w + 0.5) * rw, 2.40), text(font: "DejaVu Sans Mono", size: 6.4pt)[W#(9 - w)])
    }
    content((11.92, 1.82), text(size: 6.7pt, weight: "bold", fill: rgb("#5c3612"))[`640`-bit (`10 × 64b`) Fixed-Point Super-Accumulator])
    line((10.05, 3.55), (10.52, 2.72), stroke: 0.8pt + rgb("#1f4e78"), mark: (end: ">", fill: rgb("#1f4e78")))
    line((13.80, 3.55), (13.95, 2.72), stroke: 0.8pt + rgb("#4a2d70"), mark: (end: ">", fill: rgb("#4a2d70")))

    // Final single rounding
    rect((8.45, 0.44), (15.40, 1.24), radius: 0.08, fill: rgb("#f3faf4"), stroke: 0.75pt + rgb("#2f6b3c"))
    content((11.92, 0.84), box(width: 6.6cm, align(center, text(size: 6.6pt, fill: rgb("#1e4d28"))[*Commutative integer addition + ONE final round*\ Identical bits on NVIDIA, AMD, Apple Silicon, & CPU])))
    line((11.92, 1.62), (11.92, 1.24), stroke: 0.85pt + rgb("#2f6b3c"), mark: (end: ">", fill: rgb("#2f6b3c")))
  }),
  caption: [(a) Generation-stamped LRAT/RUP derivation of $bot$ from four clauses. (b) Kulisch/Ziv 640-bit fixed-point super-accumulator eliminating floating-point non-associativity across GPU vendors.],
) <fig-appD-rup-kulisch>

== Exact floating-point accumulation and KKT contact complementarity <appD-numerics>

Two physical and numerical workloads in Chapter 11—verifiable neural network inference (`ZivCanonicalMatmul`) and kHz-rate rigid-body physics (`StreamingVoleAndKkt`)—fail immediately if implemented over standard floating-point arithmetic.

=== IEEE-754 non-associativity and the Kulisch–Ziv accumulator

In IEEE-754 floating-point arithmetic, addition is *not associative*. Take three representable numbers: $a = 10^(20)$, $b = -10^(20)$, and $c = 1.0$. Because IEEE-754 `float32`/`BF16` has finite mantissa precision, adding `1.0` to `-1e20` rounds completely away:
$ (10^(20) + (-10^(20))) + 1.0 = 0.0 + 1.0 = 1.0, quad "but" quad 10^(20) + ((-10^(20)) + 1.0) = 10^(20) + (-10^(20)) = 0.0! $
During a transformer matrix multiplication (`BF16` GEMM), NVIDIA Tensor Cores, AMD Matrix Cores, and CPU AVX-512 kernels split dot products across different warp reduction trees and fused-multiply-add widths. Even on identical inputs and weights, non-associativity produces slightly different logit bits—breaking deterministic hash commitments and causing honest provers on different hardware to fail verification.

Ulrich Kulisch (`[Kul13]`)—brought into verifiable LLM inference by Khodaiemehr, Bagheri, and Feng (`[KBF26]`)—eliminated order dependence completely using an *exact fixed-point super-accumulator* (@fig-appD-rup-kulisch). Every `BF16` number has an 8-bit biased exponent ($e in [-126, 127]$) and an 8-bit significand (including the implicit leading `1`), so the product $a_i dot b_i$ of two `BF16` numbers has an exact 16-bit integer significand shifted by an exponent spanning at most `~512` bit positions. Shifting every exact product $a_i b_i$ directly into its bit position inside a *`640`-bit (`10 × 64`-bit word) fixed-point signed integer register* (`Ziv` accumulator) converts the entire dot product $sum_(i=1)^K a_i b_i$ into pure *commutative, associative integer addition* with zero intermediate rounding and zero overflow across millions of terms! Only after every term has been summed does the accumulator round *once* to the target output format—making `ziv_cross_hardware_bit_deterministic` bit-identical across every CPU and GPU regardless of thread schedule or tile size.

#example-box("Exact 640-bit Kulisch trace defeating cancellation error")[
  Revisit the catastrophic-cancellation dot product $a = [2^(66), -2^(66), 1]$, $b = [1, 1, 1]$ (where $2^(66) approx 7.38 times 10^(19)$).
  - *IEEE-754 `BF16` left-to-right:* $(2^(66) + (-2^(66))) + 1 = 0 + 1 = 1.0$.
  - *IEEE-754 `BF16` right-to-left:* $2^(66) + ((-2^(66)) + 1) = 2^(66) + (-2^(66)) = 0.0$ (because `1` sits `66` bits below the `8`-bit significand of $-2^(66)$ and rounds away!).
  - *Kulisch 640-bit super-accumulator:* Place fixed point at bit `268` (leaving headroom above and below for all `BF16` product exponents). Term 1 adds `+1` at bit `268 + 66 = 334` (inside word `W5`), term 2 subtracts `1` at bit `334`, and term 3 adds `+1` at bit `268` (inside word `W4`). Regardless of whether a GPU adds `[term1, term2, term3]` or `[term3, term2, term1]`, bit `334` cancels to `0`, bit `268` holds `1`, and the single final rounding outputs `1.0` bit-for-bit identically on every chip!
]

=== KKT contact complementarity in fixed-point physics

Rigid-body physics engines on desktops iterate floating-point Gauss–Seidel or projected-gradient loops until velocities "look close enough," introducing nondeterminism and subtle penetration drift. Checking an iterative float solver inside a zero-knowledge circuit is prohibitively expensive.

DreggOS's physics engine (Chapter 11) separates *solving* (untrusted off-circuit impulse finding) from *certifying* (in-circuit fixed-point checking) via the *Karush–Kuhn–Tucker (KKT) linear complementarity conditions*. For every candidate contact $i$ between two rigid bodies (or a player and a dungeon wall), let $d'_i$ be the post-impulse signed separation distance and let $lambda_i$ be the normal contact impulse applied along the contact normal. A physically valid, non-penetrating, non-sticky contact satisfies three exact fixed-point integer inequalities (@fig-appD-kkt-contact):
$ d'_i >= 0 quad "(non-penetration)", #h(1.6em) lambda_i >= 0 quad "(repulsive only)", #h(1.6em) d'_i dot lambda_i = 0 quad "(complementarity)". $

Think about the two cases encoded by $d'_i dot lambda_i = 0$. Either the bodies separate cleanly after the tick ($d'_i > 0$), in which case the complementarity product forces $lambda_i = 0$ (no ghost impulse pushing objects that are not touching); or the bodies rest in flush contact ($d'_i = 0$), in which case a nonnegative repulsive impulse $lambda_i >= 0$ cancels the incoming approach velocity without pulling the objects together (no negative "glue" force) and without letting them clip through each other ($d'_i < 0$).

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    // Left panel: KKT complementarity L-curve in (d', lambda) plane
    rect((0.0, 0.2), (7.55, 4.55), radius: 0.14, fill: rgb("#f5f8fc"), stroke: 0.75pt + rgb("#1f4e78"))
    content((3.77, 4.22), text(size: 7.2pt, weight: "bold", fill: rgb("#163857"))[(a) KKT Complementarity ($d' >= 0, lambda >= 0, d' lambda = 0$)])
    line((0.3, 3.94), (7.25, 3.94), stroke: 0.4pt + rgb("#c5d5e6"))

    // Shaded forbidden regions
    rect((0.55, 1.35), (2.45, 3.55), fill: rgb("#fcf6f6"), stroke: none)
    content((1.50, 2.45), box(width: 1.75cm, { set par(justify: false, leading: 0.38em); align(center, text(size: 6.5pt, fill: rgb("#8a2424"))[Forbidden:\ penetration\ $d' < 0$]) }))
    rect((2.45, 0.50), (6.95, 1.35), fill: rgb("#fcf6f6"), stroke: none)
    content((4.70, 0.92), text(size: 6.5pt, fill: rgb("#8a2424"))[Forbidden: sticky pull $lambda < 0$])

    // Axes
    line((0.55, 1.35), (6.95, 1.35), stroke: 0.7pt + luma(110), mark: (end: ">", fill: luma(110), scale: 0.7))
    line((2.45, 0.50), (2.45, 3.62), stroke: 0.7pt + luma(110), mark: (end: ">", fill: luma(110), scale: 0.7))
    content((6.75, 1.58), text(size: 7.2pt, weight: "bold")[$d'$])
    content((2.18, 3.52), text(size: 7.2pt, weight: "bold")[$lambda$])

    // Valid green L-curve!
    line((2.45, 1.35), (6.45, 1.35), stroke: 2.2pt + rgb("#2f6b3c"))
    line((2.45, 1.35), (2.45, 3.35), stroke: 2.2pt + rgb("#2f6b3c"))
    circle((2.45, 2.75), radius: 0.09, fill: rgb("#2f6b3c"), stroke: none)
    line((2.58, 2.75), (2.98, 2.75), stroke: 0.6pt + rgb("#2f6b3c"))
    content((5.05, 2.75), box(width: 3.9cm, { set par(justify: false, leading: 0.38em); text(size: 6.6pt, fill: rgb("#1e4d28"))[*Flush contact:* $d' = 0, lambda = 3$\ (block stops on floor)] }))

    circle((5.10, 1.35), radius: 0.09, fill: rgb("#1f4e78"), stroke: none)
    content((5.10, 1.88), box(width: 3.4cm, { set par(justify: false, leading: 0.38em); align(center, text(size: 6.6pt, fill: rgb("#163857"))[*Free separation:*\ $d' > 0, lambda = 0$]) }))

    // Right panel: Two-case worked impulse block
    rect((8.05, 0.2), (15.8, 4.55), radius: 0.14, fill: rgb("#fdf8f2"), stroke: 0.75pt + rgb("#7a4b1e"))
    content((11.92, 4.22), text(size: 7.2pt, weight: "bold", fill: rgb("#5c3612"))[(b) Fixed-Point Impulse Check (Unit Mass, $Delta t = 1$)])
    line((8.35, 3.94), (15.5, 3.94), stroke: 0.4pt + rgb("#dcc0a3"))

    rect((8.40, 2.30), (15.45, 3.68), radius: 0.08, fill: rgb("#f3faf4"), stroke: 0.7pt + rgb("#2f6b3c"))
    content((11.92, 3.42), text(size: 6.9pt, weight: "bold", fill: rgb("#1e4d28"))[Case 1: Approaching floor ($d = 2, v = -5$)])
    content((11.92, 2.76), box(width: 6.6cm, { set par(justify: false, leading: 0.40em); align(center, text(size: 6.5pt)[Without impulse: $d' = -3 < 0$ (clip!).\ Solver supplies $lambda = 3 => v' = -2, d' = 0$.\ Check: $d' = 0 >= 0$, $lambda = 3 >= 0$, $0 dot 3 = 0$ (PASS!)]) }))

    rect((8.40, 0.52), (15.45, 1.94), radius: 0.08, fill: rgb("#eef4fa"), stroke: 0.7pt + rgb("#1f4e78"))
    content((11.92, 1.68), text(size: 6.9pt, weight: "bold", fill: rgb("#163857"))[Case 2: Rising away ($d = 2, v = +4$)])
    content((11.92, 1.02), box(width: 6.6cm, { set par(justify: false, leading: 0.40em); align(center, text(size: 6.5pt)[Solver supplies $lambda = 0 => v' = +4, d' = 6$.\ Check: $d' = 6 >= 0$, $lambda = 0 >= 0$, $6 dot 0 = 0$ (PASS!).\ Ghost push $lambda = 1$ fails $d' dot lambda = 7 != 0$.]) }))
  }),
  caption: [Karush–Kuhn–Tucker (KKT) contact complementarity in fixed-point arithmetic. Valid physical states lie exclusively on the nonnegative green L-curve (`d' = 0` flush contact or `lambda = 0` free separation), certified in three exact integer checks with zero square roots or floats.],
) <fig-appD-kkt-contact>

For example, suppose a unit-mass block sits `2` fixed-point units above a floor (`d = 2`) moving downward at velocity `v = -5` over one unit tick (`Δt = 1`). Without contact impulse (`λ = 0`), the block would land at `d' = 2 + (-5) = -3 < 0` (violating non-penetration). An untrusted solver computes `λ = 3`, setting post-impulse velocity `v' = -5 + 3 = -2` and final separation `d' = 2 + (-2) = 0`. Inside the circuit, checking `d' = 0 >= 0`, `λ = 3 >= 0`, and `d' * λ = 0 * 3 = 0` takes three integer operations—zero square roots, zero floating-point divisions, and bit-exact determinism across every machine (`kkt_contact_certificate_conserves_momentum_and_nonpenetration`).

=== Mapping verification and numeric foundations onto DreggOS

#manual-table(
  (108pt, 146pt, 1fr),
  [*Foundational concept*], [*DreggOS module*], [*Role across the system*],
  [CIC kernel & `imax` `Swar128`], [`zklean_semvm.sembook` (`R_0..R_23`)], [Zero-knowledge verification of Lean 4 upgrade floors, `MeasureRatchet` certificates, and custom inductives (Chapters 3 & 7).],
  [Positivity & `smallOnlyOf`], [`InductiveKernelCheck.lean`], [Blocks Curry's paradox (`Bad -> False`) and `0 = 1` large elimination in zero-rehash custom inductives (Chapter 7).],
  [Tseitin & LRAT/RUP SAT], [`R_lrat_rup` (`reflective_tactics`)], [Zero-hash generation-stamped UNSAT checking for universal 64-bit theorems exported over `PROPV1` (Chapter 7).],
  [Kulisch / Ziv `640`-bit accum.], [`ZivCanonicalMatmul.lean`], [Bit-identical `BF16` matrix multiplication across NVIDIA, AMD, Apple Silicon, and CPUs for verifiable AI (Chapter 11).],
  [Fixed-point KKT contact], [`StreamingVoleAndKkt.lean`], [Deterministic `2,957.9 Hz` rigid-body collision certification paired with kHz `StreamingVole` frames (Chapter 11).],
)
