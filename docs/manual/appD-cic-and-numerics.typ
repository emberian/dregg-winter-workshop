#import "_style.typ": *
#import "_diagrams.typ": *

= Foundations of dependent type checking, SAT certificates, and exact numerics <app-cic-numerics>

A prover can hand the receiver a type derivation, a list of clauses, or a set of contact impulses. In each case the receiver can check a proposed answer without repeating the search. The harder question is what the check implies. We follow the premises from the kernel of Chapter 7 to an emitted payment program, a numerical rounding decision and a rigid-body certificate.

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

For universe-polymorphic declarations the checker must decide `Level.leq u v` for all assignments. With three parameters there are eight ways to choose which parameters vanish. Within each case a normal form records a constant bound and offsets for the remaining parameters. These summaries fit in twenty six-bit lanes when both levels mention only parameters 0, 1 and 2 and each level evaluates below 64 with every parameter set to one. These are explicit hypotheses of `level_leq_iff_swar128Leq`. The implementation compares even and odd lanes separately in each of two words, using four guarded subtractions.

#example-box("Branchless Swar128 borrow-guard comparison across packed 6-bit lanes")[
  To see how `swarEvenLeq` compares five 6-bit lanes in one integer subtraction with zero inter-lane borrow, illustrate two even lanes packed into bits `0..5` (lane 0) and `12..17` (lane 2), with guard bits at bit `6` and bit `18` (`guardMask = 0x040040`, setting value `64` immediately above each lane):
  - *Passing comparison `a = [5, 10] <= b = [9, 12]` (`a = 0x00a005`, `b = 0x00c009`):*
    Setting guards gives `b | guardMask = 0x04c049`. Subtracting `a` yields lane 0 = $(64 + 9) - 5 = 68 = "0x44"$ (bit 6 stays `1`!) and lane 2 = $(64 + 12) - 10 = 66 = "0x42"$ (bit 18 stays `1`!). Masking with `guardMask` returns `0x040040 == guardMask` $->$ `true`.
  - *Failing comparison `a = [5, 14]` vs. `b = [9, 10]` (`a = 0x00e005`, `b = 0x00a009`):*
    `b | guardMask = 0x04a049`. Subtracting `a` yields `0x03c044`: lane 0 computes `68` (guard bit 6 = `1`, `5 <= 9`), while lane 2 computes $(64 + 10) - 14 = 60 = "0x3c"$ (consuming its guard bit so bit 18 flips to `0`, yet never borrowing out of bit 18 into any higher lane!). Masking with `guardMask` gives `0x000040 != 0x040040` $->$ `false`, catching the violation with the same sequence of word operations.
]

=== Checking the statement that a program implements <appD-statement>

Suppose a theorem says that accepting an encoded derivation implies a judgment $J$. A proof about a helper that constructs the encoding can be useful, yet the receiver still needs to find the program that actually checks it. In `scripts/lean_spec_locks.json`, one entry associates `zkHolSemBook_regions_sound` with the book `zkHolSemBook` and the judgment `PanZk.HolMeta.Deriv`. The parameter names in a comment could survive a change of theorem. The artifact gate inspects the compiled declaration type.

From a workshop build host with the selected modules built, the focused check is

```sh
python3 scripts/check_lean_spec_lock.py --artifacts \
  PanZk.ZkLean.SemVmBookSound
```

The gate opens the quantified binders and separates hypotheses from the conclusion. It requires a premise mentioning the designated artifact and looks for the target judgment in the conclusion. It rejects a target imported through a premise, as well as several vacuous forms such as a conclusion that repeats a premise. The checks are structural.

Now read the theorem itself in `PanZk/ZkLean/ZkHolBookSound.lean`. The run starts in region zero with empty carry and succeeds in closed mode. Its premises include a committed theory, well-formed tables, and a matching goal hash. The conclusion offers three possibilities. There is a collision among the relevant hash inputs, the trace queried a leaf hashing to the empty digest, or the checker extracts a valid derivation graph and establishes the requested judgment relative to the theory axioms. A reader who searched only for the judgment name would miss both exceptional cases.

#example-box("Read a compiler theorem from the outside in")[
  Consider `saltedDelivery_refines` in `Dreggference/Evm/NativePayment.lean`, used to reason about the program of #link(<ch-browser>)[Chapter 19].

  + Fix the component addresses and the batch flag. Assume compilation of that configuration returns the specified byte array, the call context contains those bytes and the initial machine stack is empty.
  + The conclusion compares `Jaune.Frame.run` from program counter zero with evaluation of the source program. In `CompileSoundAux.lean`, `ExitObsEq` requires matching exit kinds and compares faults, returned or reverted bytes, or halt reasons as applicable. For successful machine exits it also compares memory, gas, return data, world, substate and trail. Frame settlement discards the machine stack.
  + Substitute the wrong verifier address in both the program and its compilation. The same theorem can still apply. The receiver must independently authenticate the intended links and code. A correct compilation can also faithfully reproduce a rejection.
]

The technical distinction matters when combining results. A proof of compilation preserves the specified behavior. A proof about accepted statements must address what that behavior authorizes. A witness privacy proof has its own observations and premises (#link(<appB-salted>)[Appendix B]). #link(<ch-compiler>)[Chapter 17] follows the same question through the construction of a verifier.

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
  The actual checker rejects the declaration of `Bad`. In the hypothetical system its recursor would allow the following loop upon unfolding `absurd` and reducing the match.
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

For a single inductive type in `Prop`, `smallOnlyOf` in `R_21` allows elimination into larger universes when there are no constructors, as for `False`, or one constructor whose fields are proofs or occur as result indices. `Or` has two constructors. `Exists` has one constructor whose witness can carry data outside `Prop` and does not appear as an index. Both therefore require small elimination.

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
  Only `7` clauses of width `<= 3` encode the entire 2-gate circuit, and asserting `y = 0` adds a single unit clause $(not t_2)$. The size bound is linear in the expanded gate circuit. The cost of producing that circuit depends on the arithmetic operation and the word width.
]

A SAT solver can supply a certificate whose steps are checked by *Reverse Unit Propagation (RUP)*, a rule used in *LRAT* (`[HKB17]`). A new clause $C = (ell_1 or ... or ell_k)$ is *RUP-implied* by the current clause database $cal(F)$ if assuming the negation of $C$—setting $not ell_1, ..., not ell_k$ true—triggers a chain of forced *unit propagations* (clauses with all literals falsified except one, forcing that last literal true) that ends in a *conflict* (a clause with every literal falsified). Because any satisfying assignment of $cal(F)$ that falsified $C$ would trigger the exact same contradiction, $cal(F)$ entails $C$!

In the RUP portion of an *LRAT* certificate, each derived clause carries an explicit list of *hint clause IDs* specifying the exact order in which to inspect unit clauses—eliminating all searching and backtracking inside the checker. Once the empty clause $bot$ is derived by RUP, the original CNF is proved unsatisfiable.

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

    content((11.92, 4.25), text(size: 7.0pt, fill: luma(55))[Finite `BF16` products use at most 16 significand bits])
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
    content((11.92, 1.82), text(size: 6.7pt, weight: "bold", fill: rgb("#5c3612"))[One of two 640-bit magnitudes, unit $2^(-266)$])
    line((10.05, 3.55), (10.52, 2.72), stroke: 0.8pt + rgb("#1f4e78"), mark: (end: ">", fill: rgb("#1f4e78")))
    line((13.80, 3.55), (13.95, 2.72), stroke: 0.8pt + rgb("#4a2d70"), mark: (end: ">", fill: rgb("#4a2d70")))

    // Final single rounding
    rect((8.45, 0.44), (15.40, 1.24), radius: 0.08, fill: rgb("#f3faf4"), stroke: 0.75pt + rgb("#2f6b3c"))
    content((11.92, 0.84), box(width: 6.6cm, align(center, text(size: 6.6pt, fill: rgb("#1e4d28"))[*Subtract magnitudes and round once*\ Round to nearest, breaking ties toward even])))
    line((11.92, 1.62), (11.92, 1.24), stroke: 0.85pt + rgb("#2f6b3c"), mark: (end: ">", fill: rgb("#2f6b3c")))
  }),
  caption: [(a) Generation-stamped LRAT/RUP derivation of $bot$ from four clauses. (b) One magnitude of the exact accumulator used when a rounding decision needs more precision.],
) <fig-appD-rup-kulisch>

== Exact floating-point accumulation and KKT contact complementarity <appD-numerics>

For inference (Chapter 13), the receiver needs a specified rounding decision. For contact physics (Chapter 24), it needs a state satisfying fixed-point constraints. Both checks depend on the exact meaning of the represented numbers.

=== IEEE-754 non-associativity and the Kulisch–Ziv accumulator

Floating-point addition rounds after each operation. In a parallel dot product a change in the reduction tree can therefore change the answer, even with identical finite inputs.

The Rust `ExactBf16Accum` in `dreggference-node/src/verifiable_math.rs` keeps two 640-bit unsigned magnitudes, one for each sign (@fig-appD-rup-kulisch). Every finite `BF16` value can be written as $s M 2^(Q-133)$ for sign $s in {-1,1}$, integer significand $0 <= M <= 255$ and $0 <= Q <= 253$. This includes subnormals. In units of $2^(-266)$ a product contributes the integer $M_a M_b$ shifted left by $Q_a+Q_b$ places to the selected magnitude. A single product needs at most $16+506=522$ bits. Summing up to $2^20$ products needs at most 542 bits per sign, well within the ten 64-bit words. Subtract the magnitudes and round once.

#example-box("Exact 640-bit Kulisch trace defeating cancellation error")[
  Revisit the catastrophic-cancellation dot product $a = [2^(66), -2^(66), 1]$, $b = [1, 1, 1]$ (where $2^(66) approx 7.38 times 10^(19)$).
  - *IEEE-754 `BF16` left-to-right:* $(2^(66) + (-2^(66))) + 1 = 0 + 1 = 1.0$.
  - *IEEE-754 `BF16` right-to-left:* $2^(66) + ((-2^(66)) + 1) = 2^(66) + (-2^(66)) = 0.0$ (because `1` sits `66` bits below the `8`-bit significand of $-2^(66)$ and rounds away!).
  - *Kulisch accumulation.* The first two products set bit $266 + 66 = 332$ in the positive and negative magnitudes respectively. The third sets bit 266 of the positive magnitude. Subtraction cancels bit 332 and leaves bit 266, representing exactly one.
]

=== When can the fast path round safely?

Ziv's test starts with an approximation $a$ to an exact sum $s$ and a certified bound $abs(a-s) <= e$. If the approximation is in range and the nearest rounding boundary is strictly farther away than $e$, every point in the interval rounds the same way. Otherwise the implementation needs the exact result. At a power of two even the distances on the two sides differ. The `BF16` neighbors of one are $1-2^(-8)$ and $1+2^(-7)$. The closest midpoint is therefore only $2^(-9)$ away. A symmetric margin of $2^(-8)$ would be too generous below one.

In `ZivCanonicalMatmul.lean`, `ziv_cross_hardware_bit_deterministic` takes *two* error bounds relative to *one* exact rational sum. It proves equality of the two canonical rounding results, including the `none` outcome on overflow. Applying this theorem to an accelerator requires establishing its bound and the correspondence of its fallback with exact arithmetic.

=== KKT contact complementarity in fixed-point physics

A solver proposes impulses. For each contact the certificate in `StreamingVoleAndKkt.lean` uses a normal velocity slack $g = n dot (v'_B-v'_A) + b$, with bias $b$ and wall velocity zero. The normal impulse $lambda$ must satisfy
$ g >= 0, quad lambda >= 0, quad lambda g = 0. $
A positive slack forces zero normal impulse. The friction cone then forces zero tangential impulse too. A positive normal impulse forces zero slack. In the one-dimensional unit step below, choosing the bias equal to the initial gap makes $g$ numerically equal to the final gap $d'$. This special choice lets us draw the two cases in distance units.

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
    content((5.05, 2.75), box(width: 3.9cm, { set par(justify: false, leading: 0.38em); text(size: 6.6pt, fill: rgb("#1e4d28"))[*Flush contact* $d' = 0, lambda = 3$\ (block reaches floor)] }))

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
  caption: [The normal contact condition for a unit tick with bias equal to the initial gap. The green curve shows the pairs that pass this local check.],
) <fig-appD-kkt-contact>

For the approaching block at gap 2 with velocity $-5$, the impulse $3$ gives velocity $-2$ and gap zero. The block reaches the floor with a nonzero velocity. A following tick must satisfy its own constraints.

The premise `KktCertValid` also checks the position update, momentum equation, signs, scales and friction bounds. For *every* pair of bodies with center difference $p$ after the tick it requires a separating vector $n$ with $norm(n)^2 <= S^2$ and $n dot p >= S(r_i+r_j)$ for positive scale $S$. Cauchy–Schwarz gives $norm(p)^2 >= (r_i+r_j)^2$. Omitting a touching pair from the contact list cannot remove this all-pairs obligation. The theorem `kkt_contact_certificate_conserves_momentum_and_nonpenetration` uses these premises to derive separation, the contact dichotomy and global momentum balance including walls and gravity.

=== Mapping verification and numeric foundations onto DreggOS

#manual-table(
  (108pt, 146pt, 1fr),
  [*Foundational concept*], [*DreggOS module*], [*Role across the system*],
  [CIC kernel & `imax` `Swar128`], [`zklean_semvm.sembook` (`R_0..R_24`)], [Zero-knowledge verification of Lean 4 upgrade floors, `Ratchets` certificates (`ParetoRatchetFloor`), and custom inductives (Chapters 3 & 7).],
  [Positivity & `smallOnlyOf`], [`InductiveKernelCheck.lean`], [Blocks Curry's paradox (`Bad -> False`) and `0 = 1` large elimination in zero-rehash custom inductives (Chapter 7).],
  [Tseitin & LRAT/RUP SAT], [`R_lrat_rup` (`reflective_tactics`)], [Zero-hash generation-stamped UNSAT checking for universal 64-bit theorems exported over `PROPV1` (Chapter 7).],
  [Kulisch / Ziv `640`-bit accum.], [`ZivCanonicalMatmul.lean`], [Canonical rounding under certified error bounds (Chapter 13).],
  [Fixed-point KKT contact], [`StreamingVoleAndKkt.lean`], [Momentum balance and pairwise separation for a valid certificate (Chapter 24).],
)
