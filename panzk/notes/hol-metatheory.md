# HOL metatheory: state

What `lean/PanZk/HolMeta` proves about the OpenTheory checker in
`lean/PanZk/OpenTheory/Check.lean`, and what is still open.

## Soundness of the checker

- `checkText_derivable` (EndToEnd): every theorem an accepted article
  exports has an erased sequent derivable by `Deriv` from the sequents of
  its recorded axioms and definitions. All 35 commands are covered.
- `checkText_tdModel` (TypeDefSat): every export holds, under every
  valuation, in `tdModel B V`, the model that interprets each recorded
  constant definition by its right-hand side and each type definition by
  its subset, at every type instance. Hypotheses: the recorded axioms hold
  there at every instance, and each type definition's predicate is
  inhabited at every instance.
- `checkText_tdModel_cdefs`: with only constant definitions recorded (all
  exports of the vendored articles), the axioms are the only hypothesis.

## Linking

- `relTm E` relabels constants by a definition environment, leaving types
  alone; `deriv_relabel` (Relabel) keeps derivability.
- `linked_sat` (LinkChain): for linked articles, every relabeled export
  holds in the model of definitions at every instance, given the relabeled
  open axioms.
- `linkValidate` / `linked_validated` (LinkCheck): a computable check whose
  success gives `linked_sat`'s linking hypothesis (not the truth of the
  axioms it leaves open, which stays a hypothesis); every constant the
  environment names is the definition an export records, and occurs in
  every export's sequent at an instance of that definition's type.
  `panzk-art --link` runs it (`VLINK`); `--open` lists what stays open;
  `--lean-axioms` writes it as Lean terms.
- On the eight vendored articles, linked in the order marker, combin, one,
  sum, pair, option, num, panZkArticle:

  ```
  cd lean && for t in marker combin one sum pair option num; do xz -dc ../articles/pancake/$t.ot.art.xz > $t.ot.art; done
  .lake/build/bin/panzk-art --link {marker,combin,one,sum,pair,option,num}.ot.art ../articles/panzk/panZkArticle.art
  ```

  prints, at 8aff7e4 and since (the run is a few seconds and 65 MB):

  | figure | line | what it counts |
  |---|---|---|
  | 310 | `LINK total open axioms` | name-based linker (`Link.linkReports`): for each article, the recorded axioms no earlier article's export proves, summed over articles. An axiom left open by several articles is counted once per article. |
  | 70 | `VLINK verified: definitions` | entries of the definition list `defList` builds from the exports' constant definitions (first definition of each name). |
  | 4114 | `VLINK ... open` | the list `linkValidate` returns: one entry per (export, recorded axiom) pair that no export of an earlier article covers. An export records every axiom its proof used, so the same axiom recurs across the exports of one article. |
  | 125 | `VLINK ... distinct` | those 4114 deduplicated by structural equality of the erased, provenance-forgotten sequents (the equality `linkValidate` compares with). |

  The 125 are bool's definitions and theorems, combin's definitions, and
  facts about sum, option, pair, num and relation from theories that are
  not vendored. The exit status is 3: the check succeeds, but 2428 of the
  4114 are not among `bool_defs`' axioms, so `linked_bool` does not apply.
- Not covered: type definitions. An export that records one is refused
  (`prove_base_assums` is, for its `itself` type).

## Streaming and the shared store

- `checkLines`/`checkFile` (Stream): one line is lexed and run at a time;
  neither the article's text nor its token list is kept. `checkLines_ok`:
  on the lines of a text it accepts with a report exactly when `checkText`
  accepts the text with that report (the two can reject with different
  messages). `panzk-art` uses `checkFile`; `--whole` keeps the old path.
  `remove` already erases dictionary entries. The store's intern tables
  still keep every term the article ever built, so memory is bounded by
  the terms built, not by the live dictionary.
- Why the link check ran out of memory: `eraseTm` copies a constant's
  whole right-hand side, and a defined type's predicate, at every
  occurrence, as a tree. An article's terms are small DAGs (at most about
  2,200 distinct term nodes reachable from the exports of one Pancake
  article; at most about 2.4 million nodes as trees, not counting types)
  but the provenance copies nest.
- `linkFast` (LinkFast, LinkFastCheck): every export is re-interned into one
  store shared by all articles, memoised by the article's own ids
  (`xTm_ok`, `xF_ok`). There equal erasures are equal ids (`id_eq_iff`).
  The checks of `linkValidate` run on ids, with earlier exports looked up
  by the id of their conclusion. `linkFast_sound`: when it returns a
  definition list `Lx` and open axioms `u`, `linkValidate (eL Lx)` returns
  `u`'s axioms, so `linked_validated` applies; `linkFast_bool` is
  `linked_bool` for it. It is not complete for one case that `linkValidate`
  accepts: a constant defined under a base constant's name at a type the
  base constant cannot have (tests/base_name_definitions_link.sh).

### Measurements

`panzk-art` on one article, default (`checkFile`) against `--whole`
(`readFile` then `checkText`), same reports; peak RSS from `/usr/bin/time`:

| article | commands | `--whole` | streaming |
|---|---|---|---|
| bool_defs | 6,573 | 7 MB | 6 MB |
| pair | 341,082 | 68 MB | 18 MB |
| panSem | 3,679,775 | 591 MB | 179 MB |
| words | 8,448,127 | 1.35 GB | 334 MB |
| bitstring | 8,847,594 | 1.41 GB | 360 MB |

Wall time is within 20% either way (bitstring 28 s whole, 23 s streaming).
What is left is the store: about 2.5 million interned terms for words.

`panzk-art --link`, at d9241fb and since:

- the eight vendored articles: 70 / 4114 / 125 / 310 as above, exit 3,
  1.1 s, 71 MB;
- all 99 Pancake articles in `articles/pancake/ORDER`: 7.5 min, peak RSS
  377 MB for the process (1.36 GB for the job's whole cgroup, page cache
  included). With `eraseTm`-based linking (before 800c740) the same run
  hit a 40 GB address-space cap, and was killed at 64 GB without one. The
  verified check refuses the closure at the instance check. The
  diagnostics show why: in `string.ot.art`,
  `HOL4.ternaryComparisons.num_compare` occurs at
  `num -> num -> ordering?` (`ordering` imported, undefined) while its
  definition's type has `ordering!` (defined). That is gap 2 below.

## Type definitions in linking (closed — `SemLink` + `LinkFastSem`)

Both gaps above are now closed via semantic cross-article DAG linking:

- `SemLink.lean` constructs a provenance-blind `opLift` (`semTy_forgetTy` holds
  unconditionally for all `HolType`) and a unified latest-first definition DAG
  (`LinkDef.cdef` + `LinkDef.tdef`, `LinkDAGWF`) interpreted recursively by
  `linkInterp` / `linkModel D V`.
- Coherence under arbitrary type instantiation (`linkInterp_coh`,
  `linkInterp_denote_coh`) is proved by structural induction on the DAG; each
  `tdef`'s inhabitedness witness is discharged inductively through `DefOk` +
  `ThmOk.cover` (`sat_defOk_link`), and cross-article matching works on fully
  erased sequents (`forgetTy` + `forgetC`) with `NoFvCollision` checking
  (`sat_of_forgetAll`, `linked_sem_sat`).
- `LinkFastSem.lean` implements the shared-store computable linker
  (`linkFastSem`, `linkFastSem_sound`, `linkFastSem_bool`), including
  type-instantiation matching (`tmTyMatchG_sound`), automatic discharge of
  defined-constant equalities (`isCdefEqF_sound`), and export-level instance
  checking (`instSigTmB_sound`).
- `panzk-art --link` now uses `linkFastSem` + `baseOpenSemF`:
  - `articles/hol4/bool_defs.ot.art`: `VLINK verified: definitions=4 (cdefs=4 tdefs=0) open=28 distinct=13`, `BASE`, exit `0`.
  - `articles/hol4/bool_defs.ot.art` + `articles/hol4/prove_base_assums.ot.art`:
    `VLINK verified: definitions=10 (cdefs=9 tdefs=1)` (including `itself` via
    `defineTypeOp`).
  - `articles/hol4/bool_defs.ot.art` + all 99 vendored Pancake articles in
    `articles/pancake/ORDER`: `VLINK verified: definitions=3449 (cdefs=3320 tdefs=129) open=264004 distinct=290`
    (the 290 distinct remaining open axioms are the 162 unlogged `HOL4.bool`
    theorems from `boolScript.sml` plus constants omitted by upstream `.otd`
    `delconst` directives).
  - CakeML Candle articles (`articles/candle/`, 8 vendored articles covering
    `setSpec`, `setModel`, `standard/semantics`, and `overloading/semantics`
    including the 7,035,516-command `overloading_holModelConservativity.ot.art`):
    all replay cleanly through `panzk-art` and verify under `panzk-art --link`
    (`VLINK verified: definitions=55 (cdefs=54 tdefs=1)` on the overloading chain).
  - Both existing link teeth (`lean/tests/refused_link_exits_nonzero.sh` and
    `lean/tests/base_name_definitions_link.sh`) pass.

## The base

- `primPat` (Check) gives the base constants (`=`, `T`, `F`, `~`, `/\`,
  `\/`, `==>`, `!`, `?`, `@`) generic types, so a model can read them as
  Lean's connectives and choice coherently. Teeth: `selAtBool`,
  `tAtArrow`, `allAtBool`.
- `holBase` (BaseModel) reads them so; coherence is proved per shape.
- `bool_defs.ot.art` is vendored; `BoolDefsAx.lean` holds its 13 open
  axioms as generated Lean terms, and `BoolDefsTrue` proves each true in
  every model reading the base standardly, hence `boolDefs_sat`.
- `linked_bool`: when the verified link check leaves only those axioms
  open (`baseOpenB`, a computation), every export's sequent holds in the
  base's model with no further assumption. `panzk-art --link` evaluates
  those computations by running their compiled code, and exits 0 exactly
  when they succeed; it does so on `bool_defs` alone, so its 10 exports
  hold. The run is not a kernel-checked certificate.
- To get the vendored articles there, the HOL4 theories proving their
  other open axioms must be exported (bool, relation, sum, option, pair,
  num, quotient) and linked; with marker and combin after bool_defs, 198 of
  440 open axioms are not the base's.
- The validator checks that every relabeled constant in an export's
  sequent occurs at an instance of its definition's type (tooth: LinkTooth).
  Occurrences inside the derivation or inside recorded axioms are not
  checked; they do not affect the truth of the conclusion.

## Type definitions

- `DefTag.tdef` carries the existence theorem `defineTypeOp` was given: the
  witness and that theorem's axioms and definitions. `DefOk` (an inductive
  predicate) requires `pred wit` derivable from them, and `defineTypeOp`
  establishes it from the checker's run.
- `ThmOk.cover`: those nested axioms are among the theorem's own.
- `checkText_tdModel_axs` (TypeDefInh): every export holds in the model of
  definitions whenever its recorded axioms do; no inhabitedness is
  assumed. If an article assumes its existence theorem as an axiom, the
  hypothesis contains it.
- `articles/hol4/prove_base_assums.ot.art` is vendored for this path: it
  defines a type (`itself`), checks (`cdefsOnly=false`), so its exports meet
  `checkText_tdModel_axs`'s hypotheses on the checker's side. That run is
  the compiled checker's, not a kernel-checked certificate.
- The linker still refuses exports that record a type definition.

## DNE underivability (not started)

Frames cannot refute DNE: deductAntisym's soundness forces boolean
extensionality, which makes truth two-valued. A tooth needs booleans in a
Heyting algebra (the 3-element chain), types as Omega-valued equivalence
relations with function equality an infinite meet, a logical-relations
lemma that every denotation respects equality, and soundness of every
rule, including type instantiation and substitution, proved again for that
semantics. Then `p := middle` refutes `~~p |- p`. The cost is comparable
to the standard semantics and its soundness, Sem through Deriv.

## Completeness

- `completeness`, `completeness_classes` (Complete): for theories with
  `HasDNE` and clean axioms, against general models (frames).
- `hasDNE_of_select` / `hasDNE_of_choice_eta` / `hasDNE_of_boolDefs` (Diaconescu):
  `SELECT_AX` alone gives `HasDNE`, by Diaconescu's argument in `Deriv`,
  connected directly to the exact HOL4 constant spellings of `bool_defs.ot.art`
  (`HOL4.bool.!`, `HOL4.min.==>`, `HOL4.min.@`, `HOL4.bool./\`, `HOL4.bool.T`).
  `completeness_select`, `completeness_classes_select`, and
  `completeness_classes_boolDefs` need no DNE hypothesis.
- `consistent_of_sat`, `exists_derivModel_of_sat` (SelectModel): a theory
  containing `SELECT_AX` that some standard model satisfies is consistent
  and has a general model; `select_consistent` is the case `[selectAx]`.
  bool_defs' axioms hold in the base, so that theory qualifies too.
- Restriction: completeness is about clean terms (identifier zero, arrows
  at identifier zero), which the erasure of every checker term is.

## Port Equation (`PanSemPort`)

- `PanZk/HolMeta/PanSemPort.lean` states and proves `pan_evaluate_port`
  (and its forward projection `pan_evaluate_port_forward`), relating the
  standard HOL model interpretation (`PanSemRep M`, `PanEvaluateEquations M R`)
  of `HOL4.panSem.evaluate` to `PanZk.Pancake.Pan.evaluate` for every
  shared-memory-free program (`noShMem`, `noShMemCode`, `StateWF`) under
  deterministic FFI (`deterministicOracle`).
- `pan_evaluate_port_nonvacuous` constructs a concrete standard HOL `Model`
  satisfying all 18 `noShMem` equations and carrier injectivity, ruling out
  vacuity.
- `panzk-art --check-port` runs `checkPanSemEvaluateExport` against the
  vendored upstream `articles/pancake/panSem.ot.art.xz` and verifies that
  export `[139]` matches all 20 `HOL4.panSem.evaluate` defining equations.

## Open

- A tooth that DNE is not derivable from the bare rules. Frames validate
  DNE (bool's carrier embeds in two-valued `Prop`), so it needs a separate
  Heyting-valued semantics with its own soundness proof for every rule.
  Not started.
