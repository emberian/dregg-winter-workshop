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
  cd lean && .lake/build/bin/panzk-art --link ../articles/hol4/{marker,combin,one,sum,pair,option,num}.ot.art \
      ../articles/panzk/panZkArticle.art
  ```

  prints, at 793b375 and since (the run is a few seconds and 65 MB):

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
- `hasDNE_of_select` (Diaconescu): `SELECT_AX` alone gives `HasDNE`, by
  Diaconescu's argument in `Deriv`; eta is not used.
  `completeness_select` and `completeness_classes_select` need no DNE
  hypothesis.
- `consistent_of_sat`, `exists_derivModel_of_sat` (SelectModel): a theory
  containing `SELECT_AX` that some standard model satisfies is consistent
  and has a general model; `select_consistent` is the case `[selectAx]`.
  bool_defs' axioms hold in the base, so that theory qualifies too.
- Restriction: completeness is about clean terms (identifier zero, arrows
  at identifier zero), which the erasure of every checker term is.

## Open

- A tooth that DNE is not derivable from the bare rules. Frames validate
  DNE (bool's carrier embeds in two-valued `Prop`), so it needs a separate
  Heyting-valued semantics with its own soundness proof for every rule.
  Not started.
- Reading imported constants through the linker; see above.
