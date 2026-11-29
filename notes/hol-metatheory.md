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

Still assumed for real articles: the axioms. In the vendored articles they
are theorems of ancestor theories (bool and others) whose constants are
undefined in the importing article. Discharging them needs the linker's
lemma that reads an imported constant as its ancestor's definition
(`Link.lean` says so), then a base in which HOL's primitive axioms hold.
The inhabitedness of type-definition predicates is not carried by the
recorded definition, although the article proves it.

## Completeness

- `completeness`, `completeness_classes` (Complete): for theories with
  `HasDNE` and clean axioms, against general models (frames).
- `hasDNE_of_select` (Diaconescu): `SELECT_AX` alone gives `HasDNE`, by
  Diaconescu's argument in the ten rules; eta is not used.
  `completeness_select` and `completeness_classes_select` need no DNE
  hypothesis.
- `select_consistent`, `exists_derivModel_select` (SelectModel): the
  theory with `SELECT_AX` is consistent and has a general model.
- Restriction: completeness is about clean terms (identifier zero, arrows
  at identifier zero), which the erasure of every checker term is.

## Open

- A tooth that DNE is not derivable from the bare rules. Frames validate
  DNE (bool's carrier embeds in two-valued `Prop`), so it needs a separate
  Heyting-valued semantics with its own soundness proof for every rule.
  Not started.
- Reading imported constants through the linker; see above.
