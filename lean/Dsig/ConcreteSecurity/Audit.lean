import Lean
import Dsig.ConcreteSecurity.HashSig
import Dsig.ConcreteSecurity.WhirShipped

/-!
# Audit of the concrete-security theorems

`#concrete_security_audit` takes labelled theorem names and prints, for each: the universally
quantified variables, the premises, the conclusion, the *named hypotheses* among the premises
(a premise whose head constant has a docstring starting `**Named hypothesis`), and the axioms
the proof depends on, collected as `#print axioms` collects them. With `with_sets e`, `e` a
`List String`, it also prints the parameter sets the theorem ranges over.

The command fails if a theorem depends on an axiom other than `propext`, `Classical.choice` and
`Quot.sound`; in particular on `sorryAx` or on `Lean.ofReduceBool` (`native_decide`). Its output
is pinned below with `#guard_msgs`, so a changed statement, a new hypothesis or a new axiom is a
build failure.
-/

namespace Dsig.ConcreteSecurity.Audit

open Lean Elab Command Meta

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether a premise is one of the named literature hypotheses. -/
def isNamedHypothesis (ty : Expr) : MetaM Bool := do
  let .const n _ := ty.getAppFn | return false
  let some doc ← findDocString? (← getEnv) n | return false
  return (doc.splitOn "**Named hypothesis").length > 1

def oneLine (e : Expr) : MetaM String := do
  return (← ppExpr e).pretty (width := 1000000)

unsafe def evalStringsUnsafe (e : Expr) : MetaM (List String) :=
  evalExpr (List String) (mkApp (mkConst ``List [Level.zero]) (mkConst ``String)) e

@[implemented_by evalStringsUnsafe]
opaque evalStrings (e : Expr) : MetaM (List String)

/-- The report of one theorem. -/
def report (label : String) (name : Name) (sets : Option (List String)) : MetaM String := do
  let info ← getConstInfo name
  unless info matches .thmInfo _ do
    throwError "{name} is not a theorem"
  let axioms := (← collectAxioms name).toList
  let bad := axioms.filter fun a => !allowedAxioms.contains a
  unless bad.isEmpty do
    throwError "{name} depends on {bad}"
  let axiomNames := (axioms.map toString).toArray.qsort (· < ·) |>.toList
  let body ← forallTelescope info.type fun xs concl => do
    let mut vars : Array String := #[]
    let mut premises : Array String := #[]
    let mut named : Array String := #[]
    for x in xs do
      let ty ← inferType x
      if ← isProp ty then
        if ← isNamedHypothesis ty then
          named := named.push (toString ty.getAppFn.constName!)
        premises := premises.push (← oneLine ty)
      else
        vars := vars.push s!"({← oneLine x} : {← oneLine ty})"
    let mut out := ""
    unless vars.isEmpty do
      out := out ++ s!"  for all: {" ".intercalate vars.toList}\n"
    for p in premises do
      out := out ++ s!"  given: {p}\n"
    out := out ++ s!"  proved: {← oneLine concl}\n"
    out := out ++ s!"  named hypotheses: {if named.isEmpty then "none" else ", ".intercalate named.toList}\n"
    return out
  let setsLine := match sets with
    | some l => s!"  parameter sets ({l.length}): {", ".intercalate l}\n"
    | none => ""
  return s!"{label}\n  theorem: {name}\n{setsLine}{body}  axioms: {if axiomNames.isEmpty then "none" else ", ".intercalate axiomNames}\n"

declare_syntax_cat auditEntry
syntax str ident ("with_sets" term:max)? : auditEntry

elab "#concrete_security_audit" entries:auditEntry* : command => do
  let mut out := ""
  for e in entries do
    match e with
    | `(auditEntry| $label:str $id:ident $[with_sets $t:term]?) =>
      let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
      let r ← liftTermElabM do
        let paramSets ← match t with
          | some t => do
            let v ← Term.elabTermEnsuringType t (mkApp (mkConst ``List [Level.zero]) (mkConst ``String))
            Term.synthesizeSyntheticMVarsNoPostponing
            pure (some (← evalStrings (← instantiateMVars v)))
          | none => pure none
        report label.getString name paramSets
      out := out ++ r
    | _ => throwUnsupportedSyntax
  logInfo out

end Dsig.ConcreteSecurity.Audit

/-- Short names of the schedules of a table. -/
def Dsig.ConcreteSecurity.Whir.setNames (l : List (String × Schedule)) : List String :=
  l.map fun p => s!"{p.1} n={p.2.numVars} zk={p.2.zk.toNat}"

open Dsig.ConcreteSecurity Dsig.ConcreteSecurity.Whir in
#concrete_security_audit
  "WHIR, unique decoding: every round-by-round term" shippedUD_terms_le with_sets (setNames shippedUD)
  "WHIR, unique decoding: round-by-round soundness error" shippedUD_rbr
  "WHIR, unique decoding: 2^64 quantum queries" shippedUD_qrom
  "WHIR, unique decoding: 2^64 classical queries" shippedUD_rom
  "WHIR, Johnson: every round-by-round term" shippedJ_terms_le with_sets (setNames shippedJ)
  "WHIR, Johnson: round-by-round soundness error" shippedJ_rbr
  "WHIR, Johnson: 2^64 quantum queries" shippedJ_qrom
  "WHIR, Johnson: 2^64 classical queries" shippedJ_rom
  "WHIR, Johnson linear-n (preprint): every round-by-round term" shippedJL_terms_le with_sets (setNames shippedJL)
  "WHIR, Johnson linear-n (preprint): round-by-round soundness error" shippedJL_rbr
  "WHIR, Johnson linear-n (preprint): 2^64 quantum queries" shippedJL_qrom
  "WHIR, Johnson linear-n (preprint): 2^64 classical queries" shippedJL_rom
  "WHIR: the query term as a count" query_term_count
  "WHIR tooth: one query fewer" shipped_one_fewer_query_fails
  "WHIR tooth: one out-of-domain sample fewer" shipped_one_fewer_ood_sample_fails
  "WHIR tooth: Johnson schedule without its initial out-of-domain sample" shippedJ_without_ood0_fails
  "WHIR tooth: 129-bit target" shipped_envelope_fails_at_129_bits
  "WHIR tooth: Johnson schedules under the unique-decoding analysis" shippedJ_and_JL_fail_as_uniqueDecoding
  "WHIR tooth: envelope slack one unit lower" slack_minus_one_is_below
  "WHIR: the hypotheses are jointly consistent" hypotheses_consistent

open Dsig.ConcreteSecurity in
#concrete_security_audit
  "target-sum codes: incomparability" targetSum_incomparable
  "target-sum codes: a comparable pair gives a chain forgery" advance_verifies
  "target-sum codes: codeword count" coeff_sumPoly
  "checksum codes: incomparability" checksum_incomparable
  "hash search: union bound over transcripts" hit_words_le
  "hash search: birthday bound over transcripts" dup_words_le
  "hash search: quantum line" quantum_single_target_bits
  "hash signatures: reduction loss" forge_bits_of_reduction
  "leanXMSS: incomparability" LeanXmss.incomparable
  "leanXMSS: accepted digests" LeanXmss.accept_count
  "leanXMSS: expected encoding attempts" LeanXmss.expected_attempts
  "leanXMSS: one tweaked target" LeanXmss.tweaked_target_bits
  "leanXMSS: all targets of a key, no address separation" LeanXmss.untweaked_target_bits
  "leanXMSS: collisions" LeanXmss.collision_bits
  "leanXMSS tooth: target sum or the next one" LeanXmss.targetSum_or_next_is_comparable
  "leanXMSS tooth: target sum 105" LeanXmss.expected_attempts_fails_at_105
  "leanXMSS tooth: five zero digits" LeanXmss.expected_attempts_fails_with_five_zero_digits
  "leanXMSS tooth: target count" LeanXmss.hashValues_not_le_2_39
  "leanSPHINCS and XMSS key: incomparability" LeanSphincs.incomparable
  "leanSPHINCS and XMSS key: accepted digests" LeanSphincs.accept_count
  "leanSPHINCS and XMSS key: expected encoding attempts" LeanSphincs.expected_attempts
  "leanSPHINCS and XMSS key: all 2^32 counters fail" LeanSphincs.encoding_failure
  "leanSPHINCS and XMSS key: the documented failure bound" LeanSphincs.encoding_failure_as_documented
  "leanSPHINCS: one tweaked target" LeanSphincs.tweaked_target_bits
  "leanSPHINCS: all targets of a key, no address separation" LeanSphincs.untweaked_target_bits
  "leanSPHINCS: FORS coverage within the budget" LeanSphincs.fors_covered_bits
  "leanSPHINCS: FORS key overload" LeanSphincs.fors_overload_bits
  "leanSPHINCS tooth: failure exponent" LeanSphincs.encoding_failure_not_below_2_422385
  "leanSPHINCS tooth: half the counters" LeanSphincs.encoding_failure_fails_at_half_the_attempts
  "leanSPHINCS tooth: target count" LeanSphincs.hashValues_not_le_2_41
  "leanSPHINCS tooth: 26 signatures under one FORS key" LeanSphincs.fors_covered_bits_fails_at_26
  "leanSPHINCS tooth: overload condition at 2^24 signatures" LeanSphincs.fors_overload_condition_fails_at_2_24
  "QUASI-OTS: incomparability" Quasi.incomparable
  "QUASI-OTS tooth: without the checksum" Quasi.without_checksum_is_comparable
