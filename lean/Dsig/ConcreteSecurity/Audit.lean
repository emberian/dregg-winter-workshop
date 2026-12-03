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

/--
info: WHIR, unique decoding: every round-by-round term
  theorem: Dsig.ConcreteSecurity.Whir.shippedUD_terms_le
  parameter sets (7): shipped n=7 zk=0, shipped n=8 zk=0, shipped n=9 zk=0, shipped n=10 zk=0, shipped n=11 zk=0, shipped n=30 zk=0, shipped n=30 zk=1
  for all: (p : String × Schedule)
  given: p ∈ shippedUD
  proved: (∀ (t : Frac), t ∈ terms p.snd → t ≤ budget (kBound p.snd)) ∧ budget (kBound p.snd) ≤ Frac.twoNeg 264
  named hypotheses: none
  axioms: Quot.sound, propext
WHIR, unique decoding: round-by-round soundness error
  theorem: Dsig.ConcreteSecurity.Whir.shippedUD_rbr
  for all: (U : Unmodelled) (p : String × Schedule)
  given: BCIKS20_Thm1_4_UniqueDecoding U
  given: ACFY24_Thm5_2_RbrTerms U
  given: ProofOfWork_RbrTerms_AsAnalysed U
  given: p ∈ shippedUD
  proved: U.rbr p.snd ≤ Frac.twoNeg 264
  named hypotheses: Dsig.ConcreteSecurity.Whir.BCIKS20_Thm1_4_UniqueDecoding, Dsig.ConcreteSecurity.Whir.ACFY24_Thm5_2_RbrTerms, Dsig.ConcreteSecurity.Whir.ProofOfWork_RbrTerms_AsAnalysed
  axioms: Quot.sound, propext
WHIR, unique decoding: 2^64 quantum queries
  theorem: Dsig.ConcreteSecurity.Whir.shippedUD_qrom
  for all: (U : Unmodelled) (p : String × Schedule)
  given: BCIKS20_Thm1_4_UniqueDecoding U
  given: ACFY24_Thm5_2_RbrTerms U
  given: ProofOfWork_RbrTerms_AsAnalysed U
  given: CDHZ25_QromEnvelope U
  given: p ∈ shippedUD
  proved: U.qrom p.snd logQueryBudget ≤ Frac.twoNeg targetBits
  named hypotheses: Dsig.ConcreteSecurity.Whir.BCIKS20_Thm1_4_UniqueDecoding, Dsig.ConcreteSecurity.Whir.ACFY24_Thm5_2_RbrTerms, Dsig.ConcreteSecurity.Whir.ProofOfWork_RbrTerms_AsAnalysed, Dsig.ConcreteSecurity.Whir.CDHZ25_QromEnvelope
  axioms: Quot.sound, propext
WHIR, unique decoding: 2^64 classical queries
  theorem: Dsig.ConcreteSecurity.Whir.shippedUD_rom
  for all: (U : Unmodelled) (p : String × Schedule)
  given: BCIKS20_Thm1_4_UniqueDecoding U
  given: ACFY24_Thm5_2_RbrTerms U
  given: ProofOfWork_RbrTerms_AsAnalysed U
  given: RomEnvelope_AsStated U
  given: p ∈ shippedUD
  proved: U.rom p.snd logQueryBudget ≤ Frac.twoNeg 200
  named hypotheses: Dsig.ConcreteSecurity.Whir.BCIKS20_Thm1_4_UniqueDecoding, Dsig.ConcreteSecurity.Whir.ACFY24_Thm5_2_RbrTerms, Dsig.ConcreteSecurity.Whir.ProofOfWork_RbrTerms_AsAnalysed, Dsig.ConcreteSecurity.Whir.RomEnvelope_AsStated
  axioms: Quot.sound, propext
WHIR, Johnson linear-n (preprint): every round-by-round term
  theorem: Dsig.ConcreteSecurity.Whir.shippedJL_terms_le
  parameter sets (76): shipped n=8 zk=1, shipped n=9 zk=1, shipped n=10 zk=1, shipped n=11 zk=1, shipped n=12 zk=0, shipped n=12 zk=1, shipped n=13 zk=0, shipped n=13 zk=1, shipped n=14 zk=0, shipped n=14 zk=1, shipped n=15 zk=0, shipped n=15 zk=1, shipped n=16 zk=0, shipped n=16 zk=1, shipped n=17 zk=0, shipped n=17 zk=1, shipped n=18 zk=0, shipped n=18 zk=1, shipped n=19 zk=0, shipped n=19 zk=1, shipped n=20 zk=0, shipped n=20 zk=1, shipped n=21 zk=0, shipped n=21 zk=1, shipped n=22 zk=0, shipped n=22 zk=1, shipped n=23 zk=0, shipped n=23 zk=1, shipped n=24 zk=0, shipped n=24 zk=1, shipped n=25 zk=0, shipped n=25 zk=1, shipped n=26 zk=0, shipped n=26 zk=1, shipped n=27 zk=0, shipped n=27 zk=1, shipped n=28 zk=0, shipped n=28 zk=1, shipped n=29 zk=0, shipped n=29 zk=1, regime n=8 zk=1, regime n=9 zk=1, regime n=10 zk=1, regime n=11 zk=1, regime n=12 zk=1, regime n=13 zk=1, regime n=14 zk=1, regime n=15 zk=1, regime n=16 zk=1, regime n=17 zk=1, regime n=18 zk=1, regime n=19 zk=1, regime n=20 zk=1, regime n=21 zk=1, regime n=22 zk=1, regime n=23 zk=1, optimized n=11 zk=1, optimized n=12 zk=1, optimized n=13 zk=1, optimized n=14 zk=1, optimized n=15 zk=1, optimized n=16 zk=1, optimized n=17 zk=1, optimized n=18 zk=1, optimized n=19 zk=1, optimized n=20 zk=1, optimized n=21 zk=1, optimized n=22 zk=1, optimized n=23 zk=1, optimized n=24 zk=1, optimized n=25 zk=1, optimized n=26 zk=1, optimized n=27 zk=1, optimized n=28 zk=1, optimized n=29 zk=1, optimized n=30 zk=1
  for all: (p : String × Schedule)
  given: p ∈ shippedJL
  proved: (∀ (t : Frac), t ∈ terms p.snd → t ≤ budget (kBound p.snd)) ∧ budget (kBound p.snd) ≤ Frac.twoNeg 264
  named hypotheses: none
  axioms: Quot.sound, propext
WHIR, Johnson linear-n (preprint): round-by-round soundness error
  theorem: Dsig.ConcreteSecurity.Whir.shippedJL_rbr
  for all: (U : Unmodelled) (p : String × Schedule)
  given: DKT26_Thm5_12_JohnsonLinear_Preprint U
  given: ACFY24_Thm5_2_RbrTerms U
  given: ProofOfWork_RbrTerms_AsAnalysed U
  given: p ∈ shippedJL
  proved: U.rbr p.snd ≤ Frac.twoNeg 264
  named hypotheses: Dsig.ConcreteSecurity.Whir.DKT26_Thm5_12_JohnsonLinear_Preprint, Dsig.ConcreteSecurity.Whir.ACFY24_Thm5_2_RbrTerms, Dsig.ConcreteSecurity.Whir.ProofOfWork_RbrTerms_AsAnalysed
  axioms: Quot.sound, propext
WHIR, Johnson linear-n (preprint): 2^64 quantum queries
  theorem: Dsig.ConcreteSecurity.Whir.shippedJL_qrom
  for all: (U : Unmodelled) (p : String × Schedule)
  given: DKT26_Thm5_12_JohnsonLinear_Preprint U
  given: ACFY24_Thm5_2_RbrTerms U
  given: ProofOfWork_RbrTerms_AsAnalysed U
  given: CDHZ25_QromEnvelope U
  given: p ∈ shippedJL
  proved: U.qrom p.snd logQueryBudget ≤ Frac.twoNeg targetBits
  named hypotheses: Dsig.ConcreteSecurity.Whir.DKT26_Thm5_12_JohnsonLinear_Preprint, Dsig.ConcreteSecurity.Whir.ACFY24_Thm5_2_RbrTerms, Dsig.ConcreteSecurity.Whir.ProofOfWork_RbrTerms_AsAnalysed, Dsig.ConcreteSecurity.Whir.CDHZ25_QromEnvelope
  axioms: Quot.sound, propext
WHIR, Johnson linear-n (preprint): 2^64 classical queries
  theorem: Dsig.ConcreteSecurity.Whir.shippedJL_rom
  for all: (U : Unmodelled) (p : String × Schedule)
  given: DKT26_Thm5_12_JohnsonLinear_Preprint U
  given: ACFY24_Thm5_2_RbrTerms U
  given: ProofOfWork_RbrTerms_AsAnalysed U
  given: RomEnvelope_AsStated U
  given: p ∈ shippedJL
  proved: U.rom p.snd logQueryBudget ≤ Frac.twoNeg 200
  named hypotheses: Dsig.ConcreteSecurity.Whir.DKT26_Thm5_12_JohnsonLinear_Preprint, Dsig.ConcreteSecurity.Whir.ACFY24_Thm5_2_RbrTerms, Dsig.ConcreteSecurity.Whir.ProofOfWork_RbrTerms_AsAnalysed, Dsig.ConcreteSecurity.Whir.RomEnvelope_AsStated
  axioms: Quot.sound, propext
WHIR pairs: every pair passes the check
  theorem: Dsig.ConcreteSecurity.Whir.shippedPairs_checked
  proved: shippedPairs.all pairCheck = true
  named hypotheses: none
  axioms: none
WHIR pairs, unique decoding: round-by-round soundness error
  theorem: Dsig.ConcreteSecurity.Whir.shippedPairsUD_rbr
  for all: (U : Unmodelled) (rbrPair : PairSchedule → Frac) (p : PairSchedule)
  given: BCIKS20_Thm1_4_UniqueDecoding U
  given: PairRbrTerms_AsAnalysed U rbrPair
  given: PairProofOfWork_RbrTerms_AsAnalysed U rbrPair
  given: p ∈ shippedPairsUD
  proved: rbrPair p ≤ Frac.twoNeg 264
  named hypotheses: Dsig.ConcreteSecurity.Whir.BCIKS20_Thm1_4_UniqueDecoding, Dsig.ConcreteSecurity.Whir.PairRbrTerms_AsAnalysed, Dsig.ConcreteSecurity.Whir.PairProofOfWork_RbrTerms_AsAnalysed
  axioms: Quot.sound, propext
WHIR pairs, Johnson linear-n: round-by-round soundness error
  theorem: Dsig.ConcreteSecurity.Whir.shippedPairsJL_rbr
  for all: (U : Unmodelled) (rbrPair : PairSchedule → Frac) (p : PairSchedule)
  given: DKT26_Thm5_12_JohnsonLinear_Preprint U
  given: PairRbrTerms_AsAnalysed U rbrPair
  given: PairProofOfWork_RbrTerms_AsAnalysed U rbrPair
  given: p ∈ shippedPairsJL
  proved: rbrPair p ≤ Frac.twoNeg 264
  named hypotheses: Dsig.ConcreteSecurity.Whir.DKT26_Thm5_12_JohnsonLinear_Preprint, Dsig.ConcreteSecurity.Whir.PairRbrTerms_AsAnalysed, Dsig.ConcreteSecurity.Whir.PairProofOfWork_RbrTerms_AsAnalysed
  axioms: Quot.sound, propext
WHIR pairs, unique decoding: 2^64 quantum queries
  theorem: Dsig.ConcreteSecurity.Whir.shippedPairsUD_qrom
  for all: (U : Unmodelled) (rbrPair : PairSchedule → Frac) (qromPair : PairSchedule → Nat → Frac) (p : PairSchedule)
  given: BCIKS20_Thm1_4_UniqueDecoding U
  given: PairRbrTerms_AsAnalysed U rbrPair
  given: PairProofOfWork_RbrTerms_AsAnalysed U rbrPair
  given: PairQromEnvelope rbrPair qromPair
  given: p ∈ shippedPairsUD
  proved: qromPair p logQueryBudget ≤ Frac.twoNeg targetBits
  named hypotheses: Dsig.ConcreteSecurity.Whir.BCIKS20_Thm1_4_UniqueDecoding, Dsig.ConcreteSecurity.Whir.PairRbrTerms_AsAnalysed, Dsig.ConcreteSecurity.Whir.PairProofOfWork_RbrTerms_AsAnalysed, Dsig.ConcreteSecurity.Whir.PairQromEnvelope
  axioms: Quot.sound, propext
WHIR pairs, Johnson linear-n: 2^64 quantum queries
  theorem: Dsig.ConcreteSecurity.Whir.shippedPairsJL_qrom
  for all: (U : Unmodelled) (rbrPair : PairSchedule → Frac) (qromPair : PairSchedule → Nat → Frac) (p : PairSchedule)
  given: DKT26_Thm5_12_JohnsonLinear_Preprint U
  given: PairRbrTerms_AsAnalysed U rbrPair
  given: PairProofOfWork_RbrTerms_AsAnalysed U rbrPair
  given: PairQromEnvelope rbrPair qromPair
  given: p ∈ shippedPairsJL
  proved: qromPair p logQueryBudget ≤ Frac.twoNeg targetBits
  named hypotheses: Dsig.ConcreteSecurity.Whir.DKT26_Thm5_12_JohnsonLinear_Preprint, Dsig.ConcreteSecurity.Whir.PairRbrTerms_AsAnalysed, Dsig.ConcreteSecurity.Whir.PairProofOfWork_RbrTerms_AsAnalysed, Dsig.ConcreteSecurity.Whir.PairQromEnvelope
  axioms: Quot.sound, propext
WHIR: the query term as a count
  theorem: Dsig.ConcreteSecurity.Whir.query_term_count
  for all: (n : Nat) (t : Nat) (agree : Nat → Bool) (theta : Frac)
  given: List.countP agree (List.range n) * theta.den ≤ theta.num * n
  proved: List.countP (fun w => w.all agree) (words n t) * theta.den ^ t ≤ theta.num ^ t * n ^ t
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
WHIR negative check: one query fewer
  theorem: Dsig.ConcreteSecurity.Whir.shipped_one_fewer_query_fails
  proved: ((shippedUD ++ shippedJL).all fun p => queriesTight p.snd) = true
  named hypotheses: none
  axioms: none
WHIR negative check: one out-of-domain sample fewer
  theorem: Dsig.ConcreteSecurity.Whir.shipped_one_fewer_ood_sample_fails
  proved: ((shippedUD ++ shippedJL).all fun p => oodTight p.snd) = true
  named hypotheses: none
  axioms: none
WHIR negative check: Johnson-linear, one query fewer fails check
  theorem: Dsig.ConcreteSecurity.Whir.shippedJL_check_fails_with_one_fewer_query
  proved: (shippedJL.all fun p => check p.snd && (List.range p.snd.rounds.length).all fun i => !check (fewerQueries p.snd i)) = true
  named hypotheses: none
  axioms: none
WHIR negative check: Johnson-linear, eta one lower
  theorem: Dsig.ConcreteSecurity.Whir.shippedJL_smaller_eta_fails
  proved: ((List.filter (fun p => !(p.fst == "regime" && p.snd.numVars == 23)) shippedJL).all fun p => etaTight p.snd) = true
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
WHIR: the one round with eta slack
  theorem: Dsig.ConcreteSecurity.Whir.shippedJLRegime_n23_eta_slack
  proved: ((List.filter (fun p => p.snd.numVars == 23) shippedJLRegime).all fun p => termsOk (smallerEta p.snd 0) && (List.range' 1 (p.snd.rounds.length - 1)).all fun i => !termsOk (smallerEta p.snd i)) = true
  named hypotheses: none
  axioms: none
WHIR negative check: pairs, one query fewer
  theorem: Dsig.ConcreteSecurity.Whir.shippedPairs_one_fewer_query_fails
  proved: (shippedPairs.all fun p => (List.range (p.g.length + 1)).all fun i => !pairCheck (p.fewerQueries i)) = true
  named hypotheses: none
  axioms: none
WHIR negative check: pairs, eta one lower in a round of G
  theorem: Dsig.ConcreteSecurity.Whir.shippedPairsJL_smaller_eta_fails
  proved: shippedPairsJL.all pairEtaTight = true
  named hypotheses: none
  axioms: none
WHIR: 400-bit Merkle QROM BHT collision bound
  theorem: Dsig.ConcreteSecurity.Whir.merkle400Collision_le_195
  proved: merkle400CollisionBound logQueryBudget ≤ Frac.twoNeg 195
  named hypotheses: none
  axioms: none
WHIR negative check: 129-bit target
  theorem: Dsig.ConcreteSecurity.Whir.shipped_envelope_fails_at_129_bits
  proved: ((shippedUD ++ shippedJL).all fun p => !decide (qromEnvelope logQueryBudget (challengeRounds p.snd) (budget (kBound p.snd)) ≤ Frac.twoNeg (targetBits + 1))) = true
  named hypotheses: none
  axioms: none
WHIR negative check: pairs, 129-bit target
  theorem: Dsig.ConcreteSecurity.Whir.shippedPairs_envelope_fails_at_129_bits
  proved: (shippedPairs.all fun p => !decide (qromEnvelope logQueryBudget (pairChallengeRounds p) (budget (pairKBound p)) ≤ Frac.twoNeg (targetBits + 1))) = true
  named hypotheses: none
  axioms: none
WHIR negative check: Johnson-linear schedules under the unique-decoding analysis
  theorem: Dsig.ConcreteSecurity.Whir.shippedJL_fails_as_uniqueDecoding
  proved: (shippedJL.all fun p => !check (asRegime Regime.uniqueDecoding p.snd)) = true
  named hypotheses: none
  axioms: none
WHIR negative check: envelope slack one unit lower
  theorem: Dsig.ConcreteSecurity.Whir.slack_minus_one_is_below
  proved: ¬2 ^ 23 * (10 ^ 6) ^ 1000 ≤ (slackNum - 1) ^ 1000
  named hypotheses: none
  axioms: none
WHIR: the hypotheses are jointly consistent
  theorem: Dsig.ConcreteSecurity.Whir.hypotheses_consistent
  proved: BCIKS20_Thm1_4_UniqueDecoding Unmodelled.consistencyWitness ∧ BCIKS20_Thm1_5_Johnson Unmodelled.consistencyWitness ∧ DKT26_Thm5_12_JohnsonLinear_Preprint Unmodelled.consistencyWitness ∧ ACFY24_Thm5_2_RbrTerms Unmodelled.consistencyWitness ∧ ProofOfWork_RbrTerms_AsAnalysed Unmodelled.consistencyWitness ∧ CDHZ25_QromEnvelope Unmodelled.consistencyWitness ∧ RomEnvelope_AsStated Unmodelled.consistencyWitness
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
WHIR pairs: the pair hypotheses are satisfiable
  theorem: Dsig.ConcreteSecurity.Whir.pair_hypotheses_consistent
  proved: PairRbrTerms_AsAnalysed Unmodelled.consistencyWitness toyPairFloorRbr ∧ PairProofOfWork_RbrTerms_AsAnalysed Unmodelled.consistencyWitness toyPairFloorRbr ∧ PairQromEnvelope toyPairFloorRbr toyPairFloorQrom
  named hypotheses: none
  axioms: propext
-/
#guard_msgs in
open Dsig.ConcreteSecurity Dsig.ConcreteSecurity.Whir in
#concrete_security_audit
  "WHIR, unique decoding: every round-by-round term" shippedUD_terms_le with_sets (setNames shippedUD)
  "WHIR, unique decoding: round-by-round soundness error" shippedUD_rbr
  "WHIR, unique decoding: 2^64 quantum queries" shippedUD_qrom
  "WHIR, unique decoding: 2^64 classical queries" shippedUD_rom
  "WHIR, Johnson linear-n (preprint): every round-by-round term" shippedJL_terms_le with_sets (setNames shippedJL)
  "WHIR, Johnson linear-n (preprint): round-by-round soundness error" shippedJL_rbr
  "WHIR, Johnson linear-n (preprint): 2^64 quantum queries" shippedJL_qrom
  "WHIR, Johnson linear-n (preprint): 2^64 classical queries" shippedJL_rom
  "WHIR pairs: every pair passes the check" shippedPairs_checked
  "WHIR pairs, unique decoding: round-by-round soundness error" shippedPairsUD_rbr
  "WHIR pairs, Johnson linear-n: round-by-round soundness error" shippedPairsJL_rbr
  "WHIR pairs, unique decoding: 2^64 quantum queries" shippedPairsUD_qrom
  "WHIR pairs, Johnson linear-n: 2^64 quantum queries" shippedPairsJL_qrom
  "WHIR: the query term as a count" query_term_count
  "WHIR negative check: one query fewer" shipped_one_fewer_query_fails
  "WHIR negative check: one out-of-domain sample fewer" shipped_one_fewer_ood_sample_fails
  "WHIR negative check: Johnson-linear, one query fewer fails check" shippedJL_check_fails_with_one_fewer_query
  "WHIR negative check: Johnson-linear, eta one lower" shippedJL_smaller_eta_fails
  "WHIR: the one round with eta slack" shippedJLRegime_n23_eta_slack
  "WHIR negative check: pairs, one query fewer" shippedPairs_one_fewer_query_fails
  "WHIR negative check: pairs, eta one lower in a round of G" shippedPairsJL_smaller_eta_fails
  "WHIR: 400-bit Merkle QROM BHT collision bound" merkle400Collision_le_195
  "WHIR negative check: 129-bit target" shipped_envelope_fails_at_129_bits
  "WHIR negative check: pairs, 129-bit target" shippedPairs_envelope_fails_at_129_bits
  "WHIR negative check: Johnson-linear schedules under the unique-decoding analysis" shippedJL_fails_as_uniqueDecoding
  "WHIR negative check: envelope slack one unit lower" slack_minus_one_is_below
  "WHIR: the hypotheses are jointly consistent" hypotheses_consistent
  "WHIR pairs: the pair hypotheses are satisfiable" pair_hypotheses_consistent

/--
info: target-sum codes: incomparability
  theorem: Dsig.ConcreteSecurity.targetSum_incomparable
  for all: (base : Nat) (digits : Nat) (target : Nat) (x : List Nat) (y : List Nat)
  given: IsCodeword base digits target x
  given: IsCodeword base digits target y
  given: Dominated x y
  proved: x = y
  named hypotheses: none
  axioms: Quot.sound, propext
target-sum codes: a comparable pair gives a chain forgery
  theorem: Dsig.ConcreteSecurity.advance_verifies
  for all: (α : Type u_1) (f : Nat → α → α) (top : Nat) (ends : List α) (x : List Nat) (y : List Nat) (sig : List α)
  given: ChainVerifies f top ends x sig
  given: Dominated x y
  given: ∀ (i : Nat) (h : i < y.length), y[i] ≤ top
  proved: ChainVerifies f top ends y (advance f x y sig)
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
target-sum codes: codeword count
  theorem: Dsig.ConcreteSecurity.coeff_sumPoly
  for all: (base : Nat) (digits : Nat) (target : Nat)
  proved: coeff (sumPoly base digits) target = codewordCount base digits target
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
checksum codes: incomparability
  theorem: Dsig.ConcreteSecurity.checksum_incomparable
  for all: (base : Nat) (top : Nat) (m : List Nat) (c : List Nat) (m' : List Nat) (c' : List Nat)
  given: 0 < base
  given: IsChecksumCodeword base top m c
  given: IsChecksumCodeword base top m' c'
  given: Dominated m m'
  given: Dominated c c'
  proved: m = m' ∧ c = c'
  named hypotheses: none
  axioms: Quot.sound, propext
hash search: union bound over transcripts
  theorem: Dsig.ConcreteSecurity.hit_words_le
  for all: (D : Nat) (q : Nat) (target : Nat → Bool)
  proved: hitCount D q target * D ≤ q * List.countP target (List.range D) * D ^ q
  named hypotheses: none
  axioms: Quot.sound, propext
hash search: birthday bound over transcripts
  theorem: Dsig.ConcreteSecurity.dup_words_le
  for all: (D : Nat) (q : Nat)
  proved: 2 * dupCount D q * D ≤ q * (q - 1) * D ^ q
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
hash search: quantum line
  theorem: Dsig.ConcreteSecurity.quantum_single_target_bits
  for all: (b : Nat) (k : Nat) (succ : Nat → Frac) (q : Nat)
  given: 3 + 2 * k ≤ b
  given: HRS16_Thm1_AvgSearch (2 ^ b) 1 ⋯ succ
  given: q + 1 ≤ 2 ^ k
  proved: succ q ≤ Frac.twoNeg (b - 3 - 2 * k)
  named hypotheses: Dsig.ConcreteSecurity.HRS16_Thm1_AvgSearch
  axioms: Quot.sound, propext
hash signatures: reduction loss
  theorem: Dsig.ConcreteSecurity.forge_bits_of_reduction
  for all: (b : Nat) (loss : Nat) (l : Nat) (k : Nat) (forge : Nat → Frac) (q : Nat)
  given: TweakableHashReduction b loss forge
  given: loss ≤ 2 ^ l
  given: k + l ≤ b
  given: q ≤ 2 ^ k
  proved: forge q ≤ Frac.twoNeg (b - k - l)
  named hypotheses: Dsig.ConcreteSecurity.TweakableHashReduction
  axioms: Quot.sound, propext
leanXMSS: incomparability
  theorem: Dsig.ConcreteSecurity.LeanXmss.incomparable
  for all: (x : List Nat) (y : List Nat)
  given: IsCodeword LeanXmss.chainLen LeanXmss.v LeanXmss.targetSum x
  given: IsCodeword LeanXmss.chainLen LeanXmss.v LeanXmss.targetSum y
  given: Dominated x y
  proved: x = y
  named hypotheses: none
  axioms: Quot.sound, propext
leanXMSS: accepted digests
  theorem: Dsig.ConcreteSecurity.LeanXmss.accept_count
  proved: acceptCount LeanXmss.chainLen LeanXmss.v LeanXmss.zeroDigits LeanXmss.targetSum = LeanXmss.accepted
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
leanXMSS: expected encoding attempts
  theorem: Dsig.ConcreteSecurity.LeanXmss.expected_attempts
  proved: LeanXmss.accepted * 1051863 ≤ 2 ^ LeanXmss.hashBits ∧ 2 ^ LeanXmss.hashBits < LeanXmss.accepted * 1051864
  named hypotheses: none
  axioms: none
leanXMSS: one tweaked target
  theorem: Dsig.ConcreteSecurity.LeanXmss.tweaked_target_bits
  for all: (k : Nat) (q : Nat) (t : Nat)
  given: t < 2 ^ LeanXmss.hashBits
  given: k ≤ LeanXmss.hashBits
  given: q ≤ 2 ^ k
  proved: (hitCount (2 ^ LeanXmss.hashBits) q fun x => x == t) * 2 ^ (LeanXmss.hashBits - k) ≤ (2 ^ LeanXmss.hashBits) ^ q
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
leanXMSS: all targets of a key, no address separation
  theorem: Dsig.ConcreteSecurity.LeanXmss.untweaked_target_bits
  for all: (k : Nat) (q : Nat) (target : Nat → Bool)
  given: List.countP target (List.range (2 ^ LeanXmss.hashBits)) ≤ LeanXmss.hashValues
  given: k + 40 ≤ LeanXmss.hashBits
  given: q ≤ 2 ^ k
  proved: hitCount (2 ^ LeanXmss.hashBits) q target * 2 ^ (LeanXmss.hashBits - (k + 40)) ≤ (2 ^ LeanXmss.hashBits) ^ q
  named hypotheses: none
  axioms: Quot.sound, propext
leanXMSS: collisions
  theorem: Dsig.ConcreteSecurity.LeanXmss.collision_bits
  for all: (k : Nat) (q : Nat)
  given: k ≤ LeanXmss.hashBits + 1
  given: q * (q - 1) ≤ 2 ^ k
  proved: dupCount (2 ^ LeanXmss.hashBits) q * 2 ^ (LeanXmss.hashBits + 1 - k) ≤ (2 ^ LeanXmss.hashBits) ^ q
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
leanXMSS falsifier: target sum or the next one
  theorem: Dsig.ConcreteSecurity.LeanXmss.targetSum_or_next_is_comparable
  proved: ∃ x y, x.length = LeanXmss.v ∧ y.length = LeanXmss.v ∧ (∀ (d : Nat), d ∈ x → d < LeanXmss.chainLen) ∧ (∀ (d : Nat), d ∈ y → d < LeanXmss.chainLen) ∧ x.sum = LeanXmss.targetSum ∧ y.sum = LeanXmss.targetSum + 1 ∧ Dominated x y ∧ x ≠ y
  named hypotheses: none
  axioms: propext
leanXMSS falsifier: target sum 105
  theorem: Dsig.ConcreteSecurity.LeanXmss.expected_attempts_fails_at_105
  proved: acceptCount LeanXmss.chainLen LeanXmss.v LeanXmss.zeroDigits (LeanXmss.targetSum - 1) = 418268936678330289015786440197164 ∧ ¬(418268936678330289015786440197164 * 1051863 ≤ 2 ^ LeanXmss.hashBits ∧ 2 ^ LeanXmss.hashBits < 418268936678330289015786440197164 * 1051864)
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
leanXMSS falsifier: five zero digits
  theorem: Dsig.ConcreteSecurity.LeanXmss.expected_attempts_fails_with_five_zero_digits
  proved: acceptCount LeanXmss.chainLen (LeanXmss.v + 1) (LeanXmss.zeroDigits - 1) LeanXmss.targetSum = 1944614155039269814297165466749404 ∧ ¬(1944614155039269814297165466749404 * 1051863 ≤ 2 ^ LeanXmss.hashBits ∧ 2 ^ LeanXmss.hashBits < 1944614155039269814297165466749404 * 1051864)
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
leanXMSS falsifier: target count
  theorem: Dsig.ConcreteSecurity.LeanXmss.hashValues_not_le_2_39
  proved: ¬LeanXmss.hashValues ≤ 2 ^ 39
  named hypotheses: none
  axioms: none
leanSPHINCS and XMSS key: incomparability
  theorem: Dsig.ConcreteSecurity.LeanSphincs.incomparable
  for all: (x : List Nat) (y : List Nat)
  given: IsCodeword LeanSphincs.chainLen LeanSphincs.v LeanSphincs.targetSum x
  given: IsCodeword LeanSphincs.chainLen LeanSphincs.v LeanSphincs.targetSum y
  given: Dominated x y
  proved: x = y
  named hypotheses: none
  axioms: Quot.sound, propext
leanSPHINCS and XMSS key: accepted digests
  theorem: Dsig.ConcreteSecurity.LeanSphincs.accept_count
  proved: codewordCount LeanSphincs.chainLen LeanSphincs.v LeanSphincs.targetSum = LeanSphincs.accepted
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
leanSPHINCS and XMSS key: expected encoding attempts
  theorem: Dsig.ConcreteSecurity.LeanSphincs.expected_attempts
  proved: LeanSphincs.accepted * 14670 ≤ 2 ^ LeanSphincs.hashBits ∧ 2 ^ LeanSphincs.hashBits < LeanSphincs.accepted * 14671
  named hypotheses: none
  axioms: none
leanSPHINCS and XMSS key: all 2^32 counters fail
  theorem: Dsig.ConcreteSecurity.LeanSphincs.encoding_failure
  proved: (2 ^ LeanSphincs.hashBits - LeanSphincs.accepted) ^ 2 ^ LeanSphincs.logMaxAttempts * 2 ^ 422384 ≤ (2 ^ LeanSphincs.hashBits) ^ 2 ^ LeanSphincs.logMaxAttempts
  named hypotheses: none
  axioms: Quot.sound, propext
leanSPHINCS and XMSS key: the documented failure bound
  theorem: Dsig.ConcreteSecurity.LeanSphincs.encoding_failure_as_documented
  proved: (2 ^ LeanSphincs.hashBits - LeanSphincs.accepted) ^ 2 ^ LeanSphincs.logMaxAttempts * 2 ^ 378193 ≤ (2 ^ LeanSphincs.hashBits) ^ 2 ^ LeanSphincs.logMaxAttempts
  named hypotheses: none
  axioms: Quot.sound, propext
leanSPHINCS: one tweaked target
  theorem: Dsig.ConcreteSecurity.LeanSphincs.tweaked_target_bits
  for all: (k : Nat) (q : Nat) (t : Nat)
  given: t < 2 ^ LeanSphincs.hashBits
  given: k ≤ LeanSphincs.hashBits
  given: q ≤ 2 ^ k
  proved: (hitCount (2 ^ LeanSphincs.hashBits) q fun x => x == t) * 2 ^ (LeanSphincs.hashBits - k) ≤ (2 ^ LeanSphincs.hashBits) ^ q
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
leanSPHINCS: all targets of a key, no address separation
  theorem: Dsig.ConcreteSecurity.LeanSphincs.untweaked_target_bits
  for all: (k : Nat) (q : Nat) (target : Nat → Bool)
  given: List.countP target (List.range (2 ^ LeanSphincs.hashBits)) ≤ LeanSphincs.hashValues
  given: k + 42 ≤ LeanSphincs.hashBits
  given: q ≤ 2 ^ k
  proved: hitCount (2 ^ LeanSphincs.hashBits) q target * 2 ^ (LeanSphincs.hashBits - (k + 42)) ≤ (2 ^ LeanSphincs.hashBits) ^ q
  named hypotheses: none
  axioms: Quot.sound, propext
leanSPHINCS: FORS coverage within the budget
  theorem: Dsig.ConcreteSecurity.LeanSphincs.fors_covered_bits
  for all: (revealed : List (Nat → Bool))
  given: revealed.length = LeanSphincs.forsTrees
  given: ∀ (p : Nat → Bool), p ∈ revealed → List.countP p (List.range (2 ^ LeanSphincs.forsHeight)) ≤ LeanSphincs.forsBudget
  proved: List.countP (satAll revealed) (words (2 ^ LeanSphincs.forsHeight) LeanSphincs.forsTrees) * 2 ^ 128 ≤ (2 ^ LeanSphincs.forsHeight) ^ LeanSphincs.forsTrees
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
leanSPHINCS: FORS key overload
  theorem: Dsig.ConcreteSecurity.LeanSphincs.fors_overload_bits
  for all: (q : Nat)
  given: q ≤ 2 ^ 23
  proved: loadedCount LeanSphincs.forsKeys q (LeanSphincs.forsBudget + 1) * 2 ^ 128 ≤ LeanSphincs.forsKeys ^ q
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
FORS: covered forgery positions
  theorem: Dsig.ConcreteSecurity.fors_cover_le
  for all: (K : Nat) (L : Nat) (t : Nat) (q : Nat) (γ : Nat) (sel : List Nat → Nat → List Nat)
  proved: forsCoverCount K L t q sel * K ^ (γ + 1) ≤ K ^ (q + 1) * (choose q (γ + 1) * L ^ t + γ ^ t * K ^ (γ + 1))
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
leanSPHINCS: FORS forgery position within 2^24 signatures
  theorem: Dsig.ConcreteSecurity.LeanSphincs.fors_forgery_covered_bits
  for all: (q : Nat) (sel : List Nat → Nat → List Nat)
  given: q ≤ 2 ^ 24
  proved: forsCoverCount LeanSphincs.forsKeys (2 ^ LeanSphincs.forsHeight) LeanSphincs.forsTrees q sel * 2 ^ 129 ≤ LeanSphincs.forsKeys ^ (q + 1) * (2 ^ LeanSphincs.forsHeight) ^ LeanSphincs.forsTrees
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
leanSPHINCS falsifier: failure exponent
  theorem: Dsig.ConcreteSecurity.LeanSphincs.encoding_failure_not_below_2_422385
  proved: (2 ^ LeanSphincs.hashBits) ^ 2 ^ LeanSphincs.logMaxAttempts < (2 ^ LeanSphincs.hashBits - LeanSphincs.accepted) ^ 2 ^ LeanSphincs.logMaxAttempts * 2 ^ 422385
  named hypotheses: none
  axioms: Quot.sound, propext
leanSPHINCS falsifier: half the counters
  theorem: Dsig.ConcreteSecurity.LeanSphincs.encoding_failure_fails_at_half_the_attempts
  proved: (2 ^ LeanSphincs.hashBits) ^ 2 ^ (LeanSphincs.logMaxAttempts - 1) < (2 ^ LeanSphincs.hashBits - LeanSphincs.accepted) ^ 2 ^ (LeanSphincs.logMaxAttempts - 1) * 2 ^ 378193
  named hypotheses: none
  axioms: Quot.sound, propext
leanSPHINCS falsifier: target count
  theorem: Dsig.ConcreteSecurity.LeanSphincs.hashValues_not_le_2_41
  proved: ¬LeanSphincs.hashValues ≤ 2 ^ 41
  named hypotheses: none
  axioms: none
leanSPHINCS falsifier: 26 signatures under one FORS key
  theorem: Dsig.ConcreteSecurity.LeanSphincs.fors_covered_bits_fails_at_26
  proved: (2 ^ LeanSphincs.forsHeight) ^ LeanSphincs.forsTrees < List.countP (satAll (List.replicate LeanSphincs.forsTrees fun x => decide (x < LeanSphincs.forsBudget + 1))) (words (2 ^ LeanSphincs.forsHeight) LeanSphincs.forsTrees) * 2 ^ 128
  named hypotheses: none
  axioms: Classical.choice, Quot.sound, propext
leanSPHINCS falsifier: overload condition at 2^24 signatures
  theorem: Dsig.ConcreteSecurity.LeanSphincs.fors_overload_condition_fails_at_2_24
  proved: ¬(2 ^ 24) ^ (LeanSphincs.forsBudget + 1) * 2 ^ 128 ≤ LeanSphincs.forsKeys ^ LeanSphincs.forsBudget * factorial (LeanSphincs.forsBudget + 1)
  named hypotheses: none
  axioms: none
leanSPHINCS falsifier: FORS forgery bound at 2^25 signatures
  theorem: Dsig.ConcreteSecurity.LeanSphincs.fors_cover_bound_fails_at_2_25
  for all: (γ : Nat)
  proved: ¬(choose (2 ^ 25) (γ + 1) * (2 ^ LeanSphincs.forsHeight) ^ LeanSphincs.forsTrees + γ ^ LeanSphincs.forsTrees * LeanSphincs.forsKeys ^ (γ + 1)) * 2 ^ 128 ≤ LeanSphincs.forsKeys ^ (γ + 1) * (2 ^ LeanSphincs.forsHeight) ^ LeanSphincs.forsTrees
  named hypotheses: none
  axioms: Quot.sound, propext
leanSPHINCS falsifier: FORS forgery level 130
  theorem: Dsig.ConcreteSecurity.LeanSphincs.fors_forgery_bound_not_130
  for all: (γ : Nat)
  proved: ¬(choose (2 ^ 24) (γ + 1) * (2 ^ LeanSphincs.forsHeight) ^ LeanSphincs.forsTrees + γ ^ LeanSphincs.forsTrees * LeanSphincs.forsKeys ^ (γ + 1)) * 2 ^ 130 ≤ LeanSphincs.forsKeys ^ (γ + 1) * (2 ^ LeanSphincs.forsHeight) ^ LeanSphincs.forsTrees
  named hypotheses: none
  axioms: Quot.sound, propext
QUASI-OTS: incomparability
  theorem: Dsig.ConcreteSecurity.Quasi.incomparable
  for all: (m : List Nat) (c : List Nat) (m' : List Nat) (c' : List Nat)
  given: IsChecksumCodeword Quasi.chainLen (Quasi.chainLen - 1) m c
  given: IsChecksumCodeword Quasi.chainLen (Quasi.chainLen - 1) m' c'
  given: Dominated m m'
  given: Dominated c c'
  proved: m = m' ∧ c = c'
  named hypotheses: none
  axioms: Quot.sound, propext
QUASI-OTS falsifier: without the checksum
  theorem: Dsig.ConcreteSecurity.Quasi.without_checksum_is_comparable
  proved: ∃ m m', (∀ (d : Nat), d ∈ m → d ≤ Quasi.chainLen - 1) ∧ (∀ (d : Nat), d ∈ m' → d ≤ Quasi.chainLen - 1) ∧ Dominated m m' ∧ m ≠ m'
  named hypotheses: none
  axioms: propext
-/
#guard_msgs in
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
  "leanXMSS falsifier: target sum or the next one" LeanXmss.targetSum_or_next_is_comparable
  "leanXMSS falsifier: target sum 105" LeanXmss.expected_attempts_fails_at_105
  "leanXMSS falsifier: five zero digits" LeanXmss.expected_attempts_fails_with_five_zero_digits
  "leanXMSS falsifier: target count" LeanXmss.hashValues_not_le_2_39
  "leanSPHINCS and XMSS key: incomparability" LeanSphincs.incomparable
  "leanSPHINCS and XMSS key: accepted digests" LeanSphincs.accept_count
  "leanSPHINCS and XMSS key: expected encoding attempts" LeanSphincs.expected_attempts
  "leanSPHINCS and XMSS key: all 2^32 counters fail" LeanSphincs.encoding_failure
  "leanSPHINCS and XMSS key: the documented failure bound" LeanSphincs.encoding_failure_as_documented
  "leanSPHINCS: one tweaked target" LeanSphincs.tweaked_target_bits
  "leanSPHINCS: all targets of a key, no address separation" LeanSphincs.untweaked_target_bits
  "leanSPHINCS: FORS coverage within the budget" LeanSphincs.fors_covered_bits
  "leanSPHINCS: FORS key overload" LeanSphincs.fors_overload_bits
  "FORS: covered forgery positions" fors_cover_le
  "leanSPHINCS: FORS forgery position within 2^24 signatures" LeanSphincs.fors_forgery_covered_bits
  "leanSPHINCS falsifier: failure exponent" LeanSphincs.encoding_failure_not_below_2_422385
  "leanSPHINCS falsifier: half the counters" LeanSphincs.encoding_failure_fails_at_half_the_attempts
  "leanSPHINCS falsifier: target count" LeanSphincs.hashValues_not_le_2_41
  "leanSPHINCS falsifier: 26 signatures under one FORS key" LeanSphincs.fors_covered_bits_fails_at_26
  "leanSPHINCS falsifier: overload condition at 2^24 signatures" LeanSphincs.fors_overload_condition_fails_at_2_24
  "leanSPHINCS falsifier: FORS forgery bound at 2^25 signatures" LeanSphincs.fors_cover_bound_fails_at_2_25
  "leanSPHINCS falsifier: FORS forgery level 130" LeanSphincs.fors_forgery_bound_not_130
  "QUASI-OTS: incomparability" Quasi.incomparable
  "QUASI-OTS falsifier: without the checksum" Quasi.without_checksum_is_comparable
