import Dsig.Policy.SurfaceRoundtrip
import Dsig.Datalog.SccStratification
import Dsig.Ir.UnifiedSatAndDcbor
import Dsig.Ir.LogUpBridge
import Dsig.Emit.Pass
import Dsig.Tactics.StdAxioms

/-! # Policy lines to stratified Datalog to a descriptor

A policy is a list of `Surface` commands (`Dsig.Policy.SurfaceRoundtrip`). It compiles without its
facts, twice:

* `compilePolicyProg ps` is a Datalog program of three strata: the observations, one violation per
  command, and `permitAll` when there is no violation. `policyToSccDatalogPass` proves that its
  perfect model over `edbToBaseFacts edb ps` holds `permitAll` exactly when `evalPolicyProg edb ps`.
* `compilePolicyDescriptor ps logRows` is one table with a row per command: the value the command
  requires of its observation is preprocessed, the observation is public, and one gate equates them.
  Nothing is committed, so `Sat` does not depend on the witness.

`compilePolicyText_sat_iff` states the composition from the text of the policy. -/
namespace Dsig.Policy

open Dsig.Piop
open Dsig.Ir
open Dsig.Emit
open Dsig.Datalog.SccStratification

set_option autoImplicit false

/-! ## Policy lines and their meaning -/

def parsePolicyLines : List String → Except String (List Policy)
  | [] => .ok []
  | line :: rest => do
    let p ← parsePolicy line
    let ps ← parsePolicyLines rest
    pure (p :: ps)

def printPolicyLines (ps : List Policy) : List String :=
  ps.map printPolicy

theorem parsePolicyLines_printPolicyLines_roundtrip :
    ∀ (ps : List Policy), (∀ p ∈ ps, p.wf = true) →
      parsePolicyLines (printPolicyLines ps) = .ok ps
  | [], _ => rfl
  | p :: ps, hwf => by
    change (do
      let p' ← parsePolicy (printPolicy p)
      let ps' ← parsePolicyLines (printPolicyLines ps)
      pure (p' :: ps')) = .ok (p :: ps)
    rw [parsePolicy_printPolicy_roundtrip p (hwf p List.mem_cons_self),
        parsePolicyLines_printPolicyLines_roundtrip ps (fun q hq => hwf q (List.mem_cons_of_mem p hq))]
    rfl

/-- The observations a policy is evaluated on. -/
structure PolicyEnv where
  present : String → Bool
  matched : String → Bool
  ruleZeroFired : String → Bool
  spend : String → Nat

def evalSinglePolicy (edb : PolicyEnv) : Policy → Bool
  | .forbidAbsent name => edb.present name
  | .requireMatch name => edb.matched name
  | .forbidRuleZero name => !edb.ruleZeroFired name
  | .requireBudgetLe name bound => decide (edb.spend name ≤ bound)

def evalPolicyProg (edb : PolicyEnv) (ps : List Policy) : Bool :=
  ps.all (evalSinglePolicy edb)

/-! ## The Datalog program -/

/-- Ground atoms: observations (stratum 0), the violation of command `clauseIdx` (stratum 1), and
`permitAll` (stratum 2). -/
inductive PolicyAtom where
  | edbPresent (name : String)
  | edbMatched (name : String)
  | edbRuleZero (name : String)
  | edbWithinBudget (name : String) (bound : Nat)
  | violation (clauseIdx : Nat)
  | permitAll
  deriving DecidableEq, Repr

def policyAtomPred : PolicyAtom → PredId 3
  | .edbPresent _ | .edbMatched _ | .edbRuleZero _ | .edbWithinBudget _ _ => ⟨0, by decide⟩
  | .violation _ => ⟨1, by decide⟩
  | .permitAll => ⟨2, by decide⟩

def policyStratum (p : PredId 3) : Nat := p.val

/-- The observation command `p` reads. -/
def clauseQueryAtom : Policy → PolicyAtom
  | .forbidAbsent name => .edbPresent name
  | .requireMatch name => .edbMatched name
  | .forbidRuleZero name => .edbRuleZero name
  | .requireBudgetLe name bound => .edbWithinBudget name bound

/-- Whether `p` is violated by its observation holding (`forbidRuleZero`) rather than failing. -/
def isPositiveViolation : Policy → Bool
  | .forbidRuleZero _ => true
  | _ => false

/-- The rule deriving the violation of command `idx`. -/
def compileClauseRule (idx : Nat) (p : Policy) : Rule PolicyAtom :=
  if isPositiveViolation p then
    ⟨.violation idx, [clauseQueryAtom p], []⟩
  else
    ⟨.violation idx, [], [clauseQueryAtom p]⟩

/-- The Datalog program of a policy. -/
def compilePolicyProg (ps : List Policy) : List (Rule PolicyAtom) :=
  ((List.range ps.length).filterMap fun idx => (ps[idx]?).map (compileClauseRule idx)) ++
  [⟨.permitAll, [], (List.range ps.length).map PolicyAtom.violation⟩]

/-- The unit fact of `p`'s observation, when it holds. -/
def clauseBaseFact (edb : PolicyEnv) (p : Policy) : List (Rule PolicyAtom) :=
  let holds :=
    match p with
    | .forbidAbsent name => edb.present name
    | .requireMatch name => edb.matched name
    | .forbidRuleZero name => edb.ruleZeroFired name
    | .requireBudgetLe name bound => decide (edb.spend name ≤ bound)
  if holds then [⟨clauseQueryAtom p, [], []⟩] else []

def edbToBaseFacts (edb : PolicyEnv) (ps : List Policy) : List (Rule PolicyAtom) :=
  ps.flatMap (clauseBaseFact edb)

/-- Every rule is a unit fact about an observation. -/
def IsStratumZeroFacts (facts : List (Rule PolicyAtom)) : Prop :=
  ∀ r ∈ facts, r.pos = [] ∧ r.neg = [] ∧ policyStratum (policyAtomPred r.head) = 0

private theorem clauseQueryAtom_stratum (p : Policy) :
    policyStratum (policyAtomPred (clauseQueryAtom p)) = 0 := by
  cases p <;> rfl

private theorem mem_clauseBaseFact {edb : PolicyEnv} {p : Policy} {r : Rule PolicyAtom}
    (h : r ∈ clauseBaseFact edb p) :
    r = ⟨clauseQueryAtom p, [], []⟩ ∧
      (if isPositiveViolation p then !evalSinglePolicy edb p else evalSinglePolicy edb p) = true := by
  cases p <;> simp only [clauseBaseFact] at h <;> split at h <;> rename_i hH <;>
    first
    | exact absurd h List.not_mem_nil
    | (rw [List.mem_singleton] at h; subst h
       exact ⟨rfl, by simpa [isPositiveViolation, evalSinglePolicy] using hH⟩)

theorem edbToBaseFacts_isStratumZero (edb : PolicyEnv) (ps : List Policy) :
    IsStratumZeroFacts (edbToBaseFacts edb ps) := by
  intro r hr
  rcases List.mem_flatMap.mp hr with ⟨p, _, hp⟩
  obtain ⟨rfl, _⟩ := mem_clauseBaseFact hp
  exact ⟨rfl, rfl, clauseQueryAtom_stratum p⟩

private theorem ruleOk_compileClauseRule (idx : Nat) (p : Policy) :
    ruleOk policyAtomPred policyStratum (compileClauseRule idx p) = true := by
  cases p <;> rfl

/-- Every compiled policy is stratified. -/
theorem compilePolicyProg_stratified (ps : List Policy) :
    checkSccStratification policyAtomPred policyStratum (compilePolicyProg ps) = true := by
  rw [checkSccStratification, List.all_eq_true]
  intro r hr
  rcases List.mem_append.mp hr with hCl | hTop
  · rcases List.mem_filterMap.mp hCl with ⟨idx, _, hMap⟩
    rcases Option.mem_def.mp hMap |> Option.map_eq_some_iff.mp with ⟨p, _, rfl⟩
    exact ruleOk_compileClauseRule idx p
  · simp only [List.mem_singleton] at hTop; subst hTop
    simp only [ruleOk, List.all_nil, Bool.true_and, List.all_eq_true]
    intro b hb
    rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
    rfl

/-- A compiled policy stays stratified over any observations. -/
theorem fullPolicyProg_stratified {facts : List (Rule PolicyAtom)}
    (hFacts : IsStratumZeroFacts facts) (ps : List Policy) :
    checkSccStratification policyAtomPred policyStratum (facts ++ compilePolicyProg ps) = true := by
  rw [checkSccStratification, List.all_eq_true]
  intro r hr
  rcases List.mem_append.mp hr with hf | hc
  · obtain ⟨hPos, hNeg, _⟩ := hFacts r hf
    simp [ruleOk, hPos, hNeg]
  · exact List.all_eq_true.mp (compilePolicyProg_stratified ps) r hc

theorem anyPolicyRule_stratum_le_two (prog : List (Rule PolicyAtom)) :
    ∀ r ∈ prog, policyStratum (policyAtomPred r.head) ≤ 2 :=
  fun r _ => Nat.le_of_lt_succ (policyAtomPred r.head).isLt

private theorem clauseQueryAtom_inj {p₁ p₂ : Policy}
    (h : clauseQueryAtom p₁ = clauseQueryAtom p₂) : p₁ = p₂ := by
  cases p₁ <;> cases p₂ <;> simp [clauseQueryAtom] at h <;> simp [h]

/-- What a stable model of a compiled policy over given observations holds, stratum by stratum. -/
theorem stable_fullPolicyProg_iff {facts : List (Rule PolicyAtom)}
    (hFacts : IsStratumZeroFacts facts) (ps : List Policy)
    {M : DB PolicyAtom} (hStab : Stable (facts ++ compilePolicyProg ps) M) :
    (∀ a, policyStratum (policyAtomPred a) = 0 → (M a = true ↔ ∃ r ∈ facts, r.head = a)) ∧
    (∀ (idx : Nat) (hIdx : idx < ps.length),
      M (.violation idx) =
        if isPositiveViolation ps[idx] then M (clauseQueryAtom ps[idx])
        else !M (clauseQueryAtom ps[idx])) ∧
    (M .permitAll = true ↔ ∀ idx < ps.length, M (.violation idx) = false) := by
  have hStr0 : ∀ a, policyStratum (policyAtomPred a) = 0 →
      (M a = true ↔ ∃ r ∈ facts, r.head = a) := by
    intro a ha0
    constructor
    · intro hMa
      cases (hStab a).mp hMa with
      | fire r hr _ _ =>
        rcases List.mem_append.mp hr with hf | hc
        · exact ⟨r, hf, rfl⟩
        · exfalso
          rcases List.mem_append.mp hc with hCl | hTop
          · rcases List.mem_filterMap.mp hCl with ⟨idx, _, hMap⟩
            rcases Option.map_eq_some_iff.mp hMap with ⟨p, _, rfl⟩
            cases p <;> simp [compileClauseRule, isPositiveViolation, policyAtomPred, policyStratum] at ha0
          · simp only [List.mem_singleton] at hTop; subst hTop
            simp [policyAtomPred, policyStratum] at ha0
    · rintro ⟨r, hrf, rfl⟩
      obtain ⟨hPos, hNeg, _⟩ := hFacts r hrf
      refine (hStab r.head).mpr (Deriv.fire r (List.mem_append.mpr (.inl hrf)) ?_ ?_)
      · rw [hNeg]; intro _ hb; cases hb
      · rw [hPos]; intro _ hb; cases hb
  have hViol : ∀ (idx : Nat) (hIdx : idx < ps.length),
      M (.violation idx) =
        if isPositiveViolation ps[idx] then M (clauseQueryAtom ps[idx])
        else !M (clauseQueryAtom ps[idx]) := by
    intro idx hIdx
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hMv
      have hDv := (hStab (.violation idx)).mp hMv
      generalize hAt : PolicyAtom.violation idx = atV at hDv
      cases hDv with
      | fire r hr hneg hpos =>
        rcases List.mem_append.mp hr with hf | hc
        · exfalso; have h0 := (hFacts r hf).2.2; rw [← hAt] at h0; simp [policyAtomPred, policyStratum] at h0
        · rcases List.mem_append.mp hc with hCl | hTop
          · rcases List.mem_filterMap.mp hCl with ⟨j, _, hMap⟩
            rcases Option.map_eq_some_iff.mp hMap with ⟨q, hGetQ, hR⟩
            have hHead : r.head = .violation j := by
              rw [← hR]; unfold compileClauseRule; split <;> rfl
            have hjEq : idx = j := (PolicyAtom.violation.inj (hHead.symm.trans hAt.symm)).symm
            subst hjEq
            have hqEq : q = ps[idx] := by
              rw [List.getElem?_eq_getElem hIdx, Option.some.injEq] at hGetQ
              exact hGetQ.symm
            subst hqEq; subst hR
            unfold compileClauseRule at hneg hpos
            cases hpv : isPositiveViolation ps[idx] <;> simp [hpv] at hneg hpos ⊢
            · exact hneg
            · exact (hStab (clauseQueryAtom ps[idx])).mpr hpos
          · simp only [List.mem_singleton] at hTop; subst hTop; cases hAt
    · intro hRhs
      have hRuleMem : compileClauseRule idx ps[idx] ∈ facts ++ compilePolicyProg ps := by
        apply List.mem_append.mpr; right; apply List.mem_append.mpr; left
        apply List.mem_filterMap.mpr
        exact ⟨idx, List.mem_range.mpr hIdx, by rw [List.getElem?_eq_getElem hIdx]; rfl⟩
      cases hpv : isPositiveViolation ps[idx] <;> simp [hpv] at hRhs
      · have hRule : compileClauseRule idx ps[idx] = ⟨.violation idx, [], [clauseQueryAtom ps[idx]]⟩ := by
          simp [compileClauseRule, hpv]
        rw [hRule] at hRuleMem
        exact (hStab (.violation idx)).mpr (Deriv.fire _ hRuleMem
          (fun b hb => by simp only [List.mem_singleton] at hb; subst hb; rw [hRhs]; exact Bool.noConfusion)
          (fun _ hb => nomatch hb))
      · have hRule : compileClauseRule idx ps[idx] = ⟨.violation idx, [clauseQueryAtom ps[idx]], []⟩ := by
          simp [compileClauseRule, hpv]
        rw [hRule] at hRuleMem
        exact (hStab (.violation idx)).mpr (Deriv.fire _ hRuleMem
          (fun _ hb => nomatch hb)
          (fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact (hStab _).mp hRhs))
  refine ⟨hStr0, hViol, ?_⟩
  constructor
  · intro hPerm idx hIdx
    have hDp := (hStab .permitAll).mp hPerm
    generalize hAtP : PolicyAtom.permitAll = atP at hDp
    cases hDp with
    | fire r hr hneg _ =>
      rcases List.mem_append.mp hr with hf | hc
      · exfalso; have h0 := (hFacts r hf).2.2; rw [← hAtP] at h0; simp [policyAtomPred, policyStratum] at h0
      · rcases List.mem_append.mp hc with hCl | hTop
        · exfalso
          rcases List.mem_filterMap.mp hCl with ⟨j, _, hMap⟩
          rcases Option.map_eq_some_iff.mp hMap with ⟨q, _, hR⟩
          have hHead : r.head = .violation j := by
            rw [← hR]; unfold compileClauseRule; split <;> rfl
          have hBad := hAtP.trans hHead
          cases hBad
        · simp only [List.mem_singleton] at hTop
          have hNegList : r.neg = (List.range ps.length).map PolicyAtom.violation := by
            rw [hTop]
          have hNot := hneg (.violation idx) (by rw [hNegList]; exact List.mem_map.mpr ⟨idx, List.mem_range.mpr hIdx, rfl⟩)
          exact Bool.eq_false_iff.mpr hNot
  · intro hNoViol
    have hTopMem : ⟨.permitAll, [], (List.range ps.length).map PolicyAtom.violation⟩ ∈
        facts ++ compilePolicyProg ps :=
      List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl))))
    refine (hStab .permitAll).mpr (Deriv.fire _ hTopMem ?_ (fun _ hb => nomatch hb))
    intro b hb
    rcases List.mem_map.mp hb with ⟨idx, hRange, rfl⟩
    rw [hNoViol idx (List.mem_range.mp hRange)]
    exact Bool.noConfusion

private theorem edbQuery_in_edbToBaseFacts (edb : PolicyEnv) {ps : List Policy} {p : Policy}
    (hp : p ∈ ps) :
    (∃ r ∈ edbToBaseFacts edb ps, r.head = clauseQueryAtom p) ↔
      (if isPositiveViolation p then !evalSinglePolicy edb p else evalSinglePolicy edb p) = true := by
  constructor
  · rintro ⟨r, hr, hHead⟩
    rcases List.mem_flatMap.mp hr with ⟨q, _, hq⟩
    obtain ⟨rfl, hEv⟩ := mem_clauseBaseFact hq
    have hqp : q = p := clauseQueryAtom_inj hHead
    subst hqp
    exact hEv
  · intro hEv
    refine ⟨⟨clauseQueryAtom p, [], []⟩, List.mem_flatMap.mpr ⟨p, hp, ?_⟩, rfl⟩
    unfold clauseBaseFact
    cases p <;> simp [isPositiveViolation, evalSinglePolicy] at hEv ⊢ <;> simp [hEv]

/-- Stratified evaluation of a compiled policy over the facts of `edb` decides the policy. -/
theorem evalStrat_fullPolicy_eq_evalPolicyProg (edb : PolicyEnv) (ps : List Policy) :
    evalStrat policyAtomPred policyStratum (edbToBaseFacts edb ps ++ compilePolicyProg ps) 2 .permitAll =
      evalPolicyProg edb ps := by
  let prog := edbToBaseFacts edb ps ++ compilePolicyProg ps
  have hFacts := edbToBaseFacts_isStratumZero edb ps
  have hOk := fullPolicyProg_stratified hFacts ps
  have hStab := evalStrat_stable policyAtomPred policyStratum prog hOk 2 (anyPolicyRule_stratum_le_two prog)
  obtain ⟨hStr0, hViol, hPerm⟩ := stable_fullPolicyProg_iff hFacts ps hStab
  have hViolAt : ∀ (idx : Nat) (hIdx : idx < ps.length),
      evalStrat policyAtomPred policyStratum prog 2 (.violation idx) = !evalSinglePolicy edb ps[idx] := by
    intro idx hIdx
    rw [hViol idx hIdx]
    have hMemP : ps[idx] ∈ ps := List.getElem_mem hIdx
    have hQ := (hStr0 (clauseQueryAtom ps[idx]) (clauseQueryAtom_stratum ps[idx])).trans
      (edbQuery_in_edbToBaseFacts edb hMemP)
    cases hpv : isPositiveViolation ps[idx] <;> simp only [hpv, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
    · exact congrArg Bool.not (Bool.eq_iff_iff.mpr hQ)
    · exact Bool.eq_iff_iff.mpr hQ
  apply Bool.eq_iff_iff.mpr
  rw [hPerm, evalPolicyProg, List.all_eq_true]
  constructor
  · intro hAll idxMp hpMem
    obtain ⟨idx, hIdx, rfl⟩ := List.mem_iff_getElem.mp hpMem
    have hv := hViolAt idx hIdx
    rw [hAll idx hIdx] at hv
    cases hs : evalSinglePolicy edb ps[idx] <;> simp [hs] at hv ⊢
  · intro hAll idx hIdx
    rw [hViolAt idx hIdx, hAll ps[idx] (List.getElem_mem hIdx)]
    rfl

/-- The observations policy `ps` permits. -/
def policyEvalLang (ps : List Policy) : Lang where
  Stmt := PolicyEnv
  Wit := Unit
  Rel := fun edb _ => evalPolicyProg edb ps = true

/-- Observations with a stable model of the compiled policy that holds `permitAll`. -/
def checkedPolicyDatalogLang (ps : List Policy) : Lang where
  Stmt := { facts : List (Rule PolicyAtom) // IsStratumZeroFacts facts }
  Wit := DB PolicyAtom
  Rel := fun bf M =>
    let prog := bf.1 ++ compilePolicyProg ps
    checkSccStratification policyAtomPred policyStratum prog = true ∧
    Stable prog M ∧
    M .permitAll = true

/-- A policy to its Datalog program; the model is the one stratified evaluation computes, and
stable models of a stratified program are unique. -/
def policyToSccDatalogPass (ps : List Policy) :
    Pass (policyEvalLang ps) (checkedPolicyDatalogLang ps) where
  fwd edb := ⟨edbToBaseFacts edb ps, edbToBaseFacts_isStratumZero edb ps⟩
  wit edb _ := evalStrat policyAtomPred policyStratum (edbToBaseFacts edb ps ++ compilePolicyProg ps) 2
  back _ _ := ()
  grade := {}
  complete edb _ hOk := by
    let prog := edbToBaseFacts edb ps ++ compilePolicyProg ps
    have hStr := fullPolicyProg_stratified (edbToBaseFacts_isStratumZero edb ps) ps
    have hStab := evalStrat_stable policyAtomPred policyStratum prog hStr 2 (anyPolicyRule_stratum_le_two prog)
    have hPerm : evalStrat policyAtomPred policyStratum prog 2 .permitAll = true :=
      (evalStrat_fullPolicy_eq_evalPolicyProg edb ps).trans hOk
    exact ⟨hStr, hStab, hPerm⟩
  sound edb M hRel := by
    obtain ⟨hStr, hStabM, hPermM⟩ := hRel
    let prog := edbToBaseFacts edb ps ++ compilePolicyProg ps
    have hUniq := (evalStrat_perfect policyAtomPred policyStratum prog hStr 2
      (anyPolicyRule_stratum_le_two prog)).2 M hStabM .permitAll
    show evalPolicyProg edb ps = true
    rw [← evalStrat_fullPolicy_eq_evalPolicyProg edb ps, ← hUniq]
    exact hPermM

/-! ## The descriptor -/

/-- One row per command: `used` marks the rows that hold a command, `want` is the value it requires
of its observation, and the gate makes `edb_bit` that value. -/
def compilePolicyDescriptor (ps : List Policy) (logRows : Nat) : CanonicalDescriptor :=
  let rows (f : Policy → Nat) := (List.range (1 <<< logRows)).map fun r => (ps[r]?.map f).getD 0
  { tables := [
      { name := "policy_clause"
        logRows := logRows
        columns := [
          .preprocessedValues "used" (rows fun _ => 1),
          .preprocessedValues "want" (rows fun p => if isPositiveViolation p then 0 else 1),
          .pubCol "edb_bit"
        ] }
    ]
    polyGates := [
      { name := "observation_as_required"
        table := "policy_clause"
        expr := .mul [.col "used", .sub (.col "want") (.col "edb_bit")] }
    ]
    logupPulls := []
    linmemBuses := []
    beforeBounds := []
    keccakCalls := [] }

/-- The public column `edb_bit` the verifier computes from the observations. -/
def datalogBasePub (ps : List Policy) (facts : List (Rule PolicyAtom)) : TableAssignment :=
  fun tbl col r =>
    if tbl == "policy_clause" && col == "edb_bit" then
      match ps[r]? with
      | some p => Fp61.ofNat (if facts.any (fun rl => rl.head == clauseQueryAtom p) then 1 else 0)
      | none => Fp61.ofNat 0
    else Fp61.ofNat 0

/-- The row environment of the table `policy_clause`. -/
private def policyRowEnv (ps : List Policy) (logRows : Nat) (pub w : TableAssignment) (r : Nat) :
    String → Fp61 :=
  evalEmitColAt (d := compilePolicyDescriptor ps logRows) pub w
    ((compilePolicyDescriptor ps logRows).tables[0]'(Nat.zero_lt_succ 0)) r

private theorem getD_map_range (f : Nat → Nat) {N r : Nat} (h : r < N) :
    (((List.range N).map f)[r]?).getD 0 = f r := by
  rw [List.getElem?_map, List.getElem?_range h]; rfl

private theorem policyRowEnv_vals (ps : List Policy) (logRows : Nat) (facts : List (Rule PolicyAtom))
    (w : TableAssignment) {r : Nat} (hr : r < 1 <<< logRows) :
    let env := policyRowEnv ps logRows (datalogBasePub ps facts) w r
    env "used" = Fp61.ofNat ((ps[r]?.map fun _ => 1).getD 0) ∧
    env "want" = Fp61.ofNat ((ps[r]?.map fun p => if isPositiveViolation p then 0 else 1).getD 0) ∧
    env "edb_bit" = match ps[r]? with
      | some p => Fp61.ofNat (if facts.any (fun rl => rl.head == clauseQueryAtom p) then 1 else 0)
      | none => Fp61.ofNat 0 :=
  ⟨congrArg Fp61.ofNat (getD_map_range (fun r => (ps[r]?.map fun _ => 1).getD 0) hr),
    congrArg Fp61.ofNat (getD_map_range
      (fun r => (ps[r]?.map fun p => if isPositiveViolation p then 0 else 1).getD 0) hr), rfl⟩

/-- The gate on a row that holds a command: the observation `q` is the one required. -/
private theorem gate_used (pos q : Bool) :
    CommRingOps.mul (Fp61.ofNat 1) (CommRingOps.mul
      (CommRingOps.sub (Fp61.ofNat (if pos then 0 else 1)) (Fp61.ofNat (if q then 1 else 0)))
      CommRingOps.one) = Fp61.ofNat 0 ↔ (if pos then q else !q) = false := by
  cases pos <;> cases q <;> decide

/-- **The descriptor holds exactly when every command's observation is the one it requires**, for
every witness. -/
theorem compilePolicyDescriptor_sat (ps : List Policy) (logRows : Nat) (hFit : ps.length ≤ 1 <<< logRows)
    (facts : List (Rule PolicyAtom)) (w : TableAssignment) :
    Sat (compilePolicyDescriptor ps logRows) (datalogBasePub ps facts) w ↔
      ∀ p ∈ ps, (if isPositiveViolation p then facts.any (fun rl => rl.head == clauseQueryAtom p)
        else !facts.any (fun rl => rl.head == clauseQueryAtom p)) = false := by
  have hGate : ∀ r, r < 1 <<< logRows →
      (evalEmitExpr (policyRowEnv ps logRows (datalogBasePub ps facts) w r)
          (.mul [.col "used", .sub (.col "want") (.col "edb_bit")]) = Fp61.ofNat 0 ↔
        ∀ p, ps[r]? = some p →
          (if isPositiveViolation p then facts.any (fun rl => rl.head == clauseQueryAtom p)
            else !facts.any (fun rl => rl.head == clauseQueryAtom p)) = false) := by
    intro r hr
    obtain ⟨hU, hW, hE⟩ := policyRowEnv_vals ps logRows facts w hr
    simp only [evalEmitExpr, evalEmitMul, hU, hW, hE]
    cases hp : ps[r]? with
    | none => simp only [Option.map_none, Option.getD_none, reduceCtorEq, false_implies, implies_true,
        iff_true]; decide
    | some p =>
      simp only [Option.map_some, Option.getD_some, Option.some.injEq, forall_eq']
      exact gate_used _ _
  have hSat : Sat (compilePolicyDescriptor ps logRows) (datalogBasePub ps facts) w ↔
      ∀ r, r < 1 <<< logRows →
        evalEmitExpr (policyRowEnv ps logRows (datalogBasePub ps facts) w r)
          (.mul [.col "used", .sub (.col "want") (.col "edb_bit")]) = Fp61.ofNat 0 := by
    have h : polyGateSat (compilePolicyDescriptor ps logRows) (datalogBasePub ps facts) w
        ⟨"observation_as_required", "policy_clause", .mul [.col "used", .sub (.col "want") (.col "edb_bit")]⟩ =
        (List.range (1 <<< logRows)).all fun r =>
          evalEmitExpr (policyRowEnv ps logRows (datalogBasePub ps facts) w r)
            (.mul [.col "used", .sub (.col "want") (.col "edb_bit")]) == Fp61.ofNat 0 := rfl
    constructor
    · intro hS r hr
      have := hS.1 _ List.mem_cons_self
      rw [h, List.all_eq_true] at this
      exact eq_of_beq (this r (List.mem_range.mpr hr))
    · intro hR
      refine ⟨fun g hg => ?_, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
        fun _ h => (List.not_mem_nil h).elim⟩
      rw [List.mem_singleton.mp hg, h, List.all_eq_true]
      exact fun r hr => beq_iff_eq.mpr (hR r (List.mem_range.mp hr))
  rw [hSat]
  constructor
  · intro hR p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hp
    exact (hGate r (Nat.lt_of_lt_of_le hr hFit)).mp (hR r (Nat.lt_of_lt_of_le hr hFit)) _
      (List.getElem?_eq_getElem hr)
  · intro hP r hr
    exact (hGate r hr).mpr fun p hp => hP p (List.mem_of_getElem? hp)

/-- A model's stratum 0 is the observations. -/
private theorem facts_any_eq_model {facts : List (Rule PolicyAtom)} {M : DB PolicyAtom}
    (hStr0 : ∀ a, policyStratum (policyAtomPred a) = 0 → (M a = true ↔ ∃ r ∈ facts, r.head = a))
    (p : Policy) :
    facts.any (fun rl => rl.head == clauseQueryAtom p) = M (clauseQueryAtom p) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, hStr0 (clauseQueryAtom p) (clauseQueryAtom_stratum p)]
  simp only [beq_iff_eq]

/-- A stable model holds `permitAll` exactly when the descriptor holds over the same observations. -/
private theorem permitAll_iff_sat {ps : List Policy} {logRows : Nat} (hFit : ps.length ≤ 1 <<< logRows)
    {facts : List (Rule PolicyAtom)} (hFacts : IsStratumZeroFacts facts) {M : DB PolicyAtom}
    (hStab : Stable (facts ++ compilePolicyProg ps) M) (w : TableAssignment) :
    M .permitAll = true ↔ Sat (compilePolicyDescriptor ps logRows) (datalogBasePub ps facts) w := by
  obtain ⟨hStr0, hViol, hPerm⟩ := stable_fullPolicyProg_iff hFacts ps hStab
  rw [hPerm, compilePolicyDescriptor_sat ps logRows hFit]
  simp only [facts_any_eq_model hStr0]
  constructor
  · intro h p hp
    obtain ⟨idx, hIdx, rfl⟩ := List.mem_iff_getElem.mp hp
    rw [← hViol idx hIdx]; exact h idx hIdx
  · intro h idx hIdx
    rw [hViol idx hIdx]; exact h _ (List.getElem_mem hIdx)

/-- The Datalog program to the descriptor. -/
def sccDatalogToSatPass (ps : List Policy) (logRows : Nat) (hFit : ps.length ≤ 1 <<< logRows) :
    Pass (checkedPolicyDatalogLang ps) descriptorSatLang where
  fwd bf := (compilePolicyDescriptor ps logRows, datalogBasePub ps bf.1)
  wit _ _ := fun _ _ _ => Fp61.ofNat 0
  back bf _ := evalStrat policyAtomPred policyStratum (bf.1 ++ compilePolicyProg ps) 2
  grade := {}
  complete bf _ hRel := (permitAll_iff_sat hFit bf.2 hRel.2.1 _).mp hRel.2.2
  sound bf w' hSat := by
    have hStr := fullPolicyProg_stratified bf.2 ps
    have hStab := evalStrat_stable policyAtomPred policyStratum (bf.1 ++ compilePolicyProg ps) hStr 2
      (anyPolicyRule_stratum_le_two _)
    exact ⟨hStr, hStab, (permitAll_iff_sat hFit bf.2 hStab w').mpr hSat⟩

/-! ## The composition -/

def policyCompilerPass (ps : List Policy) (logRows : Nat) (hFit : ps.length ≤ 1 <<< logRows) :
    Pass (policyEvalLang ps) descriptorSatLang :=
  Pass.comp (policyToSccDatalogPass ps) (sccDatalogToSatPass ps logRows hFit)

/-- **A policy's descriptor holds exactly on the observations the policy permits**, whatever the
witness. -/
theorem compilePolicyDescriptor_sat_iff (ps : List Policy) (logRows : Nat)
    (hFit : ps.length ≤ 1 <<< logRows) (edb : PolicyEnv) (w : TableAssignment) :
    Sat (compilePolicyDescriptor ps logRows) (datalogBasePub ps (edbToBaseFacts edb ps)) w ↔
      evalPolicyProg edb ps = true := by
  refine ⟨(policyCompilerPass ps logRows hFit).sound edb w, fun h => ?_⟩
  have h0 := (policyCompilerPass ps logRows hFit).complete edb () h
  exact (compilePolicyDescriptor_sat ps logRows hFit _ w).mpr
    ((compilePolicyDescriptor_sat ps logRows hFit _ _).mp h0)

/-- The descriptor of a policy text, or why there is none. -/
def compilePolicyText (lines : List String) (logRows : Nat) :
    Except String (List Policy × CanonicalDescriptor) := do
  let ps ← parsePolicyLines lines
  if ps.length ≤ 1 <<< logRows then pure (ps, compilePolicyDescriptor ps logRows)
  else throw s!"{ps.length} policy lines do not fit {1 <<< logRows} rows"

/-- **From text**: when a policy text compiles, its descriptor holds exactly on the observations
that the parsed policy permits. -/
theorem compilePolicyText_sat_iff {lines : List String} {logRows : Nat} {ps : List Policy}
    {d : CanonicalDescriptor} (h : compilePolicyText lines logRows = .ok (ps, d)) :
    parsePolicyLines lines = .ok ps ∧ ∀ (edb : PolicyEnv) (w : TableAssignment),
      Sat d (datalogBasePub ps (edbToBaseFacts edb ps)) w ↔ evalPolicyProg edb ps = true := by
  unfold compilePolicyText at h
  cases hp : parsePolicyLines lines with
  | error e => rw [hp] at h; cases h
  | ok qs =>
    rw [hp] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · rename_i hFit
      cases h
      exact ⟨rfl, compilePolicyDescriptor_sat_iff ps logRows hFit⟩
    · cases h

/-- Every well-formed policy that fits compiles from its printed text. -/
theorem compilePolicyText_print {ps : List Policy} {logRows : Nat} (hwf : ∀ p ∈ ps, p.wf = true)
    (hFit : ps.length ≤ 1 <<< logRows) :
    compilePolicyText (printPolicyLines ps) logRows = .ok (ps, compilePolicyDescriptor ps logRows) := by
  unfold compilePolicyText
  rw [parsePolicyLines_printPolicyLines_roundtrip ps hwf]
  simp only [bind, Except.bind, ite_eq_left hFit]
  rfl

/-! ## An example -/

private def exampleLines : List String := ["forbidRuleZero sudo", "requireBudgetLe 100 gas"]

private def exampleEnv (sudo : Bool) (gas : Nat) : PolicyEnv :=
  { present := fun _ => true, matched := fun _ => true,
    ruleZeroFired := fun s => sudo && s == "sudo", spend := fun _ => gas }

private def exampleHolds (env : PolicyEnv) : Option Bool :=
  (compilePolicyText exampleLines 1).toOption.map fun (ps, d) =>
    (validateDescriptor d).isOk &&
      checkSatBool d (datalogBasePub ps (edbToBaseFacts env ps)) fun _ _ _ => Fp61.ofNat 0

#guard exampleHolds (exampleEnv false 80) == some true
#guard exampleHolds (exampleEnv true 80) == some false
#guard exampleHolds (exampleEnv false 101) == some false
#guard (compilePolicyText exampleLines 0).toOption.isNone

end Dsig.Policy

#assert_std_axioms Dsig.Policy.compilePolicyText_sat_iff Dsig.Policy.compilePolicyText_print
