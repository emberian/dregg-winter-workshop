import Dsig.Policy.SurfaceRoundtrip
import Dsig.Datalog.SccStratification
import Dsig.Ir.UnifiedSatAndDcbor
import Dsig.Ir.LogUpBridge
import Dsig.Emit.Pass
import Dsig.Tooth

/-! # `Dsig.Policy.PolicyCompilerPass` — Static `Policy.Surface` $\xrightarrow{\text{Pass}}$ `SccStratification` Datalog $\xrightarrow{\text{Pass}}$ `Sat` Pipeline

Connects `SurfaceRoundtrip.lean` end-to-end to checked stratified Datalog and `CanonicalDescriptor` `Sat`
with **strict static/runtime separation**:
1. Multi-line `parsePolicyLines` / `printPolicyLines` round-trip (`parsePolicyLines_printPolicyLines_roundtrip`)
   and runtime extensional database denotation `evalPolicyProg`.
2. **Stage 1 (`policyToSccDatalogPass`)**:
   - `compilePolicyProg (ps : List Policy) : List (Rule PolicyAtom)` compiles `ps` **statically**
     (zero `edb` dependency!) into 3-stratum IDB rules, universally passing `checkSccStratification`.
   - `edbToBaseFacts (edb : PolicyEnv) (ps : List Policy)` supplies Stratum-0 EDB unit facts at
     evaluation/witness time, proved equivalent to `evalPolicyProg` via `SccStratification.evalStrat_perfect`.
3. **Stage 2 (`sccDatalogToSatPass`)**:
   - `compilePolicyDescriptor (ps : List Policy) (logRows : Nat) : CanonicalDescriptor` compiles `ps`
     **statically** (zero `edb` dependency!) into preprocessed polarity masks and degree-2 violation/absence
     polynomial gates, while `datalogBasePub` supplies only the Stratum-0 EDB column `"edb_bit"`.
4. **End-to-End Composition (`policyCompilerPass := Pass.comp ...` + `parsePolicyText_sat_iff`)**:
   proves soundness and completeness from raw ASCII policy lines to `CanonicalDescriptor` `Sat`!
-/
namespace Dsig.Policy

open Dsig.Piop
open Dsig.Ir
open Dsig.Emit
open Dsig.Datalog.SccStratification

set_option autoImplicit false

/-! ## 1. Multi-Line Policy Surface Round-Trip & Declarative Denotation -/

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
    simp only [printPolicyLines, List.map_cons, parsePolicyLines]
    rw [parsePolicy_printPolicy_roundtrip p (hwf p List.mem_cons_self),
        parsePolicyLines_printPolicyLines_roundtrip ps (fun q hq => hwf q (List.mem_cons_of_mem p hq))]
    rfl

/-- Runtime extensional database against which `Policy` commands are evaluated. -/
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

/-! ## 2. Stage 1: Static `compilePolicyProg` + Runtime `edbToBaseFacts` $\xrightarrow{\text{Pass}}$ `SccStratification` -/

/-- Ground atoms across 3 checked strata:
    - Stratum 0 (`pred = 0`): EDB base observations (`edbPresent`, `edbMatched`, `edbRuleZero`, `edbWithinBudget`),
    - Stratum 1 (`pred = 1`): per-clause violation atoms `violation idx`,
    - Stratum 2 (`pred = 2`): top-level `permitAll` derived iff NO `violation idx` holds! -/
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

/-- EDB Stratum-0 atom queried by clause `p`. -/
def clauseQueryAtom : Policy → PolicyAtom
  | .forbidAbsent name => .edbPresent name
  | .requireMatch name => .edbMatched name
  | .forbidRuleZero name => .edbRuleZero name
  | .requireBudgetLe name bound => .edbWithinBudget name bound

/-- Whether clause `p` requires `clauseQueryAtom p` to be ABSENT (`true` for `forbidRuleZero`) or PRESENT (`false`). -/
def isPositiveViolation : Policy → Bool
  | .forbidRuleZero _ => true
  | _ => false

/-- Static compilation of a single clause `(idx, p)` into a Stratum-1 rule (ZERO `edb` dependency!). -/
def compileClauseRule (idx : Nat) (p : Policy) : Rule PolicyAtom :=
  if isPositiveViolation p then
    ⟨.violation idx, [clauseQueryAtom p], []⟩
  else
    ⟨.violation idx, [], [clauseQueryAtom p]⟩

/-- Static compilation of `ps : List Policy` into 3-stratum IDB Datalog rules (ZERO `edb` dependency!). -/
def compilePolicyProg (ps : List Policy) : List (Rule PolicyAtom) :=
  ((List.range ps.length).filterMap fun idx => (ps[idx]?).map (compileClauseRule idx)) ++
  [⟨.permitAll, [], (List.range ps.length).map PolicyAtom.violation⟩]

/-- Runtime EDB extraction supplying Stratum-0 unit facts `⟨atom, [], []⟩` at witness/evaluation time. -/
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

/-- Predicate characterizing valid Stratum-0 EDB unit-fact lists. -/
def IsStratumZeroFacts (facts : List (Rule PolicyAtom)) : Prop :=
  ∀ r ∈ facts, r.pos = [] ∧ r.neg = [] ∧ policyStratum (policyAtomPred r.head) = 0

theorem edbToBaseFacts_isStratumZero (edb : PolicyEnv) (ps : List Policy) :
    IsStratumZeroFacts (edbToBaseFacts edb ps) := by
  intro r hr
  rcases List.mem_flatMap.mp hr with ⟨p, _, hp⟩
  unfold clauseBaseFact at hp
  split at hp
  · simp only [List.mem_singleton] at hp; subst hp
    refine ⟨rfl, rfl, ?_⟩
    cases p <;> decide
  · cases hp

private theorem ruleOk_compileClauseRule (idx : Nat) (p : Policy) :
    ruleOk policyAtomPred policyStratum (compileClauseRule idx p) = true := by
  cases p <;> decide

/-- **Static IDB Stratification Soundness (`compilePolicyProg_stratified`)**:
    `compilePolicyProg ps` passes `checkSccStratification` for every `ps : List Policy`! -/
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
    decide

/-- Combining ANY valid Stratum-0 EDB facts with `compilePolicyProg ps` passes `checkSccStratification`! -/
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

private theorem clauseQueryAtom_stratum (p : Policy) :
    policyStratum (policyAtomPred (clauseQueryAtom p)) = 0 := by
  cases p <;> rfl

/-- Exact characterization of ANY stable model `M` of `facts ++ compilePolicyProg ps`
    under `IsStratumZeroFacts facts`! -/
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
    let p := ps[idx]
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hMv
      cases (hStab (.violation idx)).mp hMv with
      | fire r hr hneg hpos =>
        rcases List.mem_append.mp hr with hf | hc
        · exfalso; have h0 := (hFacts r hf).2.2; simp [policyAtomPred, policyStratum] at h0
        · rcases List.mem_append.mp hc with hCl | hTop
          · rcases List.mem_filterMap.mp hCl with ⟨j, _, hMap⟩
            rcases Option.map_eq_some_iff.mp hMap with ⟨q, hGetQ, hR⟩
            have hHead : r.head = .violation j := by
              rw [← hR]; unfold compileClauseRule; split <;> rfl
            have hjEq : j = idx := by
              have hEqV : PolicyAtom.violation j = .violation idx := hHead.symm.trans rfl
              exact PolicyAtom.violation.inj hEqV
            subst hjEq
            have hqEq : q = p := by
              rw [List.getElem?_eq_getElem hIdx, Option.some.injEq] at hGetQ
              exact hGetQ.symm
            subst hqEq; subst hR
            unfold compileClauseRule at hneg hpos
            cases hpv : isPositiveViolation p <;> simp [hpv] at hneg hpos ⊢
            · cases hMq : M (clauseQueryAtom p)
              · rfl
              · exact absurd hMq hneg
            · exact (hStab (clauseQueryAtom p)).mpr hpos
          · simp only [List.mem_singleton] at hTop
    · intro hRhs
      have hRuleMem : compileClauseRule idx p ∈ facts ++ compilePolicyProg ps := by
        apply List.mem_append.mpr; right; apply List.mem_append.mpr; left
        apply List.mem_filterMap.mpr
        exact ⟨idx, List.mem_range.mpr hIdx, by rw [List.getElem?_eq_getElem hIdx]; rfl⟩
      cases hpv : isPositiveViolation p <;> simp [hpv] at hRhs
      · have hRule : compileClauseRule idx p = ⟨.violation idx, [], [clauseQueryAtom p]⟩ := by
          simp [compileClauseRule, hpv]
        rw [hRule] at hRuleMem
        exact (hStab (.violation idx)).mpr (Deriv.fire _ hRuleMem
          (fun b hb => by simp at hb; subst hb; rw [hRhs]; exact Bool.noConfusion)
          (fun _ hb => nomatch hb))
      · have hRule : compileClauseRule idx p = ⟨.violation idx, [clauseQueryAtom p], []⟩ := by
          simp [compileClauseRule, hpv]
        rw [hRule] at hRuleMem
        exact (hStab (.violation idx)).mpr (Deriv.fire _ hRuleMem
          (fun _ hb => nomatch hb)
          (fun b hb => by simp at hb; subst hb; exact (hStab _).mp hRhs))
  refine ⟨hStr0, hViol, ?_⟩
  constructor
  · intro hPerm idx hIdx
    cases (hStab .permitAll).mp hPerm with
    | fire r hr hneg _ =>
      rcases List.mem_append.mp hr with hf | hc
      · exfalso; have h0 := (hFacts r hf).2.2; simp [policyAtomPred, policyStratum] at h0
      · rcases List.mem_append.mp hc with hCl | hTop
        · exfalso
          rcases List.mem_filterMap.mp hCl with ⟨j, _, hMap⟩
          rcases Option.map_eq_some_iff.mp hMap with ⟨q, _, hR⟩
          have hHead : r.head = .violation j := by
            rw [← hR]; unfold compileClauseRule; split <;> rfl
          cases hHead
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
    unfold clauseBaseFact at hq
    split at hq <;> rename_i hHolds
    · simp only [List.mem_singleton] at hq; subst hq
      have hqp : q = p := clauseQueryAtom_inj hHead
      subst hqp
      cases p <;> simpa [isPositiveViolation, evalSinglePolicy] using hHolds
    · cases hq
  · intro hEv
    refine ⟨⟨clauseQueryAtom p, [], []⟩, List.mem_flatMap.mpr ⟨p, hp, ?_⟩, rfl⟩
    unfold clauseBaseFact
    cases p <;> simp [isPositiveViolation, evalSinglePolicy] at hEv ⊢ <;> simp [hEv]

/-- **Stratified Datalog Equivalence (`evalStrat_fullPolicy_eq_evalPolicyProg`)**:
    Evaluating `edbToBaseFacts edb ps ++ compilePolicyProg ps` via `SccStratification.evalStrat`
    computes the exact truth value of `evalPolicyProg edb ps`! -/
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
    cases hpv : isPositiveViolation ps[idx] <;> simp [hpv] at hQ ⊢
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

/-- Source `PolicyEnv` evaluation language for a fixed static policy `ps`. -/
def policyEvalLang (ps : List Policy) : Lang where
  Stmt := PolicyEnv
  Wit := Unit
  Rel := fun edb _ => evalPolicyProg edb ps = true

/-- Intermediate checked-stratification Datalog language parameterized by static `compilePolicyProg ps`. -/
def checkedPolicyDatalogLang (ps : List Policy) : Lang where
  Stmt := { facts : List (Rule PolicyAtom) // IsStratumZeroFacts facts }
  Wit := DB PolicyAtom
  Rel := fun bf M =>
    let prog := bf.1 ++ compilePolicyProg ps
    checkSccStratification policyAtomPred policyStratum prog = true ∧
    Stable prog M ∧
    M .permitAll = true ∧
    ∀ idx < ps.length, M (.violation idx) = false

/-- **Stage 1 Verified `Pass` (`policyToSccDatalogPass`)**:
    Statically compiles `ps` via `compilePolicyProg ps`, maps `edb` to Stratum-0 `edbToBaseFacts`,
    and uses `evalStrat_perfect` (`evalStrat_stable` + `stable_unique`) for completeness & soundness! -/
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
    obtain ⟨_, _, hPermIff⟩ := stable_fullPolicyProg_iff (edbToBaseFacts_isStratumZero edb ps) ps hStab
    exact ⟨hStr, hStab, hPerm, hPermIff.mp hPerm⟩
  sound edb M hRel := by
    obtain ⟨hStr, hStabM, hPermM, _⟩ := hRel
    let prog := edbToBaseFacts edb ps ++ compilePolicyProg ps
    have hUniq := (evalStrat_perfect policyAtomPred policyStratum prog hStr 2
      (anyPolicyRule_stratum_le_two prog)).2 M hStabM .permitAll
    rw [← evalStrat_fullPolicy_eq_evalPolicyProg edb ps, ← hUniq]
    exact hPermM
/-! ## 3. Stage 2: Static `compilePolicyDescriptor` & `sccDatalogToSatPass` -/

/-- **Static `CanonicalDescriptor` Compilation (`compilePolicyDescriptor`)**:
    Depends **ONLY on `ps : List Policy` and `logRows : Nat`** (zero `edb` dependency!).
    Bakes polarity masks `req_true` / `req_false` as preprocessed columns and enforces Stratum-1
    violation definitions plus Stratum-2 polarity-exact absence (`viol = 0`, `permit = 1`). -/
def compilePolicyDescriptor (ps : List Policy) (logRows : Nat) : CanonicalDescriptor :=
  let N := 1 <<< logRows
  let reqTrueVals := (List.range N).map fun r =>
    match ps[r]? with
    | some p => if isPositiveViolation p then 0 else 1
    | none => 0
  let reqFalseVals := (List.range N).map fun r =>
    match ps[r]? with
    | some p => if isPositiveViolation p then 1 else 0
    | none => 0
  let isRootVals := 1 :: (List.range (N - 1)).map (fun _ => 0)
  { tables := [
      { name := "policy_clause"
        logRows := logRows
        columns := [
          .preprocessedValues "req_true" reqTrueVals,
          .preprocessedValues "req_false" reqFalseVals,
          .preprocessedValues "is_root" isRootVals,
          .pubCol "edb_bit",
          .committed "viol",
          .committed "permit"
        ] }
    ]
    polyGates := [
      mkBoolGate "edb_bool" "policy_clause" "edb_bit",
      mkBoolGate "viol_bool" "policy_clause" "viol",
      mkBoolGate "permit_bool" "policy_clause" "permit",
      { name := "stratum1_viol_def"
        table := "policy_clause"
        expr := .sub (.col "viol")
          (.add [
            .mul [.col "req_true", .sub (.const 1) (.col "edb_bit")],
            .mul [.col "req_false", .col "edb_bit"]
          ]) },
      { name := "stratum2_no_viol"
        table := "policy_clause"
        expr := .col "viol" },
      { name := "stratum2_root_permit"
        table := "policy_clause"
        expr := .mul [.col "is_root", .sub (.const 1) (.col "permit")] }
    ]
    logupPulls := []
    linmemBuses := []
    beforeBounds := []
    keccakCalls := [] }

/-- Runtime public assignment mapping Stratum-0 EDB facts `facts` onto `"edb_bit"`. -/
def datalogBasePub (ps : List Policy) (facts : List (Rule PolicyAtom)) : TableAssignment :=
  fun tbl col r =>
    if tbl == "policy_clause" && col == "edb_bit" then
      match ps[r]? with
      | some p =>
        Fp61.ofNat (if facts.any (fun rl => rl.head == clauseQueryAtom p) then 1 else 0)
      | none => Fp61.ofNat 0
    else Fp61.ofNat 0

def honestPolicySatWitness : TableAssignment :=
  fun tbl col _ =>
    if tbl == "policy_clause" && col == "permit" then Fp61.ofNat 1 else Fp61.ofNat 0

private theorem policy_col_eval (ps : List Policy) (logRows : Nat) (pub w : TableAssignment) (r : Nat) :
    let t := (compilePolicyDescriptor ps logRows).tables[0]'(by decide)
    let N := 1 <<< logRows
    let reqTrueVals := (List.range N).map fun i =>
      match ps[i]? with | some p => if isPositiveViolation p then 0 else 1 | none => 0
    let reqFalseVals := (List.range N).map fun i =>
      match ps[i]? with | some p => if isPositiveViolation p then 1 else 0 | none => 0
    let isRootVals := 1 :: (List.range (N - 1)).map (fun _ => 0)
    evalEmitColAt pub w t r "req_true" = Fp61.ofNat (reqTrueVals[r]?.getD 0) ∧
    evalEmitColAt pub w t r "req_false" = Fp61.ofNat (reqFalseVals[r]?.getD 0) ∧
    evalEmitColAt pub w t r "is_root" = Fp61.ofNat (isRootVals[r]?.getD 0) ∧
    evalEmitColAt pub w t r "edb_bit" = pub "policy_clause" "edb_bit" r ∧
    evalEmitColAt pub w t r "viol" = w "policy_clause" "viol" r ∧
    evalEmitColAt pub w t r "permit" = w "policy_clause" "permit" r := by
  dsimp only [compilePolicyDescriptor, evalEmitColAt, List.find?]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-- **Stage 2 Verified `Pass` (`sccDatalogToSatPass`)**:
    Lowers checked 3-stratum Datalog models into `CanonicalDescriptor` `Sat` on `compilePolicyDescriptor ps logRows`. -/
def sccDatalogToSatPass (ps : List Policy) (logRows : Nat) (hFit : ps.length ≤ 1 <<< logRows) :
    Pass (checkedPolicyDatalogLang ps) descriptorSatLang where
  fwd bf := (compilePolicyDescriptor ps logRows, datalogBasePub ps bf.1)
  wit _ _ := honestPolicySatWitness
  back bf _ := evalStrat policyAtomPred policyStratum (bf.1 ++ compilePolicyProg ps) 2
  grade := {}
  complete bf M hRel := by
    obtain ⟨_, hStab, _, hNoViol⟩ := hRel
    obtain ⟨hStr0, hViol, _⟩ := stable_fullPolicyProg_iff bf.2 ps hStab
    refine ⟨?_, fun _ h => nomatch h, fun _ h => nomatch h, fun _ h => nomatch h⟩
    intro g hg
    dsimp only [compilePolicyDescriptor] at hg
    have hFindT : (compilePolicyDescriptor ps logRows).tables.find? (fun t => t.name == "policy_clause") =
        some ((compilePolicyDescriptor ps logRows).tables[0]'(by decide)) := by
      dsimp [compilePolicyDescriptor, List.find?]
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | hNil
    · -- `edb_bool`
      unfold polyGateSat mkBoolGate; rw [hFindT]; dsimp only
      rw [List.all_eq_true]; intro r _
      obtain ⟨_, _, _, hEdb, _, _⟩ := policy_col_eval ps logRows (datalogBasePub ps bf.1) honestPolicySatWitness r
      simp only [evalEmitExpr, evalEmitMul, hEdb, datalogBasePub, beq_iff_eq]
      have hTEq : ("policy_clause" == "policy_clause" && "edb_bit" == "edb_bit") = true := by decide
      rw [hTEq]; simp only [↓reduceIte]
      cases ps[r]? with
      | none => decide
      | some p => cases bf.1.any (fun rl => rl.head == clauseQueryAtom p) <;> decide
    · -- `viol_bool`
      unfold polyGateSat mkBoolGate; rw [hFindT]; dsimp only
      rw [List.all_eq_true]; intro r _
      obtain ⟨_, _, _, _, hV, _⟩ := policy_col_eval ps logRows (datalogBasePub ps bf.1) honestPolicySatWitness r
      simp only [evalEmitExpr, evalEmitMul, hV, honestPolicySatWitness, beq_iff_eq]
      decide
    · -- `permit_bool`
      unfold polyGateSat mkBoolGate; rw [hFindT]; dsimp only
      rw [List.all_eq_true]; intro r _
      obtain ⟨_, _, _, _, _, hP⟩ := policy_col_eval ps logRows (datalogBasePub ps bf.1) honestPolicySatWitness r
      simp only [evalEmitExpr, evalEmitMul, hP, honestPolicySatWitness, beq_iff_eq]
      decide
    · -- `stratum1_viol_def`
      unfold polyGateSat; rw [hFindT]; dsimp only
      rw [List.all_eq_true]; intro r hr
      rw [List.mem_range] at hr
      obtain ⟨hRT, hRF, _, hEdb, hV, _⟩ := policy_col_eval ps logRows (datalogBasePub ps bf.1) honestPolicySatWitness r
      simp only [evalEmitExpr, evalEmitAdd, evalEmitMul, hRT, hRF, hEdb, hV, beq_iff_eq,
        List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]
      have hVZ : honestPolicySatWitness "policy_clause" "viol" r = Fp61.ofNat 0 := by decide
      have hEdbVal : datalogBasePub ps bf.1 "policy_clause" "edb_bit" r =
          match ps[r]? with
          | some p => Fp61.ofNat (if bf.1.any (fun rl => rl.head == clauseQueryAtom p) then 1 else 0)
          | none => Fp61.ofNat 0 := by
        unfold datalogBasePub
        simp [show ("policy_clause" == "policy_clause" && "edb_bit" == "edb_bit") = true by decide]
      rw [hVZ, hEdbVal]
      by_cases hrLt : r < ps.length
      · rw [List.getElem?_eq_getElem hrLt]
        have hVFalse := hNoViol r hrLt
        rw [hViol r hrLt] at hVFalse
        have hAnyEq : bf.1.any (fun rl => rl.head == clauseQueryAtom ps[r]) = M (clauseQueryAtom ps[r]) := by
          apply Bool.eq_iff_iff.mpr
          rw [List.any_eq_true, hStr0 (clauseQueryAtom ps[r]) (clauseQueryAtom_stratum ps[r])]
          constructor
          · rintro ⟨rl, hrl, hEq⟩; exact ⟨rl, hrl, eq_of_beq hEq⟩
          · rintro ⟨rl, hrl, hEq⟩; exact ⟨rl, hrl, beq_iff_eq.mpr hEq⟩
        rw [hAnyEq]
        cases hpv : isPositiveViolation ps[r] <;> simp [hpv] at hVFalse ⊢ <;> rw [hVFalse] <;> decide
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hrLt)]
        decide
    · -- `stratum2_no_viol`
      unfold polyGateSat; rw [hFindT]; dsimp only
      rw [List.all_eq_true]; intro r _
      obtain ⟨_, _, _, _, hV, _⟩ := policy_col_eval ps logRows (datalogBasePub ps bf.1) honestPolicySatWitness r
      simp only [evalEmitExpr, hV, honestPolicySatWitness, beq_iff_eq]
      decide
    · -- `stratum2_root_permit`
      unfold polyGateSat; rw [hFindT]; dsimp only
      rw [List.all_eq_true]; intro r _
      obtain ⟨_, _, hRoot, _, _, hP⟩ := policy_col_eval ps logRows (datalogBasePub ps bf.1) honestPolicySatWitness r
      simp only [evalEmitExpr, evalEmitMul, hRoot, hP, beq_iff_eq]
      have hP1 : honestPolicySatWitness "policy_clause" "permit" r = Fp61.ofNat 1 := by decide
      rw [hP1]
      have hSubZ : CommRingOps.sub (Fp61.ofNat 1) (Fp61.ofNat 1) = Fp61.ofNat 0 := by decide
      rw [hSubZ, show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) by decide,
          LawfulCommRing.zero_mul, LawfulCommRing.mul_zero]
    · cases hNil
  sound bf w' hSat := by
    let prog := bf.1 ++ compilePolicyProg ps
    let M := evalStrat policyAtomPred policyStratum prog 2
    have hStr := fullPolicyProg_stratified bf.2 ps
    have hStab : Stable prog M :=
      evalStrat_stable policyAtomPred policyStratum prog hStr 2 (anyPolicyRule_stratum_le_two prog)
    obtain ⟨hStr0, hViol, hPermIff⟩ := stable_fullPolicyProg_iff bf.2 ps hStab
    have hFindT : (compilePolicyDescriptor ps logRows).tables.find? (fun t => t.name == "policy_clause") =
        some ((compilePolicyDescriptor ps logRows).tables[0]'(by decide)) := by
      dsimp [compilePolicyDescriptor, List.find?]
    have hNoViol : ∀ idx < ps.length, M (.violation idx) = false := by
      intro idx hIdx
      have hIdxLt : idx < 1 <<< logRows := Nat.lt_of_lt_of_le hIdx hFit
      have hgDef := hSat.1 { name := "stratum1_viol_def", table := "policy_clause",
        expr := .sub (.col "viol") (.add [.mul [.col "req_true", .sub (.const 1) (.col "edb_bit")],
          .mul [.col "req_false", .col "edb_bit"]]) }
        (by dsimp [compilePolicyDescriptor]; simp)
      have hgZero := hSat.1 { name := "stratum2_no_viol", table := "policy_clause", expr := .col "viol" }
        (by dsimp [compilePolicyDescriptor]; simp)
      unfold polyGateSat at hgDef hgZero
      rw [hFindT] at hgDef hgZero; dsimp only at hgDef hgZero
      have hrDef := beq_iff_eq.mp (List.all_eq_true.mp hgDef idx (List.mem_range.mpr hIdxLt))
      have hrZero := beq_iff_eq.mp (List.all_eq_true.mp hgZero idx (List.mem_range.mpr hIdxLt))
      obtain ⟨hRT, hRF, _, hEdb, hV, _⟩ := policy_col_eval ps logRows (datalogBasePub ps bf.1) w' idx
      simp only [evalEmitExpr, hV] at hrZero
      simp only [evalEmitExpr, evalEmitAdd, evalEmitMul, hRT, hRF, hEdb, hV, hrZero,
        List.getElem?_map, List.getElem?_range hIdxLt, Option.map_some, Option.getD_some,
        List.getElem?_eq_getElem hIdx] at hrDef
      have hEdbVal : datalogBasePub ps bf.1 "policy_clause" "edb_bit" idx =
          Fp61.ofNat (if bf.1.any (fun rl => rl.head == clauseQueryAtom ps[idx]) then 1 else 0) := by
        unfold datalogBasePub
        simp [show ("policy_clause" == "policy_clause" && "edb_bit" == "edb_bit") = true by decide,
          List.getElem?_eq_getElem hIdx]
      rw [hEdbVal] at hrDef
      have hAnyEq : bf.1.any (fun rl => rl.head == clauseQueryAtom ps[idx]) = M (clauseQueryAtom ps[idx]) := by
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true, hStr0 (clauseQueryAtom ps[idx]) (clauseQueryAtom_stratum ps[idx])]
        constructor
        · rintro ⟨rl, hrl, hEq⟩; exact ⟨rl, hrl, eq_of_beq hEq⟩
        · rintro ⟨rl, hrl, hEq⟩; exact ⟨rl, hrl, beq_iff_eq.mpr hEq⟩
      rw [hAnyEq, hViol idx hIdx] at hrDef ⊢
      cases hpv : isPositiveViolation ps[idx] <;>
        cases hMq : M (clauseQueryAtom ps[idx]) <;>
        simp [hpv, hMq] at hrDef ⊢ <;>
        exact absurd hrDef (by decide)
    exact ⟨hStr, hStab, hPermIff.mpr hNoViol, hNoViol⟩

/-! ## 4. End-to-End `Pass.comp` Pipeline (`policyCompilerPass` & `parsePolicyText_sat_iff`) + `#tooth` -/

/-- **Composed 2-Stage Policy Compiler (`policyCompilerPass := Pass.comp ...`)**:
    `Policy` $\xrightarrow{\text{policyToSccDatalogPass}}$ `SccStratification` Datalog
    $\xrightarrow{\text{sccDatalogToSatPass}}$ `CanonicalDescriptor` `Sat`! -/
def policyCompilerPass (ps : List Policy) (logRows : Nat) (hFit : ps.length ≤ 1 <<< logRows) :
    Pass (policyEvalLang ps) descriptorSatLang :=
  Pass.comp (policyToSccDatalogPass ps) (sccDatalogToSatPass ps logRows hFit)

/-- **End-to-End Raw Policy Text Soundness & Completeness (`parsePolicyText_sat_iff`)**:
    For any raw ASCII policy lines `lines : List String` parsing to `ps` (`ps.length ≤ 1 <<< logRows`),
    the statically compiled `CanonicalDescriptor` `(policyCompilerPass ps logRows hFit).fwd edb` is
    satisfiable (`∃ w, Sat ... w`) **if and only if** `evalPolicyProg edb ps = true`! -/
theorem parsePolicyText_sat_iff (lines : List String) (ps : List Policy)
    (hParse : parsePolicyLines lines = .ok ps)
    (logRows : Nat) (hFit : ps.length ≤ 1 <<< logRows) (edb : PolicyEnv) :
    parsePolicyLines lines = .ok ps ∧
    ((policyCompilerPass ps logRows hFit).fwd edb).1 = compilePolicyDescriptor ps logRows ∧
    ((∃ w : TableAssignment,
        Sat ((policyCompilerPass ps logRows hFit).fwd edb).1
            ((policyCompilerPass ps logRows hFit).fwd edb).2 w) ↔
      evalPolicyProg edb ps = true) := by
  let pass := policyCompilerPass ps logRows hFit
  refine ⟨hParse, rfl, ?_⟩
  constructor
  · rintro ⟨w, hSat⟩
    exact pass.sound edb w hSat
  · intro hOk
    exact ⟨pass.wit edb (), pass.complete edb () hOk⟩

/-- `#tooth` (`tooth_rule_zero_policy_violation_rejected`):
    Compile `"forbid_rule_zero sudo"` + `"require_budget_le gas 100"` statically from ASCII text:
    1. `compilePolicyDescriptor` validates (`validateDescriptor = true`) and `compilePolicyProg` passes
       `checkSccStratification = true`,
    2. Under a compliant `edbOk`, `checkSatBool` accepts the compiled witness,
    3. Under `edbBad` where `ruleZeroFired "sudo" = true`, **NO witness `w` satisfies `Sat`**! -/
#tooth tooth_rule_zero_policy_violation_rejected :
    let rawLines := ["forbid_rule_zero sudo", "require_budget_le gas 100"]
    let ps : List Policy := [.forbidRuleZero "sudo", .requireBudgetLe "gas" 100]
    let edbOk : PolicyEnv := {
      present := fun _ => true, matched := fun _ => true,
      ruleZeroFired := fun _ => false, spend := fun _ => 80
    }
    let edbBad : PolicyEnv := { edbOk with ruleZeroFired := fun s => s == "sudo" }
    parsePolicyLines rawLines = .ok ps ∧
    (validateDescriptor (compilePolicyDescriptor ps 1)).isOk = true ∧
    checkSccStratification policyAtomPred policyStratum (compilePolicyProg ps) = true ∧
    checkSatBool (compilePolicyDescriptor ps 1)
      (datalogBasePub ps (edbToBaseFacts edbOk ps)) honestPolicySatWitness = true ∧
    (∀ anyWit : TableAssignment,
      ¬ Sat (compilePolicyDescriptor ps 1) (datalogBasePub ps (edbToBaseFacts edbBad ps)) anyWit) := by
  refine ⟨by decide, by decide, by decide, by decide, fun anyWit hSat => ?_⟩
  let ps : List Policy := [.forbidRuleZero "sudo", .requireBudgetLe "gas" 100]
  let edbBad : PolicyEnv := {
    present := fun _ => true, matched := fun _ => true,
    ruleZeroFired := fun s => s == "sudo", spend := fun _ => 80
  }
  have hOk := (policyCompilerPass ps 1 (by decide)).sound edbBad anyWit hSat
  change evalPolicyProg edbBad ps = true at hOk
  have hFalse : evalPolicyProg edbBad ps = false := by decide
  rw [hFalse] at hOk
  cases hOk

end Dsig.Policy
