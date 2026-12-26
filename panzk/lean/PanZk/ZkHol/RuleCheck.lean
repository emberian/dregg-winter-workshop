import PanZk.ZkHol.SubstMemo

/-!
# The proof-DAG step checker

A proof DAG is a list of steps over the arena. Step `k` claims the sequent
`(hyps, concl)`: a hypothesis list row and a closed boolean term row. Its premises `p0`, `p1`
are earlier steps (`p < k`), so the DAG has no cycles. Each step names one of the ten primitive
rules of OpenTheory / HOL Light, or an axiom of the public axiom table, and points at the memo
rows (`o1 … o4`) that discharge its side conditions. The hypotheses of a step may be any list
containing the hypotheses the rule produces (weakening is folded into every rule).

| rule | name            | premises | aux               | memo obligations                      |
|------|-----------------|----------|-------------------|---------------------------------------|
| 0    | `refl`          |          |                   |                                       |
| 1    | `trans`         | p0, p1   |                   | hyps ⊆ (8), hyps ⊆ (8)                |
| 2    | `appThm`        | p0, p1   |                   | hyps ⊆ (8), hyps ⊆ (8)                |
| 3    | `absThm`        | p0       | free variable row | close (1) ×2, not free (9), hyps ⊆ (8) |
| 4    | `betaConv`      |          |                   | substitution (0)                      |
| 5    | `assume`        |          |                   | member (7)                            |
| 6    | `eqMp`          | p0, p1   |                   | hyps ⊆ (8), hyps ⊆ (8)                |
| 7    | `deductAntisym` | p0, p1   |                   | hyps ⊆ except (8) ×2                  |
| 8    | `subst`         | p0       | term environment  | `fvSubst` (6), hyps image (10)        |
| 9    | `instType`      | p0       | type environment  | `tmTySubst` (5), hyps image (10)      |
| 10   | axiom           |          | axiom index       | hyps ⊆ (8)                            |

`trans` is not primitive in `Deriv`; `deriv_trans` derives it from `refl`, `appThm` and `eqMp`.
-/

namespace PanZk.ZkHol

open PanZk.OpenTheory
open PanZk.HolMeta

/-- One step row. Fields are 32-bit in the wire encoding; `rule < 11`. -/
structure Step where
  rule : Nat
  p0 : Nat
  p1 : Nat
  aux : Nat
  hyps : Nat
  concl : Nat
  o1 : Nat
  o2 : Nat
  o3 : Nat
  o4 : Nat
  deriving DecidableEq, Repr

/-- A proof DAG: the private witness, the public axiom table (pairs of a hypothesis list row and
a conclusion row) and the steps. -/
structure Dag where
  w : Witness
  axs : List (Nat × Nat)
  steps : List Step
  deriving Repr

def R_REFL : Nat := 0
def R_TRANS : Nat := 1
def R_APP : Nat := 2
def R_ABS : Nat := 3
def R_BETA : Nat := 4
def R_ASSUME : Nat := 5
def R_EQMP : Nat := 6
def R_DEDUCT : Nat := 7
def R_SUBST : Nat := 8
def R_INST : Nat := 9
def R_AXIOM : Nat := 10

section
variable (ar : List Node)

private def eqPartsWith (view : Nat → View) (c : Nat) : Option (Nat × Nat × Nat) :=
  match view c with
  | .app c1 r tb =>
    match view c1 with
    | .app e l a1 =>
      match view e with
      | .const n eqTy =>
        match view a1, view eqTy with
        | .tyop2 n1 α b, .tyop2 n2 α' a1' =>
          if n = NAME_EQ ∧ n1 = NAME_ARROW ∧ n2 = NAME_ARROW ∧ α' = α ∧ a1' = a1 ∧
              view b = .tyop0 NAME_BOOL ∧ view tb = .tyop0 NAME_BOOL then
            some (l, r, α)
          else none
        | _, _ => none
      | _ => none
    | _ => none
  | _ => none

/-- The parts `(l, r, α)` of an equation row `l = r` at type `α`, read through the views. -/
def eqParts (c : Nat) : Option (Nat × Nat × Nat) :=
  specializeRow% eqPartsWith (viewAt ar) c

end

section
variable (D : Dag)

def stepAt (k : Nat) : Step := (D.steps[k]?).getD ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Memo row `p` exists with this kind, key and result. -/
def obD (p kind src env cut dst : Nat) : Bool :=
  match D.w.memo[p]? with
  | some q => q.kind == kind && q.src == src && q.env == env && q.cut == cut && q.dst == dst
  | none => false

/-- Memo row `p` exists with this kind and key. -/
def obN (p kind src env cut : Nat) : Bool :=
  match D.w.memo[p]? with
  | some q => q.kind == kind && q.src == src && q.env == env && q.cut == cut
  | none => false

private def ruleWith (view : Nat → View) (parts : Nat → Option (Nat × Nat × Nat))
    (step : Nat → Step) (result : Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (key : Nat → Nat → Nat → Nat → Nat → Bool) (ax : Nat → Option (Nat × Nat))
    (k : Nat) (s : Step) : Bool :=
  let S0 := step s.p0
  let S1 := step s.p1
  match s.rule with
  | 0 =>
    match parts s.concl with
    | some (l, r, _) => l == r
    | none => false
  | 1 =>
    decide (s.p0 < k) && decide (s.p1 < k) &&
      match parts S0.concl, parts S1.concl, parts s.concl with
      | some (l, m, α), some (m', r, α'), some (l', r', α'') =>
        m == m' && α == α' && l' == l && r' == r && α'' == α &&
          key s.o1 8 S0.hyps s.hyps 0 && key s.o2 8 S1.hyps s.hyps 0
      | _, _, _ => false
  | 2 =>
    decide (s.p0 < k) && decide (s.p1 < k) &&
      match parts S0.concl, parts S1.concl, parts s.concl with
      | some (f, g, φ), some (x, y, a'), some (L, R, b') =>
        match view φ with
        | .tyop2 n a b =>
          n == NAME_ARROW && a' == a && b' == b && view L == .app f x b &&
            view R == .app g y b &&
            key s.o1 8 S0.hyps s.hyps 0 && key s.o2 8 S1.hyps s.hyps 0
        | _ => false
      | _, _, _ => false
  | 3 =>
    decide (s.p0 < k) &&
      match view s.aux, parts S0.concl, parts s.concl with
      | .fvar _vn vty, some (l, r, α), some (L, R, β) =>
        match view L, view R with
        | .abs t1 bl β1, .abs t2 br β2 =>
          view β == .tyop2 NAME_ARROW vty α && t1 == vty && t2 == vty && β1 == β &&
            β2 == β && result s.o1 1 l s.aux 0 bl && result s.o2 1 r s.aux 0 br &&
            key s.o3 9 S0.hyps s.aux 0 && key s.o4 8 S0.hyps s.hyps 0
        | _, _ => false
      | _, _, _ => false
  | 4 =>
    match parts s.concl with
    | some (L, res, cod) =>
      match view L with
      | .app ab arg cod' =>
        match view ab with
        | .abs bty body φ =>
          cod' == cod && view φ == .tyop2 NAME_ARROW bty cod &&
            result s.o1 0 body arg 0 res
        | _ => false
      | _ => false
    | none => false
  | 5 => key s.o1 7 s.hyps s.concl 0
  | 6 =>
    decide (s.p0 < k) && decide (s.p1 < k) &&
      match parts S0.concl with
      | some (l, r, α) =>
        view α == .tyop0 NAME_BOOL && l == S1.concl && r == s.concl &&
          key s.o1 8 S0.hyps s.hyps 0 && key s.o2 8 S1.hyps s.hyps 0
      | none => false
  | 7 =>
    decide (s.p0 < k) && decide (s.p1 < k) &&
      match parts s.concl with
      | some (t, u, β) =>
        t == S0.concl && u == S1.concl && view β == .tyop0 NAME_BOOL &&
          key s.o1 8 S0.hyps s.hyps (S1.concl + 1) &&
          key s.o2 8 S1.hyps s.hyps (S0.concl + 1)
      | none => false
  | 8 =>
    decide (s.p0 < k) && result s.o1 6 S0.concl s.aux 0 s.concl &&
      result s.o2 10 S0.hyps s.aux 0 s.hyps
  | 9 =>
    decide (s.p0 < k) && result s.o1 5 S0.concl s.aux 0 s.concl &&
      result s.o2 10 S0.hyps s.aux 1 s.hyps
  | 10 =>
    match ax s.aux with
    | some (ah, ac) => ac == s.concl && key s.o1 8 ah s.hyps 0
    | none => false
  | _ => false

/-- The rule-specific check of step `s` at index `k`. -/
def ruleOk (k : Nat) (s : Step) : Bool :=
  specializeRow% ruleWith (viewAt D.w.ar) (eqParts D.w.ar) (stepAt D) (obD D) (obN D)
    (fun i => D.axs[i]?) k s

/-- Step `s` at index `k`: its conclusion is a closed boolean term row, its hypotheses a list
row, and its rule check passes. -/
def stepOk (k : Nat) (s : Step) : Bool :=
  (viewAt D.w.ar s.concl).isTm && viewAt D.w.ar (tyAt D.w.ar s.concl) == .tyop0 NAME_BOOL &&
    rngAt D.w.ar s.concl == 0 && (viewAt D.w.ar s.hyps).isList && ruleOk D k s

/-- Immutable row storage for an entire check or a succession of batches. -/
structure IndexedDag where
  ar : Array Node
  memo : Array MRow
  axs : Array (Nat × Nat)
  steps : Array Step

def indexDag : IndexedDag :=
  ⟨D.w.ar.toArray, D.w.memo.toArray, D.axs.toArray, D.steps.toArray⟩

namespace IndexedDag

def step (d : IndexedDag) (k : Nat) : Step :=
  d.steps[k]?.getD ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def hasResult (d : IndexedDag) (p kind src env cut dst : Nat) : Bool :=
  match d.memo[p]? with
  | some q => q.kind == kind && q.src == src && q.env == env && q.cut == cut && q.dst == dst
  | none => false

def hasKey (d : IndexedDag) (p kind src env cut : Nat) : Bool :=
  match d.memo[p]? with
  | some q => q.kind == kind && q.src == src && q.env == env && q.cut == cut
  | none => false

def rule (d : IndexedDag) :=
  ruleWith (arrayView d.ar) (eqPartsWith (arrayView d.ar)) d.step d.hasResult d.hasKey
    (fun i => d.axs[i]?)

def valid (d : IndexedDag) (k : Nat) (s : Step) : Bool :=
  (arrayView d.ar s.concl).isTm && arrayView d.ar (arrayTy d.ar s.concl) == .tyop0 NAME_BOOL &&
    arrayRng d.ar s.concl == 0 && (arrayView d.ar s.hyps).isList && d.rule k s

def atRow (d : IndexedDag) (k : Nat) :=
  match d.steps[k]? with
  | some s => d.valid k s
  | none => false

theorem rule_eq : (indexDag D).rule = ruleOk D := by
  have hs : (indexDag D).step = stepAt D := by
    funext k
    simp [step, indexDag, stepAt]
  have hd : (indexDag D).hasResult = obD D := by
    funext p k s e c t
    simp [hasResult, indexDag, obD]
  have hn : (indexDag D).hasKey = obN D := by
    funext p k s e c
    simp [hasKey, indexDag, obN]
  rw [rule, hs, hd, hn]
  simp only [indexDag, arrayView_eq, List.getElem?_toArray]
  rfl

theorem valid_eq : (indexDag D).valid = stepOk D := by
  funext k s
  rw [valid, rule_eq]
  simp only [indexDag, arrayView_eq, arrayRng_eq, arrayTy_eq, stepOk]

theorem atRow_eq (k : Nat) : (indexDag D).atRow k =
    match D.steps[k]? with
    | some s => stepOk D k s
    | none => false := by
  simp only [atRow, valid_eq]
  simp only [indexDag, List.getElem?_toArray]

end IndexedDag

def checkSteps : Bool :=
  (List.range D.steps.length).all fun k =>
    match D.steps[k]? with
    | some s => stepOk D k s
    | none => false

def IndexedDag.checkAll (d : IndexedDag) : Bool :=
  (List.range d.steps.size).all d.atRow

def checkStepsFast : Bool := (indexDag D).checkAll

@[csimp] theorem checkSteps_eq_fast : checkSteps = checkStepsFast := by
  funext D
  have h : (indexDag D).steps.size = D.steps.length := List.size_toArray
  unfold checkStepsFast IndexedDag.checkAll
  simp only [h, checkSteps, show (indexDag D).atRow = _ from funext (IndexedDag.atRow_eq D)]

/-- The whole checker: the witness is well formed and every step checks. -/
def checkDag : Bool :=
  baseOk D.w && (List.range D.steps.length).all fun k =>
    match D.steps[k]? with
    | some s => stepOk D k s
    | none => false

def checkDagFast : Bool :=
  let ar := D.w.ar.toArray
  let rows := D.w.memo.toArray
  baseOkRows D.w ar rows &&
    IndexedDag.checkAll ⟨ar, rows, D.axs.toArray, D.steps.toArray⟩

@[csimp] theorem checkDag_eq_fast : checkDag = checkDagFast := by
  funext D
  change (baseOk D.w && checkSteps D) = (baseOkFast D.w && checkStepsFast D)
  rw [baseOk_eq_fast, checkSteps_eq_fast]

#assert_std_axioms IndexedDag.rule_eq IndexedDag.atRow_eq checkSteps_eq_fast checkDag_eq_fast

/-- The DAG is accepted and one of its steps is the public sequent `(hyps, concl)`. -/
def exports (hyps concl : Nat) : Bool :=
  checkDag D && D.steps.any fun s => s.hyps == hyps && s.concl == concl

/-- The axioms as sequents of terms. -/
def axsOf : List (List Term × Term) :=
  D.axs.map fun p => (decL D.w.ar D.w.tb p.1, decTm D.w.ar D.w.tb p.2)

end

/-!
## Equation rows
-/

theorem eqParts_dec {ar : List Node} {tb : Tables} (hA : arenaOk ar tb = true)
    (hT : tablesOk ar tb = true) {c l r α : Nat} (h : eqParts ar c = some (l, r, α)) :
    decTm ar tb c = semEqTerm (decTm ar tb l) (decTm ar tb r) (decTy ar tb α) := by
  unfold eqParts at h
  split at h
  · next c1 r0 tbh hv =>
    split at h
    · next e l0 a1 hv1 =>
      split at h
      · next n eqTy hve =>
        split at h
        · next n1 α0 b n2 α' a1' ha1 heq =>
          split at h
          · next hc =>
            obtain ⟨rfl, rfl, rfl, rfl, rfl, hb, htb⟩ := hc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            rw [decTm_app_ok hA hv, decTm_app_ok hA hv1, decTm_const hve, decTy_arrow hA hT heq,
              decTy_arrow hA hT ha1, decTy_bool hT hb, decTy_bool hT htb,
              (tablesOk_parts hT).1]
            rfl
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

end PanZk.ZkHol
