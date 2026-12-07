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

/-- The parts `(l, r, α)` of an equation row `l = r` at type `α`, read through the views. -/
def eqParts (c : Nat) : Option (Nat × Nat × Nat) :=
  match viewAt ar c with
  | .app c1 r tb =>
    match viewAt ar c1 with
    | .app e l a1 =>
      match viewAt ar e with
      | .const n eqTy =>
        match viewAt ar a1, viewAt ar eqTy with
        | .tyop2 n1 α b, .tyop2 n2 α' a1' =>
          if n = NAME_EQ ∧ n1 = NAME_ARROW ∧ n2 = NAME_ARROW ∧ α' = α ∧ a1' = a1 ∧
              viewAt ar b = .tyop0 NAME_BOOL ∧ viewAt ar tb = .tyop0 NAME_BOOL then
            some (l, r, α)
          else none
        | _, _ => none
      | _ => none
    | _ => none
  | _ => none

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

/-- The rule-specific check of step `s` at index `k`. -/
def ruleOk (k : Nat) (s : Step) : Bool :=
  let ar := D.w.ar
  let S0 := stepAt D s.p0
  let S1 := stepAt D s.p1
  match s.rule with
  | 0 =>
    match eqParts ar s.concl with
    | some (l, r, _) => l == r
    | none => false
  | 1 =>
    decide (s.p0 < k) && decide (s.p1 < k) &&
      match eqParts ar S0.concl, eqParts ar S1.concl, eqParts ar s.concl with
      | some (l, m, α), some (m', r, α'), some (l', r', α'') =>
        m == m' && α == α' && l' == l && r' == r && α'' == α &&
          obN D s.o1 8 S0.hyps s.hyps 0 && obN D s.o2 8 S1.hyps s.hyps 0
      | _, _, _ => false
  | 2 =>
    decide (s.p0 < k) && decide (s.p1 < k) &&
      match eqParts ar S0.concl, eqParts ar S1.concl, eqParts ar s.concl with
      | some (f, g, φ), some (x, y, a'), some (L, R, b') =>
        match viewAt ar φ with
        | .tyop2 n a b =>
          n == NAME_ARROW && a' == a && b' == b && viewAt ar L == .app f x b &&
            viewAt ar R == .app g y b &&
            obN D s.o1 8 S0.hyps s.hyps 0 && obN D s.o2 8 S1.hyps s.hyps 0
        | _ => false
      | _, _, _ => false
  | 3 =>
    decide (s.p0 < k) &&
      match viewAt ar s.aux, eqParts ar S0.concl, eqParts ar s.concl with
      | .fvar _vn vty, some (l, r, α), some (L, R, β) =>
        match viewAt ar L, viewAt ar R with
        | .abs t1 bl β1, .abs t2 br β2 =>
          viewAt ar β == .tyop2 NAME_ARROW vty α && t1 == vty && t2 == vty && β1 == β &&
            β2 == β && obD D s.o1 1 l s.aux 0 bl && obD D s.o2 1 r s.aux 0 br &&
            obN D s.o3 9 S0.hyps s.aux 0 && obN D s.o4 8 S0.hyps s.hyps 0
        | _, _ => false
      | _, _, _ => false
  | 4 =>
    match eqParts ar s.concl with
    | some (L, res, cod) =>
      match viewAt ar L with
      | .app ab arg cod' =>
        match viewAt ar ab with
        | .abs bty body φ =>
          cod' == cod && viewAt ar φ == .tyop2 NAME_ARROW bty cod &&
            obD D s.o1 0 body arg 0 res
        | _ => false
      | _ => false
    | none => false
  | 5 => obN D s.o1 7 s.hyps s.concl 0
  | 6 =>
    decide (s.p0 < k) && decide (s.p1 < k) &&
      match eqParts ar S0.concl with
      | some (l, r, α) =>
        viewAt ar α == .tyop0 NAME_BOOL && l == S1.concl && r == s.concl &&
          obN D s.o1 8 S0.hyps s.hyps 0 && obN D s.o2 8 S1.hyps s.hyps 0
      | none => false
  | 7 =>
    decide (s.p0 < k) && decide (s.p1 < k) &&
      match eqParts ar s.concl with
      | some (t, u, β) =>
        t == S0.concl && u == S1.concl && viewAt ar β == .tyop0 NAME_BOOL &&
          obN D s.o1 8 S0.hyps s.hyps (S1.concl + 1) &&
          obN D s.o2 8 S1.hyps s.hyps (S0.concl + 1)
      | none => false
  | 8 =>
    decide (s.p0 < k) && obD D s.o1 6 S0.concl s.aux 0 s.concl &&
      obD D s.o2 10 S0.hyps s.aux 0 s.hyps
  | 9 =>
    decide (s.p0 < k) && obD D s.o1 5 S0.concl s.aux 0 s.concl &&
      obD D s.o2 10 S0.hyps s.aux 1 s.hyps
  | 10 =>
    match D.axs[s.aux]? with
    | some (ah, ac) => ac == s.concl && obN D s.o1 8 ah s.hyps 0
    | none => false
  | _ => false

/-- Step `s` at index `k`: its conclusion is a closed boolean term row, its hypotheses a list
row, and its rule check passes. -/
def stepOk (k : Nat) (s : Step) : Bool :=
  (viewAt D.w.ar s.concl).isTm && viewAt D.w.ar (tyAt D.w.ar s.concl) == .tyop0 NAME_BOOL &&
    rngAt D.w.ar s.concl == 0 && (viewAt D.w.ar s.hyps).isList && ruleOk D k s

/-- The whole checker: the witness is well formed and every step checks. -/
def checkDag : Bool :=
  baseOk D.w && (List.range D.steps.length).all fun k =>
    match D.steps[k]? with
    | some s => stepOk D k s
    | none => false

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
