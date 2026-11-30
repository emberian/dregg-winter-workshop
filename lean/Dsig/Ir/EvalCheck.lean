import Dsig.Ir.IntReflect

/-! # `Dsig.Ir.EvalCheck` — polynomial identities checked at a verifier challenge

A descriptor's `evalChecks` are identities `Σ_terms coeff · X^shift · F(X) · V(X) = 0` in
`Fp61[X]` (`EmitEvalCheck`). `V` is `Σ_rows weight · value · X^exponent` over one table, `F` the same
over public and preprocessed columns. A verifier checks such an identity at one random point of
the challenge field, so a nonzero identity of degree `D` passes with probability at most
`D / |F|`.

* `evalCheckSat`: the identity holds coefficient by coefficient. This, not its value at a point,
  is the relation: `SatEval` is `Sat` together with every eval check.
* `checkEvalBool` decides it from the coefficients up to the degree bound `evalCheckDegree`
  (`checkEvalBool_iff`): above the bound every coefficient is zero (`evalCheckCoeff_above`).

`Sat` itself does not look at `evalChecks` (as it does not look at `keccakCalls`), so for a
descriptor with eval checks the relation a proof system must establish is `SatEval`.
-/
namespace Dsig.Ir

open Dsig.Piop

set_option autoImplicit false

/-- `Σ_{i < n} f i` in `Fp61`. -/
def sumF : Nat → (Nat → Fp61) → Fp61
  | 0, _ => CommRingOps.zero
  | n + 1, f => CommRingOps.add (sumF n f) (f n)

/-- The exponent row `r` of `t` carries in `p` (the value of the preprocessed column `exponent`). -/
def evalRowExp {d : CanonicalDescriptor} (pub : PublicAssign d) (w : WitnessAssign d) (t : EmitTable)
    (p : EmitEvalPoly) (r : Nat) : Nat :=
  (evalEmitColAt pub w t r p.exponent).val

/-- Row `r`'s contribution `weight · value` to `p`. -/
def evalRowVal {d : CanonicalDescriptor} (pub : PublicAssign d) (w : WitnessAssign d) (t : EmitTable)
    (p : EmitEvalPoly) (r : Nat) : Fp61 :=
  CommRingOps.mul (evalEmitColAt pub w t r p.weight) (evalEmitExpr (evalEmitColAt pub w t r) p.value)

/-- Coefficient `e` of `Σ_rows weight · value · X^exponent`. -/
def evalPolyCoeff (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (p : EmitEvalPoly) (e : Nat) : Fp61 :=
  match findTable d p.table with
  | none => CommRingOps.zero
  | some t => sumF (1 <<< t.logRows) fun r =>
      if evalRowExp pub w t p r = e then evalRowVal pub w t p r else CommRingOps.zero

/-- Coefficient `e` of a term's factor; `none` is the constant `1`. -/
def evalFactorCoeff (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d) :
    Option EmitEvalPoly → Nat → Fp61
  | none, e => if e = 0 then CommRingOps.one else CommRingOps.zero
  | some p, e => evalPolyCoeff d pub w p e

/-- Coefficient `n` of `coeff · X^shift · F(X) · V(X)`. -/
def evalTermCoeff (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (tm : EmitEvalTerm) (n : Nat) : Fp61 :=
  if n < tm.shift then CommRingOps.zero
  else CommRingOps.mul (Fp61.ofNat tm.coeff)
    (sumF (n - tm.shift + 1) fun e =>
      CommRingOps.mul (evalFactorCoeff d pub w tm.factor e) (evalPolyCoeff d pub w tm.poly (n - tm.shift - e)))

/-- Coefficient `n` of the whole identity. -/
def evalCheckCoeff (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (c : EmitEvalCheck) (n : Nat) : Fp61 :=
  c.terms.foldr (fun tm acc => CommRingOps.add (evalTermCoeff d pub w tm n) acc) CommRingOps.zero

/-- The identity holds in `Fp61[X]`: every coefficient is zero. -/
def evalCheckSat (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (c : EmitEvalCheck) : Prop :=
  ∀ n, evalCheckCoeff d pub w c n = CommRingOps.zero

/-- `Sat` and every eval check of the descriptor: the relation of a descriptor with eval checks. -/
def SatEval (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d) : Prop :=
  Sat d pub w ∧ ∀ c ∈ d.evalChecks, evalCheckSat d pub w c

theorem satEval_iff_sat_of_nil (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (h : d.evalChecks = []) : SatEval d pub w ↔ Sat d pub w := by
  simp [SatEval, h]

/-! ## The degree bound -/

/-- The largest exponent of `p`'s rows (`0` for a missing table or a column that is not
    preprocessed; `validateEvalChecks` rejects both). -/
def evalPolyDegree (d : CanonicalDescriptor) (p : EmitEvalPoly) : Nat :=
  match findTable d p.table with
  | none => 0
  | some t => (preprocessedMax t p.exponent).getD 0

/-- The degree of a term's factor (`0` for the constant `1`). -/
def evalFactorDegree (d : CanonicalDescriptor) : Option EmitEvalPoly → Nat
  | none => 0
  | some f => evalPolyDegree d f

def evalTermDegree (d : CanonicalDescriptor) (tm : EmitEvalTerm) : Nat :=
  tm.shift + evalFactorDegree d tm.factor + evalPolyDegree d tm.poly

/-- A bound on the degree of the identity (`evalCheckCoeff_above`). -/
def evalCheckDegree (d : CanonicalDescriptor) (c : EmitEvalCheck) : Nat :=
  (c.terms.map (evalTermDegree d)).foldr max 0

theorem sumF_zero (n : Nat) (f : Nat → Fp61) (h : ∀ i, i < n → f i = CommRingOps.zero) :
    sumF n f = CommRingOps.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumF]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]
    exact LawfulCommRing.add_zero _

theorem le_foldr_max_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- The exponent a row carries is at most the column's largest value. -/
theorem evalRowExp_le {d : CanonicalDescriptor} (pub : PublicAssign d) (w : WitnessAssign d)
    (t : EmitTable) (p : EmitEvalPoly) (m : Nat) (hm : preprocessedMax t p.exponent = some m)
    (r : Nat) (hr : r < 1 <<< t.logRows) : evalRowExp pub w t p r ≤ m := by
  unfold evalRowExp evalEmitColAt
  unfold preprocessedMax findColumn at hm
  split at hm
  · rename_i n hc
    rw [hc]; cases hm
    simp only [Fp61.ofNat]
    exact Nat.le_trans (Nat.mod_le _ _) (by omega)
  · rename_i n vs hc
    rw [hc]; cases hm
    simp only [Fp61.ofNat]
    refine Nat.le_trans (Nat.mod_le _ _) ?_
    cases hv : vs[r]? with
    | none => exact Nat.zero_le _
    | some x => exact le_foldr_max_of_mem (List.mem_of_getElem? hv)
  · cases hm

/-- The exponent column is preprocessed (as `validateEvalChecks` requires). -/
def EvalPolyWf (d : CanonicalDescriptor) (p : EmitEvalPoly) : Prop :=
  ∀ t, findTable d p.table = some t → (preprocessedMax t p.exponent).isSome

theorem evalPolyCoeff_above (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (p : EmitEvalPoly) (hwf : EvalPolyWf d p) (e : Nat) (he : evalPolyDegree d p < e) :
    evalPolyCoeff d pub w p e = CommRingOps.zero := by
  unfold evalPolyCoeff
  unfold evalPolyDegree at he
  split
  · rfl
  · rename_i t ht
    rw [ht] at he
    simp only at he
    apply sumF_zero
    intro r hr
    cases hm : preprocessedMax t p.exponent with
    | none => have := hwf t ht; rw [hm] at this; cases this
    | some m =>
      rw [hm] at he
      have := evalRowExp_le pub w t p m hm r hr
      have hne : evalRowExp pub w t p r ≠ e := by simp at he; omega
      simp [hne]

theorem evalFactorCoeff_above (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (f : Option EmitEvalPoly) (hwf : ∀ p, f = some p → EvalPolyWf d p) (e : Nat)
    (he : evalFactorDegree d f < e) :
    evalFactorCoeff d pub w f e = CommRingOps.zero := by
  cases f with
  | none => simp only [evalFactorDegree] at he; simp [evalFactorCoeff]; omega
  | some p => exact evalPolyCoeff_above d pub w p (hwf p rfl) e he

/-- Every polynomial of the term has a preprocessed exponent column. -/
def EvalTermWf (d : CanonicalDescriptor) (tm : EmitEvalTerm) : Prop :=
  EvalPolyWf d tm.poly ∧ ∀ p, tm.factor = some p → EvalPolyWf d p

theorem evalTermCoeff_above (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (tm : EmitEvalTerm) (hwf : EvalTermWf d tm) (n : Nat) (hn : evalTermDegree d tm < n) :
    evalTermCoeff d pub w tm n = CommRingOps.zero := by
  unfold evalTermCoeff
  split
  · rfl
  · rw [sumF_zero, LawfulCommRing.mul_zero]
    intro e he
    unfold evalTermDegree at hn
    by_cases hef : evalFactorDegree d tm.factor < e
    · rw [evalFactorCoeff_above d pub w tm.factor hwf.2 e hef,
        LawfulCommRing.zero_mul]
    · rw [evalPolyCoeff_above d pub w tm.poly hwf.1 _ (by omega), LawfulCommRing.mul_zero]

theorem foldr_max_ge {α : Type} (f : α → Nat) {l : List α} {a : α} (h : a ∈ l) :
    f a ≤ (l.map f).foldr max 0 :=
  le_foldr_max_of_mem (List.mem_map.mpr ⟨a, h, rfl⟩)

theorem foldr_termCoeff_above (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (n : Nat) : ∀ (ts : List EmitEvalTerm), (∀ tm ∈ ts, EvalTermWf d tm) →
      (ts.map (evalTermDegree d)).foldr max 0 < n →
      ts.foldr (fun tm acc => CommRingOps.add (evalTermCoeff d pub w tm n) acc) CommRingOps.zero =
        CommRingOps.zero
  | [], _, _ => rfl
  | tm :: ts, hwf, hn => by
    simp only [List.foldr_cons, List.map_cons] at hn ⊢
    rw [evalTermCoeff_above d pub w tm (hwf tm (List.mem_cons_self ..)) n (by omega),
      foldr_termCoeff_above d pub w n ts (fun t ht => hwf t (List.mem_cons_of_mem _ ht)) (by omega),
      LawfulCommRing.add_zero]

/-- **Above `evalCheckDegree` every coefficient of a well-formed identity is zero.** -/
theorem evalCheckCoeff_above (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (c : EmitEvalCheck) (hwf : ∀ tm ∈ c.terms, EvalTermWf d tm) (n : Nat)
    (hn : evalCheckDegree d c < n) : evalCheckCoeff d pub w c n = CommRingOps.zero :=
  foldr_termCoeff_above d pub w n c.terms hwf hn

/-- The coefficients up to the degree bound are zero. -/
def checkEvalBool (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (c : EmitEvalCheck) : Bool :=
  (List.range (evalCheckDegree d c + 1)).all fun n => evalCheckCoeff d pub w c n == CommRingOps.zero

theorem checkEvalBool_iff (d : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (c : EmitEvalCheck) (hwf : ∀ tm ∈ c.terms, EvalTermWf d tm) :
    checkEvalBool d pub w c = true ↔ evalCheckSat d pub w c := by
  unfold checkEvalBool evalCheckSat
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h n
    by_cases hn : n < evalCheckDegree d c + 1
    · exact h n hn
    · exact evalCheckCoeff_above d pub w c hwf n (by omega)
  · intro h n _; exact h n

/-! ## A product identity

`A(X) · V(X) - R(X) = 0` on one table: `A = 2 + 3X` public, `V = 5 + 7X` and `R` committed. It holds
for `R = 10 + 29X + 21X^2` and fails when one coefficient of `R` is off by one. -/

def productTable : EmitTable :=
  { name := "t", logRows := 2,
    columns := [.committed "v", .committed "r", .pubCol "a", .preprocessedIndex "i",
      .preprocessedValues "low" [1, 1, 0, 0], .preprocessedValues "all" [1, 1, 1, 1]] }

def productCheck (expCol : String) : EmitEvalCheck :=
  { name := "product",
    terms := [
      { coeff := 1, shift := 0,
        factor := some { table := "t", weight := "low", exponent := "i", value := .col "a" },
        poly := { table := "t", weight := "low", exponent := expCol, value := .col "v" } },
      { coeff := p61 - 1, shift := 0, factor := none,
        poly := { table := "t", weight := "all", exponent := "i", value := .col "r" } }] }

def productDescriptor (expCol : String) : CanonicalDescriptor :=
  { tables := [productTable], polyGates := [], logupPulls := [], linmemBuses := [],
    beforeBounds := [], keccakCalls := [], evalChecks := [productCheck expCol] }

def productAssign (r2 : Nat) : TableAssignment := fun _ c row =>
  Fp61.ofNat <| match c, row with
    | "a", 0 => 2 | "a", 1 => 3
    | "v", 0 => 5 | "v", 1 => 7
    | "r", 0 => 10 | "r", 1 => 29 | "r", 2 => r2
    | _, _ => 0

theorem productDescriptor_valid : (validateEvalChecks (productDescriptor "i")).isOk = true := by
  decide

/-- An exponent read from a committed column is refused: the prover could move a coefficient. -/
theorem committed_exponent_is_refused : (validateEvalChecks (productDescriptor "v")).isOk = false := by
  decide

theorem product_identity_holds :
    checkEvalBool (productDescriptor "i") (productAssign 21) (productAssign 21) (productCheck "i") = true := by
  decide

theorem product_identity_with_wrong_coefficient_fails :
    checkEvalBool (productDescriptor "i") (productAssign 22) (productAssign 22) (productCheck "i") = false := by
  decide

end Dsig.Ir
