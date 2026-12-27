-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.SealCModel
import Dsig.Verifier.WiringCEnd

/-! # The compiled product check and bank fold, with the trust in Rust named

`SealC.sealC` (`se_seal`) and `SealC.foldC` (`se_fold`) are `SealC.check` and `SealC.fold` at
`instHd cx`, whose operations are the bodiless externs `se_*` that `dsig-slab/src/seal_lean.rs`
supplies. As `Dsig.Verifier.WiringCEnd` does for the wiring, this module states what those
operations must do, per call, and concludes that when Rust's evaluation did not fail the run at
`SealCModel` accepts.

The handles of a seal carry linear forms in the mask bank, so the arena read here
(`WiringCEnd.Arena`) is the Rust arena at one bank (`Dsig.Verifier.HidArena.HArena.at`): a check of
a carried value is a bank query, and `Call.assertZero` holds at the banks where that query is
zero. The check multiplies carried values by public ones only (the drawn `e`, the opened values),
so no product wire enters its clauses.

* `Hom`, `check_hom`, `fold_hom`: a map of instances carries both definitions.
* `Call.<member>`, `pair`, `sndHom`: as in the receivers' End modules. The operations are any
  instance `R` over words; Rust's is `SealC.instHd cx`.
* `CheckSound`, `check_accepts`; `FoldSound`, `fold_accepts`. -/

namespace Dsig.Verifier.SealCEnd

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.SealCModel (Env St Model Tok)
open Dsig.Verifier.WiringCEnd (Arena PH getD_append_right')

set_option autoImplicit false

/-! ## A map of instances carries the check and the fold -/

section hom

/-- A map of instances of `SealC.Ops` that commutes with every operation. -/
structure Hom {H₁ T₁ H₂ T₂ : Type} [SealC.Ops H₁ T₁] [SealC.Ops H₂ T₂] (φ : H₁ → H₂) (ψ : T₁ → T₂) : Prop where
  mul : ∀ a c, φ (SealC.Ops.mul a c) = SealC.Ops.mul (φ a) (φ c)
  add : ∀ a c, φ (SealC.Ops.add a c) = SealC.Ops.add (φ a) (φ c)
  word : ∀ i, SealC.Ops.word H₁ i = SealC.Ops.word H₂ i
  get : ∀ t i, φ (SealC.Ops.get t i) = SealC.Ops.get (ψ t) i
  recv : ∀ t tag k, ψ (SealC.Ops.recv H₁ t tag k) = SealC.Ops.recv H₂ (ψ t) tag k
  draw : ∀ t, ψ (SealC.Ops.draw H₁ t) = SealC.Ops.draw H₂ (ψ t)
  assertZero : ∀ t h, ψ (SealC.Ops.assertZero t h) = SealC.Ops.assertZero (ψ t) (φ h)
  factor : ∀ j i, φ (SealC.Ops.factor (T := T₁) j i) = SealC.Ops.factor (T := T₂) j i
  slot : ∀ s, φ (SealC.Ops.slot (T := T₁) s) = SealC.Ops.slot (T := T₂) s
  query : ∀ i, φ (SealC.Ops.query (T := T₁) i) = SealC.Ops.query (T := T₂) i

variable {H₁ T₁ H₂ T₂ : Type} [SealC.Ops H₁ T₁] [SealC.Ops H₂ T₂] {φ : H₁ → H₂} {ψ : T₁ → T₂} (hφ : Hom φ ψ)
include hφ

theorem checkFrom_hom (o p j : UInt64) (t : T₁) :
    ψ (SealC.checkFrom H₁ o p j t) = SealC.checkFrom H₂ o p j (ψ t) := by
  conv => lhs; rw [SealC.checkFrom]
  conv => rhs; rw [SealC.checkFrom]
  by_cases h : j < p
  · simp only [h, ↓reduceDIte]
    rw [checkFrom_hom o p (j + 1)]
    simp only [SealC.opens, SealC.ties, hφ.assertZero, hφ.add, hφ.mul, hφ.get, hφ.factor, hφ.slot]
  · simp only [h, ↓reduceDIte]
termination_by (p - j).toNat
decreasing_by exact SealC.sub_succ_lt h

theorem check_hom (t : T₁) : ψ (SealC.check H₁ t) = SealC.check H₂ (ψ t) := by
  simp only [SealC.check, hφ.word, apply_ite ψ, checkFrom_hom hφ, hφ.recv, hφ.draw]

theorem foldFrom_hom (n : UInt64) (lam : H₁) (i : UInt64) (acc pw : H₁) :
    φ (SealC.foldFrom H₁ n lam i acc pw) = SealC.foldFrom H₂ n (φ lam) i (φ acc) (φ pw) := by
  conv => lhs; rw [SealC.foldFrom]
  conv => rhs; rw [SealC.foldFrom]
  by_cases h : i < n
  · simp only [h, ↓reduceDIte]
    rw [foldFrom_hom n lam (i + 1)]
    simp only [hφ.add, hφ.mul, hφ.query]
  · simp only [h, ↓reduceDIte]
termination_by (n - i).toNat
decreasing_by exact SealC.sub_succ_lt h

theorem fold_hom (t : T₁) : ψ (SealC.fold H₁ t) = SealC.fold H₂ (ψ t) := by
  simp only [SealC.fold, hφ.word, apply_ite ψ, hφ.assertZero, foldFrom_hom hφ, hφ.query, hφ.get, hφ.draw]

end hom

/-! ## What each call must return -/

namespace Call

variable {F : Type} [LawfulCommRing F] (R : SealC.Ops UInt64 UInt64) (env : Env F) (A : Arena F)

/-- `se_mul`: the product of the handles' values. -/
def mul (a c : UInt64) : Prop := A.val (R.mul a c) = CommRingOps.mul (A.val a) (A.val c)
/-- `se_add`: the sum. -/
def add (a c : UInt64) : Prop := A.val (R.add a c) = CommRingOps.add (A.val a) (A.val c)
/-- `se_get`: an entry below the token. -/
def get (t i : UInt64) : Prop := i.toNat < t.toNat ∧ R.get t i = A.scr.getD i.toNat 0
/-- `se_recv`: `k` entries, the first `k` values of the check's message `tag`. -/
def recv (t tag k : UInt64) : Prop :=
  (R.recv t tag k).toNat = t.toNat + k.toNat ∧
    ∀ u, u < k.toNat → A.val (A.scr.getD (t.toNat + u) 0) = (env.msg tag.toNat).getD u CommRingOps.zero
/-- `se_draw`: one entry, the drawn challenge. -/
def draw (t : UInt64) : Prop := (R.draw t).toNat = t.toNat + 1 ∧ A.val (A.scr.getD t.toNat 0) = env.e
/-- `se_assert_zero`: the token unchanged, the handle's value zero. -/
def assertZero (t h : UInt64) : Prop := R.assertZero t h = t ∧ A.val h = CommRingOps.zero
/-- `se_factor`: factor `i` of the run's product `j`. -/
def factor (j i : UInt64) : Prop := A.val (R.factor j i) = env.fac j.toNat i.toNat
/-- `se_slot`: the bank's slot `s`. -/
def slot (s : UInt64) : Prop := A.val (R.slot s) = env.bank s.toNat
/-- `se_query`: the recorded bank query `i`. -/
def query (i : UInt64) : Prop := A.val (R.query i) = env.q i.toNat

end Call

/-! ## The paired run -/

section pair

variable {F : Type} [LawfulCommRing F]

/-- Rust's scratch list reads as the model's state `σ` at the token `t`. -/
def Inv (A : Arena F) (t : UInt64) (σ : St F) : Prop :=
  t.toNat = σ.s.length ∧ σ.ok = true ∧ ∀ j, j < σ.s.length → A.val (A.scr.getD j 0) = σ.s.getD j zero

/-- A token of the paired run. -/
structure PT (A : Arena F) where
  t : UInt64
  σ : St F
  g : Prop
  inv : g → Inv A t σ

/-- A run of entries appended to the scratch list, read by Rust from the token on. -/
theorem inv_append (A : Arena F) (σ : St F) (t t' : UInt64) (r : List F) (hi : Inv A t σ)
    (ht : t'.toNat = t.toNat + r.length)
    (hr : ∀ u, u < r.length → A.val (A.scr.getD (t.toNat + u) 0) = r.getD u zero) :
    Inv A t' { σ with s := σ.s ++ r } := by
  obtain ⟨i1, i2, i3⟩ := hi
  refine ⟨by rw [ht, i1, List.length_append], i2, fun j hj => ?_⟩
  simp only [List.length_append] at hj
  rcases Nat.lt_or_ge j σ.s.length with hj' | hj'
  · rw [show (σ.s ++ r).getD j zero = σ.s.getD j zero by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj']]
    exact i3 j hj'
  · obtain ⟨u, rfl⟩ : ∃ u, j = σ.s.length + u := ⟨j - σ.s.length, by omega⟩
    rw [getD_append_right', ← i1]
    exact hr u (by omega)

variable (R : SealC.Ops UInt64 UInt64) (env : Env F) (A : Arena F)

/-- The handles of the paired run of the operations `R` against the model `env`. -/
abbrev Pair (_ : SealC.Ops UInt64 UInt64) (_ : Env F) (A : Arena F) : Type := PH A

/-- Its tokens. -/
abbrev PairT (_ : SealC.Ops UInt64 UInt64) (_ : Env F) (A : Arena F) : Type := PT A

/-- `get` in the paired run. -/
def pGet (tk : PT A) (i : UInt64) : PH A where
  a := R.get tk.t i
  v := tk.σ.s.getD i.toNat zero
  g := tk.g ∧ Call.get R A tk.t i
  agree := fun ⟨gt, hc⟩ => by
    obtain ⟨i1, -, i3⟩ := tk.inv gt
    rw [hc.2]; exact i3 _ (i1 ▸ hc.1)

/-- `recv` in the paired run. -/
def pRecv (tk : PT A) (tag k : UInt64) : PT A where
  t := R.recv tk.t tag k
  σ := { tk.σ with s := tk.σ.s ++ (List.range k.toNat).map fun i => (env.msg tag.toNat).getD i zero }
  g := tk.g ∧ Call.recv R env A tk.t tag k
  inv := fun ⟨gt, hc⟩ => inv_append A tk.σ tk.t _ _ (tk.inv gt) (by rw [hc.1]; simp) fun u hu => by
    simp only [List.length_map, List.length_range] at hu
    rw [hc.2 u hu]; simp [List.getD_eq_getElem?_getD, hu]

/-- `draw` in the paired run. -/
def pDraw (tk : PT A) : PT A where
  t := R.draw tk.t
  σ := { tk.σ with s := tk.σ.s ++ [env.e] }
  g := tk.g ∧ Call.draw R env A tk.t
  inv := fun ⟨gt, hc⟩ => inv_append A tk.σ tk.t _ [env.e] (tk.inv gt) (by rw [hc.1]; rfl) fun u hu => by
    have hu0 : u = 0 := by simp at hu; omega
    subst hu0; rw [Nat.add_zero, hc.2]; rfl

/-- `assertZero` in the paired run. -/
noncomputable def pAssertZero (tk : PT A) (h : PH A) : PT A where
  t := R.assertZero tk.t h.a
  σ := { tk.σ with ok := tk.σ.ok && @decide (h.v = zero) (Classical.propDecidable _) }
  g := tk.g ∧ h.g ∧ Call.assertZero R A tk.t h.a
  inv := fun ⟨gt, gh, hc⟩ => by
    obtain ⟨i1, i2, i3⟩ := tk.inv gt
    refine ⟨by rw [hc.1]; exact i1, ?_, i3⟩
    show (tk.σ.ok && @decide (h.v = zero) (Classical.propDecidable _)) = true
    rw [i2, Bool.true_and]
    exact @decide_eq_true (h.v = zero) (Classical.propDecidable _) (by rw [← h.agree gh, hc.2])

/-- **The paired run's operations**: `R`'s call beside the model's operation, recording its clause. -/
noncomputable instance pair : SealC.Ops (Pair R env A) (PairT R env A) where
  mul p q := ⟨R.mul p.a q.a, mul p.v q.v, p.g ∧ q.g ∧ Call.mul R A p.a q.a,
    fun ⟨gp, gq, hc⟩ => by rw [hc, p.agree gp, q.agree gq]⟩
  add p q := ⟨R.add p.a q.a, add p.v q.v, p.g ∧ q.g ∧ Call.add R A p.a q.a,
    fun ⟨gp, gq, hc⟩ => by rw [hc, p.agree gp, q.agree gq]⟩
  word := env.w
  get := pGet R A
  recv := pRecv R env A
  draw := pDraw R env A
  assertZero := pAssertZero R A
  factor j i := ⟨R.factor j i, env.fac j.toNat i.toNat, Call.factor R env A j i, id⟩
  slot s := ⟨R.slot s, env.bank s.toNat, Call.slot R env A s, id⟩
  query i := ⟨R.query i, env.q i.toNat, Call.query R env A i, id⟩

/-- **The model's run is the paired run's second component.** -/
theorem sndHom : Hom (H₁ := Pair R env A) (T₁ := PairT R env A) (H₂ := Model env) (T₂ := Tok env)
    (fun p => PH.v p) (fun tk => PT.σ tk) where
  mul _ _ := rfl
  add _ _ := rfl
  word _ := rfl
  get _ _ := rfl
  recv _ _ _ := rfl
  draw _ := rfl
  assertZero _ _ := rfl
  factor _ _ := rfl
  slot _ := rfl
  query _ := rfl

/-- The paired run's first token: the empty scratch list at the token `0`. -/
def start : PT A := ⟨0, ⟨[], true⟩, True, fun _ => ⟨rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩

/-- **The trust in the operations `R`, for one evaluation of the product check** (`se_seal`): they
read the words `env.w`, and if the evaluation did not fail every call of the paired run met its
clause. Who discharges it for `SealC.instHd cx`: `seal_lean::check` over a verifier's `Recorder`. -/
structure CheckSound : Prop where
  word : ∀ i, R.word i = env.w i
  calls : A.ok = true → (SealC.check (Pair R env A) (T := PairT R env A) (start A)).g

/-- The same for one evaluation of the bank fold (`se_fold`): `seal_lean::fold`. -/
structure FoldSound : Prop where
  word : ∀ i, R.word i = env.w i
  calls : A.ok = true → (SealC.fold (Pair R env A) (T := PairT R env A) (start A)).g

/-- The completed check run relates all scratch entries to the model,
including the length identified by the final token. -/
theorem check_inv (hs : CheckSound R env A) (hok : A.ok = true) :
    Inv A (SealC.check (Pair R env A) (T := PairT R env A) (start A)).t
      (SealC.check (Model env) (⟨[], true⟩ : Tok env)) := by
  have h := (SealC.check (Pair R env A) (T := PairT R env A) (start A)).inv (hs.calls hok)
  rw [check_hom (sndHom R env A) (start A)] at h
  exact h

/-- **If the evaluation of the product check did not fail, the model's check accepts.** -/
theorem check_accepts (hs : CheckSound R env A) (hok : A.ok = true) :
    (SealC.check (Model env) (⟨[], true⟩ : Tok env)).ok = true :=
  (check_inv R env A hs hok).2.1

/-- The completed fold run relates all scratch entries to the model,
including the length identified by the final token. -/
theorem fold_inv (hs : FoldSound R env A) (hok : A.ok = true) :
    Inv A (SealC.fold (Pair R env A) (T := PairT R env A) (start A)).t
      (SealC.fold (Model env) (⟨[], true⟩ : Tok env)) := by
  have h := (SealC.fold (Pair R env A) (T := PairT R env A) (start A)).inv (hs.calls hok)
  rw [fold_hom (sndHom R env A) (start A)] at h
  exact h

/-- **If the evaluation of the bank fold did not fail, the model's fold accepts.** -/
theorem fold_accepts (hs : FoldSound R env A) (hok : A.ok = true) :
    (SealC.fold (Model env) (⟨[], true⟩ : Tok env)).ok = true :=
  (fold_inv R env A hs hok).2.1

end pair

#assert_std_axioms checkFrom_hom check_hom foldFrom_hom fold_hom inv_append sndHom check_accepts fold_accepts

end Dsig.Verifier.SealCEnd
