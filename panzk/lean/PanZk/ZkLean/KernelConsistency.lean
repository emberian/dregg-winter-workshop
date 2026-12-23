-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelFixtureModel
import PanZk.ZkLean.KernelSets
import PanZk.ZkLean.RawConv
import PanZk.ZkLean.KernelSortsCert
import Dsig.Tactics.StdAxioms

/-!
# PanZk.ZkLean.KernelConsistency — no derivation of `False`

`Teeth.E` holds `False`, `Eq`, `Nat` with literals and its recursor into every universe, `Exists`, `TwoProp` and a
definition, all admitted by `checkDecl`. About every derivation of the kernel's judgments over it, not only those that
some checker accepts:

* `consistent_below_three`: none that types only the sorts `Prop`, `Type` and `Type 1` concludes `False`. There is no
  hypothesis. The model has three universes and lives in Lean's `Type 4`.
* `false_needs_type_two`: so a derivation of `False`, if there were one, would use `Sort u : Sort (u + 1)` at some `u ≥ 3`.
* `consistent_of_tower`: with set models of every finite height there is none at all.
* `consistent_iff_levels`: consistency is exactly the conjunction of its instances at each bound on the sorts.

**The boundary.** Each instance of `consistent_iff_levels` asks for one more universe than its bound. A Lean theorem has a fixed
number of them, so this method proves the instance at each numeral, and no single theorem by this method proves them all.
This is the expected shape: a system of Lean's strength does not prove its own consistency. It is a remark on the method
and not a theorem of this file, and `consistent_of_tower` keeps what is missing as a hypothesis.

**What the typing of conversion is for.** `untyped_conversion_types_all` closes the same rules under the untyped `RawConv`. Every
closed expression is then a type of `Prop`, `False` included. In `Teeth.E` the untyped relation joins `0` and `1`
(`raw_zero_one`), which no derivation below three universes does (`zero_ne_one`).

`E` has no structure with projections. The environment of `VaultFloor`, which has, is in `PanZk.ZkLean.VaultFloorConsistency`; other inductive
types, in particular the programs of `VkRefinement`, are not covered.
-/

namespace PanZk.ZkLean.KernelConsistency

open PanZk.ZkLean PanZk.ZkLean.Teeth PanZk.ZkLean.KernelModel

set_option autoImplicit false

universe w

-- Facts about `E` come from `E_entries`; unification never needs to run the checker.
attribute [local irreducible] E

/-- The kernel's `False`. -/
def falseE : Expr := .const 20 []

/-- The level `u` is below `N`, its parameters read as `0`. -/
def Below (N : Nat) (u : Level) : Prop := u.eval (fun _ => 0) < N

instance (N : Nat) (u : Level) : Decidable (Below N u) := inferInstanceAs (Decidable (_ < _))

/-! ## Consistency -/

/-- A set model with `N` universes refutes every proof of `False` that types only sorts below `N`. -/
theorem consistent_of_model {N : Nat} (M : SetModel.{w} N) (lps : List Nat) :
    ¬ ∃ pf, EqIn (Below N) ⟨E, lps⟩ [] pf pf falseE :=
  no_proof_of_empty (fixtureModel M) (ℓ := fun _ => 0) (fun _ h => h) fun _ => den_ty d_false

/-- **No derivation over `Teeth.E` that types only `Prop`, `Type` and `Type 1` proves `False`.** -/
theorem consistent_below_three (lps : List Nat) : ¬ ∃ pf, EqIn (Below 3) ⟨E, lps⟩ [] pf pf falseE :=
  consistent_of_model KernelSets.threeUniverses lps

/-- **No certificate that lists only sorts below three is accepted at `False`.** The condition is a check of the certificate. -/
theorem no_certificate_below_three (lps : List Nat) (c : TyCert) (hc : sortsT (fun u => decide (Below 3 u)) c = true)
    (pf : Expr) : checkTy ⟨E, lps⟩ [] c ≠ some (pf, falseE) := fun h =>
  consistent_below_three lps ⟨pf, (checkTy_in _ _ c _ _ hc h).mono fun _ hu => of_decide_eq_true hu⟩

/-- A derivation of `False` would type a sort at level three or above, whatever finite list of sorts it uses. -/
theorem false_needs_type_two {lps : List Nat} {pf : Expr} {L : List Level}
    (h : EqIn (· ∈ L) ⟨E, lps⟩ [] pf pf falseE) : ∃ u ∈ L, 3 ≤ u.eval fun _ => 0 := by
  apply Classical.byContradiction
  intro k
  exact consistent_below_three lps ⟨pf, h.mono fun u hu => Nat.lt_of_not_le fun hl => k ⟨u, hu, hl⟩⟩

theorem list_below (L : List Level) : ∃ N, ∀ u ∈ L, Below N u := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons u L ih =>
    obtain ⟨N, h⟩ := ih
    refine ⟨max N (u.eval (fun _ => 0) + 1), fun x hx => ?_⟩
    unfold Below at h ⊢
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := h x hx; omega

/-- **Consistency is its instances at each bound on the sorts**, over any environment and at any type. -/
theorem consistent_iff_levels (T : TCtx) (A : Expr) :
    (¬ ∃ pf, HasType T [] pf A) ↔ ∀ N, ¬ ∃ pf, EqIn (Below N) T [] pf pf A := by
  constructor
  · rintro h N ⟨pf, d⟩; exact h ⟨pf, d.hasType⟩
  · rintro h ⟨pf, d⟩
    obtain ⟨L, d⟩ := d.sorts
    obtain ⟨N, hN⟩ := list_below L
    exact h N ⟨pf, d.mono hN⟩

/-- **With set models of every finite height, `False` has no proof at all.** -/
theorem consistent_of_tower (tower : ∀ N, Nonempty (SetModel.{w} N)) (lps : List Nat) :
    ¬ ∃ pf, HasType ⟨E, lps⟩ [] pf falseE :=
  (consistent_iff_levels _ _).2 fun N => let ⟨M⟩ := tower N; consistent_of_model M lps

/-- No declaration checker accepts such a proof: what `checkTy` accepts has a derivation. -/
theorem no_certificate_of_tower (tower : ∀ N, Nonempty (SetModel.{w} N)) (lps : List Nat) (c : TyCert) (pf : Expr) :
    checkTy ⟨E, lps⟩ [] c ≠ some (pf, falseE) := fun h =>
  consistent_of_tower tower lps ⟨pf, checkTy_sound _ _ _ _ _ h⟩

/-- `0` and `1` are not equal in the kernel, below three universes. -/
theorem zero_ne_one (lps : List Nat) : ¬ EqIn (Below 3) ⟨E, lps⟩ [] (.lit (.natVal 0)) (.lit (.natVal 1)) natT := by
  intro h
  let M := KernelSets.threeUniverses
  obtain ⟨T, v, hT, h0, h1, _⟩ := (eqIn_sound (fixtureModel M) (ℓ := fun _ => 0) (fun _ h => h) h trivial).2
    (fun _ => (M.pt, M.tr)) (by simp [Sat])
  obtain rfl : T = M.nat := ty_unique hT (den_ty d_nat)
  have e0 : v = M.num 0 := den_unique h0 (.of ⟨rfl, rfl⟩)
  have e1 : v = M.num 1 := den_unique h1 (.of ⟨rfl, rfl⟩)
  exact absurd (M.num_inj _ _ (e0.symm.trans e1)) (by decide)

/-! ## Without types in the conversion -/

/-- `TwoProp.rec M x y k`. -/
def spine (M x y : Expr) (k : Nat) : Expr := Expr.mkApps (.const 43 []) [M, x, y, .const k []]

theorem two_rec : E.recInfo? 43 = some ([], twoRecInfo) := by
  unfold Env.recInfo? Env.find?; rw [E_entries.1]; rfl
theorem two_find : E.find? 40 = some ⟨40, [], propS, .induct ⟨0, 0, [41, 42], [40], false, .zero, []⟩⟩ ∧
    E.find? 41 = some ⟨41, [], twoT, .ctor 40 0 0 0⟩ ∧ E.find? 42 = some ⟨42, [], twoT, .ctor 40 1 0 0⟩ := by
  unfold Env.find?; rw [E_entries.1]; exact ⟨rfl, rfl, rfl⟩

/-- **Untyped conversion joins all closed expressions**: `TwoProp.rec M x y` at the two proofs of `TwoProp`, which are
equal, computes to `x` and to `y`. -/
theorem raw_total {T : TCtx} (hT : T.env = E) (Γ : LCtx) {x y : Expr} (hx : x.bvarRange = 0) (hy : y.bvarRange = 0) :
    RawConv T Γ x y := by
  obtain ⟨env, lps⟩ := T
  obtain rfl : env = E := hT
  have redex : ∀ i, i = 0 ∨ i = 1 → RawConv ⟨E, lps⟩ Γ (Expr.mkApps (twoRhs i) [propS, x, y]) (if i = 1 then x else y) := by
    intro i hi
    have lx : ∀ c d, Expr.liftLoose c d x = x := fun c d => Expr.liftLoose_of_range_le x c d (by omega)
    have ix : ∀ c v, Expr.instAt c v x = x := fun c v => Expr.instAt_of_range_le x c v (by omega)
    have ly : ∀ c d, Expr.liftLoose c d y = y := fun c d => Expr.liftLoose_of_range_le y c d (by omega)
    refine .trans (.congApp (.congApp .beta .refl) .refl) (.trans (.congApp .beta .refl) (.trans .beta ?_))
    rcases hi with rfl | rfl <;>
      simp only [Expr.inst1, Expr.instAt, propS, lx, ix, ly, Nat.lt_irrefl, ite_true, ite_false, Nat.reduceAdd, Nat.reduceLT,
        Nat.reduceEqDiff, Nat.zero_ne_one] <;> exact .refl
  have side : ∀ k i, (k = 41 ∧ i = 1) ∨ (k = 42 ∧ i = 0) → RawConv ⟨E, lps⟩ Γ (spine propS x y k) (if i = 1 then x else y) := by
    intro k i h
    have r : List.find? (fun rr => rr.ctor == k) twoRecInfo.rules = some ⟨k, 0, twoRhs i⟩ := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have := RawConv.iota (T := ⟨E, lps⟩) (Γ := Γ) (us := []) (pre := [propS, x, y]) (cus := []) (cargs := []) (extra := [])
      two_rec r rfl rfl rfl
    refine .trans this ?_
    have e : (twoRhs i).instLevels [] [] = twoRhs i := by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    show RawConv _ _ (Expr.mkApps ((twoRhs i).instLevels [] []) [propS, x, y]) _
    rw [e]
    exact redex i (by omega)
  have two : HasType ⟨E, lps⟩ Γ (.const 40 []) (.sort .zero) :=
    .const (T := ⟨E, lps⟩) two_find.1 rfl rfl
  have a : HasType ⟨E, lps⟩ Γ (.const 41 []) (.const 40 []) := 
    .const (T := ⟨E, lps⟩) two_find.2.1 rfl rfl
  have b : HasType ⟨E, lps⟩ Γ (.const 42 []) (.const 40 []) := 
    .const (T := ⟨E, lps⟩) two_find.2.2 rfl rfl
  exact .trans (.symm (side 41 1 (by simp))) (.trans (.congApp .refl (.proofIrrel two a b)) (side 42 0 (by simp)))

/-- **If conversion is not typed, `Prop` has every closed expression as a type**: any judgment that contains the kernel's and is
closed under changing a type along `RawConv` proves `False`. -/
theorem untyped_conversion_types_all (J : Expr → Expr → Prop) (kernel : ∀ e A, HasType ⟨E, []⟩ [] e A → J e A)
    (conv : ∀ e A B, J e A → RawConv ⟨E, []⟩ [] A B → J e B) : J propS falseE :=
  conv _ typeS _ (kernel _ _ (.sort rfl)) (raw_total rfl [] rfl rfl)

/-- The untyped relation joins `0` and `1`. -/
theorem raw_zero_one : RawConv ⟨E, []⟩ [] (.lit (.natVal 0)) (.lit (.natVal 1)) := raw_total rfl [] rfl rfl

/-- So untyped conversion along types is not a derived rule: closing the kernel's typing under it adds a proof of `False`. -/
theorem untyped_conversion_not_derivable :
    ¬ ∀ e A B, EqIn (Below 3) ⟨E, []⟩ [] e e A → RawConv ⟨E, []⟩ [] A B → EqIn (Below 3) ⟨E, []⟩ [] e e B := fun h =>
  consistent_below_three [] ⟨propS, h _ typeS _ (.sort (show (0 : Nat) < 3 by decide) rfl) (raw_total rfl [] rfl rfl)⟩

#assert_std_axioms KernelModel.eqIn_sound KernelModel.den_unique KernelModel.ty_unique KernelModel.no_proof_of_empty
  KernelModel.fixtureModel KernelSets.threeUniverses defEq_iff_sorts hasType_iff_sorts
  consistent_of_model consistent_below_three no_certificate_below_three false_needs_type_two consistent_iff_levels consistent_of_tower
  no_certificate_of_tower zero_ne_one raw_total untyped_conversion_types_all raw_zero_one untyped_conversion_not_derivable

end PanZk.ZkLean.KernelConsistency
