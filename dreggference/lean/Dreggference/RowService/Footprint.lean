-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.RowService.Reserve
/-!
A footprint theorem for a fixed bank. Fill the resource universe with
all inputs that affect enabledness or results, including fee accounts.
Runtime scheduling, resource meters and clock changes are not silently
assumed independent. The concrete instance below abstracts the balance
effect of a bonded close after authentication.
-/
namespace Dreggference.RowService.Footprint
set_option autoImplicit false

abbrev Store (K V : Type) := K → V

def Agree {K V : Type} (onKeys : K → Prop) (s t : Store K V) :=
  ∀ k, onKeys k → s k = t k

structure Action (K V : Type) where
  access : K → Prop
  writes : K → Prop
  enabled : Store K V → Prop
  apply : Store K V → Store K V
  included : ∀ k, writes k → access k
  frame : ∀ s k, ¬writes k → apply s k = s k
  ready : ∀ s t, Agree access s t → (enabled s ↔ enabled t)
  effects : ∀ s t, Agree access s t → Agree writes (apply s) (apply t)

variable {K V : Type} {a b : Action K V}

def Misses (a b : Action K V) := ∀ k, a.writes k → ¬b.access k

theorem unchanged (h : Misses a b) (s : Store K V) : Agree b.access (a.apply s) s :=
  fun k hk => a.frame s k (fun w => h k w hk)

theorem survives (h : Misses a b) (s : Store K V) :
    b.enabled (a.apply s) ↔ b.enabled s :=
  b.ready _ _ (unchanged h s)

/-- Two-way disjointness yields a commuting square and preserves both
    readiness tests. A one-way set check suffices only for one direction. -/
theorem diamond (ab : Misses a b) (ba : Misses b a) (s : Store K V) :
    (b.enabled (a.apply s) ↔ b.enabled s) ∧
    (a.enabled (b.apply s) ↔ a.enabled s) ∧
    a.apply (b.apply s) = b.apply (a.apply s) := by
  refine ⟨survives ab s, survives ba s, ?_⟩
  funext k
  by_cases wa : a.writes k
  · have wb : ¬ b.writes k := fun h => ab k wa (b.included k h)
    rw [b.frame (a.apply s) k wb]
    exact a.effects _ _ (unchanged ba s) k wa
  · rw [a.frame (b.apply s) k wa]
    by_cases wb : b.writes k
    · exact (b.effects _ _ (unchanged ab s) k wb).symm
    · rw [b.frame _ k wb,b.frame _ k wb,a.frame _ k wa]

/-- Three distinct authenticated accounts. A signer and an expired live
    stage are assumed. Model the transfer before network fees, with balances
    below any runtime overflow limit. -/
structure Keys where
  stage : Nat
  line : Nat
  keeper : Nat
  sl : stage ≠ line
  sk : stage ≠ keeper
  lk : line ≠ keeper

def touches (x : Keys) (k : Nat) := k = x.stage ∨ k = x.line ∨ k = x.keeper

def close (x : Keys) : Action Nat Nat where
  access := touches x
  writes := touches x
  enabled s := Reserve.bond ≤ s x.stage
  apply s k :=
    if k = x.stage then 0
    else if k = x.line then s k + (s x.stage - Reserve.reward)
    else if k = x.keeper then s k + Reserve.reward
    else s k
  included _ := id
  frame := by
    intro s k h
    simp [touches] at h
    simp [h]
  ready := by
    intro s t h
    rw [h x.stage (Or.inl rfl)]
  effects := by
    intro s t h k hk
    dsimp only
    rw [h k hk, h x.stage (Or.inl rfl)]

theorem close_pays (x : Keys) (s : Store Nat Nat) (live : (close x).enabled s) :
    (close x).apply s x.stage = 0 ∧
    (close x).apply s x.line + (close x).apply s x.keeper =
      s x.stage + s x.line + s x.keeper ∧
    ¬ (close x).enabled ((close x).apply s) := by
  unfold close at live ⊢
  simp [Ne.symm x.sl, Ne.symm x.sk, Ne.symm x.lk, Reserve.bond, Reserve.reward] at live ⊢
  omega

/- A client tactic: supply the two footprint proofs. No assertion about
   the account lists can discharge a missing locality lemma. -/
macro "row_diamond" : tactic =>
  `(tactic| (apply diamond <;> simp [Misses, close, touches] <;> omega))

theorem two_lines (s : Store Nat Nat) :
    let x := close ⟨0,1,2,by decide,by decide,by decide⟩
    let y := close ⟨3,4,5,by decide,by decide,by decide⟩
    (y.enabled (x.apply s) ↔ y.enabled s) ∧
    (x.enabled (y.apply s) ↔ x.enabled s) ∧
    x.apply (y.apply s) = y.apply (x.apply s) := by
  dsimp only
  row_diamond

/-- Two different stages crediting the same reserve serialize on it.
    This alone does not imply any order dependence in the amounts. -/
theorem shared_line (x y : Keys) (same : x.line = y.line) :
    ¬ Misses (close x) (close y) := by
  intro h
  exact h x.line (Or.inr (Or.inl rfl)) (Or.inr (Or.inl same))

end Dreggference.RowService.Footprint
