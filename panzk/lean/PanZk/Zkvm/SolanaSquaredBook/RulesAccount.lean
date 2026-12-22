-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Rules

/-! # Rules for the fragments on Solana accounts, mints and deposits -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

theorem kind_of {x : Word} {b : Bool} (h : (decide (x = 1#64) || decide (x = 2#64) || decide (x = 3#64) || b) = true) :
    b = true ∨ x = 1#64 ∨ x = 2#64 ∨ x = 3#64 := by
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact .inl h

theorem left_of {x c d : Word} (h : ((decide (x = 1#64) && decide (c = 0#64) && decide (d = 0#64)) ||
      ((decide (x = 2#64) || decide (x = 3#64)) && decide (c ≠ 0#64))) = true) :
    (x = 1#64 ∧ c = 0#64 ∧ d = 0#64) ∨ ((x = 2#64 ∨ x = 3#64) ∧ c ≠ 0#64) := by
  simpa [and_assoc] using h

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem solM_bwp {t one two three : W .u64} {e : W .mask} {b : Bool} (ht : t.id < n) (h1 : one.id < n) (h2 : two.id < n) (h3 : three.id < n)
    (he : e.id < n) (v1 : V one.id = 1#64) (v2 : V two.id = 2#64) (v3 : V three.id = 3#64) (ve : V e.id = maskOf b) :
    SemBWP mem sponge CallOk V g true n es (solM t one two three e) (fun _ n' _ => n ≤ n' ∧
      (b = true ∨ V t.id = 1#64 ∨ V t.id = 2#64 ∨ V t.id = 3#64)) := by
  unfold solM
  bstep t1 e1
  bstep t2 e2
  bstep t3 e3
  bstep k1 e4
  bstep k2 e5
  bstep k3 e6
  refine (SemBWP.of_semWP (wp_requireW (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, e7⟩
  refine ⟨by omega, ?_⟩
  have e7 := e7 rfl
  rw [e6, e5, e4, e3, e2, e1, v1, v2, v3, ve, maskOf_or_maskOf, maskOf_or_maskOf, maskOf_or_maskOf, maskOf_getLsbD_zero] at e7
  exact kind_of e7

theorem leaveM_bwp {m : DW} {zero one two three : W .u64} (hm : m.Lt n) (h0 : zero.id < n) (h1 : one.id < n) (h2 : two.id < n)
    (h3 : three.id < n) (v0 : V zero.id = 0#64) (v1 : V one.id = 1#64) (v2 : V two.id = 2#64) (v3 : V three.id = 3#64) :
    SemBWP mem sponge CallOk V g true n es (leaveM m zero one two three) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      (WriteOk (m.v V) ∧ V o.id = maskOf (decide ((m.v V).a = 3#64)))) := by
  obtain ⟨_, _, _, _⟩ := hm
  unfold leaveM
  bstep u1 e1
  bstep u2 e2
  bstep u3 e3
  bstep c0 e4
  bstep d0 e5
  bstep pl1 e6
  bstep plain e7
  bstep tk1 e8
  bstep cn e9
  bstep tok e10
  bstep ok e11
  bstep u e12
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, e13⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, e14⟩
  refine .pure fun _ _ _ => ⟨by omega, by wlt, ⟨e13 rfl, e14 rfl, ?_⟩, by rw [e3, v3]; rfl⟩
  rw [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, v0, v1, v2, v3, SemBookWP.maskOf_or_maskOf, SemVmRefine.maskOf_and,
    SemVmRefine.maskOf_and, SemVmRefine.maskOf_and, maskOf_or_maskOf, maskOf_getLsbD_zero] at e12
  exact left_of e12

theorem tokenM_bwp {m : DW} {zero three : W .u64} (hm : m.Lt n) (h0 : zero.id < n) (h3 : three.id < n) (v0 : V zero.id = 0#64)
    (v3 : V three.id = 3#64) :
    SemBWP mem sponge CallOk V g true n es (tokenM m zero three) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = tokenOf (m.v V)) := by
  obtain ⟨_, _, _, _⟩ := hm
  unfold tokenM
  bstep u e1
  bstep neg e2
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, e3⟩
  refine ⟨by omega, by omega, ?_⟩
  rw [e3, e2, e1, v0, v3, maskOf_getLsbD_zero]
  by_cases w : V m.a.id = 3#64 <;> simp [tokenOf, DW.v, w]

theorem mintedM_bwp {mint : W .mask} {rsib a : W .u64} {e r : DW} {b : Bool} (hm : mint.id < n) (hs : rsib.id < n) (ha : a.id < n) (he : e.Lt n)
    (hr : r.Lt n) (vm : V mint.id = maskOf b) :
    SemBWP mem sponge (ContractCallOk (stepContracts H Q) mem) V g true n es (mintedM mint rsib a e r) (fun _ n' _ => n ≤ n' ∧
      (b = true → V a.id = (e.v V).a ∧ ∃ r', Put H Q (slotOf (e.v V)) (e.v V) (e.v V) (r.v V) r')) := by
  have ka := he.a
  unfold mintedM
  refine bwp_withGuard_tail (by wlt) fun g₁ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, e1⟩
  refine (memberM_bwp (by wlt) (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, e2⟩
  rw [vm, maskOf_getLsbD_zero] at e1 e2
  exact ⟨by omega, fun t => ⟨e1 (by simpa using t), e2 (by simpa using t)⟩⟩

/-- What `queueM` checks and makes of a deposit of `n` to `k`. -/
theorem queueM_bwp (hs : IsComp H Q sponge) {c : CW} {k : DW} {a zero one : W .u64} (hc : c.Lt n) (hk : k.Lt n) (ha : a.id < n)
    (h0 : zero.id < n) (h1 : one.id < n) (v0 : V zero.id = 0#64) (v1 : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g true n es (queueM c k a zero one) (fun o n' _ => n ≤ n' ∧ (o.1.id < n' ∧ o.2.1.Lt n' ∧ o.2.2.id < n') ∧
      ((V a.id).toNat < lim ∧ V c.inbox.id + 1#64 ≠ 0#64 ∧ V o.1.id = V c.inbox.id + 1#64 ∧ V o.2.2.id = V c.acts.id + 1#64) ∧
      o.2.1.v V = chainFrom H (c.deposits.v V) (inBlocks [(k.v V, V a.id)]) ∧ ChainIn H Q (c.deposits.v V) (inBlocks [(k.v V, V a.id)])) := by
  have := hc.inbox
  have := hc.acts
  have := hc.deposits
  unfold queueM
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, e0⟩
  bstep inbox e1
  bstep ok e2
  bstep u e3
  bfrag hashD_bwp hs (by dlt) (by dlt) with d1 e4
  bfrag hashD_bwp hs (by dlt) (by dlt) with d2 e5
  bstep acts e6
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by dlt, by wlt⟩, ⟨e0 rfl, ?_, by rw [e1, v1], by rw [e6, v1]⟩, ?_⟩
  · have ne := ne_of_mask e2 e3
    rwa [e1, v1] at ne
  · simp only [dwv, v0, v1] at e5
    rw [e4.1] at e5
    exact ⟨e5.1, e4.2, e5.2, trivial⟩

#assert_std_axioms solM_bwp leaveM_bwp tokenM_bwp mintedM_bwp queueM_bwp

end PanZk.Zkvm.SolanaSquared.Book
