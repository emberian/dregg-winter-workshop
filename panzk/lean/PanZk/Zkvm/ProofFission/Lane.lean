-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission
import PanZk.Zkvm.ProofFission.Program
import PanZk.Zkvm.SolanaSquaredBook.Rules

/-!
# A lane's words are the pool's numbers

`rest_exact`: a difference of two double-word products, with its borrow, is the difference of the products. `lane_trade`: the words
a lane computes, and the checks on its advice, are `trade`.
-/

namespace PanZk.Zkvm.ProofFission.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-! ## Products -/

def low (a b : Word) : Word := BitVec.ofNat 64 (a.toNat * b.toNat)
def high (a b : Word) : Word := BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)

theorem wp_mulW {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {a b : W .u64} (ha : a.id < n) (hb : b.id < n) :
    SemWP V g gVal n es (mulW a b) (fun o n' _ => n < n' ∧ (o.1.id < n' ∧ o.2.id < n') ∧
      V o.1.id = low (V a.id) (V b.id) ∧ V o.2.id = high (V a.id) (V b.id)) := ⟨by
  intro hlen _ _ hAg _
  let es' := estep es (.mul a.id b.id)
  change Agree V es' at hAg
  have hext : es.Extends es' := (estep_vals_len_and_extends es (.mul a.id b.id) rfl).2
  have look : ∀ {i : Nat}, i < n → es.v i = V i := fun {i} hi => ((Agree.of_extends hext hAg) i (by rw [hlen]; exact hi)).symm
  have hlen' : es'.vals.length = n + 2 := by
    rw [(estep_vals_len_and_extends es (.mul a.id b.id) rfl).1, hlen]; rfl
  have hget : ∀ k < 2, V (n + k) = [low (V a.id) (V b.id), high (V a.id) (V b.id)].getD k 0#64 := by
    intro k hk
    rw [hAg (n + k) (by omega)]
    simp only [es', estep, look ha, look hb]
    simp only [ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show n + k - es.vals.length = k by omega]
    rfl
  exact ⟨by show n < n + 2; omega, ⟨by show n < n + 2; omega, by show n + 1 < n + 2; omega⟩, hget 0 (by decide), hget 1 (by decide)⟩⟩

theorem rest_exact {a b c d : Word}
    (h : high a b + (if (low c d).toNat < (low a b).toNat then 1#64 else 0#64) = high c d) :
    a.toNat * b.toNat + (low c d - low a b).toNat = c.toNat * d.toNat := by
  have top : ∀ x y : Word, x.toNat * y.toNat ≤ 18446744073709551615 * 18446744073709551615 := fun x y =>
    Nat.mul_le_mul (by have := x.isLt; omega) (by have := y.isLt; omega)
  have h₁ := top a b
  have h₂ := top c d
  have h := congrArg BitVec.toNat h
  unfold low high at *
  generalize a.toNat * b.toNat = p at *
  generalize c.toNat * d.toNat = q at *
  have ofN : ∀ m : Nat, (BitVec.ofNat 64 m).toNat = m % 18446744073709551616 := fun m => BitVec.toNat_ofNat m 64
  rw [BitVec.toNat_sub, ofN, ofN]
  rw [BitVec.toNat_add, ofN, ofN, ofN, ofN] at h
  split at h
  · rw [show (1#64).toNat = 1 from rfl] at h; omega
  · rw [show (0#64).toNat = 0 from rfl] at h; omega

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

/-- Run one operation by its rule: `o` names its result and `h` what is known of it. -/
macro "bone" t:term " with " o:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP $t).step ?_
  intro $o _ _ _ ⟨_, _, _, $h⟩
  (try dsimp only)))

/-- The remainder is exact: over the integers, `a * b` and it make `c * d`. -/
theorem restM_bwp {a b c d bound : W .u64} (ha : a.id < n) (hb : b.id < n) (hc : c.id < n) (hd : d.id < n) (hk : bound.id < n) :
    SemBWP mem sponge CallOk V g true n es (restM a b c d bound) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      ∃ r, (V a.id).toNat * (V b.id).toNat + r = (V c.id).toNat * (V d.id).toNat ∧ r < (V bound.id).toNat) := by
  unfold restM
  refine (SemBWP.of_semWP (wp_mulW ha hb)).step ?_
  intro x _ _ _ ⟨_, ⟨_, _⟩, x₁, x₂⟩
  refine (SemBWP.of_semWP (wp_mulW (by omega) (by omega))).step ?_
  intro y _ _ _ ⟨_, ⟨_, _⟩, y₁, y₂⟩
  bstep r e
  bstep u lt
  bone (wp_ltW (by wlt) (by wlt)) with carry hcarry
  bstep zero h0
  bstep one h1
  bstep k hk'
  bstep hi hhi
  bstep u₂ same
  refine .pure fun _ _ _ => ⟨by omega, by omega, _, ?_, lt⟩
  rw [e, x₁, y₁]
  apply rest_exact
  rw [hcarry, maskOf_getLsbD_zero, h0, h1, x₁, y₁] at hk'
  rw [hhi, hk', x₂, y₂] at same
  simpa only [decide_eq_true_eq] using same

theorem minM_bwp {a b : W .u64} (ha : a.id < n) (hb : b.id < n) :
    SemBWP mem sponge CallOk V g true n es (minM a b) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      (V o.id).toNat = min (V a.id).toNat (V b.id).toNat) := by
  unfold minM
  bone (wp_ltW (by wlt) (by wlt)) with l hl
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, h⟩
  refine ⟨by omega, by omega, ?_⟩
  rw [h, hl, maskOf_getLsbD_zero]
  simp only [decide_eq_true_eq]
  split <;> omega
end

/-! ## A trade -/

theorem sub_word {x y : Word} (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat := BitVec.toNat_sub_of_le h

theorem add_word {x y : Word} (h : x.toNat + y.toNat < 18446744073709551616) : (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h

/-- The words of a lane, from what comes in to what is paid, and whether the order is filled. -/
structure Worked (a ea b eb ri ci ro co amount least u i net a₁ q v f out ea₁ all : Word) (ok : Bool) : Prop where
  fee_in : ∃ s, amount.toNat * ri.toNat + s = u.toNat * den.toNat ∧ s < den.toNat
  hi : i.toNat = min u.toNat ci.toNat
  hnet : net = amount - i
  ha₁ : a₁ = a + net
  quoted : ∃ r, q.toNat * a₁.toNat + r = b.toNat * net.toNat ∧ r < a₁.toNat
  fee_out : ∃ s, q.toNat * ro.toNat + s = v.toNat * den.toNat ∧ s < den.toNat
  hf : f.toNat = min v.toNat co.toNat
  hout : out = q - f
  hea : ea₁ = ea + i
  hall : all = a₁ + ea₁
  hok : ok = decide ((all.toNat < lim ∧ least.toNat ≤ out.toNat) ∧ out ≠ 0#64)

/-- **What a lane computes is `trade`.** -/
theorem lane_trade {a ea b eb ri ci ro co amount least u i net a₁ q v f out ea₁ all : Word} {ok : Bool}
    (w : Worked a ea b eb ri ci ro co amount least u i net a₁ q v f out ea₁ all ok) (hi : ri.toNat ≤ parts) (ho : ro.toNat ≤ parts)
    (ha : a.toNat + ea.toNat < lim) (hb : b.toNat + eb.toNat < lim) (hn : amount.toNat < lim) :
    trade ⟨ri.toNat, ci.toNat⟩ ⟨ro.toNat, co.toNat⟩ ⟨a.toNat, ea.toNat⟩ ⟨b.toNat, eb.toNat⟩ amount.toNat least.toNat =
      (⟨(if ok then a₁ else a).toNat, (if ok then ea₁ else ea).toNat⟩,
       ⟨(if ok then b - q else b).toNat, (if ok then eb + f else eb).toNat⟩, (if ok then out else 0#64).toNat) := by
  obtain ⟨fee_in, i_, rfl, rfl, quoted, fee_out, f_, rfl, rfl, rfl, ok_⟩ := w
  have fee_in : Covers (amount.toNat * ri.toNat) u.toNat := fee_in
  have fee_out : Covers (q.toNat * ro.toNat) v.toNat := fee_out
  -- The fee on what comes in is no more than that.
  have i₁ : i.toNat = Rate.of ⟨ri.toNat, ci.toNat⟩ amount.toNat := by rw [i_, fee_in.eq]; rfl
  have i₂ : i.toNat ≤ amount.toNat := by rw [i₁]; exact Rate.of_le hi _
  unfold lim at ha hb hn
  have n₁ := sub_word i₂
  have a₂ : (a + (amount - i)).toNat = a.toNat + (amount.toNat - i.toNat) := by rw [add_word (by omega), n₁]
  rw [a₂, n₁] at quoted
  have q₁ : q.toNat = quote a.toNat b.toNat (amount.toNat - i.toNat) := Divides.eq quoted
  have q₂ : q.toNat ≤ b.toNat := by rw [q₁]; exact quote_le _ _ _
  have f₁ : f.toNat = Rate.of ⟨ro.toNat, co.toNat⟩ q.toNat := by rw [f_, fee_out.eq]; rfl
  have f₂ : f.toNat ≤ q.toNat := by rw [f₁]; exact Rate.of_le ho _
  have o₁ := sub_word f₂
  have e₁ : (ea + i).toNat = ea.toNat + i.toNat := add_word (by omega)
  have b₁ := sub_word q₂
  have e₂ : (eb + f).toNat = eb.toNat + f.toNat := add_word (by omega)
  have all₁ : (a + (amount - i) + (ea + i)).toNat = a.toNat + ea.toNat + amount.toNat := by
    rw [add_word (by omega), a₂, e₁]; omega
  have nz : q - f ≠ 0#64 ↔ q.toNat - f.toNat ≠ 0 := by
    rw [← o₁, ne_eq, ne_eq, ← BitVec.toNat_inj]; exact Iff.rfl
  simp only [trade, Half.held, ← i₁, ← q₁, ← f₁]
  rw [all₁, o₁] at ok_
  by_cases c : a.toNat + ea.toNat + amount.toNat < lim ∧ least.toNat ≤ q.toNat - f.toNat ∧ q.toNat - f.toNat ≠ 0
  · have t : ok = true := by rw [ok_, decide_eq_true_eq]; exact ⟨⟨c.1, c.2.1⟩, nz.2 c.2.2⟩
    rw [ite_eq_left c]
    simp only [t, ite_true, a₂, e₁, b₁, e₂, o₁]
  · have t : ok = false := by
      rw [ok_, decide_eq_false_iff_not]; exact fun h => c ⟨h.1.1, h.1.2, nz.1 h.2⟩
    rw [ite_eq_right c]
    simp only [t, Bool.false_eq_true, ite_false]
    rfl

#assert_std_axioms wp_mulW rest_exact restM_bwp minM_bwp lane_trade

end PanZk.Zkvm.ProofFission.Book
