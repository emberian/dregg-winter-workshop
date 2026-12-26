-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Program
import PanZk.Zkvm.WalletBook.FormSpec

/-! # Passing the result of a recovery formula through the book's heap -/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
  {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem toldAt.unique {p v next v' next' : Word} {acc acc' : Dg}
    (h : toldAt mem p v next acc) (h' : toldAt mem p v' next' acc') :
    v = v' ∧ next = next' ∧ acc = acc' :=
  ⟨h.1.symm.trans h'.1, h.2.1.symm.trans h'.2.1, h.2.2.symm.trans h'.2.2⟩

theorem toldM_bwp {v next : W .u64} {acc : DW}
    (hv : v.id < n) (hnext : next.id < n) (hacc : acc.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (toldM v next acc) (fun e n' _ =>
      n ≤ n' ∧ e.id < n' ∧
      (gVal = true → toldAt mem (V e.id) (V v.id) (V next.id) (acc.v V))) := by
  unfold toldM
  refine (allocD_bwp hacc).step ?_
  intro x n₁ _ l₁ ⟨_, bx, hx⟩
  refine (bwp_consAllocW (Nat.lt_of_lt_of_le hnext l₁) bx).step ?_
  intro y n₂ _ l₂ ⟨_, by', hy, _⟩
  refine (bwp_consAllocW (Nat.lt_of_lt_of_le hv (Nat.le_trans l₁ l₂)) by').step ?_
  intro e n₃ _ l₃ ⟨_, be, he, _⟩
  refine .pure fun _ _ _ => ⟨by omega, be, fun t => ?_⟩
  simp only [toldAt, he t, W.fromConsPtr, hy t, W.fromHashPtr, hx t, and_self]

/-- A disabled read gives zero, also for a threshold with no children. -/
theorem tellM_bwp {e : W .u64} (he : e.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (tellM e) (fun t n' _ =>
      n ≤ n' ∧ t.1.id < n' ∧ t.2.1.id < n' ∧ t.2.2.Lt n' ∧
      (gVal = true → toldAt mem (V e.id) (V t.1.id) (V t.2.1.id) (t.2.2.v V)) ∧
      (gVal = false → V t.1.id = 0#64)) := by
  unfold tellM
  refine (bwp_consReadW (p := e.toConsPtr) he).step ?_
  intro a n₁ _ _ ⟨_, ba, ba', ha, hz⟩
  refine (bwp_consReadW (p := a.2.toConsPtr) ba').step ?_
  intro b n₂ _ _ ⟨_, bb, bb', hb, _⟩
  refine (readD_bwp bb').step ?_
  intro x n₃ _ _ ⟨_, bx, hx⟩
  refine .pure fun _ _ _ => ⟨by omega, by dsimp only; omega, by dsimp only; omega, bx,
    fun t => ?_, fun f => (hz f).1⟩
  obtain ⟨a₁, a₂⟩ := ha t
  obtain ⟨b₁, b₂⟩ := hb t
  dsimp only [W.toConsPtr] at a₁ a₂ b₁ b₂
  exact ⟨a₁.symm, by rw [← a₂]; exact b₁.symm, by rw [← a₂, ← b₂]; exact (hx t).symm⟩

#assert_std_axioms toldAt.unique toldM_bwp tellM_bwp

end PanZk.Zkvm.WalletBook
