-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelConsistency

/-!
# PanZk.ZkLean.ShardedProof — a kernel proof in pieces

A shard proves its goal from the goals of earlier shards: as a closed proof of `A₁ → … → Aₙ → G`, which the checker
takes on its own, without import ports. `shards_sound` joins them by application.
-/

namespace PanZk.ZkLean.NextSizeUpgrade

open PanZk.ZkLean PanZk.ZkLean.Teeth PanZk.ZkLean.KernelModel PanZk.ZkLean.KernelConsistency

set_option autoImplicit false

attribute [local irreducible] E

/-! ## Shards -/

/-- `A₁ → … → Aₙ → G`, for closed statements. -/
def arrows : List Expr → Expr → Expr
  | [], G => G
  | A :: As, G => .forallE A (arrows As G)

/-- A shard proves `goal` from the goals in `uses`. -/
structure Shard where
  uses : List Expr
  goal : Expr

def Shard.stmt (s : Shard) : Expr := arrows s.uses s.goal

/-- Each shard uses only goals of earlier shards. `done` are the goals so far. -/
def Linked : List Expr → List Shard → Prop
  | _, [] => True
  | done, s :: ss => (∀ A ∈ s.uses, A ∈ done) ∧ s.goal.bvarRange = 0 ∧ (∀ A ∈ s.uses, A.bvarRange = 0) ∧ Linked (s.goal :: done) ss

/-- Provable over `Teeth.E` with sorts below `N`. -/
def Proved (N : Nat) (G : Expr) : Prop := ∃ pf, EqIn (Below N) ⟨E, []⟩ [] pf pf G

theorem arrows_closed {G : Expr} (hG : G.bvarRange = 0) : ∀ {As : List Expr}, (∀ A ∈ As, A.bvarRange = 0) → (arrows As G).bvarRange = 0
  | [], _ => hG
  | A :: As, h => by
    have h1 := h A (by simp)
    have h2 := arrows_closed hG (As := As) fun B hB => h B (by simp [hB])
    simp [arrows, Expr.bvarRange, h1, h2]

theorem Proved.cut {N : Nat} {A G : Expr} (hG : G.bvarRange = 0) (h : Proved N (.forallE A G)) (hA : Proved N A) : Proved N G := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨a, ha⟩ := hA
  have := EqIn.app hf ha
  rw [show Expr.inst1 G a = G from Expr.instAt_of_range_le G 0 a (by omega)] at this
  exact ⟨_, this⟩

theorem arrows_cut {N : Nat} {G : Expr} (hG : G.bvarRange = 0) : ∀ {As : List Expr}, (∀ A ∈ As, A.bvarRange = 0) →
    Proved N (arrows As G) → (∀ A ∈ As, Proved N A) → Proved N G
  | [], _, h, _ => h
  | _ :: _, c, h, k => arrows_cut hG (fun B hB => c B (by simp [hB]))
      (h.cut (arrows_closed hG fun B hB => c B (by simp [hB])) (k _ (by simp))) fun B hB => k B (by simp [hB])

/-- **Shards join.** If each is proved and uses only earlier goals, every goal is proved. -/
theorem shards_sound {N : Nat} : ∀ {ss : List Shard} {done : List Expr}, (∀ A ∈ done, Proved N A) → Linked done ss →
    (∀ s ∈ ss, Proved N s.stmt) → ∀ s ∈ ss, Proved N s.goal
  | [], _, _, _, _ => by simp
  | s :: ss, done, hd, hl, hp => by
    have hs : Proved N s.goal := arrows_cut hl.2.1 hl.2.2.1 (hp s (by simp)) fun A hA => hd A (hl.1 A hA)
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hs
    · refine shards_sound (done := s.goal :: done) (fun A hA => ?_) hl.2.2.2 (fun u hu => hp u (by simp [hu])) t ht
      rcases List.mem_cons.1 hA with rfl | hA
      · exact hs
      · exact hd A hA

#assert_std_axioms shards_sound

end PanZk.ZkLean.NextSizeUpgrade
