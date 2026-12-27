-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightAlgebra

/-!
# Compositional value specifications for the LastProof weight helpers

Every `Gen` helper used after `openingG` (`mulTo`, `addTo`, `subTo`, `mulAddTo`,
`copyTo`, `fMulNew`, `fAddNew`, `fSubNew`, `constant`, `comb3New`, `eqOf`,
`eqTableNew`, `dotNew`, `shiftTableG`, `shiftTo`, `eqPowersExt`, `pairsG`)
writes only inside a bounded region `[lo, hi)` away from `weight` (emitting zero
`Weight.inputs` terms) and computes its exact algebraic formula in `VSt`.
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open SolanaLift.SolanaSquared.Whole (primitiveSteps afterSteps)
open SolanaLift.LastProof.Weigh
open CommRingOps LawfulCommRing

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-! ## Region preservation (`KeptOut`) -/

/-- Memory outside `[lo, hi)` is untouched in both `elts` and `wds`. -/
def KeptOut (lo hi : Nat) (s s' : VSt) : Prop :=
  (∀ z, z + 24 ≤ lo ∨ hi ≤ z → s'.elts z = s.elts z) ∧
  (∀ z, z + 8 ≤ lo ∨ hi ≤ z → s'.wds z = s.wds z)

theorem keptOut_refl (lo hi : Nat) (s : VSt) : KeptOut lo hi s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem keptOut_trans {lo hi : Nat} {s₁ s₂ s₃ : VSt}
    (h₁ : KeptOut lo hi s₁ s₂) (h₂ : KeptOut lo hi s₂ s₃) : KeptOut lo hi s₁ s₃ :=
  ⟨fun z hz => (h₂.1 z hz).trans (h₁.1 z hz), fun z hz => (h₂.2 z hz).trans (h₁.2 z hz)⟩

theorem keptOut_mono {lo₁ hi₁ lo₂ hi₂ : Nat} {s s' : VSt}
    (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) (h : KeptOut lo₁ hi₁ s s') : KeptOut lo₂ hi₂ s s' :=
  ⟨fun z hz => h.1 z (by omega), fun z hz => h.2 z (by omega)⟩

theorem keptOut_put (s : VSt) (d : Nat) (v : Ext) : KeptOut d (d + 24) s (s.put d v) :=
  ⟨fun z hz => VSt.put_far s v hz, fun z hz => by simp [VSt.put, hz]⟩

theorem keptOut_put_need (s : VSt) (P : Prop) (d : Nat) (v : Ext) :
    KeptOut d (d + 24) s ((s.need P).put d v) :=
  keptOut_put (s.need P) d v

theorem keptOut_putMany (s : VSt) (t n : Nat) (f : Nat → Ext) :
    KeptOut t (t + 24 * n) s (s.putMany t n f) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · simp only [VSt.putMany]
    rw [ite_eq_right (by omega), ite_eq_left hz]
  · simp only [VSt.putMany]
    rw [ite_eq_left hz]

theorem putMany_at (s : VSt) (t n : Nat) (f : Nat → Ext) (j : Nat) (hj : j < n) :
    (s.putMany t n f).elts (t + 24 * j) = some (f j) := by
  simp only [VSt.putMany]
  have h1 : t ≤ t + 24 * j ∧ t + 24 * j < t + 24 * n ∧ (t + 24 * j - t) % 24 = 0 := by omega
  rw [ite_eq_left h1]
  have h2 : (t + 24 * j - t) / 24 = j := by omega
  rw [h2]

theorem away_flat_op {w d a b : Nat} {o : FOp} (h : 24 ≤ d ∧ (w + 24 ≤ d ∨ d + 24 ≤ w)) :
    ClosingFrame.flat 0 w (.op o d a b) = true := by
  simp only [ClosingFrame.flat, ClosingFrame.away, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem away_flat_copy {w d a : Nat} (h : 24 ≤ d ∧ (w + 24 ≤ d ∨ d + 24 ≤ w)) :
    ClosingFrame.flat 0 w (.copy d a) = true := by
  simp only [ClosingFrame.flat, ClosingFrame.away, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem away_flat_number {w d v : Nat} (h : 24 ≤ d ∧ (w + 24 ≤ d ∨ d + 24 ≤ w)) :
    ClosingFrame.flat 0 w (.number d v) = true := by
  simp only [ClosingFrame.flat, ClosingFrame.away, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem away_flat_dot {w d a b n : Nat} (h : 24 ≤ d ∧ (w + 24 ≤ d ∨ d + 24 ≤ w)) :
    ClosingFrame.flat 0 w (.dot d a b n) = true := by
  simp only [ClosingFrame.flat, ClosingFrame.away, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem away_flat_eqTable {w d x n : Nat} (h : 24 ≤ d ∧ (w + 24 ≤ d ∨ d + 24 * 2 ^ n ≤ w)) :
    ClosingFrame.flat 0 w (.eqTable d x n) = true := by
  simp only [ClosingFrame.flat, ClosingFrame.away, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem away_flat_shift {w f d t amt n : Nat} (h : 24 ≤ d ∧ (w + 24 ≤ d ∨ d + 48 ≤ w)) :
    ClosingFrame.flat 0 w (.shift f d t amt n) = true := by
  simp only [ClosingFrame.flat, ClosingFrame.away, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem away_flat_eqPowers {w d at_ rem xb cubes : Nat} (h : 24 ≤ d ∧ (w + 24 ≤ d ∨ d + 24 ≤ w)) :
    ClosingFrame.flat 0 w (.eqPowers d at_ rem xb cubes) = true := by
  simp only [ClosingFrame.flat, ClosingFrame.away, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-! ## Additional `EvalG` combinators -/

theorem evalG_mark {E : Env} {I : Bytes} {w : Nat} (P : Build → VSt → Prop)
    (hm : ∀ b s, P b s → b.marks = false) :
    EvalG E I w mark P (fun _ b' s' ts => P b' s' ∧ ts = []) := by
  intro b s hp
  rw [wpG_mark, ite_eq_right (by rw [hm b s hp]; decide)]
  exact ⟨[], (List.append_nil _).symm, rfl, hp, rfl⟩

theorem evalG_withRooms {E : Env} {I : Bytes} {w : Nat} {α : Type} {g : Gen α}
    {P : Build → VSt → Prop} {Q : α → Build → VSt → List Term → Prop}
    (hg : ∀ b s, P b s →
      wpG g (fun a b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.marks = b.marks ∧
          Q a { b' with next := b.next }
            (afterSteps E I s (primitiveSteps tail)) (inputs E I w (primitiveSteps tail) s)) b) :
    EvalG E I w (withRooms g) P Q := by
  intro b s hp
  rw [wpG_withRooms]
  exact hg b s hp

theorem evalG_withRoomsAt {E : Env} {I : Bytes} {w : Nat} {α : Type} {g : Gen α}
    {at_ count : Nat} {P : Build → VSt → Prop} {Q : α → Build → VSt → List Term → Prop}
    (h1 : ∀ b s, P b s →
      wpG g (fun a b' =>
        b'.next ≤ at_ + 24 * count →
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.marks = b.marks ∧
          Q a { b' with next := b.next, top := max b.top b'.top }
            (afterSteps E I s (primitiveSteps tail)) (inputs E I w (primitiveSteps tail) s))
        { b with next := at_ })
    (h2 : EvalG E I w (withRooms g) P Q) :
    EvalG E I w (withRoomsAt at_ count g) P Q := by
  intro b s hp
  rw [wpG_withRoomsAt]
  have ha := h1 b s hp
  unfold wpG at ha ⊢
  dsimp only at ha ⊢
  split
  · rename_i hle
    exact ha hle
  · exact h2 b s hp

/-! ## Primitive step helpers -/

section Helpers
variable (E : Env) (I : Bytes) (w : Nat)

/-- Direct single-step lemma for `copyTo`, carrying `KeptOut` from `s` to `s'`. -/
theorem step_copyTo (d a : Nat) (hw : 24 ≤ d ∧ (w + 24 ≤ d ∨ d + 24 ≤ w)) {b : Build} {s : VSt} {v : Ext}
    (ha : s.elts a = some v) :
    wpG (copyTo d a) (fun _ b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        s'.elts d = some v ∧ KeptOut d (d + 24) s s' ∧ inputs E I w (primitiveSteps tail) s = []) b := by
  unfold copyTo; rw [wpG_put]
  refine ⟨[.copy d a], Array.toList_push, rfl, rfl, ?_, ?_, ?_⟩
  · change (Step.val1 E I (.copy d a) s).elts d = some v
    simp only [Step.val1, VSt.put_self, VSt.val_of _ ha]
  · exact keptOut_put_need s _ d _
  · exact inputs_flat_single E I w _ s (away_flat_copy hw)

theorem step_mulTo (d a c : Nat) (hw : 24 ≤ d ∧ (w + 24 ≤ d ∨ d + 24 ≤ w)) {b : Build} {s : VSt} {va vc : Ext}
    (ha : s.elts a = some va) (hc : s.elts c = some vc) :
    wpG (mulTo d a c) (fun _ b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        s'.elts d = some (CommRingOps.mul va vc) ∧ KeptOut d (d + 24) s s' ∧
        inputs E I w (primitiveSteps tail) s = []) b := by
  unfold mulTo
  by_cases h : d = c
  · rw [ite_eq_left h, wpG_put]
    refine ⟨[.op .mul d c a], Array.toList_push, rfl, rfl, ?_, keptOut_put_need s _ d _,
      inputs_flat_single E I w _ s (away_flat_op hw)⟩
    change (Step.val1 E I (.op .mul d c a) s).elts d = some (CommRingOps.mul va vc)
    simp only [Step.val1, FOp.val, VSt.put_self, VSt.val_of _ ha, VSt.val_of _ hc, mul_comm]
  · rw [ite_eq_right h, wpG_put]
    refine ⟨[.op .mul d a c], Array.toList_push, rfl, rfl, ?_, keptOut_put_need s _ d _,
      inputs_flat_single E I w _ s (away_flat_op hw)⟩
    change (Step.val1 E I (.op .mul d a c) s).elts d = some (CommRingOps.mul va vc)
    simp only [Step.val1, FOp.val, VSt.put_self, VSt.val_of _ ha, VSt.val_of _ hc]

theorem step_addTo (d a c : Nat) (hw : 24 ≤ d ∧ (w + 24 ≤ d ∨ d + 24 ≤ w)) {b : Build} {s : VSt} {va vc : Ext}
    (ha : s.elts a = some va) (hc : s.elts c = some vc) :
    wpG (addTo d a c) (fun _ b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        s'.elts d = some (add va vc) ∧ KeptOut d (d + 24) s s' ∧
        inputs E I w (primitiveSteps tail) s = []) b := by
  unfold addTo; rw [wpG_put]
  refine ⟨[.op .add d a c], Array.toList_push, rfl, rfl, ?_, keptOut_put_need s _ d _,
    inputs_flat_single E I w _ s (away_flat_op hw)⟩
  change (Step.val1 E I (.op .add d a c) s).elts d = some (add va vc)
  simp only [Step.val1, FOp.val, VSt.put_self, VSt.val_of _ ha, VSt.val_of _ hc]

theorem step_subTo (d a c : Nat) (hw : 24 ≤ d ∧ (w + 24 ≤ d ∨ d + 24 ≤ w)) {b : Build} {s : VSt} {va vc : Ext}
    (ha : s.elts a = some va) (hc : s.elts c = some vc) :
    wpG (subTo d a c) (fun _ b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        s'.elts d = some (CommRingOps.sub va vc) ∧ KeptOut d (d + 24) s s' ∧
        inputs E I w (primitiveSteps tail) s = []) b := by
  unfold subTo; rw [wpG_put]
  refine ⟨[.op .sub d a c], Array.toList_push, rfl, rfl, ?_, keptOut_put_need s _ d _,
    inputs_flat_single E I w _ s (away_flat_op hw)⟩
  change (Step.val1 E I (.op .sub d a c) s).elts d = some (CommRingOps.sub va vc)
  simp only [Step.val1, FOp.val, VSt.put_self, VSt.val_of _ ha, VSt.val_of _ hc]

theorem step_mulAddTo (d a c : Nat) (hw : 24 ≤ d ∧ (w + 24 ≤ d ∨ d + 24 ≤ w)) {b : Build} {s : VSt} {vd va vc : Ext}
    (hd : s.elts d = some vd) (ha : s.elts a = some va) (hc : s.elts c = some vc) :
    wpG (mulAddTo d a c) (fun _ b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        s'.elts d = some (add vd (CommRingOps.mul va vc)) ∧ KeptOut d (d + 24) s s' ∧
        inputs E I w (primitiveSteps tail) s = []) b := by
  unfold mulAddTo; rw [wpG_put]
  refine ⟨[.op .mulAdd d a c], Array.toList_push, rfl, rfl, ?_, keptOut_put_need s _ d _,
    inputs_flat_single E I w _ s (away_flat_op hw)⟩
  change (Step.val1 E I (.op .mulAdd d a c) s).elts d = some (add vd (CommRingOps.mul va vc))
  simp only [Step.val1, FOp.val, VSt.put_self, VSt.val_of _ hd, VSt.val_of _ ha, VSt.val_of _ hc]

theorem step_mulAddTo_weight (a c : Nat) {b : Build} {s : VSt} {va vc : Ext}
    (ha : s.elts a = some va) (hc : s.elts c = some vc) :
    wpG (mulAddTo w a c) (fun _ b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        KeptOut w (w + 24) s s' ∧
        inputs E I w (primitiveSteps tail) s = [(.product, CommRingOps.mul va vc)]) b := by
  unfold mulAddTo; rw [wpG_put]
  refine ⟨[.op .mulAdd w a c], Array.toList_push, rfl, rfl, keptOut_put_need s _ w _, ?_⟩
  change inputs E I w [.op .mulAdd w a c] s = _
  rw [inputs_mulAdd_w, VSt.val_of _ ha, VSt.val_of _ hc]

theorem step_addTo_weight (c : Nat) {b : Build} {s : VSt} {vc : Ext}
    (hc : s.elts c = some vc) :
    wpG (addTo w w c) (fun _ b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        KeptOut w (w + 24) s s' ∧
        inputs E I w (primitiveSteps tail) s = [(.batch, vc)]) b := by
  unfold addTo; rw [wpG_put]
  refine ⟨[.op .add w w c], Array.toList_push, rfl, rfl, keptOut_put_need s _ w _, ?_⟩
  change inputs E I w [.op .add w w c] s = _
  rw [inputs_add_w, VSt.val_of _ hc]

/-- Chain two `wpG` step theorems cleanly! -/
theorem step_bind {α β : Type} {g : Gen α} {f : α → Gen β} {b : Build} {s : VSt}
    {M : α → Build → VSt → List Term → Prop} {Q : β → Build → VSt → List Term → Prop}
    (hg : wpG g (fun a b₁ =>
      ∃ t₁, b₁.steps.toList = b.steps.toList ++ t₁ ∧ b₁.marks = b.marks ∧
        M a b₁ (afterSteps E I s (primitiveSteps t₁)) (inputs E I w (primitiveSteps t₁) s)) b)
    (hf : ∀ a b₁ s₁ ts₁, M a b₁ s₁ ts₁ →
      wpG (f a) (fun r b₂ =>
        ∃ t₂, b₂.steps.toList = b₁.steps.toList ++ t₂ ∧ b₂.marks = b₁.marks ∧
          Q r b₂ (afterSteps E I s₁ (primitiveSteps t₂)) (ts₁ ++ inputs E I w (primitiveSteps t₂) s₁)) b₁) :
    wpG (g >>= f) (fun r b₂ =>
      ∃ t, b₂.steps.toList = b.steps.toList ++ t ∧ b₂.marks = b.marks ∧
        Q r b₂ (afterSteps E I s (primitiveSteps t)) (inputs E I w (primitiveSteps t) s)) b := by
  rw [wpG_bind]
  refine wpG_mono g (fun a b₁ ⟨t₁, hs₁, hm₁, hM⟩ => ?_) b hg
  refine wpG_mono (f a) (fun r b₂ ⟨t₂, hs₂, hm₂, hQ⟩ => ?_) b₁ (hf a b₁ _ _ hM)
  refine ⟨t₁ ++ t₂, by rw [hs₂, hs₁, List.append_assoc], hm₂.trans hm₁, ?_⟩
  rw [primitiveSteps_append, afterSteps_append, inputs_append']
  exact hQ

theorem step_fMulNew (a c : Nat) {b : Build} {s : VSt} {va vc : Ext}
    (hw : 24 ≤ b.next ∧ (w + 24 ≤ b.next ∨ b.next + 24 ≤ w))
    (ha : s.elts a = some va) (hc : s.elts c = some vc) :
    wpG (fMulNew a c) (fun d b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ d = b.next ∧
        b'.next = b.next + 24 ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        s'.elts d = some (CommRingOps.mul va vc) ∧ KeptOut b.next (b.next + 24) s s' ∧
        inputs E I w (primitiveSteps tail) s = []) b := by
  unfold fMulNew
  rw [wpG_bind, wpG_room, wpG_bind]
  refine wpG_mono (mulTo b.next a c) (fun _ b' ⟨t, hs, hn, hm, hv, hk, hi⟩ => ?_) _
    (step_mulTo E I w b.next a c hw ha hc)
  rw [wpG_pure]
  exact ⟨t, hs, rfl, hn, hm, hv, hk, hi⟩

theorem step_fAddNew (a c : Nat) {b : Build} {s : VSt} {va vc : Ext}
    (hw : 24 ≤ b.next ∧ (w + 24 ≤ b.next ∨ b.next + 24 ≤ w))
    (ha : s.elts a = some va) (hc : s.elts c = some vc) :
    wpG (fAddNew a c) (fun d b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ d = b.next ∧
        b'.next = b.next + 24 ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        s'.elts d = some (add va vc) ∧ KeptOut b.next (b.next + 24) s s' ∧
        inputs E I w (primitiveSteps tail) s = []) b := by
  unfold fAddNew
  rw [wpG_bind, wpG_room, wpG_bind]
  refine wpG_mono (addTo b.next a c) (fun _ b' ⟨t, hs, hn, hm, hv, hk, hi⟩ => ?_) _
    (step_addTo E I w b.next a c hw ha hc)
  rw [wpG_pure]
  exact ⟨t, hs, rfl, hn, hm, hv, hk, hi⟩

theorem step_fSubNew (a c : Nat) {b : Build} {s : VSt} {va vc : Ext}
    (hw : 24 ≤ b.next ∧ (w + 24 ≤ b.next ∨ b.next + 24 ≤ w))
    (ha : s.elts a = some va) (hc : s.elts c = some vc) :
    wpG (fSubNew a c) (fun d b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ d = b.next ∧
        b'.next = b.next + 24 ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        s'.elts d = some (CommRingOps.sub va vc) ∧ KeptOut b.next (b.next + 24) s s' ∧
        inputs E I w (primitiveSteps tail) s = []) b := by
  unfold fSubNew
  rw [wpG_bind, wpG_room, wpG_bind]
  refine wpG_mono (subTo b.next a c) (fun _ b' ⟨t, hs, hn, hm, hv, hk, hi⟩ => ?_) _
    (step_subTo E I w b.next a c hw ha hc)
  rw [wpG_pure]
  exact ⟨t, hs, rfl, hn, hm, hv, hk, hi⟩

theorem step_constant (v : Nat) {b : Build} {s : VSt}
    (hw : 24 ≤ b.next ∧ (w + 24 ≤ b.next ∨ b.next + 24 ≤ w)) :
    wpG (constant v) (fun d b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ d = b.next ∧
        b'.next = b.next + 24 ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        s'.elts d = some (natToRing v) ∧ KeptOut b.next (b.next + 24) s s' ∧
        inputs E I w (primitiveSteps tail) s = []) b := by
  unfold constant
  rw [wpG_bind, wpG_room, wpG_bind, wpG_put, wpG_pure]
  refine ⟨[.number b.next v], Array.toList_push, rfl, rfl, rfl, ?_, keptOut_put_need s _ b.next _,
    inputs_flat_single E I w _ s (away_flat_number hw)⟩
  change (Step.val1 E I (.number b.next v) s).elts b.next = some (natToRing v)
  simp only [Step.val1, VSt.put_self]

theorem step_comb3New (b128 b256 x0 x1 x2 : Nat) {b : Build} {s : VSt} {β v0 v1 v2 : Ext}
    (hw : 24 ≤ b.next ∧ (w + 24 ≤ b.next ∨ b.next + 24 ≤ w))
    (h128 : s.elts b128 = some (ringPow β 128)) (h256 : s.elts b256 = some (ringPow β 256))
    (hx0 : s.elts x0 = some v0) (hx1 : s.elts x1 = some v1) (hx2 : s.elts x2 = some v2)
    (d128 : b128 + 24 ≤ b.next ∨ b.next + 24 ≤ b128)
    (d256 : b256 + 24 ≤ b.next ∨ b.next + 24 ≤ b256)
    (dx1 : x1 + 24 ≤ b.next ∨ b.next + 24 ≤ x1)
    (dx2 : x2 + 24 ≤ b.next ∨ b.next + 24 ≤ x2) :
    wpG (comb3New b128 b256 x0 x1 x2) (fun d b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ d = b.next ∧
        b'.next = b.next + 24 ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        s'.elts d = some (add (add v0 (CommRingOps.mul (ringPow β 128) v1)) (CommRingOps.mul (ringPow β 256) v2)) ∧
        KeptOut b.next (b.next + 24) s s' ∧
        inputs E I w (primitiveSteps tail) s = []) b := by
  unfold comb3New copyTo mulAddTo
  rw [wpG_bind, wpG_room, wpG_bind, wpG_put, wpG_bind, wpG_put, wpG_bind, wpG_put, wpG_pure]
  refine ⟨[.copy b.next x0, .op .mulAdd b.next b128 x1, .op .mulAdd b.next b256 x2],
    by simp [Array.toList_push, List.append_assoc], rfl, rfl, rfl, ?_, ?_, ?_⟩
  · let s₁ := Step.val1 E I (.copy b.next x0) s
    let s₂ := Step.val1 E I (.op .mulAdd b.next b128 x1) s₁
    let s₃ := Step.val1 E I (.op .mulAdd b.next b256 x2) s₂
    have hs₁ : s₁.elts b.next = some v0 := by simp [s₁, Step.val1, VSt.put_self, VSt.val_of _ hx0]
    have hk₁ : KeptOut b.next (b.next + 24) s s₁ := keptOut_put_need s _ b.next _
    have hs₂ : s₂.elts b.next = some (add v0 (CommRingOps.mul (ringPow β 128) v1)) := by
      have h1 := (hk₁.1 _ d128).trans h128
      have h2 := (hk₁.1 _ dx1).trans hx1
      simp [s₂, Step.val1, FOp.val, VSt.put_self, VSt.val_of _ hs₁, VSt.val_of _ h1, VSt.val_of _ h2]
    have hk₂ : KeptOut b.next (b.next + 24) s s₂ := keptOut_trans hk₁ (keptOut_put_need s₁ _ b.next _)
    have hs₃ : s₃.elts b.next = some (add (add v0 (CommRingOps.mul (ringPow β 128) v1)) (CommRingOps.mul (ringPow β 256) v2)) := by
      have h1 := (hk₂.1 _ d256).trans h256
      have h2 := (hk₂.1 _ dx2).trans hx2
      simp [s₃, Step.val1, FOp.val, VSt.put_self, VSt.val_of _ hs₂, VSt.val_of _ h1, VSt.val_of _ h2]
    exact hs₃
  · exact keptOut_trans (keptOut_put_need s _ b.next _)
      (keptOut_trans (keptOut_put_need _ _ b.next _) (keptOut_put_need _ _ b.next _))
  · change inputs E I w [.copy b.next x0, .op .mulAdd b.next b128 x1, .op .mulAdd b.next b256 x2] s = []
    simp only [inputs, away_flat_copy hw, away_flat_op hw, ↓reduceIte]

theorem step_eqTableNew (x count : Nat) {b : Build} {s : VSt} {xs : List Ext}
    (hw : 24 ≤ b.next ∧ (w + 24 ≤ b.next ∨ b.next + 24 * 2 ^ count ≤ w))
    (hlen : xs.length = count)
    (hx : ∀ j, ∀ hj : j < count, s.elts (x + 24 * j) = some (xs[j]'(by omega))) :
    wpG (eqTableNew x count) (fun t b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ t = b.next ∧
        b'.next = b.next + 24 * 2 ^ count ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        (∀ j, j < 2 ^ count → s'.elts (t + 24 * j) = some (eqTab xs j)) ∧
        KeptOut b.next (b.next + 24 * 2 ^ count) s s' ∧
        inputs E I w (primitiveSteps tail) s = []) b := by
  unfold eqTableNew
  rw [wpG_bind, wpG_room, wpG_bind, wpG_put, wpG_pure]
  have hmap : (List.range count).map (fun j => s.val (x + 24 * j)) = xs := by
    apply List.ext_getElem (by simp [hlen])
    intro j _ hj
    simp only [List.getElem_map, List.getElem_range]
    exact VSt.val_of s (hx j (by omega))
  refine ⟨[.eqTable b.next x count], Array.toList_push, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro j hj
    change (Step.val1 E I (.eqTable b.next x count) s).elts (b.next + 24 * j) = some (eqTab xs j)
    simp only [Step.val1, hmap]
    exact putMany_at _ b.next (2 ^ count) (eqTab xs) j hj
  · exact keptOut_putMany _ b.next (2 ^ count) _
  · exact inputs_flat_single E I w _ s (away_flat_eqTable hw)

theorem step_dotNew (a c count : Nat) {b : Build} {s : VSt} {av cv : Nat → Ext}
    (hw : 24 ≤ b.next ∧ (w + 24 ≤ b.next ∨ b.next + 24 ≤ w))
    (ha : ∀ j, j < count → s.elts (a + 24 * j) = some (av j))
    (hc : ∀ j, j < count → s.elts (c + 24 * j) = some (cv j)) :
    wpG (dotNew a c count) (fun d b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ d = b.next ∧
        b'.next = b.next + 24 ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        s'.elts d = some (sumTo (fun j => CommRingOps.mul (av j) (cv j)) count) ∧
        KeptOut b.next (b.next + 24) s s' ∧
        inputs E I w (primitiveSteps tail) s = []) b := by
  unfold dotNew
  rw [wpG_bind, wpG_room, wpG_bind, wpG_put, wpG_pure]
  refine ⟨[.dot b.next a c count], Array.toList_push, rfl, rfl, rfl, ?_, keptOut_put_need s _ b.next _,
    inputs_flat_single E I w _ s (away_flat_dot hw)⟩
  change (Step.val1 E I (.dot b.next a c count) s).elts b.next = some _
  simp only [Step.val1, VSt.put_self]
  congr 1
  exact sumTo_congr count fun j hj => by rw [VSt.val_of _ (ha j hj), VSt.val_of _ (hc j hj)]

theorem step_eqOf (oneA a c count : Nat) {b : Build} {s : VSt} {as cs : List Ext}
    (hw : 24 ≤ b.next ∧ (w + 24 ≤ b.next ∨ b.next + 72 ≤ w))
    (hone : s.elts oneA = some one)
    (h1sep : oneA + 24 ≤ b.next ∨ b.next + 72 ≤ oneA)
    (hla : as.length = count) (hlc : cs.length = count)
    (ha : ∀ j, ∀ hj : j < count, s.elts (a + 24 * j) = some (as[j]'(by omega)))
    (hc : ∀ j, ∀ hj : j < count, s.elts (c + 24 * j) = some (cs[j]'(by omega)))
    (hsa : ∀ j, j < count → a + 24 * j + 24 ≤ b.next ∨ b.next + 72 ≤ a + 24 * j)
    (hsc : ∀ j, j < count → c + 24 * j + 24 ≤ b.next ∨ b.next + 72 ≤ c + 24 * j) :
    wpG (eqOf oneA a c count) (fun d b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ d = b.next ∧
        b'.next = b.next + 72 ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        s'.elts d = some (eqPoints as cs) ∧
        KeptOut b.next (b.next + 72) s s' ∧
        inputs E I w (primitiveSteps tail) s = []) b := by
  let N := b.next
  unfold eqOf
  rw [wpG_bind, wpG_room, wpG_bind]
  refine wpG_mono (copyTo N oneA) (fun _ b₁ ⟨t₀, hs₀, hn₀, hm₀, hd₀, hk₀, hi₀⟩ => ?_) _
    (step_copyTo E I w N oneA (by omega) hone)
  rw [wpG_bind, wpG_room, wpG_bind, wpG_room, wpG_bind]
  dsimp only
  have hb₁ : b₁.next = N + 24 := hn₀
  rw [hb₁]
  let Inv : Nat → Unit → Build → Prop := fun i _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = N + 72 ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      sx.elts N = some (eqPoints (as.take i) (cs.take i)) ∧
      KeptOut N (N + 72) s sx ∧
      inputs E I w (primitiveSteps tail) s = []
  refine wpG_forIn_range 0 count () _ Inv _ (fun i hi _ bx ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩ => ?_)
    (fun _ bx ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩ => by
      rw [wpG_pure]
      have hi' : count - 0 = count := Nat.sub_zero count
      rw [hi', ← hla, List.take_length, hla, ← hlc, List.take_length] at hdx
      exact ⟨tx, hsx, rfl, hnx, hmx, hdx, hkx, hix⟩)
    _ ⟨t₀, hs₀, rfl, hm₀, by simpa [eqPoints] using hd₀,
      keptOut_mono (Nat.le_refl N) (by omega) hk₀, hi₀⟩
  -- Loop body at index i
  have hi' : i < count := by omega
  simp only [Nat.zero_add]
  let sx := afterSteps E I s (primitiveSteps tx)
  have hax : sx.elts (a + 24 * i) = some (as[i]'(by omega)) := (hkx.1 _ (hsa i hi')).trans (ha i hi')
  have hcx : sx.elts (c + 24 * i) = some (cs[i]'(by omega)) := (hkx.1 _ (hsc i hi')).trans (hc i hi')
  have hox : sx.elts oneA = some one := (hkx.1 _ h1sep).trans hone
  -- 6 steps: mul t, add t, CommRingOps.sub u one a, CommRingOps.sub u u c, add t t u, mul d d t
  rw [wpG_bind]
  refine wpG_mono (mulTo (N + 24) (a + 24 * i) (c + 24 * i))
    (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
    (step_mulTo E I w (N + 24) (a + 24 * i) (c + 24 * i) (by omega) hax hcx)
  let s1 := afterSteps E I sx (primitiveSteps t1)
  rw [wpG_bind]
  refine wpG_mono (addTo (N + 24) (N + 24) (N + 24))
    (fun _ b2 ⟨t2, hs2, hn2, hm2, hv2, hk2, hi2⟩ => ?_) b1
    (step_addTo E I w (N + 24) (N + 24) (N + 24) (by omega) hv1 hv1)
  let s2 := afterSteps E I s1 (primitiveSteps t2)
  have hk12 : KeptOut (N + 24) (N + 48) sx s2 := keptOut_trans hk1 hk2
  rw [wpG_bind]
  refine wpG_mono (subTo (N + 48) oneA (a + 24 * i))
    (fun _ b3 ⟨t3, hs3, hn3, hm3, hv3, hk3, hi3⟩ => ?_) b2
    (step_subTo E I w (N + 48) oneA (a + 24 * i) (by omega)
      ((hk12.1 _ (by omega)).trans hox) ((hk12.1 _ (by have := hsa i hi'; omega)).trans hax))
  let s3 := afterSteps E I s2 (primitiveSteps t3)
  rw [wpG_bind]
  refine wpG_mono (subTo (N + 48) (N + 48) (c + 24 * i))
    (fun _ b4 ⟨t4, hs4, hn4, hm4, hv4, hk4, hi4⟩ => ?_) b3
    (step_subTo E I w (N + 48) (N + 48) (c + 24 * i) (by omega) hv3
      ((keptOut_trans (keptOut_mono (lo₂ := N + 24) (hi₂ := N + 72) (Nat.le_refl _) (by omega) hk12)
        (keptOut_mono (lo₂ := N + 24) (hi₂ := N + 72) (by omega) (Nat.le_refl _) hk3)).1 _ (by have := hsc i hi'; omega) |>.trans hcx))
  let s4 := afterSteps E I s3 (primitiveSteps t4)
  have hk34 : KeptOut (N + 48) (N + 72) s2 s4 := keptOut_trans hk3 hk4
  rw [wpG_bind]
  refine wpG_mono (addTo (N + 24) (N + 24) (N + 48))
    (fun _ b5 ⟨t5, hs5, hn5, hm5, hv5, hk5, hi5⟩ => ?_) b4
    (step_addTo E I w (N + 24) (N + 24) (N + 48) (by omega)
      ((hk34.1 _ (by omega)).trans hv2) hv4)
  let s5 := afterSteps E I s4 (primitiveSteps t5)
  have hk_all : KeptOut (N + 24) (N + 72) sx s5 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk12)
      (keptOut_trans (keptOut_mono (by omega) (Nat.le_refl _) hk34)
        (keptOut_mono (Nat.le_refl _) (by omega) hk5))
  rw [wpG_bind]
  refine wpG_mono (mulTo N N (N + 24))
    (fun _ b6 ⟨t6, hs6, hn6, hm6, hv6, hk6, hi6⟩ => ?_) b5
    (step_mulTo E I w N N (N + 24) (by omega) ((hk_all.1 _ (by omega)).trans hdx) hv5)
  rw [wpG_pure]
  refine ⟨tx ++ (t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hs6, hs5, hs4, hs3, hs2, hs1, hsx, List.append_assoc]
  · rw [hn6, hn5, hn4, hn3, hn2, hn1, hnx]
  · rw [hm6, hm5, hm4, hm3, hm2, hm1, hmx]
  · have heval : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6))) =
        afterSteps E I s5 (primitiveSteps t6) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [heval, hv6]
    have hta : as.take (i + 1) = as.take i ++ [as[i]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
    have htc : cs.take (i + 1) = cs.take i ++ [cs[i]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
    rw [hta, htc, eqPoints_snoc _ _ _ _ (by simp [List.length_take_of_le (by omega : i ≤ as.length),
      List.length_take_of_le (by omega : i ≤ cs.length)]), eqBit_eq]
  · have heval : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6))) =
        afterSteps E I s5 (primitiveSteps t6) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [heval]
    exact keptOut_trans hkx (keptOut_trans (keptOut_mono (by omega) (Nat.le_refl _) hk_all)
      (keptOut_mono (Nat.le_refl _) (by omega) hk6))
  · simp only [primitiveSteps_append, inputs_append', afterSteps_append]
    rw [hix, hi1, hi2, hi3, hi4, hi5, hi6]
    rfl

theorem step_eqPowersExt (oneA zA xb count : Nat) {b : Build} {s : VSt} {z : Ext} {xs : List Ext}
    (hw : 24 ≤ b.next ∧ (w + 24 ≤ b.next ∨ b.next + 96 ≤ w))
    (hone : s.elts oneA = some one) (hz : s.elts zA = some z)
    (h1sep : oneA + 24 ≤ b.next ∨ b.next + 96 ≤ oneA)
    (hzsep : zA + 24 ≤ b.next ∨ b.next + 96 ≤ zA)
    (hlen : xs.length = count)
    (hxb : ∀ i, ∀ hi : i < count,
      s.elts (xb + 48 * i) = some (CommRingOps.sub one (xs[i]'(by omega))) ∧
      s.elts (xb + 48 * i + 24) = some (CommRingOps.sub (xs[i]'(by omega)) (CommRingOps.sub one (xs[i]'(by omega)))))
    (hxbsep : ∀ i, i < count → xb + 48 * i + 48 ≤ b.next ∨ b.next + 96 ≤ xb + 48 * i) :
    wpG (eqPowersExt oneA zA xb count) (fun d b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ d = b.next ∧
        b'.next = b.next + 96 ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        s'.elts d = some (Opening.eqPow z xs) ∧
        KeptOut b.next (b.next + 96) s s' ∧
        inputs E I w (primitiveSteps tail) s = []) b := by
  let N := b.next
  unfold eqPowersExt
  rw [wpG_bind, wpG_room, wpG_bind]
  refine wpG_mono (copyTo N oneA) (fun _ b₁ ⟨t₀, hs₀, hn₀, hm₀, hd₀, hk₀, hi₀⟩ => ?_) _
    (step_copyTo E I w N oneA (by omega) hone)
  rw [wpG_bind, wpG_room, wpG_bind, wpG_room, wpG_bind, wpG_room, wpG_bind]
  dsimp only
  have hb₁ : b₁.next = N + 24 := hn₀
  rw [hb₁]
  refine wpG_mono (copyTo (N + 24) zA) (fun _ b₂ ⟨t0b, hs0b, hn0b, hm0b, hz0, hk0b, hi0b⟩ => ?_) _
    (step_copyTo E I w (N + 24) zA (by omega) ((hk₀.1 _ (by omega)).trans hz))
  rw [wpG_bind]
  let Inv : Nat → Unit → Build → Prop := fun i _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = N + 96 ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      sx.elts N = some (Opening.eqPow z (xs.take i)) ∧
      sx.elts (N + 24) = some (ringPow z (2 ^ i)) ∧
      KeptOut N (N + 96) s sx ∧
      inputs E I w (primitiveSteps tail) s = []
  have hinit : Inv 0 () b₂ := by
    refine ⟨t₀ ++ t0b, by rw [hs0b, hs₀, List.append_assoc], by dsimp only at hn0b; rw [hn0b], hm0b.trans hm₀, ?_, ?_, ?_, ?_⟩
    · rw [primitiveSteps_append, afterSteps_append]
      exact (hk0b.1 _ (by omega)).trans (by simpa [Opening.eqPow] using hd₀)
    · rw [primitiveSteps_append, afterSteps_append, hz0]
      simp [ringPow, mul_one]
    · rw [primitiveSteps_append, afterSteps_append]
      exact keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk₀)
        (keptOut_mono (by omega) (by omega) hk0b)
    · rw [primitiveSteps_append, inputs_append', hi₀, hi0b]; rfl
  refine wpG_forIn_range 0 count () _ Inv _ (fun i hi _ bx ⟨tx, hsx, hnx, hmx, hdx, hzx, hkx, hix⟩ => ?_)
    (fun _ bx ⟨tx, hsx, hnx, hmx, hdx, _, hkx, hix⟩ => by
      rw [wpG_pure]
      have hi' : count - 0 = count := Nat.sub_zero count
      rw [hi', ← hlen, List.take_length] at hdx
      exact ⟨tx, hsx, rfl, hnx, hmx, hdx, hkx, hix⟩)
    b₂ hinit
  have hi' : i < count := by omega
  simp only [Nat.zero_add]
  let sx := afterSteps E I s (primitiveSteps tx)
  have hp_i : sx.elts (xb + 48 * i) = some (CommRingOps.sub one (xs[i]'(by omega))) :=
    (hkx.1 _ (by have := hxbsep i hi'; omega)).trans (hxb i hi').1
  have hq_i : sx.elts (xb + 48 * i + 24) = some (CommRingOps.sub (xs[i]'(by omega)) (CommRingOps.sub one (xs[i]'(by omega)))) :=
    (hkx.1 _ (by have := hxbsep i hi'; omega)).trans (hxb i hi').2
  rw [wpG_bind]
  refine wpG_mono (mulTo (N + 48) (N + 24) (xb + 48 * i + 24))
    (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
    (step_mulTo E I w (N + 48) (N + 24) (xb + 48 * i + 24) (by omega) hzx hq_i)
  let s1 := afterSteps E I sx (primitiveSteps t1)
  rw [wpG_bind]
  refine wpG_mono (addTo (N + 48) (N + 48) (xb + 48 * i))
    (fun _ b2' ⟨t2, hs2, hn2, hm2, hv2, hk2, hi2⟩ => ?_) b1
    (step_addTo E I w (N + 48) (N + 48) (xb + 48 * i) (by omega) hv1
      ((hk1.1 _ (by have := hxbsep i hi'; omega)).trans hp_i))
  let s2 := afterSteps E I s1 (primitiveSteps t2)
  have hk12 : KeptOut (N + 48) (N + 72) sx s2 := keptOut_trans hk1 hk2
  rw [wpG_bind]
  refine wpG_mono (mulTo N N (N + 48))
    (fun _ b3 ⟨t3, hs3, hn3, hm3, hv3, hk3, hi3⟩ => ?_) b2'
    (step_mulTo E I w N N (N + 48) (by omega) ((hk12.1 _ (by omega)).trans hdx) hv2)
  let s3 := afterSteps E I s2 (primitiveSteps t3)
  rw [wpG_bind]
  refine wpG_mono (copyTo (N + 72) (N + 24))
    (fun _ b4 ⟨t4, hs4, hn4, hm4, hv4, hk4, hi4⟩ => ?_) b3
    (step_copyTo E I w (N + 72) (N + 24) (by omega)
      ((hk3.1 _ (by omega)).trans ((hk12.1 _ (by omega)).trans hzx)))
  let s4 := afterSteps E I s3 (primitiveSteps t4)
  rw [wpG_bind]
  refine wpG_mono (mulTo (N + 24) (N + 24) (N + 72))
    (fun _ b5 ⟨t5, hs5, hn5, hm5, hv5, hk5, hi5⟩ => ?_) b4
    (step_mulTo E I w (N + 24) (N + 24) (N + 72) (by omega)
      ((hk4.1 _ (by omega)).trans ((hk3.1 _ (by omega)).trans ((hk12.1 _ (by omega)).trans hzx))) hv4)
  rw [wpG_pure]
  refine ⟨tx ++ (t1 ++ t2 ++ t3 ++ t4 ++ t5), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hs5, hs4, hs3, hs2, hs1, hsx, List.append_assoc]
  · rw [hn5, hn4, hn3, hn2, hn1, hnx]
  · rw [hm5, hm4, hm3, hm2, hm1, hmx]
  · have heval : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t3 ++ t4 ++ t5))) =
        afterSteps E I s4 (primitiveSteps t5) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [heval, (hk5.1 _ (by omega)).trans ((hk4.1 _ (by omega)).trans hv3)]
    have htake : xs.take (i + 1) = xs.take i ++ [xs[i]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
    rw [htake, eqPow_append, List.length_take_of_le (by omega)]
    apply congrArg some
    apply congrArg (CommRingOps.mul _)
    simp only [Opening.eqPow]
    field_alg
  · have heval : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t3 ++ t4 ++ t5))) =
        afterSteps E I s4 (primitiveSteps t5) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [heval, hv5]
    apply congrArg some
    rw [Nat.pow_succ, show 2 ^ i * 2 = 2 ^ i + 2 ^ i by omega, ringPow_add']
  · have heval : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t3 ++ t4 ++ t5))) =
        afterSteps E I s4 (primitiveSteps t5) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [heval]
    exact keptOut_trans hkx (keptOut_trans (keptOut_mono (by omega) (by omega) hk12)
      (keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk3)
        (keptOut_trans (keptOut_mono (by omega) (Nat.le_refl _) hk4)
          (keptOut_mono (by omega) (by omega) hk5))))
  · simp only [primitiveSteps_append, inputs_append', afterSteps_append]
    rw [hix, hi1, hi2, hi3, hi4, hi5]
    rfl

theorem step_shiftTableG (oneA naughtA count : Nat) (a : Nat → Option Nat) (c : Nat → Nat)
    {b : Build} {s : VSt} {as cs : List Ext}
    (hw : 24 ≤ b.next ∧ (w + 24 ≤ b.next ∨ b.next + 24 * (3 * count + 1) ≤ w))
    (hone : s.elts oneA = some one) (hnaught : s.elts naughtA = some zero)
    (h1sep : oneA + 24 ≤ b.next ∨ b.next + 24 * (3 * count + 1) ≤ oneA)
    (h0sep : naughtA + 24 ≤ b.next ∨ b.next + 24 * (3 * count + 1) ≤ naughtA)
    (hla : as.length = count) (hlc : cs.length = count)
    (ha : ∀ i, ∀ hi : i < count, match a i with
      | some addr => s.elts addr = some (as[i]'(by omega)) ∧
          (addr + 24 ≤ b.next ∨ b.next + 24 * (3 * count + 1) ≤ addr)
      | none => as[i]'(by omega) = zero)
    (hc : ∀ i, ∀ hi : i < count, s.elts (c i) = some (cs[i]'(by omega)) ∧
      (c i + 24 ≤ b.next ∨ b.next + 24 * (3 * count + 1) ≤ c i)) :
    wpG (shiftTableG oneA naughtA count a c) (fun t b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ t = b.next ∧
        b'.next = b.next + 24 * (3 * count + 1) ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        (∀ i, i < count →
          s'.elts (t + 72 * i) = some (shiftS as cs i) ∧
          s'.elts (t + 72 * i + 24) = some (shiftU as cs i) ∧
          s'.elts (t + 72 * i + 48) = some (shiftD as cs i)) ∧
        KeptOut b.next (b.next + 24 * (3 * count + 1)) s s' ∧
        inputs E I w (primitiveSteps tail) s = []) b := by
  let N := b.next
  let ab := N + 24 * (3 * count)
  unfold shiftTableG
  rw [wpG_bind, wpG_room, wpG_bind, wpG_room, wpG_bind]
  dsimp only
  let Inv : Nat → Unit → Build → Prop := fun i _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = N + 24 * (3 * count + 1) ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      (∀ j, j < i →
        sx.elts (N + 72 * j) = some (shiftS as cs j) ∧
        sx.elts (N + 72 * j + 24) = some (shiftU as cs j) ∧
        sx.elts (N + 72 * j + 48) = some (shiftD as cs j)) ∧
      KeptOut N (N + 24 * (3 * count + 1)) s sx ∧
      inputs E I w (primitiveSteps tail) s = []
  refine wpG_forIn_range 0 count () _ Inv _ (fun i hi _ bx ⟨tx, hsx, hnx, hmx, hjx, hkx, hix⟩ => ?_)
    (fun _ bx ⟨tx, hsx, hnx, hmx, hjx, hkx, hix⟩ => by
      rw [wpG_pure]
      exact ⟨tx, hsx, rfl, hnx, hmx, fun j hj => hjx j (by omega), hkx, hix⟩)
    _ ⟨[], (List.append_nil _).symm, by dsimp only; omega, rfl, fun _ hj => (Nat.not_lt_zero _ hj).elim,
      keptOut_refl _ _ _, rfl⟩
  have hi' : i < count := by omega
  simp only [Nat.zero_add]
  let sx := afterSteps E I s (primitiveSteps tx)
  have hox : sx.elts oneA = some one := (hkx.1 _ h1sep).trans hone
  have hzx : sx.elts naughtA = some zero := (hkx.1 _ h0sep).trans hnaught
  have hci_sep : c i + 24 ≤ N ∨ N + 24 * (3 * count + 1) ≤ c i := (hc i hi').2
  have hcx : sx.elts (c i) = some (cs[i]'(by omega)) := (hkx.1 _ hci_sep).trans (hc i hi').1
  have hgeta : as.getD i zero = as[i]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hgetc : cs.getD i zero = cs[i]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hai := ha i hi'
  cases hopt : a i with
  | some addr =>
    rw [hopt] at hai
    have haddr_sep : addr + 24 ≤ N ∨ N + 24 * (3 * count + 1) ≤ addr := hai.2
    have hax : sx.elts addr = some (as[i]'(by omega)) := (hkx.1 _ haddr_sep).trans hai.1
    rw [wpG_bind]
    refine wpG_mono (mulTo ab addr (c i)) (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
      (step_mulTo E I w ab addr (c i) (by unfold ab; omega) hax hcx)
    let s1 := afterSteps E I sx (primitiveSteps t1)
    rw [wpG_bind]
    refine wpG_mono (subTo (N + 72 * i + 24) (c i) ab) (fun _ b2 ⟨t2, hs2, hn2, hm2, hv2, hk2, hi2⟩ => ?_) b1
      (step_subTo E I w (N + 72 * i + 24) (c i) ab (by omega)
        ((hk1.1 _ (by unfold ab; omega)).trans hcx) hv1)
    let s2 := afterSteps E I s1 (primitiveSteps t2)
    rw [wpG_bind]
    refine wpG_mono (subTo (N + 72 * i + 48) addr ab) (fun _ b3 ⟨t3, hs3, hn3, hm3, hv3, hk3, hi3⟩ => ?_) b2
      (step_subTo E I w (N + 72 * i + 48) addr ab (by omega)
        ((hk2.1 _ (by omega)).trans ((hk1.1 _ (by unfold ab; omega)).trans hax))
        ((hk2.1 _ (by unfold ab; omega)).trans hv1))
    let s3 := afterSteps E I s2 (primitiveSteps t3)
    rw [wpG_bind]
    refine wpG_mono (subTo (N + 72 * i) oneA addr) (fun _ b4 ⟨t4, hs4, hn4, hm4, hv4, hk4, hi4⟩ => ?_) b3
      (step_subTo E I w (N + 72 * i) oneA addr (by omega)
        ((hk3.1 _ (by omega)).trans ((hk2.1 _ (by omega)).trans ((hk1.1 _ (by unfold ab; omega)).trans hox)))
        ((hk3.1 _ (by omega)).trans ((hk2.1 _ (by omega)).trans ((hk1.1 _ (by unfold ab; omega)).trans hax))))
    let s4 := afterSteps E I s3 (primitiveSteps t4)
    rw [wpG_bind]
    refine wpG_mono (subTo (N + 72 * i) (N + 72 * i) (N + 72 * i + 24))
      (fun _ b5 ⟨t5, hs5, hn5, hm5, hv5, hk5, hi5⟩ => ?_) b4
      (step_subTo E I w (N + 72 * i) (N + 72 * i) (N + 72 * i + 24) (by omega) hv4
        ((hk4.1 _ (by omega)).trans ((hk3.1 _ (by omega)).trans hv2)))
    let s5 := afterSteps E I s4 (primitiveSteps t5)
    rw [wpG_bind]
    refine wpG_mono (addTo (N + 72 * i) (N + 72 * i) ab)
      (fun _ b6 ⟨t6, hs6, hn6, hm6, hv6, hk6, hi6⟩ => ?_) b5
      (step_addTo E I w (N + 72 * i) (N + 72 * i) ab (by omega) hv5
        ((hk5.1 _ (by unfold ab; omega)).trans ((hk4.1 _ (by unfold ab; omega)).trans
          ((hk3.1 _ (by unfold ab; omega)).trans ((hk2.1 _ (by unfold ab; omega)).trans hv1)))))
    rw [wpG_pure]
    have hstep_kept : KeptOut (N + 72 * i) (N + 24 * (3 * count + 1)) sx (afterSteps E I s5 (primitiveSteps t6)) := by
      have m1 : KeptOut (N + 72 * i) (N + 24 * (3 * count + 1)) sx s1 :=
        keptOut_mono (by unfold ab; omega) (by unfold ab; omega) hk1
      have m2 : KeptOut (N + 72 * i) (N + 24 * (3 * count + 1)) s1 s2 :=
        keptOut_mono (by omega) (by omega) hk2
      have m3 : KeptOut (N + 72 * i) (N + 24 * (3 * count + 1)) s2 s3 :=
        keptOut_mono (by omega) (by omega) hk3
      have m4 : KeptOut (N + 72 * i) (N + 24 * (3 * count + 1)) s3 s4 :=
        keptOut_mono (by omega) (by omega) hk4
      have m5 : KeptOut (N + 72 * i) (N + 24 * (3 * count + 1)) s4 s5 :=
        keptOut_mono (by omega) (by omega) hk5
      have m6 : KeptOut (N + 72 * i) (N + 24 * (3 * count + 1)) s5 (afterSteps E I s5 (primitiveSteps t6)) :=
        keptOut_mono (by omega) (by omega) hk6
      exact keptOut_trans m1 (keptOut_trans m2 (keptOut_trans m3 (keptOut_trans m4 (keptOut_trans m5 m6))))
    refine ⟨tx ++ (t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hs6, hs5, hs4, hs3, hs2, hs1, hsx, List.append_assoc]
    · rw [hn6, hn5, hn4, hn3, hn2, hn1, hnx]
    · rw [hm6, hm5, hm4, hm3, hm2, hm1, hmx]
    · intro j hj
      have heval : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6))) =
          afterSteps E I s5 (primitiveSteps t6) := by
        simp only [primitiveSteps_append, afterSteps_append]; rfl
      rw [heval]
      by_cases hji : j < i
      · exact ⟨(hstep_kept.1 _ (by omega)).trans (hjx j hji).1,
               (hstep_kept.1 _ (by omega)).trans (hjx j hji).2.1,
               (hstep_kept.1 _ (by omega)).trans (hjx j hji).2.2⟩
      · have hjeq : j = i := by omega
        subst hjeq
        refine ⟨?_, ?_, ?_⟩
        · rw [hv6]; unfold shiftS; rw [hgeta, hgetc]; congr 1; exact shiftS_code _ _
        · rw [(hk6.1 _ (by omega)).trans ((hk5.1 _ (by omega)).trans ((hk4.1 _ (by omega)).trans ((hk3.1 _ (by omega)).trans hv2)))]
          unfold shiftU; rw [hgeta, hgetc]; congr 1; exact shiftU_code _ _
        · rw [(hk6.1 _ (by omega)).trans ((hk5.1 _ (by omega)).trans ((hk4.1 _ (by omega)).trans hv3))]
          unfold shiftD; rw [hgeta, hgetc]; congr 1; exact shiftD_code _ _
    · have heval : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6))) =
          afterSteps E I s5 (primitiveSteps t6) := by
        simp only [primitiveSteps_append, afterSteps_append]; rfl
      rw [heval]
      exact keptOut_trans hkx (keptOut_mono (by omega) (Nat.le_refl _) hstep_kept)
    · simp only [primitiveSteps_append, inputs_append', afterSteps_append]
      rw [hix, hi1, hi2, hi3, hi4, hi5, hi6]; rfl
  | none =>
    rw [hopt] at hai
    rw [wpG_bind]
    refine wpG_mono (subTo (N + 72 * i) oneA (c i)) (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
      (step_subTo E I w (N + 72 * i) oneA (c i) (by omega) hox hcx)
    let s1 := afterSteps E I sx (primitiveSteps t1)
    rw [wpG_bind]
    refine wpG_mono (copyTo (N + 72 * i + 24) (c i)) (fun _ b2 ⟨t2, hs2, hn2, hm2, hv2, hk2, hi2⟩ => ?_) b1
      (step_copyTo E I w (N + 72 * i + 24) (c i) (by omega) ((hk1.1 _ (by omega)).trans hcx))
    let s2 := afterSteps E I s1 (primitiveSteps t2)
    rw [wpG_bind]
    refine wpG_mono (copyTo (N + 72 * i + 48) naughtA) (fun _ b3 ⟨t3, hs3, hn3, hm3, hv3, hk3, hi3⟩ => ?_) b2
      (step_copyTo E I w (N + 72 * i + 48) naughtA (by omega)
        ((hk2.1 _ (by omega)).trans ((hk1.1 _ (by omega)).trans hzx)))
    rw [wpG_pure]
    have hstep_kept : KeptOut (N + 72 * i) (N + 72 * i + 72) sx (afterSteps E I s2 (primitiveSteps t3)) :=
      keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk1)
        (keptOut_trans (keptOut_mono (by omega) (by omega) hk2)
          (keptOut_mono (by omega) (Nat.le_refl _) hk3))
    refine ⟨tx ++ (t1 ++ t2 ++ t3), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hs3, hs2, hs1, hsx, List.append_assoc]
    · rw [hn3, hn2, hn1, hnx]
    · rw [hm3, hm2, hm1, hmx]
    · intro j hj
      have heval : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t3))) =
          afterSteps E I s2 (primitiveSteps t3) := by
        simp only [primitiveSteps_append, afterSteps_append]; rfl
      rw [heval]
      by_cases hji : j < i
      · exact ⟨(hstep_kept.1 _ (by omega)).trans (hjx j hji).1,
               (hstep_kept.1 _ (by omega)).trans (hjx j hji).2.1,
               (hstep_kept.1 _ (by omega)).trans (hjx j hji).2.2⟩
      · have hjeq : j = i := by omega
        subst hjeq
        refine ⟨?_, ?_, ?_⟩
        · rw [(hk3.1 _ (by omega)).trans ((hk2.1 _ (by omega)).trans hv1)]
          unfold shiftS eqBit; rw [hgeta, hgetc, hai]; congr 1; field_alg
        · rw [(hk3.1 _ (by omega)).trans hv2]
          unfold shiftU; rw [hgeta, hgetc, hai]; congr 1; field_alg
        · rw [hv3]
          unfold shiftD; rw [hgeta, hgetc, hai]; congr 1; field_alg
    · have heval : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t3))) =
          afterSteps E I s2 (primitiveSteps t3) := by
        simp only [primitiveSteps_append, afterSteps_append]; rfl
      rw [heval]
      exact keptOut_trans hkx (keptOut_mono (by omega) (by omega) hstep_kept)
    · simp only [primitiveSteps_append, inputs_append', afterSteps_append]
      rw [hix, hi1, hi2, hi3]; rfl

theorem step_shiftTo (p : Plan) (oneA naughtA f table amount count : Nat)
    {b : Build} {s : VSt} {as cs : List Ext}
    (hw : 24 ≤ f ∧ (w + 24 ≤ f ∨ f + 48 ≤ w))
    (hone : s.elts oneA = some one) (hnaught : s.elts naughtA = some zero)
    (h0sep : naughtA + 24 ≤ f ∨ f + 48 ≤ naughtA)
    (htab : ∀ i, i < count →
      s.elts (table + 72 * i) = some (shiftS as cs i) ∧
      s.elts (table + 72 * i + 24) = some (shiftU as cs i) ∧
      s.elts (table + 72 * i + 48) = some (shiftD as cs i))
    (htsep : ∀ i, i < count → table + 72 * i + 72 ≤ f ∨ f + 48 ≤ table + 72 * i) :
    wpG (shiftTo p oneA naughtA f table amount count) (fun _ b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        let res := shiftFold (shiftS as cs) (shiftU as cs) (shiftD as cs) amount count (one, zero)
        s'.elts f = some res.1 ∧ s'.elts (f + 24) = some res.2 ∧
        KeptOut f (f + 48) s s' ∧
        inputs E I w (primitiveSteps tail) s = []) b := by
  unfold shiftTo copyTo
  rw [wpG_bind, wpG_put, wpG_bind, wpG_put, wpG_put]
  let s₁ := Step.val1 E I (.copy f oneA) s
  let s₂ := Step.val1 E I (.copy (f + 24) naughtA) s₁
  let s₃ := Step.val1 E I (.shift (fShift p) f table amount count) s₂
  have hk₁ : KeptOut f (f + 48) s s₁ := keptOut_mono (Nat.le_refl _) (by omega) (keptOut_put_need s _ f _)
  have hk₂ : KeptOut f (f + 48) s s₂ := keptOut_trans hk₁
    (keptOut_mono (by omega) (Nat.le_refl _) (keptOut_put_need s₁ _ (f + 24) _))
  have hf1 : s₂.elts f = some one := by
    have hk2' : KeptOut (f + 24) (f + 48) s₁ s₂ := keptOut_put_need s₁ _ (f + 24) _
    rw [hk2'.1 f (by omega)]
    simp [s₁, Step.val1, VSt.put_self, VSt.val_of _ hone]
  have hf2 : s₂.elts (f + 24) = some zero := by
    have hz1 : s₁.elts naughtA = some zero := (hk₁.1 _ h0sep).trans hnaught
    simp [s₂, Step.val1, VSt.put_self, VSt.val_of _ hz1]
  have hcongr :
      shiftFold (fun j => s₂.val (table + 72 * j)) (fun j => s₂.val (table + 72 * j + 24))
        (fun j => s₂.val (table + 72 * j + 48)) amount count (s₂.val f, s₂.val (f + 24)) =
      shiftFold (shiftS as cs) (shiftU as cs) (shiftD as cs) amount count (one, zero) := by
    rw [VSt.val_of _ hf1, VSt.val_of _ hf2]
    refine shiftFold_congr amount (one, zero) count fun i hi => ?_
    have ht := htsep i hi
    exact ⟨VSt.val_of _ ((hk₂.1 _ (by omega)).trans (htab i hi).1),
           VSt.val_of _ ((hk₂.1 _ (by omega)).trans (htab i hi).2.1),
           VSt.val_of _ ((hk₂.1 _ (by omega)).trans (htab i hi).2.2)⟩
  refine ⟨[.copy f oneA, .copy (f + 24) naughtA, .shift (fShift p) f table amount count],
    by simp [Array.toList_push, List.append_assoc], rfl, rfl, ?_, ?_, ?_, ?_⟩
  · change s₃.elts f = some _
    simp only [s₃, Step.val1, hcongr]
    rw [VSt.put_far _ _ (by omega), VSt.put_self]
  · change s₃.elts (f + 24) = some _
    simp only [s₃, Step.val1, hcongr, VSt.put_self]
  · exact keptOut_trans hk₂ (keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) (keptOut_put_need s₂ _ f _))
      (keptOut_mono (by omega) (Nat.le_refl _) (keptOut_put _ (f + 24) _)))
  · change inputs E I w [.copy f oneA, .copy (f + 24) naughtA, .shift (fShift p) f table amount count] s = []
    simp only [inputs, away_flat_copy (by omega : 24 ≤ f ∧ (w + 24 ≤ f ∨ f + 24 ≤ w)),
      away_flat_copy (by omega : 24 ≤ f + 24 ∧ (w + 24 ≤ f + 24 ∨ f + 24 + 24 ≤ w)),
      away_flat_shift hw, ↓reduceIte]

end Helpers

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.step_comb3New
  SolanaLift.LastProof.OpeningRun.Weight.step_eqTableNew
  SolanaLift.LastProof.OpeningRun.Weight.step_dotNew
  SolanaLift.LastProof.OpeningRun.Weight.step_eqOf
  SolanaLift.LastProof.OpeningRun.Weight.step_eqPowersExt
  SolanaLift.LastProof.OpeningRun.Weight.step_shiftTableG
  SolanaLift.LastProof.OpeningRun.Weight.step_shiftTo
