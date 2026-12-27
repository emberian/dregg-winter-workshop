-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentClosingTiling
import PanZk.Zkvm.TransparentOpeningWeight

/-! # The sparse word claim beside the lane claim

Slot j holds five words at the reserved layout's code indices. At the
opening point r its weight is the sum of Y^i eq(r, index[5*j+i]).
The same slot can occur many times in a folded query. Keep every
coefficient and evaluate the dot product in query order. -/

namespace PanZk.Zkvm.Transparent320

open TransparentRun TransparentVm TransparentVmSpec TransparentVmSumcheck
open TransparentOpeningWeight TransparentClosingTiling TransparentClosingSpec
open Dsig.BinField

set_option autoImplicit false

local instance : Add bin320.E := ChallengeField.instAddE bin320
local instance : Mul bin320.E := ChallengeField.instMulE bin320
local instance (n : Nat) : OfNat bin320.E n := ChallengeField.instOfNatE bin320 n

variable {S : Streams}

/-- Map a VM calculation over a static list, with the point in registers. -/
theorem mapPoint {s : St bin320} (h : Inv S s) {rs : List V} {r : List BinExt320}
    (hr : HoldsL S s rs r) (ks : List Nat) (step : Nat → VM bin320 V) (model : Nat → BinExt320)
    (ok : ∀ k t, Inv S t → HoldsL S t rs r → Spec S t (step k) True (Val S t (model k))) :
    Spec S s (ks.mapM step) True (fun vs t => HoldsL S t vs (ks.map model) ∧ Same s t) := by
  refine mapM_vals (fun t (i j : Nat) => i = j ∧ HoldsL S t rs r)
    (fun _ _ _ _ _ e u => ⟨u.1, HoldsL.mono e u.2⟩) step model ?_ ks ks s h ?_
  · rintro i _ t ht ⟨rfl, hp⟩
    exact ok i t ht hp
  · induction ks with
    | nil => exact .nil
    | cons _ _ ih => exact .cons ⟨rfl, hr⟩ ih

def indices (bank : Array Nat) (j : Nat) : List Nat :=
  (List.range 5).map fun i => bank.getD (5*j+i) 0

def basis : List bin320.E := (List.range 5).map fun i => bin320.limb i 1

def slotStep (bank : Array Nat) (rs : List V) (j : Nat) : VM bin320 V := do
  let ws ← (indices bank j).mapM fun k => do TransparentLinks.prod (← TransparentLinks.eqIndexFactors rs k)
  lin 0 (ws.zip basis)

def slotWeight (bank : Array Nat) (r : List BinExt320) (j : Nat) : BinExt320 :=
  comb (F := bin320) 0 ((indices bank j).map fun k => eqKj (F := bin320) k r 0) basis

theorem slot_spec (bank : Array Nat) (j : Nat) {s : St bin320} (h : Inv S s)
    {rs : List V} {r : List BinExt320} (hr : HoldsL S s rs r) :
    Spec S s (slotStep bank rs j) True (Val S s (slotWeight bank r j)) := by
  unfold slotStep
  refine Spec.bindT (mapPoint h hr (indices bank j) _ (fun k => eqKj (F := bin320) k r 0)
    (fun k _ ht hp => selector_spec ht hp k)) ?_
  rintro ws t e ⟨hw, c, p⟩
  exact (lin_zip_spec e.inv ws _ basis 0 hw).conseq Iff.rfl fun _ _ _ u =>
    ⟨u.1, u.2.1.trans c, u.2.2.trans p⟩

def bankStep (bank : Array Nat) (slots coeffs rs : List V) : VM bin320 V := do
  let ws ← slots.mapM (slotStep bank rs)
  TransparentClosing.dot coeffs ws

def bankWeight (bank : Array Nat) (slots : List Nat) (coeffs r : List BinExt320) : BinExt320 :=
  wsum (F := bin320) coeffs (slots.map (slotWeight bank r))

theorem bank_spec (bank : Array Nat) (slots : List Nat) {s : St bin320} (h : Inv S s)
    {rs cs : List V} {r coeffs : List BinExt320} (hr : HoldsL S s rs r) (hc : HoldsL S s cs coeffs) :
    Spec S s (bankStep bank slots cs rs) True (Val S s (bankWeight bank slots coeffs r)) := by
  unfold bankStep
  refine Spec.bindT (mapPoint h hr slots _ (slotWeight bank r) (fun k _ ht hp => slot_spec bank k ht hp)) ?_
  rintro ws t e ⟨hw, c, p⟩
  exact (dot_spec e.inv (HoldsL.mono e hc) hw).conseq Iff.rfl fun _ _ _ u =>
    ⟨u.1, u.2.1.trans c, u.2.2.trans p⟩

/-- Combine the word claim with the ring-switched evaluation, with the
same challenge at the start (values) and the end (weights). -/
def joinClaim (a eta b : V) : VM bin320 V := do add a (← mul eta b)

theorem joinClaim_spec {s : St bin320} (h : Inv S s) {a eta b : V} {x e y : bin320.E}
    (ha : Holds S s a x) (he : Holds S s eta e) (hb : Holds S s b y) :
    Spec S s (joinClaim a eta b) True (Val S s (x + e * y)) := by
  refine Spec.bindT (mul_spec h he hb) ?_
  rintro v t ext ⟨hv, c, p⟩
  exact (add_spec ext.inv (ha.mono ext) hv).conseq Iff.rfl fun _ _ _ u =>
    ⟨u.1, u.2.1.trans c, u.2.2.trans p⟩

#assert_std_axioms slot_spec bank_spec joinClaim_spec

end PanZk.Zkvm.Transparent320
