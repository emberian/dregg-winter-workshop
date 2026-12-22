-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551GateModel

/-!
# The gate's storage decoded, and how each write changes it
-/

namespace Dreggference.Evm.Erc8551.Gate
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 PanZk.Zkvm PanZk.Zkvm.InferenceGate
set_option autoImplicit false

variable (ctx : CallContext)

/-- The decoded storage of the running account. Epochs stay below `2^32` and identifiers below `2^64`. -/
def view (w : World) : View where
  epoch := slot ctx w sEpoch
  nonce := slot ctx w sNonce
  reserved := slot ctx w sReserved
  config e := if e < 2 ^ 32 then decodeConfig (slot ctx w (cfgBase + 0 + 4 * e)) (slot ctx w (cfgBase + 1 + 4 * e))
    (slot ctx w (cfgBase + 2 + 4 * e)) (slot ctx w (cfgBase + 3 + 4 * e)) else default
  action id := if id < 2 ^ 64 then decodeAction (slot ctx w (actBase + 0 + 4 * id)) (slot ctx w (actBase + 1 + 4 * id))
    (slot ctx w (actBase + 2 + 4 * id)) else .none

variable {ctx} {w : World}

theorem view_action {id : Nat} (h : id < 2 ^ 64) : (view ctx w).action id = decodeAction (slot ctx w (actBase + 0 + 4 * id))
    (slot ctx w (actBase + 1 + 4 * id)) (slot ctx w (actBase + 2 + 4 * id)) := by simp only [view, h, ite_true]

theorem view_config {e : Nat} (h : e < 2 ^ 32) : (view ctx w).config e = decodeConfig (slot ctx w (cfgBase + 0 + 4 * e))
    (slot ctx w (cfgBase + 1 + 4 * e)) (slot ctx w (cfgBase + 2 + 4 * e)) (slot ctx w (cfgBase + 3 + 4 * e)) := by
  simp only [view, h, ite_true]

theorem slot_write_ne {k j x : Nat} (hk : k < 2 ^ 256) (hj : j < 2 ^ 256) (h : k ≠ j) :
    slot ctx (write ctx w k x) j = slot ctx w j := by
  rw [slot_write, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hj, ite_eq_right h]

theorem slot_write_self {k x : Nat} (hx : x < 2 ^ 256) : slot ctx (write ctx w k x) k = x := by
  rw [slot_write, ite_eq_left rfl, Nat.mod_eq_of_lt hx]

theorem actBase_eq : actBase = 2 ^ 192 := rfl
theorem cfgBase_eq : cfgBase = 2 ^ 128 := rfl
theorem knownBase_eq : knownBase = 2 ^ 224 := rfl

/-- Read through writes: the slot written, or another one. -/
macro "slots" : tactic => `(tactic| (repeat first
  | rw [slot_write_self (by assumption)]
  | rw [slot_write_ne (by simp only [actBase_eq, cfgBase_eq, knownBase_eq, sEpoch, sNonce, sReserved]; omega)
      (by simp only [actBase_eq, cfgBase_eq, knownBase_eq, sEpoch, sNonce, sReserved]; omega)
      (by simp only [actBase_eq, cfgBase_eq, knownBase_eq, sEpoch, sNonce, sReserved]; omega)]))

theorem view_ext {s t : View} (h1 : s.epoch = t.epoch) (h2 : s.nonce = t.nonce) (h3 : s.reserved = t.reserved)
    (h4 : ∀ e, s.config e = t.config e) (h5 : ∀ i, s.action i = t.action i) : s = t := by
  cases s; cases t; simp only at h1 h2 h3 h4 h5
  subst h1; subst h2; subst h3
  rw [funext h4, funext h5]

theorem view_write_reserved {x : Nat} (hx : x < 2 ^ 256) : view ctx (write ctx w sReserved x) = { view ctx w with reserved := x } := by
  refine view_ext ?_ ?_ (slot_write_self hx) (fun e => ?_) fun i => ?_ <;> simp only [view]
  · slots
  · slots
  · split
    · slots
    · rfl
  · split
    · slots
    · rfl

theorem view_write_nonce {x : Nat} (hx : x < 2 ^ 256) : view ctx (write ctx w sNonce x) = { view ctx w with nonce := x } := by
  refine view_ext ?_ (slot_write_self hx) ?_ (fun e => ?_) fun i => ?_ <;> simp only [view]
  · slots
  · slots
  · split
    · slots
    · rfl
  · split
    · slots
    · rfl

theorem view_write_epoch {x : Nat} (hx : x < 2 ^ 256) : view ctx (write ctx w sEpoch x) = { view ctx w with epoch := x } := by
  refine view_ext (slot_write_self hx) ?_ ?_ (fun e => ?_) fun i => ?_ <;> simp only [view]
  · slots
  · slots
  · split
    · slots
    · rfl
  · split
    · slots
    · rfl

theorem view_write_known {a x : Nat} (ha : a < 2 ^ 160) : view ctx (write ctx w (knownBase + a) x) = view ctx w := by
  refine view_ext ?_ ?_ ?_ (fun e => ?_) fun i => ?_ <;> simp only [view]
  · slots
  · slots
  · slots
  · split
    · slots
    · rfl
  · split
    · slots
    · rfl

/-- The packed word of an action. -/
theorem view_write_act1 {id x : Nat} (hid : id < 2 ^ 64) (hx : x < 2 ^ 256) :
    view ctx (write ctx w (actBase + 1 + 4 * id) x) =
      { view ctx w with
        action := InferenceGate.set (view ctx w).action id (decodeAction (slot ctx w (actBase + 0 + 4 * id)) x (slot ctx w (actBase + 2 + 4 * id))) } := by
  refine view_ext ?_ ?_ ?_ (fun e => ?_) fun i => ?_ <;> simp only [view]
  · slots
  · slots
  · slots
  · split
    · slots
    · rfl
  · by_cases h : i = id
    · subst h; simp only [set_self, hid, ite_true]
      rw [slot_write_self hx]; slots
    · rw [set_ne _ _ h]
      split
      · slots
      · rfl

/-- The three words of an action. -/
theorem view_write_act {id a b c : Nat} (hid : id < 2 ^ 64) (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hc : c < 2 ^ 256) :
    view ctx (write ctx (write ctx (write ctx w (actBase + 0 + 4 * id) a) (actBase + 1 + 4 * id) b) (actBase + 2 + 4 * id) c) =
      { view ctx w with action := InferenceGate.set (view ctx w).action id (decodeAction a b c) } := by
  refine view_ext ?_ ?_ ?_ (fun e => ?_) fun i => ?_ <;> simp only [view]
  · slots
  · slots
  · slots
  · split
    · slots
    · rfl
  · by_cases h : i = id
    · subst h; simp only [set_self, hid, ite_true]
      congr 1 <;> slots
    · rw [set_ne _ _ h]
      split
      · slots
      · rfl

/-- The four words of a configuration. -/
theorem view_write_config {e a b c d : Nat} (he : e < 2 ^ 32) (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hc : c < 2 ^ 256) (hd : d < 2 ^ 256) :
    view ctx (write ctx (write ctx (write ctx (write ctx w (cfgBase + 0 + 4 * e) a) (cfgBase + 1 + 4 * e) b) (cfgBase + 2 + 4 * e) c)
      (cfgBase + 3 + 4 * e) d) = { view ctx w with config := InferenceGate.set (view ctx w).config e (decodeConfig a b c d) } := by
  refine view_ext ?_ ?_ ?_ (fun i => ?_) fun i => ?_ <;> simp only [view]
  · slots
  · slots
  · slots
  · by_cases h : i = e
    · subst h; simp only [set_self, he, ite_true]
      congr 1 <;> slots
    · rw [set_ne _ _ h]
      split
      · slots
      · rfl
  · split
    · slots
    · rfl

end Dreggference.Evm.Erc8551.Gate
