-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551GateView
import Dreggference.Evm.StaticWorld

/-!
# The compiled gate refines its transition system
-/

namespace Dreggference.Evm.Erc8551.Gate
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 PanZk.Zkvm PanZk.Zkvm.InferenceGate
set_option autoImplicit false

variable {ctx : CallContext} {Z : List Nat → World → Prop}

/-! ## Stepping through a statement -/

theorem wp_req {Rv : Prop} {c : Exp} {sel : Nat} {a : Args} {d : Cmd} {Q : St → Prop} {σ : St} (hr : c.ev ctx σ = 0 → Rv)
    (h : c.ev ctx σ ≠ 0 → wp ctx Z Rv d Q σ) : wp ctx Z Rv (.seq (.require c sel a) d) Q σ := ⟨h, hr⟩

theorem wp_set {Rv : Prop} {i : Fin 48} {e : Exp} {d : Cmd} {Q : St → Prop} {σ : St}
    (h : ∀ x, x = e.ev ctx σ → wp ctx Z Rv d Q (σ.set i x)) : wp ctx Z Rv (.seq (.set i e) d) Q σ := h _ rfl

theorem wp_sstore {Rv : Prop} {k x : Exp} {d : Cmd} {Q : St → Prop} {σ : St}
    (h : ∀ a b, a = k.ev ctx σ → b = x.ev ctx σ → wp ctx Z Rv d Q { σ with w := write ctx σ.w a b }) :
    wp ctx Z Rv (.seq (.sstore k x) d) Q σ := fun _ => h _ _ rfl rfl

theorem bit_ne {c : Prop} [Decidable c] : ((if c then 1 else 0 : Nat) ≠ 0) ↔ c := by split <;> simp_all
theorem bit_eq {c : Prop} [Decidable c] : ((if c then 1 else 0 : Nat) = 0) ↔ ¬ c := by split <;> simp_all
theorem bit_or {a b : Prop} [Decidable a] [Decidable b] :
    ((if a then 1 else 0 : Nat) ||| (if b then 1 else 0)) = if a ∨ b then 1 else 0 := by
  by_cases h1 : a <;> by_cases h2 : b <;> simp [h1, h2]
theorem bit_and {a b : Prop} [Decidable a] [Decidable b] :
    ((if a then 1 else 0 : Nat) &&& (if b then 1 else 0)) = if a ∧ b then 1 else 0 := by
  by_cases h1 : a <;> by_cases h2 : b <;> simp [h1, h2]

theorem ev_field (a : Exp) (σ : St) {lo n : Nat} (h1 : lo < 2 ^ 256) (h2 : n ≤ 256) :
    (field a lo n).ev ctx σ = a.ev ctx σ / 2 ^ lo % 2 ^ n := by
  have hp : 2 ^ n ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) h2
  have h0 := Nat.two_pow_pos n
  show a.ev ctx σ >>> (lo % 2 ^ 256) &&& ((2 ^ n - 1) % 2 ^ 256) = _
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem ev_shr (a : Exp) (σ : St) {k : Nat} (h : k < 2 ^ 256) : (shr a k).ev ctx σ = a.ev ctx σ / 2 ^ k := by
  show a.ev ctx σ >>> (k % 2 ^ 256) = _; rw [Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]
theorem ev_shl (a : Exp) (σ : St) {k : Nat} (h : k < 2 ^ 256) : (shl a k).ev ctx σ = a.ev ctx σ * 2 ^ k % 2 ^ 256 := by
  show a.ev ctx σ <<< (k % 2 ^ 256) % 2 ^ 256 = _; rw [Nat.mod_eq_of_lt h, Nat.shiftLeft_eq]

theorem ev_add (a b : Exp) (σ : St) : (a + b).ev ctx σ = (a.ev ctx σ + b.ev ctx σ) % 2 ^ 256 := rfl
theorem ev_sub (a b : Exp) (σ : St) : (a - b).ev ctx σ = (2 ^ 256 + a.ev ctx σ - b.ev ctx σ) % 2 ^ 256 := rfl
theorem ev_lt (a b : Exp) (σ : St) : (lt a b).ev ctx σ = if a.ev ctx σ < b.ev ctx σ then 1 else 0 := rfl
theorem ev_gt (a b : Exp) (σ : St) : (gt a b).ev ctx σ = if b.ev ctx σ < a.ev ctx σ then 1 else 0 := rfl
theorem ev_le (a b : Exp) (σ : St) : (le a b).ev ctx σ = if a.ev ctx σ ≤ b.ev ctx σ then 1 else 0 := by
  show (if (if b.ev ctx σ < a.ev ctx σ then 1 else 0 : Nat) = 0 then 1 else 0) = _
  by_cases h : b.ev ctx σ < a.ev ctx σ
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.not_lt.mp h]
theorem ev_eq (a b : Exp) (σ : St) : (eq a b).ev ctx σ = if a.ev ctx σ = b.ev ctx σ then 1 else 0 := rfl
theorem ev_v (i : Fin 48) (σ : St) : (v i).ev ctx σ = σ.v i := rfl
theorem ev_now (σ : St) : now.ev ctx σ = ctx.block.timestamp.toNat := rfl
theorem ev_ofNat (n : Nat) (σ : St) : Exp.ev ctx σ (no_index (OfNat.ofNat n)) = n % 2 ^ 256 := rfl
theorem ev_lit (n : Nat) (σ : St) : (Exp.lit n).ev ctx σ = n % 2 ^ 256 := rfl
theorem ev_isz (a : Exp) (σ : St) : (Exp.isz a).ev ctx σ = if a.ev ctx σ = 0 then 1 else 0 := rfl
theorem ev_sload (a : Exp) (σ : St) : (Exp.sload a).ev ctx σ = slot ctx σ.w (a.ev ctx σ) := rfl
theorem ev_cd (a : Exp) (σ : St) : (Exp.cd a).ev ctx σ = Bytes.toNat (cdRange ctx (a.ev ctx σ) 32) := rfl
theorem ev_env (e : Env) (σ : St) : (Exp.env e).ev ctx σ = e.ev ctx σ.w := rfl
theorem ev_bor (a b : Exp) (σ : St) : (bor a b).ev ctx σ = a.ev ctx σ ||| b.ev ctx σ := rfl
theorem ev_band (a b : Exp) (σ : St) : (band a b).ev ctx σ = a.ev ctx σ &&& b.ev ctx σ := rfl

theorem ev_actSlot (e : Exp) (σ : St) {f : Nat} (hf : f < 4) (he : e.ev ctx σ < 2 ^ 64) :
    (actSlot e f).ev ctx σ = actBase + f + 4 * e.ev ctx σ := by
  rw [actSlot, ev_add, ev_lit, ev_shl _ _ (by omega)]; simp only [actBase_eq]; omega

theorem ev_cfgSlot (e : Exp) (σ : St) {f : Nat} (hf : f < 4) (he : e.ev ctx σ ≤ 2 ^ 32) :
    (cfgSlot e f).ev ctx σ = cfgBase + f + 4 * e.ev ctx σ := by
  rw [cfgSlot, ev_add, ev_lit, ev_shl _ _ (by omega)]; simp only [cfgBase_eq]; omega

theorem mod_sEpoch : sEpoch % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = sEpoch := rfl
theorem mod_sNonce : sNonce % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = sNonce := rfl
theorem mod_sReserved : sReserved % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = sReserved := rfl

/-- Side conditions of `evs`: bounds on words. -/
macro "bound" : tactic => `(tactic| first | omega | (simp only [ev_v, ev_field, St.set_v, Fin.isValue, Fin.reduceEq, ite_true, ite_false]; omega))

/-- The value of an expression over a state built by `St.set`. -/
macro "evs" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp (disch := bound) only [ev_actSlot, ev_cfgSlot, mod_sEpoch, mod_sNonce, mod_sReserved, Nat.div_one, ev_field, ev_shr, ev_shl, ev_add, ev_sub, ev_lt, ev_gt, ev_le,
  ev_eq, ev_v, ev_now, ev_ofNat, ev_lit, ev_isz, ev_sload, ev_cd, ev_env, ev_bor, ev_band, bit_or, bit_and, bit_ne, bit_eq, St.set_v, St.set_w, Fin.isValue,
  Fin.reduceEq, ite_true, ite_false, Nat.reduceMod, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Env.ev] $[$l]?)

/-- A condition that is not zero, as a proposition. -/
macro "hold" h:ident : tactic => `(tactic| (try evs at $h:ident; first | (replace $h := bit_ne.mp $h) | skip))
/-- Close a goal from a condition that is zero. -/
macro "fails" h:ident : tactic => `(tactic| (try evs at $h:ident; first | omega | (replace $h := bit_eq.mp $h; omega)))
/-- Take a passed `require`. -/
macro "req" h:ident : tactic => `(tactic| (refine wp_req (fun _ => trivial) fun $h => ?_; hold $h))
/-- Take an assignment; `h` says what the word is. -/
macro "asg" x:ident h:ident : tactic => `(tactic| (refine wp_set fun $x $h => ?_; try evs at $h:ident))

theorem view_action' {w : World} {id : Nat} (h : id < 2 ^ 64) {b : Nat} (hb : b = slot ctx w (actBase + 1 + 4 * id)) :
    (view ctx w).action id = decodeAction (slot ctx w (actBase + 0 + 4 * id)) b (slot ctx w (actBase + 2 + 4 * id)) := by
  rw [view_action h, hb]

/-- `triggerFallback`: any caller, no value, after the deadline of a pending action; the only effect
is the step `fallback`. The premise `hrev` says that every revert is one of the two cases the draft
allows (and malformed call data): with `Rv := False` the theorem says the call never reverts. -/
theorem fallback_wp {p : Params} {σ : St} {Q : St → Prop} {Rv : Prop} (inv : Inv (view ctx σ.w))
    (ht : ctx.block.timestamp.toNat < 2 ^ 63)
    (hrev : ∀ id, id = Bytes.toNat (cdRange ctx 4 32) →
      ¬ (ctx.value.toNat = 0 ∧ 36 ≤ (Nat.toU256 ctx.calldata.length).toNat ∧ id < 2 ^ 64 ∧ ((view ctx σ.w).action id).status = 1 ∧
        ((view ctx σ.w).action id).deadline < ctx.block.timestamp.toNat) → Rv)
    (hZ : ∀ id v', id = Bytes.toNat (cdRange ctx 4 32) → ((view ctx σ.w).action id).status = 1 →
      ((view ctx σ.w).action id).deadline < ctx.block.timestamp.toNat →
      v' = { view ctx σ.w with action := InferenceGate.set (view ctx σ.w).action id { (view ctx σ.w).action id with
        status := 3, unlockAt := max (((view ctx σ.w).action id).queuedAt + p.lock) (ctx.block.timestamp.toNat + p.review) } } →
      ∀ w', view ctx w' = v' → Z [] w') :
    wp ctx Z Rv (fallbackC p) Q σ := by
  have hl := p.lock_lt
  have hv := p.review_lt
  have hrev := hrev _ rfl
  have hZ := fun v' => hZ _ v' rfl
  simp only [fallbackC, reqPending, reqId, List.cons_append, List.nil_append, Cmd.block]
  refine wp_req (fun h => hrev fun g => ?_) fun h0 => ?_
  · fails h
  refine wp_req (fun h => hrev fun g => ?_) fun h1 => ?_
  · fails h
  asg id hid
  rw [← hid] at hrev hZ
  refine wp_req (fun h => hrev fun g => ?_) fun h2 => ?_
  · fails h
  hold h2
  asg b hb
  have A := view_action' h2 hb
  have hb' : b < 2 ^ 256 := by rw [hb]; exact slot_lt _ _ _
  rw [A] at hrev hZ
  have P := inv.pending id
  have E := inv.early id
  rw [A] at P E
  simp only [decodeAction] at hrev hZ P E
  asg s hs
  refine wp_req (fun h => hrev fun g => ?_) fun h3 => ?_
  · fails h
  refine wp_req (fun h => hrev fun g => ?_) fun h4 => ?_
  · fails h
  hold h4
  asg d hd
  refine wp_req (fun h => hrev fun g => ?_) fun h5 => ?_
  · fails h
  hold h5
  asg u hu
  asg r hr
  have P := P (by omega)
  have fin : ∀ (τ : St), τ.w = σ.w → τ.v 1 = id → τ.v 2 = b → τ.v 5 = max u r → wp ctx Z Rv
      (.seq (.sstore (actSlot (v 1) 1) (v 2 + .lit (2 * 2 ^ 224) + shl (v 5) 128))
        (.seq (.log (.ofList [.lit Ev.ActionFallback, v 1]) (.ofList [now]))
          (.seq (.log (.ofList [.lit Ev.WithdrawalLocked, v 1]) (.ofList [v 5, 0])) .stop))) Q τ := by
    intro τ t0 t1 t2 t3
    refine wp_sstore fun a x ha hx => ?_
    have h1' : (v 1).ev ctx τ < 2 ^ 64 := by rw [ev_v, t1]; exact h2
    rw [ev_actSlot _ _ (by omega) h1', ev_v, t1] at ha
    evs at hx
    rw [t2, t3] at hx
    have hu' : u < 2 ^ 64 := by omega
    have hr' : r < 2 ^ 64 := by omega
    have mx : max u r < 2 ^ 64 := by omega
    generalize hm : max u r = m at *
    refine hZ _ (by omega) (by omega) rfl _ ?_
    show view ctx (write ctx τ.w a x) = _
    rw [ha, t0, view_write_act1 h2 (by omega)]
    refine congrArg (fun x : Action => ({ view ctx σ.w with action := InferenceGate.set (view ctx σ.w).action id x } : View)) ?_
    simp only [decodeAction, Action.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  refine ⟨fun h => fin _ rfl rfl rfl ?_, fun h => fin _ rfl rfl rfl ?_⟩
  · hold h; evs; omega
  · evs at h; evs; omega

/-- Static calls from the world `w` leave the running account's storage as it was. -/
def StaticPure (ctx : CallContext) (w : World) : Prop :=
  ∀ w' to v input outs, Ran ctx true w w' to v input outs → ∀ k, slot ctx w' k = slot ctx w k

theorem StaticPure.of_code {w : World} (hsg : ctx.block.rules.stateGas = none) (hp : w.state.Protected ctx.recipient) :
    StaticPure ctx w := fun _ _ _ _ _ h k => StaticWorld.staticPure hsg hp h k

theorem view_congr {w w' : World} (h : ∀ k, slot ctx w' k = slot ctx w k) : view ctx w' = view ctx w := by
  unfold view; simp only [h]

/-! ## Paying -/

/-- `payCmds`: the action's packed word and the wei owed are written first, then the recipient is
called with the amount, from the world those writes left. -/
theorem pay_wp {τ : St} {Q : St → Prop} {id b flag : Nat} (hid : id < 2 ^ 64) (t1 : τ.v 1 = id) (t2 : τ.v 2 = b)
    (t12 : τ.v 12 = slot ctx τ.w (actBase + 0 + 4 * id)) (t13 : τ.v 13 = slot ctx τ.w sReserved)
    (hamt : slot ctx τ.w (actBase + 0 + 4 * id) / 2 ^ 160 ≤ slot ctx τ.w sReserved) (hb : b + flag < 2 ^ 256)
    (hZ : ∀ w1 w', view ctx w1 = { view ctx τ.w with
        reserved := slot ctx τ.w sReserved - slot ctx τ.w (actBase + 0 + 4 * id) / 2 ^ 160
        action := InferenceGate.set (view ctx τ.w).action id (decodeAction (slot ctx τ.w (actBase + 0 + 4 * id)) (b + flag) (slot ctx τ.w (actBase + 2 + 4 * id))) } →
      Ran ctx false w1 w' (slot ctx τ.w (actBase + 0 + 4 * id) % 2 ^ 160) (slot ctx τ.w (actBase + 0 + 4 * id) / 2 ^ 160) [] [] → Z [] w') :
    wp ctx Z True (Cmd.block (payCmds flag)) Q τ := by
  have hA := slot_lt ctx τ.w (actBase + 0 + 4 * id)
  have hR := slot_lt ctx τ.w sReserved
  have h1' : (v 1).ev ctx τ < 2 ^ 64 := by rw [ev_v, t1]; exact hid
  simp only [payCmds, Cmd.block]
  refine wp_sstore fun a x ha hx => wp_sstore fun a' x' ha' hx' => ?_
  rw [ev_actSlot _ _ (by omega) h1', ev_v, t1] at ha
  evs at hx
  rw [t2] at hx
  evs at ha'
  evs at hx'
  simp only [t12, t13] at hx'
  refine ⟨trivial, fun w' hr => ?_⟩
  evs at hr
  simp only [t12] at hr
  refine hZ _ w' ?_ hr
  show view ctx (write ctx (write ctx τ.w a x) a' x') = _
  rw [show a' = sReserved from ha', view_write_reserved (by omega), ha, view_write_act1 hid (by omega)]
  rw [show x = b + flag by omega, show x' = slot ctx τ.w sReserved - slot ctx τ.w (actBase + 0 + 4 * id) / 2 ^ 160 by omega]

/-- `releaseUnlocked`: any caller, no value, once the review of an unpaid, uncancelled action is over. -/
theorem release_wp {p : Params} {σ : St} {Q : St → Prop} (inv : Inv (view ctx σ.w))
    (hZ : ∀ id t w1 w', (∀ bal, Step p ctx.block.timestamp.toNat bal (view ctx σ.w) t ((view ctx σ.w).action id).amount) →
      ((view ctx σ.w).action id).unlockAt ≠ 0 ∧ ((view ctx σ.w).action id).unlockAt ≤ ctx.block.timestamp.toNat ∧
        ((view ctx σ.w).action id).released = 0 → (t.action id).released = 1 → view ctx w1 = t →
      Ran ctx false w1 w' ((view ctx σ.w).action id).recipient ((view ctx σ.w).action id).amount [] [] → Z [] w') :
    wp ctx Z True releaseC Q σ := by
  simp only [releaseC, reqId, List.cons_append, List.nil_append, Cmd.block]
  req h0; req h1; asg id hid; req h2
  asg b hb
  have A := view_action' h2 hb
  have hb' : b < 2 ^ 256 := by rw [hb]; exact slot_lt _ _ _
  asg s hs; req h7; asg u hu; req h3; req h4; req h5; req h6; asg x hx; asg r hr
  have am := inv.amount_le (id := id)
  have hZ := hZ id
  rw [A] at am hZ
  simp only [decodeAction] at am hZ
  refine pay_wp (b := b) h2 rfl rfl hx hr (am (by omega) (by omega) (by omega)) (by omega) fun w1 w' hv hr => ?_
  simp only [St.set_w] at hv hr
  refine hZ _ w1 w' (fun bal => ?_) ⟨by omega, by omega, by omega⟩ (by simp only [set_self, decodeAction]; omega) hv hr
  have st := Step.release (p := p) (now := ctx.block.timestamp.toNat) (bal := bal) (s := view ctx σ.w) id
    (by rw [A]; simp only [decodeAction]; omega) (by rw [A]; simp only [decodeAction]; omega)
    (by rw [A]; simp only [decodeAction]; omega) (by rw [A]; simp only [decodeAction]; omega)
    (by rw [A]; simp only [decodeAction]; omega)
  rw [A] at st
  have e : decodeAction (slot ctx σ.w (actBase + 0 + 4 * id)) (b + 2 ^ 232) (slot ctx σ.w (actBase + 2 + 4 * id)) =
      { decodeAction (slot ctx σ.w (actBase + 0 + 4 * id)) b (slot ctx σ.w (actBase + 2 + 4 * id)) with released := 1 } := by
    simp only [decodeAction, Action.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  rw [e]
  exact st

end Dreggference.Evm.Erc8551.Gate
