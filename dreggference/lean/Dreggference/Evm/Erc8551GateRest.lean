-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551GateSound

/-!
# Queueing, cancelling, and changing the configuration
-/

namespace Dreggference.Evm.Erc8551.Gate
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 PanZk.Zkvm PanZk.Zkvm.InferenceGate
set_option autoImplicit false

variable {ctx : CallContext} {Z : List Nat → World → Prop}

/-! ## Cancelling -/

/-- `cancelWithdrawal`: only the council, only while the action is open and its review is not over. -/
theorem cancel_wp {p : Params} {σ : St} {Q : St → Prop} (inv : Inv (view ctx σ.w))
    (hZ : ∀ w', ctx.caller.toU256.toNat = p.council →
      (∀ bal, Step p ctx.block.timestamp.toNat bal (view ctx σ.w) (view ctx w') 0) → Z [] w') :
    wp ctx Z True (cancelC p) Q σ := by
  have hc := p.council_lt
  simp only [cancelC, reqId, List.cons_append, List.nil_append, Cmd.block]
  req h0; req h1; asg id hid; req h2
  asg b hb
  have A := view_action' h2 hb
  have hb' : b < 2 ^ 256 := by rw [hb]; exact slot_lt _ _ _
  asg s hs; req h3; req h4; req h5; req h6; asg u hu; req h7
  have am := inv.amount_le (id := id)
  rw [A] at am
  simp only [decodeAction] at am
  have am := am (by omega) (by omega) (by omega)
  have hA := slot_lt ctx σ.w (actBase + 0 + 4 * id)
  have hR : (view ctx σ.w).reserved < 2 ^ 256 := slot_lt ctx σ.w sReserved
  refine wp_sstore fun a x ha hx => wp_sstore fun a' x' ha' hx' => ?_
  evs at ha; evs at hx; evs at ha'; evs at hx'
  refine hZ _ (by omega) fun bal => ?_
  have hx'' : x' = (view ctx σ.w).reserved - slot ctx σ.w (actBase + 0 + 4 * id) / 2 ^ 160 := by
    have e1 : slot ctx (write ctx σ.w a x) sReserved = slot ctx σ.w sReserved := by rw [ha]; slots
    have e2 : slot ctx (write ctx σ.w a x) (actBase + 0 + 4 * id) = slot ctx σ.w (actBase + 0 + 4 * id) := by rw [ha]; slots
    rw [e1, e2] at hx'
    have : slot ctx σ.w sReserved = (view ctx σ.w).reserved := rfl
    omega
  have st := Step.cancel (p := p) (now := ctx.block.timestamp.toNat) (bal := bal) (s := view ctx σ.w) id
    (by rw [A]; simp only [decodeAction]; omega) (by rw [A]; simp only [decodeAction]; omega)
    (by rw [A]; simp only [decodeAction]; omega) (by rw [A]; simp only [decodeAction]; omega)
  rw [A] at st
  show Step _ _ _ _ (view ctx (write ctx (write ctx σ.w a x) a' x')) 0
  rw [show a' = sReserved from ha', view_write_reserved (by omega), ha, view_write_act1 h2 (by omega), hx'']
  have e : decodeAction (slot ctx σ.w (actBase + 0 + 4 * id)) x (slot ctx σ.w (actBase + 2 + 4 * id)) =
      { decodeAction (slot ctx σ.w (actBase + 0 + 4 * id)) b (slot ctx σ.w (actBase + 2 + 4 * id)) with status := 4 } := by
    simp only [decodeAction, Action.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  rw [e]
  exact st

/-! ## Configurations -/

/-- `applyConfig`: any caller; the only write is the epoch. -/
theorem apply_wp {p : Params} {σ : St} {Q : St → Prop} (he : (view ctx σ.w).epoch < 2 ^ 32)
    (hZ : ∀ w', (∀ bal, Step p ctx.block.timestamp.toNat bal (view ctx σ.w) (view ctx w') 0) → Z [] w') :
    wp ctx Z True applyC Q σ := by
  have he : slot ctx σ.w sEpoch < 2 ^ 32 := he
  simp only [applyC, Cmd.block]
  req h0; asg e hee; req hs; asg d hd; asg a ha; req h1; req h2
  have hee : e = slot ctx σ.w sEpoch + 1 := by omega
  refine wp_sstore fun k x hk hx => ?_
  evs at hk; evs at hx
  refine hZ _ fun bal => ?_
  have C := view_config (ctx := ctx) (w := σ.w) hs
  have st := Step.apply (p := p) (now := ctx.block.timestamp.toNat) (bal := bal) (s := view ctx σ.w)
    (by show slot ctx σ.w sEpoch + 1 < _; omega)
    (by rw [show (view ctx σ.w).epoch + 1 = e from hee.symm, C]; simp only [decodeConfig]; omega)
    (by rw [show (view ctx σ.w).epoch + 1 = e from hee.symm, C]; simp only [decodeConfig]; omega)
  show Step _ _ _ _ (view ctx (write ctx σ.w k x)) 0
  rw [show k = sEpoch from hk, view_write_epoch (by omega), show x = (view ctx σ.w).epoch + 1 by
    show x = slot ctx σ.w sEpoch + 1; omega]
  exact st

/-- `proposeConfig`: only the council; the only writes are the next epoch's configuration, which
activates `delay` seconds later. -/
theorem propose_wp {p : Params} {σ : St} {Q : St → Prop} (inv : Inv (view ctx σ.w)) (pure : StaticPure ctx σ.w)
    (hZ : ∀ w', ctx.caller.toU256.toNat = p.council →
      (∀ bal, Step p ctx.block.timestamp.toNat bal (view ctx σ.w) (view ctx w') 0) → Z [] w') :
    wp ctx Z True (proposeC p) Q σ := by
  have hc := p.council_lt
  have hd := p.delay_lt
  simp only [proposeC, Cmd.block]
  req h0; req h1; req h2; asg a1 e1; asg a2 e2; asg a3 e3; asg a4 e4
  req r1; req r2; req r3; req r4; req r5; req r6; req r7
  asg a5 e5; req r8; req r9; asg a6 e6
  refine ⟨trivial, fun w' outs hlen hran => ?_⟩
  have hs := pure _ _ _ _ _ hran
  have hvw : view ctx w' = view ctx σ.w := view_congr hs
  obtain ⟨m, rfl⟩ : ∃ m, outs = [m] := List.length_eq_one_iff.mp hlen
  simp only [St.sets]
  req r10; req r11
  have m2 : ∀ x : Nat, x &&& 1 = x % 2 := fun x => Nat.and_one_is_mod x
  have b2 : slot ctx σ.w sEpoch < 2 ^ 32 := inv.epoch_lt
  refine wp_sstore fun k1 x1 hk1 hx1 => wp_sstore fun k2 x2 hk2 hx2 => wp_sstore fun k3 x3 hk3 hx3 => wp_sstore fun k4 x4 hk4 hx4 => ?_
  evs at hk1; evs at hx1; evs at hk2; evs at hx2; evs at hk3; evs at hx3; evs at hk4; evs at hx4
  have l2 : x2 < 2 ^ 256 := by rw [hx2]; have := Bytes.toNat_lt (cdRange ctx 36 32); simpa [cdRange, List.sliceD] using this
  have l3 : x3 < 2 ^ 256 := by rw [hx3]; have := Bytes.toNat_lt (cdRange ctx 68 32); simpa [cdRange, List.sliceD] using this
  rw [m2] at r7
  have hv : view ctx (write ctx (write ctx (write ctx (write ctx w' k1 x1) k2 x2) k3 x3) k4 x4) =
      { view ctx σ.w with config := InferenceGate.set (view ctx σ.w).config a5 (decodeConfig x1 x2 x3 x4) } := by
    rw [hk1, hk2, hk3, hk4, ← hvw]
    exact view_write_config r8 (by omega) l2 l3 (by omega)
  refine hZ _ (by omega) fun bal => ?_
  show Step _ _ _ _ (view ctx (write ctx (write ctx (write ctx (write ctx w' k1 x1) k2 x2) k3 x3) k4 x4)) 0
  rw [hv, show a5 = (view ctx σ.w).epoch + 1 by show a5 = slot ctx σ.w sEpoch + 1; omega]
  refine .propose _ ?_ ⟨?_, ?_⟩ ?_ (by show slot ctx σ.w sEpoch + 1 < _; omega) <;> simp only [decodeConfig] <;> omega

theorem ev_hash' (a : Args) (σ : St) : (Exp.hash 128 a).ev ctx σ = keccakNat ((abi (a.ev ctx σ)).take 128) := rfl

/-! ## Queueing -/

/-- `queueWithdrawal`: only the bridge, only an amount the balance covers beside everything already
owed. The input commitment is the hash of what the chain held at that moment: recipient, amount, free
balance, and whether the recipient is new. The call returns the new identifier. -/
theorem queue_wp {p : Params} {σ : St} {Q : St → Prop} (inv : Inv (view ctx σ.w))
    (hZ : ∀ id w', ctx.caller.toU256.toNat = p.bridge →
      Step p ctx.block.timestamp.toNat (Env.ev ctx σ.w .balance) (view ctx σ.w) (view ctx w') 0 →
      id = (view ctx σ.w).nonce + 1 → ((view ctx w').action id).status = 1 →
      ((view ctx w').action id).input = keccakNat (abi [((view ctx w').action id).recipient, ((view ctx w').action id).amount,
        Env.ev ctx σ.w .balance - (view ctx σ.w).reserved,
        if slot ctx σ.w (knownBase + ((view ctx w').action id).recipient) = 0 then 1 else 0]) →
      ((view ctx w').action id).amount + (view ctx σ.w).reserved ≤ Env.ev ctx σ.w .balance ∧
        (view ctx w').reserved = (view ctx σ.w).reserved + ((view ctx w').action id).amount → Z [id] w') :
    wp ctx Z True (queueC p) Q σ := by
  have hc := p.bridge_lt
  simp only [queueC, Cmd.block]
  have be : slot ctx σ.w sEpoch < 2 ^ 32 := inv.epoch_lt
  have bn : slot ctx σ.w sNonce < 2 ^ 64 := inv.nonce_lt
  have bR := slot_lt ctx σ.w sReserved
  have bB : Env.ev ctx σ.w .balance < 2 ^ 256 := U256.toNat_lt _
  req h0; req h1; req h2; asg rc e1; asg am e2; req r1; req r2; req r3
  asg rs e3; req r4; asg av e4; req r5; asg ep e5; req r6
  have hep : ep < 2 ^ 32 := by omega
  asg gr e6; asg id e7; req r7; req r8; asg dl e8; req r9
  refine wp_set fun nw e9 => wp_set fun inp e10 => ?_
  change rs ≤ Env.ev ctx σ.w .balance at r4
  change av = (_ + Env.ev ctx σ.w .balance - rs) % _ at e4
  have known : ∀ τ : St, τ.v 1 = rc → (Exp.lit knownBase + v 1).ev ctx τ = knownBase + rc := fun τ t => by
    rw [ev_add, ev_lit, ev_v, t]; simp only [knownBase_eq]; omega
  rw [ev_isz, ev_sload, known _ rfl] at e9
  rw [ev_hash'] at e10
  simp only [Args.ofList, Args.ev] at e10
  rw [List.take_of_length_le (by rw [abi_length]; simp)] at e10
  evs at e10
  have hav : av = Env.ev ctx σ.w .balance - slot ctx σ.w sReserved := by omega
  -- the writes after the counters
  have fin : ∀ τ : St, view ctx τ.w = { view ctx σ.w with reserved := rs + am, nonce := id } → τ.v 1 = rc → τ.v 2 = am → τ.v 5 = ep →
      τ.v 7 = id → τ.v 8 = dl → τ.v 10 = inp → wp ctx Z True (Cmd.block [
        .sstore (actSlot (v 7) 0) (v 1 + shl (v 2) 160),
        .sstore (actSlot (v 7) 1) (now + shl (v 8) 64 + shl (v 5) 192 + .lit (2 ^ 224)),
        .sstore (actSlot (v 7) 2) (v 10),
        .log (.ofList [.lit Ev.ActionQueued, v 7, v 5]) (.ofList [v 10, v 8]),
        .ret (.ofList [v 7])]) Q τ := by
    intro τ hv t1 t2 t5 t7 t8 t10
    simp only [Cmd.block]
    have h7 : ∀ (τ' : St) (f : Nat), τ'.v = τ.v → f < 4 → (actSlot (v 7) f).ev ctx τ' = actBase + f + 4 * id := fun τ' f h hf => by
      rw [ev_actSlot _ _ hf (by rw [ev_v, h, t7]; exact r7), ev_v, h, t7]
    refine wp_sstore fun k1 x1 hk1 hx1 => wp_sstore fun k2 x2 hk2 hx2 => wp_sstore fun k3 x3 hk3 hx3 => ?_
    have hk1 := hk1.trans (h7 _ _ rfl (by omega))
    have hk2 := hk2.trans (h7 _ _ rfl (by omega))
    have hk3 := hk3.trans (h7 _ _ rfl (by omega))
    evs at hx1; evs at hx2; evs at hx3
    rw [t1, t2] at hx1
    rw [t8, t5] at hx2
    rw [t10] at hx3
    have hin : inp < 2 ^ 256 := by rw [e10]; exact U256.toNat_lt _
    have hw : view ctx (write ctx (write ctx (write ctx τ.w k1 x1) k2 x2) k3 x3) =
        { view ctx τ.w with action := InferenceGate.set (view ctx τ.w).action id (decodeAction x1 x2 x3) } := by
      rw [hk1, hk2, hk3]; exact view_write_act r7 (by omega) (by omega) (by omega)
    have x2e : x2 = ctx.block.timestamp.toNat + dl * 2 ^ 64 + ep * 2 ^ 192 + 2 ^ 224 := by omega
    have x1e : x1 = rc + am * 2 ^ 160 := by omega
    have hA : decodeAction x1 x2 x3 = ⟨rc, am, ctx.block.timestamp.toNat, dl, 0, ep, 1, 0, inp⟩ := by
      simp only [decodeAction, Action.mk.injEq]
      clear hx1 hx2 hw e7 e8 e9 e10 e4 e6 e1 e2 hk1 hk2 hk3
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    rw [hv, hA] at hw
    show Z [τ.v 7] (write ctx (write ctx (write ctx τ.w k1 x1) k2 x2) k3 x3)
    rw [t7]
    refine hZ id _ (by omega) ?_ (by show id = slot ctx σ.w sNonce + 1; omega) ?_ ?_ ?_
    · rw [hw]
      have st := Step.queue (p := p) (now := ctx.block.timestamp.toNat) (bal := Env.ev ctx σ.w .balance) (s := view ctx σ.w)
        ⟨rc, am, ctx.block.timestamp.toNat, dl, 0, ep, 1, 0, inp⟩ (by show slot ctx σ.w sNonce + 1 < _; omega) (by omega)
        (by show slot ctx σ.w sEpoch ≠ 0; omega) (by show am + slot ctx σ.w sReserved ≤ _; omega) (by
          have C := view_config (ctx := ctx) (w := σ.w) be
          rw [show (view ctx σ.w).epoch = slot ctx σ.w sEpoch from rfl, C]
          simp only [decodeConfig, Action.mk.injEq, true_and, and_true]
          rw [← show ep = slot ctx σ.w sEpoch by omega]
          refine ⟨?_, ?_⟩ <;> omega)
      rw [show (view ctx σ.w).nonce + 1 = id by show slot ctx σ.w sNonce + 1 = id; omega,
        show (view ctx σ.w).reserved = rs by show slot ctx σ.w sReserved = rs; omega] at st
      exact st
    · rw [hw]; simp only [set_self]
    · rw [hw]; simp only [set_self]
      rw [e10, hav, e9]; rfl
    · rw [hw]; simp only [set_self]
      exact ⟨by show am + slot ctx σ.w sReserved ≤ _; omega, by show rs + am = slot ctx σ.w sReserved + am; omega⟩
  refine wp_sstore fun k x hk hx => wp_sstore fun k' x' hk' hx' => ?_
  evs at hk; evs at hx; evs at hk'; evs at hx'
  have v2 : view ctx (write ctx (write ctx σ.w k x) k' x') = { view ctx σ.w with reserved := rs + am, nonce := id } := by
    rw [show k' = sNonce from hk', view_write_nonce (by omega), show k = sReserved from hk, view_write_reserved (by omega)]
    rw [show x = rs + am by omega, show x' = id from hx']
  refine ⟨fun _ => fun _ => ?_, fun _ => ?_⟩
  · refine fin _ ?_ rfl rfl rfl rfl rfl rfl
    show view ctx (write ctx (write ctx (write ctx σ.w k x) k' x') ((Exp.lit knownBase + v 1).ev ctx _) _) = _
    rw [known _ rfl, view_write_known r2]
    exact v2
  · exact fin _ v2 rfl rfl rfl rfl rfl rfl

#assert_std_axioms cancel_wp apply_wp propose_wp queue_wp

end Dreggference.Evm.Erc8551.Gate
