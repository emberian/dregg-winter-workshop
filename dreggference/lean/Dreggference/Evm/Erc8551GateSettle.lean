-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551GateSound

/-!
# `settleAction`: only a claim its epoch accepts settles an action
-/

namespace Dreggference.Evm.Erc8551.Gate
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.P3OrdinaryRun PanZk.Zkvm PanZk.Zkvm.InferenceGate
set_option autoImplicit false

variable {ctx : CallContext} {Z : List Nat → World → Prop}

/-! ## Byte ranges -/

theorem cdRange_length (o n : Nat) : (cdRange ctx o n).length = n := by simp [cdRange, List.sliceD]

theorem takeD_get : ∀ (n : Nat) (l : List UInt8) (i : Nat) (h : i < (List.takeD n l 0).length),
    (List.takeD n l 0)[i] = l.getD i 0
  | 0, l, i, h => by simp at h
  | n + 1, [], 0, h => rfl
  | n + 1, x :: l, 0, h => rfl
  | n + 1, [], i + 1, h => (takeD_get n [] i (by simpa using h)).trans rfl
  | n + 1, x :: l, i + 1, h => takeD_get n l i (by simpa using h)

theorem cdRange_get (o n i : Nat) (h : i < n) : (cdRange ctx o n)[i]'(by rw [cdRange_length]; exact h) = ctx.calldata.getD (o + i) 0 := by
  refine (takeD_get n (ctx.calldata.drop o) i _).trans ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem cdRange_split (o m n : Nat) : cdRange ctx o (m + n) = cdRange ctx o m ++ cdRange ctx (o + m) n := by
  apply List.ext_getElem
  · simp [cdRange_length]
  · intro i h1 h2
    rw [cdRange_length] at h1
    rw [cdRange_get _ _ _ h1, List.getElem_append]
    split
    · rename_i h; rw [cdRange_length] at h; rw [cdRange_get _ _ _ h]
    · rename_i h; rw [cdRange_length] at h
      simp only [cdRange_length]
      rw [cdRange_get _ _ _ (by omega), show o + m + (i - m) = o + i by omega]

/-- The top byte of a call-data word is the one-byte range at its offset. -/
theorem cdRange_one (o : Nat) : cdRange ctx o 1 = [UInt8.ofNat (Bytes.toNat (cdRange ctx o 32) / 2 ^ 248)] := by
  have hl := cdRange_length (ctx := ctx) o 1
  obtain ⟨x, hx⟩ : ∃ x, cdRange ctx o 1 = [x] := List.length_eq_one_iff.mp hl
  have h2 : Bytes.toNat (cdRange ctx (o + 1) 31) < 256 ^ 31 := by
    have := Bytes.toNat_lt (cdRange ctx (o + 1) 31); rw [cdRange_length] at this; simpa using this
  have h1 : Bytes.toNat [x] = x.toNat := by simp [Bytes.toNat, Bytes.toNat.go]
  rw [cdRange_split o 1 31, toNat_append, cdRange_length, hx, h1,
    show x.toNat * 256 ^ 31 + Bytes.toNat (cdRange ctx (o + 1) 31) = Bytes.toNat (cdRange ctx (o + 1) 31) + x.toNat * 2 ^ 248 by
      rw [Nat.add_comm], Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  rw [UInt8.ofNat_toNat]

/-! ## The claim -/

/-- The claim an action waits for, for an output: the model and policy of its epoch, the input
snapshotted when it was queued, the hash of the output, and a context that names chain, gate and
action. -/
def claimOf (ctx : CallContext) (s : View) (id : Nat) (output : Bytes) : Claim where
  model := (s.config (s.action id).epoch).model
  input := (s.action id).input
  output := keccakNat output
  policy := (s.config (s.action id).epoch).policy
  context := actionContext (Jaune.UInt64.toU256 ctx.block.chainId).toNat ctx.recipient.toU256.toNat id

/-- **What stands behind a settlement**: the action was pending and in time; the verifier of the
epoch it was queued under, asked by a static call for exactly this claim with this evidence, answered
`(true, cls)`; `cls` is not `Unverified`, its bit is set in that epoch's mask, and an optimistic
answer covers the amount. -/
structure Verified (ctx : CallContext) (w : World) (id : Nat) (output evidence : Bytes) (cls : Nat) : Prop where
  pending : ((view ctx w).action id).status = 1
  intime : ctx.block.timestamp.toNat ≤ ((view ctx w).action id).deadline
  answered : ∃ w', Ran ctx true w w' ((view ctx w).config ((view ctx w).action id).epoch).verifier 0
    (callInput Sel.verifyInference [(claimOf ctx (view ctx w) id output).digest, 64, evidence.length] evidence) [1, cls]
  short : evidence.length < 2 ^ 64
  notUnverified : cls ≠ 0
  accepted : ((view ctx w).config ((view ctx w).action id).epoch).mask / 2 ^ cls % 2 = 1
  capped : cls = 3 → ((view ctx w).action id).amount ≤ ((view ctx w).config ((view ctx w).action id).epoch).cap

/-- The offset and length of a `bytes` argument, as `bytesArg` leaves them. -/
theorem bytesArg_wp {Rv : Prop} {σ : St} {Q : St → Prop} {o : Nat} {i j : Fin 48} {c : Cmd} (hij : i ≠ j)
    (hr : Rv) (h : ∀ x y, x + y ≤ ctx.calldata.length → x < 2 ^ 33 → y < 2 ^ 32 →
      wp ctx Z Rv c Q (((σ.set i (x - 36)).set j y).set i x)) :
    wp ctx Z Rv (bytesArg o i j |>.foldr .seq c) Q σ := by
  simp only [bytesArg, List.foldr]
  refine wp_set fun x hx => wp_req (fun _ => hr) fun h1 => wp_set fun y hy => wp_req (fun _ => hr) fun h2 =>
    wp_set fun z hz => wp_req (fun _ => hr) fun h3 => ?_
  hold h1; hold h2; evs at hz; hold h3
  simp only [hij, hij.symm, ite_false] at hz h3
  have hs : (((σ.set i x).set j y).set i z) = (((σ.set i (z - 36)).set j y).set i z) := by
    simp only [St.set, St.mk.injEq, and_true]
    funext k; split <;> rfl
  have hl : (Nat.toU256 ctx.calldata.length).toNat ≤ ctx.calldata.length := by
    rw [U256.toNat_toU256]; exact Nat.mod_le _ _
  rw [hs]
  exact h z y (by omega) (by omega) (by omega)

theorem abi_take {l : List Nat} {n : Nat} (h : 32 * l.length = n) : (abi l).take n = abi l :=
  List.take_of_length_le (by rw [abi_length]; omega)

theorem ev_hash (n : Nat) (a : Args) (σ : St) : (Exp.hash n a).ev ctx σ = keccakNat ((abi (a.ev ctx σ)).take n) := rfl

/-- `digestCmds` leaves the epoch, the output's hash and the claim's digest. -/
theorem digest_wp {Rv : Prop} {τ : St} {Q : St → Prop} {c : Cmd} {id b o n : Nat} (hid : id < 2 ^ 64)
    (hb : b = slot ctx τ.w (actBase + 1 + 4 * id)) (t1 : τ.v 1 = id) (t2 : τ.v 2 = b) (t5 : τ.v 5 = o) (t6 : τ.v 6 = n)
    (h : wp ctx Z Rv c Q (((τ.set 7 (b / 2 ^ 192 % 2 ^ 32)).set 8 (keccakNat (cdRange ctx o n))).set 9
      (claimOf ctx (view ctx τ.w) id (cdRange ctx o n)).digest)) :
    wp ctx Z Rv (digestCmds.foldr .seq c) Q τ := by
  simp only [digestCmds, List.foldr]
  refine wp_set fun e he => wp_set fun oc hoc => wp_set fun dg hdg => ?_
  evs at he
  rw [t2] at he
  have he' : e < 2 ^ 32 := by omega
  have hoc' : oc = keccakNat (cdRange ctx o n) := by
    rw [hoc]; show keccakNat (cdRange ctx ((τ.set 7 e).v 5) ((τ.set 7 e).v 6)) = _
    simp only [St.set_v, Fin.isValue, Fin.reduceEq, ite_false, t5, t6]
  have A := view_action' hid hb
  have C := view_config (ctx := ctx) (w := τ.w) he'
  have hdg' : dg = (claimOf ctx (view ctx τ.w) id (cdRange ctx o n)).digest := by
    rw [hdg, ev_hash]
    simp only [Args.ofList, Args.ev, ev_hash]
    rw [abi_take (by simp), abi_take (by simp)]
    evs
    simp only [t1]
    unfold claimOf Claim.digest actionContext
    rw [A]
    simp only [decodeAction]
    rw [show b / 2 ^ 192 % 2 ^ 32 = e by omega, C]
    simp only [decodeConfig, ← hoc']
    rfl
  rw [show b / 2 ^ 192 % 2 ^ 32 = e by omega, ← hoc', ← hdg'] at h
  exact h

theorem band_one {a c : Nat} : a >>> c &&& 1 = a / 2 ^ c % 2 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

/-- The verdict's branch, from a state that holds the action's words. -/
theorem verdict_wp {p : Params} {τ : St} {Q : St → Prop} {id b vd : Nat} (inv : Inv (view ctx τ.w)) (hid : id < 2 ^ 64)
    (hb : b = slot ctx τ.w (actBase + 1 + 4 * id)) (ht : ctx.block.timestamp.toNat < 2 ^ 63)
    (hp : b / 2 ^ 224 % 2 ^ 8 = 1) (hvd : vd = 1 ∨ vd = 2) (t1 : τ.v 1 = id) (t2 : τ.v 2 = b)
    (t12 : τ.v 12 = slot ctx τ.w (actBase + 0 + 4 * id)) (t13 : τ.v 13 = slot ctx τ.w sReserved) (t14 : τ.v 14 = vd)
    (clean : ∀ w1 w', vd = 1 → view ctx w1 = { view ctx τ.w with
        reserved := (view ctx τ.w).reserved - ((view ctx τ.w).action id).amount
        action := InferenceGate.set (view ctx τ.w).action id { (view ctx τ.w).action id with status := 2, released := 1 } } →
      Ran ctx false w1 w' ((view ctx τ.w).action id).recipient ((view ctx τ.w).action id).amount [] [] → Z [] w')
    (flagged : ∀ w', vd = 2 → view ctx w' = { view ctx τ.w with
        action := InferenceGate.set (view ctx τ.w).action id { (view ctx τ.w).action id with
          status := 2, unlockAt := ctx.block.timestamp.toNat + p.lock } } → Z [] w') :
    wp ctx Z True (verdictC p) Q τ := by
  have hl := p.lock_lt
  have A := view_action' hid hb
  have hb' : b < 2 ^ 256 := by rw [hb]; exact slot_lt _ _ _
  have am := inv.amount_le (id := id)
  have pend := inv.pending id
  rw [A] at am pend clean flagged
  simp only [decodeAction] at am pend
  have pend := pend hp
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · have hv1 : vd = 1 := by hold hv; rw [← t14]; exact hv
    refine pay_wp (b := b) hid t1 t2 t12 t13 (am (by omega) (by omega) (by omega)) (by omega) fun w1 w' hw hr => ?_
    refine clean w1 w' hv1 ?_ hr
    rw [hw]
    refine congrArg (fun x : Action => ({ view ctx τ.w with
      reserved := slot ctx τ.w sReserved - slot ctx τ.w (actBase + 0 + 4 * id) / 2 ^ 160
      action := InferenceGate.set (view ctx τ.w).action id x } : View)) ?_
    simp only [decodeAction, Action.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have hv2 : vd = 2 := by
      have : ¬ τ.v 14 = 1 := bit_eq.mp hv
      omega
    simp only [Cmd.block]
    refine wp_set fun u hu => wp_sstore fun a x ha hx => ?_
    evs at hu
    have h1' : (v 1).ev ctx (τ.set 19 u) < 2 ^ 64 := by evs; omega
    rw [ev_actSlot _ _ (by omega) h1'] at ha
    evs at ha
    evs at hx
    rw [t1] at ha
    rw [t2] at hx
    refine flagged _ hv2 ?_
    show view ctx (write ctx τ.w a x) = _
    rw [ha, view_write_act1 hid (by omega)]
    refine congrArg (fun x : Action => ({ view ctx τ.w with action := InferenceGate.set (view ctx τ.w).action id x } : View)) ?_
    simp only [decodeAction, Action.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The question to the verifier, from a state that holds the claim, the evidence and the epoch's
configuration. -/
theorem ask_wp {p : Params} {τ : St} {Q : St → Prop} {id b vd o eo en : Nat} (inv : Inv (view ctx τ.w)) (pure : StaticPure ctx τ.w)
    (hid : id < 2 ^ 64) (hb : b = slot ctx τ.w (actBase + 1 + 4 * id)) (ht : ctx.block.timestamp.toNat < 2 ^ 63)
    (hp : b / 2 ^ 224 % 2 ^ 8 = 1) (intime : ctx.block.timestamp.toNat ≤ b / 2 ^ 64 % 2 ^ 64) (hvd : vd = 1 ∨ vd = 2)
    (hbyte : cdRange ctx o 1 = [UInt8.ofNat vd]) (t1 : τ.v 1 = id) (t2 : τ.v 2 = b)
    (t9 : τ.v 9 = (claimOf ctx (view ctx τ.w) id (cdRange ctx o 1)).digest) (t10 : τ.v 10 = eo) (t11 : τ.v 11 = en)
    (_hen : en < 2 ^ 32)
    (t12 : τ.v 12 = slot ctx τ.w (actBase + 0 + 4 * id)) (t13 : τ.v 13 = slot ctx τ.w sReserved) (t14 : τ.v 14 = vd)
    (t15 : τ.v 15 = slot ctx τ.w (cfgBase + 0 + 4 * (b / 2 ^ 192 % 2 ^ 32)))
    (t16 : τ.v 16 = slot ctx τ.w (cfgBase + 3 + 4 * (b / 2 ^ 192 % 2 ^ 32)) % 2 ^ 8)
    (clean : ∀ evidence cls w1 w', Verified ctx τ.w id [1] evidence cls → view ctx w1 = { view ctx τ.w with
        reserved := (view ctx τ.w).reserved - ((view ctx τ.w).action id).amount
        action := InferenceGate.set (view ctx τ.w).action id { (view ctx τ.w).action id with status := 2, released := 1 } } →
      Ran ctx false w1 w' ((view ctx τ.w).action id).recipient ((view ctx τ.w).action id).amount [] [] → Z [] w')
    (flagged : ∀ evidence cls w', Verified ctx τ.w id [2] evidence cls → view ctx w' = { view ctx τ.w with
        action := InferenceGate.set (view ctx τ.w).action id { (view ctx τ.w).action id with
          status := 2, unlockAt := ctx.block.timestamp.toNat + p.lock } } → Z [] w') :
    wp ctx Z True (askC p) Q τ := by
  have A := view_action' hid hb
  have C := view_config (ctx := ctx) (w := τ.w) (show b / 2 ^ 192 % 2 ^ 32 < 2 ^ 32 by omega)
  have hc : (view ctx τ.w).config ((view ctx τ.w).action id).epoch = decodeConfig (slot ctx τ.w (cfgBase + 0 + 4 * (b / 2 ^ 192 % 2 ^ 32)))
      (slot ctx τ.w (cfgBase + 1 + 4 * (b / 2 ^ 192 % 2 ^ 32))) (slot ctx τ.w (cfgBase + 2 + 4 * (b / 2 ^ 192 % 2 ^ 32)))
      (slot ctx τ.w (cfgBase + 3 + 4 * (b / 2 ^ 192 % 2 ^ 32))) := by rw [A]; exact C
  simp only [askC, Cmd.block]
  refine ⟨trivial, fun w' outs hlen hran => ?_⟩
  obtain ⟨a, cls, rfl⟩ : ∃ a c, outs = [a, c] := by
    match outs, hlen with
    | [a, c], _ => exact ⟨a, c, rfl⟩
  obtain ⟨short, hran⟩ := hran
  have hs := pure _ _ _ _ _ hran
  have hvw : view ctx w' = view ctx τ.w := view_congr hs
  simp only [St.sets]
  req h8; req h9; req h10; req h11
  refine (?_ : wp ctx Z True (verdictC p) Q _)
  have V : ∀ m, vd = m → Verified ctx τ.w id [UInt8.ofNat m] (cdRange ctx eo en) cls := by
    rintro m rfl
    refine ⟨by rw [A]; exact hp, by rw [A]; exact intime, ?_, ?_, h9, ?_, ?_⟩
    · try simp only [Args.ofList, Args.ev] at hran
      try evs at hran
      rw [t9, t10, t11, t15, h8] at hran
      rw [hc, cdRange_length, ← hbyte]
      exact ⟨w', hran⟩
    · rw [ev_v, t11] at short; rw [cdRange_length]; exact short
    · rw [hc]
      show slot ctx τ.w (cfgBase + 3 + 4 * (b / 2 ^ 192 % 2 ^ 32)) % 2 ^ 8 / 2 ^ cls % 2 = 1
      have h10' : τ.v 16 >>> cls &&& 1 ≠ 0 := h10
      rw [band_one, t16] at h10'
      omega
    · intro h3
      rw [hc, A]
      show slot ctx τ.w (actBase + 0 + 4 * id) / 2 ^ 160 ≤ slot ctx τ.w (cfgBase + 0 + 4 * (b / 2 ^ 192 % 2 ^ 32)) / 2 ^ 160
      try evs at h11
      rw [t12, t15] at h11
      omega
  refine verdict_wp (id := id) (b := b) (vd := vd) (show Inv (view ctx w') by rw [hvw]; exact inv) hid (hb.trans (hs _).symm) ht hp hvd
    t1 t2 (t12.trans (hs _).symm) (t13.trans (hs _).symm) t14 (fun w1 w2 e hv hr => ?_) fun w2 e hv => ?_
  · change view ctx w1 = { view ctx w' with
        reserved := (view ctx w').reserved - ((view ctx w').action id).amount
        action := InferenceGate.set (view ctx w').action id { (view ctx w').action id with status := 2, released := 1 } } at hv
    change Ran ctx false w1 w2 ((view ctx w').action id).recipient ((view ctx w').action id).amount [] [] at hr
    rw [hvw] at hv hr
    exact clean _ cls w1 w2 (V 1 e) hv hr
  · change view ctx w2 = { view ctx w' with
        action := InferenceGate.set (view ctx w').action id { (view ctx w').action id with
          status := 2, unlockAt := ctx.block.timestamp.toNat + p.lock } } at hv
    rw [hvw] at hv
    exact flagged _ cls w2 (V 2 e) hv

/-- The four words read before the question. -/
theorem words_wp {p : Params} {τ : St} {Q : St → Prop} {id b vd o eo en : Nat} (inv : Inv (view ctx τ.w)) (pure : StaticPure ctx τ.w)
    (hid : id < 2 ^ 64) (hb : b = slot ctx τ.w (actBase + 1 + 4 * id)) (ht : ctx.block.timestamp.toNat < 2 ^ 63)
    (hp : b / 2 ^ 224 % 2 ^ 8 = 1) (intime : ctx.block.timestamp.toNat ≤ b / 2 ^ 64 % 2 ^ 64) (hvd : vd = 1 ∨ vd = 2)
    (hbyte : cdRange ctx o 1 = [UInt8.ofNat vd]) (t1 : τ.v 1 = id) (t2 : τ.v 2 = b)
    (t9 : τ.v 9 = (claimOf ctx (view ctx τ.w) id (cdRange ctx o 1)).digest) (t10 : τ.v 10 = eo) (t11 : τ.v 11 = en)
    (_hen : en < 2 ^ 32)
    (t14 : τ.v 14 = vd) (t7 : τ.v 7 = b / 2 ^ 192 % 2 ^ 32)
    (clean : ∀ evidence cls w1 w', Verified ctx τ.w id [1] evidence cls → view ctx w1 = { view ctx τ.w with
        reserved := (view ctx τ.w).reserved - ((view ctx τ.w).action id).amount
        action := InferenceGate.set (view ctx τ.w).action id { (view ctx τ.w).action id with status := 2, released := 1 } } →
      Ran ctx false w1 w' ((view ctx τ.w).action id).recipient ((view ctx τ.w).action id).amount [] [] → Z [] w')
    (flagged : ∀ evidence cls w', Verified ctx τ.w id [2] evidence cls → view ctx w' = { view ctx τ.w with
        action := InferenceGate.set (view ctx τ.w).action id { (view ctx τ.w).action id with
          status := 2, unlockAt := ctx.block.timestamp.toNat + p.lock } } → Z [] w') :
    wp ctx Z True (.seq (.set 12 (.sload (actSlot (v 1) 0))) (.seq (.set 13 (.sload (.lit sReserved)))
      (.seq (.set 15 (.sload (cfgSlot (v 7) 0))) (.seq (.set 16 (field (.sload (cfgSlot (v 7) 3)) 0 8)) (askC p))))) Q τ := by
  refine wp_set fun x hx => wp_set fun r hr => wp_set fun cf hcf => wp_set fun mk hmk => ?_
  have e1 : ∀ (τ' : St), τ'.v 1 = id → (v 1).ev ctx τ' < 2 ^ 64 := fun τ' h => by rw [ev_v, h]; exact hid
  have e7 : ∀ (τ' : St), τ'.v 7 = b / 2 ^ 192 % 2 ^ 32 → (v 7).ev ctx τ' ≤ 2 ^ 32 := fun τ' h => by rw [ev_v, h]; omega
  rw [ev_sload, ev_actSlot _ _ (by omega) (e1 _ t1), ev_v, t1] at hx
  rw [ev_sload, ev_lit] at hr
  rw [ev_sload, ev_cfgSlot _ _ (by omega) (e7 ((τ.set 12 x).set 13 r) t7), ev_v, show ((τ.set 12 x).set 13 r).v 7 = _ from t7] at hcf
  rw [ev_field _ _ (by omega) (by omega), ev_sload, ev_cfgSlot _ _ (by omega) (e7 (((τ.set 12 x).set 13 r).set 15 cf) t7), ev_v,
    show (((τ.set 12 x).set 13 r).set 15 cf).v 7 = _ from t7, Nat.pow_zero, Nat.div_one] at hmk
  exact ask_wp (id := id) (b := b) (vd := vd) (o := o) (eo := eo) (en := en) inv pure hid hb ht hp intime hvd hbyte
    t1 t2 t9 t10 t11 _hen hx hr t14 hcf hmk clean flagged

/-- **`settleAction`.** A finishing call settled a pending action, in time, with a verified claim about
the one-byte output `verdict` (`Verified`); a CLEAN one paid the action from the state in which it is
settled and its reservation is gone; a SUSPICIOUS one put it under the review lock and paid nothing. -/
theorem settle_wp {p : Params} {σ : St} {Q : St → Prop} (inv : Inv (view ctx σ.w)) (pure : StaticPure ctx σ.w)
    (ht : ctx.block.timestamp.toNat < 2 ^ 63)
    (clean : ∀ id evidence cls w1 w', id = Bytes.toNat (cdRange ctx 4 32) → Verified ctx σ.w id [1] evidence cls →
      view ctx w1 = { view ctx σ.w with
        reserved := (view ctx σ.w).reserved - ((view ctx σ.w).action id).amount
        action := InferenceGate.set (view ctx σ.w).action id { (view ctx σ.w).action id with status := 2, released := 1 } } →
      Ran ctx false w1 w' ((view ctx σ.w).action id).recipient ((view ctx σ.w).action id).amount [] [] → Z [] w')
    (flagged : ∀ id evidence cls w', id = Bytes.toNat (cdRange ctx 4 32) → Verified ctx σ.w id [2] evidence cls →
      view ctx w' = { view ctx σ.w with
        action := InferenceGate.set (view ctx σ.w).action id { (view ctx σ.w).action id with
          status := 2, unlockAt := ctx.block.timestamp.toNat + p.lock } } → Z [] w') :
    wp ctx Z True (settleC p) Q σ := by
  simp only [settleC, settleFront, reqPending, reqId, List.cons_append, List.nil_append, bytesArg, digestCmds, List.foldr]
  req h0; req h1; asg id hid; req h2
  asg b hb
  asg s hs; req h3; req h4; asg d hd; req h5
  refine bytesArg_wp (o := 36) (i := 5) (j := 6) (by decide) trivial fun o n ho ho1 ho2 => ?_
  req h6; asg vd hvd; req h7
  refine digest_wp (id := id) (b := b) (o := o) (n := n) h2 hb rfl rfl rfl rfl ?_
  refine bytesArg_wp (o := 68) (i := 10) (j := 11) (by decide) trivial fun eo en heo heo1 heo2 => ?_
  obtain rfl : n = 1 := h6
  refine words_wp (id := id) (b := b) (vd := vd) (o := o) (eo := eo) (en := en) inv pure h2 hb ht (by omega) (by omega) h7
    (by rw [cdRange_one, hvd]) ?_ ?_ ?_ ?_ ?_ heo2 ?_ ?_ (fun ev cls w1 w' => clean id ev cls w1 w' hid)
    fun ev cls w' => flagged id ev cls w' hid
  all_goals simp only [St.set_v, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  rfl

#assert_std_axioms settle_wp

end Dreggference.Evm.Erc8551.Gate
