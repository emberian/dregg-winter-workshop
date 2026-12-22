-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551VerifierSound

/-!
# What a finished refutation was

`refuted_by_step`, of the compiled bytes of `verifier p`: a finishing `refuteStep` was in the window, named a layer of the
trace the assertion had committed to, opened the asserted state before it and a state after it other than the asserted
one, and carried an accepted proof on those states, bound to the caller; it then paid a tenth of the bond to the caller
and the rest to `burnAddress`.
-/

namespace Dreggference.Evm.Erc8551.Verifier
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate PanZk.Zkvm PanZk.Zkvm.InferenceGate
set_option autoImplicit false

variable {ctx : CallContext} {Z : List Nat → World → Prop} {p : Params}

/-! ## Refuting -/

/-- The digest a step proof is about: the pinned model and policy, the layer, the commitment before, the true
one after, and who refutes. -/
def stepDigest (p : Params) (layer pre next caller : Nat) : Nat :=
  keccakNat (abi [stepTag, p.model, p.policy, layer, pre, next, caller])

/-- Commitment `i` of a trace. -/
def commitment (trace : Bytes) (i : Nat) : Nat := Bytes.toNat ((trace.drop (32 * (i + 1))).take 32)

/-- **What a finished refutation of the digest `d` was**, in the world `w` it began in. -/
structure Refuted (p : Params) (ctx : CallContext) (w w' : World) (d : Nat) : Prop where
  pending : slot ctx w (at_ d 3) / 2 ^ 224 = 1
  inWindow : ctx.block.timestamp.toNat < slot ctx w (at_ d 3) / 2 ^ 160 % 2 ^ 64
  /-- A layer, a next commitment, the trace the assertion committed to, and an opened step made for this caller: its state
  before the layer is the asserted one, and its state after it has the next commitment. -/
  step : ∃ (layer next : Nat) (trace : Bytes) (o : StepOpening) (envelope : Bytes), layer < layers ∧ trace.length = traceLen ∧
    keccakNat trace = slot ctx w (at_ d 4) ∧ next ≠ commitment trace (layer + 1) ∧ o.Ok ∧ o.before layer = commitment trace layer ∧ o.after layer = next ∧
    Accepted p ctx w p.stepVk (rootOf (blockBytes (stepPairs p (stepDigest p layer (commitment trace layer) next ctx.caller.toU256.toNat) o))) envelope
  /-- The bounty, then the rest of the bond, leave this contract. -/
  slash : ∃ w1 w2, slot ctx w1 (at_ d 3) / 2 ^ 224 = 2 ∧
    Ran ctx false w1 w2 p.token 0 (callInput Sel.transfer [ctx.caller.toU256.toNat, p.bond / 10] []) [1] ∧
    Ran ctx false w2 w' p.token 0 (callInput Sel.transfer [burnAddress, p.bond - p.bond / 10] []) [1]

theorem cdRange_part (o n i : Nat) (h : i + 32 ≤ n) : ((cdRange ctx o n).drop i).take 32 = cdRange ctx (o + i) 32 := by
  rw [show n = i + (32 + (n - i - 32)) by omega, cdRange_split, cdRange_split,
    List.drop_left' (cdRange_length o i), List.take_left' (cdRange_length _ 32)]

/-- After an accepted step proof. -/
theorem slash_wp {τ : St} {Q : St → Prop} {d : Nat} (t1 : τ.v 1 = d) (t9 : τ.v 9 / 2 ^ 224 = 1) (_t9 : τ.v 9 < 2 ^ 256)
    (hZ : ∀ w1 w2 w', slot ctx w1 (at_ d 3) / 2 ^ 224 = 2 →
      Ran ctx false w1 w2 p.token 0 (callInput Sel.transfer [ctx.caller.toU256.toNat, p.bond / 10] []) [1] →
      Ran ctx false w2 w' p.token 0 (callInput Sel.transfer [burnAddress, p.bond - p.bond / 10] []) [1] → Z [] w') :
    wp ctx Z True (Cmd.block [
      .sstore (mapSlot (v 1) 3) (v 9 + .lit (2 ^ 224)),
      .log (.ofList [.lit Ev.ClaimDisputed, v 1, .env .caller]) (.ofList [v 15]),
      .call false (.lit p.token) Sel.transfer (.ofList [.env .caller, .lit (p.bond / 10)]) none [8] Err.BondTransferFailed,
      .require (eq (v 8) 1) Err.BondTransferFailed,
      .call false (.lit p.token) Sel.transfer (.ofList [.lit burnAddress, .lit (p.bond - p.bond / 10)]) none [8] Err.BondTransferFailed,
      .require (eq (v 8) 1) Err.BondTransferFailed,
      .stop]) Q τ := by
  have hb := p.bond_lt
  have htk : p.token % 2 ^ 256 = p.token := Nat.mod_eq_of_lt (Nat.lt_trans p.token_lt (by decide))
  simp only [Cmd.block]
  refine wp_sstore fun k x hk hx => ⟨trivial, fun w2 outs ho hr => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, outs = [y] := List.length_eq_one_iff.mp ho
  refine wp_req (fun _ => trivial) fun h1 => ⟨trivial, fun w3 outs' ho' hr' => ?_⟩
  obtain ⟨z, rfl⟩ : ∃ z, outs' = [z] := List.length_eq_one_iff.mp ho'
  refine wp_req (fun _ => trivial) fun h2 => ?_
  have y1 : y = 1 := by have := bit_ne.mp h1; simpa [Exp.ev, v, St.set, St.sets] using this
  have z1 : z = 1 := by have := bit_ne.mp h2; simpa [Exp.ev, v, St.set, St.sets] using this
  subst y1; subst z1
  simp only [Args.ofList, Args.ev] at hr hr'
  rw [ev_lit, htk, ev_env, ev_lit, Nat.mod_eq_of_lt (by omega)] at hr
  rw [ev_lit, htk, ev_lit, ev_lit, Nat.mod_eq_of_lt (show p.bond - p.bond / 10 < 2 ^ 256 by omega)] at hr'
  rw [mapSlot_ev _ _ _ (by omega), ev_v, t1] at hk
  rw [ev_add, ev_lit, ev_v] at hx
  refine hZ _ w2 w3 ?_ hr hr'
  show slot ctx (write ctx τ.w k x) (at_ d 3) / 2 ^ 224 = 2
  rw [hk, slot_after (by omega)]; omega

/-! ## The opened step -/

theorem at_set {τ : St} {i b : Fin 48} {o j x : Nat} (h : b ≠ i) : (at' b o j).ev ctx (τ.set i x) = (at' b o j).ev ctx τ := by
  rw [at', ev_cd, ev_cd, ev_add, ev_add, ev_v, ev_v, St.set_v, ite_eq_right h]; rfl

theorem stepAt_set {τ : St} {i : Fin 48} {x : Nat} (h : (10 : Fin 48) ≠ i) : stepAt ctx (τ.set i x) = stepAt ctx τ := by
  simp only [stepAt, openAt, at_set h]

theorem inputE_step (τ : St) : (inputE 10 0).ev ctx τ = (stepAt ctx τ).before 0 := inputE_ev 10 0

theorem units_ev (τ : St) (k : Nat) : (unitsE k).ev ctx τ =
    keccakNat (abi [(at' 10 0 (4 + 3 * k)).ev ctx τ, (at' 10 0 (5 + 3 * k)).ev ctx τ, (at' 10 0 (6 + 3 * k)).ev ctx τ]) := by
  rw [unitsE, ev_hash]; simp only [Args.ofList, Args.ev]; rw [abi_take (by simp)]

theorem units_before (τ : St) {ly : Nat} (h : ly ≠ 0) : (unitsE 0).ev ctx τ = (stepAt ctx τ).before ly := by
  have u := units_ev (ctx := ctx) τ 0
  simp only [Nat.mul_zero, Nat.add_zero] at u
  rw [u, StepOpening.before, ite_eq_right h]; rfl

theorem units_after (τ : St) : (unitsE 1).ev ctx τ = (stepAt ctx τ).after 0 := by
  have u := units_ev (ctx := ctx) τ 1
  simp only [Nat.mul_one, Nat.reduceAdd] at u
  rw [u, StepOpening.after, ite_eq_left rfl]; rfl

theorem verdict_after (τ : St) {ly : Nat} (h : ly ≠ 0) (hv : (at' 10 0 10).ev ctx τ < 256) : (verdictE (at' 10 0 10)).ev ctx τ = (stepAt ctx τ).after ly := by
  rw [verdictE_ev hv, StepOpening.after, ite_eq_right h]; rfl

/-- The range checks of an opened step. -/
theorem stepConds_ev {τ : St} (h : (allE stepConds).ev ctx τ ≠ 0) : (stepAt ctx τ).Ok := by
  have h := allE_ev h
  obtain ⟨h1, h2, h3, h4⟩ := withdrawalConds_ev fun e he => h e (List.mem_append_left _ (List.mem_append_left _ he))
  have hv := h (lt (at' 10 0 10) 256) (List.mem_append_right _ List.mem_cons_self)
  have le30 : ∀ k, k < 6 → (at' 10 0 (4 + k)).ev ctx τ ≤ 2 ^ 30 := fun k hk => by
    have h := h (le (at' 10 0 (4 + k)) (.lit (2 ^ 30))) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)))
    rw [ev_le, ev_lit, show 2 ^ 30 % 2 ^ 256 = 2 ^ 30 by decide] at h; exact bit_ne.mp h
  refine ⟨⟨h1, h2, h3, h4, bit_ne.mp hv⟩, rfl, rfl, ?_, ?_⟩ <;>
    simp only [stepAt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · exact ⟨le30 0 (by decide), le30 1 (by decide), le30 2 (by decide)⟩
  · exact ⟨le30 3 (by decide), le30 4 (by decide), le30 5 (by decide)⟩

/-- The comparison of its states with the commitments `v 14` and `v 13`. -/
theorem opened_states {τ : St} {Q : St → Prop} {c : Cmd} (hv : (at' 10 0 10).ev ctx τ < 256)
    (h : ∀ x y, (stepAt ctx τ).before (τ.v 12) = τ.v 14 → (stepAt ctx τ).after (τ.v 12) = τ.v 13 → wp ctx Z True c Q ((τ.set 16 x).set 17 y)) :
    wp ctx Z True (.seq (.set 16 (inputE 10 0)) (.seq (.set 17 (unitsE 1))
      (.seq (.ite (v 12) (.block [.set 16 (unitsE 0), .set 17 (verdictE (at' 10 0 10))]) .skip)
        (.seq (.require (eq (v 14) (v 16)) Err.BadTrace) (.seq (.require (eq (v 13) (v 17)) Err.BadTrace) c))))) Q τ := by
  have rest : ∀ x y, x = (stepAt ctx τ).before (τ.v 12) → y = (stepAt ctx τ).after (τ.v 12) →
      wp ctx Z True (.seq (.require (eq (v 14) (v 16)) Err.BadTrace) (.seq (.require (eq (v 13) (v 17)) Err.BadTrace) c)) Q ((τ.set 16 x).set 17 y) := by
    intro x y hx hy
    refine wp_req (fun _ => trivial) fun q1 => wp_req (fun _ => trivial) fun q2 => h x y ?_ ?_
    · have q1 : τ.v 14 = x := bit_ne.mp q1
      rw [← hx, q1]
    · have q2 : τ.v 13 = y := bit_ne.mp q2
      rw [← hy, q2]
  refine wp_set fun x hx => wp_set fun y hy => ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have h0 : τ.v 12 ≠ 0 := h0
    refine wp_set (d := .set 17 _) fun x' hx' => ?_
    rw [units_before _ h0, stepAt_set (by decide), stepAt_set (by decide)] at hx'
    have e : ∀ z, St.set (((τ.set 16 x).set 17 y).set 16 x') 17 z = (τ.set 16 x').set 17 z := fun z => by
      simp only [St.set, St.mk.injEq, and_true]; funext j; split
      · rfl
      · split <;> rfl
    show wp ctx Z True _ Q (St.set _ 17 _)
    rw [e]
    refine rest _ _ hx' ?_
    rw [verdict_after _ h0 (by rw [at_set (by decide), at_set (by decide), at_set (by decide)]; exact hv), stepAt_set (by decide), stepAt_set (by decide), stepAt_set (by decide)]
  · have h0 : τ.v 12 = 0 := h0
    refine rest _ _ (by rw [h0]; exact hx.trans (inputE_step τ)) ?_
    rw [h0, hy, units_after, stepAt_set (by decide)]

theorem refute_wp {σ : St} {Q : St → Prop} (hZ : ∀ w', Refuted p ctx σ.w w' (asked ctx) → Z [] w') : wp ctx Z True (refuteC p) Q σ := by
  unfold refuteC
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine wp_req (fun _ => trivial) fun _ => wp_req (fun _ => trivial) fun _ => wp_set fun d hd => wp_set fun ly hl =>
    wp_set fun nx hn => wp_set fun a ha => ?_
  have hd : d = asked ctx := by rw [hd]; rfl
  subst hd
  have ha : a = slot ctx σ.w (at_ (asked ctx) 3) := by rw [ha, ev_sload, mapSlot_ev _ _ _ (by omega)]; rfl
  have ha2 : a < 2 ^ 256 := by rw [ha]; exact slot_lt _ _ _
  refine wp_req (fun _ => trivial) fun r1 => wp_req (fun _ => trivial) fun r2 => wp_req (fun _ => trivial) fun r3 => ?_
  hold r1; hold r2; hold r3
  rw [show layers % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = 2 by decide] at r3
  refine bytesArg_wp (o := 100) (i := 2) (j := 3) (by decide) trivial fun o n _ ho hn' => ?_
  refine wp_req (fun _ => trivial) fun r4 => wp_req (fun _ => trivial) fun r5 => wp_set fun pre hpre => wp_req (fun _ => trivial) fun r6 => ?_
  have htl : traceLen < 2 ^ 256 := by decide
  have r4 : n = traceLen := by
    have := bit_ne.mp r4
    rw [ev_v, ev_lit, Nat.mod_eq_of_lt htl] at this; exact this
  subst r4
  have r5 : keccakNat (cdRange ctx o traceLen) = slot ctx σ.w (at_ (asked ctx) 4) := by
    have := bit_ne.mp r5
    rw [ev_sload, mapSlot_ev _ _ _ (by omega)] at this; exact this
  have word : ∀ i, i ≤ 2 → commitment (cdRange ctx o traceLen) i = Bytes.toNat (cdRange ctx (o + 32 * (i + 1)) 32) := fun i hi => by
    unfold commitment; rw [cdRange_part]; unfold traceLen layers; omega
  have hpre : pre = commitment (cdRange ctx o traceLen) ly := by
    rw [word _ (by omega), hpre, ev_cd]
    simp (disch := omega) only [ev_add, ev_shl, ev_v, ev_ofNat, St.set_v, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    rw [show ((o + 32 % 2 ^ 256) % 2 ^ 256 + ly * 2 ^ 5 % 2 ^ 256) % 2 ^ 256 = o + 32 * (ly + 1) by omega]
  have r6 : nx ≠ commitment (cdRange ctx o traceLen) (ly + 1) := by
    have h6 := bit_ne.mp r6
    have h6 := bit_eq.mp h6
    rw [word _ (by omega)]
    intro e
    apply h6
    rw [ev_cd]
    simp (disch := omega) only [ev_add, ev_shl, ev_v, ev_ofNat, St.set_v, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    rw [show ((o + 64 % 2 ^ 256) % 2 ^ 256 + ly * 2 ^ 5 % 2 ^ 256) % 2 ^ 256 = o + 32 * (ly + 1 + 1) by omega]
    exact e
  refine bytesArg_wp (o := 132) (i := 10) (j := 11) (by decide) trivial fun eo en _ _ _ => wp_req (fun _ => trivial) fun _ => wp_req (fun _ => trivial) fun hc => ?_
  generalize hτ : St.set (St.set (St.set _ 10 _) 11 _) 10 _ = τ at hc ⊢
  have t1 : τ.v 1 = asked ctx := by rw [← hτ]; rfl
  have t9 : τ.v 9 = a := by rw [← hτ]; rfl
  have t12 : τ.v 12 = ly := by rw [← hτ]; rfl
  have t13 : τ.v 13 = nx := by rw [← hτ]; rfl
  have t14 : τ.v 14 = pre := by rw [← hτ]; rfl
  have tw : τ.w = σ.w := by rw [← hτ]; rfl
  clear hτ
  have ok := stepConds_ev hc
  refine opened_states ok.x.verdict fun x y hb hc => ?_
  rw [t12, t14] at hb
  rw [t12, t13] at hc
  refine wp_set fun sd hsd => wp_set fun k hk => wp_set fun off _ => wp_set fun len _ => ?_
  have hsd : sd = stepDigest p ly pre nx ctx.caller.toU256.toNat := by
    rw [hsd, ev_hash]; simp only [Args.ofList, Args.ev]; rw [abi_take (by simp)]
    rw [ev_lit, ev_lit, ev_lit, Nat.mod_eq_of_lt p.keys_lt.2.2.2.1, Nat.mod_eq_of_lt p.keys_lt.2.2.2.2]
    rw [← t12, ← t14, ← t13]; rfl
  have hk' : k = keccakNat (blockBytes (stepPairs p sd (stepAt ctx τ))) := by
    have ok' : (stepAt ctx (((τ.set 16 x).set 17 y).set 15 sd)).Ok := by rw [stepAt_set (by decide), stepAt_set (by decide), stepAt_set (by decide)]; exact ok
    rw [hk, blockHash_ev (step_holds (p := p) (e := v 15) rfl ok') (by simp [stepPairs, digestPairs, digestWords, withdrawalPairs, stepAt]),
      stepAt_set (by decide), stepAt_set (by decide), stepAt_set (by decide)]
    rfl
  refine checkRoot_wp p.keys_lt.2.2.1 fun w0 hr => ?_
  rw [rootE_ev (e := v 25) (b := blockBytes (stepPairs p sd (stepAt ctx τ))) (by exact hk')] at hr
  change Accepted p ctx τ.w _ _ (cdRange ctx off len) at hr
  rw [tw] at hr
  refine slash_wp (p := p) (d := asked ctx) t1 (by show τ.v 9 / _ = _; rw [t9]; exact r1) (by show τ.v 9 < _; rw [t9]; exact ha2) fun w1 w2 w' h1 h2 h3 =>
    hZ w' ⟨by rw [← ha]; exact r1, by rw [← ha]; exact r2, ?_, w1, w2, h1, h2, h3⟩
  refine ⟨ly, nx, cdRange ctx o traceLen, stepAt ctx τ, cdRange ctx off len, r3, cdRange_length _ _, r5, r6, ok, by rw [← hpre]; exact hb, hc, ?_⟩
  rw [← hpre, ← hsd]; exact hr

/-- **One call convicts.** A finishing `refuteStep` was a refutation (`Refuted`). -/
theorem refuted_by_step {s t : Frame.State} {o : Bytes} (r : Runs p ctx s) (hs : selector ctx = Sel.refuteStep)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) : Refuted p ctx s.world t.world (asked ctx) := by
  have g := run_at (Z := fun _ w' => Refuted p ctx s.world w' (asked ctx)) r (by rw [hs]; rfl)
    fun τ hτ => refute_wp (p := p) fun w' h1 => hτ ▸ h1
  rw [h] at g
  obtain ⟨l, -, -, hz⟩ := g; exact hz

#assert_std_axioms refuted_by_step

end Dreggference.Evm.Erc8551.Verifier
