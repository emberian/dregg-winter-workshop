-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3AirS03Call
import Dreggference.Evm.P3AirDirect
import Dreggference.Evm.P3AirPrefix
import Dreggference.Evm.P3AirInvoke
import Dreggference.Evm.P3NativeAir

/-!
# The deployed S03 AIR verifier's closing check

`P3NativeAir.profile true program regular ordinary 0` is the S03 AIR verifier without a lookup
book. `closing` states what a receiver may rely on when a frame of its compiled code returns
normally: the contract's last check held,

  `σ + W · C = V · y`,

with `C` the constant of `P3S03Program.system gateBasis pub` and `V` the multilinear extension of
its weights, both at the transcript's challenges `u`, `γ`, `η` and the table point `(sel, v)`,
`σ` and `W` the claim and weight the wiring rounds leave, and `y` the claimed reading at
call-data byte 3168; or a frame of the ordinary evaluator in the frame's world fetched a second
preimage of its tape from `tapeAt` (`FetchCollides`). So
`P3S03Program.sound` applies to the deployed verifier's closing check.

The proof runs the contract's own statements in order: `P3AirPrefix.prefix_spec`,
`P3AirS03.outer_spec`, `inner_spec`, `P3AirS03Call.s03_masks`, the two calls
(`P3AirInvoke.invoke_spec`) on the call data `child_calldata` describes, the evaluators' words
(`P3PaymentClosing.s03_closing`), then `P3AirDirect.direct_finish`; `reading` is not needed. The
round evaluator writes no world (`regular_pure`), so the ordinary evaluator's code is read from
the world the frame started in.

Partial correctness: any exceptional halt is allowed; a failed check reverts.
-/

namespace Dreggference.Evm.P3AirS03End
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken IsRevertOrHalt)
open Dreggference.Evm.P3WideTimes (word word_length)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt)
open Dreggference.Evm.P3OrdinaryTape (tight s03 tape plan)
open Dreggference.Evm.P3OrdinaryEvm (FetchCollides)
open Dreggference.Evm.P3OrdinaryProg (bs)
open Dreggference.Evm.P3MaskBasis (gateBasis)
open Dreggference.Evm.P3AirS03
open Dreggference.Evm.P3AirS03Call
open Dsig.Piop CommRingOps
open Dsig.Piop.Twist (mle)
set_option autoImplicit false

/-! ## Statements in sequence -/

section Seq
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop}

theorem eval_seqList_append (l1 l2 : List EvmStmt) (h1 : l1 ≠ []) (h2 : l2 ≠ []) (s : Frame.State) :
    evalStmt fns ctx rank (EvmDsl.seqList (l1 ++ l2)) hidden s =
      evalStmt fns ctx rank (.seq (EvmDsl.seqList l1) (EvmDsl.seqList l2)) hidden s := by
  induction l1 generalizing s with
  | nil => exact absurd rfl h1
  | cons a t ih =>
    cases t with
    | nil =>
      obtain ⟨b, l2', rfl⟩ := List.exists_cons_of_ne_nil h2
      rfl
    | cons b t' =>
      show evalStmt fns ctx rank (.seq a (EvmDsl.seqList (b :: t' ++ l2))) hidden s =
        evalStmt fns ctx rank (.seq (.seq a (EvmDsl.seqList (b :: t'))) (EvmDsl.seqList l2)) hidden s
      rw [P3OrdinaryFront.eval_assoc]
      exact P3OrdinaryFront.eval_right a (fun t => ih (by simp) t) s

theorem hoare_append {P M Q : Frame.State → Prop} {l1 l2 : List EvmStmt} (h1 : l1 ≠ []) (h2 : l2 ≠ [])
    (ha : EvmHoare fns ctx rank hidden P M R (EvmDsl.seqList l1))
    (hb : EvmHoare fns ctx rank hidden M Q R (EvmDsl.seqList l2)) :
    EvmHoare fns ctx rank hidden P Q R (EvmDsl.seqList (l1 ++ l2)) :=
  P3OrdinaryFront.hoare_of_eval (fun s => (eval_seqList_append l1 l2 h1 h2 s).symm) (hoare_seq ha hb)

/-- A run that ends normally only when `C` holds. -/
def Ends (C : Prop) (e : Except Fault Frame.Exit) : Prop := (∃ o x, e = .ok (.finished o x)) → C

/-- Once `C` holds, any statement keeps it. -/
theorem hoare_const {C : Prop} (hC : C) (P : Frame.State → Prop) (stmt : EvmStmt) :
    EvmHoare fns ctx rank hidden P (fun _ => C) (Ends C) stmt := by
  intro s _
  cases evalStmt fns ctx rank stmt hidden s with
  | cont _ => exact hC
  | halt _ => exact fun _ => hC

end Seq

/-! ## Memory -/

theorem rd_upd_in (G : Nat → UInt8) (a k n : Nat) (L : List UInt8) (h : k + n ≤ L.length) :
    rd (upd G a L) (a + k) n = (L.drop k).take n := by
  apply List.ext_getElem
  · simp [rd]; omega
  · intro i h1 h2
    simp only [rd, List.length_map, List.length_range] at h1
    simp only [rd, upd, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [ite_eq_left (by omega), show a + k + i - a = k + i by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem toNat_word_mod (A : Nat) : Bytes.toNat (word A) = A % 2 ^ 256 := by
  have e : word A = word (A % 2 ^ 256) := by
    have h : Nat.toU256 A = Nat.toU256 (A % 2 ^ 256) := U256.toNat_inj _ _ (by
      rw [U256.toNat_toU256, U256.toNat_toU256]
      unfold Nat.lowBits
      rw [Nat.mod_mod])
    unfold word
    rw [h]
  rw [e, P3WideTimes.toNat_word (Nat.mod_lt _ (by decide))]

theorem val_pair (G : Nat → UInt8) (a A B : Nat) :
    val (upd G a (word A ++ word B)) a = A % 2 ^ 256 ∧
      val (upd G a (word A ++ word B)) (a + 32) = B % 2 ^ 256 := by
  constructor
  · have e := rd_upd_in G a 0 32 (word A ++ word B) (by simp [word_length])
    rw [Nat.add_zero, List.drop_zero, List.take_left' (word_length A)] at e
    rw [val, e, toNat_word_mod]
  · have e := rd_upd_in G a 32 32 (word A ++ word B) (by simp [word_length])
    rw [List.drop_left' (word_length A), List.take_of_length_le (by rw [word_length])] at e
    rw [val, e, toNat_word_mod]

theorem val_far (G : Nat → UInt8) {i q : Nat} {bs : List UInt8} (h : q + 32 ≤ i ∨ i + bs.length ≤ q) :
    val (upd G i bs) q = val G q :=
  val_congr fun k _ _ => upd_apart _ _ _ (by omega)

theorem xor_rep (x y : Nat) (m : F) (h : x ^^^ y = rep m) :
    x % 2 ^ 256 ^^^ y % 2 ^ 256 = rep m := by
  rw [← Nat.xor_mod_two_pow, h, Nat.mod_eq_of_lt (rep_lt _)]

theorem xor_rep3 (r x y : Nat) (hr : r < 2 ^ 256) (m : F) (h : r ^^^ (x ^^^ y) = rep m) :
    r ^^^ (x % 2 ^ 256 ^^^ y % 2 ^ 256) = rep m := by
  have e : r ^^^ (x % 2 ^ 256 ^^^ y % 2 ^ 256) = (r ^^^ (x ^^^ y)) % 2 ^ 256 := by
    rw [Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, Nat.mod_eq_of_lt hr]
  rw [e, h, Nat.mod_eq_of_lt (rep_lt _)]

/-! ## The closing check -/

/-- The S03 AIR verifier's closing check on call data `cd` for the program commitment `program`:
`σ + W · C = V · y` at the transcript's challenges, or a frame of the ordinary evaluator's code
`codeO`, started on an empty stack in the world `w`, fetched from `tapeAt` a second preimage of the
ordinary tape. -/
def Closing (w : World) (cd : Bytes) (program tapeAt : Nat) (codeO : ByteArray) : Prop :=
  (∃ (ctxO : CallContext) (sO : Frame.State), ctxO.code = codeO ∧ sO.world = w ∧ sO.machine.stack = [] ∧
    FetchCollides ctxO tapeAt (plan s03).size (plan s03).digest 1456 sO (bs (tape s03))) ∨
    add (sigIn (P3AirPrefix.salt 5) (P3AirPrefix.s0 cd program) cd)
        (mul (wtIn (P3AirPrefix.salt 5) (P3AirPrefix.s0 cd program) cd)
          ((P3S03Program.system gateBasis (pub cd)).program.constant
            (us (P3AirPrefix.salt 5) (P3AirPrefix.s0 cd program) cd)
            (γ (P3AirPrefix.salt 5) (P3AirPrefix.s0 cd program) cd)
            (η (P3AirPrefix.salt 5) (P3AirPrefix.s0 cd program) cd))) =
      mul (mle (NativePaymentSound.dup ((P3S03Program.system gateBasis (pub cd)).program.weight
            (us (P3AirPrefix.salt 5) (P3AirPrefix.s0 cd program) cd)
            (γ (P3AirPrefix.salt 5) (P3AirPrefix.s0 cd program) cd)
            (η (P3AirPrefix.salt 5) (P3AirPrefix.s0 cd program) cd))).tab
          ((vs (P3AirPrefix.salt 5) (P3AirPrefix.s0 cd program) cd).getD 22 zero ::
            (vs (P3AirPrefix.salt 5) (P3AirPrefix.s0 cd program) cd).take 22))
        (P3AirTranscript.fld cd 3168)

/-- The round evaluator's operations write no world. -/
theorem regular_main : P3AirInvoke.opsPure P3NativeRegular.prog.main = true := by decide +kernel

theorem regular_fns : P3NativeRegular.prog.fns.all (fun f => P3AirInvoke.opsPure f.body) = true := by
  decide +kernel

section Main
variable {ctx : CallContext}

theorem tail_assoc {fns : Array EvmFn} {rank hidden : Nat} {R : Except Fault Frame.Exit → Prop}
    {P Q : Frame.State → Prop} {i1 i2 st fin X : EvmStmt}
    (h : EvmHoare fns ctx rank hidden P Q R (.seq i1 (.seq i2 (.seq (.seq st fin) X)))) :
    EvmHoare fns ctx rank hidden P Q R (.seq (.seq i1 (.seq i2 st)) (.seq fin X)) := by
  refine P3OrdinaryFront.hoare_of_eval (fun s => ?_) h
  rw [P3OrdinaryFront.eval_assoc]
  exact P3OrdinaryFront.eval_right i1 (fun t => by
    rw [P3OrdinaryFront.eval_assoc]
    exact P3OrdinaryFront.eval_right i2 (fun t' => P3OrdinaryFront.eval_assoc st fin X t') t) s

/-- **The contract's main statement.** -/
theorem main_spec (hsg : ctx.block.rules.stateGas = none) (ht : tight s03 = true)
    {program regular ordinary tapeAt : Nat} {codeR codeO : ByteArray}
    (hr : regular < 2 ^ 256) (ho : ordinary < 2 ^ 256)
    (hcR : P3NativeRegular.prog.compile = .ok codeR)
    (hcO : (P3NativeOrdinary.prog tapeAt (plan s03)).compile = .ok codeO)
    {w : World} (hwR : (Jaune.State.get w.state (Nat.toU256 regular).toAddress).code = codeR)
    (hwO : (Jaune.State.get w.state (Nat.toU256 ordinary).toAddress).code = codeO)
    (hdR : getDelegatedCodeAddress codeR = none) (hdO : getDelegatedCodeAddress codeO = none)
    (hpR : ¬ ctx.block.rules.isPrecompile (Nat.toU256 regular).toAddress)
    (hpO : ¬ ctx.block.rules.isPrecompile (Nat.toU256 ordinary).toAddress) (M : Nat → UInt8) :
    EvmHoare P3Wide.fns ctx P3Wide.fns.size 0 (Line w M []) (fun _ => Closing w ctx.calldata program tapeAt codeO)
      (Ends (Closing w ctx.calldata program tapeAt codeO)) (P3NativeAir.profile true program regular ordinary 0).main := by
  have hR : HaltOk (Ends (Closing w ctx.calldata program tapeAt codeO)) := fun _ _ ⟨_, _, h⟩ => by cases h
  have hE : ∀ e, Ends (Closing w ctx.calldata program tapeAt codeO) (.error e) := fun _ ⟨_, _, h⟩ => by cases h
  have hRev : ∀ o, IsRevertOrHalt o → Ends (Closing w ctx.calldata program tapeAt codeO) o :=
    fun o h ⟨_, _, e⟩ => by subst e; exact h.elim
  have hfn : P3Wide.fns[0]? = some P3Wide.productFn := rfl
  have hrank : 0 < P3Wide.fns.size := by decide
  show EvmHoare _ _ _ _ _ _ _ (EvmDsl.seqList (P3AirPrefix.prefixS03 program ++
    [outerS03, innerS03, P3AirCommon.maskWeight 22 71, P3AirCommon.direct regular ordinary 1456 1456,
      P3AirCommon.finish 3168, _]))
  refine hoare_append (by simp [P3AirPrefix.prefixS03]) (by simp)
    (P3AirPrefix.prefix_spec hR hE hRev program M) ?_
  rintro t ⟨G0, hl0, hT0, hz0, hs0⟩
  refine hoare_seq (outer_spec hR hE hRev hfn hrank hz0 hs0 hT0) ?_ t hl0
  rintro t ⟨G1, hl1, hO⟩
  refine hoare_seq (inner_spec hR hE hfn hrank hO) ?_ t hl1
  rintro t ⟨G2, hl2, hI⟩
  refine hoare_seq (s03_masks hR hE hfn hrank hO hI) ?_ t hl2
  rintro t ⟨G3, hl3, hsig, hkept, hmask⟩
  refine tail_assoc (hoare_seq (P3AirInvoke.invoke_spec hR hE hRev hsg regular 0x1900 2 1456 hr
    (by decide) (by decide) (by decide) hwR hdR hpR) ?_) t hl3
  rintro t ⟨ctxR, sR, oR, xR, hcdR, hccR, hsR, hwsR, hrunR, hl4⟩
  have hxw : xR.world = w := (P3AirInvoke.run_world hcR regular_main regular_fns hccR hsR hrunR).trans hwsR
  rw [hxw] at hl4
  refine hoare_seq (P3AirInvoke.invoke_spec hR hE hRev hsg ordinary 0x1940 4 1456 ho
    (by decide) (by decide) (by decide) hwO hdO hpO) ?_ t hl4
  rintro t ⟨ctxO, sO, oO, xO, hcdO, hccO, hsO, hwsO, hrunO, hl5⟩
  have hcnt : 0x1900 + 64 * P3AirMaskTable.cnt (3 * 22 + 5) 0 = 0x2200 := by decide
  have hw1 : (word 1).length = 32 := word_length 1
  have hcd := child_calldata hO hI
  have eR : rd G3 0x1300 1456 = rd G2 0x1300 1456 :=
    rd_congr fun q q1 q2 => hkept q (by omega) (by omega) (by omega) (by omega)
  have eO : rd (upd (upd G3 0x1900 (oR.take 64)) 0x5e0 (word 1)) 0x1300 1456 = rd G3 0x1300 1456 :=
    rd_congr fun q q1 q2 => by rw [upd_apart _ _ _ (by rw [hw1]; omega), upd_apart _ _ _ (by omega)]
  rcases P3PaymentClosing.s03_closing (ctxR := ctxR) (ctxO := ctxO) ht gateBasis _ _ _ _ _
    (us_length _ _ _) (vs_length _ _ _) (pub_length _) (by rw [hcdR, eR]; exact hcd)
    (by rw [hcdO, eO, eR]; exact hcd) codeR codeO tapeAt hcR hccR hcO hccO sR sO hsR hsO oR oO xR xO
    hrunR hrunO with hcol | ⟨A, B, A', B', h1, h2, h3, h4⟩
  · exact hoare_const (.inl ⟨ctxO, sO, hccO, hwsO, hsO, hcol⟩) (fun _ => True) _ t trivial
  have t1 : oR.take 64 = word A ++ word B := by
    rw [h1, List.take_of_length_le (by simp [word_length])]
  have t2 : oO.take 64 = word A' ++ word B' := by
    rw [h2, List.take_of_length_le (by simp [word_length])]
  rw [t1] at hl5
  rw [t2] at hl5
  generalize hG4 : upd (upd G3 0x1900 (word A ++ word B)) 0x5e0 (word 1) = G4 at hl5
  generalize hG5 : upd (upd G4 0x1940 (word A' ++ word B')) 0x5e0 (word 1) = G5 at hl5
  have l2 : (word A ++ word B).length = 64 := by simp [word_length]
  have l3 : (word A' ++ word B').length = 64 := by simp [word_length]
  have k4 : ∀ q, (q < 0x1900 ∨ 0x1940 ≤ q) → (q < 0x5e0 ∨ 0x600 ≤ q) → G4 q = G3 q := fun q q1 q2 => by
    rw [← hG4, upd_apart _ _ _ (by rw [hw1]; omega), upd_apart _ _ _ (by rw [l2]; omega)]
  have k5 : ∀ q, (q < 0x1940 ∨ 0x1980 ≤ q) → (q < 0x5e0 ∨ 0x600 ≤ q) → G5 q = G4 q := fun q q1 q2 => by
    rw [← hG5, upd_apart _ _ _ (by rw [hw1]; omega), upd_apart _ _ _ (by rw [l3]; omega)]
  have k53 : ∀ q, (q < 0x5e0 ∨ 0x600 ≤ q) → (q < 0x1900 ∨ 0x1980 ≤ q) → G5 q = G3 q := fun q q1 q2 =>
    (k5 q (by omega) q1).trans (k4 q (by omega) q1)
  have hT5 : P3WideRead.Rows 0x2400 G5 := P3AirTranscript.rows_keep hI.hT fun q hq =>
    (k53 q (by omega) (by omega)).trans (hkept q (by omega) (by omega) (by omega) (by omega))
  have vA : val G5 0x1900 = A % 2 ^ 256 := by
    rw [val_congr fun q q1 q2 => k5 q (by omega) (by omega), ← hG4, val_far _ (.inr (by rw [hw1]; omega))]
    exact (val_pair G3 0x1900 A B).1
  have vB : val G5 0x1920 = B % 2 ^ 256 := by
    rw [val_congr fun q q1 q2 => k5 q (by omega) (by omega), ← hG4, val_far _ (.inr (by rw [hw1]; omega))]
    exact (val_pair G3 0x1900 A B).2
  have vA' : val G5 0x1940 = A' % 2 ^ 256 := by
    rw [← hG5, val_far _ (.inr (by rw [hw1]; omega))]
    exact (val_pair G4 0x1940 A' B').1
  have vB' : val G5 0x1960 = B' % 2 ^ 256 := by
    rw [← hG5, val_far _ (.inr (by rw [hw1]; omega))]
    exact (val_pair G4 0x1940 A' B').2
  have vM : val G5 0x620 = val G3 0x620 := val_congr fun q q1 q2 => k53 q (by omega) (by omega)
  have vS : val G5 0x480 = rep (sigIn (P3AirPrefix.salt 5) (P3AirPrefix.s0 ctx.calldata program) ctx.calldata) := by
    rw [val_congr fun q q1 q2 => k53 q (by omega) (by omega)]; exact hsig
  have vW : val G5 0x4a0 = rep (wtIn (P3AirPrefix.salt 5) (P3AirPrefix.s0 ctx.calldata program) ctx.calldata) := by
    rw [val_congr fun q q1 q2 => (k53 q (by omega) (by omega)).trans
      (hkept q (by omega) (by omega) (by omega) (by omega))]
    exact hI.cw
  have hC := (show val G5 0x1900 ^^^ val G5 0x1940 = A % 2 ^ 256 ^^^ A' % 2 ^ 256 by rw [vA, vA']).trans
    (xor_rep A A' _ h3)
  have hV := (show val G5 0x620 ^^^ (val G5 0x1920 ^^^ val G5 0x1960) =
    val G3 0x620 ^^^ (B % 2 ^ 256 ^^^ B' % 2 ^ 256) by rw [vM, vB, vB']).trans
    (xor_rep3 _ B B' (val_lt _ _) _ (by rw [hmask]; exact h4))
  refine hoare_seq (P3AirDirect.direct_finish hR hRev hfn hrank 3168 (by decide) hT5
    (P3AirTranscript.fld_limbs _ _) hC hV vS vW) ?_ t hl5
  rintro t ⟨G', -, heq⟩
  exact hoare_const (.inr heq) (fun _ => True) _ t trivial

/-- **The deployed S03 AIR verifier's closing check.** A frame of the compiled
`P3NativeAir.profile true program regular ordinary 0` that returns normally had its closing check
hold: `σ + W · C = V · y` with `C` the constant and `V` the weight extension of
`P3S03Program.system gateBasis (pub cd)` at the transcript's challenges (`Closing`), or a frame of the
ordinary evaluator's code in the world this frame started in fetched a second preimage of its tape.

Hypotheses and who discharges them:
* `hsg`: the chain's fork has no state gas (Sepolia and mainnet today);
* `ht`: `tight s03`, the ordinary tape's layout check, evaluated by the build (as for
  `P3PaymentClosing.s03_closing`);
* `hc`, `hCode`, `hEmpty`: the frame runs the compiled contract from an empty stack (any call);
* `hr`, `ho`, `hwR`, `hwO`, `hcR`, `hcO`: the deployment: the accounts at `regular` and `ordinary`
  hold the compiled round evaluator and the compiled ordinary interpreter (with its tape at
  `tapeAt`) in the world the frame starts in;
* `hdR`, `hdO`: neither compiled evaluator is a delegation designator (23 bytes beginning
  `0xef0100`), a fact of the compiled code;
* `hpR`, `hpO`: neither address is a precompile of the fork. -/
theorem closing (hsg : ctx.block.rules.stateGas = none) (ht : tight s03 = true)
    {program regular ordinary tapeAt : Nat} {code codeR codeO : ByteArray}
    (hc : (P3NativeAir.profile true program regular ordinary 0).compile = .ok code) (hCode : ctx.code = code)
    (frame : Frame.State) (hEmpty : frame.machine.stack = [])
    (hr : regular < 2 ^ 256) (ho : ordinary < 2 ^ 256)
    (hcR : P3NativeRegular.prog.compile = .ok codeR)
    (hcO : (P3NativeOrdinary.prog tapeAt (plan s03)).compile = .ok codeO)
    (hwR : (Jaune.State.get frame.world.state (Nat.toU256 regular).toAddress).code = codeR)
    (hwO : (Jaune.State.get frame.world.state (Nat.toU256 ordinary).toAddress).code = codeO)
    (hdR : getDelegatedCodeAddress codeR = none) (hdO : getDelegatedCodeAddress codeO = none)
    (hpR : ¬ ctx.block.rules.isPrecompile (Nat.toU256 regular).toAddress)
    (hpO : ¬ ctx.block.rules.isPrecompile (Nat.toU256 ordinary).toAddress)
    {out : Bytes} {x : Frame.State} (hrun : Frame.run ⟨0, ctx, frame⟩ = .ok (.finished out x)) :
    Closing frame.world ctx.calldata program tapeAt codeO := by
  have hobs : ∀ e₁ e₂, ExitObsEq e₁ e₂ → Ends (Closing frame.world ctx.calldata program tapeAt codeO) e₂ →
      Ends (Closing frame.world ctx.calldata program tapeAt codeO) e₁ := by
    rintro e₁ e₂ h h2 ⟨o, y, rfl⟩
    match e₂, h with
    | .ok (.finished _ _), _ => exact h2 ⟨_, _, rfl⟩
  exact Tactics.hoare_to_jaune_run hc hCode hobs (fun _ h _ => h)
    (main_spec hsg ht hr ho hcR hcO hwR hwO hdR hdO hpR hpO (mb frame.machine.memory)) frame hEmpty
    ⟨rfl, rfl, by rw [hEmpty]; rfl⟩ ⟨out, x, hrun⟩

end Main

#assert_std_axioms regular_main regular_fns main_spec closing

end Dreggference.Evm.P3AirS03End
