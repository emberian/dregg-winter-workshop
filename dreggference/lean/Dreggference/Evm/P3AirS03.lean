-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3AirInner

/-!
# The S03 AIR verifier's transcript, from its state to the masks

`P3NativeAir.profile true …` runs, after its prefix, `outer true` and `inner true`: 22 squeezes of
the gate-equality point `r`, 22 gate rounds (packets from call-data byte 384), the endpoint words
at 2016, `γ` and `η`, the share selector's linear packet at 2088, 22 wiring rounds (packets from
2112) and the statement's copy to `raw + 1104`. This module states what they leave, every value a
function of the call data, the nine domain bytes `z` below the state and the state `s` the
prefix leaves:

* `r i`, `u i`, `γ`, `η`, `sel`, `v i`: the challenges (`chal` of the transcript's states);
* `sigOut`, `sigIn`, `wtIn`: the claim after `outer`, and the claim and weight after `inner`;
* `outer_spec`, `inner_spec` for the contract's own statements `outerS03`, `innerS03`.

Partial correctness: any exceptional halt is allowed; a failed guard reverts.
-/

namespace Dreggference.Evm.P3AirS03
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd rd_upd_same)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken IsRevertOrHalt)
open Dreggference.Evm.P3WideTimes (word word_length rd_upd_apart rd_upd_word times_tail scratch scratch_frame)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt rep_add product_rep)
open Dreggference.Evm.P3WideRead (hp hq Rows readV_eq)
open Dreggference.Evm.P3WideLine (hoare_and')
open Dreggference.Evm.P3AirMaskTable (small_mod big)
open Dreggference.Evm.P3OrdinaryNibble (up_apart)
open Dreggference.Evm.P3OrdinaryFront (ap32)
open Dreggference.Evm.P3AirTranscript
open Dreggference.Evm.P3AirChallenges (rS C1 chalBody chal_loop)
open Dreggference.Evm.P3AirRounds (uS uC sigU wtU U2 roundBody rounds_loop Start)
open Dreggference.Evm.P3AirOuter (sigO sG sE Tail tail tail_spec)
open Dreggference.Evm.P3AirInner (vS vC sigV wtV V2 wireBody wire_loop)
open Dsig.Piop CommRingOps
set_option autoImplicit false

/-! ## The values -/

section Values
variable (z s cd : Bytes)

/-- The state after the 22 squeezes of `r`. -/
def s1 : Bytes := rS z s 22
def r (i : Nat) : F := chal (rS z s (i + 1))
def u (i : Nat) : F := uC z (s1 z s) cd 384 i
/-- The state after the gate rounds. -/
def s2 : Bytes := uS z (s1 z s) cd 384 22
def γ : F := chal (sG z (s2 z s cd) cd 2016)
def η : F := chal (sE z (s2 z s cd) cd 2016)
/-- The claim after `outer`. -/
def sigOut : F := sigO (sigU z (s1 z s) cd 384 22) (wtU z (s1 z s) cd 384 (r z s) 22) (fld cd 2016)
  (fld cd 2040) (fld cd 2064) (γ z s cd) (η z s cd)
/-- The state after the selector's packet. -/
def s3 : Bytes := hashB (z ++ sE z (s2 z s cd) cd 2016 ++ cd.sliceD 2088 24 0)
def sel : F := chal (s3 z s cd)
def v (i : Nat) : F := vC z (s3 z s cd) cd 2112 i
/-- The claim and the weight after `inner`. -/
def sigIn : F := sigV z (s3 z s cd) cd 2112 (add (fld cd 2088) (mul (sel z s cd) (sigOut z s cd))) 22
def wtIn : F := wtV z (s3 z s cd) cd 2112 (sel z s cd) 22

end Values

/-! ## `outer` -/

open Dreggference.Evm.P3AirCommon in
/-- The S03 contract's `outer true`. -/
def outerS03 : EvmStmt :=
  .seq (loop 22 chalBody) (.seq (put wt (c 1)) (.seq (put sigma (c 0)) (.seq (put pos (c 384))
    (.seq (loop 22 roundBody) (EvmDsl.seqList (tail 2016 1080))))))

/-- What `outer` leaves. -/
structure OuterOut (z s cd : Bytes) (M G : Nat → UInt8) : Prop where
  hz : rd G 0x7f7 9 = z
  hT : Rows 0x2400 G
  st : rd G 0x800 32 = sE z (s2 z s cd) cd 2016
  uu : ∀ i, i < 22 → val G (0xd00 + 32 * i) = rep (u z s cd i)
  rawU : ∀ i, i < 22 → rd G (0x1300 + 24 * i) 24 = (uS z (s1 z s) cd 384 (i + 1)).take 24
  rawG : rd G (0x1300 + 1080) 24 = (sG z (s2 z s cd) cd 2016).take 24
  gm : val G 0x4c0 = rep (γ z s cd)
  et : val G 0x4e0 = rep (η z s cd)
  cs : val G 0x480 = rep (sigOut z s cd)
  keep : ∀ q, 0x1000 ≤ q → (q < 0x1300 ∨ 0x1300 + 528 ≤ q) → (q < 0x1300 + 1080 ∨ 0x1300 + 1104 ≤ q) →
    G q = M q

section Outer
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem put_run (cd : Bytes) (G : Nat → UInt8) (dst k : Nat) (hd : dst < 2 ^ 64) (hk : k < 2 ^ 64) :
    prun cd (P3AirCommon.put dst (P3AirCommon.c k)) (G, []) = some (upd G dst (word k), []) := by
  simp only [P3AirCommon.put, P3AirCommon.c, EvmDsl.mstore, EvmDsl.seqList, prun, prun_pushNat,
    Option.bind_some, P3OrdinaryProg.pstep_mstore, small_mod hd, small_mod hk]

/-- **S03's `outer`**: from memory holding the domain bytes `z` below the state, the state `s` and
the byte tables, it leaves `u`, `γ`, `η`, the claim `sigOut`, the copied states and the state for
`inner`. -/
theorem outer_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hRev : ∀ o, IsRevertOrHalt o → R o)
    (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank) {z s : Bytes} {M : Nat → UInt8}
    (hz : rd M 0x7f7 9 = z) (hs : rd M 0x800 32 = s) (hT : Rows 0x2400 M) :
    EvmHoare fns ctx rank hidden (Line w M [])
      (fun t => ∃ G, Line w G [] t ∧ OuterOut z s ctx.calldata M G) R outerS03 := by
  refine hoare_seq (chal_loop hR hE (by decide) hz hs hT) (P3OrdinaryRun.hoare_ex fun G1 => hoare_and' fun h1 => ?_)
  have k1 : ∀ q, 96 ≤ q → (q < 0x400 ∨ 0x420 ≤ q) → (q < 0x800 ∨ 0x820 ≤ q) → (q < 0xa00 ∨ 0xd00 ≤ q) →
      G1 q = M q := fun q _ q1 q2 q3 => h1.keep q q1 q2 (by omega)
  -- `wt ← 1`, `sigma ← 0`, `pos ← 384`
  refine hp hR (put_run ctx.calldata G1 0x4a0 1 (by decide) (by decide)) (hp hR (put_run ctx.calldata _ 0x480 0
    (by decide) (by decide)) (hp hR (put_run ctx.calldata _ 0x420 384 (by decide) (by decide)) ?_))
  generalize hG2 : upd (upd (upd G1 0x4a0 (word 1)) 0x480 (word 0)) 0x420 (word 384) = G2
  have k2 : ∀ q, (q < 0x420 ∨ 0x440 ≤ q) → (q < 0x480 ∨ 0x4c0 ≤ q) → G2 q = G1 q := fun q q1 q2 => by
    rw [← hG2, up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega)]
  have k21 : ∀ q, 96 ≤ q → (q < 0x400 ∨ 0x4c0 ≤ q) → (q < 0x800 ∨ 0x820 ≤ q) → (q < 0xa00 ∨ 0xd00 ≤ q) →
      G2 q = M q := fun q q0 q1 q2 q3 => (k2 q (by omega) (by omega)).trans (k1 q q0 (by omega) q2 q3)
  have hS : Start 22 z (r z s) G2 := by
    refine ⟨?_, rows_keep hT fun q hq => k21 q (by omega) (by omega) (by omega) (by omega), fun i hi => ?_,
      by decide⟩
    · rw [rd_congr fun q q1 q2 => k21 q (by omega) (by omega) (by omega) (by omega)]; exact hz
    · rw [val_congr fun q q1 q2 => k2 q (by omega) (by omega)]; exact h1.rr i hi
  refine hoare_seq (rounds_loop hR hE hRev hfn hrank hS (p0 := 384) (s := s1 z s) (by decide)
    (by rw [← hG2]; exact val_word _ _ (by decide))
    (by rw [rd_congr fun q q1 q2 => k2 q (by omega) (by omega)]; exact h1.st)
    (by rw [← hG2, ap32 _ _ _ _ (by omega)]; exact val_word _ _ (by decide))
    (by rw [← hG2, ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega)]; exact val_word _ _ (by decide)))
    (P3OrdinaryRun.hoare_ex fun G3 => hoare_and' fun h3 => ?_)
  have k3 : ∀ q, 96 ≤ q → P3AirRounds.Out 22 q → G3 q = G2 q := h3.keep
  have T3 : Rows 0x2400 G3 := rows_keep hS.hT fun q hq => k3 q (by omega) ⟨by omega, by omega, by omega, by omega⟩
  refine hoare_weaken (fun _ h => h) (fun t ⟨G4, ht, h4⟩ => ⟨G4, ht, ?_⟩) (fun _ h => h)
    (tail_spec hR hfn hrank (q0 := 2016) (X := 1080) (z := z) (by decide) (by decide)
      (by rw [rd_congr fun q q1 q2 => k3 q (by omega) ⟨by omega, by omega, by omega, by omega⟩]; exact hS.hz)
      T3 h3.st h3.cs h3.cw)
  have k4 := h4.keep
  have k43 : ∀ q, 96 ≤ q → (q < 0x400 ∨ 0x600 ≤ q) → (q < 0x800 ∨ 0x8a0 ≤ q) → (q < 0xd00 ∨ 0xd00 + 32 * 22 ≤ q) →
      (q < 0x1300 ∨ 0x1300 + 528 ≤ q) → (q < 0x1300 + 1080 ∨ 0x1300 + 1104 ≤ q) → G4 q = G3 q :=
    fun q q0 q1 q2 q3 q4 q5 => k4 q q0 (by omega) (by omega) (by omega) q2 (by omega)
  refine ⟨?_, rows_keep T3 fun q hq => k4 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    h4.st, fun i hi => ?_, fun i hi => ?_, h4.raw, h4.gm, h4.et, h4.cs, fun q q0 q1 q2 => ?_⟩
  · rw [rd_congr fun q q1 q2 => (k4 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (k3 q (by omega) ⟨by omega, by omega, by omega, by omega⟩)]
    exact hS.hz
  · rw [val_congr fun q q1 q2 => k4 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h3.uu i hi
  · rw [rd_congr fun q q1 q2 => k4 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h3.raw i hi
  · rw [k4 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      k3 q (by omega) ⟨by omega, by omega, by omega, by omega⟩, k21 q (by omega) (by omega) (by omega) (by omega)]

end Outer

/-! ## `inner` -/

open Dreggference.Evm.P3AirCommon in
/-- The S03 contract's `inner true`. -/
def innerS03 : EvmStmt := EvmDsl.seqList [
  absorbS (c 2088) (c 24), EvmDsl.mcopy (c (raw + 1056)) (c state) (c 24), squeeze t,
  put (P3AirCommon.v + 704) (g t), put wt (g t),
  put sigma (EvmDsl.eXor (readF (c 2088)) (times (g t) (g sigma))),
  put pos (c 2112), put bytes (c 48),
  loop 22 (wireBody 528),
  EvmDsl.calldataCopy (c (raw + 1104)) (c 0) (c 352)]

/-- What `inner` leaves. -/
structure InnerOut (z s cd : Bytes) (M G : Nat → UInt8) : Prop where
  hT : Rows 0x2400 G
  vv : ∀ i, i < 22 → val G (0x1000 + 32 * i) = rep (v z s cd i)
  sl : val G 0x12c0 = rep (sel z s cd)
  cs : val G 0x480 = rep (sigIn z s cd)
  cw : val G 0x4a0 = rep (wtIn z s cd)
  rawV : ∀ i, i < 22 → rd G (0x1300 + 528 + 24 * i) 24 = (vS z (s3 z s cd) cd 2112 (i + 1)).take 24
  rawS : rd G (0x1300 + 1056) 24 = (s3 z s cd).take 24
  rawP : rd G (0x1300 + 1104) 352 = cd.sliceD 0 352 0
  keep : ∀ q, 96 ≤ q → (q < 0x400 ∨ 0x4c0 ≤ q) → (q < 0x500 ∨ 0x580 ≤ q) → (q < 0x800 ∨ 0x850 ≤ q) →
    (q < 0x1000 ∨ 0x12e0 ≤ q) → (q < 0x1300 + 528 ∨ 0x1300 + 1080 ≤ q) →
    (q < 0x1300 + 1104 ∨ 0x1300 + 1456 ≤ q) → G q = M q

section Inner
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem ld_run (cd : Bytes) (G : Nat → UInt8) (a : Nat) (ha : a < 2 ^ 64) :
    prun cd (P3AirCommon.g a) (G, []) = some (G, [val G a]) := by
  simp only [P3AirCommon.g, P3AirCommon.c, EvmDsl.eMload, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some,
    P3OrdinaryProg.pstep_mload, small_mod ha]

theorem store_run (cd : Bytes) (G : Nat → UInt8) (dst a : Nat) (hd : dst < 2 ^ 64) (ha : a < 2 ^ 64) :
    prun cd (P3AirCommon.put dst (P3AirCommon.g a)) (G, []) = some (upd G dst (word (val G a)), []) := by
  simp only [P3AirCommon.put, EvmDsl.mstore, EvmDsl.seqList, prun, ld_run cd G a ha, Option.bind_some,
    P3AirCommon.c, prun_pushNat, P3OrdinaryProg.pstep_mstore, small_mod hd]

/-- **S03's `inner`**: after `outer`, it leaves the selector, `v`, the claim `sigIn`, the weight
`wtIn`, the copied states and the statement for the evaluators. -/
theorem inner_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) {z s : Bytes} {M0 M : Nat → UInt8} (h : OuterOut z s ctx.calldata M0 M) :
    EvmHoare fns ctx rank hidden (Line w M [])
      (fun t => ∃ G, Line w G [] t ∧ InnerOut z s ctx.calldata M G) R innerS03 := by
  -- the selector's packet
  have e1 := absorb_run ctx.calldata M (pure_c ctx.calldata M (n := 2088) (by decide))
    (pure_c ctx.calldata M (n := 24) (by decide)) (by decide)
  rw [h.hz, h.st] at e1
  obtain ⟨G1, hG1, e1⟩ : ∃ G1, G1 = upd (upd M 0x820 (ctx.calldata.sliceD 2088 24 0)) 0x800
      (s3 z s ctx.calldata) ∧ prun ctx.calldata (absorbS (P3AirCommon.c 2088) (P3AirCommon.c 24)) (M, []) =
        some (G1, []) := ⟨_, rfl, e1⟩
  have hl1 : (s3 z s ctx.calldata).length = 32 := hashB_length _
  have k1 : ∀ q, (q < 0x800 ∨ 0x838 ≤ q) → G1 q = M q := fun q hq => by
    rw [hG1, P3OrdinaryRun.upd_apart _ _ _ (by rw [hl1]; omega),
      P3OrdinaryRun.upd_apart _ _ _ (by rw [sliceD_length]; omega)]
  have s1' : rd G1 0x800 32 = s3 z s ctx.calldata := by rw [hG1, ← hl1, rd_upd_same]
  obtain ⟨G2, hG2, e2⟩ : ∃ G2, G2 = upd G1 (0x1300 + 1056) (rd G1 0x800 24) ∧
      prun ctx.calldata (EvmDsl.mcopy (P3AirCommon.c (P3AirCommon.raw + 1056)) (P3AirCommon.c P3AirCommon.state)
        (P3AirCommon.c 24)) (G1, []) = some (G2, []) := ⟨_, rfl, P3AirOuter.mcopy_run ctx.calldata G1 1056 (by decide)⟩
  have k2 : ∀ q, (q < 0x1300 + 1056 ∨ 0x1300 + 1080 ≤ q) → G2 q = G1 q := fun q hq => by
    rw [hG2, P3OrdinaryRun.upd_apart _ _ _ (by rw [rd_length]; exact hq)]
  have r2 : rd G2 (0x1300 + 1056) 24 = (s3 z s ctx.calldata).take 24 := by
    have e := rd_upd_same G1 (0x1300 + 1056) (rd G1 0x800 24)
    rw [rd_length] at e
    rw [hG2, e, P3AirRounds.rd24, s1']
  have s2' : rd G2 0x800 32 = s3 z s ctx.calldata := by rw [rd_congr fun q q1 q2 => k2 q (by omega)]; exact s1'
  have T2 : Rows 0x2400 G2 := rows_keep h.hT fun q hq => (k2 q (by omega)).trans (k1 q (by omega))
  have e3 := squeeze_run ctx.calldata G2 T2 (dst := 0x460) (by decide)
  rw [s2'] at e3
  -- `v + 704 ← sel`, `wt ← sel`
  generalize hG3 : upd G2 0x460 (word (rep (chal (s3 z s ctx.calldata)))) = G3 at e3
  have t3 : val G3 0x460 = rep (sel z s ctx.calldata) := by rw [← hG3]; exact val_word _ _ (rep_lt _)
  have e4 := store_run ctx.calldata G3 0x12c0 0x460 (by decide) (by decide)
  have e5 := store_run ctx.calldata (upd G3 0x12c0 (word (val G3 0x460))) 0x4a0 0x460 (by decide) (by decide)
  rw [ap32 _ _ _ _ (by omega), t3] at e5
  rw [t3] at e4
  refine hp hR e1 (hp hR e2 (hp hR e3 (hp hR e4 (hp hR e5 ?_))))
  generalize hG5 : upd (upd G3 0x12c0 (word (rep (sel z s ctx.calldata)))) 0x4a0
    (word (rep (sel z s ctx.calldata))) = G5
  have k53 : ∀ q, (q < 0x12c0 ∨ 0x12e0 ≤ q) → (q < 0x4a0 ∨ 0x4c0 ≤ q) → G5 q = G3 q := fun q q1 q2 => by
    rw [← hG5, up_apart _ _ _ _ q2, up_apart _ _ _ _ q1]
  have k50 : ∀ q, (q < 0x12c0 ∨ 0x12e0 ≤ q) → (q < 0x460 ∨ 0x480 ≤ q) → (q < 0x4a0 ∨ 0x4c0 ≤ q) →
      (q < 0x800 ∨ 0x838 ≤ q) → (q < 0x1300 + 1056 ∨ 0x1300 + 1080 ≤ q) → G5 q = M q :=
    fun q q1 q2 q3 q4 q5 => by
      rw [k53 q q1 q3, ← hG3, up_apart _ _ _ _ q2, k2 q q5, k1 q q4]
  have t5 : val G5 0x460 = rep (sel z s ctx.calldata) := by
    rw [val_congr fun r r1 r2 => k53 r (by omega) (by omega), t3]
  have sg5 : val G5 0x480 = rep (sigOut z s ctx.calldata) := by
    rw [val_congr fun r r1 r2 => k50 r (by omega) (by omega) (by omega) (by omega) (by omega), h.cs]
  have T5 : Rows 0x2400 G5 := rows_keep h.hT fun q hq => k50 q (by omega) (by omega) (by omega) (by omega) (by omega)
  -- `sigma ← f + sel σ`
  have eX := ld_run ctx.calldata G5 0x460 (by decide)
  have eY := Dreggference.Evm.P3AirRead.prun_extend ctx.calldata [val G5 0x460] _ (ld_run ctx.calldata G5 0x480
    (by decide))
  rw [t5] at eX
  rw [t5, sg5] at eY
  have eF := P3AirOuter.putF_run ctx.calldata
  show EvmHoare _ _ _ _ _ _ _ (.seq (.seq (.seq (.seq (P3AirCommon.g P3AirCommon.t) (.seq (P3AirCommon.g P3AirCommon.sigma)
    (EvmDsl.seqList [EvmDsl.pushNat 32, .prim (.coreOp 0x52), EvmDsl.pushNat 0, .prim (.coreOp 0x52), .callFn 0,
      EvmDsl.eMload (EvmDsl.pushNat 64)])))
    (.seq (P3AirCommon.readF (P3AirCommon.c 2088)) (.prim (.coreOp 0x18))))
    (.seq (EvmDsl.pushNat 0x480) (.prim (.coreOp 0x52)))) _)
  have e0 : prun ctx.calldata (EvmDsl.eCalldataLoad (P3AirCommon.c 2088)) (scratch G5 (rep (sel z s ctx.calldata))
      (rep (sigOut z s ctx.calldata)), []) = some (scratch G5 (rep (sel z s ctx.calldata))
      (rep (sigOut z s ctx.calldata)), [P3OrdinaryPublic.cdw ctx.calldata 2088]) := by
    simp only [P3AirCommon.c, EvmDsl.eCalldataLoad, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some,
      small_mod (show 2088 < 2 ^ 64 by decide)]; rfl
  have TS : Rows 0x2400 (scratch G5 (rep (sel z s ctx.calldata)) (rep (sigOut z s ctx.calldata))) :=
    rows_keep T5 fun q hq => scratch_frame _ _ _ _ (by omega)
  have eR := P3AirFinish.readF_src ctx.calldata _ e0
  rw [readV_eq (T := 0x2400) (by decide) TS (fld_limbs ctx.calldata 2088)] at eR
  have eR' := Dreggference.Evm.P3AirRead.prun_extend ctx.calldata
    [rep (mul (sel z s ctx.calldata) (sigOut z s ctx.calldata))] _ eR
  simp only [List.cons_append, List.nil_append] at eY eR'
  generalize hS5 : scratch G5 (rep (sel z s ctx.calldata)) (rep (sigOut z s ctx.calldata)) = S5 at eR' TS
  have hB : EvmHoare fns ctx rank hidden (Line w G5 [])
      (Line w S5 [rep (mul (sel z s ctx.calldata) (sigOut z s ctx.calldata))]) R
      (.seq (P3AirCommon.g P3AirCommon.t) (.seq (P3AirCommon.g P3AirCommon.sigma)
        (EvmDsl.seqList [EvmDsl.pushNat 32, .prim (.coreOp 0x52), EvmDsl.pushNat 0, .prim (.coreOp 0x52), .callFn 0,
          EvmDsl.eMload (EvmDsl.pushNat 64)]))) := by
    have tt := times_tail (fns := fns) (ctx := ctx) (hidden := hidden) (w := w) hR hfn hrank (F := G5)
      (rep_lt (sel z s ctx.calldata)) (rep_lt (sigOut z s ctx.calldata)) []
    rw [product_rep, hS5] at tt
    exact hp hR eX (hp hR eY tt)
  have eXor : pstep ctx.calldata (.coreOp 0x18) (S5, [rep (fld ctx.calldata 2088),
      rep (mul (sel z s ctx.calldata) (sigOut z s ctx.calldata))]) =
      some (S5, [rep (add (fld ctx.calldata 2088) (mul (sel z s ctx.calldata) (sigOut z s ctx.calldata)))]) := by
    rw [P3AirMaskTable.pstep_xor, rep_add]
  refine hoare_seq (hoare_seq (hoare_seq hB (hp hR eR' (prun_sound hR (.prim (.coreOp 0x18)) eXor)))
    (prun_sound hR _ (P3AirAdvance.store_run ctx.calldata S5 0x480 _ (by decide)))) ?_
  -- `pos ← 2112`, `bytes ← 48`
  refine hp hR (put_run ctx.calldata _ 0x420 2112 (by decide) (by decide))
    (hp hR (put_run ctx.calldata _ 0x440 48 (by decide) (by decide)) ?_)
  generalize hG7 : upd (upd (upd S5 0x480 (word (rep (add (fld ctx.calldata 2088)
    (mul (sel z s ctx.calldata) (sigOut z s ctx.calldata)))))) 0x420 (word 2112)) 0x440 (word 48) = G7
  have k75 : ∀ q, 96 ≤ q → (q < 0x420 ∨ 0x460 ≤ q) → (q < 0x480 ∨ 0x4a0 ≤ q) → G7 q = G5 q := fun q q0 q1 q2 => by
    rw [← hG7, up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega), ← hS5,
      scratch_frame _ _ _ _ q0]
  have k73 : ∀ q, 96 ≤ q → (q < 0x420 ∨ 0x460 ≤ q) → (q < 0x480 ∨ 0x4c0 ≤ q) → (q < 0x12c0 ∨ 0x12e0 ≤ q) →
      G7 q = G3 q := fun q q0 q1 q2 q3 => (k75 q q0 q1 (by omega)).trans (k53 q q3 (by omega))
  have k72 : ∀ q, 96 ≤ q → (q < 0x420 ∨ 0x4c0 ≤ q) → (q < 0x12c0 ∨ 0x12e0 ≤ q) → G7 q = G2 q := fun q q0 q1 q2 =>
    by rw [k73 q q0 (by omega) (by omega) q2, ← hG3, up_apart _ _ _ _ (by omega)]
  have k70 : ∀ q, 96 ≤ q → (q < 0x420 ∨ 0x4c0 ≤ q) → (q < 0x800 ∨ 0x838 ≤ q) → (q < 0x12c0 ∨ 0x12e0 ≤ q) →
      (q < 0x1300 + 1056 ∨ 0x1300 + 1080 ≤ q) → G7 q = M q := fun q q0 q1 q2 q3 q4 =>
    (k72 q q0 q1 q3).trans ((k2 q q4).trans (k1 q q2))
  have T7 : Rows 0x2400 G7 := rows_keep h.hT fun q hq => k70 q (by omega) (by omega) (by omega) (by omega) (by omega)
  have z7 : rd G7 0x7f7 9 = z := by
    rw [rd_congr fun q q1 q2 => k70 q (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.hz
  have s7 : rd G7 0x800 32 = s3 z s ctx.calldata := by
    rw [rd_congr fun q q1 q2 => k72 q (by omega) (by omega) (by omega)]; exact s2'
  have p7 : val G7 0x420 = 2112 := by rw [← hG7, ap32 _ _ _ _ (by omega)]; exact val_word _ _ (by decide)
  have b7 : val G7 0x440 = 48 := by rw [← hG7]; exact val_word _ _ (by decide)
  have g7 : val G7 0x480 = rep (add (fld ctx.calldata 2088) (mul (sel z s ctx.calldata) (sigOut z s ctx.calldata))) := by
    rw [← hG7, ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega)]; exact val_word _ _ (rep_lt _)
  have w7 : val G7 0x4a0 = rep (sel z s ctx.calldata) := by
    rw [val_congr fun r r1 r2 => k75 r (by omega) (by omega) (by omega), ← hG5]; exact val_word _ _ (rep_lt _)
  have sl7 : val G7 0x12c0 = rep (sel z s ctx.calldata) := by
    rw [val_congr fun r r1 r2 => k75 r (by omega) (by omega) (by omega), ← hG5, ap32 _ _ _ _ (by omega)]
    exact val_word _ _ (rep_lt _)
  -- the wiring rounds
  refine hoare_seq (wire_loop hR hE hfn hrank (n := 22) (p1 := 2112) (Y := 528) z7 T7 (by decide) (by decide)
    (by decide) p7 b7 s7 g7 w7) (P3OrdinaryRun.hoare_ex fun G8 => hoare_and' fun h8 => ?_)
  -- the statement's copy
  have e9 : prun ctx.calldata (EvmDsl.calldataCopy (P3AirCommon.c (P3AirCommon.raw + 1104)) (P3AirCommon.c 0)
      (P3AirCommon.c 352)) (G8, []) = some (upd G8 (0x1300 + 1104) (ctx.calldata.sliceD 0 352 0), []) := by
    simp only [EvmDsl.calldataCopy, EvmDsl.seqList, P3AirCommon.c, P3AirCommon.raw, prun, prun_pushNat,
      Option.bind_some, pstep_cdcopy, small_mod (show 0x1300 + 1104 < 2 ^ 64 by decide),
      small_mod (show 352 < 2 ^ 64 by decide), small_mod (show 0 < 2 ^ 64 by decide)]
  refine hq hR e9 fun t ht => ⟨_, ht, ?_⟩
  have k98 : ∀ q, (q < 0x1300 + 1104 ∨ 0x1300 + 1456 ≤ q) →
      upd G8 (0x1300 + 1104) (ctx.calldata.sliceD 0 352 0) q = G8 q := fun q hq =>
    P3OrdinaryRun.upd_apart _ _ _ (by rw [sliceD_length]; omega)
  have k87 : ∀ q, 96 ≤ q → P3AirInner.Out 528 22 q → G8 q = G7 q := h8.keep
  refine ⟨rows_keep T7 fun q hq => (k98 q (by omega)).trans (k87 q (by omega)
      ⟨by omega, by omega, by omega, by omega, by omega⟩), fun i hi => ?_, ?_, ?_, ?_, fun i hi => ?_, ?_, ?_,
    fun q q0 q1 q2 q3 q4 q5 q6 => ?_⟩
  · rw [val_congr fun r r1 r2 => k98 r (by omega)]; exact h8.vv i hi
  · rw [val_congr fun r r1 r2 => (k98 r (by omega)).trans (k87 r (by omega)
      ⟨by omega, by omega, by omega, by omega, by omega⟩)]
    exact sl7
  · rw [val_congr fun r r1 r2 => k98 r (by omega)]; exact h8.cs
  · rw [val_congr fun r r1 r2 => k98 r (by omega)]; exact h8.cw
  · rw [rd_congr fun r r1 r2 => k98 r (by omega)]; exact h8.raw i hi
  · rw [rd_congr fun r r1 r2 => (k98 r (by omega)).trans ((k87 r (by omega)
      ⟨by omega, by omega, by omega, by omega, by omega⟩).trans (k72 r (by omega) (by omega) (by omega)))]
    exact r2
  · have e := rd_upd_same G8 (0x1300 + 1104) (ctx.calldata.sliceD 0 352 0)
    rw [sliceD_length] at e
    exact e
  · rw [k98 q q6, k87 q q0 ⟨q1, q2, q3, by omega, by omega⟩, k70 q q0 (by omega) (by omega) (by omega) (by omega)]

end Inner

#assert_std_axioms outer_spec inner_spec

end Dreggference.Evm.P3AirS03
