-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3AirS03
import Dreggference.Evm.P3AirClosing

/-!
# The call data S03's AIR verifier hands its evaluators

`direct` calls each linked evaluator with the 1,456 bytes at `raw`. After `outer` and `inner`
those bytes are the 24-byte prefixes of the transcript's states for `u` (22), `v` (22), the share
selector and `γ`, then the statement's 352 bytes from call-data byte 0. Read as the evaluators
read them (`P3OrdinaryEvm.Calldata`), that is the list `u ++ v ++ [γ]` of the transcript's
challenges (`v` with the selector last) and the statement words.

* `pub cd`: the 44 statement words, eight little-endian bytes each from call-data byte 0;
* `us`, `vs`: the challenge lists; `child_calldata`.
-/

namespace Dreggference.Evm.P3AirS03Call
open Jaune Dreggference.Evm Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (rd)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideRead (Limbs)
open Dreggference.Evm.P3OrdinaryPublic (Le8)
open Dreggference.Evm.P3OrdinaryEvm (Calldata)
open Dreggference.Evm.P3AirTranscript
open Dreggference.Evm.P3AirS03
open Dreggference.Evm.P3AirOuter (sG)
open Dsig.Piop CommRingOps
set_option autoImplicit false

/-- The 44 statement words, eight little-endian bytes each from call-data byte 0. -/
def pub (cd : Bytes) : List (BitVec 64) := (List.range 44).map fun i => BitVec.ofNat 64 (le8 cd (8 * i))

section Lists
variable (z s cd : Bytes)

/-- The gate point `u`, the table point `v` with the selector last, and their call data. -/
def us : List F := (List.range 22).map (u z s cd)
def vs : List F := (List.range 22).map (v z s cd) ++ [sel z s cd]
def xs : List F := us z s cd ++ vs z s cd ++ [γ z s cd]

theorem us_length : (us z s cd).length = 22 := by simp [us]
theorem vs_length : (vs z s cd).length = 23 := by simp [vs]
theorem pub_length : (pub cd).length = 44 := by simp [pub]

end Lists

theorem rd_getD (G : Nat → UInt8) (a n j : Nat) (h : j < n) : (rd G a n).getD j 0 = G (a + j) := by
  simp [rd, List.getD_eq_getElem?_getD, h]

/-- A state prefix copied to `a + o` reads, inside the `n` bytes at `a`, as the state's challenge. -/
theorem limbs_copy {G : Nat → UInt8} {a n o : Nat} {st : Bytes} (ho : o + 24 ≤ n)
    (h : rd G (a + o) 24 = st.take 24) : Limbs (rd G a n) o (chal st) := by
  have e : fld (rd G a n) o = chal st := fld_congr fun i hi => by
    have t : (st.take 24).getD i 0 = st.getD i 0 := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [rd_getD _ _ _ _ (by omega), Nat.zero_add, ← t, ← h, rd_getD _ _ _ _ hi, Nat.add_assoc]
  rw [← e]; exact fld_limbs _ _

theorem getD_append_left {l l' : List F} {i : Nat} (h : i < l.length) : (l ++ l').getD i zero = l.getD i zero := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right {l l' : List F} {i : Nat} (h : l.length ≤ i) :
    (l ++ l').getD i zero = l'.getD (i - l.length) zero := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_map (f : Nat → F) {n i : Nat} (h : i < n) : ((List.range n).map f).getD i zero = f i := by
  rw [List.getD_eq_getElem?_getD]; simp [h]

/-- **The evaluators' call data**: after `inner`, the 1,456 bytes at `raw` are the challenges
`u ++ v ++ [γ]` and the statement words, as `P3OrdinaryEvm.Calldata` reads them. -/
theorem child_calldata {z s cd : Bytes} {M0 M G : Nat → UInt8} (ho : OuterOut z s cd M0 M)
    (hi : InnerOut z s cd M G) : Calldata (rd G 0x1300 1456) (xs z s cd) (pub cd) := by
  have hrawG : rd G (0x1300 + 1080) 24 = (sG z (s2 z s cd) cd 2016).take 24 := by
    rw [rd_congr fun q q1 q2 => hi.keep q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)]
    exact ho.rawG
  have hrawU : ∀ i, i < 22 → rd G (0x1300 + 24 * i) 24 =
      (P3AirRounds.uS z (s1 z s) cd 384 (i + 1)).take 24 := fun i hi' => by
    rw [rd_congr fun q q1 q2 => hi.keep q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)]
    exact ho.rawU i hi'
  refine ⟨fun i h => ?_, fun i h => ?_⟩
  · simp only [xs, List.length_append, us_length, vs_length, List.length_singleton] at h
    rcases Nat.lt_or_ge i 22 with h1 | h1
    · rw [xs, getD_append_left (by simp [us_length, vs_length]; omega), getD_append_left (by rw [us_length]; omega),
        us, getD_map _ h1]
      exact limbs_copy (by omega) (hrawU i h1)
    rcases Nat.lt_or_ge i 44 with h2 | h2
    · rw [xs, getD_append_left (by simp [us_length, vs_length]; omega), getD_append_right (by rw [us_length]; omega),
        us_length, vs, getD_append_left (by simp; omega), getD_map _ (by omega)]
      have e1 : rd G (0x1300 + 24 * i) 24 = (P3AirInner.vS z (s3 z s cd) cd 2112 (i - 22 + 1)).take 24 := by
        rw [show 0x1300 + 24 * i = 0x1300 + 528 + 24 * (i - 22) by omega]; exact hi.rawV (i - 22) (by omega)
      exact limbs_copy (by omega) e1
    rcases Nat.lt_or_ge i 45 with h3 | h3
    · have e0 : i - 22 - ((List.range 22).map (v z s cd)).length = 0 := by simp; omega
      rw [xs, getD_append_left (by simp [us_length, vs_length]; omega), getD_append_right (by rw [us_length]; omega),
        us_length, vs, getD_append_right (by simp; omega), e0]
      have e1 : rd G (0x1300 + 24 * i) 24 = (s3 z s cd).take 24 := by
        rw [show 0x1300 + 24 * i = 0x1300 + 1056 by omega]; exact hi.rawS
      exact limbs_copy (by omega) e1
    · have e0 : i - (us z s cd ++ vs z s cd).length = 0 := by simp [us_length, vs_length]; omega
      rw [xs, getD_append_right (by simp [us_length, vs_length]; omega), e0]
      have e1 : rd G (0x1300 + 24 * i) 24 = (sG z (s2 z s cd) cd 2016).take 24 := by
        rw [show 0x1300 + 24 * i = 0x1300 + 1080 by omega]; exact hrawG
      exact limbs_copy (by omega) e1
  · rw [pub_length] at h
    simp only [xs, List.length_append, us_length, vs_length, List.length_singleton]
    have e : ((pub cd).getD i 0#64).toNat = le8 cd (8 * i) := by
      rw [pub, List.getD_eq_getElem?_getD]
      simp [h, Nat.mod_eq_of_lt (le8_lt cd (8 * i))]
    rw [e]
    intro m hm
    rw [rd_getD _ _ _ _ (by omega), show 0x1300 + (24 * (22 + 23 + 1) + 8 * i + m) = 0x1300 + 1104 + (8 * i + m) by
      omega, ← rd_getD G (0x1300 + 1104) 352 (8 * i + m) (by omega), hi.rawP, List.getD_eq_getElem?_getD,
      P3OrdinaryPublic.sliceD_get cd 352 0 _ (by omega), Option.getD_some, Nat.zero_add]
    exact le8_spec cd (8 * i) m hm

#assert_std_axioms child_calldata

section Masks
open Jaune Dreggference.Evm.Straight
open Dreggference.Evm.ViewCall (HaltOk)
open Dreggference.Evm.Tactics (EvmHoare)
open Dreggference.Evm.P3WideTimes (word)
open Dreggference.Evm.P3WideField (rep)
open Dreggference.Evm.P3OrdinaryTape (tight s03 tape)
open Dreggference.Evm.P3OrdinaryEvm (Collides)
open Dreggference.Evm.P3OrdinaryProg (bs)
open Dreggference.Evm.P3MaskBasis (gateBasis)
open Dreggference.Evm.P3AirMaskWeight (Kept)
open Dsig.Piop.Twist (mle)
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World} {ctxR ctxO : CallContext}

/-- **The masks with the transcript's points**: after S03's `outer` and `inner`, `maskWeight 22 71`
leaves the masks' word, and for evaluator frames run on the 1,456 bytes at `raw` (each finishing
normally), the XOR of their first words is the constant of `system gateBasis (pub cd)` at
`u`, `γ`, `η`, and the masks' word XOR their second words its weight extension at the selector
and `v` (or the ordinary tape has an explicit Keccak collision). -/
theorem s03_masks (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (ht : tight s03 = true) {z s : Bytes} {M0 M G : Nat → UInt8}
    (ho : OuterOut z s ctx.calldata M0 M) (hi : InnerOut z s ctx.calldata M G)
    (hcdR : ctxR.calldata = rd G 0x1300 1456) (hcdO : ctxO.calldata = rd G 0x1300 1456)
    (codeR codeO : ByteArray) (addr : Nat)
    (hcR : P3NativeRegular.prog.compile = .ok codeR) (hCodeR : ctxR.code = codeR)
    (hcO : (P3NativeOrdinary.prog addr (P3OrdinaryTape.plan s03)).compile = .ok codeO) (hCodeO : ctxO.code = codeO)
    (sR sO : Frame.State) (hER : sR.machine.stack = []) (hEO : sO.machine.stack = [])
    (oR oO : Bytes) (xR xO : Frame.State)
    (hrunR : Frame.run ⟨0, ctxR, sR⟩ = .ok (.finished oR xR)) (hrunO : Frame.run ⟨0, ctxO, sO⟩ = .ok (.finished oO xO)) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun st => ∃ G', Line w G' [] st ∧ val G' 0x480 = rep (sigIn z s ctx.calldata) ∧ Kept 22 G G' ∧
        (Collides (bs (tape s03)) ∨ ∃ A B A' B' : Nat, oR = word A ++ word B ∧ oO = word A' ++ word B' ∧
          A ^^^ A' = rep ((P3S03Program.system gateBasis (pub ctx.calldata)).program.constant
            (us z s ctx.calldata) (γ z s ctx.calldata) (η z s ctx.calldata)) ∧
          val G' 0x620 ^^^ (B ^^^ B') =
            rep (mle (NativePaymentSound.dup ((P3S03Program.system gateBasis (pub ctx.calldata)).program.weight
              (us z s ctx.calldata) (γ z s ctx.calldata) (η z s ctx.calldata))).tab
              ((vs z s ctx.calldata).getD 22 zero :: (vs z s ctx.calldata).take 22)))) R
      (P3AirCommon.maskWeight 22 71) := by
  have hc := child_calldata ho hi
  have kk : ∀ q, 0x4c0 ≤ q → q < 0x500 → G q = M q := fun q q1 q2 =>
    hi.keep q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine P3AirClosing.s03_air_closing hR hE hfn hrank ht (us z s ctx.calldata) (vs z s ctx.calldata)
    (γ z s ctx.calldata) (η z s ctx.calldata) (sigIn z s ctx.calldata) (pub ctx.calldata)
    (us_length _ _ _) (vs_length _ _ _) (pub_length _) (by rw [hcdR]; exact hc) (by rw [hcdO]; exact hc)
    codeR codeO addr hcR hCodeR hcO hCodeO sR sO hER hEO oR oO xR xO hrunR hrunO (fun i hi' => ?_)
    (fun j hj => ?_) ?_ ?_ hi.cs
  · rw [hi.vv i hi', vs, List.take_left' (by simp), getD_map _ hi']
  · rw [val_congr fun q q1 q2 => hi.keep q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), ho.uu j hj, us, getD_map _ hj]
  · rw [val_congr fun q q1 q2 => kk q (by omega) (by omega)]; exact ho.gm
  · rw [val_congr fun q q1 q2 => kk q (by omega) (by omega)]; exact ho.et

#assert_std_axioms s03_masks

end Masks

end Dreggference.Evm.P3AirS03Call
