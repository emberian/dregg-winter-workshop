-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sheetpan.SigmaSound
import Dsig.Sheetpan.PathsSound
import PanZk.Zkvm.CycleFibers
import PanZk.Zkvm.TransparentOpeningSig

/-!
# A table's claim in a cycle key is the verifier's sigma

`table_sigma`: in a table that satisfies `Dsig.Sheetpan.Sigma.sigma`, the claim
cell is `sigma 320` of the packed rows of the 64 lane evaluations at alpha,
which is `BinPcsVerify.sigmaOf` of a proof with one claim. The six rounds of
the tape are the exchanges of `TransparentOpeningSig`, with lane numbers
rotated by one bit a round.
-/

namespace PanZk.Zkvm.CycleSigma

open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Spine (extBit packedRow packBits)
open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Sigma Dsig.Sheetpan.SigmaSound
open Dsig.Sheetpan.Fibers (srl sll)
open Dsig.Sheetpan.FibersSound (Shifts E el)
open Dsig.Sheetpan.PathsSound (wrow_sum)
open Dsig.Sheetpan.Forest (P)
open Dsig.Sheetpan.WeightSound (at')
open TransparentOpeningSig

set_option autoImplicit false

def stage (g : Nat) : Nat × Nat := stL.getD g (0, 0)

theorem stage_eq : ∀ g, g < 6 → stage g = (shift g, mask g) := by decide

/-- Logical row `q` after `g` rounds is this lane of its group. -/
def rot (g q : Nat) : Nat := q % 2 ^ (6 - g) * 2 ^ g + q / 2 ^ (6 - g)

theorem schedule : ∀ g < 6, ∀ q < 64,
    (if q &&& (stage g).1 = 0 then
      rot g q < 32 ∧ rot g (q + (stage g).1) = rot g q + 32 ∧ rot (g + 1) q = 2 * rot g q
    else
      rot g (q - (stage g).1) < 32 ∧ rot g q = rot g (q - (stage g).1) + 32 ∧
      rot (g + 1) q = 2 * rot g (q - (stage g).1) + 1) := by decide

section
variable {seg : Nat → Seg} {lv lanes base eta alphaWord high top : Nat}

/-- Word `t` of lane `i` of group `g`. -/
def tape (w : Seg) (g t i : Nat) : BitVec 64 := (w ((64 * g + i) * 32 + t)).toBitVec

theorem exchange (h : (sigma.piece [lv, lanes, base, eta, alphaWord, high, top]).WordsHold CycleWork.ops seg)
    (g t i : Nat) (hg : g < 6) (ht : t < 5) (hi : i < 32) :
    let x := tape (seg 1) g t i
    let y := tape (seg 1) g t (i + 32)
    let mix := ((x >>> shift g) ^^^ y) &&& BitVec.ofNat 64 (mask g)
    tape (seg 1) (g + 1) t (2 * i) = x ^^^ (mix <<< shift g) ∧ tape (seg 1) (g + 1) t (2 * i + 1) = y ^^^ mix := by
  generalize hps : [lv, lanes, base, eta, alphaWord, high, top] = ps at h
  have hops := CycleFibers.shifts
  have hr : ∀ r ∈ transposeRows, (r.inst ps []).Holds CycleWork.ops 5 seg 1 := fun r hr => by
    refine h (({ seg := 1, laneVars := 9, wordVars := 5, rows := ofList transposeRows } : TWRegion).inst ps [])
      (List.mem_filterMap.2 ⟨.word _, ?_, rfl⟩) _ (mem_ofList _ _ _ hr)
    simp only [sigma, Tmpl.piece, Many.eval, List.mem_append]
    exact .inl (mem_ofList _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  have mem : ∀ r ∈ [mixRow g t, evenRow g t, oddRow g t], r ∈ transposeRows := fun r hr =>
    List.mem_flatMap.2 ⟨g, List.mem_range.2 hg, List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, hr⟩⟩
  have hsh : shift g < 64 := by
    rcases show g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 by omega with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have b1 : 64 * g ≤ 64 * g + i := by omega
  have b2 : 64 * g + i < 64 * g + 32 := by omega
  have rm := wrow_sum (l := 64 * g + i) (hr _ (mem (mixRow g t) (by simp))) b1 b2
  have re := wrow_sum (l := 64 * g + i) (hr _ (mem (evenRow g t) (by simp))) b1 b2
  have ro := wrow_sum (l := 64 * g + i) (hr _ (mem (oddRow g t) (by simp))) b1 b2
  have up : ((TLane.shift 32 0).inst ps []).resolve (64 * g + i) = 64 * g + (i + 32) := by
    show (((64 * g + i : Nat) : Int) + (((32 : Nat) : Int) - ((0 : Nat) : Int))).toNat = _; omega
  have dn : ∀ side, ((TLane.child (.lit (64 * (g + 1) + side)) (.lit (2 * (64 * g)))).inst ps []).resolve (64 * g + i) =
      64 * (g + 1) + (2 * i + side) := fun side => by
    show (((2 * (64 * g + i) : Nat) : Int) + (((64 * (g + 1) + side : Nat) : Int) - ((2 * (64 * g) : Nat) : Int))).toNat = _
    omega
  have rm : ((0 ^^^ CycleWork.ops 0 (seg 1 (((TLane.shift 32 0).inst ps []).resolve (64 * g + i) * 2 ^ 5 + t))) ^^^
        CycleWork.ops (srl (shift g)) (seg 1 ((64 * g + i) * 2 ^ 5 + t))) &&& (UInt64.ofNat (mask g) ^^^ 0) =
      0 ^^^ CycleWork.ops 0 (seg 1 ((64 * g + i) * 2 ^ 5 + (t + 5))) := rm
  have re : 0 &&& (0 ^^^ 0) = ((0 ^^^ CycleWork.ops 0 (seg 1 ((64 * g + i) * 2 ^ 5 + t))) ^^^
      CycleWork.ops 0 (seg 1 (((TLane.child (.lit (64 * (g + 1) + 0)) (.lit (2 * (64 * g)))).inst ps []).resolve (64 * g + i) * 2 ^ 5 + t))) ^^^
      CycleWork.ops (sll (shift g)) (seg 1 ((64 * g + i) * 2 ^ 5 + (t + 5))) := re
  have ro : 0 &&& (0 ^^^ 0) = ((0 ^^^ CycleWork.ops 0 (seg 1 (((TLane.shift 32 0).inst ps []).resolve (64 * g + i) * 2 ^ 5 + t))) ^^^
      CycleWork.ops 0 (seg 1 (((TLane.child (.lit (64 * (g + 1) + 1)) (.lit (2 * (64 * g)))).inst ps []).resolve (64 * g + i) * 2 ^ 5 + t))) ^^^
      CycleWork.ops 0 (seg 1 ((64 * g + i) * 2 ^ 5 + (t + 5))) := ro
  rw [up, hops.id, hops.id, hops.srl _ _ hsh, UInt64.zero_xor, UInt64.xor_zero, UInt64.zero_xor] at rm
  rw [dn, hops.id, hops.id, hops.sll _ _ hsh, UInt64.zero_and, UInt64.zero_xor, ← rm] at re
  rw [up, dn, hops.id, hops.id, hops.id, UInt64.zero_and, UInt64.zero_xor, ← rm] at ro
  have re := congrArg UInt64.toBitVec re
  have ro := congrArg UInt64.toBitVec ro
  have mb : (UInt64.ofNat (mask g)).toBitVec = BitVec.ofNat 64 (mask g) := rfl
  have sb : (UInt64.ofNat (shift g)).toBitVec.toNat % 64 = shift g := by
    show shift g % 2 ^ 64 % 64 = shift g; omega
  have sr : ∀ a : UInt64, (a >>> UInt64.ofNat (shift g)).toBitVec = a.toBitVec >>> shift g := fun a => by
    apply BitVec.eq_of_toNat_eq
    show (a >>> UInt64.ofNat (shift g)).toNat = _
    rw [UInt64.toNat_shiftRight, BitVec.toNat_ushiftRight, UInt64.toNat_ofNat_of_lt' (show shift g < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt hsh]; rfl
  have sl : ∀ a : UInt64, (a <<< UInt64.ofNat (shift g)).toBitVec = a.toBitVec <<< shift g := fun a => by
    apply BitVec.eq_of_toNat_eq
    show (a <<< UInt64.ofNat (shift g)).toNat = _
    rw [UInt64.toNat_shiftLeft, BitVec.toNat_shiftLeft, UInt64.toNat_ofNat_of_lt' (show shift g < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt hsh]; rfl
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, sl, sr, mb] at re ro
  have z : (0 : UInt64).toBitVec = 0#64 := rfl
  rw [z] at re ro
  simp only [tape, show 2 ^ 5 = 32 from rfl, Nat.add_zero] at re ro ⊢
  rw [BitVec.xor_comm ((seg 1 ((64 * g + i) * 32 + t)).toBitVec >>> shift g)]
  constructor
  · have := congrArg (· ^^^ (seg 1 ((64 * (g + 1) + 2 * i) * 32 + t)).toBitVec) re
    simp only [BitVec.zero_xor] at this
    rw [this]
    generalize (seg 1 ((64 * (g + 1) + 2 * i) * 32 + t)).toBitVec = a
    generalize ((((seg 1 ((64 * g + (i + 32)) * 32 + t)).toBitVec ^^^ (seg 1 ((64 * g + i) * 32 + t)).toBitVec >>> shift g) &&&
      BitVec.ofNat 64 (mask g)) <<< shift g) = c
    generalize (seg 1 ((64 * g + i) * 32 + t)).toBitVec = b
    rw [BitVec.xor_assoc, BitVec.xor_comm c a, ← BitVec.xor_assoc, BitVec.xor_assoc b, BitVec.xor_self, BitVec.xor_zero]
  · have := congrArg (· ^^^ (seg 1 ((64 * (g + 1) + (2 * i + 1)) * 32 + t)).toBitVec) ro
    simp only [BitVec.zero_xor] at this
    rw [this]
    generalize (seg 1 ((64 * (g + 1) + (2 * i + 1)) * 32 + t)).toBitVec = a
    generalize ((seg 1 ((64 * g + (i + 32)) * 32 + t)).toBitVec ^^^ (seg 1 ((64 * g + i) * 32 + t)).toBitVec >>> shift g) &&&
      BitVec.ofNat 64 (mask g) = c
    generalize (seg 1 ((64 * g + (i + 32)) * 32 + t)).toBitVec = b
    rw [BitVec.xor_assoc, BitVec.xor_comm c a, ← BitVec.xor_assoc, BitVec.xor_assoc b, BitVec.xor_self, BitVec.xor_zero]

theorem rounds (h : (sigma.piece [lv, lanes, base, eta, alphaWord, high, top]).WordsHold CycleWork.ops seg)
    (t : Nat) (ht : t < 5) (g : Nat) (hg : g ≤ 6) (q : Nat) (hq : q < 64) :
    tape (seg 1) g t (rot g q) = stgN (tape (seg 1) 0 t) g q := by
  induction g generalizing q with
  | zero => rw [show rot 0 q = q by unfold rot; omega]; rfl
  | succ g ih =>
    have lg : g < stL.length := by change g < 6; omega
    have st : stL[g] = stage g := by simp [stage, List.getD_eq_getElem?_getD, lg]
    have good := stL_ok _ (List.getElem_mem lg)
    rw [st] at good
    have e := exchange h g t
    have sc := schedule g (by omega) q hq
    have hs := stage_eq g (by omega)
    rw [stgN_succ _ _ lg, st, stg]
    by_cases hz : q &&& (stage g).1 = 0
    · rw [if_pos hz] at sc ⊢
      have lt := (good.2.2.1 q hq hz).1
      rw [← ih (by omega) q hq, ← ih (by omega) _ lt, sc.2.1, sc.2.2, hs]
      exact (e _ (by omega) ht sc.1).1
    · rw [if_neg hz] at sc ⊢
      rw [← ih (by omega) q hq, ← ih (by omega) (q - (stage g).1) (by omega), sc.2.1, sc.2.2, hs]
      rw [hs] at sc
      exact (e _ (by omega) ht sc.1).2

/-- Lane evaluation `u`: five words of the data. -/
def laneAt (w : Seg) (lanes u : Nat) : E := at' w (lanes + u * 8)

/-- **A table's claim.** -/
theorem table_sigma (h : (sigma.piece [lv, lanes, base, eta, alphaWord, high, top]).Holds CyclePieces.reading seg)
    (hw : (sigma.piece [lv, lanes, base, eta, alphaWord, high, top]).WordsHold CycleWork.ops seg) :
    cell CyclePieces.reading 3 (seg 0) (base + 63) 6 =
      Dsig.Crypto.RingSwitchSubfield.sigma 320 (fun k => (ofLimb0 (packedRow (laneAt (seg 0) lanes) k) : E))
        (at' (seg 2) alphaWord) := by
  refine (sum_sound h).trans ?_
  have link : ∀ l : TLink, .link l ∈ [TItem.link lanesIn, .link wordsOut] →
      (l.inst [lv, lanes, base, eta, alphaWord, high, top] []).Holds seg := fun l hl =>
    h.2 _ (List.mem_filterMap.2 ⟨.link (l.inst _ []), by
      simp only [sigma, Tmpl.piece, Many.eval, List.mem_append]
      exact .inl (mem_ofList _ _ _ (List.mem_append_left [TItem.link alphaIn, _] hl)), rfl⟩)
  have five_mem : ∀ t, t < 5 → (t, t) ∈ five.eval pairInst [lv, lanes, base, eta, alphaWord, high, top] [] := fun t ht => by
    rw [five, eval_ofList, List.map_map]; exact List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩
  have hin : ∀ u, u < 64 → ∀ t, t < 5 → seg 1 (u * 32 + t) = seg 0 (lanes + u * 8 + t) := fun u hu t ht => by
    have : seg 0 (lanes + u * 2 ^ 3 + t) = seg 1 (0 + u * 2 ^ 5 + t) :=
      link lanesIn (List.mem_cons_self ..) u hu (t, t) (five_mem t ht)
    rw [Nat.zero_add] at this; exact this.symm
  have hout : ∀ q, q < 64 → ∀ t, t < 5 → seg 0 ((base + q) * 64 + 56 + t) = seg 1 ((384 + q) * 32 + t) := fun q hq t ht => by
    have : seg 1 (6 * 64 * 32 + q * 2 ^ 5 + t) = seg 0 (base * 64 + 56 + q * 2 ^ 6 + t) :=
      link wordsOut (List.mem_cons_of_mem _ (List.mem_cons_self ..)) q hq (t, t) (five_mem t ht)
    rw [show (base + q) * 64 + 56 + t = base * 64 + 56 + q * 2 ^ 6 + t by omega, ← this]; congr 1; omega
  have key : ∀ k, k < 320 → packed (seg 0) base k = packedRow (laneAt (seg 0) lanes) k := by
    intro k hk
    apply GF2_64.ext
    apply Nat.eq_of_testBit_eq
    intro u
    have hq : k % 64 < 64 := Nat.mod_lt _ (by decide)
    have ht : k / 64 < 5 := by omega
    have r := rounds hw (k / 64) ht 6 (Nat.le_refl _) (k % 64) hq
    rw [show rot 6 (k % 64) = k % 64 by unfold rot; omega] at r
    have left : (packed (seg 0) base k).val = (tape (seg 1) 6 (k / 64) (k % 64)).toNat := by
      rw [packed, el, hout _ hq _ ht]
      show (seg 1 ((384 + k % 64) * 32 + k / 64)).toNat % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (UInt64.toNat_lt _)
    rw [left, r]
    show (trS (tape (seg 1) 0 (k / 64)) (k % 64)).getLsbD u = (packBits 64 fun u => extBit (laneAt (seg 0) lanes u) k).testBit u
    rw [Dsig.Spine.packBits_testBit]
    by_cases hu : u < 64
    · rw [trS_bit _ _ _ hq hu]
      simp only [hu, decide_true, Bool.true_and]
      have word : tape (seg 1) 0 (k / 64) u = (seg 0 (lanes + u * 8 + k / 64)).toBitVec := by
        rw [tape, Nat.mul_zero, Nat.zero_add, hin u hu _ ht]
      have limb : ∀ t, t < 5 → (Dsig.BinField.coeff (laneAt (seg 0) lanes u).1 t).val = (seg 0 (lanes + u * 8 + t)).toNat := by
        intro t ht
        have m : ∀ x : UInt64, (GF2_64.ofNat x.toNat).val = x.toNat := fun x => Nat.mod_eq_of_lt x.toNat_lt
        rcases show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega with rfl | rfl | rfl | rfl | rfl <;> exact m _
      rw [word]
      show (seg 0 (lanes + u * 8 + k / 64)).toNat.testBit (k % 64) = _
      rw [extBit, limb _ ht]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [hu]
  have congr : ∀ n (f g : Nat → E), (∀ k, k < n → f k = g k) →
      Dsig.Crypto.RingSwitchSubfield.cl n f = Dsig.Crypto.RingSwitchSubfield.cl n g := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro f g h
      show f 0 :: _ = g 0 :: _
      rw [h 0 (by omega)]
      exact congrArg _ (ih _ _ fun k hk => h (k + 1) (by omega))
  rw [Dsig.Crypto.RingSwitchSubfield.sigma, Dsig.Crypto.RingSwitchSubfield.sigma,
    congr 320 _ (fun k => (ofLimb0 (packedRow (laneAt (seg 0) lanes) k) : E)) fun k hk => by rw [key k hk]]

#assert_std_axioms table_sigma

end

end PanZk.Zkvm.CycleSigma
