-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleWork
import PanZk.Zkvm.TransparentOpeningSig
import Dsig.Sheetpan.MachinePcs

/-! # The installed six rounds of MachinePcs.transpose

The physical lane number rotates by one bit in each round. Undo the
rotation and each group of three installed word rows implements one
masked exchange of TransparentOpeningSig. All three limbs use the same
lane permutation.
-/
namespace PanZk.Zkvm.CycleRenewPcsTranspose

open Dsig.Sheetpan CycleWork TransparentOpeningSig
open WordCompile (ShiftOp)

set_option autoImplicit false

def upper (j : Nat) : WTerm := { word := j, lane := .shift 32 }

def delta (j k m : Nat) : WRow :=
  { start := 192, count := 32,
    a := {terms := [upper j, { word := j, op := (ShiftOp.srl k.toUInt8).pack.toNat }]},
    b := {const := m}, c := {terms := [{word := j+8}]} }

def even (j k : Nat) : WRow :=
  { start := 192, count := 32,
    c := {terms := [{word := j}, {word := j+8, op := (ShiftOp.sll k.toUInt8).pack.toNat},
      {word := j+16, lane := .child (-192)}]} }

def odd (j : Nat) : WRow :=
  { start := 192, count := 32,
    c := {terms := [upper j, {word := j+8}, {word := j+16, lane := .child (-191)}]} }

def has (p : Piece) (x : WRow) :=
  p.words.any fun r => decide (r.seg = 0 ∧ r.wordVars = 12 ∧ x ∈ r.rows)

def stage (s : Nat) := stL.getD s (0,0)

def rows (p : Piece) :=
  (List.range 6).all fun s => (List.range 3).all fun t =>
    let j := 16*s+t
    let km := stage s
    has p (delta j km.1 km.2) && has p (even j km.1) && has p (odd j)

private theorem extract {p : Piece} {seg : Nat → Seg}
    (h : p.WordsHold ops seg) {r : WRow} (ok : has p r = true) : r.Holds ops 12 seg 0 := by
  simp only [has, List.any_eq_true, decide_eq_true_eq] at ok
  obtain ⟨a, ha, hs, hw, hr⟩ := ok
  have e := h a ha r hr
  rw [hs, hw] at e
  exact e

def readAt (w : Seg) (j i : Nat) := (w ((192+i)*4096+j)).toBitVec

private theorem pair {p : Piece} {seg : Nat → Seg} (h : p.WordsHold ops seg)
    (j k m i : Nat) (hi : i < 32) (hk : k < 64)
    (d : has p (delta j k m) = true) (l : has p (even j k) = true) (r : has p (odd j) = true) :
    let f := fun j i => readAt (seg 0) j i
    let x := f j i
    let y := f j (i+32)
    let mix := ((x >>> k) ^^^ y) &&& BitVec.ofNat 64 m
    f (j+16) (2*i) = x ^^^ (mix <<< k) ∧ f (j+16) (2*i+1) = y ^^^ mix := by
  have b : 192 ≤ 192+i := by omega
  have e : 192+i < 192+32 := by omega
  have hd := extract h d (192+i) b e
  have hl := extract h l (192+i) b e
  have hr := extract h r (192+i) b e
  have sh : LaneRef.resolve (.shift 32) (192+i) = 192+(i+32) := by
    simp only [LaneRef.resolve]; omega
  have cl : LaneRef.resolve (.child (-192)) (192+i) = 192+2*i := by
    simp only [LaneRef.resolve]; omega
  have cr : LaneRef.resolve (.child (-191)) (192+i) = 192+(2*i+1) := by
    simp only [LaneRef.resolve]; omega
  have same : LaneRef.resolve .same (192+i) = 192+i := rfl
  simp only [delta, even, odd, upper, WLin.eval, WRow.crossVal, List.foldl_cons, List.foldl_nil,
    sh, cl, cr, same, ops_zero, WorkSound.ofNat_zero, UInt64.zero_xor, UInt64.xor_zero,
    UInt64.zero_and, UInt64.xor_eq_zero_iff] at hd hl hr
  have dd := congrArg UInt64.toBitVec hd.symm
  have ll := congrArg UInt64.toBitVec hl.symm
  have rr := congrArg UInt64.toBitVec hr.symm
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, ops_pack, UInt64.toBitVec_ofBitVec,
    eval_srl _ k hk, TransparentOpeningFe.eval_sll _ k hk] at dd ll rr
  rw [BitVec.xor_comm] at dd
  rw [dd] at ll rr
  exact ⟨ll, rr⟩

/-- Logical row q at the end of stage s occupies this physical lane. -/
def rot (s q : Nat) := q % 2^(6-s) * 2^s + q / 2^(6-s)

private theorem schedule : ∀ s < 6, ∀ q < 64,
    (if q &&& (stage s).1 = 0 then
      rot s q < 32 ∧ rot s (q + (stage s).1) = rot s q + 32 ∧ rot (s+1) q = 2*rot s q
    else
      rot s (q - (stage s).1) < 32 ∧ rot s q = rot s (q - (stage s).1) + 32 ∧
      rot (s+1) q = 2*rot s (q - (stage s).1)+1) := by decide

private theorem rounds {p : Piece} {seg : Nat → Seg}
    (h : p.WordsHold ops seg) (ok : rows p = true) (t : Nat) (ht : t < 3)
    (s : Nat) (hs : s ≤ 6) (q : Nat) (hq : q < 64) :
    readAt (seg 0) (16*s+t) (rot s q) = stgN (readAt (seg 0) t) s q := by
  induction s generalizing q with
  | zero =>
    rw [show rot 0 q = q by unfold rot; omega, Nat.mul_zero, Nat.zero_add]
    rfl
  | succ s ih =>
    have ls : s < stL.length := by change s < 6; omega
    have st : stL[s] = stage s := by
      simp [stage, List.getD_eq_getElem?_getD, ls]
    have good := stL_ok _ (List.getElem_mem ls)
    rw [st] at good
    have small := good.2.2.2.2
    simp only [rows, List.all_eq_true, List.mem_range, Bool.and_eq_true] at ok
    have o := ok s hs t ht
    have e := pair h (16*s+t) (stage s).1 (stage s).2
    have sc := schedule s hs q hq
    rw [stgN_succ _ _ ls, st, stg, show 16*(s+1)+t = 16*s+t+16 by omega]
    by_cases hz : q &&& (stage s).1 = 0
    · rw [if_pos hz] at sc ⊢
      have lt := (good.2.2.1 q hq hz).1
      rw [← ih (by omega) q hq, ← ih (by omega) _ lt, sc.2.1, sc.2.2]
      exact (e _ sc.1 small o.1.1 o.1.2 o.2).1
    · rw [if_neg hz] at sc ⊢
      rw [← ih (by omega) q hq, ← ih (by omega) (q-(stage s).1) (by omega), sc.2.1, sc.2.2]
      exact (e _ sc.1 small o.1.1 o.1.2 o.2).2

theorem bit {p : Piece} {seg : Nat → Seg} (h : p.WordsHold ops seg) (ok : rows p = true)
    (t q u : Nat) (ht : t < 3) (hq : q < 64) (hu : u < 64) :
    (readAt (seg 0) (96+t) q).toNat.testBit u = (readAt (seg 0) t u).toNat.testBit q := by
  have e := rounds h ok t ht 6 (by decide) q hq
  rw [show rot 6 q = q by unfold rot; omega] at e
  change readAt (seg 0) (96+t) q = trS (readAt (seg 0) t) q at e
  rw [e]
  exact trS_bit _ _ _ hq hu

#guard rows (MachinePcs.template.piece (List.replicate 118 0))
#assert_std_axioms bit

end PanZk.Zkvm.CycleRenewPcsTranspose
