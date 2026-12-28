-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaPut

/-!
# Strict place order in four words

A place is eight 32-bit digits, least significant first. Rotate each
64-bit word by 32 to compare its low digit first. Compare word a first,
breaking ties with b, c and finally d. This is the order used by the
flagged puts, even when the first seven digits are equal.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.Keep

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState

set_option autoImplicit false

private def turn (w : Word) := w >>> 32 ||| w <<< 32

def placeRank (p : Dg) : Nat :=
  (((turn p.a).toNat * 2^64 + (turn p.b).toNat) * 2^64 + (turn p.c).toNat) * 2^64 + (turn p.d).toNat

set_option maxHeartbeats 1000000 in
theorem rank_eq (H : Comp) (k : Dg) : rank H k = placeRank (H Dg.zero k) := by
  unfold rank placeOf
  rw [dgOf_slotOf]
  generalize H Dg.zero k = p
  have digits (q : Nat) (w : Word) (small : q < 7)
      (lo : p.dig (w64 q) = w <<< 32 >>> 32)
      (hi : p.dig (w64 (q+1)) = w >>> 32 <<< 32 >>> 32) :
      digit q p.nat = w.toNat % 2^32 ∧ digit (q + 1) p.nat = w.toNat / 2^32 := by
    have a := p.dig_nat (w64 q) (by rw [w64_toNat (by omega)]; omega)
    have b := p.dig_nat (w64 (q+1)) (by rw [w64_toNat (by omega)]; omega)
    have fits : w.toNat / 2^32 < 2^32 := by have := w.isLt; omega
    rw [w64_toNat (by omega), lo, slot_shift] at a
    rw [w64_toNat (by omega), hi, slot_shift, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt fits] at b
    exact ⟨a.symm, b.symm⟩
  obtain ⟨d0, d1⟩ := digits 0 p.a (by decide) rfl rfl
  obtain ⟨d2, d3⟩ := digits 2 p.b (by decide) rfl rfl
  obtain ⟨d4, d5⟩ := digits 4 p.c (by decide) rfl rfl
  obtain ⟨d6, d7⟩ := digits 6 p.d (by decide) rfl rfl
  simp only [Nat.reduceAdd] at d1 d3 d5 d7
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, placeRank, turn,
    funnel, d0, d1, d2, d3, d4, d5, d6, d7]
  omega

private def precedes (a b : Word) (tie : Bool) : Bool :=
  decide ((turn a).toNat < (turn b).toNat) || (decide (turn a = turn b) && tie)

private theorem ordered (x y : Dg) :
    precedes x.a y.a (precedes x.b y.b (precedes x.c y.c (precedes x.d y.d false))) = true ↔
    placeRank x < placeRank y := by
  have := (turn x.a).isLt
  have := (turn x.b).isLt
  have := (turn x.c).isLt
  have := (turn x.d).isLt
  have := (turn y.a).isLt
  have := (turn y.b).isLt
  have := (turn y.c).isLt
  have := (turn y.d).isLt
  simp only [precedes, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ← BitVec.toNat_inj,
    Bool.false_eq_true, and_false, or_false, placeRank, Nat.reducePow] at *
  omega

private def turnM (w : W .u64) : SemM (W .u64) := do
  let top ← shrW w 32
  let low ← shlW w 32
  top ||w low

private def precedesM (x y : W .u64) (tie : W .mask) : SemM (W .mask) := do
  let a ← turnM x
  let b ← turnM y
  let smaller ← a <w b
  let same ← a === b
  let useTie ← same &&w tie
  smaller ||w useTie

def earlierM (x y : DW) : SemM (W .mask) := do
  let no ← x.d <w x.d
  let d ← precedesM x.d y.d no
  let c ← precedesM x.c y.c d
  let b ← precedesM x.b y.b c
  precedesM x.a y.a b

variable {mem : Heap} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask}
    {n : Nat} {es : ESt} {sp : SpongeRel}

private theorem turnM_bwp {x : W .u64} (h : x.id < n) :
    SemBWP mem sp CallOk V g true n es (turnM x) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = turn (V x.id)) := by
  unfold turnM
  bstep hi hh
  bstep lo hl
  refine (SemBWP.of_semWP (wp_orW (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, eq⟩
  exact ⟨by omega, by wlt, by rw [eq, hh, hl]; rfl⟩

private theorem precedesM_bwp {x y : W .u64} {t : W .mask} {tie : Bool}
    (hx : x.id < n) (hy : y.id < n) (ht : t.id < n) (bit : V t.id = maskOf tie) :
    SemBWP mem sp CallOk V g true n es (precedesM x y t)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = maskOf (precedes (V x.id) (V y.id) tie)) := by
  unfold precedesM
  bfrag turnM_bwp (by wlt) with a ha
  bfrag turnM_bwp (by wlt) with b hb
  bstep smaller lt
  bstep same eq
  bstep useTie use
  refine (SemBWP.of_semWP (wp_orW (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, out⟩
  refine ⟨by omega, by wlt, ?_⟩
  rw [out, use, eq, lt, ha, hb, bit]
  unfold precedes
  have mask (a b : Bool) : maskOf a &&& maskOf b = maskOf (a && b) := by cases a <;> cases b <;> decide
  rw [mask, maskOf_or_maskOf]

theorem earlierM_bwp {x y : DW} (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sp CallOk V g true n es (earlierM x y) (fun o n' _ =>
      n ≤ n' ∧ o.id < n' ∧ ((V o.id).getLsbD 0 = true ↔ placeRank (x.v V) < placeRank (y.v V))) := by
  obtain ⟨_, _, _, _⟩ := hx
  obtain ⟨_, _, _, _⟩ := hy
  unfold earlierM
  bstep no hn
  simp only [Nat.lt_irrefl, decide_false] at hn
  bfrag precedesM_bwp (by wlt) (by wlt) (by wlt) hn with d hd
  bfrag precedesM_bwp (by wlt) (by wlt) (by wlt) hd with c hc
  bfrag precedesM_bwp (by wlt) (by wlt) (by wlt) hc with b hb
  refine (precedesM_bwp (by wlt) (by wlt) (by wlt) hb).weaken ?_
  intro o _ _ _ ⟨_, _, out⟩
  exact ⟨by omega, by wlt, by rw [out, maskOf_getLsbD_zero]; exact ordered (x.v V) (y.v V)⟩

#guard placeRank ⟨0x100000000#64, 0, 0, 0⟩ < placeRank ⟨1, 0, 0, 0⟩
#guard placeRank ⟨0, 0, 0, 0x100000000#64⟩ < placeRank ⟨0, 0, 0, 0x200000000#64⟩

#assert_std_axioms rank_eq earlierM_bwp

end PanZk.Zkvm.SolanaSquared.Book.Keep
