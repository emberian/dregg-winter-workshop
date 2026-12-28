import Dsig.Sheetpan.FiberReading

/-!
# `Dsig.Sheetpan.SelectSound`: the addressed symbol of a fiber

`select_symbol`: on every table that satisfies `Fibers.select`, the slot that
the piece compares the stage `st + 1` fiber with holds the symbol at the low
bits of the draw's place in the tree of stage `st`.
-/

namespace Dsig.Sheetpan.FibersSound

open Lean.Grind
open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Spine.BinPcsVerify (twBases twiddle point foldPair foldFiber foldFiberGo Subspaces mulG)
open Dsig.Spine.BinPcsVerifyEval (mulG_eq ofLimb0_mul ofLimb0_add ofLimb0_one)
open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Fibers
open Dsig.Sheetpan.Forest (P lin)
open Dsig.Sheetpan.ForestSound (tsum lin_eval limbs_zero)
open Dsig.Sheetpan.FoldCoset (G bits low row f f_add)

set_option autoImplicit false

attribute [local instance] instE

/-- The low `b + 1` bits are the low `b` bits and bit `b`. -/
theorem mod_succ (x b : Nat) : x % 2 ^ (b + 1) = (if x.testBit b then 1 else 0) * 2 ^ b + x % 2 ^ b := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  rcases show x / 2 ^ b % 2 = 0 ∨ x / 2 ^ b % 2 = 1 by omega with e | e <;> simp [e]
  omega

section select
variable {ops : Nat → UInt64 → UInt64} {seg : Nat → Seg} {s : Sched} {draws out sel : Nat}

/-- The slot that symbol 0 is compared with after the last address bit. -/
def target (out st : Nat) : Nat := if st = 0 then out else foldAt st

/-- The rows of `select` for the fiber of stage `st + 1` on lane `q`. -/
structure SelectRows (s : Sched) (w : Seg) (R : UInt64) (out q st : Nat) : Prop where
  bit : ∀ b, b < s.depth (st + 1) → w (q * 2 ^ 11 + (8 * bitsAt s st + b)) = (R >>> UInt64.ofNat b) &&& 1
  choose : ∀ b, b < s.depth (st + 1) → ∀ i, i < 2 ^ (s.depth (st + 1) - b - 1) →
    cell reading 8 w q (if b + 1 = s.depth (st + 1) then target out st else nodeAt s st (b + 1) i) =
      ofLimb0 (el (w (q * 2 ^ 11 + (8 * bitsAt s st + b)))) *
        (cell reading 8 w q (nodeAt s st b (2 * i)) + cell reading 8 w q (nodeAt s st b (2 * i + 1))) +
      cell reading 8 w q (nodeAt s st b (2 * i))

theorem select_rows (hops : Shifts ops) (hg : Good s) (h2 : sel < 2) (hs : s = .of sel)
    (hw : (select.piece [draws, out, sel]).WordsHold ops seg)
    (h : (select.piece [draws, out, sel]).Holds reading seg) (q : Nat) (hq : q < draws) (st : Nat) (hst : st < 2) :
    SelectRows s (seg 1) (seg 0 (q * 32 + (1 + st))) out q st := by
  subst hs
  generalize hs : Sched.of sel = s at *
  have hp : (select.piece [draws, out, sel]).items = (selectItems s).map (TItem.inst [draws, out, sel] []) := by
    subst hs
    simp only [select, Tmpl.piece]
    rw [bySched_eval _ _ _ _ _ (by exact h2), eval_ofList]; rfl
  have hW := word_holds hp hw (List.mem_cons_self ..)
  have hF := (region_holds hp h (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
  have small : s.depth (st + 1) ≤ 13 := by
    have := hg.small
    rcases show st = 0 ∨ st = 1 by omega with rfl | rfl <;>
      simp only [Sched.steps, Sched.start, Sched.depth] at this ⊢ <;> omega
  refine ⟨fun b hb => ?_, fun b hb i hi => ?_⟩
  · have r := hW _ (mem_ofList _ _ _ (List.mem_flatMap.2 ⟨st, List.mem_range.2 hst, List.mem_map_of_mem
      (f := addressRow s st) (List.mem_range.2 hb)⟩)) q (Nat.zero_le _) (by simpa [addressRow, TWRow.inst, Ex.eval, P] using hq)
    simp only [addressRow, TWRow.inst, wlin_eval, wt, List.foldl_cons, List.foldl_nil, WRow.crossVal, Option.map_some,
      TCross.inst, TLane.inst, LaneRef.resolve, Ex.eval, hops.id, hops.srl b _ (by omega)] at r
    have r := UInt64.xor_eq_zero_iff.1 r
    have e : seg 0 ((0 + (q - 0)) * 2 ^ 5 + (1 + st)) = seg 0 (q * 32 + (1 + st)) := by
      rw [Nat.sub_zero, Nat.zero_add]
    have r' : (UInt64.ofNat 1 &&& (UInt64.ofNat 0 ^^^ (seg 0 ((0 + (q - 0)) * 2 ^ 5 + (1 + st)) >>> UInt64.ofNat b))) =
      UInt64.ofNat 0 ^^^ seg 1 (q * 2 ^ 11 + (8 * bitsAt s st + b)) := r
    rw [e, show UInt64.ofNat 0 = 0 from rfl, UInt64.zero_xor, UInt64.zero_xor, UInt64.and_comm] at r'
    exact r'.symm
  · have r := row_sum (l := q) (hF _ (mem_ofList _ _ _ (List.mem_flatMap.2 ⟨st, List.mem_range.2 hst,
      List.mem_flatMap.2 ⟨b, List.mem_range.2 hb, List.mem_map_of_mem (f := chooseRow s st b)
        (List.mem_range.2 hi)⟩⟩))) (Nat.zero_le _) (by simpa [Ex.eval, P] using hq)
    have e : (if b + 1 = s.depth (st + 1) then (if st = 0 then P 1 else Ex.lit (foldAt st))
        else Ex.lit (nodeAt s st (b + 1) i)).eval [draws, out, sel] [] =
        if b + 1 = s.depth (st + 1) then target out st else nodeAt s st (b + 1) i := by
      split
      · simp only [target]; split <;> rfl
      · rfl
    simp only [tsum_cons, tsum_nil, eval_word, eval_slot, e, k0] at r
    have r' : cell reading 8 (seg 1) q (nodeAt s st b (2 * i)) + (cell reading 8 (seg 1) q
          (if b + 1 = s.depth (st + 1) then target out st else nodeAt s st (b + 1) i) + 0) + 0 =
        (ofLimb0 (el (seg 1 (q * 2 ^ 11 + (8 * bitsAt s st + b)))) + 0 + 0) *
          (cell reading 8 (seg 1) q (nodeAt s st b (2 * i)) + (cell reading 8 (seg 1) q (nodeAt s st b (2 * i + 1)) + 0) + 0) := r
    have := self_add (cell reading 8 (seg 1) q (nodeAt s st b (2 * i)))
    grind

/-- **The addressed symbol.** The slot `select` compares the stage `st + 1`
    fiber with holds the symbol at the low bits of the route's word `1 + st`,
    the draw's place in the tree of stage `st`. -/
theorem select_symbol (hg : Good s) {w : Seg} {R : UInt64} {q st : Nat} (hst : st < 2)
    (h : SelectRows s w R out q st) :
    cell reading 8 w q (target out st) =
      cell reading 8 w q (fiberAt (st + 1) + R.toNat % 2 ^ s.depth (st + 1)) := by
  have hk := hg.pos (st + 1) (by omega)
  have small : s.depth (st + 1) ≤ 13 := by
    have := hg.small
    rcases show st = 0 ∨ st = 1 by omega with rfl | rfl <;>
      simp only [Sched.steps, Sched.start, Sched.depth] at this ⊢ <;> omega
  have step : ∀ b, b < s.depth (st + 1) → ∀ i, i < 2 ^ (s.depth (st + 1) - b - 1) →
      cell reading 8 w q (if b + 1 = s.depth (st + 1) then target out st else nodeAt s st (b + 1) i) =
        cell reading 8 w q (nodeAt s st b (2 * i + if R.toNat.testBit b then 1 else 0)) := by
    intro b hb i hi
    have bit : el ((R >>> UInt64.ofNat b) &&& 1) = if R.toNat.testBit b then 1 else 0 := by
      rw [el, UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' (show b < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show b < 64 by omega), show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod,
        FoldCoset.ofNat_bit, Nat.testBit_shiftRight, Nat.add_zero]
    rw [h.choose b hb i hi, h.bit b hb, bit]
    have := self_add (cell reading 8 w q (nodeAt s st b (2 * i)))
    split
    · rw [up_one]; grind
    · rw [up_zero, Nat.add_zero]; grind
  have nodes : ∀ b, b < s.depth (st + 1) → ∀ i, i < 2 ^ (s.depth (st + 1) - b) →
      cell reading 8 w q (nodeAt s st b i) = cell reading 8 w q (fiberAt (st + 1) + (i * 2 ^ b + R.toNat % 2 ^ b)) := by
    intro b
    induction b with
    | zero => intro _ i _; simp [nodeAt, Nat.mod_one]
    | succ b ih =>
      intro hb i hi
      have := step b (by omega) i (by rw [show s.depth (st + 1) - b - 1 = s.depth (st + 1) - (b + 1) by omega]; exact hi)
      rw [if_neg (by omega)] at this
      rw [this, ih (by omega) _ (by
        rw [show s.depth (st + 1) - b = s.depth (st + 1) - (b + 1) + 1 by omega, Nat.pow_succ]; split <;> omega)]
      congr 2
      rw [mod_succ, Nat.add_mul, Nat.pow_succ, ← Nat.add_assoc]
      congr 2; grind
  obtain ⟨b, hb⟩ : ∃ b, s.depth (st + 1) = b + 1 := ⟨s.depth (st + 1) - 1, by omega⟩
  have := step b (by omega) 0 (Nat.two_pow_pos _)
  rw [if_pos (by omega)] at this
  rw [this, nodes b (by omega) _ (by rw [show s.depth (st + 1) - b = 1 by omega]; split <;> decide), hb]
  congr 2
  rw [mod_succ, Nat.mul_zero, Nat.zero_add]

end select

#assert_std_axioms select_rows select_symbol

end Dsig.Sheetpan.FibersSound
