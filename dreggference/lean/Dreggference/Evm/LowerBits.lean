-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.LowerWord
import PanZk.Zkvm.Word256Bits

/-!
# The EVM's bit operations as word circuits

Each lowering takes the amount or index first and the value second (the order of `Op2.fn`) and
states its result as `Holds` of Jaune's own word function, for every witness that satisfies the
emitted rows. The gadgets are those of `PanZk.Zkvm.Word256Bits`; their row counts for EVM words:

| lowering | rows |
|---|---|
| `shlK`, `shrK` | none on bare-word or constant limbs (one per other limb read) |
| `sarK` | as `shrK` |
| `shlL`, `shrL`, `sarL` | 48 |
| `byteK` | 0 or 1 |
| `byteL` | 16 |
| `signextendK` | 0 or 1 |
| `signextendL` | 53 |
| `sltL`, `sgtL` | 4 |
| `clzL` | 21 |

(plus one row for each limb read as a word that is neither a constant nor a bare word). No
lowering publishes a word.
-/

namespace Dreggference.Evm.Sym
open Jaune
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256
set_option autoImplicit false

theorem width_four {xs : List SlabLin} (h : xs.length = 4) : 64 * xs.length = 256 := by
  rw [h]

/-! ## Shifts -/

theorem shiftNat_sar_eq (x : U256) (s : Nat) :
    shiftNat .sar 256 x.toNat s = (U256.arithmeticShiftRight x s).toNat := by
  rw [U256.toNat_arithmeticShiftRight]
  have hx := U256.toNat_lt x
  have hneg : x.isNegative = x.toNat.testBit 255 := by
    rw [testBit_top (L := 256) (by decide) hx]
    simp only [Nat.reduceSub]
    by_cases h : 2 ^ 255 ≤ x.toNat
    · rw [decide_eq_true h]; exact (U256.isNegative_eq_true_iff x).mpr h
    · rw [decide_eq_false h]
      cases hh : x.isNegative
      · rfl
      · exact absurd ((U256.isNegative_eq_true_iff x).mp hh) h
  have hy : x.toNat >>> s < 2 ^ (256 - s) := by
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
  unfold shiftNat
  rw [hneg]
  simp only [Nat.reduceSub]
  split
  · rw [Nat.or_comm, Nat.two_pow_sub_two_pow_or (by omega)
      (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.mod_eq_of_lt hy, Nat.add_comm]
  · rw [Nat.or_zero]

/-- `SHL`: the value `xs` shifted left by the value of `as`. 48 rows. -/
def shlL (as xs : List SlabLin) : SlabM (List SlabLin) := shiftVarW .shl 8 as xs

@[simp] theorem shlL_pubIoRev (as xs : List SlabLin) (s : SlabSt) :
    ((shlL as xs).run s).2.pubIoRev = s.pubIoRev := by simp [shlL]

theorem shlL_sound (w : Nat → BitVec 64) (a x : U256) (as xs : List SlabLin)
    (_ha : Holds w as a) (hx : Holds w xs x) :
    SlabSound w (shlL as xs) (fun r => Holds w r (x <<< a.toNat)) := by
  apply (shiftVarW_sound w .shl (by decide) as xs (by rw [hx.1]; try decide)
    (by rw [hx.1]; try decide)).weaken
  intro r ⟨hl, hv⟩
  refine ⟨by rw [hl, hx.1], ?_⟩
  rw [hv, width_four hx.1, hx.2, _ha.2, U256.toNat_shiftLeft]; rfl

/-- `SHR`: the value `xs` shifted right by the value of `as`. 48 rows. -/
def shrL (as xs : List SlabLin) : SlabM (List SlabLin) := shiftVarW .shr 8 as xs

@[simp] theorem shrL_pubIoRev (as xs : List SlabLin) (s : SlabSt) :
    ((shrL as xs).run s).2.pubIoRev = s.pubIoRev := by simp [shrL]

theorem shrL_sound (w : Nat → BitVec 64) (a x : U256) (as xs : List SlabLin)
    (ha : Holds w as a) (hx : Holds w xs x) :
    SlabSound w (shrL as xs) (fun r => Holds w r (x >>> a.toNat)) := by
  apply (shiftVarW_sound w .shr (by decide) as xs (by rw [hx.1]; try decide)
    (by rw [hx.1]; try decide)).weaken
  intro r ⟨hl, hv⟩
  refine ⟨by rw [hl, hx.1], ?_⟩
  rw [hv, width_four hx.1, hx.2, ha.2, U256.toNat_shiftRight]; rfl

/-- `SAR`: the value `xs` shifted right by the value of `as`, the sign filled in. 48 rows. -/
def sarL (as xs : List SlabLin) : SlabM (List SlabLin) := shiftVarW .sar 8 as xs

@[simp] theorem sarL_pubIoRev (as xs : List SlabLin) (s : SlabSt) :
    ((sarL as xs).run s).2.pubIoRev = s.pubIoRev := by simp [sarL]

theorem sarL_sound (w : Nat → BitVec 64) (a x : U256) (as xs : List SlabLin)
    (ha : Holds w as a) (hx : Holds w xs x) :
    SlabSound w (sarL as xs) (fun r => Holds w r (U256.arithmeticShiftRight x a.toNat)) := by
  apply (shiftVarW_sound w .sar (by decide) as xs (by rw [hx.1]; try decide)
    (by rw [hx.1]; try decide)).weaken
  intro r ⟨hl, hv⟩
  refine ⟨by rw [hl, hx.1], ?_⟩
  rw [hv, width_four hx.1, hx.2, ha.2, shiftNat_sar_eq]

/-- `SHL` by the literal `n`: wiring. -/
def shlK (n : Nat) (xs : List SlabLin) : SlabM (List SlabLin) :=
  shiftLitW .shl (Nat.toU256 n).toNat xs

@[simp] theorem shlK_pubIoRev (n : Nat) (xs : List SlabLin) (s : SlabSt) :
    ((shlK n xs).run s).2.pubIoRev = s.pubIoRev := by simp [shlK]

theorem shlK_sound (w : Nat → BitVec 64) (n : Nat) (x : U256) (xs : List SlabLin)
    (hx : Holds w xs x) :
    SlabSound w (shlK n xs) (fun r => Holds w r (x <<< (Nat.toU256 n).toNat)) := by
  apply (shiftLitW_sound w .shl _ xs (by rw [hx.1]; try decide)).weaken
  intro r ⟨hl, hv⟩
  refine ⟨by rw [hl, hx.1], ?_⟩
  rw [hv, width_four hx.1, hx.2, U256.toNat_shiftLeft]; rfl

/-- `SHR` by the literal `n`: wiring. -/
def shrK (n : Nat) (xs : List SlabLin) : SlabM (List SlabLin) :=
  shiftLitW .shr (Nat.toU256 n).toNat xs

@[simp] theorem shrK_pubIoRev (n : Nat) (xs : List SlabLin) (s : SlabSt) :
    ((shrK n xs).run s).2.pubIoRev = s.pubIoRev := by simp [shrK]

theorem shrK_sound (w : Nat → BitVec 64) (n : Nat) (x : U256) (xs : List SlabLin)
    (hx : Holds w xs x) :
    SlabSound w (shrK n xs) (fun r => Holds w r (x >>> (Nat.toU256 n).toNat)) := by
  apply (shiftLitW_sound w .shr _ xs (by rw [hx.1]; try decide)).weaken
  intro r ⟨hl, hv⟩
  refine ⟨by rw [hl, hx.1], ?_⟩
  rw [hv, width_four hx.1, hx.2, U256.toNat_shiftRight]; rfl

/-- `SAR` by the literal `n`: wiring. -/
def sarK (n : Nat) (xs : List SlabLin) : SlabM (List SlabLin) :=
  shiftLitW .sar (Nat.toU256 n).toNat xs

@[simp] theorem sarK_pubIoRev (n : Nat) (xs : List SlabLin) (s : SlabSt) :
    ((sarK n xs).run s).2.pubIoRev = s.pubIoRev := by simp [sarK]

theorem sarK_sound (w : Nat → BitVec 64) (n : Nat) (x : U256) (xs : List SlabLin)
    (hx : Holds w xs x) :
    SlabSound w (sarK n xs)
      (fun r => Holds w r (U256.arithmeticShiftRight x (Nat.toU256 n).toNat)) := by
  apply (shiftLitW_sound w .sar _ xs (by rw [hx.1]; try decide)).weaken
  intro r ⟨hl, hv⟩
  refine ⟨by rw [hl, hx.1], ?_⟩
  rw [hv, width_four hx.1, hx.2, shiftNat_sar_eq]

/-! ## `BYTE` -/

/-- `BYTE`: byte `a` of `xs` from the most significant end. 16 rows. -/
def byteL (as xs : List SlabLin) : SlabM (List SlabLin) := byteVarW as xs

@[simp] theorem byteL_pubIoRev (as xs : List SlabLin) (s : SlabSt) :
    ((byteL as xs).run s).2.pubIoRev = s.pubIoRev := by simp [byteL]

theorem byteL_sound (w : Nat → BitVec 64) (a x : U256) (as xs : List SlabLin)
    (ha : Holds w as a) (hx : Holds w xs x) :
    SlabSound w (byteL as xs) (fun r => Holds w r (List.getD x.toBytes a.toNat 0).toU256) := by
  apply (byteVarW_sound w as xs hx.1).weaken
  intro r ⟨hl, hv⟩
  refine ⟨hl, ?_⟩
  rw [hv, ha.2, hx.2, U256.toNat_toU256_getD_toBytes]

/-- `BYTE` with the literal index `n`: no rows when the byte is the top byte of a constant or
bare-word limb, otherwise one. -/
def byteK (n : Nat) (xs : List SlabLin) : SlabM (List SlabLin) :=
  byteLitW (Nat.toU256 n).toNat xs

@[simp] theorem byteK_pubIoRev (n : Nat) (xs : List SlabLin) (s : SlabSt) :
    ((byteK n xs).run s).2.pubIoRev = s.pubIoRev := by simp [byteK]

theorem byteK_sound (w : Nat → BitVec 64) (n : Nat) (x : U256) (xs : List SlabLin)
    (hx : Holds w xs x) :
    SlabSound w (byteK n xs)
      (fun r => Holds w r (List.getD x.toBytes (Nat.toU256 n).toNat 0).toU256) := by
  apply (byteLitW_sound w _ xs (by rw [hx.1]; try decide)).weaken
  intro r ⟨hl, hv⟩
  refine ⟨by rw [hl, hx.1], ?_⟩
  rw [hv, hx.1, hx.2, U256.toNat_toU256_getD_toBytes]

/-! ## `SIGNEXTEND` -/

theorem sextNat_eq (b : Nat) (x : U256) (hb : 8 * b + 8 < 256) :
    sextNat 256 (8 * b + 7) x.toNat =
      if x.toNat.testBit (8 * b + 7)
      then 2 ^ 256 - 2 ^ (8 * b + 8) + x.toNat % 2 ^ (8 * b + 8)
      else x.toNat % 2 ^ (8 * b + 8) := by
  unfold sextNat
  rw [show 8 * b + 7 + 1 = 8 * b + 8 by omega]
  split
  · rw [Nat.or_comm, Nat.two_pow_sub_two_pow_or (by omega)
      (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by decide) (by omega))), Nat.mod_mod]
  · rw [Nat.or_zero]

/-- `SIGNEXTEND`: `xs` sign-extended from byte `b` (the value of `bs`). 53 rows. -/
def signextendL (bs xs : List SlabLin) : SlabM (List SlabLin) := sextVarW bs xs

@[simp] theorem signextendL_pubIoRev (bs xs : List SlabLin) (s : SlabSt) :
    ((signextendL bs xs).run s).2.pubIoRev = s.pubIoRev := by simp [signextendL]

theorem signextendL_sound (w : Nat → BitVec 64) (b x : U256) (bs xs : List SlabLin)
    (hb : Holds w bs b) (hx : Holds w xs x) :
    SlabSound w (signextendL bs xs) (fun r => Holds w r (U256.signextend b x)) := by
  apply (sextVarW_sound w bs xs hx.1).weaken
  intro r ⟨hl, hv⟩
  refine ⟨hl, ?_⟩
  rw [hv, hb.2, hx.2, U256.toNat_signextend]
  by_cases h : b.toNat < 31
  · rw [ite_eq_left (by omega), ite_eq_left h, sextNat_eq _ _ (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- `SIGNEXTEND` from the literal byte `n`: one row at most (none when bit `8 n + 7` is the top
bit of a limb). -/
def signextendK (n : Nat) (xs : List SlabLin) : SlabM (List SlabLin) :=
  sextLitW (Nat.toU256 n).toNat xs

@[simp] theorem signextendK_pubIoRev (n : Nat) (xs : List SlabLin) (s : SlabSt) :
    ((signextendK n xs).run s).2.pubIoRev = s.pubIoRev := by simp [signextendK]

theorem signextendK_sound (w : Nat → BitVec 64) (n : Nat) (x : U256) (xs : List SlabLin)
    (hx : Holds w xs x) :
    SlabSound w (signextendK n xs) (fun r => Holds w r (U256.signextend (Nat.toU256 n) x)) := by
  apply (sextLitW_sound w _ xs (by rw [hx.1]; try decide)).weaken
  intro r ⟨hl, hv⟩
  refine ⟨by rw [hl, hx.1], ?_⟩
  rw [hv, hx.1, hx.2, U256.toNat_signextend]
  by_cases h : (Nat.toU256 n).toNat < 31
  · rw [ite_eq_left (by omega), ite_eq_left h, sextNat_eq _ _ (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-! ## `SLT`, `SGT` -/

theorem toIntN_toNat (x : U256) : toIntN 256 x.toNat = x.toInt := rfl

/-- `SLT`: the flag `x < y` of the signed readings. 4 rows. -/
def sltL (xs ys : List SlabLin) : SlabM (List SlabLin) := do
  let f ← sltW xs ys
  pure (flagLins f)

@[simp] theorem sltL_pubIoRev (xs ys : List SlabLin) (s : SlabSt) :
    ((sltL xs ys).run s).2.pubIoRev = s.pubIoRev := by simp [sltL]

theorem sltL_sound (w : Nat → BitVec 64) (x y : U256) (xs ys : List SlabLin)
    (hx : Holds w xs x) (hy : Holds w ys y) :
    SlabSound w (sltL xs ys) (fun r => Holds w r (U256.sltCheck x y)) := by
  unfold sltL
  apply (sltW_sound w xs ys (by rw [hx.1, hy.1]) (by rw [hx.1]; try decide)).step
  intro f ⟨_, hf⟩
  apply SlabSound.pure
  rw [width_four hx.1, hx.2, hy.2, toIntN_toNat, toIntN_toNat] at hf
  have h := holds_flag (b := decide (x.toInt < y.toInt)) (by rw [hf]; by_cases h : x.toInt < y.toInt <;> simp [h])
  unfold U256.sltCheck
  by_cases h' : U256.SignedLt x y
  · rw [ite_eq_left h']
    rw [decide_eq_true (U256.signedLt_iff_toInt_lt.mp h')] at h
    exact h
  · rw [ite_eq_right h']
    rw [decide_eq_false (fun h'' => h' (U256.signedLt_iff_toInt_lt.mpr h''))] at h
    exact h

/-- `SGT`: the flag `x > y` of the signed readings. 4 rows. -/
def sgtL (xs ys : List SlabLin) : SlabM (List SlabLin) := sltL ys xs

@[simp] theorem sgtL_pubIoRev (xs ys : List SlabLin) (s : SlabSt) :
    ((sgtL xs ys).run s).2.pubIoRev = s.pubIoRev := by simp [sgtL]

theorem sgtL_sound (w : Nat → BitVec 64) (x y : U256) (xs ys : List SlabLin)
    (hx : Holds w xs x) (hy : Holds w ys y) :
    SlabSound w (sgtL xs ys) (fun r => Holds w r (U256.sgtCheck x y)) :=
  sltL_sound w y x ys xs hy hx

/-! ## `CLZ` -/

theorem u64_eq_zero_iff (u : UInt64) : u = 0 ↔ u.toNat = 0 :=
  ⟨fun h => by subst h; rfl, fun h => UInt64.toNat.inj (by rw [h]; rfl)⟩

theorem leadingZeros_eq (x : U256) :
    U256.leadingZeros x = clzNat x.1.1.toNat x.1.2.toNat x.2.1.toNat x.2.2.toNat := by
  unfold U256.leadingZeros clzNat UInt64.leadingZeros lz64
  simp only [ne_eq, u64_eq_zero_iff]

theorem leadingZeros_le (x : U256) : U256.leadingZeros x ≤ 256 := by
  unfold U256.leadingZeros UInt64.leadingZeros
  repeat' split
  all_goals omega

/-- `CLZ`: the number of leading zero bits of `xs` (`256` for zero). 21 rows. -/
def clzL (xs : List SlabLin) : SlabM (List SlabLin) := clzW xs

@[simp] theorem clzL_pubIoRev (xs : List SlabLin) (s : SlabSt) :
    ((clzL xs).run s).2.pubIoRev = s.pubIoRev := by simp [clzL]

theorem clzL_sound (w : Nat → BitVec 64) (x : U256) (xs : List SlabLin) (hx : Holds w xs x) :
    SlabSound w (clzL xs) (fun r => Holds w r (U256.leadingZeros x).toU256) := by
  apply (clzW_sound w xs).weaken
  intro r ⟨hl, hv⟩
  refine ⟨hl, ?_⟩
  have hlz := leadingZeros_le x
  rw [hv, lit_toNat, Nat.mod_eq_of_lt (show U256.leadingZeros x < W by rw [W_eq]; omega),
    leadingZeros_eq]
  have hlimbs := hx.limbs
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  match xs, hx.1, hlimbs with
  | [l0, l1, l2, l3], _, h =>
    simp only [List.map_cons, List.map_nil, u256Limbs, List.cons.injEq] at h
    obtain ⟨h0, h1, h2, h3, -⟩ := h
    simp only [List.getD_cons_succ, List.getD_cons_zero, h0, h1, h2, h3, UInt64.toNat_toBitVec]

#assert_std_axioms shlL_sound shrL_sound sarL_sound shlK_sound shrK_sound sarK_sound byteL_sound
  byteK_sound signextendL_sound signextendK_sound sltL_sound sgtL_sound clzL_sound

end Dreggference.Evm.Sym
