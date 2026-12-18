-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.LowerWord
import PanZk.Zkvm.Word256Mul
import Dreggference.Evm.SlabSolve

/-!
# The EVM's multiplicative operations as word circuits

Each lowering takes the limbs of its operands and returns the limbs of Jaune's word function
of them (`Holds`), for every witness that satisfies the rows it emits:

| operation   | lowering   | multiplication rows | how                                                     |
|-------------|------------|---------------------|---------------------------------------------------------|
| `MUL`       | `mulL`     | 10                  | the products below `2^256` (`mulLoW`)                   |
| `DIV`/`MOD` | `divModL`  | 16                  | quotient and remainder as advice (`divModW`)            |
| `ADDMOD`    | `addmodL`  | 20                  | the 257-bit sum, then `divModW` by the modulus          |
| `MULMOD`    | `mulmodL`  | 48                  | the 512-bit product (`mulW`), then `divModW`            |
| `EXP` `e`   | `expK e`   | ≤ 20 per bit of `e` | square and multiply for a literal exponent              |
| checked `MUL` test | `chkMulL` | 16           | `(x*y)/x == y` as the 512-bit product's high half zero  |

A zero divisor or modulus gives `0`, as Jaune defines it, forced by the rows (`divModW`).
-/

namespace Dreggference.Evm.Sym
open Jaune
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256
open Dreggference.Evm.SlabSolve (DivHint)
set_option autoImplicit false

theorem pow256 : (2 : Nat) ^ (64 * 4) = 2 ^ 256 := rfl

/-! ## `MUL` -/

def mulL (xs ys : List SlabLin) : SlabM (List SlabLin) := mulLoW xs 4 ys

@[simp] theorem mulL_pubIoRev (xs ys : List SlabLin) (s : SlabSt) :
    ((mulL xs ys).run s).2.pubIoRev = s.pubIoRev := mulLoW_pubIoRev xs 4 ys s

theorem mulL_sound (w : Nat → BitVec 64) {xs ys : List SlabLin} {x y : U256}
    (hx : Holds w xs x) (hy : Holds w ys y) :
    SlabSound w (mulL xs ys) (fun r => Holds w r (x * y)) :=
  (mulLoW_sound w xs 4 ys).weaken fun r ⟨hl, hv⟩ =>
    ⟨hl, by rw [hv, hx.2, hy.2, U256.toNat_mul_mod]⟩

/-! ## `DIV` and `MOD` -/

theorem toNat_div_all (x y : U256) : (x / y).toNat = x.toNat / y.toNat := by
  by_cases hy : y = 0
  · subst hy
    show (U256.divMod x 0).fst.toNat = _
    rw [U256.divMod, if_pos rfl, U256.toNat_zero, Nat.div_zero]
  · exact U256.toNat_div hy

theorem toNat_mod_all (x y : U256) :
    (x % y).toNat = if y.toNat = 0 then 0 else x.toNat % y.toNat := by
  by_cases hy : y = 0
  · subst hy
    show (U256.divMod x 0).snd.toNat = _
    rw [U256.divMod, if_pos rfl, U256.toNat_zero, if_pos rfl]
  · rw [if_neg (fun h => hy ((toNat_eq_zero_iff y).mp h))]; exact U256.toNat_mod hy

/-- The quotient and remainder limbs of `x / y` and `x % y`, one division for both. -/
def divModL (xs ys : List SlabLin) : SlabM (List SlabLin × List SlabLin) := divModW xs ys

@[simp] theorem divModL_pubIoRev (xs ys : List SlabLin) (s : SlabSt) :
    ((divModL xs ys).run s).2.pubIoRev = s.pubIoRev := divModW_pubIoRev xs ys s

theorem divModL_sound (w : Nat → BitVec 64) {xs ys : List SlabLin} {x y : U256}
    (hx : Holds w xs x) (hy : Holds w ys y) :
    SlabSound w (divModL xs ys) (fun r => Holds w r.1 (x / y) ∧ Holds w r.2 (x % y)) :=
  (divModW_sound w xs ys).weaken fun r ⟨hl1, hl2, hq, hr⟩ =>
    ⟨⟨by rw [hl1, hx.1], by rw [hq, hx.2, hy.2, toNat_div_all]⟩,
     ⟨by rw [hl2, hy.1], by rw [hr, hx.2, hy.2, toNat_mod_all]⟩⟩

/-! ## `ADDMOD` and `MULMOD` -/

theorem toNat_addmod_all (x y z : U256) :
    (U256.addmod x y z).toNat = if z.toNat = 0 then 0 else (x.toNat + y.toNat) % z.toNat := by
  by_cases hz : z = 0
  · subst hz
    rw [U256.addmod, if_pos rfl, U256.toNat_zero, if_pos rfl]
  · rw [if_neg (fun h => hz ((toNat_eq_zero_iff z).mp h))]; exact U256.toNat_addmod hz

theorem toNat_mulmod_all (x y z : U256) :
    (U256.mulmod x y z).toNat = if z.toNat = 0 then 0 else (x.toNat * y.toNat) % z.toNat := by
  by_cases hz : z = 0
  · subst hz
    rw [U256.mulmod, if_pos rfl, U256.toNat_zero, if_pos rfl]
  · rw [if_neg (fun h => hz ((toNat_eq_zero_iff z).mp h))]; exact U256.toNat_mulmod hz

/-- `(x + y) mod n` over the 257-bit sum, with the division's quotient and remainder words
(`DivHint`, for the witness). -/
def addmodL (xs ys ns : List SlabLin) : SlabM (List SlabLin × DivHint) := do
  let s ← addChainW xs ys SlabLin.zero
  let r ← divModW (s.1 ++ [s.2]) ns
  return (r.2, ⟨s.1 ++ [s.2], ns, r.1, r.2⟩)

@[simp] theorem addmodL_pubIoRev (xs ys ns : List SlabLin) (s : SlabSt) :
    ((addmodL xs ys ns).run s).2.pubIoRev = s.pubIoRev := by
  simp [addmodL]

theorem carry_toNat {w : Nat → BitVec 64} {c : SlabLin} (h : CarryBit w c) :
    (c.eval w).toNat = bit0 w c := by
  rcases carryBit_cases h with ⟨he, hb⟩ | ⟨he, hb⟩ <;> rw [he, hb] <;> rfl

theorem addmodL_sound (w : Nat → BitVec 64) {xs ys ns : List SlabLin} {x y n : U256}
    (hx : Holds w xs x) (hy : Holds w ys y) (hn : Holds w ns n) :
    SlabSound w (addmodL xs ys ns) (fun r => Holds w r.1 (U256.addmod x y n)) := by
  unfold addmodL
  apply (addChainW_sound w xs ys SlabLin.zero (by rw [hx.1, hy.1]) (carryBit_zero w)).step
  intro s ⟨hsl, hcb, hsv⟩
  apply (divModW_sound w _ ns).step; intro r ⟨_, hl2, _, hr⟩
  apply SlabSound.pure
  refine ⟨by rw [hl2, hn.1], ?_⟩
  have hd : linsVal w (s.1 ++ [s.2]) = x.toNat + y.toNat := by
    rw [linsVal_append, hsl, hx.1]
    show linsVal w s.1 + 2 ^ (64 * 4) * ((s.2.eval w).toNat + 2 ^ 64 * 0) = _
    rw [carry_toNat hcb, Nat.mul_zero, Nat.add_zero]
    rw [bit0_zero, Nat.add_zero, hx.1, hx.2, hy.2] at hsv
    exact hsv
  rw [hr, hd, hn.2, toNat_addmod_all]

/-- `(x * y) mod n` over the 512-bit product, with the division's quotient and remainder words. -/
def mulmodL (xs ys ns : List SlabLin) : SlabM (List SlabLin × DivHint) := do
  let p ← mulW xs ys
  let r ← divModW p ns
  return (r.2, ⟨p, ns, r.1, r.2⟩)

@[simp] theorem mulmodL_pubIoRev (xs ys ns : List SlabLin) (s : SlabSt) :
    ((mulmodL xs ys ns).run s).2.pubIoRev = s.pubIoRev := by
  simp [mulmodL]

theorem mulmodL_sound (w : Nat → BitVec 64) {xs ys ns : List SlabLin} {x y n : U256}
    (hx : Holds w xs x) (hy : Holds w ys y) (hn : Holds w ns n) :
    SlabSound w (mulmodL xs ys ns) (fun r => Holds w r.1 (U256.mulmod x y n)) := by
  unfold mulmodL
  apply (mulW_sound w xs ys).step; intro p ⟨_, hpv⟩
  apply (divModW_sound w p ns).step; intro r ⟨_, hl2, _, hr⟩
  apply SlabSound.pure
  refine ⟨by rw [hl2, hn.1], ?_⟩
  rw [hr, hpv, hx.2, hy.2, hn.2, toNat_mulmod_all]

/-! ## `EXP` with a literal exponent -/

/-- `x ^ e mod 2^256` by square and multiply over the bits of `e`: one `MUL` per bit below the
top one, and one more per set bit. -/
def expK (xs : List SlabLin) : Nat → SlabM (List SlabLin)
  | 0 => pure (litLins 1)
  | 1 => pure xs
  | e + 2 => do
    let h ← expK xs ((e + 2) / 2)
    let sq ← mulL h h
    if (e + 2) % 2 = 1 then mulL sq xs else pure sq
termination_by e => e
decreasing_by omega

@[simp] theorem expK_pubIoRev (xs : List SlabLin) : ∀ (e : Nat) (s : SlabSt),
    ((expK xs e).run s).2.pubIoRev = s.pubIoRev
  | 0, _ => by rw [expK]; rfl
  | 1, _ => by rw [expK]; rfl
  | e + 2, s => by
    rw [expK]
    simp only [SlabM.run_bind]
    split
    · rw [mulL_pubIoRev, mulL_pubIoRev, expK_pubIoRev xs ((e + 2) / 2)]
    · simp only [SlabM.run_pure]
      rw [mulL_pubIoRev, expK_pubIoRev xs ((e + 2) / 2)]
termination_by e => e
decreasing_by all_goals omega

theorem toNat_pow_mod (x : U256) (e : Nat) :
    (Nat.toU256 (x.toNat ^ e % 2 ^ 256)).toNat = x.toNat ^ e % 2 ^ 256 :=
  U256.toNat_toU256_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem expK_sound (w : Nat → BitVec 64) {xs : List SlabLin} {x : U256} (hx : Holds w xs x) :
    ∀ e : Nat, SlabSound w (expK xs e) (fun r => Holds w r (Nat.toU256 (x.toNat ^ e % 2 ^ 256)))
  | 0 => by
    rw [expK]
    exact SlabSound.pure w _ ⟨rfl, by rw [linsVal_litLins]; rfl⟩
  | 1 => by
    rw [expK]
    refine SlabSound.pure w _ ⟨hx.1, ?_⟩
    rw [toNat_pow_mod, Nat.pow_one, Nat.mod_eq_of_lt (U256.toNat_lt x), hx.2]
  | e + 2 => by
    rw [expK]
    apply (expK_sound w hx ((e + 2) / 2)).step; intro h hh
    apply (mulL_sound w hh hh).step; intro sq hsq
    have hsq' : linsVal w sq = x.toNat ^ (2 * ((e + 2) / 2)) % 2 ^ 256 := by
      rw [hsq.2, U256.toNat_mul_mod, toNat_pow_mod, ← Nat.mul_mod, ← Nat.pow_add, Nat.two_mul]
    split
    · next hodd =>
      refine (mulL_sound w ⟨hsq.1, hsq'.trans (toNat_pow_mod x _).symm⟩ hx).weaken fun r hr => ?_
      refine ⟨hr.1, ?_⟩
      rw [hr.2, U256.toNat_mul_mod, toNat_pow_mod, toNat_pow_mod, Nat.mod_mul_mod, ← Nat.pow_succ]
      congr 2; omega
    · next heven =>
      refine SlabSound.pure w _ ⟨hsq.1, ?_⟩
      rw [hsq', toNat_pow_mod]
      congr 2; omega
termination_by e => e
decreasing_by omega

theorem expK_exp {x : U256} (n : Nat) :
    Nat.toU256 (x.toNat ^ (Nat.toU256 n).toNat % 2 ^ 256) = U256.exp x (Nat.toU256 n) := by
  rw [U256.exp_eq]

/-! ## `SDIV` and `SMOD` -/

/-- The magnitude of a word read as a two's complement integer. -/
def mag (X : Nat) : Nat := if 2 ^ 255 ≤ X then 2 ^ 256 - X else X

theorem toNat_neg' (x : U256) : (U256.neg x).toNat = (2 ^ 256 - x.toNat) % 2 ^ 256 := by
  have hw := U256.toNat_lt x
  unfold U256.neg
  rw [U256.toNat_add, U256.toNat_complement, show U256.one.toNat = 1 from rfl, Nat.lowBits_eq,
    show 2 ^ 256 - 1 - x.toNat + 1 = 2 ^ 256 - x.toNat by omega]

theorem neg_cases (x : U256) :
    (x.isNegative = true ∧ 2 ^ 255 ≤ x.toNat) ∨ (x.isNegative = false ∧ x.toNat < 2 ^ 255) := by
  have := U256.isNegative_eq_true_iff x
  cases h : x.isNegative
  · right; exact ⟨rfl, by rw [h] at this; simp at this; omega⟩
  · left; exact ⟨rfl, this.mp h⟩

theorem toNat_neg_of_neg {x : U256} (h : 2 ^ 255 ≤ x.toNat) :
    (U256.neg x).toNat = 2 ^ 256 - x.toNat := by
  have := U256.toNat_lt x
  rw [toNat_neg', Nat.mod_eq_of_lt (by omega)]

/-- `SDIV` on values: the quotient of the magnitudes, negated modulo `2^256` when the signs
differ. This covers Jaune's zero divisor (`0`) and `-2^255 / -1 = -2^255`. -/
theorem toNat_sdiv (x y : U256) :
    (U256.sdiv x y).toNat =
      if decide (2 ^ 255 ≤ x.toNat) = decide (2 ^ 255 ≤ y.toNat) then mag x.toNat / mag y.toNat
      else (2 ^ 256 - mag x.toNat / mag y.toNat) % 2 ^ 256 := by
  have hx' := U256.toNat_lt x
  have hy' := U256.toNat_lt y
  unfold U256.sdiv
  by_cases h0 : y = 0
  · subst h0
    rw [if_pos rfl]
    simp [mag, U256.toNat_zero]
  rw [if_neg h0]
  have hy0 : y.toNat ≠ 0 := U256.toNat_ne_zero h0
  by_cases he : x = U256.signedMin ∧ y = U256.negOne
  · rw [if_pos he]
    obtain ⟨rfl, rfl⟩ := he
    decide
  rw [if_neg he]
  rcases neg_cases x with ⟨hx, hxv⟩ | ⟨hx, hxv⟩ <;>
    rcases neg_cases y with ⟨hy, hyv⟩ | ⟨hy, hyv⟩ <;> simp only [hx, hy]
  · have ha := toNat_neg_of_neg hxv
    have hb := toNat_neg_of_neg hyv
    rw [toNat_div_all, ha, hb, if_pos (by simp [hxv, hyv])]
    simp only [mag, if_pos hxv, if_pos hyv]
  · have ha := toNat_neg_of_neg hxv
    rw [toNat_neg', toNat_div_all, ha, if_neg (by simp [hxv]; omega)]
    simp only [mag, if_pos hxv, if_neg (show ¬ 2 ^ 255 ≤ y.toNat by omega)]
  · have hb := toNat_neg_of_neg hyv
    rw [toNat_neg', toNat_div_all, hb, if_neg (by simp [hyv]; omega)]
    simp only [mag, if_pos hyv, if_neg (show ¬ 2 ^ 255 ≤ x.toNat by omega)]
  · rw [toNat_div_all, if_pos (by simp; omega)]
    simp only [mag, if_neg (show ¬ 2 ^ 255 ≤ x.toNat by omega),
      if_neg (show ¬ 2 ^ 255 ≤ y.toNat by omega)]

/-- `SMOD` on values: the remainder of the magnitudes, negated modulo `2^256` when the dividend
is negative, and `0` for a zero divisor. -/
theorem toNat_smod (x y : U256) :
    (U256.smod x y).toNat =
      (if mag y.toNat = 0 then 0 else
        if 2 ^ 255 ≤ x.toNat then (2 ^ 256 - mag x.toNat % mag y.toNat) % 2 ^ 256
        else mag x.toNat % mag y.toNat) := by
  have hx' := U256.toNat_lt x
  have hy' := U256.toNat_lt y
  unfold U256.smod
  have hmy : mag y.toNat = 0 ↔ y = 0 := by
    rw [← toNat_eq_zero_iff]; unfold mag; split <;> omega
  by_cases h0 : y = 0
  · rw [if_pos h0, if_pos (hmy.mpr h0), U256.toNat_zero]
  rw [if_neg h0, if_neg (fun h => h0 (hmy.mp h))]
  have habs : ∀ z : U256, (U256.abs z).toNat = mag z.toNat := by
    intro z
    rcases neg_cases z with ⟨hz, hzv⟩ | ⟨hz, hzv⟩
    · simp only [U256.abs, hz, if_true]; rw [toNat_neg_of_neg hzv, mag, if_pos hzv]
    · simp only [U256.abs, hz, Bool.false_eq_true, if_false]
      rw [mag, if_neg (by omega)]
  have hab : U256.abs y ≠ 0 := by
    intro h; apply h0; rw [← hmy, ← habs, h]; rfl
  rcases neg_cases x with ⟨hx, hxv⟩ | ⟨hx, hxv⟩
  · simp only [hx, if_true]
    rw [toNat_neg', U256.toNat_mod hab, habs, habs, if_pos hxv]
  · simp only [hx, Bool.false_eq_true, if_false]
    rw [U256.toNat_mod hab, habs, habs, if_neg (by omega)]

/-- The sign word (top limb) of a word's limbs. -/
def topWordW (xs : List SlabLin) : SlabM Nat := asWordW (xs.getD 3 SlabLin.zero)

theorem sign_facts (w : Nat → BitVec 64) {xs : List SlabLin} {x : U256} (hx : Holds w xs x)
    {t : Nat} (ht : w t = (xs.getD 3 SlabLin.zero).eval w) :
    (bit0 w (signBit t) = 1 ↔ 2 ^ 255 ≤ x.toNat) ∧ bit0 w (signBit t) ≤ 1 := by
  refine ⟨?_, bit0_le w _⟩
  rw [bit0_signBit, ht]
  have hv := hx.2
  obtain ⟨l0, l1, l2, l3, rfl⟩ : ∃ l0 l1 l2 l3, xs = [l0, l1, l2, l3] := by
    match xs, hx.1 with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have e : linsVal w [l0, l1, l2, l3] = (l0.eval w).toNat + 2 ^ 64 * ((l1.eval w).toNat +
      2 ^ 64 * ((l2.eval w).toNat + 2 ^ 64 * ((l3.eval w).toNat + 2 ^ 64 * 0))) := rfl
  rw [e] at hv
  show (l3.eval w).toNat / 2 ^ 63 = 1 ↔ _
  have := (l0.eval w).isLt; have := (l1.eval w).isLt
  have := (l2.eval w).isLt; have := (l3.eval w).isLt
  omega

/-- `SDIV`: the magnitudes (conditional negation by each sign), their quotient (`divModW`),
negated when exactly one sign is set. 16 multiplication rows. -/
def sdivL (xs ys : List SlabLin) : SlabM (List SlabLin × DivHint) := do
  let tx ← topWordW xs
  let ty ← topWordW ys
  let ax ← condNegW xs (signBit tx) (signMask tx)
  let ay ← condNegW ys (signBit ty) (signMask ty)
  let qr ← divModW ax ay
  let r ← condNegW qr.1 ((signBit tx).xor (signBit ty)) ((signMask tx).xor (signMask ty))
  return (r, ⟨ax, ay, qr.1, qr.2⟩)

/-- `SMOD`: the remainder of the magnitudes, negated when the dividend's sign is set. -/
def smodL (xs ys : List SlabLin) : SlabM (List SlabLin × DivHint) := do
  let tx ← topWordW xs
  let ty ← topWordW ys
  let ax ← condNegW xs (signBit tx) (signMask tx)
  let ay ← condNegW ys (signBit ty) (signMask ty)
  let qr ← divModW ax ay
  let r ← condNegW qr.2 (signBit tx) (signMask tx)
  return (r, ⟨ax, ay, qr.1, qr.2⟩)

@[simp] theorem sdivL_pubIoRev (xs ys : List SlabLin) (s : SlabSt) :
    ((sdivL xs ys).run s).2.pubIoRev = s.pubIoRev := by simp [sdivL, topWordW]

@[simp] theorem smodL_pubIoRev (xs ys : List SlabLin) (s : SlabSt) :
    ((smodL xs ys).run s).2.pubIoRev = s.pubIoRev := by simp [smodL, topWordW]

theorem xor_carry {w : Nat → BitVec 64} {a b : SlabLin} (ha : CarryBit w a) (hb : CarryBit w b) :
    CarryBit w (a.xor b) ∧ bit0 w (a.xor b) = (bit0 w a + bit0 w b) % 2 := by
  refine ⟨fun i hi => by rw [eval_xor, BitVec.getLsbD_xor, ha i hi, hb i hi]; rfl, ?_⟩
  rcases carryBit_cases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases carryBit_cases hb with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    · rw [h2, h4]; unfold bit0; rw [eval_xor, h1, h3]; decide

theorem mag_lt (X : Nat) (h : X < 2 ^ 256) : mag X < 2 ^ 256 := by unfold mag; split <;> omega

/-- The magnitude limbs of a word: `mag x.toNat`. -/
theorem condNeg_mag (w : Nat → BitVec 64) {xs : List SlabLin} {x : U256} (hx : Holds w xs x)
    {t : Nat} (ht : w t = (xs.getD 3 SlabLin.zero).eval w) :
    SlabSound w (condNegW xs (signBit t) (signMask t))
      (fun r => r.length = 4 ∧ linsVal w r = mag x.toNat) := by
  obtain ⟨hs, _⟩ := sign_facts w hx ht
  refine (condNegW_sound w xs _ _ (signBit_carry w t) (signMask_eval w t)).weaken fun r ⟨hl, hv⟩ => ?_
  refine ⟨by rw [hl, hx.1], ?_⟩
  rw [hv, hx.1, hx.2, pow256]
  have := U256.toNat_lt x
  unfold mag
  by_cases h : 2 ^ 255 ≤ x.toNat
  · rw [if_pos (hs.mpr h), if_pos h, Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg (fun h' => h (hs.mp h')), if_neg h]

theorem sdivL_sound (w : Nat → BitVec 64) {xs ys : List SlabLin} {x y : U256}
    (hx : Holds w xs x) (hy : Holds w ys y) :
    SlabSound w (sdivL xs ys) (fun r => Holds w r.1 (U256.sdiv x y)) := by
  unfold sdivL topWordW
  apply (asWordW_sound w _).step; intro tx htx
  apply (asWordW_sound w _).step; intro ty hty
  apply (condNeg_mag w hx htx).step; intro ax ⟨hal, hav⟩
  apply (condNeg_mag w hy hty).step; intro ay ⟨_, hayv⟩
  apply (divModW_sound w ax ay).step; intro qr ⟨hq1, _, hqv, _⟩
  obtain ⟨hcx, hmx⟩ := And.intro (signBit_carry w tx) (signMask_eval w tx)
  obtain ⟨hcy, hmy⟩ := And.intro (signBit_carry w ty) (signMask_eval w ty)
  obtain ⟨hcs, hbs⟩ := xor_carry hcx hcy
  have hms : ((signMask tx).xor (signMask ty)).eval w =
      if bit0 w ((signBit tx).xor (signBit ty)) = 1 then BitVec.allOnes 64 else 0#64 := by
    rw [eval_xor, hmx, hmy, hbs]
    have := bit0_le w (signBit tx); have := bit0_le w (signBit ty)
    rcases (by omega : bit0 w (signBit tx) = 0 ∨ bit0 w (signBit tx) = 1) with h1 | h1 <;>
      rcases (by omega : bit0 w (signBit ty) = 0 ∨ bit0 w (signBit ty) = 1) with h2 | h2 <;>
      simp [h1, h2]
  apply (condNegW_sound w qr.1 _ _ hcs hms).step; intro r ⟨hl, hv⟩
  apply SlabSound.pure
  refine ⟨by rw [hl, hq1, hal], ?_⟩
  rw [hv, hq1, hal, hqv, hav, hayv, toNat_sdiv, pow256, hbs]
  obtain ⟨hsx, hlx⟩ := sign_facts w hx htx
  obtain ⟨hsy, hly⟩ := sign_facts w hy hty
  by_cases h1 : 2 ^ 255 ≤ x.toNat <;> by_cases h2 : 2 ^ 255 ≤ y.toNat
  · rw [hsx.mpr h1, hsy.mpr h2]; simp [h1, h2]
  · have : bit0 w (signBit ty) = 0 := by have : bit0 w (signBit ty) ≠ 1 := fun h => h2 (hsy.mp h); omega
    rw [hsx.mpr h1, this]; simp [h1, h2]
  · have : bit0 w (signBit tx) = 0 := by have : bit0 w (signBit tx) ≠ 1 := fun h => h1 (hsx.mp h); omega
    rw [this, hsy.mpr h2]; simp [h1, h2]
  · have e1 : bit0 w (signBit tx) = 0 := by have : bit0 w (signBit tx) ≠ 1 := fun h => h1 (hsx.mp h); omega
    have e2 : bit0 w (signBit ty) = 0 := by have : bit0 w (signBit ty) ≠ 1 := fun h => h2 (hsy.mp h); omega
    rw [e1, e2]; simp [h1, h2]

theorem smodL_sound (w : Nat → BitVec 64) {xs ys : List SlabLin} {x y : U256}
    (hx : Holds w xs x) (hy : Holds w ys y) :
    SlabSound w (smodL xs ys) (fun r => Holds w r.1 (U256.smod x y)) := by
  unfold smodL topWordW
  apply (asWordW_sound w _).step; intro tx htx
  apply (asWordW_sound w _).step; intro ty hty
  apply (condNeg_mag w hx htx).step; intro ax ⟨_, hav⟩
  apply (condNeg_mag w hy hty).step; intro ay ⟨hayl, hayv⟩
  apply (divModW_sound w ax ay).step; intro qr ⟨_, hq2, _, hrv⟩
  apply (condNegW_sound w qr.2 _ _ (signBit_carry w tx) (signMask_eval w tx)).step
  intro r ⟨hl, hv⟩
  apply SlabSound.pure
  refine ⟨by rw [hl, hq2, hayl], ?_⟩
  rw [hv, hq2, hayl, hrv, hav, hayv, toNat_smod, pow256]
  obtain ⟨hsx, _⟩ := sign_facts w hx htx
  by_cases h0 : mag y.toNat = 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : 2 ^ 255 ≤ x.toNat
    · rw [if_pos (hsx.mpr h1), if_pos h1]
    · rw [if_neg (fun h => h1 (hsx.mp h)), if_neg h1]

#assert_std_axioms mulL_sound
#assert_std_axioms divModL_sound
#assert_std_axioms addmodL_sound
#assert_std_axioms mulmodL_sound
#assert_std_axioms expK_sound
#assert_std_axioms sdivL_sound
#assert_std_axioms smodL_sound

/-! ## Checked `MUL` -/

/-- The value of Solidity's checked-multiplication test `(x * y) / x == y`: `1` exactly when the
product is below `2^256` and not `x = 0` with `y ≠ 0`. -/
theorem chkMul_val (x y : U256) :
    U256.eqCheck ((x * y) / x) y =
      if x.toNat * y.toNat < 2 ^ 256 ∧ ¬(x.toNat = 0 ∧ y.toNat ≠ 0) then 1 else 0 := by
  unfold U256.eqCheck
  have e : (x * y) / x = y ↔ x.toNat * y.toNat < 2 ^ 256 ∧ ¬(x.toNat = 0 ∧ y.toNat ≠ 0) := by
    rw [show ((x * y) / x = y) ↔ ((x * y) / x).toNat = y.toNat from
      ⟨congrArg U256.toNat, U256.toNat_inj _ _⟩, toNat_div_all, U256.toNat_mul_mod]
    have hy := U256.toNat_lt y
    generalize x.toNat = X at *
    generalize y.toNat = Y at *
    by_cases hX : X = 0
    · subst hX; simp; exact eq_comm
    · by_cases hlt : X * Y < 2 ^ 256
      · rw [Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hX)]
        simp [hlt, hX]
      · simp only [hlt, false_and, iff_false]
        intro h
        have h1 := Nat.div_mul_le_self (X * Y % 2 ^ 256) X
        rw [h] at h1
        have h2 := Nat.mod_lt (X * Y) (show 0 < 2 ^ 256 by decide)
        rw [Nat.mul_comm] at h1
        omega
  by_cases h : x.toNat * y.toNat < 2 ^ 256 ∧ ¬(x.toNat = 0 ∧ y.toNat ≠ 0)
  · rw [if_pos h]; exact if_pos (e.mpr h)
  · rw [if_neg h]; exact if_neg (fun h' => h (e.mp h'))

/-- **Checked multiplication's test.** Solidity's `y == (x * y) / x` from the full product `x·y`
(`mulW`, 16 multiplication rows): its low half is the `MUL` word, and the test is `1` exactly when
the high half is zero and not `x = 0` with `y ≠ 0` (`chkMul_val`): three zero tests and two AND
rows in place of the quotient's 16 multiplication rows and its remainder bound. -/
def chkMulL (xs ys : List SlabLin) : SlabM (List SlabLin × List SlabLin) := do
  let p ← mulW xs ys
  let hz ← isZeroW (p.drop 4)
  let xz ← isZeroW xs
  let yz ← isZeroW ys
  let u ← allocPrivWord
  emitRow ⟨xz, yz.xor (SlabLin.const 1#64), u.lin⟩
  let v ← allocPrivWord
  emitRow ⟨hz, u.lin.xor (SlabLin.const 1#64), v.lin⟩
  return (p.take 4, flagLins v.lin)

@[simp] theorem chkMulL_pubIoRev (xs ys : List SlabLin) (s : SlabSt) :
    ((chkMulL xs ys).run s).2.pubIoRev = s.pubIoRev := by
  simp [chkMulL]

theorem flag01 {w : Nat → BitVec 64} {f : SlabLin} {b : Prop} [Decidable b]
    (h : (f.eval w).toNat = if b then 1 else 0) : f.eval w = if b then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [h]; split <;> rfl

theorem chkMulL_sound (w : Nat → BitVec 64) {xs ys : List SlabLin} {x y : U256}
    (hx : Holds w xs x) (hy : Holds w ys y) :
    SlabSound w (chkMulL xs ys) (fun r =>
      Holds w r.1 (x * y) ∧ Holds w r.2 (U256.eqCheck ((x * y) / x) y)) := by
  unfold chkMulL
  apply (mulW_sound w xs ys).step; intro p ⟨hpl, hpv⟩
  apply (isZeroW_sound w (p.drop 4)).step; intro hz ⟨_, hhz⟩
  apply (isZeroW_sound w xs).step; intro xz ⟨_, hxz⟩
  apply (isZeroW_sound w ys).step; intro yz ⟨_, hyz⟩
  apply (allocPrivWord_sound w).step; intro u _
  apply (emitRow_sound w _).step; intro _ hru
  apply (allocPrivWord_sound w).step; intro v _
  apply (emitRow_sound w _).step; intro _ hrv
  apply SlabSound.pure
  rw [hx.1, hy.1] at hpl
  have htl : (p.take 4).length = 4 := by simp [hpl]
  have hsplit : linsVal w p = linsVal w (p.take 4) + 2 ^ 256 * linsVal w (p.drop 4) := by
    conv => lhs; rw [← List.take_append_drop 4 p]
    rw [linsVal_append, htl]
  have hlo := linsVal_lt w (p.take 4)
  rw [htl] at hlo
  rw [hx.2, hy.2] at hpv
  have hW : (2 : Nat) ^ (64 * 4) = 2 ^ 256 := rfl
  rw [hW] at hlo
  have hlo' : linsVal w (p.take 4) = x.toNat * y.toNat % 2 ^ 256 := by
    rw [← hpv, hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  have hhi : linsVal w (p.drop 4) = 0 ↔ x.toNat * y.toNat < 2 ^ 256 := by
    rw [← hpv, hsplit]; constructor
    · intro h; rw [h]; omega
    · intro h; rcases Nat.eq_zero_or_pos (linsVal w (p.drop 4)) with h' | h'
      · exact h'
      · exfalso; have := Nat.mul_le_mul_left (2 ^ 256) h'; omega
  refine ⟨⟨htl, by rw [hlo', U256.toNat_mul_mod]⟩, ?_⟩
  rw [chkMul_val]
  have hu : u.val w = xz.eval w &&& (yz.eval w ^^^ 1#64) := by
    have := hru
    simp only [SlabAndRow.Sat, WWord.eval_lin, eval_xor, eval_const] at this
    exact (BitVec.xor_eq_zero_iff.1 this).symm
  have hv : v.val w = hz.eval w &&& (u.val w ^^^ 1#64) := by
    have := hrv
    simp only [SlabAndRow.Sat, WWord.eval_lin, eval_xor, eval_const] at this
    exact (BitVec.xor_eq_zero_iff.1 this).symm
  rw [hx.2] at hxz
  rw [hy.2] at hyz
  have ex := flag01 hxz
  have ey := flag01 hyz
  have eh := flag01 hhz
  have key : (v.lin.eval w).toNat = if (x.toNat * y.toNat < 2 ^ 256 ∧ ¬(x.toNat = 0 ∧ y.toNat ≠ 0))
      then 1 else 0 := by
    rw [WWord.eval_lin, hv, hu, ex, ey, eh]
    by_cases h1 : linsVal w (p.drop 4) = 0 <;> by_cases h2 : x.toNat = 0 <;>
      by_cases h3 : y.toNat = 0 <;> simp_all <;> decide
  refine ⟨rfl, ?_⟩
  rw [linsVal_flagLins, key]
  split <;> rfl
#assert_std_axioms chkMulL_sound

end Dreggference.Evm.Sym
