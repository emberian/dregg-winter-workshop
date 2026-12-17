-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Keccak.Keccak256Slab

/-!
# Multi-limb unsigned arithmetic as `SlabM` gadgets

A value of `n` limbs is a list of `GF(2)`-linear forms, least significant limb first
(`linsVal`): constants, inputs, XORs and complements cost no row. `addChainW` adds two such values
and a carry bit through one carry row and one sum row per limb, and `addChainW_sound` states the
exact sum with the carry out. On top of it:

* `addW` is addition modulo `2 ^ (64 n)`, `subW` subtraction modulo `2 ^ (64 n)` with the flag
  `a < b`, `isZeroW` the flag `a = 0`, `andConstW` the AND with a constant.
* `materialize` gives a value's limbs as allocated words (what `keccak256FlatW` reads).

The EVM's 256-bit words are `n = 4`; nothing here depends on the width.
-/

namespace PanZk.Zkvm.Word256

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabDsl
open PanZk.Keccak.Keccak256Slab

set_option autoImplicit false

/-- The value of little-endian limbs. -/
def linsVal (w : Nat → BitVec 64) : List SlabLin → Nat
  | [] => 0
  | x :: xs => (x.eval w).toNat + 2 ^ 64 * linsVal w xs

theorem linsVal_lt (w : Nat → BitVec 64) : ∀ xs : List SlabLin, linsVal w xs < 2 ^ (64 * xs.length)
  | [] => by show 0 < 2 ^ (64 * 0); exact Nat.two_pow_pos _
  | x :: xs => by
    have hL := linsVal_lt w xs
    have hx := (x.eval w).isLt
    show (x.eval w).toNat + 2 ^ 64 * linsVal w xs < 2 ^ (64 * (xs.length + 1))
    rw [show 2 ^ (64 * (xs.length + 1)) = 2 ^ 64 * 2 ^ (64 * xs.length) by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]]
    generalize 2 ^ (64 * xs.length) = P at *
    generalize linsVal w xs = L at *
    have : 2 ^ 64 * (L + 1) ≤ 2 ^ 64 * P := Nat.mul_le_mul_left _ hL
    omega

/-- Bits above bit 0 are zero: a carry word. -/
def CarryBit (w : Nat → BitVec 64) (c : SlabLin) : Prop := ∀ i, 0 < i → (c.eval w).getLsbD i = false

def bit0 (w : Nat → BitVec 64) (c : SlabLin) : Nat := ((c.eval w).getLsbD 0).toNat

theorem bit0_le (w : Nat → BitVec 64) (c : SlabLin) : bit0 w c ≤ 1 := by
  unfold bit0; cases (c.eval w).getLsbD 0 <;> simp

/-- `as + bs + cin`, limb by limb: the sum limbs and the carry out. -/
def addChainW : List SlabLin → List SlabLin → SlabLin → SlabM (List SlabLin × SlabLin)
  | a :: as, b :: bs, cin => do
    let c ← allocPrivWord
    let s ← allocPrivWord
    emitRows [carryRow a b cin c.idx,
      SlabAndRow.eqLin s.lin ((a.xor b).xor ((sl1 c.idx).xor cin))]
    let r ← addChainW as bs (sr63 c.idx)
    return (s.lin :: r.1, r.2)
  | _, _, cin => pure ([], cin)

@[simp] theorem addChainW_pubIoRev : ∀ (as bs : List SlabLin) (cin : SlabLin) (s : SlabSt),
    ((addChainW as bs cin).run s).2.pubIoRev = s.pubIoRev
  | a :: as, b :: bs, cin, s => by
    simp only [addChainW, SlabM.run_bind, SlabM.run_pure]
    rw [addChainW_pubIoRev as bs]
    rfl
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl

theorem addChainW_sound (w : Nat → BitVec 64) :
    ∀ (as bs : List SlabLin) (cin : SlabLin), as.length = bs.length → CarryBit w cin →
      SlabSound w (addChainW as bs cin) (fun r => r.1.length = as.length ∧ CarryBit w r.2 ∧
        linsVal w r.1 + 2 ^ (64 * as.length) * bit0 w r.2 =
          linsVal w as + linsVal w bs + bit0 w cin)
  | [], [], cin, _, hc => SlabSound.pure w _ ⟨rfl, hc, by simp [linsVal]⟩
  | a :: as, b :: bs, cin, hl, hc => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    unfold addChainW
    apply (allocPrivWord_sound w).step; intro c _
    apply (allocPrivWord_sound w).step; intro s _
    apply (emitRows_sound w _).step; intro _ hrows
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hrows
    obtain ⟨hcr, hsum⟩ := hrows
    obtain ⟨k, sv⟩ := carryRow_spec hc hcr
    have hnext : CarryBit w (sr63 c.idx) := by
      intro i hi; rw [eval_sr63]; exact sr63_bits _ i hi
    apply (addChainW_sound w as bs (sr63 c.idx) hl hnext).step
    intro r ⟨hlen, hcb, hval⟩
    apply SlabSound.pure
    refine ⟨by simp [hlen], hcb, ?_⟩
    rw [eqLin_sat_iff, WWord.eval_lin, eval_xor, eval_xor, eval_xor, eval_sl1] at hsum
    have hs : (s.lin.eval w).toNat = ((a.eval w).toNat + (b.eval w).toNat + bit0 w cin) % 2 ^ 64 := by
      rw [WWord.eval_lin, hsum]
      exact sv
    have hb : bit0 w (sr63 c.idx) = (w c.idx >>> 63).toNat := by
      unfold bit0; rw [eval_sr63, ← sr63_toNat]
    simp only [linsVal, List.length_cons]
    have hpow : 2 ^ (64 * (as.length + 1)) = 2 ^ 64 * 2 ^ (64 * as.length) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    rw [hpow, hs, Nat.mul_assoc]
    rw [hb] at hval
    have hX : 2 ^ 64 * linsVal w r.1 + 2 ^ 64 * (2 ^ (64 * as.length) * bit0 w r.2) =
        2 ^ 64 * linsVal w as + 2 ^ 64 * linsVal w bs + 2 ^ 64 * (w c.idx >>> 63).toNat := by
      rw [← Nat.mul_add, hval, Nat.mul_add, Nat.mul_add]
    have ha := (a.eval w).isLt
    have hbb := (b.eval w).isLt
    have hci := bit0_le w cin
    generalize 2 ^ 64 * linsVal w r.1 = X at *
    generalize 2 ^ 64 * (2 ^ (64 * as.length) * bit0 w r.2) = Y at *
    generalize 2 ^ 64 * linsVal w as = LA at *
    generalize 2 ^ 64 * linsVal w bs = LB at *
    generalize hci_def : bit0 w cin = ci at *
    have hk : (w c.idx >>> 63).toNat = if 2 ^ 64 ≤ (a.eval w).toNat + (b.eval w).toNat + ci then 1 else 0 := by
      rw [← hci_def]; exact k
    split at hk <;> omega
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

/-! ## Derived gadgets -/

theorem carryBit_zero (w : Nat → BitVec 64) : CarryBit w SlabLin.zero := by
  intro i hi; rw [eval_zero]; exact zero_bits i hi

theorem carryBit_one (w : Nat → BitVec 64) : CarryBit w (SlabLin.const 1#64) := by
  intro i hi; rw [eval_const]; exact one_bits i hi

theorem bit0_zero (w : Nat → BitVec 64) : bit0 w SlabLin.zero = 0 := by
  unfold bit0; rw [eval_zero]; rfl
theorem bit0_one (w : Nat → BitVec 64) : bit0 w (SlabLin.const 1#64) = 1 := by
  unfold bit0; rw [eval_const]; rfl

theorem carryBit_cases {w : Nat → BitVec 64} {c : SlabLin} (h : CarryBit w c) :
    (c.eval w = 0#64 ∧ bit0 w c = 0) ∨ (c.eval w = 1#64 ∧ bit0 w c = 1) := by
  unfold bit0
  cases h0 : (c.eval w).getLsbD 0
  · left
    refine ⟨?_, rfl⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; rw [h0]; rfl
    · rw [h i (by omega)]; simp
  · right
    refine ⟨?_, rfl⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; rw [h0]; rfl
    · rw [h i (by omega), one_bits i (by omega)]

/-- `(a + b) mod 2 ^ (64 n)`. -/
def addW (as bs : List SlabLin) : SlabM (List SlabLin) := do
  let r ← addChainW as bs SlabLin.zero
  return r.1

@[simp] theorem addW_pubIoRev (as bs : List SlabLin) (s : SlabSt) :
    ((addW as bs).run s).2.pubIoRev = s.pubIoRev := by
  simp [addW]

theorem mod_of_carry {L P co S : Nat} (hL : L < P) (hco : co ≤ 1) (h : L + P * co = S) :
    L = S % P := by
  rcases (by omega : co = 0 ∨ co = 1) with rfl | rfl
  · simp at h; subst h; exact (Nat.mod_eq_of_lt hL).symm
  · simp at h; subst h
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hL]

theorem addW_sound (w : Nat → BitVec 64) (as bs : List SlabLin) (hl : as.length = bs.length) :
    SlabSound w (addW as bs) (fun r => r.length = as.length ∧
      linsVal w r = (linsVal w as + linsVal w bs) % 2 ^ (64 * as.length)) := by
  unfold addW
  apply (addChainW_sound w as bs SlabLin.zero hl (carryBit_zero w)).step
  intro r ⟨hlen, _, hval⟩
  apply SlabSound.pure
  refine ⟨hlen, ?_⟩
  rw [bit0_zero, Nat.add_zero] at hval
  have hlt := linsVal_lt w r.1
  rw [hlen] at hlt
  exact mod_of_carry hlt (bit0_le w _) hval

/-- Complement every limb. -/
def notLins (bs : List SlabLin) : List SlabLin := bs.map (·.xor (SlabLin.const (BitVec.allOnes 64)))

theorem linsVal_notLins (w : Nat → BitVec 64) :
    ∀ bs : List SlabLin, linsVal w (notLins bs) = 2 ^ (64 * bs.length) - 1 - linsVal w bs
  | [] => rfl
  | b :: bs => by
    have ih := linsVal_notLins w bs
    have hlt := linsVal_lt w bs
    have hb := (b.eval w).isLt
    show ((b.xor (SlabLin.const (BitVec.allOnes 64))).eval w).toNat + 2 ^ 64 * linsVal w (notLins bs) =
      2 ^ (64 * (bs.length + 1)) - 1 - ((b.eval w).toNat + 2 ^ 64 * linsVal w bs)
    rw [eval_xor, eval_const, BitVec.xor_allOnes, BitVec.toNat_not, ih,
      show 2 ^ (64 * (bs.length + 1)) = 2 ^ 64 * 2 ^ (64 * bs.length) by
        rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]]
    generalize 2 ^ (64 * bs.length) = P at *
    generalize linsVal w bs = L at *
    have h1 : 2 ^ 64 * (P - 1 - L) = 2 ^ 64 * P - 2 ^ 64 - 2 ^ 64 * L := by
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one]
    have h2 : 2 ^ 64 * (L + 1) ≤ 2 ^ 64 * P := Nat.mul_le_mul_left _ hlt
    rw [h1]
    omega

/-- `(a - b) mod 2 ^ (64 n)` and the flag `a < b` (a linear form worth `0` or `1`). -/
def subW (as bs : List SlabLin) : SlabM (List SlabLin × SlabLin) := do
  let r ← addChainW as (notLins bs) (SlabLin.const 1#64)
  return (r.1, r.2.xor (SlabLin.const 1#64))

@[simp] theorem subW_pubIoRev (as bs : List SlabLin) (s : SlabSt) :
    ((subW as bs).run s).2.pubIoRev = s.pubIoRev := by
  simp [subW]

theorem subW_sound (w : Nat → BitVec 64) (as bs : List SlabLin) (hl : as.length = bs.length) :
    SlabSound w (subW as bs) (fun r => r.1.length = as.length ∧
      linsVal w r.1 = (linsVal w as + 2 ^ (64 * as.length) - linsVal w bs) % 2 ^ (64 * as.length) ∧
      CarryBit w r.2 ∧ (r.2.eval w).toNat = if linsVal w as < linsVal w bs then 1 else 0) := by
  unfold subW
  apply (addChainW_sound w as (notLins bs) (SlabLin.const 1#64) (by simp [notLins, hl])
    (carryBit_one w)).step
  intro r ⟨hlen, hcb, hval⟩
  apply SlabSound.pure
  rw [bit0_one, linsVal_notLins, ← hl] at hval
  have hA := linsVal_lt w as
  have hB := linsVal_lt w bs
  rw [← hl] at hB
  have hlt := linsVal_lt w r.1
  rw [hlen] at hlt
  have hco := bit0_le w r.2
  generalize 2 ^ (64 * as.length) = P at *
  have hP : 0 < P := by omega
  have hsum : linsVal w as + (P - 1 - linsVal w bs) + 1 = linsVal w as + P - linsVal w bs := by
    omega
  rw [hsum] at hval
  refine ⟨hlen, mod_of_carry hlt hco hval, ?_, ?_⟩
  · intro i hi
    rw [eval_xor, eval_const, BitVec.getLsbD_xor, hcb i hi, one_bits i hi]; rfl
  · have hx : ((r.2.xor (SlabLin.const 1#64)).eval w).toNat = 1 - bit0 w r.2 := by
      rw [eval_xor, eval_const]
      rcases carryBit_cases hcb with ⟨he, hb⟩ | ⟨he, hb⟩ <;> rw [he, hb] <;> rfl
    rw [hx]
    by_cases hab : linsVal w as < linsVal w bs
    · rw [if_pos hab]
      rcases (by omega : bit0 w r.2 = 0 ∨ bit0 w r.2 = 1) with h | h
      · rw [h]
      · rw [h, Nat.mul_one] at hval; omega
    · rw [if_neg hab]
      rcases (by omega : bit0 w r.2 = 0 ∨ bit0 w r.2 = 1) with h | h
      · rw [h, Nat.mul_zero, Nat.add_zero] at hval; omega
      · rw [h]

/-! ## Bitwise operations and the zero test -/

/-- Limb-wise AND of two values: one row and one word per limb. -/
def andW : List SlabLin → List SlabLin → SlabM (List SlabLin)
  | a :: as, b :: bs => do
    let v ← allocPrivWord
    emitRow ⟨a, b, v.lin⟩
    let r ← andW as bs
    return v.lin :: r
  | _, _ => pure []

@[simp] theorem andW_pubIoRev : ∀ (as bs : List SlabLin) (s : SlabSt),
    ((andW as bs).run s).2.pubIoRev = s.pubIoRev
  | a :: as, b :: bs, s => by
    simp only [andW, SlabM.run_bind, SlabM.run_pure]
    rw [andW_pubIoRev as bs]; rfl
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl

theorem andW_sound (w : Nat → BitVec 64) : ∀ (as bs : List SlabLin),
    SlabSound w (andW as bs) (fun r =>
      r.map (·.eval w) = List.zipWith (· &&& ·) (as.map (·.eval w)) (bs.map (·.eval w)))
  | a :: as, b :: bs => by
    unfold andW
    apply (allocPrivWord_sound w).step; intro v _
    apply (emitRow_sound w _).step; intro _ hrow
    apply (andW_sound w as bs).step; intro r hr
    apply SlabSound.pure
    have hv : v.val w = a.eval w &&& b.eval w := by
      have := hrow
      simp only [SlabAndRow.Sat, WWord.eval_lin] at this
      exact (BitVec.xor_eq_zero_iff.1 this).symm
    simp only [List.map_cons, List.zipWith_cons_cons, WWord.eval_lin, hv, hr]
  | [], _ => SlabSound.pure w _ rfl
  | _ :: _, [] => SlabSound.pure w _ rfl

/-- `a ∨ r` of a list of limbs, as one linear form over one AND word per limb. -/
def orAllW : List SlabLin → SlabM SlabLin
  | [] => pure SlabLin.zero
  | a :: as => do
    let r ← orAllW as
    let u ← allocPrivWord
    emitRow ⟨a, r, u.lin⟩
    return (a.xor r).xor u.lin

@[simp] theorem orAllW_pubIoRev : ∀ (as : List SlabLin) (s : SlabSt),
    ((orAllW as).run s).2.pubIoRev = s.pubIoRev
  | [], _ => rfl
  | a :: as, s => by
    simp only [orAllW, SlabM.run_bind, SlabM.run_pure, emitRow_pubIoRev, allocPrivWord_pubIoRev]
    exact orAllW_pubIoRev as s

theorem or_eq_xor_and (x y : BitVec 64) : x ||| y = x ^^^ y ^^^ (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

theorem orAllW_sound (w : Nat → BitVec 64) : ∀ as : List SlabLin,
    SlabSound w (orAllW as) (fun r => (r.eval w = 0#64 ↔ ∀ a ∈ as, a.eval w = 0#64))
  | [] => SlabSound.pure w _ (by simp [eval_zero])
  | a :: as => by
    unfold orAllW
    apply (orAllW_sound w as).step; intro r hr
    apply (allocPrivWord_sound w).step; intro u _
    apply (emitRow_sound w _).step; intro _ hrow
    apply SlabSound.pure
    have hu : u.val w = a.eval w &&& r.eval w := by
      have := hrow
      simp only [SlabAndRow.Sat, WWord.eval_lin] at this
      exact (BitVec.xor_eq_zero_iff.1 this).symm
    rw [eval_xor, eval_xor, WWord.eval_lin, hu, ← or_eq_xor_and, BitVec.or_eq_zero_iff, hr]
    simp

/-- The flag `1` when every limb is zero and `0` otherwise. -/
def isZeroW (as : List SlabLin) : SlabM SlabLin := do
  let t ← orAllW as
  let tw ← allocPrivWord
  emitRow (SlabAndRow.eqLin tw.lin t)
  let m ← isNonZeroMaskW tw
  let f ← allocPrivWord
  emitRow ⟨m.lin.xor (SlabLin.const (BitVec.allOnes 64)), SlabLin.const 1#64, f.lin⟩
  return f.lin

@[simp] theorem isZeroW_pubIoRev (as : List SlabLin) (s : SlabSt) :
    ((isZeroW as).run s).2.pubIoRev = s.pubIoRev := by
  simp [isZeroW]

theorem linsVal_eq_zero (w : Nat → BitVec 64) :
    ∀ as : List SlabLin, linsVal w as = 0 ↔ ∀ a ∈ as, a.eval w = 0#64
  | [] => by simp [linsVal]
  | a :: as => by
    rw [List.forall_mem_cons, ← linsVal_eq_zero w as]
    show (a.eval w).toNat + 2 ^ 64 * linsVal w as = 0 ↔ _
    constructor
    · intro h
      refine ⟨BitVec.eq_of_toNat_eq ?_, ?_⟩
      · rw [BitVec.toNat_zero]; omega
      · have : 2 ^ 64 * linsVal w as = 0 := by omega
        exact (Nat.mul_eq_zero.1 this).resolve_left (by decide)
    · rintro ⟨h1, h2⟩
      rw [h1, h2]; rfl

theorem isZeroW_sound (w : Nat → BitVec 64) (as : List SlabLin) :
    SlabSound w (isZeroW as) (fun f => CarryBit w f ∧
      (f.eval w).toNat = if linsVal w as = 0 then 1 else 0) := by
  unfold isZeroW
  apply (orAllW_sound w as).step; intro t ht
  apply (allocPrivWord_sound w).step; intro tw _
  apply (emitRow_sound w _).step; intro _ heq
  apply (isNonZeroMaskW_sound w tw).step; intro m hm
  apply (allocPrivWord_sound w).step; intro f _
  apply (emitRow_sound w _).step; intro _ hrow
  apply SlabSound.pure
  rw [eqLin_sat_iff, WWord.eval_lin] at heq
  have hf : f.val w = (m.val w ^^^ BitVec.allOnes 64) &&& 1#64 := by
    have := hrow
    simp only [SlabAndRow.Sat, WWord.eval_lin, eval_xor, eval_const] at this
    exact (BitVec.xor_eq_zero_iff.1 this).symm
  have hz : (tw.val w = 0#64) ↔ linsVal w as = 0 := by
    rw [linsVal_eq_zero, ← ht, heq]
  rw [WWord.eval_lin, hf, hm]
  by_cases h0 : linsVal w as = 0
  · rw [if_pos (hz.mpr h0), if_pos h0]
    refine ⟨fun i hi => ?_, rfl⟩
    rw [WWord.eval_lin, hf, hm, if_pos (hz.mpr h0)]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    rw [one_bits i hi]; simp
  · rw [if_neg (fun h => h0 (hz.mp h)), if_neg h0]
    refine ⟨fun i hi => ?_, rfl⟩
    rw [WWord.eval_lin, hf, hm, if_neg (fun h => h0 (hz.mp h))]
    simp only [BitVec.getLsbD_and]
    rw [one_bits i hi]; simp

/-- Allocate words equal to the limbs. -/
def materializeW : List SlabLin → SlabM (List WWord)
  | [] => pure []
  | a :: as => do
    let x ← allocPrivWord
    emitRow (SlabAndRow.eqLin x.lin a)
    let r ← materializeW as
    return x :: r

@[simp] theorem materializeW_pubIoRev : ∀ (as : List SlabLin) (s : SlabSt),
    ((materializeW as).run s).2.pubIoRev = s.pubIoRev
  | [], _ => rfl
  | a :: as, s => by
    simp only [materializeW, SlabM.run_bind, SlabM.run_pure]
    rw [materializeW_pubIoRev as]; rfl

theorem materializeW_sound (w : Nat → BitVec 64) : ∀ as : List SlabLin,
    SlabSound w (materializeW as) (fun r => r.map (·.val w) = as.map (·.eval w))
  | [] => SlabSound.pure w _ rfl
  | a :: as => by
    unfold materializeW
    apply (allocPrivWord_sound w).step; intro x _
    apply (emitRow_sound w _).step; intro _ hrow
    apply (materializeW_sound w as).step; intro r hr
    apply SlabSound.pure
    rw [eqLin_sat_iff, WWord.eval_lin] at hrow
    simp only [List.map_cons, hrow, hr]

end PanZk.Zkvm.Word256
