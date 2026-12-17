-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.LowerPath
import Dreggference.Evm.LowerStatement

/-!
# Exact word arithmetic for a transaction's envelope

The gadgets the plain-transfer circuit (`TxPlainCircuit`) checks a transaction's fee arithmetic
with, on values held as little-endian 64-bit limbs (`PanZk.Zkvm.Word256.linsVal`), every one
an exact statement about natural numbers:

* `eqW`: two values are equal; `addExactW`, `subExactW`: a sum without carry out, a
  difference without borrow (so the subtrahend is at most the minuend); `leW`: `a ≤ b`;
  `neW`: two values differ.
* `mulBitsW g i n acc p`: the product of the bits `i ..< i + n` of the word `g` with a value,
  by shift and add on AND rows (`mulBitsW_sound`): for a gas amount below `2 ^ 24` times a
  256-bit price, 24 conditional additions of the price, doubled at each step, in five limbs.
-/

namespace Dreggference.Evm.TxWords
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256
set_option autoImplicit false

/-! ## Equality, sums and differences -/

/-- Rows saying two lists of limbs hold the same words. -/
def eqW (xs ys : List SlabLin) : SlabM Unit := emitRows (List.zipWith SlabAndRow.eqLin xs ys)

theorem eqW_noPub (xs ys : List SlabLin) : Sym.NoPub (eqW xs ys) := Sym.NoPub.of fun _ => rfl

theorem eqRowsLin_vals (w : Nat → BitVec 64) : ∀ (xs ys : List SlabLin), xs.length = ys.length →
    (∀ r ∈ List.zipWith SlabAndRow.eqLin xs ys, r.Sat w) → xs.map (·.eval w) = ys.map (·.eval w)
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    rw [eqLin_sat_iff] at h
    simp only [List.map_cons, h.1, eqRowsLin_vals w xs ys (by simpa using hl) h.2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem eqW_sound (w : Nat → BitVec 64) (xs ys : List SlabLin) (hl : xs.length = ys.length) :
    SlabSound w (eqW xs ys) (fun _ => linsVal w xs = linsVal w ys) :=
  (emitRows_sound w _).weaken fun _ h => by
    rw [Sym.linsVal_eq_natLE, Sym.linsVal_eq_natLE, eqRowsLin_vals w xs ys hl h]

theorem bit0_of_zero (w : Nat → BitVec 64) (c : SlabLin) (h : c.eval w = 0#64) : bit0 w c = 0 := by
  unfold bit0; rw [h]; rfl

/-- `a + b` with no carry out. -/
def addExactW (xs ys : List SlabLin) : SlabM (List SlabLin) := do
  let r ← addChainW xs ys SlabLin.zero
  emitRow (SlabAndRow.eqLin r.2 SlabLin.zero)
  return r.1

theorem addExactW_noPub (xs ys : List SlabLin) : Sym.NoPub (addExactW xs ys) :=
  Sym.NoPub.bind (Sym.NoPub.of (addChainW_pubIoRev _ _ _)) fun _ =>
    Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => Sym.NoPub.pure _

theorem addExactW_sound (w : Nat → BitVec 64) (xs ys : List SlabLin) (hl : xs.length = ys.length) :
    SlabSound w (addExactW xs ys) (fun r => r.length = xs.length ∧
      linsVal w r = linsVal w xs + linsVal w ys) := by
  unfold addExactW
  apply (addChainW_sound w xs ys SlabLin.zero hl (carryBit_zero w)).step; intro r ⟨hlen, _, hval⟩
  apply (emitRow_sound w _).step; intro _ hrow
  apply SlabSound.pure
  rw [eqLin_sat_iff, eval_zero] at hrow
  rw [bit0_of_zero w _ hrow, bit0_zero] at hval
  exact ⟨hlen, by simpa using hval⟩

/-- `a - b` with no borrow. -/
def subExactW (xs ys : List SlabLin) : SlabM (List SlabLin) := do
  let r ← subW xs ys
  emitRow (SlabAndRow.eqLin r.2 SlabLin.zero)
  return r.1

theorem subExactW_noPub (xs ys : List SlabLin) : Sym.NoPub (subExactW xs ys) :=
  Sym.NoPub.bind (Sym.NoPub.of (subW_pubIoRev _ _)) fun _ =>
    Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => Sym.NoPub.pure _

theorem subExactW_sound (w : Nat → BitVec 64) (xs ys : List SlabLin) (hl : xs.length = ys.length) :
    SlabSound w (subExactW xs ys) (fun r => r.length = xs.length ∧ linsVal w ys ≤ linsVal w xs ∧
      linsVal w r = linsVal w xs - linsVal w ys) := by
  unfold subExactW
  apply (subW_sound w xs ys hl).step; intro r ⟨hlen, hval, _, hflag⟩
  apply (emitRow_sound w _).step; intro _ hrow
  apply SlabSound.pure
  rw [eqLin_sat_iff, eval_zero] at hrow
  rw [hrow] at hflag
  have hge : ¬ linsVal w xs < linsVal w ys := by
    intro h; rw [if_pos h] at hflag; exact absurd hflag (by decide)
  have hA := linsVal_lt w xs
  refine ⟨hlen, by omega, ?_⟩
  rw [hval]
  generalize 2 ^ (64 * xs.length) = P at *
  rw [show linsVal w xs + P - linsVal w ys = (linsVal w xs - linsVal w ys) + P by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `a ≤ b`. -/
def leW (xs ys : List SlabLin) : SlabM Unit := do
  let _ ← subExactW ys xs

theorem leW_noPub (xs ys : List SlabLin) : Sym.NoPub (leW xs ys) :=
  Sym.NoPub.bind (subExactW_noPub _ _) fun _ => Sym.NoPub.pure _

theorem leW_sound (w : Nat → BitVec 64) (xs ys : List SlabLin) (hl : xs.length = ys.length) :
    SlabSound w (leW xs ys) (fun _ => linsVal w xs ≤ linsVal w ys) := by
  unfold leW
  exact (subExactW_sound w ys xs hl.symm).step fun _ h => SlabSound.pure w _ h.2.1

/-! ## Values that differ -/

theorem natLE_inj : ∀ {xs ys : List (BitVec 64)}, xs.length = ys.length → Sym.natLE xs = Sym.natLE ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    simp only [Sym.natLE] at h
    have hx : x.toNat < 18446744073709551616 := x.isLt
    have hy : y.toNat < 18446744073709551616 := y.isLt
    rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl] at h
    have h1 : x.toNat = y.toNat := by omega
    have h2 : Sym.natLE xs = Sym.natLE ys := by omega
    rw [BitVec.eq_of_toNat_eq h1, natLE_inj (by simpa using hl) h2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem zip_xor_zero (w : Nat → BitVec 64) : ∀ (xs ys : List SlabLin), xs.map (·.eval w) = ys.map (·.eval w) →
    ∀ a ∈ List.zipWith SlabLin.xor xs ys, a.eval w = 0#64
  | [], _, _, a, ha => by simp at ha
  | _ :: _, [], _, a, ha => by simp at ha
  | x :: xs, y :: ys, h, a, ha => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zipWith_cons_cons, List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [eval_xor, h.1, BitVec.xor_self]
    · exact zip_xor_zero w xs ys h.2 a ha

/-- The two values differ. -/
def neW (xs ys : List SlabLin) : SlabM Unit := do
  let f ← isZeroW (List.zipWith SlabLin.xor xs ys)
  emitRow (SlabAndRow.eqLin f SlabLin.zero)

theorem neW_noPub (xs ys : List SlabLin) : Sym.NoPub (neW xs ys) :=
  Sym.NoPub.bind (Sym.NoPub.of (isZeroW_pubIoRev _)) fun _ => Sym.NoPub.of fun _ => rfl

theorem neW_sound (w : Nat → BitVec 64) (xs ys : List SlabLin) (hl : xs.length = ys.length) :
    SlabSound w (neW xs ys) (fun _ => linsVal w xs ≠ linsVal w ys) := by
  unfold neW
  apply (isZeroW_sound w _).step; intro f ⟨_, hf⟩
  refine (emitRow_sound w _).weaken fun _ hr heq => ?_
  rw [eqLin_sat_iff, eval_zero] at hr
  have hm : xs.map (·.eval w) = ys.map (·.eval w) := by
    rw [Sym.linsVal_eq_natLE, Sym.linsVal_eq_natLE] at heq
    exact natLE_inj (by simp [hl]) heq
  rw [if_pos ((linsVal_eq_zero w _).2 (zip_xor_zero w xs ys hm)), hr] at hf
  exact absurd hf (by decide)

/-! ## Small multiples -/

theorem sshiftRight63 (x : BitVec 64) :
    x.sshiftRight 63 = if x.getLsbD 63 then BitVec.allOnes 64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  have hb : (if 63 + i < 64 then x.getLsbD (63 + i) else x.getLsbD (64 - 1)) = x.getLsbD 63 := by
    split
    · have : i = 0 := by omega
      subst this; rfl
    · rfl
  rw [hb, show (!decide (64 ≤ i)) = true by simp; omega, Bool.true_and]
  by_cases h : x.getLsbD 63
  · rw [if_pos h, BitVec.getLsbD_allOnes, h]; simp [hi]
  · rw [if_neg h, BitVec.getLsbD_zero]; simpa using h

theorem mask_bit (g : BitVec 64) (i : Nat) (hi : i < 64) :
    (SlabShiftOp.sar 63).eval ((SlabShiftOp.sll (UInt8.ofNat (63 - i))).eval g) =
      if g.getLsbD i then BitVec.allOnes 64 else 0#64 := by
  have hu : (UInt8.ofNat (63 - i)).toNat = 63 - i := by simp; omega
  simp only [SlabShiftOp.eval, hu, show ¬ (63 - i ≥ 64) by omega, ite_false]
  rw [show min (UInt8.toNat 63) 63 = 63 from rfl, sshiftRight63, BitVec.getLsbD_shiftLeft]
  simp [show ¬ (63 < 63 - i) by omega, show 63 - (63 - i) = i by omega]

theorem linsVal_and_mask (w : Nat → BitVec 64) (m : SlabLin) (b : Bool)
    (hm : m.eval w = if b then BitVec.allOnes 64 else 0#64) (p d : List SlabLin)
    (hd : d.map (·.eval w) = List.zipWith (· &&& ·) ((List.replicate p.length m).map (·.eval w)) (p.map (·.eval w))) :
    d.length = p.length ∧ linsVal w d = if b then linsVal w p else 0 := by
  have hz : ∀ q : List (BitVec 64), List.zipWith (· &&& ·) (List.replicate q.length
      (if b then BitVec.allOnes 64 else 0#64)) q = if b then q else List.replicate q.length 0#64 := by
    intro q; induction q with
    | nil => cases b <;> rfl
    | cons x q ih =>
      cases b
      · simp only [Bool.false_eq_true, ite_false] at ih ⊢
        simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, BitVec.zero_and, ih]
      · simp only [ite_true] at ih ⊢
        simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, BitVec.allOnes_and, ih]
  rw [List.map_replicate, hm, show p.length = (p.map (·.eval w)).length by simp, hz] at hd
  have hl : d.length = p.length := by
    have := congrArg List.length hd; cases b <;> simpa using this
  refine ⟨hl, ?_⟩
  rw [Sym.linsVal_eq_natLE, Sym.linsVal_eq_natLE, hd]
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    generalize (p.map (·.eval w)).length = n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, Sym.natLE, ih]
  · rfl

/-- Add `p` into `acc` when bit `i` of `g` is set, double `p`, for bits `i ..< i + n`. -/
def mulBitsW (g : WWord) : Nat → Nat → List SlabLin → List SlabLin → SlabM (List SlabLin)
  | _, 0, acc, _ => pure acc
  | i, n + 1, acc, p => do
    let t ← allocPrivWord
    emitRow (SlabAndRow.eqLin t.lin (g.shift (.sll (UInt8.ofNat (63 - i)))))
    let d ← andW (List.replicate p.length (t.shift (.sar 63))) p
    let acc' ← addW acc d
    let p' ← addW p p
    mulBitsW g (i + 1) n acc' p'

theorem mulBitsW_noPub (g : WWord) : ∀ (i n : Nat) (acc p : List SlabLin), Sym.NoPub (mulBitsW g i n acc p)
  | _, 0, _, _ => Sym.NoPub.pure _
  | i, n + 1, acc, p => by
    unfold mulBitsW
    refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
    refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
    refine Sym.NoPub.bind (Sym.NoPub.of (andW_pubIoRev _ _)) fun _ => ?_
    refine Sym.NoPub.bind (Sym.NoPub.of (addW_pubIoRev _ _)) fun _ => ?_
    refine Sym.NoPub.bind (Sym.NoPub.of (addW_pubIoRev _ _)) fun _ => ?_
    exact mulBitsW_noPub g (i + 1) n _ _

theorem mod_two_pow_succ (g i : Nat) :
    g % 2 ^ (i + 1) = g % 2 ^ i + (if g.testBit i then 2 ^ i else 0) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  have : g / 2 ^ i % 2 = 0 ∨ g / 2 ^ i % 2 = 1 := by omega
  rcases this with h | h <;> simp [h]

/-- **Shift and add.** With `acc` holding `(g mod 2 ^ i) · P0` and `p` holding `2 ^ i · P0`, in
`k` limbs, and `2 ^ (i + n) · P0` below `2 ^ (64 k)`, the result holds `(g mod 2 ^ (i + n)) · P0`. -/
theorem mulBitsW_sound (w : Nat → BitVec 64) (g : WWord) (P0 k : Nat) :
    ∀ (n i : Nat) (acc p : List SlabLin), acc.length = k → p.length = k → i + n ≤ 64 →
      linsVal w acc = (g.val w).toNat % 2 ^ i * P0 → linsVal w p = 2 ^ i * P0 →
      2 ^ (i + n) * P0 < 2 ^ (64 * k) →
      SlabSound w (mulBitsW g i n acc p) (fun r => r.length = k ∧
        linsVal w r = (g.val w).toNat % 2 ^ (i + n) * P0)
  | 0, i, acc, p, ha, _, _, hacc, _, _ => SlabSound.pure w _ ⟨ha, by simpa using hacc⟩
  | n + 1, i, acc, p, ha, hp, hin, hacc, hpv, hb => by
    unfold mulBitsW
    apply (allocPrivWord_sound w).step; intro t _
    apply (emitRow_sound w _).step; intro _ ht
    have hm : (t.shift (.sar 63)).eval w = if (g.val w).getLsbD i then BitVec.allOnes 64 else 0#64 := by
      rw [eqLin_sat_iff, WWord.eval_lin, WWord.eval_shift] at ht
      rw [WWord.eval_shift, ht]
      exact mask_bit _ i (by omega)
    apply (andW_sound w _ p).step; intro d hd
    obtain ⟨hdl, hdv⟩ := linsVal_and_mask w _ _ hm p d hd
    apply (addW_sound w acc d (by omega)).step; intro acc' ⟨ha', hav⟩
    apply (addW_sound w p p rfl).step; intro p' ⟨hp', hpv'⟩
    have hP : 2 ^ (i + 1) * P0 ≤ 2 ^ (i + (n + 1)) * P0 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    have hmod : (g.val w).toNat % 2 ^ (i + 1) = (g.val w).toNat % 2 ^ i +
        (if (g.val w).getLsbD i then 2 ^ i else 0) := by
      rw [mod_two_pow_succ, BitVec.testBit_toNat]
    have hlt : (g.val w).toNat % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hsum : linsVal w acc + linsVal w d = (g.val w).toNat % 2 ^ (i + 1) * P0 := by
      rw [hacc, hdv, hpv, hmod]
      split <;> simp [Nat.add_mul]
    have hsum_lt : (g.val w).toNat % 2 ^ (i + 1) * P0 < 2 ^ (64 * k) := by
      have : (g.val w).toNat % 2 ^ (i + 1) < 2 ^ (i + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt this)) hP) hb
    have h2 : 2 ^ (i + 1) * P0 = 2 ^ i * P0 + 2 ^ i * P0 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.mul_assoc, Nat.two_mul]
    have hacc' : linsVal w acc' = (g.val w).toNat % 2 ^ (i + 1) * P0 := by
      rw [hav, ha, hsum, Nat.mod_eq_of_lt hsum_lt]
    have hp'' : linsVal w p' = 2 ^ (i + 1) * P0 := by
      rw [hpv', hp, hpv, ← h2, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hP hb)]
    have := mulBitsW_sound w g P0 k n (i + 1) acc' p' (by omega) (by omega) (by omega) hacc' hp''
      (by rw [show i + 1 + n = i + (n + 1) by omega]; exact hb)
    rw [show i + 1 + n = i + (n + 1) by omega] at this
    exact this

/-- The low `n` bits of `g` times the value of `p`, in the limbs of `p` (which the caller pads
so that the product fits). -/
def mulSmallW (g : WWord) (n : Nat) (p : List SlabLin) : SlabM (List SlabLin) :=
  mulBitsW g 0 n (List.replicate p.length SlabLin.zero) p

theorem linsVal_zeros (w : Nat → BitVec 64) (k : Nat) : linsVal w (List.replicate k SlabLin.zero) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, linsVal, ih, eval_zero]

theorem mulSmallW_noPub (g : WWord) (n : Nat) (p : List SlabLin) : Sym.NoPub (mulSmallW g n p) :=
  mulBitsW_noPub g 0 n _ _

theorem mulSmallW_sound (w : Nat → BitVec 64) (g : WWord) (n : Nat) (hn : n ≤ 64) (p : List SlabLin)
    (hb : 2 ^ n * linsVal w p < 2 ^ (64 * p.length)) :
    SlabSound w (mulSmallW g n p) (fun r => r.length = p.length ∧
      linsVal w r = (g.val w).toNat % 2 ^ n * linsVal w p) := by
  have := mulBitsW_sound w g (linsVal w p) p.length n 0 (List.replicate p.length SlabLin.zero) p
    (by simp) rfl (by omega) (by rw [linsVal_zeros, Nat.pow_zero, Nat.mod_one, Nat.zero_mul]) (by simp)
    (by simpa using hb)
  unfold mulSmallW; rw [Nat.zero_add] at this; exact this

#assert_std_axioms eqW_sound addExactW_sound subExactW_sound leW_sound neW_sound mulSmallW_sound

end Dreggference.Evm.TxWords
