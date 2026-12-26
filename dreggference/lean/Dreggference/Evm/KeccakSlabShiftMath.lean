-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabKernelSound

/-!
# The closed forms of a shift's bilinear weight

`bil op r ρ = ∑_dst eq(r, dst) eq(ρ, src_op(dst))` over the 64 bits of a word is the weight of a term read under `op`
(`WordRowsSpec.kernel`, `bil_kernel`). The contract computes it for the logical shifts, the rotation, the arithmetic shift and
the identity from six steps of the carry automaton of `x + s` (`dpv`). `dpv_sum`: the automaton's two values are the sums of
`eq(B, x) eq(A, x + s)` over the `x` without and with a carry out of bit 5. `bil_sll`, `bil_srl`, `bil_rotr`, `bil_sar`
and `bil_id` read the weights off them.
-/

namespace Dreggference.Evm.KeccakSlab.Run
open Dreggference.Evm.P3GateField (F)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit (SlabShiftOp)
open Dsig.Compiler.UniformRowBlockSound (eqVec)
set_option autoImplicit false

theorem two (x : F) : add x x = zero := P3GateField.two x

/-! ## Sums -/

theorem sumTo_add_fn (f g : Nat → F) : ∀ n, sumTo (fun i => add (f i) (g i)) n = add (sumTo f n) (sumTo g n)
  | 0 => (LawfulCommRing.zero_add _).symm
  | n + 1 => by
    show add (sumTo (fun i => add (f i) (g i)) n) (add (f n) (g n)) = add (add (sumTo f n) (f n)) (add (sumTo g n) (g n))
    rw [sumTo_add_fn f g n, LawfulCommRing.add_assoc, LawfulCommRing.add_assoc, ← LawfulCommRing.add_assoc (sumTo g n), LawfulCommRing.add_comm (sumTo g n),
      LawfulCommRing.add_assoc (f n)]

theorem sumTo_mul_fn (f : Nat → F) (c : F) : ∀ n, sumTo (fun i => mul (f i) c) n = mul (sumTo f n) c
  | 0 => (LawfulCommRing.zero_mul _).symm
  | n + 1 => by
    show add (sumTo (fun i => mul (f i) c) n) (mul (f n) c) = mul (add (sumTo f n) (f n)) c
    rw [sumTo_mul_fn f c n, LawfulCommRing.right_distrib]

theorem sumTo_cat (f : Nat → F) (m : Nat) : ∀ n, sumTo f (m + n) = add (sumTo f m) (sumTo (fun i => f (m + i)) n)
  | 0 => (LawfulCommRing.add_zero _).symm
  | n + 1 => by
    show add (sumTo f (m + n)) (f (m + n)) = add (sumTo f m) (add (sumTo (fun i => f (m + i)) n) (f (m + n)))
    rw [sumTo_cat f m n, LawfulCommRing.add_assoc]

/-! ## The automaton -/

/-- The values without and with a carry after the bits below `k` of `x + s`. -/
def dpv (A B : Nat → F) (s : Nat) : Nat → F × F
  | 0 => (one, zero)
  | k + 1 =>
    let v := dpv A B s k
    let p11 := mul (A k) (B k)
    let peq := add one (add (A k) (B k))
    let p10 := add (A k) p11
    let p01 := add (B k) p11
    if s.testBit k then (mul v.1 p10, add (mul v.1 p01) (mul v.2 peq)) else (add (mul v.2 p10) (mul v.1 peq), mul v.2 p01)

theorem eqN_mod (z : Nat → F) : ∀ (n x y : Nat), x % 2 ^ n = y % 2 ^ n → eqN z n x = eqN z n y
  | 0, _, _, _ => rfl
  | n + 1, x, y, h => by
    have b := congrArg (fun w => w.testBit n) h
    simp only [Nat.testBit_mod_two_pow, show decide (n < n + 1) = true by simp, Bool.true_and] at b
    have l := congrArg (fun w => w % 2 ^ n) h
    simp only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ n))] at l
    simp only [eqN]
    rw [eqN_mod z n x y l, b]

/-- The table over `a + b` variables is the product of the tables over the low `a` and the high `b`. -/
theorem eqN_split (z : Nat → F) (a : Nat) {x : Nat} (hx : x < 2 ^ a) (c : Nat) : ∀ b, eqN z (a + b) (2 ^ a * c + x) = mul (eqN z a x) (eqN (fun j => z (a + j)) b c)
  | 0 => by
    show eqN z a _ = mul _ one
    rw [LawfulCommRing.mul_one]; exact eqN_mod z a _ _ (by rw [Nat.mul_add_mod])
  | b + 1 => by
    show mul (eqN z (a + b) _) _ = mul (eqN z a x) (mul (eqN (fun j => z (a + j)) b c) _)
    rw [eqN_split z a hx c b, LawfulCommRing.mul_assoc]
    congr 2
    show (if (2 ^ a * c + x).testBit (a + b) then z (a + b) else add one (z (a + b))) = _
    rw [show (2 ^ a * c + x).testBit (a + b) = c.testBit b by rw [Nat.testBit_two_pow_mul_add _ hx, ite_eq_right (by omega), show a + b - a = b by omega]]

/-- The part of the sum with carry `c` out of the bits below `k`. -/
def part (A B : Nat → F) (s k c : Nat) : F :=
  sumTo (fun x => if (x + s % 2 ^ k) / 2 ^ k = c then mul (eqN B k x) (eqN A k (x + s)) else zero) (2 ^ k)

theorem factor (o p a b c d : F) : add (mul (mul o a) (mul p b)) (mul (mul o c) (mul p d)) = mul (mul o p) (add (mul a b) (mul c d)) := by
  rw [LawfulCommRing.left_distrib]
  congr 1 <;> (rw [LawfulCommRing.mul_assoc, LawfulCommRing.mul_assoc]; congr 1; rw [← LawfulCommRing.mul_assoc, ← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm p])

theorem part_step (A B : Nat → F) (s k c : Nat) (hc : c < 2) : part A B s (k + 1) c =
    add (mul (part A B s k 0) (add (if ((s.testBit k).toNat) / 2 = c then mul (add one (B k)) (if (s.testBit k).toNat % 2 = 1 then A k else add one (A k)) else zero)
        (if (1 + (s.testBit k).toNat) / 2 = c then mul (B k) (if (1 + (s.testBit k).toNat) % 2 = 1 then A k else add one (A k)) else zero)))
      (mul (part A B s k 1) (add (if (1 + (s.testBit k).toNat) / 2 = c then mul (add one (B k)) (if (1 + (s.testBit k).toNat) % 2 = 1 then A k else add one (A k)) else zero)
        (if (2 + (s.testBit k).toNat) / 2 = c then mul (B k) (if (2 + (s.testBit k).toNat) % 2 = 1 then A k else add one (A k)) else zero))) := by
  unfold part
  rw [← sumTo_mul_fn, ← sumTo_mul_fn, ← sumTo_add_fn, Nat.pow_succ, show 2 ^ k * 2 = 2 ^ k + 2 ^ k by omega, sumTo_cat, ← sumTo_add_fn]
  refine sumTo_congr _ fun x hx => ?_
  have hp := Nat.two_pow_pos k
  have hs : s % (2 ^ k + 2 ^ k) = s % 2 ^ k + 2 ^ k * (s.testBit k).toNat := by
    rw [show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    congr 2
    rcases Nat.mod_two_eq_zero_or_one (s / 2 ^ k) with h | h <;> simp [h]
  generalize hσ : (s.testBit k).toNat = σ at *
  have hσ2 : σ < 2 := by rw [← hσ]; cases s.testBit k <;> decide
  -- the carry in, and the sum's bit `k`
  have hr : (x + s % 2 ^ k) / 2 ^ k < 2 := by rw [Nat.div_lt_iff_lt_mul hp]; have := Nat.mod_lt s hp; omega
  have carry : ∀ u, (x + 2 ^ k * u + s % (2 ^ k + 2 ^ k)) / (2 ^ k + 2 ^ k) = ((x + s % 2 ^ k) / 2 ^ k + u + σ) / 2 := fun u => by
    rw [hs, show 2 ^ k + 2 ^ k = 2 ^ k * 2 by omega, ← Nat.div_div_eq_div_mul,
      show x + 2 ^ k * u + (s % 2 ^ k + 2 ^ k * σ) = (x + s % 2 ^ k) + 2 ^ k * (u + σ) by rw [Nat.mul_add]; omega, Nat.add_mul_div_left _ _ hp, Nat.add_assoc]
  have bit : ∀ u, (x + 2 ^ k * u + s).testBit k = decide (((x + s % 2 ^ k) / 2 ^ k + u + σ) % 2 = 1) := fun u => by
    have e : (x + 2 ^ k * u + s) / 2 ^ k = (x + s % 2 ^ k) / 2 ^ k + u + s / 2 ^ k := by
      conv => lhs; rw [← Nat.mod_add_div s (2 ^ k)]
      rw [show x + 2 ^ k * u + (s % 2 ^ k + 2 ^ k * (s / 2 ^ k)) = (x + s % 2 ^ k) + 2 ^ k * (u + s / 2 ^ k) by rw [Nat.mul_add]; omega, Nat.add_mul_div_left _ _ hp, Nat.add_assoc]
    rw [Nat.testBit_eq_decide_div_mod_eq, e, ← hσ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (s / 2 ^ k) with h | h <;> (rw [decide_eq_decide]; simp [h]; omega)
  have low : ∀ u, eqN A k (x + 2 ^ k * u + s) = eqN A k (x + s) := fun u => eqN_mod A k _ _ (by rw [show x + 2 ^ k * u + s = x + s + 2 ^ k * u by omega, Nat.add_mul_mod_self_left])
  have b0 : x.testBit k = false := Nat.testBit_lt_two_pow hx
  have b1 : (2 ^ k + x).testBit k = true := by rw [Nat.testBit_two_pow_add_eq, b0]; rfl
  have c0 := carry 0; have c1 := carry 1; have t0 := bit 0; have t1 := bit 1; have l0 := low 0; have l1 := low 1
  rw [Nat.mul_zero, Nat.add_zero] at c0 t0 l0
  rw [Nat.mul_one, Nat.add_comm x (2 ^ k)] at c1 t1 l1
  simp only [eqN, b0, b1, c0, c1, t0, t1, l1, eqN_low B k k x (Nat.le_refl _), Bool.false_eq_true, ite_true, ite_false, decide_eq_true_eq, Nat.add_zero]
  generalize (x + s % 2 ^ k) / 2 ^ k = q at *
  have zm := fun a : F => LawfulCommRing.zero_mul a
  have za := fun a : F => LawfulCommRing.zero_add a
  have az := fun a : F => LawfulCommRing.add_zero a
  have mz := fun a : F => LawfulCommRing.mul_zero a
  have hf := factor (eqN B k x) (eqN A k (x + s))
  have hg : ∀ a b : F, mul (mul (eqN B k x) a) (mul (eqN A k (x + s)) b) = mul (mul (eqN B k x) (eqN A k (x + s))) (mul a b) := fun a b => by
    have := hf a b zero zero; simpa only [mz, zm, az] using this
  clear carry bit low hs b0 b1 l0 l1 c0 c1 t0 t1 hσ
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> rcases (by omega : σ = 0 ∨ σ = 1) with rfl | rfl <;> rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.zero_div, Nat.zero_mod, Nat.zero_ne_one, Nat.one_ne_zero, Nat.zero_add, ite_true, ite_false, mz, zm, za, az, hf, hg] <;>
    exact (LawfulCommRing.left_distrib _ _ _).symm

theorem p10_eq (a b : F) : mul (add one b) a = add a (mul a b) := by
  rw [LawfulCommRing.right_distrib, LawfulCommRing.one_mul, LawfulCommRing.mul_comm b]
theorem p01_eq (a b : F) : mul b (add one a) = add b (mul a b) := by
  rw [LawfulCommRing.left_distrib, LawfulCommRing.mul_one, LawfulCommRing.mul_comm b]
theorem peq_eq (a b : F) : add (mul (add one b) (add one a)) (mul b a) = add one (add a b) := by
  rw [LawfulCommRing.right_distrib, LawfulCommRing.one_mul, LawfulCommRing.left_distrib, LawfulCommRing.mul_one, LawfulCommRing.add_assoc, LawfulCommRing.add_assoc b, two,
    LawfulCommRing.add_zero, LawfulCommRing.add_assoc]

/-- **The automaton computes the two sums.** -/
theorem dpv_sum (A B : Nat → F) (s : Nat) : ∀ k, dpv A B s k = (part A B s k 0, part A B s k 1)
  | 0 => by
    have z := LawfulCommRing.zero_add (one : F)
    simp only [dpv, part, Nat.pow_zero, Nat.mod_one, sumTo, eqN, Nat.div_one, ite_true, LawfulCommRing.mul_one, z]
    rw [ite_eq_right (by decide), LawfulCommRing.zero_add]
  | k + 1 => by
    have zm := fun a : F => LawfulCommRing.zero_mul a
    have za := fun a : F => LawfulCommRing.zero_add a
    have az := fun a : F => LawfulCommRing.add_zero a
    have mz := fun a : F => LawfulCommRing.mul_zero a
    rw [dpv, dpv_sum A B s k, part_step A B s k 0 (by decide), part_step A B s k 1 (by decide)]
    cases s.testBit k
    · simp only [Bool.toNat_false, Bool.false_eq_true, ite_false, ite_true, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.zero_div, Nat.zero_mod, Nat.zero_ne_one, Nat.one_ne_zero,
        mz, za, az, peq_eq (A k) (B k), p10_eq (A k) (B k), p01_eq (A k) (B k)]
      rw [LawfulCommRing.add_comm (mul (part A B s k 0) _)]
    · simp only [Bool.toNat_true, ite_false, ite_true, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.zero_ne_one, Nat.one_ne_zero, mz, za, az, peq_eq (A k) (B k), p10_eq (A k) (B k), p01_eq (A k) (B k)]

/-! ## The weights -/

/-- The bilinear weight of a term's shift. -/
def bil (op : SlabShiftOp) (r ρ : Nat → F) : F :=
  sumTo (fun dst => match op.src dst with | some s => mul (eqN r 6 dst) (eqN ρ 6 s) | none => zero) 64

theorem bil_kernel (op : SlabShiftOp) (r ρ : Nat → F) :
    Dsig.Verifier.WordRowsSpec.kernel (Dsig.Verifier.WordRowsSpec.packOp op) ((List.range 6).map r) ((List.range 6).map ρ) = bil op r ρ := by
  refine sumTo_congr 64 fun dst hd => ?_
  rw [Dsig.Verifier.WordRowsSpec.srcBit_packOp op dst hd]
  cases op.src dst with
  | none => rfl
  | some s => simp only [eqN_eqVec]

theorem part_low (A B : Nat → F) {s : Nat} (hs : s < 64) : part A B s 6 0 = sumTo (fun x => if x + s < 64 then mul (eqN B 6 x) (eqN A 6 (x + s)) else zero) 64 := by
  refine sumTo_congr 64 fun x hx => ?_
  rw [show s % 2 ^ 6 = s from Nat.mod_eq_of_lt hs]
  by_cases h : x + s < 64
  · rw [ite_eq_left (show (x + s) / 2 ^ 6 = 0 from Nat.div_eq_of_lt h), ite_eq_left h]
  · rw [ite_eq_right (show ¬ (x + s) / 2 ^ 6 = 0 by omega), ite_eq_right h]

theorem bil_srl (r ρ : Nat → F) {s : UInt8} (hs : s.toNat < 64) : bil (.srl s) r ρ = (dpv ρ r s.toNat 6).1 := by
  rw [dpv_sum, part_low _ _ hs]
  refine sumTo_congr 64 fun x hx => ?_
  simp only [SlabShiftOp.src]
  by_cases h : x + s.toNat < 64
  · rw [ite_eq_left (show s.toNat + x < 64 by omega), ite_eq_left h, Nat.add_comm s.toNat x]
  · rw [ite_eq_right (show ¬ s.toNat + x < 64 by omega), ite_eq_right h]

theorem bil_sll (r ρ : Nat → F) {s : UInt8} (hs : s.toNat < 64) : bil (.sll s) r ρ = (dpv r ρ s.toNat 6).1 := by
  rw [dpv_sum, part_low _ _ hs]
  unfold bil
  obtain ⟨e, he⟩ : ∃ e, 64 = s.toNat + e := ⟨64 - s.toNat, by omega⟩
  rw [show sumTo _ 64 = sumTo _ (s.toNat + e) by rw [← he], sumTo_cat]
  rw [show sumTo (fun x => if x + s.toNat < 64 then mul (eqN ρ 6 x) (eqN r 6 (x + s.toNat)) else zero) 64 =
    sumTo (fun x => if x + s.toNat < 64 then mul (eqN ρ 6 x) (eqN r 6 (x + s.toNat)) else zero) (e + s.toNat) by rw [Nat.add_comm e, ← he], sumTo_cat]
  rw [sumTo_eq_zero s.toNat fun x hx => by simp only [SlabShiftOp.src]; rw [ite_eq_right (show ¬ s.toNat ≤ x by omega)],
    sumTo_eq_zero (f := fun i => if e + i + s.toNat < 64 then _ else zero) s.toNat fun x hx => by rw [ite_eq_right (by omega)], LawfulCommRing.zero_add, LawfulCommRing.add_zero]
  refine sumTo_congr e fun x hx => ?_
  simp only [SlabShiftOp.src]
  rw [ite_eq_left (show s.toNat ≤ s.toNat + x by omega), ite_eq_left (show x + s.toNat < 64 by omega), Nat.add_sub_cancel_left, LawfulCommRing.mul_comm, Nat.add_comm x]

theorem bil_rotr (r ρ : Nat → F) {s : UInt8} (hs : s.toNat < 64) : bil (.rotr64 s) r ρ = add (dpv ρ r s.toNat 6).1 (dpv ρ r s.toNat 6).2 := by
  rw [dpv_sum]
  show _ = add (part _ _ _ _ _) (part _ _ _ _ _)
  unfold part
  rw [← sumTo_add_fn]
  refine sumTo_congr 64 fun x hx => ?_
  have hx : x < 64 := hx
  simp only [SlabShiftOp.src]
  rw [show s.toNat % 2 ^ 6 = s.toNat from Nat.mod_eq_of_lt hs, eqN_mod ρ 6 ((x + s.toNat) % 64) (x + s.toNat) (Nat.mod_mod _ _)]
  by_cases h : x + s.toNat < 64
  · rw [ite_eq_left (show (x + s.toNat) / 2 ^ 6 = 0 from Nat.div_eq_of_lt h), ite_eq_right (show ¬ (x + s.toNat) / 2 ^ 6 = 1 by omega), LawfulCommRing.add_zero]
  · rw [ite_eq_right (show ¬ (x + s.toNat) / 2 ^ 6 = 0 by omega), ite_eq_left (show (x + s.toNat) / 2 ^ 6 = 1 by omega), LawfulCommRing.zero_add]

/-- An arithmetic right shift is the logical one, and bit 63 at the top positions. -/
theorem bil_sar (r ρ : Nat → F) {s : UInt8} (hs : s.toNat < 64) :
    bil (.sar s) r ρ = add (dpv ρ r s.toNat 6).1 (mul (sumTo (fun j => eqN r 6 (64 - s.toNat + j)) s.toNat) (eqN ρ 6 63)) := by
  rw [dpv_sum, part_low _ _ hs]
  unfold bil
  obtain ⟨e, he⟩ : ∃ e, 64 = e + s.toNat := ⟨64 - s.toNat, by omega⟩
  rw [show sumTo _ 64 = sumTo _ (e + s.toNat) by rw [← he], sumTo_cat,
    show sumTo (fun x => if x + s.toNat < 64 then mul (eqN r 6 x) (eqN ρ 6 (x + s.toNat)) else zero) 64 =
      sumTo (fun x => if x + s.toNat < 64 then mul (eqN r 6 x) (eqN ρ 6 (x + s.toNat)) else zero) (e + s.toNat) by rw [← he], sumTo_cat,
    sumTo_eq_zero (f := fun i => if e + i + s.toNat < 64 then _ else zero) s.toNat fun x hx => by rw [ite_eq_right (by omega)], LawfulCommRing.add_zero, ← sumTo_mul_fn]
  refine congr (congrArg add ?_) ?_
  · refine sumTo_congr e fun x hx => ?_
    simp only [SlabShiftOp.src]
    rw [ite_eq_left (show min s.toNat 63 + x < 64 by omega), ite_eq_left (show x + s.toNat < 64 by omega), show min s.toNat 63 + x = x + s.toNat by omega]
  · refine sumTo_congr s.toNat fun x hx => ?_
    simp only [SlabShiftOp.src]
    rw [ite_eq_right (show ¬ min s.toNat 63 + (e + x) < 64 by omega), show 64 - s.toNat + x = e + x by omega]

theorem dpv_zero (A B : Nat → F) : ∀ k, dpv A B 0 k = (eqq A B k, zero)
  | 0 => rfl
  | k + 1 => by
    simp only [dpv, dpv_zero A B k, Nat.zero_testBit, Bool.false_eq_true, ite_false, eqq, LawfulCommRing.zero_mul, LawfulCommRing.zero_add]

theorem bil_id (r ρ : Nat → F) : bil .id r ρ = eqq r ρ 6 := by
  have h := bil_srl ρ r (s := 0) (by decide)
  have e : (dpv r ρ 0 6).1 = eqq r ρ 6 := by rw [dpv_zero]
  rw [show (0 : UInt8).toNat = 0 from rfl, e] at h
  rw [← h]
  refine sumTo_congr 64 fun x hx => ?_
  simp only [SlabShiftOp.src]
  rw [ite_eq_left (show (0 : UInt8).toNat + x < 64 by show 0 + x < 64; omega), show (0 : UInt8).toNat + x = x by show 0 + x = x; omega, LawfulCommRing.mul_comm]

#assert_std_axioms dpv_sum bil_sll bil_srl bil_rotr bil_sar bil_id bil_kernel

end Dreggference.Evm.KeccakSlab.Run
