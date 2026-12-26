-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import PanZk.ZkLean.AgileVerifier
import PanZk.ZkLean.KernelData

/-!
# PanZk.ZkLean.AgileVerifierChain — what admission refuses, what a run of a cell keeps, and the machine

About the statements of `PanZk.ZkLean.AgileVerifier`, none of this exported:

* `alu64_lawful`: the 64-bit unit of the machine (`alu64`: wrapping sum, difference and product, the high
  word of a product, comparison, the bitwise operations, shifts, a rotation and the carry-less product) is
  `Lawful`, with a law for each of the thirteen. So a statement proved for every lawful unit is about this one.
* What has no proof, whatever the kernel is shown: the verifier that accepts nothing (`dead_verifier_refuted`),
  the one that does not check the assets' equations (`minting_verifier_refuted`), the one whose signature is
  not over the step (`leaky_auth_refuted`), an external verifier the identity does not permit
  (`unpermitted_label_refuted`), and a permitted one taken to stand for another program (`relabelled_refuted`).
* `dig_binds`: two steps with one digest are one step (context, roots, flows), or both computations hashed
  different blocks to the same image. So a signature on a digest is a signature of one step at one place in one history.
* `sound_located`: against a round-by-round sound verifier, an accepted transcript gives the property or
  names the round whose challenge was one of the few bad ones (`bad_few`). `lucky_count` counts: of the
  `R ^ n` ways to answer `n` queries, each with at most `b` bad answers whatever was answered before, at most
  `n * b * R ^ (n - 1)` have a bad answer. That is the bound for a prover that restarts as it likes: its
  queries are the `n`.
* `genealogy_chain_sound`: a cell's verifier, key and layout may be replaced any number of times, each
  replacement admitted for the one identity and carried by a checked change of layout. Whatever the chain of
  replacements, a state opens the root it ends with, reached from the first state by steps within the floor
  of the identity's ports and by changes of layout that read the same at every port, or a collision of two
  recorded blocks or a bad challenge is named at the step that used it. The interpreter must separate
  all unrecorded blocks (`QueryCover`), and each verifier must meet its labels (`LobCost`).
* A replacement is one of two things. An `upgrade` is signed by the holder of every key, and is carried by a
  verifier of the change of layout. An `improve` is signed by nobody: it comes with programs that take every
  state and every proof of the verifier in force to the new one's, and back (`Equivalent`, which is
  `ParetoEquiv`). `existential_exit_ransom_counterexample` is why admission and a carried layout are not enough
  without a signature: the tree's verifier that also asks for two factors of a number is admitted whenever the
  number has two, and its layout is the tree's, yet every proof that it takes has the factors in it, and
  nobody learns them from a certificate. `paretoEquiv_eliminates_ransom` translates proofs for any
  equivalent pair after re-signing, with exceptions at the two decoded source openings.
  `chain_tree_eliminates_ransom` specializes this to the wallet when the hash is injective. `pareto_lock_is_public`
  shows that an improvement to the verifier asking for the factors has them in its public programs.
-/

namespace PanZk.ZkLean.AgileVerifier

set_option autoImplicit false
set_option maxRecDepth 8192

open PanZk.ZkLean.VkRefinement (add mul)
open PanZk.ZkLean.VaultFloor (Bits num add_eq mul_eq)

/-! ## Reading the encoded connectives -/

theorem absurd_iff : Absurd ↔ False := ⟨fun h => Nat.succ_ne_zero 0 (Eq.symm h), False.elim⟩

theorem either_iff {a b : Prop} : Either a b ↔ a ∨ b := ⟨fun h => h _ Or.inl Or.inr, fun h _ f g => h.elim f g⟩

theorem lt_iff {a b : Nat} : Lt a b ↔ a < b := by
  constructor
  · rintro ⟨d, h⟩
    rw [add_eq] at h
    simp only [Nat.succ_eq_add_one] at h
    omega
  · intro h
    refine ⟨b - a - 1, ?_⟩
    rw [add_eq]
    simp only [Nat.succ_eq_add_one]
    omega

theorem le_iff {a b : Nat} : Le a b ↔ a ≤ b := by
  constructor
  · rintro ⟨d, h⟩
    rw [add_eq] at h
    omega
  · intro h
    refine ⟨b - a, ?_⟩
    rw [add_eq]
    omega

/-! ## The 64-bit unit -/

/-- The carry-less product of `a` with the low `n` bits of `b`. -/
def clmulTo (a : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, b => 2 * clmulTo a n (b / 2) ^^^ (if b % 2 = 1 then a else 0)

/-- The carry-less product of two words, 127 bits. -/
def clmul (a b : Nat) : Nat := clmulTo a 64 b

def op64 (o : Nat) (a b : BitVec 64) : BitVec 64 :=
  match o with
  | 0 => a + b
  | 1 => a - b
  | 2 => a * b
  | 3 => BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)
  | 4 => if a.toNat < b.toNat then 1#64 else 0#64
  | 5 => a ^^^ b
  | 6 => a &&& b
  | 7 => a ||| b
  | 8 => a <<< (b.toNat % 64)
  | 9 => a >>> (b.toNat % 64)
  | 10 => BitVec.ofNat 64 (clmul a.toNat b.toNat)
  | 11 => BitVec.ofNat 64 (clmul a.toNat b.toNat / 2 ^ 64)
  | 12 => a.rotateLeft (b.toNat % 64)
  | _ => 0#64

/-- **The 64-bit unit of the machine**: operation `o` on the low words of two cells. -/
def alu64 (o a b : Nat) : Nat := (op64 o (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)).toNat

theorem pow2_eq (n : Nat) : pow2 n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show add (pow2 n) (pow2 n) = _
    rw [ih, add_eq, Nat.pow_succ]
    omega

theorem num_b0 (r : Bits) : num (.b0 r) = num r + num r := by
  show add _ _ = _
  rw [add_eq]
  rfl

theorem num_b1 (r : Bits) : num (.b1 r) = num r + num r + 1 := by
  show Nat.succ (add _ _) = _
  rw [add_eq]
  rfl

theorem sixtyFour_eq : sixtyFour = 64 := by
  have z : num .nil = 0 := rfl
  unfold sixtyFour
  simp only [num_b0, num_b1, z]

theorem two64_eq : two64 = 2 ^ 64 := by
  unfold two64
  rw [sixtyFour_eq]
  exact pow2_eq 64

theorem alu64_lt (o a b : Nat) : alu64 o a b < 2 ^ 64 := (op64 o _ _).isLt

/-- The sum, the difference, the product and the comparison of the machine's unit. -/
theorem alu64_arith : Arith alu64 := by
  refine ⟨fun o a b => ?_, fun a b ha hb => ?_, fun a b ha hb hle => ?_, fun a b ha hb => ?_, fun a b ha hb => ?_⟩
  · rw [lt_iff, two64_eq]
    exact alu64_lt o a b
  · rw [lt_iff, two64_eq] at ha hb
    have e : alu64 Nat.zero a b = (a + b) % 2 ^ 64 := by
      show (BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    refine ⟨(a + b) / 2 ^ 64, ?_⟩
    rw [add_eq, mul_eq, add_eq, two64_eq, e]
    omega
  · rw [lt_iff, two64_eq] at ha hb
    rw [le_iff] at hle
    have e : alu64 (Nat.succ Nat.zero) a b = a - b := by
      show (BitVec.ofNat 64 a - BitVec.ofNat 64 b).toNat = _
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      omega
    rw [add_eq, e]
    omega
  · rw [lt_iff, two64_eq] at ha hb
    have lo : alu64 (Nat.succ (Nat.succ Nat.zero)) a b = a * b % 2 ^ 64 := by
      show (BitVec.ofNat 64 a * BitVec.ofNat 64 b).toNat = _
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    have hi : alu64 (Nat.succ (Nat.succ (Nat.succ Nat.zero))) a b = a * b / 2 ^ 64 := by
      show (BitVec.ofNat 64 ((BitVec.ofNat 64 a).toNat * (BitVec.ofNat 64 b).toNat / 2 ^ 64)).toNat = _
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha hb))
    rw [add_eq, mul_eq, mul_eq, two64_eq, lo, hi]
    generalize a * b = t
    omega
  · rw [lt_iff, two64_eq] at ha hb
    have e : alu64 (Nat.succ (Nat.succ (Nat.succ (Nat.succ Nat.zero)))) a b = if a < b then 1 else 0 := by
      show (if (BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat then 1#64 else 0#64).toNat = _
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      split <;> rfl
    rw [either_iff, lt_iff, le_iff, e]
    by_cases h : a < b
    · exact .inl ⟨by simp [h], h⟩
    · exact .inr ⟨by simp [h], by omega⟩

/-! ## Bit by bit -/

theorem tb_even (a i : Nat) : (2 * a).testBit (i + 1) = a.testBit i := by
  rw [Nat.testBit_succ, Nat.mul_div_cancel_left a (by decide)]

theorem tb_odd (a i : Nat) : (2 * a + 1).testBit (i + 1) = a.testBit i := by
  rw [Nat.testBit_succ, show (2 * a + 1) / 2 = a by omega]

theorem tb_even0 (a : Nat) : (2 * a).testBit 0 = false := by
  rw [Nat.testBit_zero]
  exact decide_eq_false (by omega)

theorem tb_odd0 (a : Nat) : (2 * a + 1).testBit 0 = true := by
  rw [Nat.testBit_zero]
  exact decide_eq_true (by omega)

theorem bits_xor (a b : Nat) :
    2 * a ^^^ 2 * b = 2 * (a ^^^ b) ∧ (2 * a + 1) ^^^ 2 * b = 2 * (a ^^^ b) + 1 ∧ 2 * a ^^^ (2 * b + 1) = 2 * (a ^^^ b) + 1 ∧
      (2 * a + 1) ^^^ (2 * b + 1) = 2 * (a ^^^ b) + 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply Nat.eq_of_testBit_eq
    intro i
    cases i <;> simp [Nat.testBit_xor, tb_even, tb_odd]

theorem bits_and (a b : Nat) :
    2 * a &&& 2 * b = 2 * (a &&& b) ∧ (2 * a + 1) &&& 2 * b = 2 * (a &&& b) + 0 ∧ 2 * a &&& (2 * b + 1) = 2 * (a &&& b) + 0 ∧
      (2 * a + 1) &&& (2 * b + 1) = 2 * (a &&& b) + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply Nat.eq_of_testBit_eq
    intro i
    cases i <;> simp [Nat.testBit_and, tb_even, tb_odd]

theorem bits_or (a b : Nat) :
    2 * a ||| 2 * b = 2 * (a ||| b) ∧ (2 * a + 1) ||| 2 * b = 2 * (a ||| b) + 1 ∧ 2 * a ||| (2 * b + 1) = 2 * (a ||| b) + 1 ∧
      (2 * a + 1) ||| (2 * b + 1) = 2 * (a ||| b) + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply Nat.eq_of_testBit_eq
    intro i
    cases i <;> simp [Nat.testBit_or, tb_even, tb_odd]

theorem alu_xor {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : alu64 5 a b = a ^^^ b := by
  show (BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b).toNat = _
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem alu_and {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : alu64 6 a b = a &&& b := by
  show (BitVec.ofNat 64 a &&& BitVec.ofNat 64 b).toNat = _
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem alu_or {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : alu64 7 a b = a ||| b := by
  show (BitVec.ofNat 64 a ||| BitVec.ofNat 64 b).toNat = _
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-! ## Shifts -/

theorem amount (b : Nat) : (BitVec.ofNat 64 (b + 64)).toNat % 64 = (BitVec.ofNat 64 b).toNat % 64 := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem alu_cyclic (o a b : Nat) (ho : o = 8 ∨ o = 9 ∨ o = 12) : alu64 o a (b + 64) = alu64 o a b := by
  rcases ho with rfl | rfl | rfl
  · show (BitVec.ofNat 64 a <<< ((BitVec.ofNat 64 (b + 64)).toNat % 64)).toNat = (BitVec.ofNat 64 a <<< ((BitVec.ofNat 64 b).toNat % 64)).toNat
    rw [amount]
  · show (BitVec.ofNat 64 a >>> ((BitVec.ofNat 64 (b + 64)).toNat % 64)).toNat = (BitVec.ofNat 64 a >>> ((BitVec.ofNat 64 b).toNat % 64)).toNat
    rw [amount]
  · show ((BitVec.ofNat 64 a).rotateLeft ((BitVec.ofNat 64 (b + 64)).toNat % 64)).toNat = ((BitVec.ofNat 64 a).rotateLeft ((BitVec.ofNat 64 b).toNat % 64)).toNat
    rw [amount]

theorem small {k : Nat} (hk : k < 64) : (BitVec.ofNat 64 k).toNat % 64 = k := by
  rw [BitVec.toNat_ofNat]
  omega

theorem alu_shl {a k : Nat} (ha : a < 2 ^ 64) (hk : k < 64) : alu64 8 a k = a * 2 ^ k % 2 ^ 64 := by
  show (BitVec.ofNat 64 a <<< ((BitVec.ofNat 64 k).toNat % 64)).toNat = _
  rw [small hk, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.shiftLeft_eq]

theorem alu_shr {a k : Nat} (ha : a < 2 ^ 64) (hk : k < 64) : alu64 9 a k = a / 2 ^ k := by
  show (BitVec.ofNat 64 a >>> ((BitVec.ofNat 64 k).toNat % 64)).toNat = _
  rw [small hk, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.shiftRight_eq_div_pow]

theorem alu_rotl {a k j : Nat} (ha : a < 2 ^ 64) (hk : k + (j + 1) = 64) :
    alu64 12 a k = a % 2 ^ (j + 1) * 2 ^ k + a / 2 ^ (j + 1) := by
  have hk' : k < 64 := by omega
  show ((BitVec.ofNat 64 a).rotateLeft ((BitVec.ofNat 64 k).toNat % 64)).toNat = _
  rw [small hk', BitVec.rotateLeft_def, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hk', Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show 64 - k = j + 1 by omega]
  -- `a = hi * 2 ^ (j + 1) + lo`: the low part goes up by `k` and stays below `2 ^ 64`, and the high part is below `2 ^ k`.
  have hp : (2 : Nat) ^ 64 = 2 ^ (j + 1) * 2 ^ k := by rw [← Nat.pow_add, Nat.add_comm, hk]
  have hlo : a % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hhi : a / 2 ^ (j + 1) < 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hp]
    exact ha
  have e : a * 2 ^ k % 2 ^ 64 = a % 2 ^ (j + 1) * 2 ^ k := by
    rw [hp, Nat.mul_mod_mul_right]
  rw [e, Nat.mul_comm (a % 2 ^ (j + 1))]
  exact (Nat.two_pow_add_eq_or_of_lt hhi _).symm

/-! ## The carry-less product -/

theorem clmulTo_more (a : Nat) : ∀ n b, b < 2 ^ n → clmulTo a (n + 1) b = clmulTo a n b
  | 0, b, h => by
    have : b = 0 := by omega
    subst this
    simp [clmulTo]
  | n + 1, b, h => by
    rw [clmulTo, clmulTo_more a n (b / 2) (by rw [Nat.pow_succ] at h; omega), clmulTo]

theorem clmulTo_lt {a : Nat} (ha : a < 2 ^ 64) : ∀ n b, clmulTo a n b < 2 ^ (n + 64)
  | 0, _ => Nat.two_pow_pos _
  | n + 1, b => by
    have ih := clmulTo_lt ha n (b / 2)
    have big : (2 : Nat) ^ 64 ≤ 2 ^ (n + 1 + 64) := Nat.pow_le_pow_right (by decide) (by omega)
    refine Nat.xor_lt_two_pow ?_ ?_
    · rw [show n + 1 + 64 = (n + 64) + 1 by omega, Nat.pow_succ]
      omega
    · split
      · omega
      · exact Nat.two_pow_pos _

theorem clmul_zero (a : Nat) : clmul a 0 = 0 := by
  have : ∀ n, clmulTo a n 0 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [clmulTo, ih]
  exact this 64

theorem clmul_even (a : Nat) {b : Nat} (hb : 2 * b < 2 ^ 64) : clmul a (2 * b) = 2 * clmul a b := by
  show clmulTo a 64 (2 * b) = 2 * clmulTo a 64 b
  rw [clmulTo, Nat.mul_div_cancel_left b (by decide : 0 < 2), clmulTo_more a 63 b (by omega)]
  simp

theorem clmul_odd (a : Nat) {b : Nat} (hb : 2 * b < 2 ^ 64) : clmul a (2 * b + 1) = 2 * clmul a b ^^^ a := by
  show clmulTo a 64 (2 * b + 1) = 2 * clmulTo a 64 b ^^^ a
  rw [clmulTo, show (2 * b + 1) / 2 = b by omega, clmulTo_more a 63 b (by omega)]
  simp

theorem clmul_lt {a : Nat} (ha : a < 2 ^ 64) (b : Nat) : clmul a b < 2 ^ 128 := clmulTo_lt ha 64 b

theorem alu_clmul {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    alu64 10 a b = clmul a b % 2 ^ 64 ∧ alu64 11 a b = clmul a b / 2 ^ 64 := by
  constructor
  · show (BitVec.ofNat 64 (clmul (BitVec.ofNat 64 a).toNat (BitVec.ofNat 64 b).toNat)).toNat = _
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · show (BitVec.ofNat 64 (clmul (BitVec.ofNat 64 a).toNat (BitVec.ofNat 64 b).toNat / 2 ^ 64)).toNat = _
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    have := clmul_lt ha b
    exact Nat.mod_eq_of_lt (by omega)

theorem xor_low (x : Nat) {a : Nat} (ha : a < 2 ^ 64) : (x ^^^ a) % 2 ^ 64 = x % 2 ^ 64 ^^^ a ∧ (x ^^^ a) / 2 ^ 64 = x / 2 ^ 64 := by
  constructor
  · rw [Nat.xor_mod_two_pow, Nat.mod_eq_of_lt ha]
  · rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt ha, Nat.xor_zero]

/-! ## The laws of the other operations -/

/-- An operation of the unit that is `f` on words, where `f` goes bit by bit. -/
theorem alu64_bitwise {o x y z : Nat} {f : Nat → Nat → Nat} (hf : ∀ a b, a < 2 ^ 64 → b < 2 ^ 64 → alu64 o a b = f a b) (h0 : f 0 0 = 0)
    (h : ∀ a b, f (2 * a) (2 * b) = 2 * f a b ∧ f (2 * a + 1) (2 * b) = 2 * f a b + x ∧ f (2 * a) (2 * b + 1) = 2 * f a b + y ∧
      f (2 * a + 1) (2 * b + 1) = 2 * f a b + z) : Bitwise (alu64 o) x y z := by
  refine ⟨by rw [hf 0 0 (Nat.two_pow_pos 64) (Nat.two_pow_pos 64)]; exact h0, fun a b ha hb => ?_⟩
  rw [lt_iff, add_eq, two64_eq] at ha hb
  obtain ⟨e1, e2, e3, e4⟩ := h a b
  have ta : a + a = 2 * a := by omega
  have tb : b + b = 2 * b := by omega
  simp only [add_eq, Nat.succ_eq_add_one]
  rw [hf (a + a) (b + b) ha hb, hf (a + a + 1) (b + b) (by omega) hb, hf (a + a) (b + b + 1) ha (by omega),
    hf (a + a + 1) (b + b + 1) (by omega) (by omega), hf a b (by omega) (by omega), ta, tb, e1, e2, e3, e4]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem alu64_shifts : Shifts (alu64 8) (alu64 9) (alu64 12) := by
  refine ⟨fun a k ha hk => ?_, fun a k ha hk => ?_, fun a k j ha hk => ?_⟩
  · rw [lt_iff, two64_eq] at ha
    rw [lt_iff, sixtyFour_eq] at hk
    refine ⟨a * 2 ^ k / 2 ^ 64, ?_⟩
    rw [add_eq, mul_eq, mul_eq, two64_eq, pow2_eq, alu_shl ha hk]
    generalize a * 2 ^ k = t
    omega
  · rw [lt_iff, two64_eq] at ha
    rw [lt_iff, sixtyFour_eq] at hk
    refine ⟨a % 2 ^ k, ?_, ?_⟩
    · rw [lt_iff, pow2_eq]
      exact Nat.mod_lt _ (Nat.two_pow_pos k)
    · rw [add_eq, mul_eq, pow2_eq, alu_shr ha hk]
      exact Nat.div_add_mod' a (2 ^ k)
  · rw [lt_iff, two64_eq] at ha
    rw [add_eq, sixtyFour_eq] at hk
    refine ⟨a / 2 ^ (j + 1), a % 2 ^ (j + 1), ?_, ?_, ?_⟩
    · rw [lt_iff, pow2_eq]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · rw [add_eq, mul_eq, pow2_eq]
      exact Nat.div_add_mod' a (2 ^ (j + 1))
    · rw [add_eq, mul_eq, pow2_eq]
      exact alu_rotl ha hk

theorem alu64_cyclic (o : Nat) (ho : o = 8 ∨ o = 9 ∨ o = 12) : Cyclic (alu64 o) := fun a b => by
  rw [add_eq, sixtyFour_eq]
  exact alu_cyclic o a b ho

theorem alu64_carryless : Carryless (alu64 5) (alu64 10) (alu64 11) := by
  refine ⟨fun a => ⟨?_, ?_⟩, fun a b ha hb => ?_⟩
  · show (BitVec.ofNat 64 (clmul (BitVec.ofNat 64 a).toNat (BitVec.ofNat 64 0).toNat)).toNat = 0
    rw [show (BitVec.ofNat 64 0).toNat = 0 from rfl, clmul_zero]
    rfl
  · show (BitVec.ofNat 64 (clmul (BitVec.ofNat 64 a).toNat (BitVec.ofNat 64 0).toNat / 2 ^ 64)).toNat = 0
    rw [show (BitVec.ofNat 64 0).toNat = 0 from rfl, clmul_zero]
    rfl
  · rw [lt_iff, two64_eq] at ha
    rw [lt_iff, add_eq, two64_eq] at hb
    have tb : b + b = 2 * b := by omega
    obtain ⟨l0, h0⟩ := alu_clmul ha (show b < 2 ^ 64 by omega)
    obtain ⟨l1, h1⟩ := alu_clmul ha hb
    obtain ⟨l2, h2⟩ := alu_clmul ha (show b + b + 1 < 2 ^ 64 by omega)
    have ev := clmul_even a (b := b) (by omega)
    have od := clmul_odd a (b := b) (by omega)
    have lo := xor_low (2 * clmul a b) ha
    simp only [add_eq, mul_eq, Nat.succ_eq_add_one, two64_eq]
    rw [l0, h0, l1, h1, l2, h2, tb, ev, od]
    refine ⟨⟨2 * (clmul a b % 2 ^ 64) / 2 ^ 64, ?_, ?_⟩, ?_, ?_⟩
    · omega
    · omega
    · rw [lo.1, alu_xor (Nat.mod_lt _ (Nat.two_pow_pos 64)) ha]
    · rw [lo.2]

/-- **The machine's unit is lawful**: each of its thirteen operations is what the laws say. -/
theorem alu64_lawful : Lawful alu64 :=
  ⟨alu64_arith,
    alu64_bitwise (o := 5) (f := fun a b => a ^^^ b) (fun _ _ ha hb => alu_xor ha hb) rfl bits_xor,
    alu64_bitwise (o := 6) (f := fun a b => a &&& b) (fun _ _ ha hb => alu_and ha hb) rfl bits_and,
    alu64_bitwise (o := 7) (f := fun a b => a ||| b) (fun _ _ ha hb => alu_or ha hb) rfl bits_or,
    alu64_shifts, alu64_cyclic 8 (.inl rfl), alu64_cyclic 9 (.inr (.inl rfl)), alu64_cyclic 12 (.inr (.inr rfl)), alu64_carryless⟩

/-! ## Identities and implementations, as records -/

/-- A reading of the symbols. -/
structure Interp where
  H : Nat → Nat → Nat
  alu : Nat → Nat → Nat → Nat
  sg : Nat → Nat → Nat → Nat → Nat
  ex : Nat → (Nat → Nat → Nat) → Nat

/-- What a cell is, whatever verifies it. -/
structure Identity where
  ports : Ports
  exit : Nat
  permitted : Lbls

/-- What verifies it now. -/
structure Impl where
  code : Code
  vk : Tms
  rounds : Nat
  bound : Bits
  com : Tm
  view : Tms
  inv : Fm
  labels : Lbls

/-- The verifier of a change of layout. -/
structure Mig where
  code : Code
  vk : Tms
  rounds : Nat
  bound : Bits

/-- The programs that take the states and the proofs of one implementation to another's (`to`, `nxt`, `wit`), and back. -/
structure Translation where
  to : Tms
  nxt : Tms
  wit : Tms
  back : Tms
  nxt' : Tms
  wit' : Tms

def Admits (id : Identity) (im : Impl) : Prop :=
  AdmitsVerifier id.ports id.exit id.permitted im.code im.vk im.rounds im.bound im.com im.view im.inv im.labels

def Carries (mg : Mig) (a b : Impl) : Prop :=
  Migrates mg.code mg.vk mg.rounds mg.bound a.com a.view a.inv b.com b.view b.inv

/-- Two implementations of one message take the same steps, by the programs of `t`. -/
def Equivalent (id : Identity) (a b : Impl) (t : Translation) : Prop :=
  ParetoEquiv id.ports a.code a.vk a.com a.view a.inv b.code b.vk b.com b.view b.inv t.to t.nxt t.wit t.back t.nxt' t.wit'

/-! ## What admission refuses -/

/-- A hash with no two blocks alike, and never zero. -/
def hashInj (a b : Nat) : Nat := KernelData.pr a b + 1

theorem hashInj_inj {a b a' b' : Nat} (h : hashInj a b = hashInj a' b') : a = a' ∧ b = b' := by
  have e : KernelData.pr a b = KernelData.pr a' b' := Nat.succ.inj h
  have := congrArg KernelData.unpr e
  rw [KernelData.unpr_pr, KernelData.unpr_pr] at this
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- Under a hash with no two blocks alike nothing has a second preimage. -/
theorem no_clash {H : Nat → Nat → Nat} (alu : Nat → Nat → Nat → Nat) (sg : Nat → Nat → Nat → Nat → Nat)
    (ex : Nat → (Nat → Nat → Nat) → Nat) (hinj : ∀ a b a' b', H a b = H a' b' → a = a' ∧ b = b') (com : Tm)
    (s : Nat → Nat) : ¬ Clash H alu sg ex com s := by
  induction com with
  | lit b => exact fun h => absurd_iff.1 h
  | reg r => exact fun h => absurd_iff.1 h
  | rd t i iht ihi => exact fun h => h False iht ihi
  | hash a b iha ihb =>
    exact fun h => h False iha fun h' => h' False ihb fun ⟨_, _, e, n⟩ =>
      absurd_iff.1 (n (hinj _ _ _ _ e).1 (hinj _ _ _ _ e).2)
  | add a b iha ihb => exact fun h => h False iha ihb
  | mul a b iha ihb => exact fun h => h False iha ihb
  | op o a b iha ihb => exact fun h => h False iha ihb
  | sig k m r t ihk ihm ihr iht => exact fun h => h False ihk fun h' => h' False ihm fun h'' => h'' False ihr iht
  | ext k => exact fun h => absurd_iff.1 h

/-- Forgetting the second tape leaves a second preimage at the same node.
Used only when consuming the single-tape admission contract. -/
theorem ClashAt.clash {H : Nat → Nat → Nat} {alu : Nat → Nat → Nat → Nat}
    {sg : Nat → Nat → Nat → Nat → Nat} {ex : Nat → (Nat → Nat → Nat) → Nat}
    {com : Tm} {s t : Nat → Nat} (h : ClashAt H alu sg ex com s t) :
    Clash H alu sg ex com s := by
  induction com with
  | lit | reg | ext => exact h
  | rd _ _ l r | add _ _ l r | mul _ _ l r | op _ _ _ l r =>
    exact fun P a b => h P (fun x => a (l x)) (fun y => b (r y))
  | hash _ _ l r =>
    exact fun P a b => h P (fun x => a (l x)) fun y =>
      b fun Q f g => y Q (fun z => f (r z)) (fun z => g ⟨_, _, z⟩)
  | sig _ _ _ _ a b c d =>
    exact fun P f g => h P (fun x => f (a x)) fun y =>
      g fun Q i j => y Q (fun x => i (b x)) fun z =>
        j fun R k l => z R (fun x => k (c x)) (fun x => l (d x))

/-- Identical openings cannot exhibit a collision at any node. -/
theorem no_self_clash (J : Interp) (com : Tm) (s : Nat → Nat) :
    ¬ ClashAt J.H J.alu J.sg J.ex com s s := by
  induction com with
  | lit | reg | ext => exact fun h => absurd_iff.1 h
  | rd _ _ l r | add _ _ l r | mul _ _ l r | op _ _ _ l r =>
    exact fun h => h False l r
  | hash _ _ l r =>
    exact fun h => h False l fun h' => h' False r fun z => absurd_iff.1 (z.2 rfl rfl)
  | sig _ _ _ _ a b c d =>
    exact fun h => h False a fun h' => h' False b fun h'' => h'' False c d

/-- Even an interpreter that maps every pair to zero cannot excuse two
identical openings with an unrelated second preimage. -/
#tooth unrelated_second_preimage_rejected :
    let J : Interp := ⟨fun _ _ => 0, alu64, fun _ _ _ _ => 0, fun _ _ => 0⟩
    let c := Tm.hash (.lit .nil) (.lit .nil)
    Clash J.H J.alu J.sg J.ex c zeros ∧ ¬ ClashAt J.H J.alu J.sg J.ex c zeros zeros := by
  intro J c
  exact ⟨fun _ _ g => g fun _ _ k => k ⟨1, 0, rfl, fun e _ => e⟩, no_self_clash J c zeros⟩

/-- Under a signature check that takes everything, every key's holder has signed. -/
theorem authd_all (H : Nat → Nat → Nat) (alu : Nat → Nat → Nat → Nat) (ex : Nat → (Nat → Nat → Nat) → Nat) (p : Ports)
    (exit : Nat) (view : Tms) (d : Nat) (s : Nat → Nat) : Authd H alu (fun _ _ _ _ => 1) ex p exit view d s := by
  intro i
  generalize kindAt p i = k
  rcases k with _ | _ | _ | _ | k
  · trivial
  · trivial
  · cases exit
    · exact ⟨0, 0, rfl⟩
    · trivial
  · cases exit
    · exact ⟨0, 0, rfl⟩
    · trivial
  · trivial

/-- Under a signature check that takes nothing, nobody has signed anything, so nobody has a second step to sign. -/
theorem resigned_unsigned (H : Nat → Nat → Nat) (alu : Nat → Nat → Nat → Nat) (ex : Nat → (Nat → Nat → Nat) → Nat) (p : Ports) (view : Tms)
    (s : Nat → Nat) (d d' : Nat) (g : Nat → Nat) : Resigned H alu (fun _ _ _ _ => 0) ex p view s d d' g := by
  intro i
  generalize kindAt p i = k
  rcases k with _ | _ | _ | _ | k
  · trivial
  · trivial
  · exact fun ⟨_, _, h⟩ => absurd h.symm (Nat.succ_ne_zero 0)
  · exact fun ⟨_, _, h⟩ => absurd h.symm (Nat.succ_ne_zero 0)
  · trivial

local notation "Z" => Nat.zero
local notation "one" => Nat.succ Nat.zero
local notation "three" => Nat.succ (Nat.succ (Nat.succ Nat.zero))
local notation "n0" => Bits.nil
local notation "n1" => Bits.b1 Bits.nil
local notation "n2" => Bits.b0 (Bits.b1 Bits.nil)
local notation "n3" => Bits.b1 (Bits.b1 Bits.nil)
local notation "n4" => Bits.b0 (Bits.b0 (Bits.b1 Bits.nil))
local notation "n5" => Bits.b1 (Bits.b0 (Bits.b1 Bits.nil))
local notation "n6" => Bits.b0 (Bits.b1 (Bits.b1 Bits.nil))
local notation "n7" => Bits.b1 (Bits.b1 (Bits.b1 Bits.nil))
local notation "L(" b ")" => Tm.lit b
local notation "T(" t ", " i ")" => Tm.rd (Tm.lit t) (Tm.lit i)

/-- Two assets and a guard key. -/
def walletPorts : Ports := Ports.cons one n0 (Ports.cons one n0 (Ports.cons three n0 Ports.nil))

def chainCom : Tm := Tm.hash T(n0, n0) (Tm.hash T(n0, n1) (Tm.hash T(n0, n2) L(n0)))
def chainView : Tms := Tms.cons T(n0, n0) (Tms.cons T(n0, n1) (Tms.cons T(n0, n2) Tms.nil))

def stepDigest : Tm :=
  Tm.hash T(n1, n2) (Tm.hash T(n1, n0) (Tm.hash T(n1, n1) (Tm.hash T(n2, n0) (Tm.hash T(n3, n0) (Tm.hash T(n2, n1)
    (Tm.hash T(n3, n1) (Tm.hash T(n2, n2) (Tm.hash T(n3, n2) L(n0)))))))))

def opensChain : Fm :=
  Fm.and (Fm.eq (Tm.hash T(n5, n0) (Tm.hash T(n5, n1) (Tm.hash T(n5, n2) L(n0)))) T(n1, n0))
    (Fm.eq (Tm.hash T(n5, n3) (Tm.hash T(n5, n4) (Tm.hash T(n5, n5) L(n0)))) T(n1, n1))

def assetsFm : Fm :=
  Fm.and (Fm.eq (Tm.add T(n5, n0) T(n2, n0)) (Tm.add T(n5, n3) T(n3, n0)))
    (Fm.eq (Tm.add T(n5, n1) T(n2, n1)) (Tm.add T(n5, n4) T(n3, n1)))

/-- The guard's condition, the signature over the message `d`. -/
def guardOver (d : Tm) : Fm :=
  Fm.or (Fm.and (Fm.eq T(n3, n0) L(n0)) (Fm.and (Fm.eq T(n3, n1) L(n0)) (Fm.eq T(n5, n5) T(n5, n2))))
    (Fm.eq (Tm.sig T(n5, n2) d T(n5, n6) T(n5, n7)) L(n1))

/-- **The verifier that accepts nothing is not admitted**, for any identity, key, bound, commitment and view:
no step out of the state of zeros has a proof. -/
theorem dead_verifier_refuted (ports : Ports) (exit : Nat) (permitted : Lbls) (vk : Tms) (bound : Bits) (com : Tm)
    (view : Tms) :
    ¬ AdmitsVerifier ports exit permitted (Code.assert (Fm.eq L(n1) L(n0))) vk Z bound com view Fm.tt Lbls.nil := by
  rintro ⟨_, h⟩
  obtain ⟨_, fe⟩ := h hashInj alu64 (fun _ _ _ _ => 1) (fun _ _ => 0) alu64_lawful trivial
  obtain ⟨inn, out, post, _, w⟩ := fe zeros 0 trivial
  obtain ⟨m, hm⟩ := w (authd_all _ _ _ _ _ _ _ _)
  have : (1 : Nat) = 0 := hm
  omega

/-- **The verifier that does not check the assets' equations is not admitted**: it accepts a step in which
an asset appears from nothing. -/
theorem minting_verifier_refuted :
    ¬ AdmitsVerifier walletPorts Z Lbls.nil (Code.assert (Fm.and opensChain (guardOver stepDigest))) Tms.nil Z n0
      chainCom chainView Fm.tt Lbls.nil := by
  rintro ⟨_, h⟩
  obtain ⟨cage, _⟩ := h hashInj alu64 (fun _ _ _ _ => 0) (fun _ _ => 0) alu64_lawful trivial
  have := cage zeros (hashInj 5 (hashInj 0 (hashInj 0 0))) 0 zeros zeros trivial
    (push 0 (push 0 (push 0 (push 5 zeros)))) ⟨⟨rfl, rfl⟩, fun _ f _ => f ⟨rfl, rfl, rfl⟩⟩
  rcases either_iff.1 this with ⟨s', hpost, hfloor, _⟩ | c
  · have f0 : (0 : Nat) = s' 0 := hfloor 0
    have f5 : (5 : Nat) = s' 0 := (hashInj_inj (b' := hashInj (s' 1) (hashInj (s' 2) 0)) hpost).1
    omega
  · exact no_clash _ _ _ (fun _ _ _ _ => hashInj_inj) _ _ c

/-- A signature check that takes any signature of the message zero and nothing else. -/
def sgZero (_ d _ _ : Nat) : Nat := if d = 0 then 1 else 0

theorem sgZero_ne {k d r t : Nat} (h : d ≠ 0) : sgZero k d r t ≠ 1 := by simp [sgZero, h]

/-- **The verifier whose signature is not over the step is not admitted**: a signature seen once lets every
asset out in a step its holder never signed. -/
theorem leaky_auth_refuted :
    ¬ AdmitsVerifier walletPorts Z Lbls.nil (Code.assert (Fm.and opensChain (Fm.and assetsFm (guardOver L(n0))))) Tms.nil Z
      n0 chainCom chainView Fm.tt Lbls.nil := by
  rintro ⟨_, h⟩
  obtain ⟨cage, _⟩ := h hashInj alu64 sgZero (fun _ _ => 0) alu64_lawful trivial
  have := cage (push 5 zeros) (hashInj 0 (hashInj 0 (hashInj 0 0))) 0 zeros (push 5 zeros) trivial
    (push 5 zeros) ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ _ g => g rfl⟩
  rcases either_iff.1 this with ⟨s', _, hfloor, _⟩ | c
  · rcases either_iff.1 (hfloor 2) with ⟨no, _⟩ | ⟨r, t, hs⟩
    · have : (5 : Nat) = 0 := no 0 rfl
      omega
    · exact sgZero_ne (Nat.succ_ne_zero _) hs
  · exact no_clash _ _ _ (fun _ _ _ _ => hashInj_inj) _ _ c

/-- **A label the identity does not permit refuses the statement**, whatever the label is of. -/
theorem unpermitted_label_refuted (ports : Ports) (exit : Nat) (code : Code) (vk : Tms) (rounds : Nat) (bound : Bits)
    (com : Tm) (view : Tms) (inv : Fm) (k : Nat) (spec : Code) (rest : Lbls) :
    ¬ AdmitsVerifier ports exit Lbls.nil code vk rounds bound com view inv (Lbls.cons k spec rest) :=
  fun h => absurd_iff.1 (h.1 k spec fun _ f _ => f ⟨rfl, rfl⟩)

/-- **So does a permitted verifier relabelled**: the identity permits verifier `k` as the program `spec`, and
an implementation that takes the same verifier to stand for another program is not admitted. -/
theorem relabelled_refuted (ports : Ports) (exit : Nat) (code : Code) (vk : Tms) (rounds : Nat) (bound : Bits)
    (com : Tm) (view : Tms) (inv : Fm) (k : Nat) (spec spec' : Code) (hne : spec' ≠ spec) :
    ¬ AdmitsVerifier ports exit (Lbls.cons k spec Lbls.nil) code vk rounds bound com view inv
      (Lbls.cons k spec' Lbls.nil) :=
  fun h => (either_iff.1 (h.1 k spec' fun _ f _ => f ⟨rfl, rfl⟩)).elim (fun e => hne e.2) absurd_iff.1

/-! ## What a signature on a step's digest is a signature of -/

def portCount : Ports → Nat
  | .nil => 0
  | .cons _ _ r => portCount r + 1

/-- The blocks that the digest of the flows hashes. -/
noncomputable def flowBlocks (H : Nat → Nat → Nat) : Ports → (Nat → Nat) → (Nat → Nat) → List (Nat × Nat)
  | .nil, _, _ => []
  | .cons _ _ r, inn, out =>
    (inn 0, H (out 0) (flows H r (shift inn) (shift out))) :: (out 0, flows H r (shift inn) (shift out)) ::
      flowBlocks H r (shift inn) (shift out)

/-- The blocks that a step's digest hashes. -/
noncomputable def digBlocks (H : Nat → Nat → Nat) (p : Ports) (ctx pre post : Nat) (inn out : Nat → Nat) : List (Nat × Nat) :=
  (ctx, H pre (H post (flows H p inn out))) :: (pre, H post (flows H p inn out)) :: (post, flows H p inn out) ::
    flowBlocks H p inn out

/-- The two digest computations each used one of these different blocks. -/
def SecondOf (H : Nat → Nat → Nat) (l r : List (Nat × Nat)) : Prop :=
  ∃ x ∈ l, ∃ y ∈ r, H x.1 x.2 = H y.1 y.2 ∧ x ≠ y

theorem hnode (H : Nat → Nat → Nat) {a b a' b' : Nat} (e : H a b = H a' b') :
    (a = a' ∧ b = b') ∨ (H a b = H a' b' ∧ (a, b) ≠ (a', b')) := by
  by_cases h : a = a' ∧ b = b'
  · exact .inl h
  · exact .inr ⟨e, fun he => h (Prod.mk.inj he)⟩

theorem flows_binds (H : Nat → Nat → Nat) : ∀ (p : Ports) (inn out inn' out' : Nat → Nat),
    flows H p inn out = flows H p inn' out' →
    (∀ i, i < portCount p → inn i = inn' i ∧ out i = out' i) ∨ SecondOf H (flowBlocks H p inn out) (flowBlocks H p inn' out')
  | .nil, _, _, _, _, _ => .inl fun _ hi => absurd hi (Nat.not_lt_zero _)
  | .cons _ _ r, inn, out, inn', out', h => by
    have e : H (inn 0) (H (out 0) (flows H r (shift inn) (shift out))) =
        H (inn' 0) (H (out' 0) (flows H r (shift inn') (shift out'))) := h
    rcases hnode H e with ⟨e1, e2⟩ | ⟨hx, hne⟩
    · rcases hnode H e2 with ⟨e3, e4⟩ | ⟨hx, hne⟩
      · rcases flows_binds H r (shift inn) (shift out) (shift inn') (shift out') e4 with hr | ⟨blk, hm, other, hn, rest⟩
        · refine .inl fun i hi => ?_
          cases i with
          | zero => exact ⟨e1, e3⟩
          | succ j => exact hr j (Nat.lt_of_succ_lt_succ hi)
        · exact .inr ⟨blk, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm),
            other, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn), rest⟩
      · exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self), _, List.mem_cons_of_mem _ (List.mem_cons_self), hx, hne⟩
    · exact .inr ⟨_, List.mem_cons_self, _, List.mem_cons_self, hx, hne⟩

/-- **A signature on a step's digest is a signature of that step.** Two steps of a cell with one digest have
one context, the same two roots and the same flows at every port, or the two digest computations used two
different blocks with one image. So under a hash without second preimages, what a holder signed is one step, of one
cell, at one place in its history. -/
theorem dig_binds (H : Nat → Nat → Nat) (p : Ports) (ctx pre post ctx' pre' post' : Nat) (inn out inn' out' : Nat → Nat)
    (h : dig H p ctx pre post inn out = dig H p ctx' pre' post' inn' out') :
    (ctx = ctx' ∧ pre = pre' ∧ post = post' ∧ ∀ i, i < portCount p → inn i = inn' i ∧ out i = out' i) ∨
      SecondOf H (digBlocks H p ctx pre post inn out) (digBlocks H p ctx' pre' post' inn' out') := by
  have e : H ctx (H pre (H post (flows H p inn out))) = H ctx' (H pre' (H post' (flows H p inn' out'))) := h
  rcases hnode H e with ⟨e1, e2⟩ | ⟨hx, hne⟩
  · rcases hnode H e2 with ⟨e3, e4⟩ | ⟨hx, hne⟩
    · rcases hnode H e4 with ⟨e5, e6⟩ | ⟨hx, hne⟩
      · rcases flows_binds H p inn out inn' out' e6 with hr | ⟨blk, hm, other, hn, rest⟩
        · exact .inl ⟨e1, e3, e5, hr⟩
        · exact .inr ⟨blk, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)),
            other, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)), rest⟩
      · exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), _, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hx, hne⟩
    · exact .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, hx, hne⟩
  · exact .inr ⟨_, List.mem_cons_self, _, List.mem_cons_self, hx, hne⟩

/-! ## Round by round, located -/

/-- The tapes after `n` rounds of the messages `msgs 0, msgs 1, …` and the challenges `chals 0, chals 1, …`. -/
def played : Nat → (Nat → Nat → Nat) → (Nat → Nat) → (Nat → Nat → Nat) → (Nat → Nat) → (Nat → Nat → Nat) × (Nat → Nat)
  | 0, ms, cs, _, _ => (ms, cs)
  | n + 1, ms, cs, msgs, chals =>
    played n (pushT (msgs 0) ms) (push (chals 0) cs) (fun k => msgs (k + 1)) (fun k => chals (k + 1))

section Located

variable (acc : (Nat → Nat → Nat) → (Nat → Nat) → Prop) (b : Nat) (P : Prop)

/-- Some round's challenge was one after which soundness is lost. -/
def Lucky : Nat → (Nat → Nat → Nat) → (Nat → Nat) → (Nat → Nat → Nat) → (Nat → Nat) → Prop
  | 0, _, _, _, _ => False
  | n + 1, ms, cs, msgs, chals =>
    ¬ Sound acc b P n (pushT (msgs 0) ms) (push (chals 0) cs) ∨
      Lucky n (pushT (msgs 0) ms) (push (chals 0) cs) (fun k => msgs (k + 1)) (fun k => chals (k + 1))

/-- **An accepted transcript gives the property or names its bad challenge.** -/
theorem sound_located : ∀ (n : Nat) (ms : Nat → Nat → Nat) (cs : Nat → Nat) (msgs : Nat → Nat → Nat) (chals : Nat → Nat),
    Sound acc b P n ms cs →
    acc (pushT (msgs n) (played n ms cs msgs chals).1) (played n ms cs msgs chals).2 →
    P ∨ Lucky acc b P n ms cs msgs chals
  | 0, _, _, msgs, _, h, ha => Or.inl (h (msgs 0) ha)
  | n + 1, ms, cs, msgs, chals, _, ha => by
    by_cases hs : Sound acc b P n (pushT (msgs 0) ms) (push (chals 0) cs)
    · rcases sound_located n _ _ (fun k => msgs (k + 1)) (fun k => chals (k + 1)) hs ha with p | l
      · exact Or.inl p
      · exact Or.inr (Or.inr l)
    · exact Or.inr (Or.inl hs)

theorem getD_mem : ∀ (l : List Nat) (i : Nat), i < l.length → l.getD i 0 ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => by simp
  | _ :: t, i + 1, h => by
    rw [List.getD_cons_succ]
    exact List.mem_cons_of_mem _ (getD_mem t i (Nat.lt_of_succ_lt_succ h))

theorem nodup_getD : ∀ (l : List Nat), l.Nodup → ∀ i j, i < j → j < l.length → l.getD i 0 ≠ l.getD j 0
  | [], _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: t, hn, i, j, hij, hj => by
    obtain ⟨hna, hnt⟩ := List.nodup_cons.1 hn
    cases j with
    | zero => exact absurd hij (Nat.not_lt_zero _)
    | succ j =>
      cases i with
      | zero =>
        rw [List.getD_cons_zero, List.getD_cons_succ]
        intro e
        exact hna (e ▸ getD_mem t j (Nat.lt_of_succ_lt_succ hj))
      | succ i =>
        rw [List.getD_cons_succ, List.getD_cons_succ]
        exact nodup_getD t hnt i j (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)

/-- **Few challenges are bad.** After any message of a round of a sound state, the different challenges that
lose soundness are at most `b`. -/
theorem bad_few (n : Nat) (ms : Nat → Nat → Nat) (cs : Nat → Nat) (h : Sound acc b P (n + 1) ms cs) (m : Nat → Nat)
    (l : List Nat) (hn : l.Nodup) (hbad : ∀ c ∈ l, ¬ Sound acc b P n (pushT m ms) (push c cs)) : l.length ≤ b := by
  refine Nat.le_of_not_lt fun hlt => ?_
  have hd : Distinct (fun i => l.getD i 0) b := by
    intro i d r hadd heq
    rw [add_eq, add_eq] at hadd
    rw [add_eq] at heq
    simp only [Nat.succ_eq_add_one] at hadd heq
    exact absurd heq (nodup_getD l hn i (i + (d + 1)) (by omega) (by omega))
  obtain ⟨i, r, hir, hs⟩ := h m (fun i => l.getD i 0) hd
  rw [add_eq] at hir
  exact hbad _ (getD_mem l i (by omega)) hs

end Located

/-! ## Counting the bad answers -/

/-- All ways to answer `n` queries from `R` answers. -/
def answers (R : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.range R).flatMap fun c => (answers R n).map (c :: ·)

/-- Some answer of the sequence is bad, given the answers before it. -/
def anyBad (bad : List Nat → Nat → Bool) : List Nat → List Nat → Bool
  | _, [] => false
  | pre, c :: v => bad pre c || anyBad bad (pre ++ [c]) v

theorem answers_length (R : Nat) : ∀ n, (answers R n).length = R ^ n
  | 0 => rfl
  | n + 1 => by
    have : ∀ l : List Nat, (l.flatMap fun c => (answers R n).map (c :: ·)).length = l.length * R ^ n := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih => rw [List.flatMap_cons, List.length_append, ih, List.length_map, answers_length R n,
          List.length_cons, Nat.succ_mul]; omega
    rw [answers, this, List.length_range, Nat.pow_succ, Nat.mul_comm]

theorem ite_pos' {c : Prop} [Decidable c] {x y : Nat} (h : c) : (if c then x else y) = x := by simp [h]

theorem ite_neg' {c : Prop} [Decidable c] {x y : Nat} (h : ¬ c) : (if c then x else y) = y := by simp [h]

/-- A sum over a list is at most the bound of its bad members and the bound of all. -/
theorem sum_split (g : Nat → Nat) (p : Nat → Bool) (A B : Nat) (hg : ∀ c, g c ≤ if p c then A else B) :
    ∀ l : List Nat, (l.map g).sum ≤ (l.filter p).length * A + l.length * B
  | [] => by simp
  | a :: t => by
    have ih := sum_split g p A B hg t
    have ha := hg a
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.length_cons, Nat.succ_mul]
      rw [ite_pos' hp] at ha
      omega
    · rw [List.filter_cons_of_neg hp]
      rw [ite_neg' hp] at ha
      omega

theorem length_flatMap_sum {α : Type} (f : Nat → List α) : ∀ l : List Nat, (l.flatMap f).length = (l.map fun c => (f c).length).sum
  | [] => rfl
  | a :: t => by rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, length_flatMap_sum f t]

theorem filter_flatMap' {α : Type} (p : α → Bool) (f : Nat → List α) :
    ∀ l : List Nat, (l.flatMap f).filter p = l.flatMap fun c => (f c).filter p
  | [] => rfl
  | a :: t => by rw [List.flatMap_cons, List.filter_append, List.flatMap_cons, filter_flatMap' p f t]

theorem filter_map_cons (q : List Nat → Bool) (c : Nat) :
    ∀ l : List (List Nat), ((l.map (c :: ·)).filter q).length = (l.filter fun v => q (c :: v)).length
  | [] => rfl
  | v :: t => by
    have ih := filter_map_cons q c t
    rw [List.map_cons]
    by_cases h : q (c :: v) = true
    · rw [List.filter_cons_of_pos h, List.filter_cons_of_pos (p := fun v => q (c :: v)) h, List.length_cons,
        List.length_cons, ih]
    · rw [List.filter_cons_of_neg h, List.filter_cons_of_neg (p := fun v => q (c :: v)) h, ih]

theorem filter_length_le {α : Type} (p : α → Bool) : ∀ l : List α, (l.filter p).length ≤ l.length
  | [] => Nat.le_refl _
  | a :: t => by
    have ih := filter_length_le p t
    by_cases h : p a = true
    · rw [List.filter_cons_of_pos h, List.length_cons, List.length_cons]; omega
    · rw [List.filter_cons_of_neg h, List.length_cons]; omega

/-- **Of the `R ^ n` ways to answer `n` queries, at most `n * b * R ^ (n - 1)` have a bad answer**, when each
query has at most `b` bad answers whatever was answered before. The queries may be a prover's restarts: this
is the bound under state restoration, `n * b / R` of all the oracles. -/
theorem lucky_count (R b : Nat) : ∀ (n : Nat) (bad : List Nat → Nat → Bool) (pre : List Nat),
    (∀ pre, ((List.range R).filter (bad pre)).length ≤ b) →
    ((answers R n).filter (anyBad bad pre)).length ≤ n * b * R ^ (n - 1)
  | 0, _, _, _ => by simp [answers, anyBad]
  | n + 1, bad, pre, hb => by
    have each : ∀ c, (((answers R n).map (c :: ·)).filter (anyBad bad pre)).length ≤
        if bad pre c then R ^ n else n * b * R ^ (n - 1) := by
      intro c
      rw [filter_map_cons]
      by_cases hc : bad pre c = true
      · rw [ite_pos' hc]
        exact Nat.le_trans (filter_length_le _ _) (Nat.le_of_eq (answers_length R n))
      · rw [ite_neg' hc]
        have e : (fun v => anyBad bad pre (c :: v)) = anyBad bad (pre ++ [c]) := by
          funext v
          show (bad pre c || anyBad bad (pre ++ [c]) v) = _
          rw [Bool.eq_false_iff.2 hc, Bool.false_or]
        rw [e]
        exact lucky_count R b n bad (pre ++ [c]) hb
    have total := sum_split (fun c => (((answers R n).map (c :: ·)).filter (anyBad bad pre)).length) (bad pre) (R ^ n)
      (n * b * R ^ (n - 1)) each (List.range R)
    rw [answers, filter_flatMap', length_flatMap_sum]
    refine Nat.le_trans total ?_
    rw [List.length_range, Nat.add_sub_cancel]
    have h1 : ((List.range R).filter (bad pre)).length * R ^ n ≤ b * R ^ n := Nat.mul_le_mul_right _ (hb pre)
    have h2 : R * (n * b * R ^ (n - 1)) ≤ n * b * R ^ n := by
      cases n with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel, Nat.pow_succ]
        rw [show R * ((k + 1) * b * R ^ k) = (k + 1) * b * (R ^ k * R) from by
          rw [Nat.mul_comm R, Nat.mul_assoc]]
        exact Nat.le_refl _
    rw [Nat.succ_mul, Nat.add_mul]
    omega

/-! ## A cell through any number of replacements -/

/-- What happens to a cell. -/
inductive Event where
  /-- A step: the new root, what came in and went out, and the transcript the verifier accepted. -/
  | step (post : Nat) (inn out : Nat → Nat) (msgs : Nat → Nat → Nat) (chals : Nat → Nat)
  /-- A replacement of the verifier: the new one, the verifier of the change of layout, the new root and
  the transcript that verifier accepted. -/
  | upgrade (new : Impl) (mg : Mig) (post : Nat) (msgs : Nat → Nat → Nat) (chals : Nat → Nat)
  /-- A replacement that nobody signs: the new verifier, the programs by which it does what the old one does, and the state that the
  root held opens to. -/
  | improve (new : Impl) (t : Translation) (shown : Nat → Nat)

/-- The verifier that an event puts in force. -/
def Event.puts : Event → Option Impl
  | .step _ _ _ _ _ => none
  | .upgrade new _ _ _ _ => some new
  | .improve new _ _ => some new

/-- A cell as a chain holds it. -/
structure Cell where
  impl : Impl
  root : Nat

section Chain

variable (I : Interp)

/-- The key of a verifier, as its tape. -/
noncomputable def vkOf (vk : Tms) : Nat → Nat := look I.H I.alu I.sg I.ex vk zeros

def accOf (code : Code) (vk : Tms) (hd inn out : Nat → Nat) : (Nat → Nat → Nat) → (Nat → Nat) → Prop :=
  fun ms cs => Acc I.H I.alu I.sg I.ex code (vkOf I vk) hd inn out ms cs

/-- The verifier accepted this transcript of its `rounds` rounds. -/
def Took (code : Code) (vk : Tms) (rounds : Nat) (hd inn out : Nat → Nat) (msgs : Nat → Nat → Nat) (chals : Nat → Nat) :
    Prop :=
  accOf I code vk hd inn out (pushT (msgs rounds) (played rounds noMsgs zeros msgs chals).1)
    (played rounds noMsgs zeros msgs chals).2

/-- The holder of each key that a state reads signed `ctx`. -/
def Consents (id : Identity) (im : Impl) (s : Nat → Nat) (ctx : Nat) : Prop :=
  ∀ i, kindAt id.ports i = 2 ∨ kindAt id.ports i = 3 → Signed I.sg (look I.H I.alu I.sg I.ex im.view s i) ctx

/-- **The chain's rule.** A step is taken when the verifier in force accepts a transcript from the root held
to the new one, in the context of how many events the cell has had: no two steps have one context. An upgrade
is taken when the new implementation is admitted for the identity, the change of layout to it is one that
carries, its verifier accepts a transcript from the root held to the new one, and the holder of every key
that a state behind the root reads has signed it. An improvement is taken from anybody: the new
implementation is admitted, both take one message, the two are `Equivalent` by the programs shown, and the
new root is of the state that `to` makes of a state behind the old one. -/
inductive Run (id : Identity) (start : Cell) : List Event → Cell → Prop where
  | nil : Run id start [] start
  | step {es : List Event} {c : Cell} {post : Nat} {inn out : Nat → Nat} {msgs : Nat → Nat → Nat} {chals : Nat → Nat} :
      Run id start es c → Took I c.impl.code c.impl.vk c.impl.rounds (head c.root post es.length) inn out msgs chals →
      Run id start (es ++ [.step post inn out msgs chals]) ⟨c.impl, post⟩
  | upgrade {es : List Event} {c : Cell} {new : Impl} {mg : Mig} {post : Nat} {msgs : Nat → Nat → Nat} {chals : Nat → Nat}
      {shown : Nat → Nat} {ctx : Nat} :
      Run id start es c → Admits id new → Carries mg c.impl new →
      Took I mg.code mg.vk mg.rounds (pair c.root post) zeros zeros msgs chals →
      c.root = root I.H I.alu I.sg I.ex c.impl.com shown → Consents I id c.impl shown ctx →
      Run id start (es ++ [.upgrade new mg post msgs chals]) ⟨new, post⟩
  | improve {es : List Event} {c : Cell} {new : Impl} {t : Translation} {shown : Nat → Nat} :
      Run id start es c → Admits id new → Equivalent id c.impl new t → c.impl.rounds = 0 → new.rounds = 0 →
      c.root = root I.H I.alu I.sg I.ex c.impl.com shown → holds I.H I.alu I.sg I.ex c.impl.inv shown →
      Run id start (es ++ [.improve new t shown]) ⟨new, root I.H I.alu I.sg I.ex new.com (look I.H I.alu I.sg I.ex t.to shown)⟩

/-- **What the identity says of a history**, with no verifier, key or root in it: each step is within the
floor of the ports, read through the layout of the moment, and each replacement reads the same at every
port. -/
inductive Tracks (id : Identity) (g : Impl) (s₀ : Nat → Nat) : List Event → Impl → (Nat → Nat) → Prop where
  | nil : Tracks id g s₀ [] g s₀
  | step {es : List Event} {im : Impl} {s s' : Nat → Nat} {post : Nat} {inn out : Nat → Nat} {msgs : Nat → Nat → Nat}
      {chals : Nat → Nat} : Tracks id g s₀ es im s →
      Floor I.H I.alu I.sg I.ex id.ports im.view
        (dig I.H id.ports es.length (root I.H I.alu I.sg I.ex im.com s) post inn out) s s' inn out →
      Tracks id g s₀ (es ++ [.step post inn out msgs chals]) im s'
  | upgrade {es : List Event} {im new : Impl} {mg : Mig} {s s' : Nat → Nat} {post : Nat} {msgs : Nat → Nat → Nat}
      {chals : Nat → Nat} : Tracks id g s₀ es im s →
      (∀ i, look I.H I.alu I.sg I.ex im.view s i = look I.H I.alu I.sg I.ex new.view s' i) →
      Tracks id g s₀ (es ++ [.upgrade new mg post msgs chals]) new s'
  | improve {es : List Event} {im new : Impl} {t : Translation} {s s' shown : Nat → Nat} : Tracks id g s₀ es im s →
      (∀ i, look I.H I.alu I.sg I.ex im.view s i = look I.H I.alu I.sg I.ex new.view s' i) →
      Tracks id g s₀ (es ++ [.improve new t shown]) new s'

/-- What a step's verifier is sound for. -/
def stepGoal (id : Identity) (im : Impl) (s : Nat → Nat) (post ctx : Nat) (inn out : Nat → Nat) : Prop :=
  Either (Kept I.H I.alu I.sg I.ex id.ports im.com im.view im.inv s post ctx inn out) (Clash I.H I.alu I.sg I.ex im.com s)

/-- What the verifier of a change of layout is sound for. -/
def moveGoal (im new : Impl) (s : Nat → Nat) (post : Nat) : Prop :=
  Either (Carried I.H I.alu I.sg I.ex im.view new.com new.view new.inv s post) (Clash I.H I.alu I.sg I.ex im.com s)

/-- The interpreter uses the submitted hash on the recorded blocks and
separates every other block. This says nothing about collisions inside Q.
The closed book discharges it by its fallback encoding outside Q. -/
def QueryCover (Q : Nat → Nat → Prop) : Prop :=
  ∀ a b x y, I.H a b = I.H x y → (a = x ∧ b = y) ∨ (Q a b ∧ Q x y)

/-- The run asked both distinct blocks, independently of the state chosen
by a soundness or migration proof. -/
def QueriedClash (Q : Nat → Nat → Prop) : Prop :=
  ∃ a b x y, Q a b ∧ Q x y ∧ (a, b) ≠ (x, y) ∧ I.H a b = I.H x y

/-- A one-to-one interpretation has no exceptional blocks at all. -/
theorem empty_query_cover (inj : ∀ a b x y, I.H a b = I.H x y → a = x ∧ b = y) :
    QueryCover I (fun _ _ => False) :=
  fun _ _ _ _ e => .inl (inj _ _ _ _ e)

/-- Follow the actual commitment syntax to the node where the first
recorded input was hashed. Neither query can be supplied by a different run. -/
def RecordedAt (Q : Nat → Nat → Prop) (s : Nat → Nat) : Tm → Prop :=
  Tm.rec (motive := fun _ => Prop)
    (fun _ => False) (fun _ => False) (fun _ _ p q => p ∨ q)
    (fun a b p q => p ∨ q ∨
      let u := val I.H I.alu I.sg I.ex (own s) a zeros
      let v := val I.H I.alu I.sg I.ex (own s) b zeros
      ∃ x y, Q u v ∧ Q x y ∧ (u, v) ≠ (x, y) ∧ I.H u v = I.H x y)
    (fun _ _ p q => p ∨ q) (fun _ _ p q => p ∨ q) (fun _ _ _ p q => p ∨ q)
    (fun _ _ _ _ p q r t => p ∨ q ∨ r ∨ t) (fun _ => False)

/-- Extract both query receipts without losing the node at which the
first input occurred. -/
theorem recorded_of_clash {Q : Nat → Nat → Prop} (cover : QueryCover I Q)
    {com : Tm} {s : Nat → Nat} (c : Clash I.H I.alu I.sg I.ex com s) : RecordedAt I Q s com := by
  induction com with
  | lit | reg | ext => exact absurd_iff.1 c
  | rd _ _ l r | add _ _ l r | mul _ _ l r | op _ _ _ l r =>
    exact c _ (fun z => Or.inl (l z)) (fun z => Or.inr (r z))
  | sig _ _ _ _ a b d e =>
    exact c _ (fun z => Or.inl (a z)) fun z => z _ (fun w => Or.inr (Or.inl (b w))) fun w =>
      w _ (fun v => Or.inr (Or.inr (Or.inl (d v)))) (fun v => Or.inr (Or.inr (Or.inr (e v))))
  | hash _ _ l r =>
    refine c _ (fun z => Or.inl (l z)) fun z => z _ (fun w => Or.inr (Or.inl (r w))) ?_
    rintro ⟨x, y, eq, ne⟩
    rcases cover _ _ _ _ eq with same | pair
    · exact (absurd_iff.1 (ne same.1 same.2)).elim
    · refine Or.inr (Or.inr ⟨x, y, pair.1, pair.2, ?_, eq⟩)
      intro same
      exact absurd_iff.1 (ne (Prod.mk.inj same).1 (Prod.mk.inj same).2)

variable {I} in
/-- Both receipts belong to the fixed query set even if the commitment
state was supplied by an earlier migration proof. -/
theorem RecordedAt.queried {Q : Nat → Nat → Prop} {s : Nat → Nat} {com : Tm}
    (h : RecordedAt I Q s com) : QueriedClash I Q := by
  induction com with
  | lit | reg | ext => exact False.elim h
  | rd _ _ l r | add _ _ l r | mul _ _ l r | op _ _ _ l r => exact Or.elim h l r
  | sig _ _ _ _ a b c d => exact Or.elim h a fun z => Or.elim z b fun w => Or.elim w c d
  | hash _ _ l r =>
    exact Or.elim h l fun z => Or.elim z r fun hit => ⟨_, _, hit⟩

/-- A recorded collision requires two different queries. -/
#tooth one_query_no_clash : ∀ (J : Interp) (a b : Nat),
    ¬ QueriedClash J (fun x y => x = a ∧ y = b) := by
  rintro J a b ⟨u, v, x, y, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ne, _⟩
  exact ne rfl

/-- **What excuses a run**, named where it happened: a collision of two inputs in the recorded query set, or a challenge of an accepted transcript that was one of the few bad ones. -/
inductive Excused (Q : Nat → Nat → Prop) (id : Identity) (g : Impl) (s₀ : Nat → Nat) : List Event → Prop where
  | clash {es : List Event} {im : Impl} {s : Nat → Nat} : Tracks I id g s₀ es im s →
      RecordedAt I Q s im.com → Excused Q id g s₀ es
  | luckyStep {es : List Event} {im : Impl} {s : Nat → Nat} {post : Nat} {inn out : Nat → Nat} {msgs : Nat → Nat → Nat}
      {chals : Nat → Nat} : Tracks I id g s₀ es im s →
      Lucky (accOf I im.code im.vk (head (root I.H I.alu I.sg I.ex im.com s) post es.length) inn out) (num im.bound)
        (stepGoal I id im s post es.length inn out) im.rounds noMsgs zeros msgs chals →
      Excused Q id g s₀ (es ++ [.step post inn out msgs chals])
  | luckyUpgrade {es : List Event} {im new : Impl} {mg : Mig} {s : Nat → Nat} {post : Nat} {msgs : Nat → Nat → Nat}
      {chals : Nat → Nat} : Tracks I id g s₀ es im s →
      Lucky (accOf I mg.code mg.vk (pair (root I.H I.alu I.sg I.ex im.com s) post) zeros zeros) (num mg.bound)
        (moveGoal I im new s post) mg.rounds noMsgs zeros msgs chals →
      Excused Q id g s₀ (es ++ [.upgrade new mg post msgs chals])
  | later {es : List Event} (e : Event) : Excused Q id g s₀ es → Excused Q id g s₀ (es ++ [e])

/-- **What a run assumes**: the labels of its first verifier and of every verifier it takes. With no label
anywhere this is `True` twice. -/
def LobCost (g : Impl) (es : List Event) : Prop :=
  Holds I.H I.alu I.sg I.ex (vkOf I g.vk) g.labels ∧
    ∀ e ∈ es, ∀ new, e.puts = some new → Holds I.H I.alu I.sg I.ex (vkOf I new.vk) new.labels

variable {I}

/-- The verifier in force is admitted, and its labels are among those assumed. -/
theorem run_admits {id : Identity} {g : Impl} {r₀ : Nat} (hg : Admits id g) {es : List Event} {c : Cell}
    (run : Run I id ⟨g, r₀⟩ es c) (cost : LobCost I g es) :
    Admits id c.impl ∧ Holds I.H I.alu I.sg I.ex (vkOf I c.impl.vk) c.impl.labels := by
  induction run with
  | nil => exact ⟨hg, cost.1⟩
  | step _ _ ih => exact ih ⟨cost.1, fun e h => cost.2 e (List.mem_append_left _ h)⟩
  | upgrade _ ha _ _ _ _ _ => exact ⟨ha, cost.2 _ (List.mem_append_right _ (List.mem_singleton.2 rfl)) _ rfl⟩
  | improve _ ha _ _ _ _ _ _ => exact ⟨ha, cost.2 _ (List.mem_append_right _ (List.mem_singleton.2 rfl)) _ rfl⟩

/-- **Every chain of replacements keeps the identity.** From a first verifier admitted for the identity and a
first state with its invariant: after any run, the verifier in force is admitted for the same identity, and
a state with its invariant opens the root held and is reached from the first state by the history the
identity allows; or the run is excused, at a named place. The hash interpreter separates unrecorded blocks and the labels hold (`LobCost`). -/
theorem genealogy_chain_sound {Q : Nat → Nat → Prop} (cover : QueryCover I Q) (hl : Lawful I.alu) {id : Identity} {g : Impl} {s₀ : Nat → Nat} (hg : Admits id g)
    (h₀ : holds I.H I.alu I.sg I.ex g.inv s₀) {es : List Event} {c : Cell}
    (run : Run I id ⟨g, root I.H I.alu I.sg I.ex g.com s₀⟩ es c) (cost : LobCost I g es) :
    Admits id c.impl ∧
      ((∃ s, c.root = root I.H I.alu I.sg I.ex c.impl.com s ∧ holds I.H I.alu I.sg I.ex c.impl.inv s ∧
          Tracks I id g s₀ es c.impl s) ∨
        Excused I Q id g s₀ es) := by
  refine ⟨(run_admits hg run cost).1, ?_⟩
  induction run with
  | nil => exact Or.inl ⟨s₀, rfl, h₀, .nil⟩
  | @step es c post inn out msgs chals run' took ih =>
    have cost' : LobCost I g es := ⟨cost.1, fun e h => cost.2 e (List.mem_append_left _ h)⟩
    obtain ⟨⟨_, adm⟩, lbl⟩ := run_admits hg run' cost'
    rcases ih cost' with ⟨s, hr, hi, tr⟩ | ex
    · obtain ⟨cage, _⟩ := adm I.H I.alu I.sg I.ex hl lbl
      have snd := cage s post es.length inn out hi
      rw [hr] at took
      rcases sound_located _ _ _ _ _ _ msgs chals snd took with p | l
      · rcases either_iff.1 p with ⟨s', hp, hf, hi'⟩ | cl
        · exact Or.inl ⟨s', hp, hi', .step tr hf⟩
        · exact Or.inr (.later _ (.clash tr (recorded_of_clash I cover cl)))
      · exact Or.inr (.luckyStep tr l)
    · exact Or.inr (.later _ ex)
  | @upgrade es c new mg post msgs chals shown ctx run' ha hc took _ _ ih =>
    have cost' : LobCost I g es := ⟨cost.1, fun e h => cost.2 e (List.mem_append_left _ h)⟩
    rcases ih cost' with ⟨s, hr, hi, tr⟩ | ex
    · have snd := (hc I.H I.alu I.sg I.ex hl s hi).1 post
      rw [hr] at took
      rcases sound_located _ _ _ _ _ _ msgs chals snd took with p | l
      · rcases either_iff.1 p with ⟨s', hp, hsame, hi'⟩ | cl
        · exact Or.inl ⟨s', hp, hi', .upgrade tr hsame⟩
        · exact Or.inr (.later _ (.clash tr (recorded_of_clash I cover cl)))
      · exact Or.inr (.luckyUpgrade tr l)
    · exact Or.inr (.later _ ex)
  | @improve es c new t shown run' ha he _ _ opens _ ih =>
    have cost' : LobCost I g es := ⟨cost.1, fun e h => cost.2 e (List.mem_append_left _ h)⟩
    rcases ih cost' with ⟨s, hr, hi, tr⟩ | ex
    · obtain ⟨lands, same, bound, _⟩ := (he I.H I.alu I.sg I.ex hl).1 s hi
      rcases either_iff.1 (bound shown ‹_› (opens.symm.trans hr)) with ⟨e, _⟩ | cl
      · exact Or.inl ⟨_, e, lands, .improve tr same⟩
      · exact Or.inr (.later _ (.clash tr (recorded_of_clash I cover (ClashAt.clash cl))))
    · exact Or.inr (.later _ ex)

/-! ### The way out, as the chain takes it -/

/-- A prover that wins has a transcript for every sequence of challenges. -/
theorem wins_played (acc : (Nat → Nat → Nat) → (Nat → Nat) → Prop) :
    ∀ (n : Nat) (ms : Nat → Nat → Nat) (cs : Nat → Nat) (chals : Nat → Nat), Wins acc n ms cs →
      ∃ msgs : Nat → Nat → Nat, acc (pushT (msgs n) (played n ms cs msgs chals).1) (played n ms cs msgs chals).2
  | 0, _, _, _, ⟨m, h⟩ => ⟨fun _ => m, h⟩
  | n + 1, ms, cs, chals, ⟨m, h⟩ => by
    obtain ⟨msgs, hm⟩ := wins_played acc n (pushT m ms) (push (chals 0) cs) (fun k => chals (k + 1)) (h (chals 0))
    exact ⟨fun k => Nat.rec m (fun j _ => msgs j) k, hm⟩

/-- **Nobody can keep a cell's holders in.** Whatever verifier is in force, from the state its root opens to
there is a step in which everything leaves that the chain takes, whatever the challenges, once the holders
it asks have signed it. -/
theorem way_out (hl : Lawful I.alu) {id : Identity} {im : Impl} (adm : Admits id im)
    (lbl : Holds I.H I.alu I.sg I.ex (vkOf I im.vk) im.labels) (s : Nat → Nat) (hi : holds I.H I.alu I.sg I.ex im.inv s)
    (ctx : Nat) :
    ∃ (inn out : Nat → Nat) (post : Nat), Leaves I.H I.alu I.sg I.ex id.ports id.exit im.view s inn out ∧
      (Authd I.H I.alu I.sg I.ex id.ports id.exit im.view
          (dig I.H id.ports ctx (root I.H I.alu I.sg I.ex im.com s) post inn out) s →
        ∀ chals : Nat → Nat, ∃ msgs : Nat → Nat → Nat,
          Took I im.code im.vk im.rounds (head (root I.H I.alu I.sg I.ex im.com s) post ctx) inn out msgs chals) := by
  obtain ⟨_, fe⟩ := adm.2 I.H I.alu I.sg I.ex hl lbl
  obtain ⟨inn, out, post, lv, w⟩ := fe s ctx hi
  exact ⟨inn, out, post, lv, fun au chals => wins_played _ _ _ _ chals (w au)⟩

/-! ### The three verifiers of the wallet, as values

The closed terms the statements of `AgileVerifier.Proofs` are about, named: that each theorem below is its
proof there is the check that the names are those terms. -/

def wallet : Identity := ⟨walletPorts, 0, .nil⟩

def treeCom : Tm := Tm.hash (Tm.hash T(n0, n1) T(n0, n2)) T(n0, n0)
def treeView : Tms := Tms.cons T(n0, n1) (Tms.cons T(n0, n2) (Tms.cons T(n0, n0) Tms.nil))

/-- A message on tape `m` holds the old balances and key, the new ones, and a signature. -/
def assetsAt (m : Bits) : Fm :=
  Fm.and (Fm.eq (Tm.add T(m, n0) T(n2, n0)) (Tm.add T(m, n3) T(n3, n0)))
    (Fm.eq (Tm.add T(m, n1) T(n2, n1)) (Tm.add T(m, n4) T(n3, n1)))

def guardAt (m : Bits) : Fm :=
  Fm.or (Fm.and (Fm.eq T(n3, n0) L(n0)) (Fm.and (Fm.eq T(n3, n1) L(n0)) (Fm.eq T(m, n5) T(m, n2))))
    (Fm.eq (Tm.sig T(m, n2) stepDigest T(m, n6) T(m, n7)) L(n1))

def opensTreeAt (m : Bits) : Fm :=
  Fm.and (Fm.eq (Tm.hash (Tm.hash T(m, n0) T(m, n1)) T(m, n2)) T(n1, n0))
    (Fm.eq (Tm.hash (Tm.hash T(m, n3) T(m, n4)) T(m, n5)) T(n1, n1))

def directCode : Code :=
  Code.assert (Fm.and (Fm.eq (Tm.hash T(n5, n0) (Tm.hash T(n5, n1) (Tm.hash T(n5, n2) L(n0)))) T(n1, n0))
    (Fm.and (Fm.eq (Tm.hash T(n5, n3) (Tm.hash T(n5, n4) (Tm.hash T(n5, n5) L(n0)))) T(n1, n1))
      (Fm.and (assetsAt n5) (guardAt n5))))

def treeCode : Code := Code.assert (Fm.and (opensTreeAt n5) (Fm.and (assetsAt n5) (guardAt n5)))

def foldBody : Code :=
  Code.seq
    (Code.set (Tm.add (Tm.reg 2) (Tm.mul (Tm.add (Tm.rd L(n7) (Tm.reg 0)) (Tm.rd L(n2) (Tm.reg 0))) (Tm.rd L(n4) (Tm.reg 0)))))
    (Code.seq
      (Code.set (Tm.add (Tm.reg 2)
        (Tm.mul (Tm.add (Tm.rd L(n7) (Tm.add (Tm.reg 1) L(n3))) (Tm.rd L(n3) (Tm.reg 1))) (Tm.rd L(n4) (Tm.reg 1)))))
      (Code.set (Tm.add (Tm.reg 2) L(n1))))

def foldCode : Code :=
  Code.seq (Code.assert (Fm.and (opensTreeAt n7) (guardAt n7)))
    (Code.seq (Code.set L(n0)) (Code.seq (Code.set L(n0)) (Code.seq (Code.set L(n0))
      (Code.seq (Code.loop n2 foldBody) (Code.assert (Fm.eq (Tm.reg 2) (Tm.reg 1)))))))

def directImpl : Impl := ⟨directCode, .nil, 0, n0, chainCom, chainView, .tt, .nil⟩
def treeImpl : Impl := ⟨treeCode, .nil, 0, n0, treeCom, treeView, .tt, .nil⟩
def foldImpl : Impl := ⟨foldCode, .nil, 2, n1, treeCom, treeView, .tt, .nil⟩

/-- The verifiers of the changes of layout: the message is the state and both roots are recomputed; and, with
no change of layout, the root stays. -/
def toTree : Mig :=
  ⟨Code.assert (Fm.and (Fm.eq (Tm.hash T(n5, n0) (Tm.hash T(n5, n1) (Tm.hash T(n5, n2) L(n0)))) T(n1, n0))
    (Fm.eq (Tm.hash (Tm.hash T(n5, n0) T(n5, n1)) T(n5, n2)) T(n1, n1))), .nil, 0, n0⟩
def toChain : Mig :=
  ⟨Code.assert (Fm.and (Fm.eq (Tm.hash (Tm.hash T(n5, n0) T(n5, n1)) T(n5, n2)) T(n1, n0))
    (Fm.eq (Tm.hash T(n5, n0) (Tm.hash T(n5, n1) (Tm.hash T(n5, n2) L(n0)))) T(n1, n1))), .nil, 0, n0⟩
def stay : Mig := ⟨Code.assert (Fm.eq T(n1, n0) T(n1, n1)), .nil, 0, n0⟩

/-- **Three verifiers inhabit one identity with no assumption**: a chain opened word by word, a tree of
another layout, and a protocol of two rounds. -/
theorem direct_admits : Admits wallet directImpl := Proofs.direct_admitted _
theorem tree_admits : Admits wallet treeImpl := Proofs.tree_admitted _
theorem fold_admits : Admits wallet foldImpl := Proofs.fold_admitted _

theorem chain_to_tree : Carries toTree directImpl treeImpl := Proofs.migrate_a_b
theorem tree_to_chain : Carries toChain treeImpl directImpl := Proofs.migrate_b_a
theorem stay_carries (a b : Impl) (hc : a.com = b.com) (hv : a.view = b.view) (hi : a.inv = b.inv) : Carries stay a b := by
  unfold Carries
  rw [← hc, ← hv, ← hi]
  exact Proofs.migrate_same _ _ _

/-- The programs between the chain's layout and the tree's. A translator reads the state before the step from tape 0, the message that was
taken from tape 5, and the holder's signature of the new step from the words 4 and 5 of tape 4. -/
def chainToTree : Translation :=
  ⟨Tms.cons T(n0, n2) (Tms.cons T(n0, n0) (Tms.cons T(n0, n1) Tms.nil)),
   Tms.cons T(n5, n5) (Tms.cons T(n5, n3) (Tms.cons T(n5, n4) Tms.nil)),
   Tms.cons T(n0, n0) (Tms.cons T(n0, n1) (Tms.cons T(n0, n2) (Tms.cons T(n5, n3) (Tms.cons T(n5, n4) (Tms.cons T(n5, n5)
     (Tms.cons T(n4, n4) (Tms.cons T(n4, n5) Tms.nil))))))),
   Tms.cons T(n0, n1) (Tms.cons T(n0, n2) (Tms.cons T(n0, n0) Tms.nil)),
   Tms.cons T(n5, n3) (Tms.cons T(n5, n4) (Tms.cons T(n5, n5) Tms.nil)),
   Tms.cons T(n0, n1) (Tms.cons T(n0, n2) (Tms.cons T(n0, n0) (Tms.cons T(n5, n3) (Tms.cons T(n5, n4) (Tms.cons T(n5, n5)
     (Tms.cons T(n4, n4) (Tms.cons T(n4, n5) Tms.nil)))))))⟩

def treeToChain : Translation :=
  ⟨chainToTree.back, chainToTree.nxt', chainToTree.wit', chainToTree.to, chainToTree.nxt, chainToTree.wit⟩

/-- **The chain's verifier and the tree's take the same steps**, either way. -/
theorem chain_tree_equivalent : Equivalent wallet directImpl treeImpl chainToTree := Proofs.pareto_a_b
theorem tree_chain_equivalent : Equivalent wallet treeImpl directImpl treeToChain := Proofs.pareto_b_a

/-- In a wallet the one key is at the third port. -/
theorem wallet_consents {im : Impl} {s : Nat → Nat} {ctx : Nat} (h : Signed I.sg (look I.H I.alu I.sg I.ex im.view s 2) ctx) :
    Consents I wallet im s ctx := by
  intro i hi
  rcases i with _ | _ | _ | i
  · rcases hi with e | e
    · exact absurd (show (1 : Nat) = 2 from e) (by decide)
    · exact absurd (show (1 : Nat) = 3 from e) (by decide)
  · rcases hi with e | e
    · exact absurd (show (1 : Nat) = 2 from e) (by decide)
    · exact absurd (show (1 : Nat) = 3 from e) (by decide)
  · exact h
  · rcases hi with e | e
    · exact absurd (show (0 : Nat) = 2 from e) (by decide)
    · exact absurd (show (0 : Nat) = 3 from e) (by decide)

/-- **The chain's rule is taken**: under any reading of the symbols, a cell that starts under `direct` is
moved to the tree's layout by an improvement that nobody signs, and then put under `fold` by an upgrade that
the holder of its key signs. -/
theorem replaced_twice (s₀ : Nat → Nat) (ctx : Nat) (signed : Signed I.sg (s₀ 2) ctx) :
    let moved := look I.H I.alu I.sg I.ex chainToTree.to s₀
    let post := root I.H I.alu I.sg I.ex treeCom moved
    Run I wallet ⟨directImpl, root I.H I.alu I.sg I.ex chainCom s₀⟩
      [.improve treeImpl chainToTree s₀, .upgrade foldImpl stay post (fun _ => zeros) zeros]
      ⟨foldImpl, post⟩ := by
  intro moved post
  exact .upgrade (es := [.improve treeImpl chainToTree s₀]) (c := ⟨treeImpl, post⟩)
    (shown := moved) (ctx := ctx)
    (.improve (es := []) (shown := s₀) .nil tree_admits chain_tree_equivalent rfl rfl rfl trivial)
    fold_admits (stay_carries _ _ rfl rfl rfl) rfl rfl (wallet_consents signed)

/-! ### What an asset port holds through all of it -/

/-- What came in at port `i` over a history, and what went out. -/
def inflow (i : Nat) : List Event → Nat
  | [] => 0
  | .step _ inn _ _ _ :: es => inn i + inflow i es
  | .upgrade _ _ _ _ _ :: es => inflow i es
  | .improve _ _ _ :: es => inflow i es

def outflow (i : Nat) : List Event → Nat
  | [] => 0
  | .step _ _ out _ _ :: es => out i + outflow i es
  | .upgrade _ _ _ _ _ :: es => outflow i es
  | .improve _ _ _ :: es => outflow i es

theorem inflow_append (i : Nat) : ∀ es es' : List Event, inflow i (es ++ es') = inflow i es + inflow i es'
  | [], _ => by simp [inflow]
  | .step _ _ _ _ _ :: es, es' => by simp [inflow, inflow_append i es es', Nat.add_assoc]
  | .upgrade _ _ _ _ _ :: es, es' => by simp [inflow, inflow_append i es es']
  | .improve _ _ _ :: es, es' => by simp [inflow, inflow_append i es es']

theorem outflow_append (i : Nat) : ∀ es es' : List Event, outflow i (es ++ es') = outflow i es + outflow i es'
  | [], _ => by simp [outflow]
  | .step _ _ _ _ _ :: es, es' => by simp [outflow, outflow_append i es es', Nat.add_assoc]
  | .upgrade _ _ _ _ _ :: es, es' => by simp [outflow, outflow_append i es es']
  | .improve _ _ _ :: es, es' => by simp [outflow, outflow_append i es es']

/-- **An asset is conserved whatever verifies the cell and however its state is written**: over any history
the identity allows, what an asset port held at first and everything that came in is what it holds now and
everything that went out. -/
theorem asset_conserved {id : Identity} {g : Impl} {s₀ : Nat → Nat} {es : List Event} {im : Impl} {s : Nat → Nat}
    (tr : Tracks I id g s₀ es im s) (i : Nat) (hk : kindAt id.ports i = 1) :
    look I.H I.alu I.sg I.ex g.view s₀ i + inflow i es = look I.H I.alu I.sg I.ex im.view s i + outflow i es := by
  induction tr with
  | nil => rfl
  | @step es im s s' post inn out msgs chals _ hf ih =>
    have e : add (look I.H I.alu I.sg I.ex im.view s i) (inn i) = add (look I.H I.alu I.sg I.ex im.view s' i) (out i) := by
      have := hf i
      rw [hk] at this
      exact this
    rw [add_eq, add_eq] at e
    rw [inflow_append, outflow_append]
    simp only [inflow, outflow, Nat.add_zero]
    omega
  | @upgrade es im new mg s s' post msgs chals _ hsame ih =>
    rw [inflow_append, outflow_append, ← hsame i]
    simp only [inflow, outflow, Nat.add_zero]
    exact ih
  | @improve es im new t s s' shown _ hsame ih =>
    rw [inflow_append, outflow_append, ← hsame i]
    simp only [inflow, outflow, Nat.add_zero]
    exact ih

end Chain

/-! ## Why a replacement that nobody signs asks for more than admission

`AdmitsVerifier` says that from every state a step out has a proof. It does not say who can find one. -/

/-- The tree's verifier, which also asks for two numbers, each at least two, whose product is `n`. -/
def lockedCode (n : Bits) : Code :=
  Code.assert (Fm.and (Fm.and (opensTreeAt n5) (Fm.and (assetsAt n5) (guardAt n5)))
    (Fm.eq
      (Tm.mul (Tm.add T(n5, Bits.b0 (Bits.b0 (Bits.b0 (Bits.b1 Bits.nil)))) L(n2))
        (Tm.add T(n5, Bits.b1 (Bits.b0 (Bits.b0 (Bits.b1 Bits.nil)))) L(n2)))
      (Tm.lit n)))

def lockedImpl (n : Bits) : Impl := ⟨lockedCode n, .nil, 0, n0, treeCom, treeView, .tt, .nil⟩

/-- What it takes, the tree's verifier takes, and the message has the two factors at its words 8 and 9. -/
theorem locked_took {I : Interp} {n : Bits} {vk hd inn out m : Nat → Nat}
    (h : Acc I.H I.alu I.sg I.ex (lockedCode n) vk hd inn out (single m) zeros) :
    Acc I.H I.alu I.sg I.ex treeCode vk hd inn out (single m) zeros ∧ (m 8 + 2) * (m 9 + 2) = num n := by
  obtain ⟨tree, lock⟩ := h
  have lock : mul (add (m 8) 2) (add (m 9) 2) = num n := lock
  rw [mul_eq, add_eq, add_eq] at lock
  exact ⟨tree, lock⟩

/-- It is admitted for the wallet whenever the number has two such factors: the proof of the step out has them. -/
theorem locked_admits (n : Bits) (x y : Nat) (hf : (x + 2) * (y + 2) = num n) : Admits wallet (lockedImpl n) := by
  refine ⟨fun _ _ h => (absurd_iff.1 h).elim, fun H alu sg ex _ _ => ⟨?_, ?_⟩⟩
  · exact fun s post ctx inn out hi m h =>
      Proofs.tree_cage H alu sg ex s post ctx inn out hi m (locked_took (I := ⟨H, alu, sg, ex⟩) h).1
  · intro s ctx _
    refine ⟨zeros, push (s 1) (push (s 2) zeros), H (H 0 0) (s 0), Proofs.wallet_leaves H alu sg ex treeView s, fun au => ?_⟩
    obtain ⟨r, t, ht⟩ := au 2
    refine ⟨push (s 1) (push (s 2) (push (s 0) (push 0 (push 0 (push (s 0) (push r (push t (push x (push y zeros))))))))),
      ⟨⟨rfl, rfl⟩, ⟨?_, ?_⟩, fun _ _ g => g ht⟩, ?_⟩
    · exact (PanZk.ZkLean.VkRefinement.Proofs.zero_add (s 1)).symm
    · exact (PanZk.ZkLean.VkRefinement.Proofs.zero_add (s 2)).symm
    · show mul (add x 2) (add y 2) = num n
      rw [mul_eq, add_eq, add_eq]
      exact hf

/-- **Admission and a carried layout do not say that the holders can go on.** For every number with two factors,
the verifier that asks for them is admitted for the wallet, and the tree's layout is carried to it as it is.
Yet every proof that it takes has two factors of the number in it. A certificate of its admission shows that
they exist and not what they are: whoever put this verifier in force without the holders' word, on those two
statements, would be the only one who can make the cell take a step. -/
theorem existential_exit_ransom_counterexample (n : Bits) (x y : Nat) (hf : (x + 2) * (y + 2) = num n) :
    Admits wallet (lockedImpl n) ∧ Carries stay treeImpl (lockedImpl n) ∧
      ∀ (I : Interp) (vk hd inn out m : Nat → Nat),
        Acc I.H I.alu I.sg I.ex (lockedImpl n).code vk hd inn out (single m) zeros → (m 8 + 2) * (m 9 + 2) = num n :=
  ⟨locked_admits n x y hf, stay_carries _ _ rfl rfl rfl, fun _ _ _ _ _ _ h => (locked_took h).2⟩

/-- **A replacement cannot keep its proof private.** For arbitrary implementations and
hash functions the specified program supplies the new proof, and its computed root
agrees with every source post-opening. An exception must show a collision between
that opening and the decoded message at the same commitment node. -/
theorem paretoEquiv_eliminates_ransom {I : Interp} (hl : Lawful I.alu) {id : Identity} {a b : Impl} {t : Translation}
    (he : Equivalent id a b t) {s : Nat → Nat} (hi : holds I.H I.alu I.sg I.ex a.inv s) {post ctx : Nat} {inn out m : Nat → Nat}
    (took : Acc I.H I.alu I.sg I.ex a.code (vkOf I a.vk) (head (root I.H I.alu I.sg I.ex a.com s) post ctx) inn out (single m) zeros) :
    let old := root I.H I.alu I.sg I.ex a.com s
    let new := root I.H I.alu I.sg I.ex b.com (look I.H I.alu I.sg I.ex t.to s)
    let after := root I.H I.alu I.sg I.ex b.com (landed I.H I.alu I.sg I.ex a.com t.nxt s post ctx inn out m)
    let decodedPre := landed I.H I.alu I.sg I.ex a.com t.nxt' s post ctx inn out (push 0 (push 0 (push 0 m)))
    let decodedPost := landed I.H I.alu I.sg I.ex a.com t.nxt' s post ctx inn out m
    ((∀ g : Nat → Nat,
        Resigned I.H I.alu I.sg I.ex id.ports a.view s (dig I.H id.ports ctx old post inn out)
          (dig I.H id.ports ctx new after inn out) g →
        Acc I.H I.alu I.sg I.ex b.code (vkOf I b.vk) (head new after ctx)
          inn out (single (tab I.H I.alu I.sg I.ex (seen s old post ctx inn out g m) t.wit zeros)) zeros) ∧
      (∀ s', post = root I.H I.alu I.sg I.ex a.com s' →
        after = root I.H I.alu I.sg I.ex b.com (look I.H I.alu I.sg I.ex t.to s') ∨
          (post = root I.H I.alu I.sg I.ex a.com decodedPost ∧ ClashAt I.H I.alu I.sg I.ex a.com s' decodedPost))) ∨
      (root I.H I.alu I.sg I.ex a.com decodedPre = old ∧ ClashAt I.H I.alu I.sg I.ex a.com s decodedPre) := by
  intro old new after decodedPre decodedPost
  have steps := ((he I.H I.alu I.sg I.ex hl).1 s hi).2.2.2
  rcases either_iff.1 (steps post ctx inn out m took) with ⟨acc, align⟩ | bad
  · exact .inl ⟨acc, fun s' opened => either_iff.1 (align s' opened)⟩
  · exact .inr bad

/-- For the chain-to-tree improvement the holder can build the entire new proof from the
old state, the accepted message and the two new signature words. For an injective hash
the computed tree root agrees with every opening of the accepted chain post-state. -/
theorem chain_tree_eliminates_ransom {I : Interp} (hl : Lawful I.alu)
    (hinj : ∀ a b a' b', I.H a b = I.H a' b' → a = a' ∧ b = b')
    (s : Nat → Nat) {post ctx : Nat} {inn out m : Nat → Nat}
    (took : Acc I.H I.alu I.sg I.ex directCode zeros
      (head (root I.H I.alu I.sg I.ex chainCom s) post ctx) inn out (single m) zeros) (g : Nat → Nat) :
    let pre := I.H (I.H (s 0) (s 1)) (s 2)
    let after := I.H (I.H (m 3) (m 4)) (m 5)
    let proof := push (s 0) (push (s 1) (push (s 2) (push (m 3)
      (push (m 4) (push (m 5) (push (g 4) (push (g 5) zeros)))))))
    Resigned I.H I.alu I.sg I.ex walletPorts chainView s
      (dig I.H walletPorts ctx (root I.H I.alu I.sg I.ex chainCom s) post inn out)
      (dig I.H walletPorts ctx pre after inn out) g →
    Acc I.H I.alu I.sg I.ex treeCode zeros (head pre after ctx) inn out (single proof) zeros ∧
      ∀ s', post = root I.H I.alu I.sg I.ex chainCom s' → after = I.H (I.H (s' 0) (s' 1)) (s' 2) := by
  intro pre after proof signed
  rcases paretoEquiv_eliminates_ransom (I := I) hl chain_tree_equivalent (s := s) trivial (post := post) (ctx := ctx)
      (inn := inn) (out := out) (m := m) took with ⟨accept, aligned⟩ | clash
  · refine ⟨accept g signed, fun s' opened => ?_⟩
    exact (aligned s' opened).resolve_right (fun c => no_clash _ _ _ hinj _ _ (ClashAt.clash c.2))
  · exact (no_clash _ _ _ hinj _ _ (ClashAt.clash clash.2)).elim

/-- **An improvement to the verifier that asks for the factors has them in the open.** Whatever programs show the
tree's verifier and that one `Equivalent`, the program `wit` among them, run on the step of the empty wallet in
which nothing moves, writes two factors of the number: under the machine's unit, a hash without second
preimages and no signature, all of which everybody can run. -/
theorem pareto_lock_is_public (n : Bits) (t : Translation) (he : Equivalent wallet treeImpl (lockedImpl n) t) :
    (tab hashInj alu64 (fun _ _ _ _ => 0) (fun _ _ => 0)
          (seen zeros (hashInj (hashInj 0 0) 0) (hashInj (hashInj 0 0) 0) 0 zeros zeros zeros zeros) t.wit zeros 8 + 2) *
        (tab hashInj alu64 (fun _ _ _ _ => 0) (fun _ _ => 0)
          (seen zeros (hashInj (hashInj 0 0) 0) (hashInj (hashInj 0 0) 0) 0 zeros zeros zeros zeros) t.wit zeros 9 + 2) =
      num n := by
  have took : Acc hashInj alu64 (fun _ _ _ _ => 0) (fun _ _ => 0) treeCode zeros
      (head (hashInj (hashInj 0 0) 0) (hashInj (hashInj 0 0) 0) 0) zeros zeros (single zeros) zeros :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ f _ => f ⟨rfl, rfl, rfl⟩⟩
  have steps := ((he hashInj alu64 (fun _ _ _ _ => 0) (fun _ _ => 0) alu64_lawful).1 zeros trivial).2.2.2
  rcases either_iff.1 (steps (hashInj (hashInj 0 0) 0) 0 zeros zeros zeros took) with ⟨h, _⟩ | c
  · exact (locked_took (I := ⟨hashInj, alu64, fun _ _ _ _ => 0, fun _ _ => 0⟩) (h zeros (resigned_unsigned _ _ _ _ _ _ _ _ _))).2
  · exact (no_clash _ _ _ (fun _ _ _ _ => hashInj_inj) _ _ (ClashAt.clash c.2)).elim

/-- An always-accepting one-round verifier takes a mint of five from an empty wallet.
The exact transcript fails the step goal and loses soundness at its only challenge. -/
#tooth luckyStep_excused_witness :
    let I0 : Interp := ⟨hashInj, alu64, fun _ _ _ _ => 0, fun _ _ => 0⟩
    let g1 : Impl := ⟨Code.assert Fm.tt, .nil, 1, n0, chainCom, chainView, .tt, .nil⟩
    let post := hashInj 5 (hashInj 0 (hashInj 0 0))
    let hd := head (root I0.H I0.alu I0.sg I0.ex g1.com zeros) post 0
    let goal := stepGoal I0 wallet g1 zeros post 0 zeros zeros
    Took I0 g1.code g1.vk g1.rounds hd zeros zeros noMsgs zeros ∧
      ¬ goal ∧
      Lucky (accOf I0 g1.code g1.vk hd zeros zeros) (num g1.bound)
        goal g1.rounds noMsgs zeros noMsgs zeros ∧
      Excused I0 (fun _ _ => False) wallet g1 zeros [.step post zeros zeros noMsgs zeros] := by
  intro I0 g1 post hd goal
  have invalid : ¬ goal := by
    intro sg
    rcases either_iff.1 sg with ⟨s', hpost, hfloor, _⟩ | c
    · have f0 : (0 : Nat) = s' 0 := hfloor 0
      have f5 : (5 : Nat) = s' 0 := (hashInj_inj (b' := hashInj (s' 1) (hashInj (s' 2) 0)) hpost).1
      omega
    · exact no_clash _ _ _ (fun _ _ _ _ => hashInj_inj) _ _ c
  have lucky : Lucky (accOf I0 g1.code g1.vk hd zeros zeros) (num g1.bound)
      goal g1.rounds noMsgs zeros noMsgs zeros := .inl fun hs => invalid (hs zeros trivial)
  exact ⟨trivial, invalid, lucky, .luckyStep (es := []) .nil lucky⟩

#assert_std_axioms alu64_lawful no_clash ClashAt.clash no_self_clash unrelated_second_preimage_rejected dead_verifier_refuted minting_verifier_refuted leaky_auth_refuted
  unpermitted_label_refuted relabelled_refuted hnode flows_binds dig_binds sound_located bad_few lucky_count run_admits empty_query_cover recorded_of_clash RecordedAt.queried one_query_no_clash genealogy_chain_sound wins_played way_out
  direct_admits tree_admits fold_admits chain_to_tree tree_to_chain stay_carries replaced_twice asset_conserved
  chain_tree_equivalent tree_chain_equivalent existential_exit_ransom_counterexample
  paretoEquiv_eliminates_ransom chain_tree_eliminates_ransom pareto_lock_is_public luckyStep_excused_witness

end PanZk.ZkLean.AgileVerifier
