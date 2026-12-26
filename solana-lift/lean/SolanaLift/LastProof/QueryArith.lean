-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.PathMerge
import SolanaLift.LastProof.StepsLoops
import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import Init.Data.Nat.PowMod

/-!
# `SolanaLift.LastProof.QueryArith` — what the rows of a round are combined to and where they lie

The functions `queriesF` calls on a row, each read over every run that goes on:

* `rootPowerF_product` gives the product of the selected memory words.
* `rootPowerF_spec` gives the modular power and exact order when `LoadedRoots` holds.
* `dotExtF_spec`: the sum of the products of `N` pairs of elements, at `d`.
* `dotBaseF_spec`: `Σ_b w_b · T_b` for the words `w_b` of the row, each found below `p`, and the elements `T_b` of the table.
* `hornerBaseF_spec`: `Σ_j c_j y^j` for the `N` coefficients at `r2` and the word `y`.

`natToRing_words`, `scale_words`: a number below `p` times an element is that element's words times it.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist

set_option autoImplicit false

/-! ## Numbers of `F_p` in `E` -/

theorem natToRing_words : ∀ y : Nat, (natToRing y : Ext) = ofWords (fun i => if i = 0 then y else 0)
  | 0 => by
    rw [show (fun i : Nat => if i = 0 then (0 : Nat) else 0) = fun _ => 0 from funext fun i => by split <;> rfl]
    exact ofWords_zero.symm
  | y + 1 => by
    show CommRingOps.add CommRingOps.one (natToRing y) = _
    rw [natToRing_words y, ← ofWords_one, ofWords_add]
    exact ofWords_congr fun i _ => by by_cases h : i = 0 <;> simp [h, Nat.add_comm]

/-- A number times an element: each word times the number. -/
theorem scale_words (y : Nat) (w : Nat → Nat) : CommRingOps.mul (natToRing y : Ext) (ofWords w) = ofWords (fun l => y * w l) := by
  rw [natToRing_words, ofWords_mul]
  apply ofWords_congr
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mulNat_0, mulNat_1, mulNat_2, mulNat_3, mulNat_4, mulNat_5]

theorem scale_words' (y : Nat) (w : Nat → Nat) : CommRingOps.mul (ofWords w) (natToRing y : Ext) = ofWords (fun l => w l * y) := by
  rw [LawfulCommRing.mul_comm, scale_words]
  exact ofWords_congr fun l _ => by rw [Nat.mul_comm]

/-! ## Horner's rule in a ring -/

section Horner
variable {R : Type} [LawfulCommRing R] (c : Nat → R) (y : R)

/-- `Σ_{j<n} c_{b+j} y^j`. -/
def tailSum (b n : Nat) : R := sumTo (fun j => CommRingOps.mul (c (b + j)) (ringPow y j)) n

theorem tailSum_one (b : Nat) : tailSum c y b 1 = c b := by
  show CommRingOps.add CommRingOps.zero (CommRingOps.mul (c (b + 0)) CommRingOps.one) = c b
  rw [LawfulCommRing.zero_add, LawfulCommRing.mul_one, Nat.add_zero]

/-- One step of Horner's rule: the tail from `b + 1`, times `y`, plus `c_b`, is the tail from `b`. -/
theorem horner_step : ∀ (n b : Nat),
    CommRingOps.add (CommRingOps.mul (tailSum c y (b + 1) n) y) (c b) = tailSum c y b (n + 1)
  | 0, b => by
    rw [tailSum_one]
    show CommRingOps.add (CommRingOps.mul CommRingOps.zero y) (c b) = c b
    rw [LawfulCommRing.zero_mul, LawfulCommRing.zero_add]
  | n + 1, b => by
    have ih := horner_step n b
    show CommRingOps.add (CommRingOps.mul (CommRingOps.add (tailSum c y (b + 1) n)
        (CommRingOps.mul (c (b + 1 + n)) (ringPow y n))) y) (c b) =
      CommRingOps.add (tailSum c y b (n + 1)) (CommRingOps.mul (c (b + (n + 1))) (ringPow y (n + 1)))
    rw [← ih, LawfulCommRing.right_distrib, LawfulCommRing.add_assoc, LawfulCommRing.add_comm (CommRingOps.mul _ y) (c b),
      ← LawfulCommRing.add_assoc, LawfulCommRing.mul_assoc, show b + 1 + n = b + (n + 1) by omega]
    show _ = CommRingOps.add _ (CommRingOps.mul _ (CommRingOps.mul y (ringPow y n)))
    rw [LawfulCommRing.mul_comm (ringPow y n) y]

end Horner

/-! ## `rootPowerF` -/

def powStep (M : Bytes) (D x : Nat) (acc j : Nat) : Nat :=
  if x.testBit j then acc * (get64 M (adr (8 * (D - j)))).toNat % prime else acc

theorem adr_sub8 {a : Nat} (h : 8 ≤ a) (h' : a < 2 ^ 64) : adr a + 0xfffffffffffffff8 = adr (a - 8) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, adr_toNat h', adr_toNat (by omega)]
  simp only [UInt64.reduceToNat]
  omega

theorem rootPowN_eq (M : Bytes) (D x : Nat) : rootPowN M D x = (List.range D).foldl (powStep M D x) 1 := rfl

theorem foldl_same {α β : Type} (f : α → β → α) : ∀ (l : List β) (a : α), (∀ b ∈ l, ∀ x, f x b = x) → l.foldl f a = a
  | [], _, _ => rfl
  | b :: l, a, h => by
    rw [List.foldl_cons, h b (List.mem_cons_self ..) a]
    exact foldl_same f l a fun b' hb' => h b' (List.mem_cons_of_mem _ hb')

def rpA : List Insn := [movi r0 1, lsh r2 3]
def rpB1 : List Insn := [mov r3 r1, andi r3 1]
def rpB2 : List Insn := [ld64 r4 r2 0, mul r0 r4, modp r0]
def rpB3 : List Insn := [rsh r1 1, addi r2 (-8)]
def rpBody : Code := .seq rpB1 (.seq (.unless ⟨.eq, r3, .imm 0⟩ rpB2) rpB3)

theorem rootPowerF_eq : rootPowerF = .seq rpA (.loop rpBody ⟨.ne, r1, .imm 0⟩) := rfl

/-- After `j` bits. -/
structure RootInv (M : Bytes) (D x : Nat) (s : St) (j : Nat) (u : St) : Prop where
  r0 : u.reg 0 = adr ((List.range j).foldl (powStep M D x) 1)
  r1 : u.reg 1 = adr (x / 2 ^ j)
  r2 : u.reg 2 = adr (8 * (D - j))
  mem : u.mem = s.mem

theorem powStep_lt (M : Bytes) (D x : Nat) : ∀ j, (List.range j).foldl (powStep M D x) 1 < prime
  | 0 => by show 1 < prime; decide
  | j + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    unfold powStep
    split
    · exact Nat.mod_lt _ (by decide)
    · exact powStep_lt M D x j

/-- The low-level product of selected words for any table of base-field elements. -/
theorem rootPowerF_product {fs : List Code} {D' n : Nat} {s t : St} (h : Exec fs D' rootPowerF s n t) {x D : Nat}
    (h1 : s.reg 1 = adr x) (h2 : s.reg 2 = adr D) (hx : x < 2 ^ D) (hD : 1 ≤ D) (hD' : D ≤ 27)
    (hroot : ∀ j, j ≤ 27 → (get64 s.mem.byte (adr (8 * j))).toNat < prime) :
    t.reg 0 = adr (rootPowN s.mem.byte D x) ∧ t.mem = s.mem := by
  have hxb : x < 2 ^ 64 := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
  rw [rootPowerF_eq] at h
  obtain ⟨u, _, _, x1, x2, -⟩ := exec_seq h
  obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
  have I0 : RootInv s.mem.byte D x s 0 (run rpA s) := by
    refine ⟨by simp only [rpA]; asm []; rfl, by simp only [rpA]; asm [h1]; simp, ?_, by simp only [rpA]; asm []⟩
    simp only [rpA]
    asm [h2]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftLeft, adr_toNat (by omega), adr_toNat (by omega)]
    simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq, Nat.sub_zero]
    omega
  refine every_loop (I := fun u => ∃ j, j < D ∧ RootInv s.mem.byte D x s j u)
    (J := fun u => ∃ j, j < D ∧ RootInv s.mem.byte D x s (j + 1) u)
    (Q := fun u => u.reg 0 = adr (rootPowN s.mem.byte D x) ∧ u.mem = s.mem) ?_ ?_ ?_ D' _ _ t x2 ⟨0, hD, I0⟩
  · intro D2 v n2 w xb ⟨j, hj, I⟩
    obtain ⟨v1, _, _, y1, y2, -⟩ := exec_seq xb
    obtain ⟨-, rfl⟩ := exec_ops y1 (fun k e => by cases e)
    obtain ⟨v2, _, _, y3, y4, -⟩ := exec_seq y2
    obtain ⟨-, rfl⟩ := exec_ops y4 (fun k e => by cases e)
    have hxj : x / 2 ^ j < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hxb
    have b0 : (run rpB1 v).reg 3 = adr (x / 2 ^ j % 2) := by
      simp only [rpB1]; asm [andi_step, I.r1]; exact adr_and_one hxj
    have bm : (run rpB1 v).mem = v.mem := by simp only [rpB1]; asm [andi_step]
    have bk : ∀ q : Reg, q = 0 ∨ q = 1 ∨ q = 2 → (run rpB1 v).reg q = v.reg q := by
      intro q hq; rcases hq with rfl | rfl | rfl <;> simp only [rpB1] <;> asm [andi_step]
    have hW : (get64 s.mem.byte (adr (8 * (D - j)))).toNat < prime := hroot (D - j) (by omega)
    have hacc := powStep_lt s.mem.byte D x j
    -- the bit, and the product when it is set
    have hA := I.r0
    have hW' : (get64 v.mem.byte (adr (8 * (D - j)))).toNat < prime := by rw [I.mem]; exact hW
    have v2s : v2.reg 0 = adr ((List.range (j + 1)).foldl (powStep s.mem.byte D x) 1) ∧ v2.reg 1 = v.reg 1 ∧
        v2.reg 2 = v.reg 2 ∧ v2.mem = v.mem := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (List.range j).foldl (powStep s.mem.byte D x) 1 = A at hacc hA ⊢
      unfold powStep
      rw [Nat.testBit_eq_decide_div_mod_eq, ← I.mem]
      cases y3 with
      | skip e =>
        rw [holds_eq_zero, b0] at e
        have e : x / 2 ^ j % 2 = 0 := (adr_eq0 (by omega)).mp (by simpa using e)
        rw [e]
        exact ⟨by rw [bk 0 (by decide), hA]; rfl, bk 1 (by decide), bk 2 (by decide), bm⟩
      | enter e r =>
        rw [holds_eq_zero, b0] at e
        have e : x / 2 ^ j % 2 = 1 := by
          have : x / 2 ^ j % 2 ≠ 0 := fun h => by rw [h] at e; simp at e
          omega
        obtain ⟨-, rfl⟩ := exec_ops r (fun k e => by cases e)
        rw [e]
        refine ⟨?_, by simp only [rpB2]; asm [mul_next, modp_next]; exact bk 1 (by decide),
          by simp only [rpB2]; asm [mul_next, modp_next]; exact bk 2 (by decide), by simp only [rpB2]; asm [mul_next, modp_next]; exact bm⟩
        simp only [rpB2]
        asm [mul_next, modp_next]
        rw [bk 0 (by decide), bk 2 (by decide), bm, hA, I.r2]
        simp only [decide_true, ite_true]
        generalize get64 v.mem.byte (adr (8 * (D - j))) = W at hW' ⊢
        have hp : prime = 2013265921 := rfl
        have hprod : A * W.toNat < 2 ^ 64 := by
          have := Nat.mul_lt_mul_of_lt_of_le hacc (Nat.le_of_lt hW') (by decide)
          rw [hp] at this; omega
        apply UInt64.toNat_inj.mp
        rw [adr_toNat (show A * W.toNat % prime < 2 ^ 64 by have := Nat.mod_lt (A * W.toNat) (show 0 < prime by decide); rw [hp] at this ⊢; omega),
          UInt64.toNat_mod, UInt64.toNat_mul, adr_toNat (show A < 2 ^ 64 by rw [hp] at hacc; omega), Nat.mod_eq_of_lt hprod]
        rfl
    obtain ⟨c0, c1, c2, cm⟩ := v2s
    refine ⟨j, hj, ⟨?_, ?_, ?_, ?_⟩⟩
    · simp only [rpB3]; asm []; exact c0
    · simp only [rpB3]; asm [UInt64.reduceAnd]; rw [c1, I.r1, adr_shr1 hxj, Nat.pow_succ, Nat.div_div_eq_div_mul]
    · simp only [rpB3]; asm []; rw [c2, I.r2, adr_sub8 (by omega) (by omega)]; congr 1; omega
    · simp only [rpB3]; asm []; rw [cm, I.mem]
  · intro v ⟨j, hj, I⟩ c
    rw [holds_ne_zero, I.r1] at c
    refine ⟨j + 1, Nat.lt_of_not_le fun hle => ?_, I⟩
    have : x / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hle))
    rw [this] at c; simp at c
  · intro v ⟨j, hj, I⟩ c
    rw [holds_ne_zero, I.r1] at c
    have hz : x / 2 ^ (j + 1) = 0 := (adr_eq0 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hxb)).mp (by simpa using c)
    have hxl : x < 2 ^ (j + 1) := by
      rcases Nat.lt_or_ge x (2 ^ (j + 1)) with h | h
      · exact h
      · exact absurd hz (Nat.ne_of_gt (Nat.div_pos h (Nat.two_pow_pos _)))
    refine ⟨?_, I.mem⟩
    have hsplit : List.range D = List.range (j + 1) ++ (List.range (D - (j + 1))).map (j + 1 + ·) := by
      rw [← List.range_add]; congr 1; omega
    rw [I.r0, rootPowN_eq, hsplit, List.foldl_append]
    congr 1
    refine (foldl_same _ _ _ fun b hb a => ?_).symm
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
    unfold powStep
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hxl (Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl

/-- The mathematical words of the root table, with a kernel-reducible
square-and-multiply implementation of both modular exponentiations. -/
def rootWord (j : Nat) : Nat :=
  Nat.powMod (Nat.powMod 31 15 prime) (2 ^ (27 - j)) prime

/-- What loading the 28 little-endian words at address zero must establish.
A check that each word fits in the base field does not identify the table. -/
def LoadedRoots (M : Bytes) : Prop :=
  ∀ j, j ≤ 27 → (get64 M (adr (8 * j))).toNat = rootWord j

theorem rootWord_lt (j : Nat) : rootWord j < prime := by
  rw [rootWord, Nat.powMod_def]
  exact Nat.mod_lt _ (by decide)

/-- Word `D - j` is the power selected by bit `j` of the exponent. -/
theorem rootWord_bit {D j : Nat} (hD : D ≤ 27) (hj : j ≤ D) :
    rootWord D ^ (2 ^ j) % prime = rootWord (D - j) := by
  simp only [rootWord, Nat.powMod_def]
  rw [← Nat.pow_mod, ← Nat.pow_mul, ← Nat.pow_add, show 27 - D + j = 27 - (D - j) by omega]

private theorem rootWord_zero : rootWord 0 = 1 := by decide +kernel
private theorem rootWord_one : rootWord 1 ≠ 1 := by decide +kernel

/-- Exact order, including exclusion of every nonmultiple of the order. -/
theorem rootWord_order (D : Nat) (hD : D ≤ 27) (n : Nat) :
    rootWord D ^ n % prime = 1 ↔ 2 ^ D ∣ n := by
  constructor
  · induction D generalizing n with
    | zero => intro _; rw [Nat.pow_zero]; exact Nat.one_dvd n
    | succ D ih =>
      intro hn
      have hs : rootWord (D + 1) ^ 2 % prime = rootWord D := rootWord_bit (j := 1) hD (by omega)
      have hd : 2 ^ D ∣ n := by
        apply (ih (by omega) n)
        rw [← hs, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm 2, Nat.pow_mul, Nat.pow_mod, hn]
        rfl
      obtain ⟨k, rfl⟩ := hd
      rw [Nat.pow_mul, Nat.pow_mod, rootWord_bit hD (by omega), show D + 1 - D = 1 by omega] at hn
      have hk : k % 2 = 0 := by
        refine Classical.byContradiction fun hk => ?_
        have hs' : rootWord 1 ^ 2 % prime = 1 :=
          (rootWord_bit (D := 1) (j := 1) (by decide) (by decide)).trans rootWord_zero
        rw [show k = 2 * (k / 2) + 1 by omega, Nat.pow_succ, Nat.pow_mul, Nat.mul_mod,
          Nat.pow_mod (rootWord 1 ^ 2), hs', Nat.one_pow, Nat.mod_eq_of_lt (by decide : 1 < prime), Nat.mod_eq_of_lt (rootWord_lt 1),
          Nat.one_mul, Nat.mod_eq_of_lt (rootWord_lt 1)] at hn
        exact rootWord_one hn
      exact ⟨k / 2, by rw [Nat.pow_succ, Nat.mul_assoc, show 2 * (k / 2) = k by omega]⟩
  · rintro ⟨k, rfl⟩
    rw [Nat.pow_mul, Nat.pow_mod, rootWord_bit hD (Nat.le_refl D), Nat.sub_self,
      rootWord_zero, Nat.one_pow]
    rfl

theorem rootPowN_power {M : Bytes} (h : LoadedRoots M) {D x : Nat}
    (hD : D ≤ 27) (hx : x < 2 ^ D) : rootPowN M D x = rootWord D ^ x % prime := by
  have calcBits (j : Nat) (hj : j ≤ D) :
      (List.range j).foldl (powStep M D x) 1 = rootWord D ^ (x % 2 ^ j) % prime := by
    induction j with
    | zero =>
      rw [Nat.pow_zero, Nat.mod_one, Nat.pow_zero]
      rfl
    | succ j ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      unfold powStep
      rw [Nat.testBit_eq_decide_div_mod_eq, h _ (by omega), ← rootWord_bit hD (by omega), Nat.mod_pow_succ]
      by_cases b : x / 2 ^ j % 2 = 1
      · rw [b, ite_eq_left (by decide), Nat.mul_one, Nat.pow_add, Nat.mod_mul_mod, Nat.mul_mod_mod]
      · rw [show x / 2 ^ j % 2 = 0 by omega, ite_eq_right (by decide), Nat.mul_zero, Nat.add_zero]
  rw [rootPowN_eq, calcBits D (Nat.le_refl D), Nat.mod_eq_of_lt hx]

/-- With the root table loaded, the returned word is the promised modular
power and its base has exact order `2^D`. The function preserves memory. -/
theorem rootPowerF_spec {fs : List Code} {D' n : Nat} {s t : St} (h : Exec fs D' rootPowerF s n t) {x D : Nat}
    (h1 : s.reg 1 = adr x) (h2 : s.reg 2 = adr D) (hx : x < 2 ^ D) (hD : 1 ≤ D) (hD' : D ≤ 27)
    (hroot : LoadedRoots s.mem.byte) :
    t.reg 0 = adr (rootWord D ^ x % prime) ∧ t.mem = s.mem ∧
      ∀ n, rootWord D ^ n % prime = 1 ↔ 2 ^ D ∣ n := by
  obtain ⟨ret, mem⟩ := rootPowerF_product h h1 h2 hx hD hD'
    (fun j hj => by rw [hroot j hj]; exact rootWord_lt j)
  exact ⟨ret.trans (congrArg adr (rootPowN_power hroot hD' hx)), mem, rootWord_order D hD'⟩

/-- All-zero read-only data passes the old range check but cannot be a root table. -/
#tooth tooth_zero_roots :
    (∀ j, j ≤ 27 → (get64 (fun _ => 0) (adr (8 * j))).toNat < prime) ∧
    ¬ LoadedRoots (fun _ => 0) := by
  refine ⟨(fun _ _ => by simp only [get64]; decide), fun h => ?_⟩
  have bad : 0 = 1 := (h 0 (by decide)).trans rootWord_zero
  contradiction

#assert_std_axioms rootPowerF_product rootPowerF_spec rootWord_order rootPowN_power tooth_zero_roots horner_step scale_words

/-! ## `dotExtF` -/

/-- **`dotExtF`**: the sum of the products of the `N` pairs of elements at `a + 24 j` and `b + 24 j`, canonical, at `d`; no byte changed
outside its 24. -/
theorem dotExtF_spec {fs : List Code} (F : HasField fs) {D' n : Nat} {s t : St} (hx : Exec fs D' (dotExtF fMulAdd) s n t)
    {d a b N : Nat} (h1 : s.reg 1 = adr d) (h2 : s.reg 2 = adr a) (h3 : s.reg 3 = adr b) (h4 : s.reg 4 = adr N) (hN : 1 ≤ N)
    (hN' : N < 2 ^ 63) (hd : Ok24 d)
    (hel : ∀ j, j < N → Ok24 (a + 24 * j) ∧ Ok24 (b + 24 * j) ∧ canonAt s.mem.byte (a + 24 * j) ∧ canonAt s.mem.byte (b + 24 * j) ∧
      SepN d (a + 24 * j) ∧ SepN d (b + 24 * j)) :
    canonAt t.mem.byte d ∧
      elt t.mem.byte d = sumTo (fun j => CommRingOps.mul (elt s.mem.byte (a + 24 * j)) (elt s.mem.byte (b + 24 * j))) N ∧
      ∀ z, ¬ (z - adr d < 24) → t.mem.byte z = s.mem.byte z := by
  rw [dotExtF_eq] at hx
  obtain ⟨u0, k1, k2, hu0, hl, -⟩ := exec_seq hx
  obtain ⟨-, eu0⟩ := exec_ops hu0 (fun _ e => by cases e)
  have u6 : u0.reg 6 = adr (a + 24 * 0) := by rw [eu0]; asm [h2, Nat.add_zero]
  have u7 : u0.reg 7 = adr (b + 24 * 0) := by rw [eu0]; asm [h3, Nat.add_zero]
  have u8 : u0.reg 8 = adr N := by rw [eu0]; asm [h4]
  have u9 : u0.reg 9 = adr d := by rw [eu0]; asm [h1]
  have um : u0.mem.byte = put64 (put64 (put64 s.mem.byte (adr d) 0) (adr d + 8) 0) (adr d + 16) 0 := by
    rw [eu0]; asm [h1]
  clear eu0 hu0 hx
  let M := s.mem.byte
  let f : Nat → Ext := fun j => CommRingOps.mul (elt M (a + 24 * j)) (elt M (b + 24 * j))
  let I : St → Prop := fun u => ∃ k, k < N ∧ u.reg 9 = adr d ∧ u.reg 6 = adr (a + 24 * k) ∧ u.reg 7 = adr (b + 24 * k) ∧
    (u.reg 8).toNat = N - k ∧ Canon u.mem.byte (adr d) ∧ eltAt u.mem.byte (adr d) = sumTo f k ∧
    ∀ z, ¬ (z - adr d < 24) → u.mem.byte z = M z
  let Q : St → Prop := fun u => Canon u.mem.byte (adr d) ∧ eltAt u.mem.byte (adr d) = sumTo f N ∧
    ∀ z, ¬ (z - adr d < 24) → u.mem.byte z = M z
  have I0 : I u0 := by
    obtain ⟨fr, cz, ez⟩ := put3_elt M (adr d) 0 (.inl rfl)
    refine ⟨0, by omega, u9, u6, u7, by rw [u8, toNat_adr (by omega), Nat.sub_zero], by rw [um]; exact cz, by rw [um, ez, ofWords_v0]; rfl,
      fun z hz => by rw [um]; exact fr z hz⟩
  have step : ∀ u m v, I u → Exec fs D' (.seq (.ops [mov r1 r9, mov r2 r6, mov r3 r7])
      (.seq (.call fMulAdd) (.ops [addi r6 24, addi r7 24, addi r8 (-1)]))) u m v →
      (Cond.holds ⟨.ne, r8, .imm 0⟩ v = false → Q v) ∧ (Cond.holds ⟨.ne, r8, .imm 0⟩ v = true → I v) := by
    intro u m' v ⟨k, hk, r9, r6, r7, r8, cd, ed, fr⟩ hb
    obtain ⟨w, _, _, hw, hb2, -⟩ := exec_seq hb
    obtain ⟨-, ew⟩ := exec_ops hw (fun _ e => by cases e)
    obtain ⟨w', _, _, hc, hw3, -⟩ := exec_seq hb2
    obtain ⟨-, ev⟩ := exec_ops hw3 (fun _ e => by cases e)
    have w1 : w.reg 1 = adr d := by rw [ew]; asm [r9]
    have w2 : w.reg 2 = adr (a + 24 * k) := by rw [ew]; asm [r6]
    have w3 : w.reg 3 = adr (b + 24 * k) := by rw [ew]; asm [r7]
    have wm : w.mem = u.mem := by rw [ew]; asm []
    have w6 : w.reg 6 = u.reg 6 := by rw [ew]; asm []
    have w7 : w.reg 7 = u.reg 7 := by rw [ew]; asm []
    have w8 : w.reg 8 = u.reg 8 := by rw [ew]; asm []
    have w9 : w.reg 9 = u.reg 9 := by rw [ew]; asm []
    clear ew hw
    obtain ⟨oa, ob, ca, cb, sa, sb⟩ := hel k hk
    have sA : Sep (adr (a + 24 * k)) (adr d) := sep_of oa hd (sepN_symm sa)
    have sB : Sep (adr (b + 24 * k)) (adr d) := sep_of ob hd (sepN_symm sb)
    have kA := elt_kept fr sA
    have kB := elt_kept fr sB
    have := call_op F .mulAdd hc (by rw [wm, w2]; exact kA.2 ca) (by rw [wm, w3]; exact kB.2 cb) (fun _ => by rw [wm, w1]; exact cd)
      (.inr (by rw [w1, w2]; exact sA)) (.inr (by rw [w1, w3]; exact sB))
    rw [w1, w2, w3, wm] at this
    obtain ⟨c', v', k', -, -, regs⟩ := this
    have vm : v.mem = w'.mem := by rw [ev]; asm []
    have v6 : v.reg 6 = adr (a + 24 * (k + 1)) := by
      rw [ev]; asm []; rw [regs 6 (by decide), w6, r6, adr_step]
    have v7 : v.reg 7 = adr (b + 24 * (k + 1)) := by
      rw [ev]; asm []; rw [regs 7 (by decide), w7, r7, adr_step]
    have v8 : (v.reg 8).toNat = N - k - 1 := by
      have e : v.reg 8 = u.reg 8 + 0xffffffffffffffff := by rw [ev]; asm []; rw [regs 8 (by decide), w8]
      rw [e, toNat_dec (by omega), r8]
    have v9 : v.reg 9 = adr d := by rw [ev]; asm []; rw [regs 9 (by decide), w9, r9]
    clear ev hw3
    have val : eltAt v.mem.byte (adr d) = sumTo f (k + 1) := by
      rw [vm, v', ed, kA.1, kB.1]; rfl
    have frv : ∀ z, ¬ (z - adr d < 24) → v.mem.byte z = M z := fun z hz => by rw [vm, k' z hz]; exact fr z hz
    rw [holds_ne_zero]
    refine ⟨fun hc0 => ?_, fun hc1 => ?_⟩
    · have z : v.reg 8 = 0 := by simpa using hc0
      have : N - k - 1 = 0 := by rw [← v8, z]; rfl
      have hk1 : k + 1 = N := by omega
      refine ⟨by rw [vm]; exact c', by rw [val, hk1], frv⟩
    · have z : v.reg 8 ≠ 0 := by simpa using hc1
      have : N - k - 1 ≠ 0 := fun e => z (UInt64.toNat_inj.mp (by rw [v8, e]; rfl))
      exact ⟨k + 1, by omega, v9, v6, v7, by rw [v8]; omega, by rw [vm]; exact c', val, frv⟩
  exact loop_inv I Q step _ _ _ hl I0

#assert_std_axioms dotExtF_spec

/-! ## Six words made one by one from the element at `r1` and the one at `r2` -/

/-- Between the six words of a block that remakes the element at `r1` word by word: `k` of them are made, `F j` each. -/
structure SixMid (s : St) (F : Nat → UInt64) (k : Nat) (t : St) : Prop where
  r1 : t.reg 1 = s.reg 1
  r2 : t.reg 2 = s.reg 2
  r3 : t.reg 3 = s.reg 3
  r4 : t.reg 4 = s.reg 4
  fp : t.reg 10 = s.reg 10
  old : ∀ j, k ≤ j → j < 6 → get32 t.mem.byte (s.reg 1 + cOf j) = get32 s.mem.byte (s.reg 1 + cOf j)
  src : ∀ j, j < 6 → get32 t.mem.byte (s.reg 2 + cOf j) = get32 s.mem.byte (s.reg 2 + cOf j)
  done : ∀ j, j < k → get32 t.mem.byte (s.reg 1 + cOf j) = F j &&& 0xffffffff
  out : ∀ z, ¬ (z - s.reg 1 < 24) → t.mem.byte z = s.mem.byte z

theorem sixMid_start (s : St) (F : Nat → UInt64) : SixMid s F 0 s :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩

/-- One word: the block's run stores `G` of the word at `r1`, the one at `r2` and `r3`, and keeps the registers. -/
theorem sixMid_step (s : St) (F : Nat → UInt64) (G : UInt64 → UInt64 → UInt64 → UInt64) (k : Nat) (hk : k < 6)
    (hF : F k = G (get32 s.mem.byte (s.reg 1 + cOf k)) (get32 s.mem.byte (s.reg 2 + cOf k)) (s.reg 3))
    (h2 : ∀ z, z - s.reg 2 < 24 → ¬ (z - s.reg 1 < 24)) (t v : St) (M : SixMid s F k t)
    (hm : v.mem.byte = put32 t.mem.byte (t.reg 1 + cOf k) (G (get32 t.mem.byte (t.reg 1 + cOf k)) (get32 t.mem.byte (t.reg 2 + cOf k)) (t.reg 3)))
    (hr : ∀ q : Reg, q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 10 → v.reg q = t.reg q) : SixMid s F (k + 1) v := by
  rw [M.r1, M.r2, M.r3, M.old k (Nat.le_refl _) hk, M.src k hk, ← hF] at hm
  refine ⟨(hr 1 (by decide)).trans M.r1, (hr 2 (by decide)).trans M.r2, (hr 3 (by decide)).trans M.r3, (hr 4 (by decide)).trans M.r4,
    (hr 10 (by decide)).trans M.fp, ?_, ?_, ?_, ?_⟩
  · intro j hj hj6
    rw [hm, get32_put32_far (cOf_far (s.reg 1) k j hk hj6 (by omega))]
    exact M.old j (by omega) hj6
  · intro j hj
    rw [hm, get32_put32_far (apart_far h2 (cOf_le k) (cOf_le j))]
    exact M.src j hj
  · intro j hj
    rw [hm]
    by_cases e : j = k
    · subst e; exact get32_put32 _ _ _
    · rw [get32_put32_far (cOf_far (s.reg 1) k j hk (by omega) (Ne.symm e))]
      exact M.done j (by omega)
  · intro z hz
    rw [hm, put32_apart _ (out_far (cOf_le k) hz)]
    exact M.out z hz

/-- Six words below `p` made at `r1` are the element of them. -/
theorem sixMid_elt {s t : St} {F : Nat → UInt64} (M : SixMid s F 6 t) (hF : ∀ l, l < 6 → (F l).toNat < p) :
    Canon t.mem.byte (s.reg 1) ∧ eltAt t.mem.byte (s.reg 1) = ofWords (fun l => (F l).toNat) := by
  have e : ∀ l, l < 6 → wd t.mem.byte (s.reg 1) l = (F l).toNat := fun l hl => by
    unfold wd; rw [M.done l hl, and_low _ (by have := hF l hl; rw [p_eq] at this; omega)]
  exact ⟨fun l hl => by rw [e l hl]; exact hF l hl, ofWords_congr fun l hl => by rw [e l hl]⟩

/-! ## `hornerBaseF` -/

def hoA : List Insn := [mov r5 r4, addi r5 (-1), muli r5 24, add r2 r5]
def hoC (l : Nat) : List Insn := [ld32 r0 r2 (i16 (4 * l)), st32 r1 (i16 (4 * l)) r0]
def hoB (l : Nat) : List Insn := [ld32 r0 r1 (i16 (4 * l)), mul r0 r3, ld32 r5 r2 (i16 (4 * l)), add r0 r5, modp r0, st32 r1 (i16 (4 * l)) r0]

theorem hornerBaseF_eq : hornerBaseF = .seq (.ops (hoA ++ hoC 0 ++ hoC 1 ++ hoC 2 ++ hoC 3 ++ hoC 4 ++ hoC 5))
    (.seq (.ops [addi r4 (-1)]) (.loop (.ops ([addi r2 (-24)] ++ hoB 0 ++ hoB 1 ++ hoB 2 ++ hoB 3 ++ hoB 4 ++ hoB 5 ++ [addi r4 (-1)]))
      ⟨.ne, r4, .imm 0⟩)) := rfl

theorem hoC_run (l : Nat) (hl : l < 6) (u : St) :
    (run (hoC l) u).mem.byte = put32 u.mem.byte (u.reg 1 + cOf l) (get32 u.mem.byte (u.reg 2 + cOf l)) ∧
    ∀ q : Reg, q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 10 → (run (hoC l) u).reg q = u.reg q := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  refine ⟨by asm [hoC, i16, cOf, ld32, st32], fun q hq => by rcases hq with rfl | rfl | rfl | rfl | rfl <;> asm [hoC, i16, ld32, st32]⟩

theorem hoB_run (l : Nat) (hl : l < 6) (u : St) :
    (run (hoB l) u).mem.byte = put32 u.mem.byte (u.reg 1 + cOf l)
      ((get32 u.mem.byte (u.reg 1 + cOf l) * u.reg 3 + get32 u.mem.byte (u.reg 2 + cOf l)) % 2013265921) ∧
    ∀ q : Reg, q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 10 → (run (hoB l) u).reg q = u.reg q := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  refine ⟨by asm [hoB, i16, cOf, ld32, st32, mul_next, modp_next], fun q hq => by
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> asm [hoB, i16, ld32, st32, mul_next, modp_next]⟩

/-- Six blocks one after another, each remaking a word. -/
theorem six_run (B : Nat → List Insn) (G : UInt64 → UInt64 → UInt64 → UInt64)
    (hB : ∀ l, l < 6 → ∀ u : St, (run (B l) u).mem.byte = put32 u.mem.byte (u.reg 1 + cOf l)
      (G (get32 u.mem.byte (u.reg 1 + cOf l)) (get32 u.mem.byte (u.reg 2 + cOf l)) (u.reg 3)) ∧
      ∀ q : Reg, q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 10 → (run (B l) u).reg q = u.reg q)
    (s : St) (h2 : ∀ z, z - s.reg 2 < 24 → ¬ (z - s.reg 1 < 24)) :
    SixMid s (fun j => G (get32 s.mem.byte (s.reg 1 + cOf j)) (get32 s.mem.byte (s.reg 2 + cOf j)) (s.reg 3)) 6
      (run (B 0 ++ B 1 ++ B 2 ++ B 3 ++ B 4 ++ B 5) s) := by
  simp only [run_append]
  have st : ∀ k, k < 6 → ∀ t, SixMid s (fun j => G (get32 s.mem.byte (s.reg 1 + cOf j)) (get32 s.mem.byte (s.reg 2 + cOf j)) (s.reg 3)) k t →
      SixMid s (fun j => G (get32 s.mem.byte (s.reg 1 + cOf j)) (get32 s.mem.byte (s.reg 2 + cOf j)) (s.reg 3)) (k + 1) (run (B k) t) :=
    fun k hk t M => sixMid_step s _ G k hk rfl h2 t _ M (hB k hk t).1 (hB k hk t).2
  exact st 5 (by decide) _ (st 4 (by decide) _ (st 3 (by decide) _ (st 2 (by decide) _ (st 1 (by decide) _
    (st 0 (by decide) _ (sixMid_start _ _))))))

theorem adr_sub_lit {a k : Nat} (hk : k ≤ a) (ha : a < 2 ^ 64) (hk' : 0 < k) (hk2 : k < 2 ^ 64) :
    adr a + UInt64.ofNat (2 ^ 64 - k) = adr (a - k) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, adr_toNat ha, adr_toNat (by omega), UInt64.toNat_ofNat']
  omega

theorem word_val {a c : UInt64} {y : Nat} (ha : a.toNat < p) (hc : c.toNat < p) (hy : y < p) :
    ((a * adr y + c) % 2013265921).toNat = (a.toNat * y + c.toNat) % p := by
  have hp : p = 2013265921 := rfl
  have hay : a.toNat * y < 2013265921 * 2013265921 := Nat.mul_lt_mul'' (by omega) (by omega)
  rw [UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_mul, adr_toNat (by omega), Nat.mod_eq_of_lt (a := a.toNat * y) (by omega),
    Nat.mod_eq_of_lt (a := a.toNat * y + c.toNat) (by omega)]
  rfl

/-- While `hornerBaseF` goes from the last coefficient down: `i` of them are taken in. -/
structure HornInv (s : St) (A N y : Nat) (i : Nat) (u : St) : Prop where
  r1 : u.reg 1 = s.reg 1
  r2 : u.reg 2 = adr (A + 24 * (N - 1 - i))
  r3 : u.reg 3 = adr y
  r4 : u.reg 4 = adr (N - 1 - i)
  canon : Canon u.mem.byte (s.reg 1)
  val : eltAt u.mem.byte (s.reg 1) = tailSum (fun j => elt s.mem.byte (A + 24 * j)) (natToRing y) (N - 1 - i) (i + 1)
  out : ∀ z, ¬ (z - s.reg 1 < 24) → u.mem.byte z = s.mem.byte z

/-- **`hornerBaseF`**: `Σ_{j<N} c_j y^j` at `r1`, canonical, for the `N` canonical coefficients `c_j` at `r2 + 24 j` and the word
`y = r3`; no byte outside the result's 24 changes. -/
theorem hornerBaseF_spec {fs : List Code} {D' n : Nat} {s t : St} (h : Exec fs D' hornerBaseF s n t) {A N y : Nat}
    (h2 : s.reg 2 = adr A) (h3 : s.reg 3 = adr y) (h4 : s.reg 4 = adr N) (hN : 2 ≤ N) (hN' : N < 2 ^ 31) (hy : y < prime)
    (hAN : A + 24 * N ≤ 2 ^ 64) (hA : ∀ j, j < N → canonAt s.mem.byte (A + 24 * j) ∧ Sep (adr (A + 24 * j)) (s.reg 1)) :
    Canon t.mem.byte (s.reg 1) ∧
      eltAt t.mem.byte (s.reg 1) = sumTo (fun j => CommRingOps.mul (elt s.mem.byte (A + 24 * j)) (ringPow (natToRing y) j)) N ∧
      ∀ z, ¬ (z - s.reg 1 < 24) → t.mem.byte z = s.mem.byte z := by
  have hy' : y < p := hy
  have hAb : A + 24 * (N - 1) + 24 ≤ 2 ^ 64 := by omega
  rw [hornerBaseF_eq] at h
  obtain ⟨u1, _, _, x1, x2, -⟩ := exec_seq h
  obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
  obtain ⟨u2, _, _, x3, x4, -⟩ := exec_seq x2
  obtain ⟨-, rfl⟩ := exec_ops x3 (fun k e => by cases e)
  -- the last coefficient, copied to `r1`
  have a2 : (run hoA s).reg 2 = adr (A + 24 * (N - 1)) := by
    simp only [hoA]; asm [muli_next, h2, h4]
    rw [adr_pred (by omega) (by omega), show (24 : UInt64) = adr 24 from rfl, ← UInt64.ofNat_mul, adr_add, Nat.mul_comm]
  have ak : ∀ q : Reg, q = 1 ∨ q = 3 ∨ q = 4 ∨ q = 10 → (run hoA s).reg q = s.reg q := by
    intro q hq; rcases hq with rfl | rfl | rfl | rfl <;> simp only [hoA] <;> asm [muli_next]
  have am : (run hoA s).mem = s.mem := by simp only [hoA]; asm [muli_next]
  have sepL : ∀ j, j < N → ∀ z, z - adr (A + 24 * j) < 24 → ¬ (z - s.reg 1 < 24) := fun j hj => (hA j hj).2.apart
  have six0 := six_run hoC (fun _ c _ => c) (fun l hl u => hoC_run l hl u) (run hoA s)
    (by rw [a2, ak 1 (by decide)]; exact sepL (N - 1) (by omega))
  have cN := (hA (N - 1) (by omega)).1
  obtain ⟨c0, e0⟩ := sixMid_elt six0 (fun l hl => by rw [a2, am]; exact cN l hl)
  simp only [run_append] at x4 six0 c0 e0
  generalize run (hoC 5) (run (hoC 4) (run (hoC 3) (run (hoC 2) (run (hoC 1) (run (hoC 0) (run hoA s)))))) = v0 at x4 six0 c0 e0
  have I0 : HornInv s A N y 0 (run [addi r4 (-1)] v0) := by
    refine ⟨by asm []; rw [six0.r1, ak 1 (by decide)], by asm []; rw [six0.r2, a2]; rfl, by asm []; rw [six0.r3, ak 3 (by decide), h3],
      by asm []; rw [six0.r4, ak 4 (by decide), h4, adr_pred (by omega) (by omega)]; rfl, ?_, ?_, ?_⟩
    · rw [show (run [addi r4 (-1)] v0).mem = v0.mem by asm [], ← ak 1 (by decide)]; exact c0
    · rw [show (run [addi r4 (-1)] v0).mem = v0.mem by asm [], ← ak 1 (by decide), e0, tailSum_one, a2, am]
      rfl
    · intro z hz
      rw [show (run [addi r4 (-1)] v0).mem = v0.mem by asm [], six0.out z (by rw [ak 1 (by decide)]; exact hz), am]
  refine every_loop (I := fun u => ∃ i, i + 1 < N ∧ HornInv s A N y i u) (J := fun u => ∃ i, i + 1 < N ∧ HornInv s A N y (i + 1) u)
    (Q := fun u => Canon u.mem.byte (s.reg 1) ∧
      eltAt u.mem.byte (s.reg 1) = sumTo (fun j => CommRingOps.mul (elt s.mem.byte (A + 24 * j)) (ringPow (natToRing y) j)) N ∧
      ∀ z, ¬ (z - s.reg 1 < 24) → u.mem.byte z = s.mem.byte z) ?_ ?_ ?_ D' _ _ t x4 ⟨0, by omega, I0⟩
  · intro D2 u n2 v xb ⟨i, hi, I⟩
    obtain ⟨-, ev⟩ := exec_ops xb (fun k e => by cases e)
    subst ev
    simp only [List.append_assoc, run_append]
    have w2 : (run [addi r2 (-24)] u).reg 2 = adr (A + 24 * (N - 1 - (i + 1))) := by
      asm []; rw [I.r2, show (18446744073709551592 : UInt64) = UInt64.ofNat (2 ^ 64 - 24) from rfl, adr_sub_lit (by omega) (by omega)
        (by decide) (by decide)]; congr 1; omega
    have wk : ∀ q : Reg, q = 1 ∨ q = 3 ∨ q = 4 ∨ q = 10 → (run [addi r2 (-24)] u).reg q = u.reg q := by
      intro q hq; rcases hq with rfl | rfl | rfl | rfl <;> asm []
    have wm : (run [addi r2 (-24)] u).mem = u.mem := by asm []
    have hj : N - 1 - (i + 1) < N := by omega
    have six1 := six_run hoB (fun a c y' => (a * y' + c) % 2013265921) (fun l hl w => hoB_run l hl w) (run [addi r2 (-24)] u)
      (by rw [w2, wk 1 (by decide), I.r1]; exact sepL _ hj)
    have cj := (hA _ hj).1
    -- the coefficient's words, read where only `r1`'s bytes changed
    have kc : ∀ l, l < 6 → get32 u.mem.byte (adr (A + 24 * (N - 1 - (i + 1))) + cOf l) =
        get32 s.mem.byte (adr (A + 24 * (N - 1 - (i + 1))) + cOf l) := fun l hl =>
      get32_congr fun k hk => I.out _ (apart_far (sepL _ hj) (cOf_le 0) (cOf_le l) k hk |> fun f => by
        have := f; intro h'; apply (sepL _ hj (adr (A + 24 * (N - 1 - (i + 1))) + cOf l + k) ?_) ; exact h'
        have e : adr (A + 24 * (N - 1 - (i + 1))) + cOf l + k - adr (A + 24 * (N - 1 - (i + 1))) = cOf l + k := by grind
        rw [e, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
        have := cOf_le l; have := UInt64.lt_iff_toNat_lt.mp hk; simp only [UInt64.reduceToNat] at *; omega)
    obtain ⟨c1, e1⟩ := sixMid_elt six1 (fun l hl => by
      rw [w2, wk 1 (by decide), wk 3 (by decide), wm, I.r1, I.r3, kc l hl]
      rw [word_val (I.canon l hl) (cj l hl) hy']
      exact Nat.mod_lt _ (by decide))
    simp only [run_append] at six1 c1 e1
    generalize run (hoB 5) (run (hoB 4) (run (hoB 3) (run (hoB 2) (run (hoB 1) (run (hoB 0) (run [addi r2 (-24)] u)))))) = w at six1 c1 e1 ⊢
    rw [wk 1 (by decide), I.r1] at c1 e1
    have outw : ∀ z, ¬ (z - s.reg 1 < 24) → w.mem.byte z = s.mem.byte z := fun z hz => by
      rw [six1.out z (by rw [wk 1 (by decide), I.r1]; exact hz), wm]; exact I.out z hz
    refine ⟨i, hi, ⟨by asm []; rw [six1.r1, wk 1 (by decide), I.r1], by asm []; rw [six1.r2, w2],
      by asm []; rw [six1.r3, wk 3 (by decide), I.r3], ?_, by rw [show (run [addi r4 (-1)] w).mem = w.mem by asm []]; exact c1, ?_,
      fun z hz => by rw [show (run [addi r4 (-1)] w).mem = w.mem by asm []]; exact outw z hz⟩⟩
    · asm []; rw [six1.r4, wk 4 (by decide), I.r4, show N - 1 - (i + 1) = N - 1 - i - 1 by omega, adr_pred (by omega) (by omega)]
    · rw [show (run [addi r4 (-1)] w).mem = w.mem by asm [], e1]
      try rw [w2]
      rw [wk 3 (by decide), wm, I.r3]
      have e2 : ofWords (fun l => ((get32 u.mem.byte (s.reg 1 + cOf l) * adr y +
          get32 u.mem.byte (adr (A + 24 * (N - 1 - (i + 1))) + cOf l)) % 2013265921).toNat) =
          CommRingOps.add (CommRingOps.mul (eltAt u.mem.byte (s.reg 1)) (natToRing y))
            (eltAt s.mem.byte (adr (A + 24 * (N - 1 - (i + 1))))) := by
        unfold eltAt
        rw [scale_words', ofWords_add]
        apply ofWords_congr
        intro l hl
        rw [kc l hl, word_val (I.canon l hl) (cj l hl) hy', Nat.mod_mod]
        rfl
      rw [e2, I.val]
      have := horner_step (fun j => elt s.mem.byte (A + 24 * j)) (natToRing y) (i + 1) (N - 1 - (i + 1))
      rw [show N - 1 - (i + 1) + 1 = N - 1 - i by omega] at this
      exact this
  · intro u ⟨i, hi, I⟩ c
    rw [holds_ne_zero, I.r4] at c
    refine ⟨i + 1, Nat.lt_of_not_le fun hle => ?_, I⟩
    rw [show N - 1 - (i + 1) = 0 by omega] at c; simp at c
  · intro u ⟨i, hi, I⟩ c
    rw [holds_ne_zero, I.r4] at c
    have : N - 1 - (i + 1) = 0 := (adr_eq0 (by omega)).mp (by simpa using c)
    refine ⟨I.canon, ?_, I.out⟩
    rw [I.val, show N - 1 - (i + 1) = 0 by omega, show i + 1 + 1 = N by omega]
    unfold tailSum
    exact sumTo_congr N fun j _ => by rw [Nat.zero_add]

#assert_std_axioms hornerBaseF_spec

/-! ## `dotBaseF` -/

def dbV (i : Nat) : Reg := UInt8.ofNat (5 + i)
def dbAcc (l : Nat) : Int16 := -48 + 8 * i16 l
def dbInit : List Insn := [movi r0 0] ++ (List.range 6).map fun l => st64 fp (dbAcc l) r0
def dbWord (i : Nat) : Code := .seq [ld32 (dbV i) r2 (i16 (4 * i))] (require ⟨.lt, dbV i, .imm P⟩)
def dbTerm (l i : Nat) : List Insn := [ld32 r0 r3 (i16 (24 * i + 4 * l)), mul r0 (dbV i), add r9 r0]
def dbAccum (l : Nat) : List Insn := [ld64 r9 fp (dbAcc l)] ++ ((List.range 4).flatMap (dbTerm l)) ++ [modp r9, st64 fp (dbAcc l) r9]
def dbStep : List Insn := [addi r2 16, addi r3 96, addi r4 (-1)]
def dbOutB (l : Nat) : List Insn := [ld64 r0 fp (dbAcc l), st32 r1 (i16 (4 * l)) r0]

theorem dotBaseF_eq : dotBaseF = .seq (.ops dbInit) (.seq (.loop (.seq (.all ((List.range 4).map dbWord))
    (.ops ((List.range 6).flatMap dbAccum ++ dbStep))) ⟨.ne, r4, .imm 0⟩) (.ops ((List.range 6).flatMap dbOutB))) := rfl

/-- The accumulators' slots: `F - 48 + 8 l`. -/
def accOff : Nat → UInt64
  | 0 => 0xffffffffffffffd0
  | 1 => 0xffffffffffffffd8
  | 2 => 0xffffffffffffffe0
  | 3 => 0xffffffffffffffe8
  | 4 => 0xfffffffffffffff0
  | _ => 0xfffffffffffffff8

theorem off_dbAcc (l : Nat) (hl : l < 6) : off (dbAcc l) = accOff l := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem accOff_far (l l' : Nat) (hl : l < 6) (hl' : l' < 6) (h : l ≠ l') :
    8 ≤ (accOff l - accOff l').toNat ∧ (accOff l - accOff l').toNat ≤ 18446744073709551608 := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : l' = 0 ∨ l' = 1 ∨ l' = 2 ∨ l' = 3 ∨ l' = 4 ∨ l' = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl h | decide

/-- A slot read after another or the same was written. -/
theorem get64_acc (B : Bytes) (F v : UInt64) (l l' : Nat) (hl : l < 6) (hl' : l' < 6) :
    get64 (put64 B (F + accOff l') v) (F + accOff l) = if l = l' then v else get64 B (F + accOff l) := by
  by_cases h : l = l'
  · subst h; rw [ite_eq_left rfl, get64_put64]
  · rw [ite_eq_right h, get64_put64_slot _ _ _ _ _ (accOff_far l l' hl hl' h)]

/-- A byte of a slot is in the stack. -/
theorem acc_stack {F : UInt64} (hF : 0x200000030 ≤ F.toNat ∧ F.toNat ≤ 0x300000000) (l : Nat) (hl : l < 6) {z : UInt64}
    (h : z - (F + accOff l) < 8) : InStack z := by
  have e : z = (F + accOff l) + (z - (F + accOff l)) := by grind
  have h' := UInt64.lt_iff_toNat_lt.mp h
  simp only [UInt64.reduceToNat] at h'
  have hc : (F + accOff l).toNat + 48 ≥ F.toNat ∧ (F + accOff l).toNat + 8 ≤ F.toNat := by
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [accOff] <;> rw [UInt64.toNat_add] <;> simp only [UInt64.reduceToNat] <;> omega
  unfold InStack
  rw [e, UInt64.toNat_add]
  omega

theorem put64_acc_out (B : Bytes) {F : UInt64} (hF : 0x200000030 ≤ F.toNat ∧ F.toNat ≤ 0x300000000) (l : Nat) (hl : l < 6) (v : UInt64)
    {z : UInt64} (hz : ¬ InStack z) : put64 B (F + accOff l) v z = B z :=
  put64_apart B fun h => hz (acc_stack hF l hl h)

theorem get64_acc_kept {B B' : Bytes} {F : UInt64} (hF : 0x200000030 ≤ F.toNat ∧ F.toNat ≤ 0x300000000) (l : Nat) (hl : l < 6)
    (hk : ∀ z, InStack z → B' z = B z) : get64 B' (F + accOff l) = get64 B (F + accOff l) :=
  get64_congr fun i hi => hk _ (acc_stack hF l hl (by rw [show F + accOff l + i - (F + accOff l) = i by grind]; exact hi))

theorem dbV_0 : dbV 0 = 5 := rfl
theorem dbV_1 : dbV 1 = 6 := rfl
theorem dbV_2 : dbV 2 = 7 := rfl
theorem dbV_3 : dbV 3 = 8 := rfl

theorem dbTerm_run (l i : Nat) (hi : i < 4) (u : St) :
    (run (dbTerm l i) u).reg 9 = u.reg 9 + get32 u.mem.byte (u.reg 3 + off (i16 (24 * i + 4 * l))) * u.reg (dbV i) ∧
    (run (dbTerm l i) u).mem = u.mem ∧ ∀ q : Reg, q ≠ 0 → q ≠ 9 → (run (dbTerm l i) u).reg q = u.reg q := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
  refine ⟨by simp only [dbTerm, dbV_0, dbV_1, dbV_2, dbV_3]; asm [mul_next, ld32],
    by simp only [dbTerm, dbV_0, dbV_1, dbV_2, dbV_3]; asm [mul_next, ld32],
    fun q h0 h9 => by simp only [dbTerm, dbV_0, dbV_1, dbV_2, dbV_3]; asm [mul_next, ld32, h0, h9]⟩

theorem off_i16 {n : Nat} (h : n < 2 ^ 15) : off (i16 n) = UInt64.ofNat n := by
  unfold off i16
  rw [Int16.toInt_ofNat_of_lt h, Int64.ofInt_eq_ofNat, Int64.toUInt64_ofNat']

theorem toNat_mulw {x y : UInt64} (h : x.toNat * y.toNat < 2 ^ 64) : (x * y).toNat = x.toNat * y.toNat := by
  rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h

theorem flat4 (l : Nat) : (List.range 4).flatMap (dbTerm l) = dbTerm l 0 ++ dbTerm l 1 ++ dbTerm l 2 ++ dbTerm l 3 := by
  show List.flatMap (dbTerm l) [0, 1, 2, 3] = _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- The value block `l` leaves in its slot: the slot and the four products of the table's words with the row's words. -/
def accVal (u : St) (l : Nat) : UInt64 :=
  ((((get64 u.mem.byte (u.reg 10 + accOff l) + get32 u.mem.byte (u.reg 3 + off (i16 (24 * 0 + 4 * l))) * u.reg (dbV 0)) +
    get32 u.mem.byte (u.reg 3 + off (i16 (24 * 1 + 4 * l))) * u.reg (dbV 1)) +
    get32 u.mem.byte (u.reg 3 + off (i16 (24 * 2 + 4 * l))) * u.reg (dbV 2)) +
    get32 u.mem.byte (u.reg 3 + off (i16 (24 * 3 + 4 * l))) * u.reg (dbV 3)) % 2013265921

theorem dbAccum_run (l : Nat) (hl : l < 6) (u : St) :
    (run (dbAccum l) u).mem.byte = put64 u.mem.byte (u.reg 10 + accOff l) (accVal u l) ∧
    ∀ q : Reg, q ≠ 0 → q ≠ 9 → (run (dbAccum l) u).reg q = u.reg q := by
  have e : run (dbAccum l) u = run [modp r9, st64 fp (dbAcc l) r9] (run (dbTerm l 3) (run (dbTerm l 2) (run (dbTerm l 1)
      (run (dbTerm l 0) (run [ld64 r9 fp (dbAcc l)] u))))) := by
    simp only [dbAccum, flat4, run_append]
  rw [e]
  generalize hu1 : run [ld64 r9 fp (dbAcc l)] u = u1
  have u1m : u1.mem = u.mem := by rw [← hu1]; rfl
  have u19 : u1.reg 9 = get64 u.mem.byte (u.reg 10 + accOff l) := by rw [← hu1, run_ld64, off_dbAcc l hl]; rfl
  have u1k : ∀ q : Reg, q ≠ 9 → u1.reg q = u.reg q := fun q hq => by rw [← hu1, run_ld64]; exact Regs.set_ne _ _ hq
  obtain ⟨a9, am, ak⟩ := dbTerm_run l 0 (by decide) u1
  generalize run (dbTerm l 0) u1 = u2 at a9 am ak
  obtain ⟨b9, bm, bk⟩ := dbTerm_run l 1 (by decide) u2
  generalize run (dbTerm l 1) u2 = u3 at b9 bm bk
  obtain ⟨c9, cm, ck⟩ := dbTerm_run l 2 (by decide) u3
  generalize run (dbTerm l 2) u3 = u4 at c9 cm ck
  obtain ⟨d9, dm, dk⟩ := dbTerm_run l 3 (by decide) u4
  generalize run (dbTerm l 3) u4 = u5 at d9 dm dk
  have k5 : ∀ q : Reg, q ≠ 0 → q ≠ 9 → u5.reg q = u.reg q := fun q h0 h9 =>
    (dk q h0 h9).trans ((ck q h0 h9).trans ((bk q h0 h9).trans ((ak q h0 h9).trans (u1k q h9))))
  have m5 : u5.mem = u.mem := dm.trans (cm.trans (bm.trans (am.trans u1m)))
  have r9v : u5.reg 9 % 2013265921 = accVal u l := by
    rw [d9, c9, b9, a9, u19]
    simp only [accVal, cm, bm, am, u1m, dk 3 (by decide) (by decide), ck 3 (by decide) (by decide), bk 3 (by decide) (by decide),
      ak 3 (by decide) (by decide), u1k 3 (by decide)]
    have e0 : u1.reg (dbV 0) = u.reg (dbV 0) := u1k _ (by decide)
    have e1 : u2.reg (dbV 1) = u.reg (dbV 1) := (ak _ (by decide) (by decide)).trans (u1k _ (by decide))
    have e2 : u3.reg (dbV 2) = u.reg (dbV 2) := (bk _ (by decide) (by decide)).trans ((ak _ (by decide) (by decide)).trans (u1k _ (by decide)))
    have e3 : u4.reg (dbV 3) = u.reg (dbV 3) := (ck _ (by decide) (by decide)).trans ((bk _ (by decide) (by decide)).trans
      ((ak _ (by decide) (by decide)).trans (u1k _ (by decide))))
    rw [e0, e1, e2, e3]
  constructor
  · rw [run_split, st_byte]
    show put64 (run [modp r9] u5).mem.byte ((run [modp r9] u5).reg 10 + off (dbAcc l)) ((run [modp r9] u5).reg 9) = _
    rw [show run [modp r9] u5 = u5.set 9 (u5.reg 9 % 2013265921) from modp_next 9 u5, St.set_mem, St.set_reg,
      Regs.set_self, Regs.set_ne _ _ (by decide), k5 10 (by decide) (by decide), m5, off_dbAcc l hl, r9v]
  · intro q h0 h9
    rw [run_split, st_reg, show run [modp r9] u5 = u5.set 9 (u5.reg 9 % 2013265921) from modp_next 9 u5, St.set_reg,
      Regs.set_ne _ _ h9, k5 q h0 h9]

theorem run_ld32 (d r : Reg) (o : Int16) (u : St) : run [ld32 d r o] u = u.set d (get32 u.mem.byte (u.reg r + off o)) := rfl
theorem run_st32 (d : Reg) (o : Int16) (r : Reg) (u : St) :
    run [st32 d o r] u = { u with mem := { u.mem with byte := put32 u.mem.byte (u.reg d + off o) (u.reg r) } } := rfl

theorem dbWord_inv {fs : List Code} {D n : Nat} (i : Nat) {s t : St} (h : Exec fs D (dbWord i) s n t)
    (hrej : ¬ s.mem.reads rejectAt 8) :
    t.reg (dbV i) = get32 s.mem.byte (s.reg 2 + off (i16 (4 * i))) ∧ (get32 s.mem.byte (s.reg 2 + off (i16 (4 * i)))).toNat < 2013265921 ∧
    t.mem = s.mem ∧ ∀ q : Reg, q ≠ dbV i → t.reg q = s.reg q := by
  obtain ⟨u, n1, n2, h1, h2, -⟩ := exec_seq h
  obtain ⟨-, rfl⟩ := exec_ops h1 (fun k e => by cases e)
  rw [run_ld32] at h2
  obtain ⟨hc, rfl⟩ := require_inv h2 hrej
  have hc' : get32 s.mem.byte (s.reg 2 + off (i16 (4 * i))) < 2013265921 := by
    simpa [Cond.holds, Src.val, evalJcc64, P_word] using hc
  exact ⟨by simp, UInt64.lt_iff_toNat_lt.mp hc', rfl, fun q hq => Regs.set_ne _ _ hq⟩

/-- Between the six blocks of a group: `k` slots made, the rest and everything outside the stack as they were. -/
structure AccMid (u0 : St) (k : Nat) (u : St) : Prop where
  regs : ∀ q : Reg, q ≠ 0 → q ≠ 9 → u.reg q = u0.reg q
  heap : ∀ z, ¬ InStack z → u.mem.byte z = u0.mem.byte z
  old : ∀ l, l < 6 → k ≤ l → get64 u.mem.byte (u0.reg 10 + accOff l) = get64 u0.mem.byte (u0.reg 10 + accOff l)
  made : ∀ l, l < k → get64 u.mem.byte (u0.reg 10 + accOff l) = accVal u0 l

theorem accMid_step (u0 : St) (hF : 0x200000030 ≤ (u0.reg 10).toNat ∧ (u0.reg 10).toNat ≤ 0x300000000)
    (hT : ∀ i, i < 4 → ∀ l, l < 6 → ∀ j : UInt64, j < 4 → ¬ InStack (u0.reg 3 + off (i16 (24 * i + 4 * l)) + j))
    (k : Nat) (hk : k < 6) (u : St) (M : AccMid u0 k u) : AccMid u0 (k + 1) (run (dbAccum k) u) := by
  obtain ⟨hm, hr⟩ := dbAccum_run k hk u
  have f10 : u.reg 10 = u0.reg 10 := M.regs 10 (by decide) (by decide)
  rw [f10] at hm
  have hv : accVal u k = accVal u0 k := by
    unfold accVal
    have t : ∀ i, i < 4 → get32 u.mem.byte (u.reg 3 + off (i16 (24 * i + 4 * k))) = get32 u0.mem.byte (u0.reg 3 + off (i16 (24 * i + 4 * k))) := by
      intro i hi
      rw [M.regs 3 (by decide) (by decide)]
      exact get32_congr fun j hj => M.heap _ (hT i hi k hk j hj)
    rw [f10, M.old k hk (Nat.le_refl _), t 0 (by decide), t 1 (by decide), t 2 (by decide), t 3 (by decide),
      M.regs (dbV 0) (by decide) (by decide), M.regs (dbV 1) (by decide) (by decide), M.regs (dbV 2) (by decide) (by decide),
      M.regs (dbV 3) (by decide) (by decide)]
  refine ⟨fun q h0 h9 => (hr q h0 h9).trans (M.regs q h0 h9), fun z hz => ?_, fun l hl hkl => ?_, fun l hl => ?_⟩
  · rw [hm, put64_acc_out _ hF k hk _ hz]; exact M.heap z hz
  · rw [hm, get64_acc _ _ _ l k hl hk, ite_eq_right (by omega)]; exact M.old l hl (by omega)
  · rw [hm, get64_acc _ _ _ l k (by omega) hk]
    by_cases e : l = k
    · rw [ite_eq_left e, hv, e]
    · rw [ite_eq_right e]; exact M.made l (by omega)

theorem flat6 {α : Type} (f : Nat → List α) : (List.range 6).flatMap f = f 0 ++ f 1 ++ f 2 ++ f 3 ++ f 4 ++ f 5 := by
  show List.flatMap f [0, 1, 2, 3, 4, 5] = _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- The six blocks of a group: every slot is made from what was there. -/
theorem accums_run (u0 : St) (hF : 0x200000030 ≤ (u0.reg 10).toNat ∧ (u0.reg 10).toNat ≤ 0x300000000)
    (hT : ∀ i, i < 4 → ∀ l, l < 6 → ∀ j : UInt64, j < 4 → ¬ InStack (u0.reg 3 + off (i16 (24 * i + 4 * l)) + j)) :
    AccMid u0 6 (run ((List.range 6).flatMap dbAccum) u0) := by
  rw [flat6]
  simp only [run_append]
  have st := accMid_step u0 hF hT
  exact st 5 (by decide) _ (st 4 (by decide) _ (st 3 (by decide) _ (st 2 (by decide) _ (st 1 (by decide) _
    (st 0 (by decide) _ ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun l hl => absurd hl (Nat.not_lt_zero _)⟩)))))

/-- The row's word `b` and the table's element `b`, word `l`. -/
def wOf (M : Bytes) (row b : Nat) : Nat := (get32 M (adr (row + 4 * b))).toNat
def tOf (M : Bytes) (tab b l : Nat) : Nat := wd M (adr (tab + 24 * b)) l

theorem sum5_toNat (X P0 P1 P2 P3 : UInt64) (hX : X.toNat < 2013265921) (h0 : P0.toNat < 2013265921 * 2013265921)
    (h1 : P1.toNat < 2013265921 * 2013265921) (h2 : P2.toNat < 2013265921 * 2013265921) (h3 : P3.toNat < 2013265921 * 2013265921) :
    ((((X + P0) + P1) + P2) + P3).toNat = X.toNat + P0.toNat + P1.toNat + P2.toNat + P3.toNat := by
  have e1 : (X + P0).toNat = X.toNat + P0.toNat := toNat_addw (by omega)
  have e2 : (X + P0 + P1).toNat = X.toNat + P0.toNat + P1.toNat := by rw [toNat_addw (by rw [e1]; omega), e1]
  have e3 : (X + P0 + P1 + P2).toNat = X.toNat + P0.toNat + P1.toNat + P2.toNat := by rw [toNat_addw (by rw [e2]; omega), e2]
  rw [toNat_addw (by rw [e3]; omega), e3]

theorem accVal_val (u : St) (l : Nat) (S : Nat) (hS : get64 u.mem.byte (u.reg 10 + accOff l) = adr (S % p))
    (t w : Nat → Nat) (ht : ∀ i, i < 4 → (get32 u.mem.byte (u.reg 3 + off (i16 (24 * i + 4 * l)))).toNat = t i ∧ t i < p)
    (hw : ∀ i, i < 4 → (u.reg (dbV i)).toNat = w i ∧ w i < p) :
    (accVal u l).toNat = (S + t 0 * w 0 + t 1 * w 1 + t 2 * w 2 + t 3 * w 3) % p := by
  have hp : p = 2013265921 := rfl
  have hSp : S % p < p := Nat.mod_lt _ (by decide)
  have pr : ∀ i, i < 4 → t i * w i < 2013265921 * 2013265921 := fun i hi =>
    Nat.mul_lt_mul'' (by have := (ht i hi).2; omega) (by have := (hw i hi).2; omega)
  have m : ∀ i, i < 4 → (get32 u.mem.byte (u.reg 3 + off (i16 (24 * i + 4 * l))) * u.reg (dbV i)).toNat = t i * w i := by
    intro i hi
    rw [toNat_mulw (by rw [(ht i hi).1, (hw i hi).1]; have := pr i hi; omega), (ht i hi).1, (hw i hi).1]
  have x0 : (get64 u.mem.byte (u.reg 10 + accOff l)).toNat = S % p := by rw [hS, adr_toNat (by omega)]
  unfold accVal
  rw [UInt64.toNat_mod, sum5_toNat _ _ _ _ _ (by rw [x0]; omega) (by rw [m 0 (by decide)]; exact pr 0 (by decide))
    (by rw [m 1 (by decide)]; exact pr 1 (by decide)) (by rw [m 2 (by decide)]; exact pr 2 (by decide))
    (by rw [m 3 (by decide)]; exact pr 3 (by decide)), x0, m 0 (by decide), m 1 (by decide), m 2 (by decide), m 3 (by decide)]
  show _ % 2013265921 = _
  rw [← hp, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.mod_add_mod, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]

theorem bsum_four (f : Nat → Nat) (g : Nat) : bsum f (4 * (g + 1)) = bsum f (4 * g) + f (4 * g) + f (4 * g + 1) + f (4 * g + 2) + f (4 * g + 3) := by
  rw [show 4 * (g + 1) = 4 * g + 3 + 1 by omega]
  rfl

/-- While `dotBaseF` takes the row four words at a time: `g` groups taken, each slot the sum so far modulo `p`. -/
structure DotInv (s : St) (row tab G : Nat) (g : Nat) (u : St) : Prop where
  r1 : u.reg 1 = s.reg 1
  r2 : u.reg 2 = adr (row + 16 * g)
  r3 : u.reg 3 = adr (tab + 96 * g)
  r4 : u.reg 4 = adr (G - g)
  fp : u.reg 10 = s.reg 10
  rd : u.mem.rd = s.mem.rd
  slot : ∀ l, l < 6 → get64 u.mem.byte (s.reg 10 + accOff l) =
    adr (bsum (fun b => wOf s.mem.byte row b * tOf s.mem.byte tab b l) (4 * g) % p)
  heap : ∀ z, ¬ InStack z → u.mem.byte z = s.mem.byte z
  small : ∀ b, b < 4 * g → wOf s.mem.byte row b < p

theorem words_all : Code.all ((List.range 4).map dbWord) = .seq (dbWord 0) (.seq (dbWord 1) (.seq (dbWord 2) (dbWord 3))) := rfl

theorem dbInit_eq : dbInit = movi r0 0 :: st64 fp (dbAcc 0) r0 :: st64 fp (dbAcc 1) r0 :: st64 fp (dbAcc 2) r0 :: st64 fp (dbAcc 3) r0 ::
    st64 fp (dbAcc 4) r0 :: [st64 fp (dbAcc 5) r0] := rfl

theorem heap_word_not_stack {R z c : UInt64} (hR : 0x300000000 ≤ R.toNat ∧ R.toNat + 24 ≤ 2 ^ 64) (hc : c.toNat ≤ 20)
    (h : z - (R + c) < 4) : ¬ InStack z := by
  intro hs
  unfold InStack at hs
  have e : z = (R + c) + (z - (R + c)) := by grind
  have h' := UInt64.lt_iff_toNat_lt.mp h
  simp only [UInt64.reduceToNat] at h'
  have : (R + c).toNat = R.toNat + c.toNat := by rw [UInt64.toNat_add]; omega
  rw [e, UInt64.toNat_add, this] at hs
  omega

theorem run_stores (u : St) (hF : 0x200000030 ≤ (u.reg 10).toNat ∧ (u.reg 10).toNat ≤ 0x300000000) :
    ∀ L : List Nat, (∀ l ∈ L, l < 6) →
      (run (L.map fun l => st64 fp (dbAcc l) r0) u).reg = u.reg ∧
      (∀ z, ¬ InStack z → (run (L.map fun l => st64 fp (dbAcc l) r0) u).mem.byte z = u.mem.byte z) ∧
      ∀ l, l < 6 → get64 (run (L.map fun l => st64 fp (dbAcc l) r0) u).mem.byte (u.reg 10 + accOff l) =
        if l ∈ L then u.reg 0 else get64 u.mem.byte (u.reg 10 + accOff l)
  | [], _ => ⟨rfl, fun _ _ => rfl, fun l _ => by simp [run_nil]⟩
  | l0 :: L, hL => by
    have hl0 : l0 < 6 := hL l0 (List.mem_cons_self ..)
    rw [List.map_cons, run_cons, st64_next]
    generalize hv : ({ u with mem := { u.mem with byte := put64 u.mem.byte (u.reg fp + off (dbAcc l0)) (u.reg r0) } } : St) = v
    have vr : v.reg = u.reg := by rw [← hv]
    have vm : v.mem.byte = put64 u.mem.byte (u.reg 10 + accOff l0) (u.reg 0) := by rw [← hv, ← off_dbAcc l0 hl0]
    have vF : 0x200000030 ≤ (v.reg 10).toNat ∧ (v.reg 10).toNat ≤ 0x300000000 := by rw [vr]; exact hF
    obtain ⟨a, b, c⟩ := run_stores v vF L (fun l hl => hL l (List.mem_cons_of_mem _ hl))
    refine ⟨a.trans vr, fun z hz => by rw [b z hz, vm, put64_acc_out _ hF l0 hl0 _ hz], fun l hl => ?_⟩
    have c' := c l hl
    rw [vr] at c'
    rw [c']
    by_cases hm : l ∈ L
    · rw [ite_eq_left hm, ite_eq_left (List.mem_cons_of_mem _ hm)]
    · rw [ite_eq_right hm, vm, get64_acc _ _ _ l l0 hl hl0]
      by_cases e : l = l0
      · rw [ite_eq_left e, ite_eq_left (by rw [e]; exact List.mem_cons_self ..)]
      · rw [ite_eq_right e, ite_eq_right (by intro h; rcases List.mem_cons.mp h with h | h; exact e h; exact hm h)]

theorem outB_run (l : Nat) (hl : l < 6) (w : St) :
    (run (dbOutB l) w).mem.byte = put32 w.mem.byte (w.reg 1 + cOf l) (get64 w.mem.byte (w.reg 10 + accOff l)) ∧
    ∀ q : Reg, q ≠ 0 → (run (dbOutB l) w).reg q = w.reg q := by
  rw [dbOutB, run_cons, run_cons, run_nil, show st32 r1 (i16 (4 * l)) r0 = .stx .b4 r1 r0 (i16 (4 * l)) from rfl, stx4_next, ld64_next]
  refine ⟨?_, fun q hq => ?_⟩
  · show put32 (w.set 0 _).mem.byte ((w.set 0 _).reg 1 + off (i16 (4 * l))) ((w.set 0 _).reg 0) = _
    rw [St.set_mem, St.set_reg, Regs.set_self, Regs.set_ne _ _ (by decide), off_four l hl, off_dbAcc l hl]
  · show (w.set 0 _).reg q = _
    rw [St.set_reg, Regs.set_ne _ _ hq]

/-- **`dotBaseF`**: for the `4 G` words `w_b` at `r2` of a row, each found below `p`, and the canonical elements `T_b` at `r3 + 24 b`,
`Σ_b w_b T_b`, canonical, at `r1`; nothing changes outside the result's 24 bytes and the stack. -/
theorem dotBaseF_spec {fs : List Code} {D' n : Nat} {s t : St} (h : Exec fs D' dotBaseF s n t) {row tab G : Nat}
    (h2 : s.reg 2 = adr row) (h3 : s.reg 3 = adr tab) (h4 : s.reg 4 = adr G) (hG : 1 ≤ G) (hG' : G < 2 ^ 31)
    (hF : 0x200000030 ≤ (s.reg 10).toNat ∧ (s.reg 10).toNat ≤ 0x300000000) (hrej : ¬ s.mem.reads rejectAt 8)
    (hrow : 0x300000000 ≤ row ∧ row + 16 * G ≤ 2 ^ 64) (htab : 0x300000000 ≤ tab ∧ tab + 96 * G ≤ 2 ^ 64)
    (hT : ∀ b, b < 4 * G → canonAt s.mem.byte (tab + 24 * b))
    (hR1 : 0x300000000 ≤ (s.reg 1).toNat ∧ (s.reg 1).toNat + 24 ≤ 2 ^ 64) :
    (∀ b, b < 4 * G → wOf s.mem.byte row b < prime) ∧ Canon t.mem.byte (s.reg 1) ∧
      eltAt t.mem.byte (s.reg 1) = sumTo (fun b => CommRingOps.mul (natToRing (wOf s.mem.byte row b)) (elt s.mem.byte (tab + 24 * b))) (4 * G) ∧
      ∀ z, ¬ InStack z → ¬ (z - s.reg 1 < 24) → t.mem.byte z = s.mem.byte z := by
  have hp : p = 2013265921 := rfl
  rw [dotBaseF_eq] at h
  obtain ⟨u1, _, _, x1, x2, -⟩ := exec_seq h
  obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
  obtain ⟨u2, _, _, x3, x4, -⟩ := exec_seq x2
  obtain ⟨-, rfl⟩ := exec_ops x4 (fun k e => by cases e)
  -- the slots at zero
  have m0 : run [movi r0 0] s = s.set 0 0 := by asm []
  have F0 : 0x200000030 ≤ ((s.set 0 0).reg 10).toNat ∧ ((s.set 0 0).reg 10).toNat ≤ 0x300000000 := hF
  obtain ⟨ir, ih, isl⟩ := run_stores (s.set 0 0) F0 (List.range 6) (fun l hl => List.mem_range.mp hl)
  have i0 : run dbInit s = run ((List.range 6).map fun l => st64 fp (dbAcc l) r0) (s.set 0 0) := by
    rw [dbInit, run_append, m0]
  have I0 : DotInv s row tab G 0 (run dbInit s) := by
    rw [i0]
    refine ⟨by rw [ir]; rfl, by rw [ir]; exact h2, by rw [ir]; exact h3, by rw [ir]; exact h4, by rw [ir]; rfl,
      by rw [show (run ((List.range 6).map fun l => st64 fp (dbAcc l) r0) (s.set 0 0)).mem.rd = (s.set 0 0).mem.rd from run_rd _ _]; rfl,
      fun l hl => ?_, fun z hz => ih z hz, fun b hb => absurd hb (by omega)⟩
    have := isl l hl
    rw [ite_eq_left (List.mem_range.mpr hl)] at this
    exact this
  -- the groups
  have heapB : ∀ a n : Nat, 0x300000000 ≤ a → a + n ≤ 2 ^ 64 → ∀ j : Nat, j < n → ¬ InStack (adr a + UInt64.ofNat j) :=
    fun a n ha hb j hj => within_stack (within_at (a := a) (n := n) hj hb) (.inl ha) hb
  have hDI : DotInv s row tab G G u2 := by
    refine every_loop (I := fun u => ∃ g, g < G ∧ DotInv s row tab G g u) (J := fun u => ∃ g, g < G ∧ DotInv s row tab G (g + 1) u)
      (Q := fun u => DotInv s row tab G G u) ?_ ?_ ?_ D' _ _ u2 x3 ⟨0, hG, I0⟩
    · intro D2 u n2 v xb ⟨g, hg, I⟩
      obtain ⟨w1, _, _, y1, y2, -⟩ := exec_seq xb
      obtain ⟨-, rfl⟩ := exec_ops y2 (fun k e => by cases e)
      rw [words_all] at y1
      have rj : ∀ x : St, x.mem.rd = s.mem.rd → ¬ x.mem.reads rejectAt 8 := fun x hx => by unfold Mem.reads; rw [hx]; exact hrej
      obtain ⟨wa, _, _, z0, z1, -⟩ := exec_seq y1
      obtain ⟨wb, _, _, z2, z3, -⟩ := exec_seq z1
      obtain ⟨wc, _, _, z4, z5, -⟩ := exec_seq z3
      obtain ⟨a0, b0, c0, d0⟩ := dbWord_inv 0 z0 (rj _ I.rd)
      obtain ⟨a1, b1, c1, d1⟩ := dbWord_inv 1 z2 (rj _ (by rw [c0]; exact I.rd))
      obtain ⟨a2, b2, c2, d2⟩ := dbWord_inv 2 z4 (rj _ (by rw [c1, c0]; exact I.rd))
      obtain ⟨a3, b3, c3, d3⟩ := dbWord_inv 3 z5 (rj _ (by rw [c2, c1, c0]; exact I.rd))
      have r2a : wa.reg 2 = u.reg 2 := d0 2 (by decide)
      have r2b : wb.reg 2 = u.reg 2 := (d1 2 (by decide)).trans r2a
      have r2c : wc.reg 2 = u.reg 2 := (d2 2 (by decide)).trans r2b
      have mb : wb.mem = u.mem := c1.trans c0
      have mc : wc.mem = u.mem := c2.trans mb
      rw [c0, r2a] at a1 b1
      rw [mb, r2b] at a2 b2
      rw [mc, r2c] at a3 b3
      have kk : ∀ q : Reg, q ≠ dbV 0 → q ≠ dbV 1 → q ≠ dbV 2 → q ≠ dbV 3 → w1.reg q = u.reg q :=
        fun q h0 h1 h2 h3 => (d3 q h3).trans ((d2 q h2).trans ((d1 q h1).trans (d0 q h0)))
      have mw : w1.mem = u.mem := c3.trans mc
      have rowW : ∀ i, i < 4 → get32 u.mem.byte (u.reg 2 + off (i16 (4 * i))) = get32 s.mem.byte (adr (row + 4 * (4 * g + i))) := by
        intro i hi
        rw [I.r2, off_i16 (by omega), adr_add, show row + 16 * g + 4 * i = row + 4 * (4 * g + i) by omega]
        exact get32_congr fun j hj => I.heap _ (by
          have := heapB (row + 4 * (4 * g + i)) 4 (by omega) (by omega) j.toNat (UInt64.lt_iff_toNat_lt.mp hj)
          rwa [UInt64.ofNat_toNat] at this)
      have wv : ∀ i, i < 4 → w1.reg (dbV i) = get32 s.mem.byte (adr (row + 4 * (4 * g + i))) ∧
          wOf s.mem.byte row (4 * g + i) < p := by
        intro i hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
        · rw [d3 _ (by decide), d2 _ (by decide), d1 _ (by decide), a0, rowW 0 (by decide)]
          exact ⟨rfl, by have := b0; rw [rowW 0 (by decide)] at this; exact this⟩
        · rw [d3 _ (by decide), d2 _ (by decide), a1, rowW 1 (by decide)]
          exact ⟨rfl, by have := b1; rw [rowW 1 (by decide)] at this; exact this⟩
        · rw [d3 _ (by decide), a2, rowW 2 (by decide)]
          exact ⟨rfl, by have := b2; rw [rowW 2 (by decide)] at this; exact this⟩
        · rw [a3, rowW 3 (by decide)]
          exact ⟨rfl, by have := b3; rw [rowW 3 (by decide)] at this; exact this⟩
      -- the six slots
      have w10 : w1.reg 10 = s.reg 10 := (kk 10 (by decide) (by decide) (by decide) (by decide)).trans I.fp
      have w3 : w1.reg 3 = adr (tab + 96 * g) := (kk 3 (by decide) (by decide) (by decide) (by decide)).trans I.r3
      have tabA : ∀ i, i < 4 → ∀ l, l < 6 → w1.reg 3 + off (i16 (24 * i + 4 * l)) = adr (tab + 24 * (4 * g + i)) + cOf l := by
        intro i hi l hl
        rw [w3, off_i16 (by omega), adr_add, show cOf l = UInt64.ofNat (4 * l) by
          rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl, adr_add]
        congr 1; omega
      have hTs : ∀ i, i < 4 → ∀ l, l < 6 → ∀ j : UInt64, j < 4 → ¬ InStack (w1.reg 3 + off (i16 (24 * i + 4 * l)) + j) := by
        intro i hi l hl j hj
        rw [tabA i hi l hl, show adr (tab + 24 * (4 * g + i)) + cOf l + j = adr (tab + 24 * (4 * g + i) + 4 * l) + UInt64.ofNat j.toNat by
          rw [UInt64.ofNat_toNat, show cOf l = UInt64.ofNat (4 * l) by
            rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl,
            adr_add]]
        exact heapB _ 4 (by omega) (by omega) _ (UInt64.lt_iff_toNat_lt.mp hj)
      have AM := accums_run w1 (by rw [w10]; exact hF) hTs
      rw [run_append]
      have Xrd : (run ((List.range 6).flatMap dbAccum) w1).mem.rd = w1.mem.rd := run_rd _ _
      generalize run ((List.range 6).flatMap dbAccum) w1 = X at AM Xrd ⊢
      have xs : ∀ q : Reg, q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 10 → X.reg q = u.reg q := by
        intro q hq
        rw [AM.regs q (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide)]
        exact kk q (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide)
      have sm : (run dbStep X).mem = X.mem := by simp only [dbStep]; asm []
      refine ⟨g, hg, ⟨?_, ?_, ?_, ?_, ?_, ?_, fun l hl => ?_, fun z hz => ?_, fun b hb => ?_⟩⟩
      · rw [show (run dbStep X).reg 1 = X.reg 1 by simp only [dbStep]; asm [], xs 1 (by decide), I.r1]
      · rw [show (run dbStep X).reg 2 = X.reg 2 + 16 by simp only [dbStep]; asm [], xs 2 (by decide), I.r2,
          show (16 : UInt64) = adr 16 from rfl, adr_add]; congr 1
      · rw [show (run dbStep X).reg 3 = X.reg 3 + 96 by simp only [dbStep]; asm [], xs 3 (by decide), I.r3,
          show (96 : UInt64) = adr 96 from rfl, adr_add]; congr 1
      · rw [show (run dbStep X).reg 4 = X.reg 4 + 0xffffffffffffffff by simp only [dbStep]; asm [], xs 4 (by decide), I.r4,
          adr_pred (by omega) (by omega)]; congr 1
      · rw [show (run dbStep X).reg 10 = X.reg 10 by simp only [dbStep]; asm [], xs 10 (by decide), I.fp]
      · rw [sm, Xrd, mw, I.rd]
      · rw [sm, ← w10, AM.made l hl]
        have ht : ∀ i, i < 4 → (get32 w1.mem.byte (w1.reg 3 + off (i16 (24 * i + 4 * l)))).toNat = tOf s.mem.byte tab (4 * g + i) l ∧
            tOf s.mem.byte tab (4 * g + i) l < p := by
          intro i hi
          rw [tabA i hi l hl, mw]
          refine ⟨?_, (hT (4 * g + i) (by omega)) l hl⟩
          show _ = (get32 s.mem.byte (adr (tab + 24 * (4 * g + i)) + cOf l)).toNat
          congr 1
          exact get32_congr fun j hj => I.heap _ (by
            rw [show adr (tab + 24 * (4 * g + i)) + cOf l + j = adr (tab + 24 * (4 * g + i) + 4 * l) + UInt64.ofNat j.toNat by
              rw [UInt64.ofNat_toNat, show cOf l = UInt64.ofNat (4 * l) by
                rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl,
                adr_add]]
            exact heapB _ 4 (by omega) (by omega) _ (UInt64.lt_iff_toNat_lt.mp hj))
        have hw : ∀ i, i < 4 → (w1.reg (dbV i)).toNat = wOf s.mem.byte row (4 * g + i) ∧ wOf s.mem.byte row (4 * g + i) < p :=
          fun i hi => ⟨by rw [(wv i hi).1]; rfl, (wv i hi).2⟩
        have hS : get64 w1.mem.byte (w1.reg 10 + accOff l) =
            adr (bsum (fun b => wOf s.mem.byte row b * tOf s.mem.byte tab b l) (4 * g) % p) := by rw [w10, mw]; exact I.slot l hl
        have := accVal_val w1 l _ hS (fun i => tOf s.mem.byte tab (4 * g + i) l) (fun i => wOf s.mem.byte row (4 * g + i)) ht hw
        rw [← UInt64.ofNat_toNat (x := accVal w1 l), this, bsum_four]
        congr 2
        simp only [Nat.add_zero, Nat.mul_comm (tOf _ _ _ _)]
      · rw [show (run dbStep X).mem.byte = X.mem.byte by rw [sm], AM.heap z hz, mw]; exact I.heap z hz
      · rcases Nat.lt_or_ge b (4 * g) with hb' | hb'
        · exact I.small b hb'
        · obtain ⟨i, hi, rfl⟩ : ∃ i, i < 4 ∧ b = 4 * g + i := ⟨b - 4 * g, by omega, by omega⟩
          exact (wv i hi).2
    · intro u ⟨g, hg, I⟩ c
      rw [holds_ne_zero, I.r4] at c
      refine ⟨g + 1, Nat.lt_of_not_le fun hle => ?_, I⟩
      rw [show G - (g + 1) = 0 by omega] at c; simp at c
    · intro u ⟨g, hg, I⟩ c
      rw [holds_ne_zero, I.r4] at c
      have : G - (g + 1) = 0 := (adr_eq0 (by omega)).mp (by simpa using c)
      rw [show g + 1 = G by omega] at I
      exact I
  -- the six words to the result
  rw [flat6] at *
  simp only [run_append]
  have hk : ∀ (w : St) (l : Nat), l < 6 → (∀ z, InStack z → w.mem.byte z = u2.mem.byte z) → w.reg 1 = s.reg 1 → w.reg 10 = s.reg 10 →
      (∀ z, InStack z → (run (dbOutB l) w).mem.byte z = u2.mem.byte z) ∧ (run (dbOutB l) w).reg 1 = s.reg 1 ∧
      (run (dbOutB l) w).reg 10 = s.reg 10 ∧
      (run (dbOutB l) w).mem.byte = put32 w.mem.byte (s.reg 1 + cOf l) (get64 u2.mem.byte (s.reg 10 + accOff l)) := by
    intro w l hl hw h1 h10
    obtain ⟨om, ok⟩ := outB_run l hl w
    rw [h1, h10, get64_acc_kept hF l hl hw] at om
    refine ⟨fun z hz => ?_, (ok 1 (by decide)).trans h1, (ok 10 (by decide)).trans h10, om⟩
    rw [om, put32_apart _ (fun h' => heap_word_not_stack hR1 (cOf_le l) h' hz)]
    exact hw z hz
  obtain ⟨k0, a0, b0, e0⟩ := hk u2 0 (by decide) (fun _ _ => rfl) hDI.r1 hDI.fp
  generalize run (dbOutB 0) u2 = q0 at k0 a0 b0 e0 ⊢
  obtain ⟨k1, a1, b1, e1⟩ := hk q0 1 (by decide) k0 a0 b0
  generalize run (dbOutB 1) q0 = q1 at k1 a1 b1 e1 ⊢
  obtain ⟨k2, a2, b2, e2⟩ := hk q1 2 (by decide) k1 a1 b1
  generalize run (dbOutB 2) q1 = q2 at k2 a2 b2 e2 ⊢
  obtain ⟨k3, a3, b3, e3⟩ := hk q2 3 (by decide) k2 a2 b2
  generalize run (dbOutB 3) q2 = q3 at k3 a3 b3 e3 ⊢
  obtain ⟨k4, a4, b4, e4⟩ := hk q3 4 (by decide) k3 a3 b3
  generalize run (dbOutB 4) q3 = q4 at k4 a4 b4 e4 ⊢
  obtain ⟨k5, a5, b5, e5⟩ := hk q4 5 (by decide) k4 a4 b4
  generalize run (dbOutB 5) q4 = q5 at k5 a5 b5 e5 ⊢
  have fin : q5.mem.byte = put6 u2.mem.byte (s.reg 1) (fun l => get64 u2.mem.byte (s.reg 10 + accOff l)) := by
    rw [e5, e4, e3, e2, e1, e0]; rfl
  have slotv : ∀ l, l < 6 → (get64 u2.mem.byte (s.reg 10 + accOff l)).toNat =
      bsum (fun b => wOf s.mem.byte row b * tOf s.mem.byte tab b l) (4 * G) % p := fun l hl => by
    have hm := Nat.mod_lt (bsum (fun b => wOf s.mem.byte row b * tOf s.mem.byte tab b l) (4 * G)) (show 0 < p by decide)
    rw [hp] at hm
    rw [hDI.slot l hl, adr_toNat (by rw [hp]; omega)]
  obtain ⟨cz, ez⟩ := put6_elt u2.mem.byte (s.reg 1) (fun l => get64 u2.mem.byte (s.reg 10 + accOff l))
    (fun l hl => by rw [slotv l hl]; exact Nat.mod_lt _ (by decide))
  refine ⟨hDI.small, by rw [fin]; exact cz, ?_, fun z hz1 hz2 => by rw [fin, put6_out _ _ _ z hz2]; exact hDI.heap z hz1⟩
  rw [fin, ez]
  rw [show ofWords (fun l => (get64 u2.mem.byte (s.reg 10 + accOff l)).toNat) =
      ofWords (fun l => bsum (fun b => wOf s.mem.byte row b * tOf s.mem.byte tab b l) (4 * G)) from
    ofWords_congr fun l hl => by rw [slotv l hl, Nat.mod_mod], ← sumTo_ofWords]
  exact sumTo_congr _ fun b _ => by
    show ofWords (fun l => wOf s.mem.byte row b * tOf s.mem.byte tab b l) =
      CommRingOps.mul (natToRing (wOf s.mem.byte row b)) (ofWords (wd s.mem.byte (adr (tab + 24 * b))))
    rw [scale_words]
    rfl

#assert_std_axioms dotBaseF_spec

end SolanaLift.LastProof
