-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabKernelSound

/-!
# Sums of a table over the bits of a word

`nibbles_wp`: `fNibbles` fills, for each four words of a 64-word table, the sums over every set of the four. `mle_wp`:
`fMleU64` then adds the table's entries at the set bits of a 64-bit word, a nibble at a time.
-/

namespace Dreggference.Evm.KeccakSlab.Run
open Jaune Dreggference.Evm Dreggference.Evm.EvmDsl Dreggference.Evm.KeccakSlab Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.KeccakSlab.Mul (rep rep_lt rep_add rep_one rep_zero)
open Dreggference.Evm.P3GateField (F)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
set_option autoImplicit false

section
variable {data : Bytes} {Γ : Nat → Option Spec} {rank : Nat}

/-! ## Sums over the bits of a word -/

/-- `∑_{k < n, bit k of x} t_k`. -/
def bitSum (t : Nat → F) (x : Nat) : Nat → F
  | 0 => zero
  | n + 1 => add (bitSum t x n) (if x.testBit n then t n else zero)

theorem bitSum_add (t : Nat → F) (x m : Nat) : ∀ n, bitSum t x (m + n) = add (bitSum t x m) (bitSum (fun k => t (m + k)) (x >>> m) n)
  | 0 => (LawfulCommRing.add_zero _).symm
  | n + 1 => by
    show add (bitSum t x (m + n)) _ = _
    rw [bitSum_add t x m n, LawfulCommRing.add_assoc]
    simp only [bitSum, Nat.testBit_shiftRight]
    rfl

theorem bitSum_mod (t : Nat → F) (x m : Nat) : ∀ n, n ≤ m → bitSum t (x % 2 ^ m) n = bitSum t x n
  | 0, _ => rfl
  | n + 1, h => by simp only [bitSum]; rw [bitSum_mod t x m n (by omega), Nat.testBit_mod_two_pow, show decide (n < m) = true from decide_eq_true (by omega), Bool.true_and]

/-- The nibble tables of `t`: entry `e` of table `n` is the sum of `t (4 n + k)` over the bits of `e`. -/
def Nibbles (μ : Mem) (t : Nat → F) : Prop := ∀ n, n < 16 → ∀ e, e < 16 → μ (768 + 16 * n + e) = rep (bitSum (fun k => t (4 * n + k)) e 4)

def nibblesSpec : Spec where
  pre μ := ∃ q, ∃ t : Nat → F, μ 154 = 32 * q ∧ 192 ≤ q ∧ q + 64 ≤ 768 ∧ Arr μ q 64 t
  post μ ν := ∀ q, ∀ t : Nat → F, μ 154 = 32 * q → Arr μ q 64 t → Nibbles ν t ∧ Same (fun i => i = 158 ∨ i = 159 ∨ (768 ≤ i ∧ i < 1024)) μ ν

/-- Entry `i + 1` from an earlier one. -/
theorem nibble_step (t : Nat → F) : ∀ i : Fin 15, bitSum t (i.val + 1) 4 = add (bitSum t (i.val + 1 - 2 ^ (i.val + 1).log2) 4) (t (i.val + 1).log2) := by
  have z := fun a : F => LawfulCommRing.add_zero a
  have o := fun a : F => LawfulCommRing.zero_add a
  intro ⟨i, hi⟩
  have r : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases r with r | r | r | r | r | r | r | r | r | r | r | r | r | r | r <;> subst r <;> simp [bitSum, z, o, Nat.testBit, Nat.log2_def]

theorem nibbles_wp {μ : Mem} (hμ : ∀ i, μ i < 2 ^ 256) (h : nibblesSpec.pre μ) : nibblesS.wp data Γ rank (nibblesSpec.post μ) μ := by
  obtain ⟨q, t, hq, q1, q2, arr⟩ := h
  let D : Nat → Prop := fun i => i = 158 ∨ i = 159 ∨ (768 ≤ i ∧ i < 1024)
  refine ⟨by decide, trivial, by decide, (by decide : (154 : Nat) < 2 ^ 64), ?_⟩
  refine wp_for 16 (fun n ν => (∀ i, ν i < 2 ^ 256) ∧ n ≤ 16 ∧ ν 158 = 32 * (768 + 16 * n) ∧ ν 159 = 32 * (q + 4 * n) ∧
    (∀ m, m < n → ∀ e, e < 16 → ν (768 + 16 * m + e) = rep (bitSum (fun k => t (4 * m + k)) e 4)) ∧ Same D μ ν) ?_ ?_ ?_ ?_
  · refine ⟨fun i => ?_, by decide, rfl, ?_, fun m hm => absurd hm (Nat.not_lt_zero _), fun i hi => ?_⟩
    · unfold put; split
      · exact hμ _
      · split
        · show mNib % 2 ^ 256 < 2 ^ 256; decide
        · exact hμ _
    · show put (put μ 158 _) 159 (put μ 158 _ 154) 159 = _
      rw [put_same, put_ne _ _ (by decide), hq, Nat.mul_zero, Nat.add_zero]
    · have hi' : ¬ (i = 158 ∨ i = 159 ∨ (768 ≤ i ∧ i < 1024)) := hi
      rw [put_ne _ _ (by simp only [R]; omega), put_ne _ _ (by simp only [R]; omega)]
  · intro n ν ⟨_, h1, h2, _⟩
    refine ⟨h1, ⟨(by decide : (158 : Nat) < 2 ^ 64), trivial⟩, ?_⟩
    show (if ν 158 < (mNib + 16 * 512) % 2 ^ 256 then 1 else 0) ≠ 0 ↔ _
    rw [h2, show (mNib + 16 * 512) % 2 ^ 256 = 32 * 1024 by decide]
    split <;> simp <;> omega
  · intro n ν hν hn ⟨_, h1, h2, h3, h4, h5⟩
    -- after `i` stores beyond the first, the first `i + 1` entries are in place
    let In : Nat → Mem → Prop := fun i ξ => (∀ j, ξ j < 2 ^ 256) ∧ i ≤ 15 ∧ (∀ e, e ≤ i → ξ (768 + 16 * n + e) = rep (bitSum (fun k => t (4 * n + k)) e 4)) ∧
      Same (fun j => 768 + 16 * n ≤ j ∧ j < 768 + 16 * n + 16) ν ξ
    have tv : ∀ ξ, Same (fun j => 768 + 16 * n ≤ j ∧ j < 768 + 16 * n + 16) ν ξ → ∀ k, k < 4 → ξ (q + 4 * n + k) = rep (t (4 * n + k)) := fun ξ hξ k hk => by
      rw [hξ _ (by omega), h5 _ (by simp only [D]; omega), Nat.add_assoc]; exact arr _ (by omega)
    have a30 : (X.r (R 30)).ev data ν = 32 * (768 + 16 * n) := h2
    have zeroth : bitSum (fun k => t (4 * n + k)) 0 4 = zero := by simp [bitSum, LawfulCommRing.add_zero]
    rw [show ([S.store (.r (R 30)) (.k 0)] ++ (List.range 15).map (fun i => let k := (i + 1).log2
      S.store (.add (.r (R 30)) (.k (32 * (i + 1)))) (.xor (.m (.add (.r (R 30)) (.k (32 * (i + 1 - 2 ^ k))))) (.m (.add (.r (R 31)) (.k (32 * k)))))) ++
        [S.set (R 30) (.add (.r (R 30)) (.k 512)), S.set (R 31) (.add (.r (R 31)) (.k 128))]) = _ from List.append_assoc _ _ _, wp_append]
    refine ⟨(by decide : (158 : Nat) < 2 ^ 64), trivial, by rw [a30]; omega, ?_⟩
    rw [a30, Nat.mul_div_cancel_left _ (by decide), wp_append, List.range_eq_range']
    refine (S.block _).wp_mono data Γ rank (fun ξ hξ => ?_) (wp_stages (data := data) (Γ := Γ) (rank := rank) In _ 15 0 _ ?_ ?_)
    · obtain ⟨b, _, g1, g2⟩ := hξ
      have g30 := (g2 158 (by omega)).trans h2
      have g31 := (g2 159 (by omega)).trans h3
      have v30 : (X.add (.r (R 30)) (.k 512)).ev data ξ = 32 * (768 + 16 * (n + 1)) := by show (ξ 158 + 512 % 2 ^ 256) % 2 ^ 256 = _; rw [g30]; omega
      refine ⟨by decide, ⟨(by decide : (158 : Nat) < 2 ^ 64), trivial⟩, by decide, ⟨(by decide : (159 : Nat) < 2 ^ 64), trivial⟩, ?_⟩
      rw [v30]
      have v31 : (X.add (.r (R 31)) (.k 128)).ev data (put ξ (R 30) (32 * (768 + 16 * (n + 1)))) = 32 * (q + 4 * (n + 1)) := by
        show (put ξ 158 _ 159 + 128 % 2 ^ 256) % 2 ^ 256 = _; rw [put_ne _ _ (by decide), g31]; omega
      rw [v31]
      have far : ∀ i, i ≠ 158 → i ≠ 159 → put (put ξ (R 30) (32 * (768 + 16 * (n + 1)))) (R 31) (32 * (q + 4 * (n + 1))) i = ξ i := fun i a c => by
        rw [put_ne _ _ (by simpa only [R] using c), put_ne _ _ (by simpa only [R] using a)]
      refine ⟨fun i => ?_, by omega, by rw [put_ne _ _ (by decide)]; exact put_same _ _ _, put_same _ _ _, fun m hm e he => ?_, fun i hi => ?_⟩
      · unfold put; split
        · omega
        · split
          · omega
          · exact b i
      · rw [far _ (by omega) (by omega)]
        by_cases hmn : m = n
        · subst hmn; exact g1 e (by omega)
        · rw [g2 _ (by omega)]; exact h4 m (by omega) e he
      · have hi' : ¬ (i = 158 ∨ i = 159 ∨ (768 ≤ i ∧ i < 1024)) := hi
        rw [far _ (by omega) (by omega), g2 _ (by omega)]; exact h5 i hi
    · intro i ξ _ hle hi
      show S.wp data Γ rank (.store _ _) _ ξ
      · obtain ⟨b, _, g1, g2⟩ := hi
        have g30 := (g2 158 (by omega)).trans h2
        have g31 := (g2 159 (by omega)).trans h3
        have lg : (i + 1).log2 < 4 := (Nat.log2_lt (by omega)).2 (by omega)
        have lp : 2 ^ (i + 1).log2 ≤ i + 1 := Nat.log2_self_le (by omega)
        have lpos := Nat.two_pow_pos (i + 1).log2
        have av : ∀ c, c < 16 → (X.add (.r (R 30)) (.k (32 * c))).ev data ξ = 32 * (768 + 16 * n + c) := fun c hc => by
          show (ξ 158 + 32 * c % 2 ^ 256) % 2 ^ 256 = _; rw [g30]; omega
        have bv : (X.add (.r (R 31)) (.k (32 * (i + 1).log2))).ev data ξ = 32 * (q + 4 * n + (i + 1).log2) := by
          show (ξ 159 + 32 * (i + 1).log2 % 2 ^ 256) % 2 ^ 256 = _; rw [g31]; omega
        have ob := av (i + 1) (by omega)
        have oa := av (i + 1 - 2 ^ (i + 1).log2) (by omega)
        refine ⟨⟨(by decide : (158 : Nat) < 2 ^ 64), trivial⟩, ⟨⟨⟨(by decide : (158 : Nat) < 2 ^ 64), trivial⟩, by rw [oa]; omega⟩, ⟨⟨(by decide : (159 : Nat) < 2 ^ 64), trivial⟩, by rw [bv]; omega⟩⟩, by rw [ob]; omega, ?_⟩
        rw [ob, Nat.mul_div_cancel_left _ (by decide)]
        have v : (X.xor (.m (.add (.r (R 30)) (.k (32 * (i + 1 - 2 ^ (i + 1).log2))))) (.m (.add (.r (R 31)) (.k (32 * (i + 1).log2))))).ev data ξ =
            rep (bitSum (fun k => t (4 * n + k)) (i + 1) 4) := by
          show ξ ((X.add _ _).ev data ξ / 32) ^^^ ξ ((X.add _ _).ev data ξ / 32) = _
          rw [oa, bv, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide), g1 _ (by omega), tv ξ g2 _ lg, ← rep_add]
          have := nibble_step (fun k => t (4 * n + k)) ⟨i, by omega⟩
          rw [this]
        rw [v]
        refine ⟨fun j => ?_, by omega, fun e he => ?_, fun j hj => ?_⟩
        · unfold put; split
          · exact Nat.lt_trans (rep_lt _) (by decide)
          · exact b j
        · by_cases q' : e = i + 1
          · subst q'; exact put_same _ _ _
          · rw [put_ne _ _ (by omega)]; exact g1 e (by omega)
        · rw [put_ne _ _ (by omega)]; exact g2 j hj
    · refine ⟨fun j => ?_, by decide, fun e he => ?_, fun j hj => ?_⟩
      · unfold put; split
        · show 0 % 2 ^ 256 < 2 ^ 256; decide
        · exact hν j
      · obtain rfl : e = 0 := by omega
        rw [Nat.add_zero, put_same, zeroth, rep_zero]; rfl
      · rw [put_ne _ _ (by omega)]
  · intro ν ⟨_, _, _, _, h4, h5⟩ q' t' g1 g2
    obtain rfl : q' = q := by omega
    refine ⟨fun n hn e he => ?_, h5⟩
    rw [h4 n hn e he]
    simp only [bitSum]
    have r : ∀ k, k < 4 → t (4 * n + k) = t' (4 * n + k) := fun k hk => Mul.rep_inj ((arr _ (by omega)).symm.trans (g2 _ (by omega)))
    rw [r 0 (by decide), r 1 (by decide), r 2 (by decide), r 3 (by decide)]
/-! ## The sum -/

def mleSpec : Spec where
  pre μ := μ 153 < 2 ^ 64
  post μ ν := ∀ t : Nat → F, Nibbles μ t → ν 155 = rep (bitSum t (μ 153) 64) ∧ Same (fun i => i = 155) μ ν

theorem nibble_mask (y : Nat) : y &&& 0x1e0 = 32 * (y / 32 % 16) := by
  have e : y &&& 0x1e0 = ((y >>> 5) &&& 15) <<< 5 := by
    apply Nat.eq_of_testBit_eq; intro i
    have c : ∀ i, (0x1e0 : Nat).testBit i = (decide (5 ≤ i) && (15 : Nat).testBit (i - 5)) := by
      intro i
      by_cases h : i < 9
      · have : ∀ j : Fin 9, (0x1e0 : Nat).testBit j.val = (decide (5 ≤ j.val) && (15 : Nat).testBit (j.val - 5)) := by decide
        exact this ⟨i, h⟩
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0x1e0 < 2 ^ 9 by decide) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 15 < 2 ^ 4 by decide) (Nat.pow_le_pow_right (by decide) (by omega))), Bool.and_false]
    rw [Nat.testBit_and, c, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases h : 5 ≤ i
    · simp [h, show 5 + (i - 5) = i by omega]
    · simp [h]
  rw [e, show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm]

/-- The table index of nibble `n`. -/
theorem nibbleX_ev {μ : Mem} {x n : Nat} (hx : μ 153 = x) (h : x < 2 ^ 64) (hn : n < 16) : (nibbleX n).ev data μ = 32 * (x / 2 ^ (4 * n) % 16) := by
  unfold nibbleX
  split
  · next q =>
    have r : n = 0 ∨ n = 1 := by omega
    show (μ 153 <<< ((5 - 4 * n) % 2 ^ 256)) % 2 ^ 256 &&& (0x1e0 % 2 ^ 256) = _
    rw [hx, show 0x1e0 % 2 ^ 256 = 0x1e0 by decide, nibble_mask, Nat.shiftLeft_eq]
    rcases r with rfl | rfl
    · rw [show (5 - 4 * 0) % 2 ^ 256 = 5 by decide]; omega
    · rw [show (5 - 4 * 1) % 2 ^ 256 = 1 by decide]; omega
  · next q =>
    show μ 153 >>> ((4 * n - 5) % 2 ^ 256) &&& (0x1e0 % 2 ^ 256) = _
    rw [hx, show 0x1e0 % 2 ^ 256 = 0x1e0 by decide, nibble_mask, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show 4 * n - 5 < 2 ^ 256 by omega), Nat.div_div_eq_div_mul,
      show (32 : Nat) = 2 ^ 5 from rfl, ← Nat.pow_add, show 4 * n - 5 + 5 = 4 * n by omega]

theorem mle_wp {μ : Mem} (h : mleSpec.pre μ) : mleS.wp data Γ rank (mleSpec.post μ) μ := by
  have hx : μ 153 < 2 ^ 64 := h
  have ea : ∀ n, n < 16 → (X.add (.k (mNib + 512 * n)) (nibbleX n)).ev data μ = 32 * (768 + 16 * n + μ 153 / 2 ^ (4 * n) % 16) := fun n hn => by
    show ((mNib + 512 * n) % 2 ^ 256 + (nibbleX n).ev data μ) % 2 ^ 256 = _
    rw [nibbleX_ev rfl hx hn, show mNib = 32 * 768 from rfl]
    generalize μ 153 / 2 ^ (4 * n) = y
    omega
  have ok : ∀ n, n < 16 → (X.m (.add (.k (mNib + 512 * n)) (nibbleX n))).ok data μ := fun n hn => by
    refine ⟨⟨trivial, ?_⟩, by rw [ea n hn]; omega⟩
    unfold nibbleX; split <;> exact ⟨⟨(by decide : (153 : Nat) < 2 ^ 64), trivial⟩, trivial⟩
  have oks : ∀ l : List Nat, (∀ n ∈ l, n < 16) → (X.xors (l.map fun n => .m (.add (.k (mNib + 512 * n)) (nibbleX n)))).ok data μ := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons a l ih =>
      intro hl
      cases l with
      | nil => exact ok a (hl a List.mem_cons_self)
      | cons b l => exact ⟨ok a (hl a List.mem_cons_self), ih fun n hn => hl n (List.mem_cons_of_mem _ hn)⟩
  refine ⟨by decide, oks _ fun n hn => List.mem_range.1 hn, fun t ht => ⟨?_, fun i hi => put_ne _ _ hi⟩⟩
  rw [put_same]
  have term : ∀ n, n < 16 → (X.m (.add (.k (mNib + 512 * n)) (nibbleX n))).ev data μ = rep (bitSum (fun k => t (4 * n + k)) (μ 153 >>> (4 * n)) 4) := fun n hn => by
    show μ ((X.add _ _).ev data μ / 32) = _
    rw [ea n hn, Nat.mul_div_cancel_left _ (by decide), ht n hn _ (Nat.mod_lt _ (by decide)), ← Nat.shiftRight_eq_div_pow]
    exact congrArg rep (bitSum_mod _ _ 4 4 (Nat.le_refl _))
  have sums : ∀ k n, n + k = 15 → (X.xors ((List.range' n (k + 1)).map fun n => .m (.add (.k (mNib + 512 * n)) (nibbleX n)))).ev data μ =
      rep (bitSum (fun j => t (4 * n + j)) (μ 153 >>> (4 * n)) (4 * (k + 1))) := by
    intro k
    induction k with
    | zero => intro n hn; exact term n (by omega)
    | succ k ih =>
      intro n hn
      show (X.m (.add (.k (mNib + 512 * n)) (nibbleX n))).ev data μ ^^^ (X.xors ((List.range' (n + 1) (k + 1)).map fun n => .m (.add (.k (mNib + 512 * n)) (nibbleX n)))).ev data μ = _
      rw [term n (by omega), ih (n + 1) (by omega), ← rep_add, show 4 * (k + 1 + 1) = 4 + 4 * (k + 1) by omega, bitSum_add _ _ 4]
      congr 2
      rw [← Nat.shiftRight_add]
      congr 1
      funext j; congr 1; omega
  have := sums 15 0 rfl
  simp only [Nat.mul_zero, Nat.zero_add, Nat.shiftRight_zero] at this
  rw [List.range_eq_range']; exact this
end

#assert_std_axioms nibbles_wp mle_wp

end Dreggference.Evm.KeccakSlab.Run
