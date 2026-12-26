import PanZk.Zkvm.KeyWeight
import PanZk.Zkvm.KeyWeightDegree
import Dsig.Tactics.StdAxioms

/-! # Algebraic Equivalence & Degree Preservation of the `O(log count)` `KeyWeight` Bit-Carry DP

Proves that the `O(log count)` finite-state bit-carry automaton DP (`monoEqAp`, `monoAp`) and
block-factored link evaluator (`stridedSide`, `linkWeightFast`) in `PanZk.Zkvm.KeyWeight` compute
the exact same elements of `E = BinExt320` as the unrolled sums (`Key.weight`, `Key.correction`),
and therefore inherit the exact line-degree envelope `KeyWeightDegree.KeyDegree`.
-/

namespace PanZk.Zkvm.KeyWeightFast

open PanZk.Zkvm.KeyWeight
open PanZk.Zkvm.LineFold (E)
open PanZk.Zkvm.KeyWeightDegree (Co Envelope KeyDegree key_degree)

set_option autoImplicit false

/-! ## Finite-sum algebra over `E` (`BinExt320`, characteristic two) -/

theorem sumMap_nil {α : Type} (f : α → E) : sumMap ([] : List α) f = 0 := rfl

theorem sumMap_cons {α : Type} (a : α) (xs : List α) (f : α → E) :
    sumMap (a :: xs) f = f a + sumMap xs f := rfl

theorem sumMap_congr {α : Type} (xs : List α) (f g : α → E) (h : ∀ a ∈ xs, f a = g a) :
    sumMap xs f = sumMap xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [sumMap, List.foldr_cons] at *
    rw [h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem sumMap_append {α : Type} (xs ys : List α) (f : α → E) :
    sumMap (xs ++ ys) f = sumMap xs f + sumMap ys f := by
  induction xs with
  | nil => simp [sumMap]; grind
  | cons a xs ih => rw [List.cons_append, sumMap_cons, sumMap_cons, ih]; grind

theorem sumMap_zero {α : Type} (xs : List α) : sumMap xs (fun _ => (0 : E)) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => rw [sumMap_cons, ih]; grind

theorem sumMap_add {α : Type} (xs : List α) (f g : α → E) :
    sumMap xs (fun a => f a + g a) = sumMap xs f + sumMap xs g := by
  induction xs with
  | nil => simp [sumMap]; grind
  | cons a xs ih => rw [sumMap_cons, sumMap_cons, sumMap_cons, ih]; grind

theorem sumMap_mul_left {α : Type} (c : E) (xs : List α) (f : α → E) :
    sumMap xs (fun a => c * f a) = c * sumMap xs f := by
  induction xs with
  | nil => simp [sumMap]; grind
  | cons a xs ih => rw [sumMap_cons, sumMap_cons, ih]; grind

theorem sumMap_mul_right {α : Type} (c : E) (xs : List α) (f : α → E) :
    sumMap xs (fun a => f a * c) = sumMap xs f * c := by
  induction xs with
  | nil => simp [sumMap]; grind
  | cons a xs ih => rw [sumMap_cons, sumMap_cons, ih]; grind

theorem sumMap_const_char2 (n : Nat) (c : E) :
    sumMap (List.range n) (fun _ => c) = if n % 2 == 1 then c else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, sumMap_append, ih]
    simp only [sumMap_cons, sumMap_nil]
    by_cases h : n % 2 = 1
    · have h0 : ((n + 1) % 2 == 1) = false := by
        rw [beq_eq_false_iff_ne]; omega
      have h1 : (n % 2 == 1) = true := beq_iff_eq.2 h
      rw [h1, h0]; simp only [↓reduceIte, Bool.false_eq_true]; grind
    · have h1 : ((n + 1) % 2 == 1) = true := by
        rw [beq_iff_eq]; omega
      have h0 : (n % 2 == 1) = false := beq_eq_false_iff_ne.2 h
      rw [h0, h1]; simp only [↓reduceIte, Bool.false_eq_true]; grind

theorem sumMap_range_add (m n : Nat) (f : Nat → E) :
    sumMap (List.range (m + n)) f =
      sumMap (List.range m) f + sumMap (List.range n) (fun i => f (m + i)) := by
  induction n with
  | zero => simp [sumMap]; grind
  | succ n ih =>
    rw [Nat.add_succ, List.range_succ, List.range_succ, sumMap_append, sumMap_append, ih]
    simp only [sumMap_cons, sumMap_nil]; grind

theorem sumMap_range_mul (m n : Nat) (f : Nat → E) :
    sumMap (List.range (m * n)) f =
      sumMap (List.range m) (fun i => sumMap (List.range n) (fun j => f (i * n + j))) := by
  induction m with
  | zero => simp [sumMap]
  | succ m ih =>
    rw [Nat.succ_mul, sumMap_range_add, ih, List.range_succ, sumMap_append]
    simp only [sumMap_cons, sumMap_nil]; grind

theorem sumMap_swap (m n : Nat) (f : Nat → Nat → E) :
    sumMap (List.range m) (fun i => sumMap (List.range n) (fun j => f i j)) =
      sumMap (List.range n) (fun j => sumMap (List.range m) (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [List.range_zero, sumMap_nil]
    exact (sumMap_zero (List.range n)).symm
  | succ m ih =>
    conv => lhs; rw [List.range_succ, sumMap_append, ih, sumMap_cons, sumMap_nil]
    have hstep : ∀ j, sumMap (List.range (m + 1)) (fun i => f i j) =
        sumMap (List.range m) (fun i => f i j) + f m j := fun j => by
      rw [List.range_succ, sumMap_append]; simp only [sumMap_cons, sumMap_nil]; grind
    conv => rhs; rw [sumMap_congr (List.range n) _ _ (fun j _ => hstep j), sumMap_add]
    grind

theorem sumMap_two_mul (m : Nat) (f : Nat → E) :
    sumMap (List.range (2 * m)) f =
      sumMap (List.range m) (fun t => f (2 * t) + f (2 * t + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, List.range_succ, List.range_succ, sumMap_append, sumMap_append, ih,
      List.range_succ, sumMap_append]
    simp only [sumMap_cons, sumMap_nil]; grind

theorem sumMap_five_mul (el : Nat) (f : Nat → E) :
    sumMap (List.range (5 * el)) f =
      sumMap (List.range el) (fun e => sumMap (List.range 5) (fun limb => f (5 * e + limb))) := by
  rw [Nat.mul_comm 5 el, sumMap_range_mul]
  apply sumMap_congr
  intro e _
  apply sumMap_congr
  intro limb _
  rw [Nat.mul_comm e 5]

theorem sumMap_ite_eq (n t0 : Nat) (ht0 : t0 < n) (v : E) :
    sumMap (List.range n) (fun t => if t0 == t then v else 0) = v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, sumMap_append]
    simp only [sumMap_cons, sumMap_nil]
    by_cases h : t0 = n
    · subst h
      have h0 : sumMap (List.range t0) (fun t => if t0 == t then v else 0) = 0 := by
        refine (sumMap_congr _ _ (fun _ => 0) fun t ht => ?_).trans (sumMap_zero _)
        have ht' := List.mem_range.1 ht
        have hne : (t0 == t) = false := beq_eq_false_iff_ne.2 (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [h0]; simp only [beq_self_eq_true, ↓reduceIte]; grind
    · have hlt : t0 < n := by omega
      have hne : (t0 == n) = false := beq_eq_false_iff_ne.2 h
      rw [ih hlt, hne]; simp only [Bool.false_eq_true, ↓reduceIte]; grind

/-! ## Binary shift factoring of `mono` and `eqIdx` -/

private theorem testBit_zero_eq (m : Nat) : m.testBit 0 = (m % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
  cases Nat.mod_two_eq_zero_or_one m <;> simp_all

private theorem testBit_succ_eq (m b : Nat) : m.testBit (b + 1) = (m / 2).testBit b := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.pow_succ', Nat.div_div_eq_div_mul]

theorem mono_zero_width (z : List E) (m : Nat) : mono z 0 m = 1 := rfl

theorem mono_step (z : List E) (w m : Nat) :
    mono z (w + 1) m = (if m % 2 == 1 then z.getD 0 0 else 1) * mono (z.drop 1) w (m / 2) := by
  unfold mono
  rw [List.range_succ_eq_map, prodMap, List.foldr_cons, testBit_zero_eq]
  congr 1
  have hfold : ∀ (xs : List Nat),
      prodMap (xs.map (· + 1)) (fun b => if m.testBit b then z.getD b 0 else (1 : E)) =
        prodMap xs (fun b => if (m / 2).testBit b then (z.drop 1).getD b 0 else 1) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      simp only [List.map_cons, prodMap, List.foldr_cons] at ih ⊢
      rw [ih, testBit_succ_eq]
      have hg : z.getD (b + 1) 0 = (z.drop 1).getD b 0 := by
        cases z <;> simp
      rw [hg]
  exact hfold (List.range w)

private theorem mod_pow2_succ_div2 (m k : Nat) : (m % 2 ^ (k + 1)) / 2 = (m / 2) % 2 ^ k := by
  rw [Nat.pow_succ', Nat.mod_mul_right_div_self]

theorem mono_split_pow2 : ∀ (k : Nat) (z : List E) (w off q : Nat),
    mono z w (off % 2 ^ k + 2 ^ k * q) =
      mono z (min w k) (off % 2 ^ k) * mono (z.drop k) (w - k) q
  | 0, z, w, off, q => by
    have h1 : off % 2 ^ 0 = 0 := Nat.mod_one off
    have h2 : min w 0 = 0 := Nat.min_zero w
    rw [h1, h2]
    simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.sub_zero, List.drop_zero, mono_zero_width]
    grind
  | k + 1, z, 0, off, q => by
    have h1 : min 0 (k + 1) = 0 := Nat.zero_min (k + 1)
    rw [h1]
    simp only [Nat.zero_sub, mono_zero_width]
    grind
  | k + 1, z, w + 1, off, q => by
    have hmin : min (w + 1) (k + 1) = min w k + 1 := Nat.succ_min_succ w k
    have hsub : (w + 1) - (k + 1) = w - k := Nat.succ_sub_succ w k
    have hdrop : z.drop (k + 1) = (z.drop 1).drop k := by
      rw [Nat.add_comm k 1, ← List.drop_drop]
    have hmod2 : (off % 2 ^ (k + 1) + 2 ^ (k + 1) * q) % 2 = (off % 2 ^ (k + 1)) % 2 := by
      rw [Nat.pow_succ', Nat.mul_assoc, Nat.add_mul_mod_self_left]
    have hdiv2 : (off % 2 ^ (k + 1) + 2 ^ (k + 1) * q) / 2 = (off % 2 ^ (k + 1)) / 2 + 2 ^ k * q := by
      rw [Nat.pow_succ', Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    have hr2 : (off % 2 ^ (k + 1)) / 2 = (off / 2) % 2 ^ k := mod_pow2_succ_div2 off k
    rw [hmin, hsub, hdrop, mono_step z w, mono_step z (min w k), hmod2, hdiv2, hr2,
      mono_split_pow2 k (z.drop 1) w (off / 2) q]
    grind

theorem eqIdx_nil (m : Nat) : eqIdx ([] : List E) m = 1 := rfl

theorem eqIdx_split_pow2 : ∀ (k : Nat) (rho : List E) (base q : Nat),
    eqIdx rho (base % 2 ^ k + 2 ^ k * q) =
      eqIdx (rho.take k) (base % 2 ^ k) * eqIdx (rho.drop k) q
  | 0, rho, base, q => by
    have h1 : base % 2 ^ 0 = 0 := Nat.mod_one base
    rw [h1]
    simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add, List.take_zero, List.drop_zero, eqIdx_nil]
    grind
  | k + 1, [], base, q => by
    simp only [List.take_nil, List.drop_nil, eqIdx_nil]
    grind
  | k + 1, r0 :: rs, base, q => by
    have hmod2 : (base % 2 ^ (k + 1) + 2 ^ (k + 1) * q) % 2 = (base % 2 ^ (k + 1)) % 2 := by
      rw [Nat.pow_succ', Nat.mul_assoc, Nat.add_mul_mod_self_left]
    have hdiv2 : (base % 2 ^ (k + 1) + 2 ^ (k + 1) * q) / 2 = (base % 2 ^ (k + 1)) / 2 + 2 ^ k * q := by
      rw [Nat.pow_succ', Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    have hr2 : (base % 2 ^ (k + 1)) / 2 = (base / 2) % 2 ^ k := mod_pow2_succ_div2 base k
    simp only [List.take_succ_cons, List.drop_succ_cons, eqIdx]
    rw [hmod2, hdiv2, hr2, eqIdx_split_pow2 k rs (base / 2) q]
    grind

/-! ## Soundness of `cbRun`, `cbBlock`, `dyadicRunNat`, `monoEqAp` and `monoAp` -/

private theorem cbStep_getD (dp : List E) (s1 : Nat) (hs1 : s1 ≤ 17) (ab : Bool) (zu e0 e1 : E)
    (t : Nat) (ht : t < s1 + 1) :
    (cbStep dp s1 ab zu e0 e1).getD t 0 =
      sumMap (List.range (s1 + 1)) fun c =>
        sumMap [false, true] fun tb =>
          let sum := ab.toNat + (if tb then s1 else 0) + c
          if sum / 2 == t then
            dp.getD c 0 * (if tb then e1 else e0) * (if sum % 2 == 1 then zu else 1)
          else 0 := by
  have ht18 : t < 18 := by omega
  have hle : ¬ s1 < t := by omega
  unfold cbStep
  simp [List.getD_eq_getElem?_getD, ht18, hle]

/-- The factor of the first coordinate at bit `b`; `1` where there is none. -/
def headBit (rho : List E) (b : Bool) : E :=
  match rho with
  | [] => 1
  | r0 :: _ => eqBit r0 b

theorem cbRun_zero (s1 w a : Nat) (z rho dp : List E) :
    cbRun s1 0 w a z rho dp = sumMap (List.range (s1 + 1)) fun c => dp.getD c 0 * mono z w (a + c) := rfl

theorem cbRun_succ (s1 sh w a : Nat) (z rho dp : List E) :
    cbRun s1 (sh + 1) w a z rho dp =
      cbRun s1 sh (w - 1) (a / 2) (z.drop 1) (rho.drop 1)
        (cbStep dp s1 (a % 2 == 1) (if 0 < w then z.getD 0 0 else 1) (headBit rho false) (headBit rho true)) := by
  cases rho <;> rfl

theorem cbRun_eq (s1 : Nat) (hs1 : s1 ≤ 17) :
    ∀ (sh w a : Nat) (z rho dp : List E),
      cbRun s1 sh w a z rho dp =
        sumMap (List.range (s1 + 1)) fun c =>
          dp.getD c 0 *
            sumMap (List.range (2 ^ sh)) fun t =>
              mono z w (a + c + t * s1) * eqIdx (rho.take sh) t
  | 0, w, a, z, rho, dp => by
    simp only [cbRun, Nat.pow_zero, List.take_zero]
    apply sumMap_congr
    intro c _
    have hr1 : List.range 1 = [0] := rfl
    rw [hr1, sumMap_cons, sumMap_nil, eqIdx_nil]
    simp only [Nat.zero_mul, Nat.add_zero]
    grind
  | sh + 1, w, a, z, rho, dp => by
    rw [cbRun_succ]
    generalize hzu : (if 0 < w then z.getD 0 0 else (1 : E)) = zu
    generalize he0 : headBit rho false = e0
    generalize he1 : headBit rho true = e1
    rw [cbRun_eq s1 hs1 sh (w - 1) (a / 2) (z.drop 1) (rho.drop 1)
      (cbStep dp s1 (a % 2 == 1) zu e0 e1)]
    have hsub : ∀ t ∈ List.range (s1 + 1),
        (cbStep dp s1 (a % 2 == 1) zu e0 e1).getD t 0 *
          (sumMap (List.range (2 ^ sh)) fun t' =>
            mono (z.drop 1) (w - 1) (a / 2 + t + t' * s1) * eqIdx ((rho.drop 1).take sh) t') =
        sumMap (List.range (s1 + 1)) fun c =>
          sumMap [false, true] fun tb =>
            let sum := (a % 2 == 1).toNat + (if tb then s1 else 0) + c
            if sum / 2 == t then
              dp.getD c 0 * (if tb then e1 else e0) * (if sum % 2 == 1 then zu else 1) *
                sumMap (List.range (2 ^ sh)) fun t' =>
                  mono (z.drop 1) (w - 1) (a / 2 + t + t' * s1) * eqIdx ((rho.drop 1).take sh) t'
            else 0 := by
      intro t ht
      rw [cbStep_getD dp s1 hs1 (a % 2 == 1) zu e0 e1 t (List.mem_range.1 ht), ← sumMap_mul_right]
      apply sumMap_congr
      intro c _
      rw [← sumMap_mul_right]
      apply sumMap_congr
      intro tb _
      dsimp only
      split <;> grind
    rw [sumMap_congr _ _ _ hsub, sumMap_swap (s1 + 1) (s1 + 1)]
    apply sumMap_congr
    intro c hc
    have hc' := List.mem_range.1 hc
    have hpair : ∀ (g : Nat → Bool → E),
        sumMap (List.range (s1 + 1)) (fun t => sumMap [false, true] (fun tb => g t tb)) =
          (sumMap (List.range (s1 + 1)) fun t => g t false) +
            (sumMap (List.range (s1 + 1)) fun t => g t true) := by
      intro g
      rw [← sumMap_add]
      apply sumMap_congr
      intro t _
      simp only [sumMap_cons, sumMap_nil]; grind
    rw [hpair]
    have hab : (a % 2 == 1).toNat = a % 2 := by
      cases Nat.mod_two_eq_zero_or_one a with
      | inl h0 => simp [h0]
      | inr h1 => simp [h1]
    have hbranch : ∀ (tb : Bool),
        (sumMap (List.range (s1 + 1)) fun t =>
          let sum := (a % 2 == 1).toNat + (if tb then s1 else 0) + c
          if sum / 2 == t then
            dp.getD c 0 * (if tb then e1 else e0) * (if sum % 2 == 1 then zu else 1) *
              sumMap (List.range (2 ^ sh)) fun t' =>
                mono (z.drop 1) (w - 1) (a / 2 + t + t' * s1) * eqIdx ((rho.drop 1).take sh) t'
          else 0) =
        dp.getD c 0 * sumMap (List.range (2 ^ sh)) fun t' =>
          mono z w (a + c + (2 * t' + tb.toNat) * s1) * eqIdx (rho.take (sh + 1)) (2 * t' + tb.toNat) := by
      intro tb
      let sum := (a % 2 == 1).toNat + (if tb then s1 else 0) + c
      have hsum_lt : sum / 2 < s1 + 1 := by
        dsimp only [sum]
        rw [hab]
        cases tb <;> simp <;> omega
      have hcongr_t : ∀ t ∈ List.range (s1 + 1),
          (if sum / 2 == t then
            dp.getD c 0 * (if tb then e1 else e0) * (if sum % 2 == 1 then zu else 1) *
              sumMap (List.range (2 ^ sh)) fun t' =>
                mono (z.drop 1) (w - 1) (a / 2 + t + t' * s1) * eqIdx ((rho.drop 1).take sh) t'
           else 0) =
          (if sum / 2 == t then
            dp.getD c 0 * (if tb then e1 else e0) * (if sum % 2 == 1 then zu else 1) *
              sumMap (List.range (2 ^ sh)) fun t' =>
                mono (z.drop 1) (w - 1) (a / 2 + sum / 2 + t' * s1) * eqIdx ((rho.drop 1).take sh) t'
           else 0) := by
        intro t _
        by_cases heq : sum / 2 = t
        · subst heq; rfl
        · have hne : (sum / 2 == t) = false := beq_eq_false_iff_ne.2 heq
          simp [hne]
      rw [sumMap_congr _ _ _ hcongr_t, sumMap_ite_eq (s1 + 1) (sum / 2) hsum_lt]
      rw [show dp.getD c 0 * (if tb then e1 else e0) * (if sum % 2 == 1 then zu else 1) *
            (sumMap (List.range (2 ^ sh)) fun t' =>
              mono (z.drop 1) (w - 1) (a / 2 + sum / 2 + t' * s1) * eqIdx ((rho.drop 1).take sh) t') =
          dp.getD c 0 * (sumMap (List.range (2 ^ sh)) fun t' =>
            ((if sum % 2 == 1 then zu else 1) * mono (z.drop 1) (w - 1) (a / 2 + sum / 2 + t' * s1)) *
              ((if tb then e1 else e0) * eqIdx ((rho.drop 1).take sh) t')) by
        rw [← sumMap_mul_left, ← sumMap_mul_left]
        apply sumMap_congr
        intro t' _
        grind]
      congr 1
      apply sumMap_congr
      intro t' _
      have hnum : a + c + (2 * t' + tb.toNat) * s1 = sum % 2 + 2 * (a / 2 + sum / 2 + t' * s1) := by
        have hlin : (2 * t' + tb.toNat) * s1 = 2 * (t' * s1) + (if tb then s1 else 0) := by
          rw [Nat.add_mul, Nat.mul_assoc]
          cases tb <;> simp
        have hsd : sum = a % 2 + (if tb then s1 else 0) + c := by
          dsimp only [sum]
          rw [hab]
        rw [hlin]
        generalize (if tb then s1 else 0) = q at hsd ⊢
        omega
      congr 1
      · cases w with
        | zero =>
          subst hzu
          simp only [Nat.lt_irrefl, ↓reduceIte, ite_self, Nat.zero_sub, mono_zero_width]
          grind
        | succ w' =>
          subst hzu
          simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
          rw [mono_step z w' (a + c + (2 * t' + tb.toNat) * s1)]
          have hm2 : (a + c + (2 * t' + tb.toNat) * s1) % 2 = sum % 2 := by omega
          have hd2 : (a + c + (2 * t' + tb.toNat) * s1) / 2 = a / 2 + sum / 2 + t' * s1 := by omega
          rw [hm2, hd2]
      · cases rho with
        | nil =>
          subst he0 he1
          simp only [headBit, ite_self, List.drop_nil, List.take_nil, eqIdx_nil]
          grind
        | cons r0 rs =>
          subst he0 he1
          simp only [headBit, List.drop_succ_cons, List.take_succ_cons, eqIdx]
          have htb_mod : ((2 * t' + tb.toNat) % 2 == 1) = tb := by
            cases tb <;> simp [Nat.add_mod]
          have htb_div : (2 * t' + tb.toNat) / 2 = t' := by
            cases tb <;> simp <;> omega
          rw [htb_mod, htb_div]
          cases tb <;> simp
    rw [hbranch false, hbranch true]
    have hpow : 2 ^ (sh + 1) = 2 * 2 ^ sh := Nat.pow_succ'
    rw [hpow, sumMap_two_mul (2 ^ sh), sumMap_add]
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
    grind

theorem cbBlock_eq (z : List E) (w s1 : Nat) (hs1 : s1 ≤ 17) (rho : List E) (a b sh : Nat)
    (hdvd : b % 2 ^ sh = 0) :
    cbBlock z w s1 rho a b sh =
      sumMap (List.range (2 ^ sh)) fun t => mono z w (a + t * s1) * eqIdx rho (b + t) := by
  unfold cbBlock
  dsimp only
  rw [cbRun_eq s1 hs1 sh w a z rho]
  let init : List E := (List.range 18).map fun c => if c == 0 then (1 : E) else 0
  have hinit : ∀ c ∈ List.range (s1 + 1),
      init.getD c 0 * (sumMap (List.range (2 ^ sh)) fun t => mono z w (a + c + t * s1) * eqIdx (rho.take sh) t) =
        if 0 == c then sumMap (List.range (2 ^ sh)) fun t => mono z w (a + t * s1) * eqIdx (rho.take sh) t
        else 0 := by
    intro c hc
    have hc18 : c < 18 := by have := List.mem_range.1 hc; omega
    have hg : init.getD c 0 = if c == 0 then (1 : E) else 0 := by
      simp [init, List.getD_eq_getElem?_getD, hc18]
    rw [hg]
    by_cases h0 : c = 0
    · subst h0; simp; grind
    · have hne1 : (c == 0) = false := beq_eq_false_iff_ne.2 h0
      have hne2 : (0 == c) = false := beq_eq_false_iff_ne.2 (Ne.symm h0)
      rw [hne1, hne2]; simp; grind
  rw [sumMap_congr _ _ _ hinit, sumMap_ite_eq (s1 + 1) 0 (by omega), ← sumMap_mul_left]
  apply sumMap_congr
  intro t ht
  have ht' : t < 2 ^ sh := List.mem_range.1 ht
  have hb_eq : b + t = t % 2 ^ sh + 2 ^ sh * (b / 2 ^ sh) := by
    rw [Nat.mod_eq_of_lt ht']
    have := Nat.div_add_mod b (2 ^ sh)
    omega
  rw [hb_eq, eqIdx_split_pow2 sh rho t (b / 2 ^ sh), Nat.mod_eq_of_lt ht']
  grind

theorem dyadicRunNat_eq (z : List E) (w s1 : Nat) (hs1 : s1 ≤ 17) (rho : List E) :
    ∀ (a b count : Nat) (acc : E),
      dyadicRunNat z w s1 rho a b count acc =
        acc + sumMap (List.range count) fun i => mono z w (a + i * s1) * eqIdx rho (b + i) := by
  intro a b count acc
  induction a, b, count, acc using dyadicRunNat.induct z w s1 rho with
  | case1 a b count acc h sh step ih =>
    rw [dyadicRunNat, dite_eq_left_of_eq_true (eq_true h), ih]
    dsimp only [sh, step]
    have hle : 2 ^ validShiftNat b count ≤ count := validShiftNat_le h
    have hdvd : b % 2 ^ validShiftNat b count = 0 := validShiftNat_dvd b count
    rw [cbBlock_eq z w s1 hs1 rho a b (validShiftNat b count) hdvd]
    have hcnt : count = 2 ^ validShiftNat b count + (count - 2 ^ validShiftNat b count) := by omega
    conv => rhs; rw [hcnt, sumMap_range_add]
    have hshift : (sumMap (List.range (count - 2 ^ validShiftNat b count)) fun i =>
        mono z w (a + 2 ^ validShiftNat b count * s1 + i * s1) *
          eqIdx rho (b + 2 ^ validShiftNat b count + i)) =
      (sumMap (List.range (count - 2 ^ validShiftNat b count)) fun i =>
        mono z w (a + (2 ^ validShiftNat b count + i) * s1) *
          eqIdx rho (b + (2 ^ validShiftNat b count + i))) := by
      apply sumMap_congr
      intro i _
      rw [Nat.add_mul, ← Nat.add_assoc, ← Nat.add_assoc]
    rw [hshift]
    grind
  | case2 a b count acc h =>
    rw [dyadicRunNat, dite_eq_right_of_eq_false (eq_false h)]
    have hc0 : count = 0 := by omega
    subst hc0
    simp [sumMap]; grind

theorem monoEqApCore_eq_sum (z : List E) (w : Nat) (rho : List E) (off s1 base s2 count : Nat) :
    monoEqApCore z w rho off s1 base s2 count =
      sumMap (List.range count) fun i => mono z w (off + i * s1) * eqIdx rho (base + i * s2) := by
  unfold monoEqApCore
  let k1 := if ctzNat s1 < 64 && (s1 % 2 ^ ctzNat s1 == 0) then ctzNat s1 else 0
  let s1' := s1 / 2 ^ k1
  let k2 := if ctzNat s2 < 64 && (s2 % 2 ^ ctzNat s2 == 0) then ctzNat s2 else 0
  let s2' := s2 / 2 ^ k2
  have hk1_dvd : s1 % 2 ^ k1 = 0 := by
    dsimp only [k1]
    split
    · rename_i hif
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hif
      exact hif.2
    · exact Nat.mod_one s1
  have hk2_dvd : s2 % 2 ^ k2 = 0 := by
    dsimp only [k2]
    split
    · rename_i hif
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hif
      exact hif.2
    · exact Nat.mod_one s2
  change (if (0 < s1' && s1' ≤ 17 && s2' == 1) = true then
      mono z (min w k1) (off % 2 ^ k1) * eqIdx (rho.take k2) (base % 2 ^ k2) *
        dyadicRunNat (z.drop k1) (w - k1) s1' (rho.drop k2) (off / 2 ^ k1) (base / 2 ^ k2) count 0
    else sumMap (List.range count) fun i => mono z w (off + i * s1) * eqIdx rho (base + i * s2)) = _
  by_cases hfast : (0 < s1' && s1' ≤ 17 && s2' == 1) = true
  · rw [ite_eq_left hfast]
    have hfast' := hfast
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfast'
    obtain ⟨⟨_, hs1_le⟩, hs2_one⟩ := hfast'
    rw [dyadicRunNat_eq (z.drop k1) (w - k1) s1' hs1_le (rho.drop k2) (off / 2 ^ k1) (base / 2 ^ k2) count 0]
    have hs1_eq : s1 = 2 ^ k1 * s1' := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk1_dvd)).symm
    have hs2_eq : s2 = 2 ^ k2 := by
      have h := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk2_dvd)
      have h1 : s2 / 2 ^ k2 = 1 := hs2_one
      rw [h1, Nat.mul_one] at h
      exact h.symm
    rw [show (0 : E) + sumMap (List.range count) (fun i =>
          mono (z.drop k1) (w - k1) (off / 2 ^ k1 + i * s1') * eqIdx (rho.drop k2) (base / 2 ^ k2 + i)) =
        sumMap (List.range count) (fun i =>
          mono (z.drop k1) (w - k1) (off / 2 ^ k1 + i * s1') * eqIdx (rho.drop k2) (base / 2 ^ k2 + i)) by grind,
      ← sumMap_mul_left]
    apply sumMap_congr
    intro i _
    have hoff_i : off + i * s1 = off % 2 ^ k1 + 2 ^ k1 * (off / 2 ^ k1 + i * s1') := by
      have hd := Nat.div_add_mod off (2 ^ k1)
      have he : i * s1 = 2 ^ k1 * (i * s1') := by
        conv => lhs; rw [hs1_eq]
        exact Nat.mul_left_comm ..
      rw [he, Nat.mul_add]
      omega
    have hbase_i : base + i * s2 = base % 2 ^ k2 + 2 ^ k2 * (base / 2 ^ k2 + i) := by
      have hd := Nat.div_add_mod base (2 ^ k2)
      have he : i * s2 = 2 ^ k2 * i := by
        conv => lhs; rw [hs2_eq]
        exact Nat.mul_comm ..
      rw [he, Nat.mul_add]
      omega
    rw [hoff_i, hbase_i, mono_split_pow2 k1 z w off (off / 2 ^ k1 + i * s1'),
      eqIdx_split_pow2 k2 rho base (base / 2 ^ k2 + i)]
    grind
  · rw [ite_eq_right hfast]

/-- **`O(log count)` `monoEqAp` equals the exact unrolled sum.** -/
theorem monoEqAp_eq_sum (z : List E) (w : Nat) (rho : List E) (off s1 base s2 count : Nat) :
    monoEqAp z w rho off s1 base s2 count =
      sumMap (List.range count) fun i => mono z w (off + i * s1) * eqIdx rho (base + i * s2) := by
  unfold monoEqAp
  by_cases hc0 : count = 0
  · subst hc0; simp [sumMap]
  have hc0b : (count == 0) = false := beq_eq_false_iff_ne.2 hc0
  rw [hc0b]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hc1 : count = 1
  · subst hc1
    have hr1 : List.range 1 = [0] := rfl
    simp only [beq_self_eq_true, ↓reduceIte, hr1, sumMap_cons, sumMap_nil, Nat.zero_mul, Nat.add_zero]
    grind
  have hc1b : (count == 1) = false := beq_eq_false_iff_ne.2 hc1
  rw [hc1b]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hs12 : s1 = 0 ∧ s2 = 0
  · obtain ⟨rfl, rfl⟩ := hs12
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
    exact (sumMap_const_char2 count (mono z w off * eqIdx rho base)).symm
  have hs12b : (s1 == 0 && s2 == 0) = false := by
    by_cases h1 : s1 = 0
    · have h2 : s2 ≠ 0 := fun h2 => hs12 ⟨h1, h2⟩
      simp [h1, beq_eq_false_iff_ne.2 h2]
    · simp [beq_eq_false_iff_ne.2 h1]
  rw [hs12b]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hs1 : s1 = 0
  · subst hs1
    simp only [beq_self_eq_true, ↓reduceIte, monoEqApCore_eq_sum, ← sumMap_mul_left]
    apply sumMap_congr
    intro i _
    simp only [mono_zero_width, Nat.mul_zero, Nat.add_zero]; grind
  have hs1b : (s1 == 0) = false := beq_eq_false_iff_ne.2 hs1
  rw [hs1b]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hs2 : s2 = 0
  · subst hs2
    simp only [beq_self_eq_true, ↓reduceIte, monoEqApCore_eq_sum, ← sumMap_mul_left]
    apply sumMap_congr
    intro i _
    simp only [eqIdx_nil, Nat.mul_zero, Nat.add_zero]; grind
  have hs2b : (s2 == 0) = false := beq_eq_false_iff_ne.2 hs2
  rw [hs2b]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact monoEqApCore_eq_sum z w rho off s1 base s2 count

/-- **`O(log count)` `monoAp` equals the exact unrolled sum.** -/
theorem monoAp_eq_sum (z : List E) (w off s1 count : Nat) :
    monoAp z w off s1 count = sumMap (List.range count) fun i => mono z w (off + i * s1) := by
  unfold monoAp
  rw [monoEqAp_eq_sum]
  apply sumMap_congr
  intro i _
  simp only [eqIdx_nil]; grind

/-! ## Soundness of `stridedSide` & `linkWeightFast` -/

theorem stridedSide_eq_sum (tauP tauL rhoHi : List E) (base stride count : Nat) (offs : List Nat) :
    stridedSide tauP tauL rhoHi base stride count offs =
      sumMap offs.zipIdx fun (w, pi) => eqIdx tauP pi * strided tauL rhoHi (base + w) stride count := by
  unfold stridedSide
  by_cases hc0 : count = 0
  · subst hc0
    simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
    rw [← sumMap_zero offs.zipIdx]
    apply sumMap_congr
    intro ⟨w, pi⟩ _
    simp only [strided, ↓reduceIte]; grind
  have hc0b : (count == 0) = false := beq_eq_false_iff_ne.2 hc0
  cases hoffs : offs with
  | nil => simp [sumMap]
  | cons w0 ws =>
    simp only [hc0b, List.isEmpty_cons, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hblk
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_eq_true, beq_iff_eq] at hblk
      obtain ⟨_, hw0, hws⟩ := hblk
      rw [← sumMap_mul_right]
      apply sumMap_congr
      intro ⟨w, pi⟩ hmem
      have hw_mem : w ∈ w0 :: ws := List.fst_mem_of_mem_zipIdx hmem
      have hdiv : (base + w) / 2 ^ stride = base / 2 ^ stride := by
        rcases List.mem_cons.1 hw_mem with rfl | hrest
        · exact hw0
        · exact hws w hrest
      unfold strided
      simp only [hc0, ↓reduceIte, hdiv]
      grind
    · rfl

private theorem zipIdx_map_gen {α β : Type} (f : α → β) :
    ∀ (xs : List α) (k : Nat),
      (xs.map f).zipIdx k = (xs.zipIdx k).map (fun p => (f p.1, p.2))
  | [], _ => rfl
  | _ :: xs, k => by simp only [List.map_cons, List.zipIdx_cons, zipIdx_map_gen f xs (k + 1)]

private theorem sumMap_map_gen {α β : Type} (xs : List α) (f : α → β) (g : β → E) :
    sumMap (xs.map f) g = sumMap xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, sumMap_cons, ih]

private theorem sumMap_zipIdx_map {α β : Type} (xs : List α) (f : α → β) (g : β × Nat → E) :
    sumMap (xs.map f).zipIdx g = sumMap xs.zipIdx (fun p => g (f p.1, p.2)) := by
  change sumMap ((xs.map f).zipIdx 0) _ = sumMap (xs.zipIdx 0) _
  rw [zipIdx_map_gen f xs 0, sumMap_map_gen]

theorem linkWeightFast_eq (k : Key) (tauR tauL tauP : List E) (betaT : E) (rhoHi : List E) :
    linkWeightFast k tauR tauL tauP betaT rhoHi = linkWeight k tauR tauL tauP betaT rhoHi := by
  unfold linkWeightFast linkWeight
  dsimp only
  congr 1
  · apply sumMap_congr
    intro ⟨r, ri⟩ _
    dsimp only
    split
    · rfl
    · congr 1
      split
      · rfl
      · rw [stridedSide_eq_sum, stridedSide_eq_sum, sumMap_zipIdx_map, sumMap_zipIdx_map, ← sumMap_add]
        apply sumMap_congr
        intro ⟨⟨sw, dw⟩, pi⟩ _
        dsimp only; grind
  · apply sumMap_congr
    intro ⟨t, ti⟩ _
    dsimp only
    split
    · rfl
    · congr 1
      rw [stridedSide_eq_sum, stridedSide_eq_sum, stridedSide_eq_sum,
        sumMap_zipIdx_map, sumMap_zipIdx_map, sumMap_zipIdx_map, ← sumMap_add, ← sumMap_add]
      apply sumMap_congr
      intro ⟨⟨aw, bw, cw⟩, pi⟩ _
      dsimp only; grind

/-! ## Soundness of `trTargetFast`, `trWeightFast`, `sqWeightFast`, `Key.weightFast` & `Key.correctionFast` -/

theorem trTargetFast_eq (c : Consts E) (t : Transcript) (ladder : List E) (eta : E) :
    trTargetFast c t ladder eta = trTarget c t ladder eta := by
  unfold trTargetFast trTarget
  dsimp only
  congr 2
  · congr 2
    rw [monoAp_eq_sum]
    apply sumMap_congr
    intro p _
    rw [Nat.zero_add, Nat.mul_comm]
  · congr 1
    refine funext fun r => ?_
    by_cases hk : r.kWords = 16
    · simp only [hk, ↓reduceIte, monoAp_eq_sum, ← sumMap_mul_left]
      apply sumMap_congr
      intro i _
      rw [Nat.add_mul, Nat.mul_assoc]
    · simp only [hk, ↓reduceIte, monoAp_eq_sum]
      apply sumMap_congr
      intro i _
      have : r.pStart * 16 + r.kWords + i * (r.pStride * 16) =
          (r.pStart + i * r.pStride) * 16 + r.kWords := by
        rw [Nat.add_mul, Nat.mul_assoc]; omega
      rw [this]

private theorem all_bne_eq_not_contains (xs : List Nat) (x : Nat) :
    xs.all (· != x) = !xs.contains x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.all_cons, ih, List.contains_cons, Bool.not_or, BEq.comm (a := x) (b := a)]
    rfl

private theorem contains_append_singleton (pre : List Nat) (r p : Nat) :
    (pre ++ [r]).contains p = (pre.contains p || (p == r)) := by
  induction pre with
  | nil => rw [List.nil_append, List.contains_cons, List.contains_nil, Bool.or_false, Bool.false_or]
  | cons a pre ih => rw [List.cons_append, List.contains_cons, ih, List.contains_cons, Bool.or_assoc]

private theorem zipIdx_prefix_loop (tc : Nat) (F : Nat → E) :
    ∀ (rem pre : List Nat),
      sumMap (rem.zipIdx pre.length) (fun (p, j) =>
        if 0 < p ∧ p < tc ∧ ((pre ++ rem).take j).all (· != p) then F p else 0) =
      sumMap (List.range (tc - 1)) (fun q =>
        if !pre.contains (q + 1) && rem.contains (q + 1) then F (q + 1) else 0)
  | [], pre => by
    simp only [List.zipIdx_nil, sumMap_nil, List.contains_nil, Bool.and_false]
    exact (sumMap_zero _).symm
  | r :: rs, pre => by
    simp only [List.zipIdx_cons, sumMap_cons]
    have htake : (pre ++ (r :: rs)).take pre.length = pre := List.take_left
    have happ : pre ++ (r :: rs) = (pre ++ [r]) ++ rs := by simp
    have hlen : pre.length + 1 = (pre ++ [r]).length := by simp
    rw [htake]
    have htail : sumMap (rs.zipIdx (pre.length + 1)) (fun (p, j) =>
        if 0 < p ∧ p < tc ∧ ((pre ++ r :: rs).take j).all (· != p) then F p else 0) =
      sumMap (rs.zipIdx (pre ++ [r]).length) (fun (p, j) =>
        if 0 < p ∧ p < tc ∧ (((pre ++ [r]) ++ rs).take j).all (· != p) then F p else 0) := by
      rw [← happ, ← hlen]
    rw [htail, zipIdx_prefix_loop tc F rs (pre ++ [r])]
    have hhead : (if 0 < r ∧ r < tc ∧ (pre.all (· != r)) = true then F r else 0) =
        sumMap (List.range (tc - 1)) (fun q =>
          if !pre.contains (q + 1) && (q + 1 == r) then F (q + 1) else 0) := by
      have hall_eq : pre.all (· != r) = !pre.contains r := all_bne_eq_not_contains pre r
      by_cases hr : 0 < r ∧ r < tc ∧ pre.all (· != r) = true
      · rw [ite_eq_left hr]
        have hnotc : (!pre.contains r) = true := hall_eq ▸ hr.2.2
        have hlt : r - 1 < tc - 1 := by omega
        have hcongr : ∀ q ∈ List.range (tc - 1),
            (if (!pre.contains (q + 1) && (q + 1 == r)) = true then F (q + 1) else 0) =
              (if r - 1 == q then F r else 0) := by
          intro q _
          by_cases hq : r - 1 = q
          · have hqr : q + 1 = r := by omega
            have hb1 : (r - 1 == q) = true := beq_iff_eq.2 hq
            have hb2 : (q + 1 == r) = true := beq_iff_eq.2 hqr
            rw [hb1, hb2, hqr, hnotc]; rfl
          · have hqr : q + 1 ≠ r := by omega
            have hb1 : (r - 1 == q) = false := beq_eq_false_iff_ne.2 hq
            have hb2 : (q + 1 == r) = false := beq_eq_false_iff_ne.2 hqr
            rw [hb1, hb2, Bool.and_false]
            simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sumMap_congr _ _ _ hcongr, sumMap_ite_eq (tc - 1) (r - 1) hlt (F r)]
      · rw [ite_eq_right hr]
        refine ((sumMap_congr _ _ (fun _ => 0) fun q hq => ?_).trans (sumMap_zero _)).symm
        have hq' := List.mem_range.1 hq
        by_cases hqr : q + 1 = r
        · have h1 : 0 < r := by omega
          have h2 : r < tc := by omega
          have h3 : (!pre.contains r) = false := by
            rw [← hall_eq]
            cases hb : pre.all (· != r)
            · rfl
            · exact False.elim (hr ⟨h1, h2, hb⟩)
          simp only [hqr, h3, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · simp only [beq_eq_false_iff_ne.2 hqr, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [hhead, ← sumMap_add]
    apply sumMap_congr
    intro q _
    rw [contains_append_singleton, List.contains_cons]
    cases pre.contains (q + 1) <;> cases (q + 1 == r) <;> cases rs.contains (q + 1) <;>
      simp only [Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true,
        Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte] <;> grind

private theorem restarts_dedup_sum (xs : List Nat) (tc : Nat) (F : Nat → E) :
    sumMap xs.zipIdx (fun (p, j) =>
      if 0 < p ∧ p < tc ∧ (xs.take j).all (· != p) then F p else 0) =
    sumMap (List.range (tc - 1)) (fun q => if xs.contains (q + 1) then F (q + 1) else 0) := by
  have h := zipIdx_prefix_loop tc F xs []
  simpa using h

theorem trWeightFast_eq (c : Consts E) (L : Layout) (t : Transcript) (ladder : List E) (eta : E) (rho : List E) :
    trWeightFast c L t ladder eta rho = trWeight c L t ladder eta rho := by
  unfold trWeightFast trWeight
  dsimp only
  congr 1
  refine congr (congrArg _ (congr (congrArg _ ?chain) ?spans)) ?table
  case chain =>
    by_cases htc0 : t.tCalls = 0
    · rw [ite_eq_left htc0, ite_eq_left htc0]
    rw [ite_eq_right htc0, ite_eq_right htc0]
    refine congrArg _ ?_
    let w := t.liftWidth
    let k := L.seg t.keccakSeg
    let half := 2 ^ (k.vars - 12)
    let first := k.offset / 2 ^ 11
    let lane := rho.drop 11
    have hsplit : (sumMap (List.range t.tCalls) fun p =>
        mono ladder w (16 * p) *
          (eqIdx lane (first + p) + if t.fresh p then 0 else eqIdx lane (first + half + p - 1))) =
      (sumMap (List.range t.tCalls) fun p => mono ladder w (16 * p) * eqIdx lane (first + p)) +
        (sumMap (List.range t.tCalls) fun p =>
          if t.fresh p then 0 else mono ladder w (16 * p) * eqIdx lane (first + half + p - 1)) := by
      rw [← sumMap_add]
      apply sumMap_congr
      intro p _
      split <;> grind
    change (monoEqAp ladder w lane 0 16 first 1 t.tCalls +
        if t.tCalls ≤ 1 then 0 else
          monoEqAp ladder w lane 16 16 (first + half) 1 (t.tCalls - 1) +
            sumMap t.restarts.zipIdx fun (p, j) =>
              if 0 < p ∧ p < t.tCalls ∧ (t.restarts.take j).all (· != p) then
                mono ladder w (16 * p) * eqIdx lane (first + half + p - 1)
              else 0) =
      sumMap (List.range t.tCalls) fun p =>
        mono ladder w (16 * p) *
          (eqIdx lane (first + p) + if t.fresh p then 0 else eqIdx lane (first + half + p - 1))
    rw [hsplit]
    congr 1
    · rw [monoEqAp_eq_sum]
      apply sumMap_congr
      intro p _
      rw [Nat.zero_add, Nat.mul_comm, Nat.mul_one]
    · by_cases htc1 : t.tCalls ≤ 1
      · have h1 : t.tCalls = 1 := by omega
        simp only [h1]
        have hr1 : List.range 1 = [0] := rfl
        have hf0 : t.fresh 0 = true := by simp [Transcript.fresh]
        rw [hr1, sumMap_cons, sumMap_nil, hf0]; simp only [↓reduceIte]; grind
      · simp only [htc1, ↓reduceIte]
        rw [monoEqAp_eq_sum, restarts_dedup_sum t.restarts t.tCalls
          (fun p => mono ladder w (16 * p) * eqIdx lane (first + half + p - 1)), ← sumMap_add]
        have hdecomp : t.tCalls = 1 + (t.tCalls - 1) := by omega
        conv => rhs; rw [hdecomp, sumMap_range_add]
        have hr1 : List.range 1 = [0] := rfl
        have hf0 : t.fresh 0 = true := by simp [Transcript.fresh]
        rw [hr1, sumMap_cons, sumMap_nil, hf0]
        simp only [↓reduceIte]
        rw [show ((0 : E) + 0) + sumMap (List.range (t.tCalls - 1)) (fun i =>
              if t.fresh (1 + i) = true then 0
              else mono ladder w (16 * (1 + i)) * eqIdx lane (first + half + (1 + i) - 1)) =
            sumMap (List.range (t.tCalls - 1)) (fun q =>
              if t.fresh (q + 1) = true then 0
              else mono ladder w (16 * (q + 1)) * eqIdx lane (first + half + (q + 1) - 1)) by
          have : (0 : E) + 0 = 0 := by grind
          rw [this]
          have h0add : ∀ x : E, 0 + x = x := fun x => by grind
          rw [h0add]
          apply sumMap_congr
          intro q _
          rw [Nat.add_comm 1 q]]
        apply sumMap_congr
        intro q _
        have hfr : t.fresh (q + 1) = t.restarts.contains (q + 1) := by
          simp [Transcript.fresh]
        have h16 : 16 + q * 16 = 16 * (q + 1) := by omega
        have hln : first + half + q * 1 = first + half + (q + 1) - 1 := by
          rw [Nat.mul_one]; exact (Nat.add_sub_cancel (n := first + half + q) (m := 1)).symm
        rw [hfr, h16, hln]
        cases t.restarts.contains (q + 1) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind
  case spans =>
    refine sumMap_congr _ _ _ fun s _ => ?_
    let w := t.liftWidth
    let rhoHi := rho.drop 6
    let w0 := L.wordStart s.seg + s.base
    cases hslots : s.slots with
    | false =>
      have hw : s.words = s.elems := by simp [WitnessSpan.words, hslots]
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, hw]
      split
      · rename_i hcontig
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcontig
        obtain ⟨⟨_, hsst⟩, hst⟩ := hcontig
        rw [monoEqAp_eq_sum, sumMap_range_mul]
        apply sumMap_congr
        intro i _
        apply sumMap_congr
        intro j _
        rw [hsst, hst]
        simp only [Nat.mul_one, ← Nat.add_assoc]
      · split
        · have hrew : (sumMap (List.range s.elems) fun k =>
              monoEqAp ladder w rhoHi (s.offset + k) s.streamStride (w0 + k) s.stride s.count) =
            (sumMap (List.range s.elems) fun k =>
              sumMap (List.range s.count) fun i =>
                mono ladder w (s.offset + k + i * s.streamStride) * eqIdx rhoHi (w0 + k + i * s.stride)) :=
            sumMap_congr _ _ _ fun _ _ => monoEqAp_eq_sum ..
          rw [hrew, sumMap_swap s.elems s.count]
          apply sumMap_congr
          intro i _
          apply sumMap_congr
          intro j _
          have e1 : s.offset + j + i * s.streamStride = s.offset + i * s.streamStride + j := by omega
          have e2 : w0 + j + i * s.stride = w0 + i * s.stride + j := by omega
          rw [e1, e2]
        · apply sumMap_congr
          intro i _
          rw [monoEqAp_eq_sum]
          apply sumMap_congr
          intro j _
          simp only [Nat.mul_one]
    | true =>
      have hw : s.words = 5 * s.elems := by simp [WitnessSpan.words, hslots]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hw]
      have hrhs : (sumMap (List.range s.count) fun i =>
          sumMap (List.range (5 * s.elems)) fun j =>
            mono ladder w (s.offset + i * s.streamStride + j) *
              eqIdx rhoHi (w0 + i * s.stride + j / 5 * 8 + j % 5)) =
        (sumMap (List.range s.count) fun i =>
          sumMap (List.range s.elems) fun e =>
            sumMap (List.range 5) fun limb =>
              mono ladder w (s.offset + i * s.streamStride + (5 * e + limb)) *
                eqIdx rhoHi (w0 + i * s.stride + 8 * e + limb)) := by
        apply sumMap_congr
        intro i _
        rw [sumMap_five_mul s.elems]
        apply sumMap_congr
        intro e _
        apply sumMap_congr
        intro limb hlimb
        have hl5 := List.mem_range.1 hlimb
        have hdiv : (5 * e + limb) / 5 * 8 + (5 * e + limb) % 5 = 8 * e + limb := by omega
        have haddr : w0 + i * s.stride + (5 * e + limb) / 5 * 8 + (5 * e + limb) % 5 =
            w0 + i * s.stride + 8 * e + limb := by omega
        rw [haddr]
      rw [hrhs]
      split
      · rename_i hcontig
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcontig
        obtain ⟨⟨_, hsst⟩, hst⟩ := hcontig
        have hrew : (sumMap (List.range 5) fun limb =>
            monoEqAp ladder w rhoHi (s.offset + limb) 5 (w0 + limb) 8 (s.count * s.elems)) =
          (sumMap (List.range 5) fun limb =>
            sumMap (List.range (s.count * s.elems)) fun idx =>
              mono ladder w (s.offset + limb + idx * 5) * eqIdx rhoHi (w0 + limb + idx * 8)) :=
          sumMap_congr _ _ _ fun _ _ => monoEqAp_eq_sum ..
        rw [hrew, sumMap_swap 5 (s.count * s.elems), sumMap_range_mul s.count s.elems]
        apply sumMap_congr
        intro i _
        apply sumMap_congr
        intro e _
        apply sumMap_congr
        intro limb _
        rw [hsst, hst]
        have e1 : s.offset + limb + (i * s.elems + e) * 5 =
            s.offset + i * (5 * s.elems) + (5 * e + limb) := by
          rw [Nat.add_mul, Nat.mul_left_comm i 5]; omega
        have e2 : w0 + limb + (i * s.elems + e) * 8 =
            w0 + i * (8 * s.elems) + 8 * e + limb := by
          rw [Nat.add_mul, Nat.mul_left_comm i 8]; omega
        rw [e1, e2]
      · split
        · have hrew : (sumMap (List.range s.elems) fun e =>
              sumMap (List.range 5) fun limb =>
                monoEqAp ladder w rhoHi (s.offset + 5 * e + limb) s.streamStride (w0 + 8 * e + limb) s.stride s.count) =
            (sumMap (List.range s.elems) fun e =>
              sumMap (List.range s.count) fun i =>
                sumMap (List.range 5) fun limb =>
                  mono ladder w (s.offset + 5 * e + limb + i * s.streamStride) *
                    eqIdx rhoHi (w0 + 8 * e + limb + i * s.stride)) := by
            apply sumMap_congr
            intro e _
            rw [sumMap_congr _ _ _ (fun _ _ => monoEqAp_eq_sum ..), sumMap_swap 5 s.count]
          rw [hrew, sumMap_swap s.elems s.count]
          apply sumMap_congr
          intro i _
          apply sumMap_congr
          intro e _
          apply sumMap_congr
          intro limb _
          have e1 : s.offset + 5 * e + limb + i * s.streamStride =
              s.offset + i * s.streamStride + (5 * e + limb) := by omega
          have e2 : w0 + 8 * e + limb + i * s.stride =
              w0 + i * s.stride + 8 * e + limb := by omega
          rw [e1, e2]
        · apply sumMap_congr
          intro i _
          rw [sumMap_congr _ _ _ (fun _ _ => monoEqAp_eq_sum ..), sumMap_swap 5 s.elems]
          apply sumMap_congr
          intro e _
          apply sumMap_congr
          intro limb _
          have e1 : s.offset + i * s.streamStride + limb + e * 5 =
              s.offset + i * s.streamStride + (5 * e + limb) := by omega
          have e2 : w0 + i * s.stride + limb + e * 8 =
              w0 + i * s.stride + 8 * e + limb := by omega
          rw [e1, e2]
  case table =>
    cases t.table with
    | none => rfl
    | some tab =>
      apply sumMap_congr
      intro e _
      apply sumMap_congr
      intro j _
      congr 1
      apply sumMap_congr
      intro ⟨start, stride, count⟩ _
      rw [monoAp_eq_sum]
      apply sumMap_congr
      intro i _
      have : start + j + i * stride = start + i * stride + j := by omega
      rw [this]

theorem sqWeightFast_eq (c : Consts E) (L : Layout) (s : Squeeze) (ladder rho : List E) :
    sqWeightFast c L s ladder rho = sqWeight c L s ladder rho := by
  unfold sqWeightFast sqWeight
  dsimp only
  congr 1
  congr 1
  · apply sumMap_congr
    intro r _
    rw [sumMap_congr _ _ _ (fun _ _ => monoEqAp_eq_sum ..), sumMap_swap r.used r.count]
    apply sumMap_congr
    intro i _
    apply sumMap_congr
    intro j _
    have e1 : r.offset + j + i * r.used = r.offset + i * r.used + j := by omega
    have e2 : (L.seg s.keccakSeg).offset / 64 + 2 ^ (L.seg s.keccakSeg).vars / 64 / 2 + 32 * r.pStart + j +
        i * (32 * r.pStride) =
      (L.seg s.keccakSeg).offset / 64 + 2 ^ (L.seg s.keccakSeg).vars / 64 / 2 + 32 * (r.pStart + i * r.pStride) + j := by
      rw [Nat.mul_add, Nat.mul_left_comm i 32]; omega
    rw [e1, e2]; grind
  · apply sumMap_congr
    intro d _
    rw [sumMap_congr _ _ _ (fun _ _ => monoEqAp_eq_sum ..), sumMap_swap d.elemWords d.count]
    apply sumMap_congr
    intro i _
    apply sumMap_congr
    intro j _
    have e1 : d.offset + j + i * d.stride = d.offset + i * d.stride + j := by omega
    have e2 : L.wordStart d.seg + d.base + j + i * d.strideWords =
        L.wordStart d.seg + d.base + i * d.strideWords + j := by omega
    rw [e1, e2]; grind

/-- **Exact algebraic equality of `Key.correctionFast` and `Key.correction`.** -/
theorem correctionFast_eq (c : Consts E) (k : Key) (p : Point E) :
    k.correctionFast c p = k.correction c p := by
  unfold Key.correctionFast Key.correction
  dsimp only
  rw [trTargetFast_eq]

/-- **Exact algebraic equality of `Key.weightFast` and `Key.weight`.** -/
theorem weightFast_eq (c : Consts E) (k : Key) (p : Point E) :
    k.weightFast c p = k.weight c p := by
  unfold Key.weightFast Key.weight
  dsimp only
  rw [linkWeightFast_eq, trWeightFast_eq, sqWeightFast_eq]

/-- The fast `O(log count)` maps of `k` at `P`. -/
def _root_.PanZk.Zkvm.KeyWeight.Key.mapsFast {ι : Type} (c : Consts E) (k : Key) (P : Point (Co ι)) :
    PanZk.Zkvm.LineFold.Maps ι :=
  ⟨fun x => k.weightFast c (P.at x), fun x => k.correctionFast c (P.at x)⟩

theorem mapsFast_eq {ι : Type} (c : Consts E) (k : Key) (P : Point (Co ι)) :
    k.mapsFast c P = k.maps c P := by
  unfold Key.mapsFast Key.maps
  congr 1 <;> funext x
  · exact weightFast_eq c k (P.at x)
  · exact correctionFast_eq c k (P.at x)

/-- **`Key.mapsFast` preserves the exact `KeyWeightDegree.KeyDegree` line-degree bound.** -/
theorem key_degree_fast {ι : Type} (c : Consts E) (k : Key) (e : Envelope) (P : Point (Co ι))
    (hP : P.Ok) (hk : k.Fits e P.rho.length) (hR : P.tauR.length + P.tauL.length + P.tauP.length ≤ e.R) :
    KeyDegree e (k.mapsFast c P) := by
  rw [mapsFast_eq]
  exact key_degree c k e P hP hk hR

#assert_std_axioms monoEqAp_eq_sum monoAp_eq_sum stridedSide_eq_sum linkWeightFast_eq
  trTargetFast_eq trWeightFast_eq sqWeightFast_eq correctionFast_eq weightFast_eq key_degree_fast

end PanZk.Zkvm.KeyWeightFast

