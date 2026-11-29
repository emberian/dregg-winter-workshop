/-
# `Dsig.Piop.TwistMleAlgebra` — extension algebra and stage counting for the Twist verifier

What the end-to-end statement (`TwistEndToEnd.lean`) needs beyond the earlier files:

* linearity of `mle` (constants, sums, differences, scalars, finite sums), its dependence only on
  the cube, the split of a point into low and high variables (`mle_append`) and the exchange of
  two partial extensions (`mle_swap`);
* the extensions of one address bit, of an `eq` digit table and of an indicator table;
* `lt_points` as the extension of the less-than table in its second argument (the first is
  `mle_ltTab`);
* `lane_weight` as the extension of `u ↦ X^u` (here: of `u ↦ Π_i w_i^(bit i of u)`);
* `count_compose`: two consecutive stages of a public-coin protocol add their error numerators;
  `lin_zero_count`: a random linear combination of values not all zero vanishes rarely.
-/
import Dsig.Piop.TwistFirstCycle
import Dsig.Piop.TwistNodes

namespace Dsig.Piop.Twist

set_option autoImplicit false

open CommRingOps LawfulCommRing

/-! ## 1. Linearity of the multilinear extension -/

section Algebra

variable {R : Type} [LawfulCommRing R]

theorem foldLow_const (c r : R) : foldLow (fun _ => c) r = fun _ => c := by
  funext j
  show add c (mul r (sub c c)) = c
  rw [LawfulCommRing.sub_self, LawfulCommRing.mul_zero, add_zero]

theorem mle_const (c : R) : ∀ rs : List R, mle (fun _ => c) rs = c
  | [] => rfl
  | r :: rs => by
    show mle (foldLow (fun _ => c) r) rs = c
    rw [foldLow_const]
    exact mle_const c rs

theorem foldLow_add (f g : Nat → R) (r : R) :
    foldLow (fun x => add (f x) (g x)) r = fun x => add (foldLow f r x) (foldLow g r x) := by
  funext j
  show add (add (f (2 * j)) (g (2 * j)))
      (mul r (sub (add (f (2 * j + 1)) (g (2 * j + 1))) (add (f (2 * j)) (g (2 * j)))))
    = add (add (f (2 * j)) (mul r (sub (f (2 * j + 1)) (f (2 * j)))))
      (add (g (2 * j)) (mul r (sub (g (2 * j + 1)) (g (2 * j)))))
  rw [← add_sub_sub_comm, left_distrib, add_add_add_comm]

theorem mle_add : ∀ (rs : List R) (f g : Nat → R),
    mle (fun x => add (f x) (g x)) rs = add (mle f rs) (mle g rs)
  | [], _, _ => rfl
  | r :: rs, f, g => by
    show mle (foldLow (fun x => add (f x) (g x)) r) rs
      = add (mle (foldLow f r) rs) (mle (foldLow g r) rs)
    rw [foldLow_add]
    exact mle_add rs (foldLow f r) (foldLow g r)

theorem mle_neg (f : Nat → R) (rs : List R) : mle (fun x => neg (f x)) rs = neg (mle f rs) := by
  have h : (fun x => neg (f x)) = fun x => mul (neg one) (f x) := by
    funext x
    rw [LawfulCommRing.neg_mul, one_mul]
  rw [h, mle_scale, LawfulCommRing.neg_mul, one_mul]

theorem mle_sub (f g : Nat → R) (rs : List R) :
    mle (fun x => sub (f x) (g x)) rs = sub (mle f rs) (mle g rs) := by
  have h : (fun x => sub (f x) (g x)) = fun x => add (f x) (neg (g x)) := by
    funext x
    rw [sub_eq_add_neg]
  rw [h, mle_add, mle_neg, ← sub_eq_add_neg]

theorem mle_scale_right (c : R) (v : Nat → R) (rs : List R) :
    mle (fun x => mul (v x) c) rs = mul (mle v rs) c := by
  have h : (fun x => mul (v x) c) = fun x => mul c (v x) := by
    funext x
    rw [mul_comm]
  rw [h, mle_scale, mul_comm]

theorem mle_affine (A B : R) (v : Nat → R) (rs : List R) :
    mle (fun i => add A (mul (v i) B)) rs = add A (mul (mle v rs) B) := by
  rw [mle_add, mle_const, mle_scale_right]

theorem mle_sumTo (F : Nat → Nat → R) (rs : List R) : ∀ N,
    mle (fun x => sumTo (fun i => F i x) N) rs = sumTo (fun i => mle (F i) rs) N
  | 0 => mle_const zero rs
  | N + 1 => by
    show mle (fun x => add (sumTo (fun i => F i x) N) (F N x)) rs
      = add (sumTo (fun i => mle (F i) rs) N) (mle (F N) rs)
    rw [mle_add, mle_sumTo F rs N]

/-- The extension at `rs` reads only the cube of `rs.length` variables. -/
theorem mle_congr {v w : Nat → R} (rs : List R) (h : ∀ x, x < 2 ^ rs.length → v x = w x) :
    mle v rs = mle w rs := by
  rw [← sum_eq_mul_eq_mle rs v, ← sum_eq_mul_eq_mle rs w]
  exact sumTo_congr _ (fun x hx => by rw [h x hx])

theorem foldAll_append : ∀ (xs ys : List R) (v : Nat → R),
    foldAll v (xs ++ ys) = foldAll (foldAll v xs) ys
  | [], _, _ => rfl
  | x :: xs, ys, v => foldAll_append xs ys (foldLow v x)

theorem foldAll_eq_mle_low : ∀ (xs : List R) (v : Nat → R) (i : Nat),
    foldAll v xs i = mle (fun lo => v (lo + 2 ^ xs.length * i)) xs
  | [], v, i => by
    show v i = v (0 + 2 ^ 0 * i)
    rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add]
  | x :: xs, v, i => by
    show foldAll (foldLow v x) xs i
      = mle (foldLow (fun lo => v (lo + 2 ^ (xs.length + 1) * i)) x) xs
    rw [foldAll_eq_mle_low xs (foldLow v x) i]
    congr 1
    funext lo
    have e : 2 ^ (xs.length + 1) * i = 2 * (2 ^ xs.length * i) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ xs.length) 2, Nat.mul_assoc]
    show add (v (2 * (lo + 2 ^ xs.length * i)))
        (mul x (sub (v (2 * (lo + 2 ^ xs.length * i) + 1)) (v (2 * (lo + 2 ^ xs.length * i)))))
      = add (v (2 * lo + 2 ^ (xs.length + 1) * i))
        (mul x (sub (v (2 * lo + 1 + 2 ^ (xs.length + 1) * i))
          (v (2 * lo + 2 ^ (xs.length + 1) * i))))
    rw [e]
    generalize 2 ^ xs.length * i = K
    have e0 : 2 * (lo + K) = 2 * lo + 2 * K := by omega
    have e1 : 2 * lo + 1 + 2 * K = 2 * lo + 2 * K + 1 := by omega
    rw [e0, e1]

/-- **Low and high variables.**  The extension at `xs ++ ys` is the extension at `ys` of the
partial extensions at `xs` of the slices `lo ↦ v (lo + 2^|xs| hi)`. -/
theorem mle_append (xs ys : List R) (v : Nat → R) :
    mle v (xs ++ ys) = mle (fun hi => mle (fun lo => v (lo + 2 ^ xs.length * hi)) xs) ys := by
  have h : foldAll v xs = fun hi => mle (fun lo => v (lo + 2 ^ xs.length * hi)) xs :=
    funext (foldAll_eq_mle_low xs v)
  show foldAll v (xs ++ ys) 0 = foldAll _ ys 0
  rw [foldAll_append, h]

/-- **Exchange of two partial extensions.** -/
theorem mle_swap (W : Nat → Nat → R) (xs ys : List R) :
    mle (fun u => mle (fun j => W u j) ys) xs = mle (fun j => mle (fun u => W u j) xs) ys := by
  have h1 : (fun u => mle (fun j => W u j) ys)
      = fun u => sumTo (fun j => mul (eqTab ys j) (W u j)) (2 ^ ys.length) :=
    funext (fun u => (sum_eq_mul_eq_mle ys (fun j => W u j)).symm)
  calc mle (fun u => mle (fun j => W u j) ys) xs
      = mle (fun u => sumTo (fun j => mul (eqTab ys j) (W u j)) (2 ^ ys.length)) xs := by
        rw [h1]
    _ = sumTo (fun j => mle (fun u => mul (eqTab ys j) (W u j)) xs) (2 ^ ys.length) :=
        mle_sumTo (fun j u => mul (eqTab ys j) (W u j)) xs _
    _ = sumTo (fun j => mul (eqTab ys j) (mle (fun u => W u j) xs)) (2 ^ ys.length) :=
        sumTo_congr _ (fun j _ => mle_scale _ _ _)
    _ = mle (fun j => mle (fun u => W u j) xs) ys := sum_eq_mul_eq_mle ys _

/-! ## 2. Bits, digits and indicators -/

theorem testBit_succ' (a b : Nat) : a.testBit (b + 1) = (a / 2).testBit b := by
  have h := Nat.testBit_div_two_pow (n := 1) a b
  rw [Nat.pow_one] at h
  exact h.symm

/-- The extension of the table of address bit `b` is coordinate `b`. -/
theorem mle_testBit : ∀ (xs : List R) (b : Nat), b < xs.length →
    mle (fun lo => (bitVal (lo.testBit b) : R)) xs = xs.getD b zero
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: xs, 0, _ => by
    have hf : foldLow (fun lo => (bitVal (lo.testBit 0) : R)) x = fun _ => x := by
      funext j
      have h0 : (2 * j).testBit 0 = false := by
        rw [Nat.testBit_zero]; exact decide_eq_false (by omega)
      have h1 : (2 * j + 1).testBit 0 = true := by
        rw [Nat.testBit_zero]; exact decide_eq_true (by omega)
      show add (bitVal ((2 * j).testBit 0))
          (mul x (sub (bitVal ((2 * j + 1).testBit 0)) (bitVal ((2 * j).testBit 0)))) = x
      rw [h0, h1]
      show add zero (mul x (sub one zero)) = x
      rw [zero_add, LawfulCommRing.sub_zero, mul_one]
    show mle (foldLow (fun lo => (bitVal (lo.testBit 0) : R)) x) xs = x
    rw [hf, mle_const]
  | x :: xs, b + 1, h => by
    have hf : foldLow (fun lo => (bitVal (lo.testBit (b + 1)) : R)) x
        = fun j => bitVal (j.testBit b) := by
      funext j
      have h0 : (2 * j).testBit (b + 1) = j.testBit b := by
        rw [testBit_succ']; congr 1; omega
      have h1 : (2 * j + 1).testBit (b + 1) = j.testBit b := by
        rw [testBit_succ']; congr 1; omega
      show add (bitVal ((2 * j).testBit (b + 1)))
          (mul x (sub (bitVal ((2 * j + 1).testBit (b + 1))) (bitVal ((2 * j).testBit (b + 1)))))
        = bitVal (j.testBit b)
      rw [h0, h1, LawfulCommRing.sub_self, LawfulCommRing.mul_zero, add_zero]
    show mle (foldLow (fun lo => (bitVal (lo.testBit (b + 1)) : R)) x) xs = xs.getD b zero
    rw [hf]
    exact mle_testBit xs b (by simp only [List.length_cons] at h; omega)

theorem eqBit_comm (a b : R) : eqBit a b = eqBit b a := by
  unfold eqBit
  rw [mul_comm a b, mul_comm (sub one a)]

theorem eqBit_affine_snd (a b : R) :
    eqBit a b = add (eqBit a zero) (mul b (sub (eqBit a one) (eqBit a zero))) := by
  rw [eqBit_comm a b, eqBit_comm a zero, eqBit_comm a one]
  exact eqBit_affine b a

/-- The extension in the address of a one-bit digit table `lo ↦ eq(bit b of lo, c)`. -/
theorem mle_eqBit_bit (xs : List R) (b : Nat) (hb : b < xs.length) (c : R) :
    mle (fun lo => eqBit (bitVal (lo.testBit b)) c) xs = eqBit (xs.getD b zero) c := by
  have h : (fun lo : Nat => eqBit (bitVal (lo.testBit b)) c) = fun lo : Nat =>
      add (eqBit zero c) (mul (bitVal (lo.testBit b)) (sub (eqBit one c) (eqBit zero c))) :=
    funext (fun lo => eqBit_affine _ c)
  rw [h, mle_affine, mle_testBit xs b hb, ← eqBit_affine]

/-- `eq(a, ·)` applied to a column commutes with taking the extension. -/
theorem mle_eqBit_col (a : R) (v : Nat → R) (rs : List R) :
    mle (fun j => eqBit a (v j)) rs = eqBit a (mle v rs) := by
  have h : (fun j => eqBit a (v j)) = fun j =>
      add (eqBit a zero) (mul (v j) (sub (eqBit a one) (eqBit a zero))) :=
    funext (fun j => eqBit_affine_snd a (v j))
  rw [h, mle_affine, ← eqBit_affine_snd]

/-- `Π_{b < n} f b`. -/
def prodTo (f : Nat → R) : Nat → R
  | 0 => one
  | n + 1 => mul (prodTo f n) (f n)

theorem prodTo_congr {f g : Nat → R} : ∀ n, (∀ i, i < n → f i = g i) → prodTo f n = prodTo g n
  | 0, _ => rfl
  | n + 1, h => by
    show mul (prodTo f n) (f n) = mul (prodTo g n) (g n)
    rw [prodTo_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem prodTo_succ_left (f : Nat → R) : ∀ n,
    prodTo f (n + 1) = mul (f 0) (prodTo (fun b => f (b + 1)) n)
  | 0 => by
    show mul one (f 0) = mul (f 0) one
    rw [one_mul, mul_one]
  | n + 1 => by
    show mul (prodTo f (n + 1)) (f (n + 1))
      = mul (f 0) (mul (prodTo (fun b => f (b + 1)) n) (f (n + 1)))
    rw [prodTo_succ_left f n, mul_assoc]

theorem eqBit_bitVal (p q : Bool) : eqBit (bitVal p : R) (bitVal q) = bitVal (p == q) := by
  cases p <;> cases q
  · show add (mul zero zero) (mul (sub one zero) (sub one zero)) = (one : R)
    rw [LawfulCommRing.zero_mul, LawfulCommRing.sub_zero, mul_one, zero_add]
  · show add (mul zero one) (mul (sub one zero) (sub one one)) = (zero : R)
    rw [LawfulCommRing.zero_mul, LawfulCommRing.sub_self, LawfulCommRing.mul_zero, add_zero]
  · show add (mul one zero) (mul (sub one one) (sub one zero)) = (zero : R)
    rw [LawfulCommRing.mul_zero, LawfulCommRing.sub_self, LawfulCommRing.zero_mul, add_zero]
  · show add (mul one one) (mul (sub one one) (sub one one)) = (one : R)
    rw [mul_one, LawfulCommRing.sub_self, LawfulCommRing.mul_zero, add_zero]

theorem bitVal_mul (p q : Bool) : mul (bitVal p : R) (bitVal q) = bitVal (p && q) := by
  cases p <;> cases q
  · exact LawfulCommRing.zero_mul _
  · exact LawfulCommRing.zero_mul _
  · exact LawfulCommRing.mul_zero _
  · exact mul_one _

theorem prodTo_bitVal (q : Nat → Bool) : ∀ n,
    prodTo (fun b => (bitVal (q b) : R)) n = bitVal (decide (∀ b, b < n → q b = true))
  | 0 => by
    rw [decide_eq_true (fun b hb => absurd hb (Nat.not_lt_zero b))]
    rfl
  | n + 1 => by
    show mul (prodTo _ n) (bitVal (q n)) = _
    rw [prodTo_bitVal q n, bitVal_mul]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h, hq⟩ b hb
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
      · exact h b hb
      · exact hq
    · intro h
      exact ⟨fun b hb => h b (Nat.lt_succ_of_lt hb), h n (Nat.lt_succ_self n)⟩

theorem digits_eq_iff (κ lo a : Nat) (hlo : lo < 2 ^ κ) (ha : a < 2 ^ κ) :
    (∀ b, b < κ → (lo.testBit b == a.testBit b) = true) ↔ lo = a := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < κ
    · exact beq_iff_eq.mp (h i hi)
    · have hp : 2 ^ κ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  · rintro rfl b _
    exact beq_self_eq_true _

/-- **The one-hot product.**  On Boolean addresses below `2^κ` the product of the one-bit digit
tables is the indicator of equality. -/
theorem prodTo_onehot (κ lo a : Nat) (hlo : lo < 2 ^ κ) (ha : a < 2 ^ κ) :
    prodTo (fun b => eqBit (bitVal (lo.testBit b) : R) (bitVal (a.testBit b))) κ
      = bitVal (decide (lo = a)) := by
  rw [prodTo_congr κ (fun b _ => eqBit_bitVal (lo.testBit b) (a.testBit b)), prodTo_bitVal]
  congr 1
  exact decide_eq_decide.mpr (digits_eq_iff κ lo a hlo ha)

/-- **The extension of an indicator table** is the product of the `eq` factors of its bits. -/
theorem mle_indicator : ∀ (xs : List R) (a : Nat), a < 2 ^ xs.length →
    mle (fun lo => (bitVal (decide (lo = a)) : R)) xs
      = prodTo (fun b => eqBit (xs.getD b zero) (bitVal (a.testBit b))) xs.length
  | [], a, h => by
    have : a = 0 := by simp only [List.length_nil, Nat.pow_zero] at h; omega
    subst this
    rfl
  | x :: xs, a, h => by
    have ha2 : a / 2 < 2 ^ xs.length := by
      have : 2 ^ (xs.length + 1) = 2 * 2 ^ xs.length := by rw [Nat.pow_succ, Nat.mul_comm]
      simp only [List.length_cons] at h
      omega
    have hf : foldLow (fun lo => (bitVal (decide (lo = a)) : R)) x
        = fun j => mul (eqBit x (bitVal (a.testBit 0))) (bitVal (decide (j = a / 2))) := by
      funext j
      show add (bitVal (decide (2 * j = a)))
          (mul x (sub (bitVal (decide (2 * j + 1 = a))) (bitVal (decide (2 * j = a))))) = _
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
      · have e1 : decide (2 * j + 1 = a) = false := decide_eq_false (by omega)
        have e2 : decide (2 * j = a) = decide (j = a / 2) := decide_eq_decide.mpr (by omega)
        have e3 : decide (a % 2 = 1) = false := decide_eq_false (by omega)
        rw [e1, e2, e3]
        generalize (bitVal (decide (j = a / 2)) : R) = B
        show add B (mul x (sub zero B)) = mul (add (mul x zero) (mul (sub one x) (sub one zero))) B
        rw [LawfulCommRing.mul_zero, zero_add, LawfulCommRing.sub_zero, mul_one,
          LawfulCommRing.zero_sub, LawfulCommRing.mul_neg, ← sub_eq_add_neg,
          LawfulCommRing.sub_mul, one_mul]
      · have e1 : decide (2 * j + 1 = a) = decide (j = a / 2) := decide_eq_decide.mpr (by omega)
        have e2 : decide (2 * j = a) = false := decide_eq_false (by omega)
        have e3 : decide (a % 2 = 1) = true := decide_eq_true (by omega)
        rw [e1, e2, e3]
        generalize (bitVal (decide (j = a / 2)) : R) = B
        show add zero (mul x (sub B zero)) = mul (add (mul x one) (mul (sub one x) (sub one one))) B
        rw [zero_add, LawfulCommRing.sub_zero, mul_one, LawfulCommRing.sub_self,
          LawfulCommRing.mul_zero, add_zero]
    show mle (foldLow (fun lo => (bitVal (decide (lo = a)) : R)) x) xs
      = prodTo (fun b => eqBit ((x :: xs).getD b zero) (bitVal (a.testBit b))) (xs.length + 1)
    rw [hf, mle_scale, mle_indicator xs (a / 2) ha2, prodTo_succ_left]
    congr 1
    apply prodTo_congr
    intro b _
    show eqBit (xs.getD b zero) (bitVal ((a / 2).testBit b))
      = eqBit (xs.getD b zero) (bitVal (a.testBit (b + 1)))
    rw [testBit_succ']

/-! ## 3. Products over factor lists -/

theorem prodAt_append : ∀ (l₁ l₂ : List (Factor R)) (x : Nat),
    prodAt (l₁ ++ l₂) x = mul (prodAt l₁ x) (prodAt l₂ x)
  | [], _, _ => (one_mul _).symm
  | f :: l₁, l₂, x => by
    show mul (f.tab x) (prodAt (l₁ ++ l₂) x) = mul (mul (f.tab x) (prodAt l₁ x)) (prodAt l₂ x)
    rw [prodAt_append l₁ l₂ x, mul_assoc]

theorem prodMle_append : ∀ (l₁ l₂ : List (Factor R)) (rs : List R),
    prodMle (l₁ ++ l₂) rs = mul (prodMle l₁ rs) (prodMle l₂ rs)
  | [], _, _ => (one_mul _).symm
  | f :: l₁, l₂, rs => by
    show mul (mle f.tab rs) (prodMle (l₁ ++ l₂) rs)
      = mul (mul (mle f.tab rs) (prodMle l₁ rs)) (prodMle l₂ rs)
    rw [prodMle_append l₁ l₂ rs, mul_assoc]

theorem prodAt_range (g : Nat → Factor R) (x : Nat) : ∀ n,
    prodAt ((List.range n).map g) x = prodTo (fun b => (g b).tab x) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, prodAt_append, prodAt_range g x n]
    show mul _ (mul ((g n).tab x) one) = _
    rw [mul_one]
    rfl

theorem prodMle_range (g : Nat → Factor R) (rs : List R) : ∀ n,
    prodMle ((List.range n).map g) rs = prodTo (fun b => mle (g b).tab rs) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, prodMle_append, prodMle_range g rs n]
    show mul _ (mul (mle (g n).tab rs) one) = _
    rw [mul_one]
    rfl

theorem prodTabs_range (g : Nat → Nat → R) (x : Nat) : ∀ n,
    prodTabs ((List.range n).map g) x = prodTo (fun b => g b x) n := by
  intro n
  rw [← prodAt_full, List.map_map]
  exact prodAt_range (Factor.full ∘ g) x n

theorem prodMles_range (g : Nat → Nat → R) (rs : List R) : ∀ n,
    prodMles ((List.range n).map g) rs = prodTo (fun b => mle (g b) rs) n := by
  intro n
  rw [← prodMle_full, List.map_map]
  exact prodMle_range (Factor.full ∘ g) rs n

/-! ## 4. `lane_weight` -/

/-- `u ↦ Π_i w_i^(bit i of u)` on `ws.length` lane bits; with `w_i = X^(2^i)` this is
`u ↦ X^u`, the table whose extension the Rust `lane_weight` evaluates. -/
def laneVal : List R → Nat → R
  | [], _ => one
  | w :: ws, u => mul (if u % 2 = 1 then w else one) (laneVal ws (u / 2))

/-- `lane_weight(x) = Π_i ((1 - x_i) + x_i w_i)`.  The Rust computes
`Π_i (1 + x_i + x_i X^(2^i))`, the characteristic-2 form of the same product. -/
def laneWeight : List R → List R → R
  | w :: ws, x :: xs => mul (add (sub one x) (mul x w)) (laneWeight ws xs)
  | _, _ => one

theorem fold_affine (x w L : R) :
    add L (mul x (sub (mul w L) L)) = mul (add (sub one x) (mul x w)) L := by
  rw [right_distrib, LawfulCommRing.sub_mul, one_mul, mul_assoc, LawfulCommRing.mul_sub,
    sub_add_swap]

/-- **`lane_weight` is the extension of the lane-weight table.** -/
theorem mle_laneVal : ∀ (ws xs : List R), ws.length = xs.length →
    mle (laneVal ws) xs = laneWeight ws xs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | w :: ws, x :: xs, h => by
    have hf : foldLow (laneVal (w :: ws)) x
        = fun j => mul (add (sub one x) (mul x w)) (laneVal ws j) := by
      funext j
      have e0 : ¬ (2 * j) % 2 = 1 := by omega
      have e1 : (2 * j + 1) % 2 = 1 := by omega
      have d0 : (2 * j) / 2 = j := by omega
      have d1 : (2 * j + 1) / 2 = j := by omega
      show add (mul (if (2 * j) % 2 = 1 then w else one) (laneVal ws ((2 * j) / 2)))
          (mul x (sub (mul (if (2 * j + 1) % 2 = 1 then w else one) (laneVal ws ((2 * j + 1) / 2)))
            (mul (if (2 * j) % 2 = 1 then w else one) (laneVal ws ((2 * j) / 2))))) = _
      rw [ite_eq_right e0, ite_eq_left e1, d0, d1, one_mul]
      exact fold_affine x w (laneVal ws j)
    show mle (foldLow (laneVal (w :: ws)) x) xs = _
    rw [hf, mle_scale, mle_laneVal ws xs (by simpa using h)]
    rfl

/-! ## 5. Less-than in its second argument -/

theorem ltStep_affine_snd (lt a b : R) :
    ltStep lt a b = add (ltStep lt a zero) (mul b (sub (ltStep lt a one) (ltStep lt a zero))) := by
  have hp : mul (sub one a) b = add (mul (sub one a) zero)
      (mul b (sub (mul (sub one a) one) (mul (sub one a) zero))) := by
    rw [LawfulCommRing.mul_zero, mul_one, LawfulCommRing.sub_zero, zero_add, mul_comm]
  unfold ltStep
  rw [hp, eqBit_affine_snd a b, affine_sum]

theorem foldLow_ltTab2 (n : Nat) (acc x r : R) (xs : List R) :
    foldLow (fun j => ltAcc acc (x :: xs) ((bitsOf (n + 1) j).map bitVal)) r
      = fun j => ltAcc (ltStep acc x r) xs ((bitsOf n j).map bitVal) := by
  funext j
  have b0 : bitsOf (n + 1) (2 * j) = false :: bitsOf n j := by
    have h1 : (2 * j) % 2 = 0 := by omega
    have h2 : (2 * j) / 2 = j := by omega
    simp [bitsOf, h1, h2]
  have b1 : bitsOf (n + 1) (2 * j + 1) = true :: bitsOf n j := by
    have h1 : (2 * j + 1) % 2 = 1 := by omega
    have h2 : (2 * j + 1) / 2 = j := by omega
    simp [bitsOf, h1, h2]
  show add (ltAcc acc (x :: xs) ((bitsOf (n + 1) (2 * j)).map bitVal))
      (mul r (sub (ltAcc acc (x :: xs) ((bitsOf (n + 1) (2 * j + 1)).map bitVal))
        (ltAcc acc (x :: xs) ((bitsOf (n + 1) (2 * j)).map bitVal))))
    = ltAcc (ltStep acc x r) xs ((bitsOf n j).map bitVal)
  rw [b0, b1, ltStep_affine_snd acc x r, ltAcc_affine]
  rfl

theorem mle_ltAccTab2 : ∀ (ys xs : List R) (acc : R), xs.length = ys.length →
    mle (fun j => ltAcc acc xs ((bitsOf ys.length j).map bitVal)) ys = ltAcc acc xs ys
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | y :: ys, x :: xs, acc, h => by
    show mle (foldLow (fun j => ltAcc acc (x :: xs) ((bitsOf (ys.length + 1) j).map bitVal)) y) ys
      = ltAcc (ltStep acc x y) xs ys
    rw [foldLow_ltTab2, mle_ltAccTab2 ys xs _ (by simpa using h)]

/-- **`lt_points(bits j', y)` is the extension in `y` of the table `j ↦ [j' < j]`.** -/
theorem mle_ltBool (j' : Nat) (ys : List R) (hj : j' < 2 ^ ys.length) :
    mle (fun j => (bitVal (decide (j' < j)) : R)) ys
      = ltPoints ((bitsOf ys.length j').map bitVal) ys := by
  rw [ltPoints, ← mle_ltAccTab2 ys _ zero (by simp [bitsOf_length])]
  apply mle_congr
  intro j hj2
  rw [← ltPoints, ltPoints_bits _ _ (by rw [bitsOf_length, bitsOf_length]),
    bitIndex_bitsOf _ j' hj, bitIndex_bitsOf _ j hj2]

end Algebra

/-! ## 6. Counting over consecutive stages -/

section Compose

variable {α : Type}

theorem sum_map_flatMap {β : Type} (g : α → List β) (f : β → Nat) : ∀ l : List α,
    ((l.flatMap g).map f).sum = (l.map (fun r => ((g r).map f).sum)).sum
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      sum_map_flatMap g f l]

theorem tuples_append_count (S : List α) : ∀ (a b : Nat) (B : List α → Bool),
    ((tuples S (a + b)).filter B).length
      = ((tuples S a).map (fun p => ((tuples S b).filter (fun s => B (p ++ s))).length)).sum
  | 0, b, B => by
    simp only [Nat.zero_add, tuples, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, List.nil_append]
  | a + 1, b, B => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [tuples, length_filter_flatMap, sum_map_flatMap]
    congr 1
    apply List.map_congr_left
    intro r _
    rw [List.filter_map, List.length_map, List.map_map]
    exact tuples_append_count S a b (fun u => B (r :: u))

theorem filter_tuples_le (S : List α) (q : List α → Bool) (b : Nat) :
    ((tuples S b).filter q).length ≤ S.length ^ b := by
  have h := countLive_le S q b []
  rw [countLive_eq_filter_length] at h
  simpa only [List.nil_append] using h

theorem tuples_length_le (S : List α) (a : Nat) : (tuples S a).length ≤ S.length ^ a := by
  have := filter_tuples_le S (fun _ => true) a
  rwa [List.filter_eq_self.mpr (fun _ _ => rfl)] at this

/-- **Two consecutive stages.**  If the first `a` challenges reach a good state `A` on at most
an `X / |S|` fraction of tuples, and from every bad state the next `b` challenges reach `B` on
at most a `Y / |S|` fraction, then `B` is reached on at most an `(X + Y) / |S|` fraction of all
`a + b` challenges. -/
theorem count_compose (S : List α) (a b X Y : Nat) (A B : List α → Bool)
    (hA : ((tuples S a).filter A).length * S.length ≤ X * S.length ^ a)
    (hB : ∀ p, p ∈ tuples S a → A p = false →
      ((tuples S b).filter (fun s => B (p ++ s))).length * S.length ≤ Y * S.length ^ b) :
    ((tuples S (a + b)).filter B).length * S.length ≤ (X + Y) * S.length ^ (a + b) := by
  rw [tuples_append_count]
  have hs := sum_split (tuples S a) A
    (fun p => ((tuples S b).filter (fun s => B (p ++ s))).length)
    (S.length ^ b) (Y * S.length ^ b) S.length (fun p _ => filter_tuples_le S _ b)
    (fun p hp hAp => hB p hp hAp)
  have h1 := Nat.mul_le_mul_right (S.length ^ b) hA
  have h2 := Nat.mul_le_mul_right (Y * S.length ^ b) (tuples_length_le S a)
  have e1 : ((tuples S a).filter A).length * (S.length ^ b * S.length)
      = ((tuples S a).filter A).length * S.length * S.length ^ b := by
    rw [Nat.mul_comm (S.length ^ b), Nat.mul_assoc]
  have e2 : (X + Y) * S.length ^ (a + b)
      = X * S.length ^ a * S.length ^ b + S.length ^ a * (Y * S.length ^ b) := by
    rw [Nat.pow_add, Nat.add_mul, ← Nat.mul_assoc X, Nat.mul_left_comm Y]
  rw [e2]
  rw [e1] at hs
  omega

end Compose

section Lin

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **A random linear combination of values not all zero vanishes for at most a
`k / |S|` fraction of the `k` scalars.** -/
theorem lin_zero_count (S : List R) (hS : S.Nodup) (as : List R)
    (hne : ∃ a, a ∈ as ∧ a ≠ zero) :
    ((tuples S as.length).filter (fun gs => decide (linComb zero as gs = zero))).length
        * S.length
      ≤ as.length * S.length ^ as.length := by
  have hdead : linLive zero as [] = false := by
    obtain ⟨a, ha, hne⟩ := hne
    cases as with
    | nil => simp at ha
    | cons a' as' =>
      show (decide (zero = zero) && (a' :: as').all (fun a => decide (a = zero))) = false
      cases h : (a' :: as').all (fun a => decide (a = zero)) with
      | false => simp
      | true => exact absurd (of_decide_eq_true (List.all_eq_true.mp h a ha)) hne
  have h := rbr_count S (linLive zero as) (fun _ => 1) as.length
    (fun pref hlen hd => linLive_flip S hS as pref zero hlen hd) as.length [] (by simp) hdead
  rw [countLive_eq_filter_length, degSum_const _ 1 as.length _ (fun _ _ => rfl), Nat.mul_one] at h
  have hc : (tuples S as.length).filter (fun gs => linLive zero as ([] ++ gs))
      = (tuples S as.length).filter (fun gs => decide (linComb zero as gs = zero)) := by
    apply List.filter_congr
    intro gs hgs
    rw [List.nil_append, linLive_full as gs zero (tuples_length S _ gs hgs)]
  rw [hc] at h
  exact h

omit [DecidableEq R] in
theorem linComb_eq_dot : ∀ (as gs : List R) (a₀ : R), linComb a₀ as gs = add a₀ (dotList gs as)
  | [], [], a₀ => (add_zero a₀).symm
  | [], _ :: _, a₀ => (add_zero a₀).symm
  | _ :: _, [], a₀ => (add_zero a₀).symm
  | a :: as, g :: gs, a₀ => by
    show linComb (add a₀ (mul g a)) as gs = add a₀ (add (mul g a) (dotList gs as))
    rw [linComb_eq_dot as gs, add_assoc]

omit [DecidableEq R] in
theorem dotList_sub : ∀ (cs vs ws : List R), vs.length = ws.length →
    dotList cs (List.zipWith sub vs ws) = sub (dotList cs vs) (dotList cs ws)
  | [], _, _, _ => (LawfulCommRing.sub_self zero).symm
  | _ :: _, [], [], _ => (LawfulCommRing.sub_self zero).symm
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | c :: cs, v :: vs, w :: ws, h => by
    show add (mul c (sub v w)) (dotList cs (List.zipWith sub vs ws))
      = sub (add (mul c v) (dotList cs vs)) (add (mul c w) (dotList cs ws))
    rw [dotList_sub cs vs ws (by simpa using h), LawfulCommRing.mul_sub, add_sub_sub_comm]

end Lin

end Dsig.Piop.Twist
