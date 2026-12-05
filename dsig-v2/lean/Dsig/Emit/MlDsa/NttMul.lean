import Dsig.Emit.MlDsa.Ntt

/-! # The NTT turns negacyclic products into pointwise products

Algorithm 41 evaluates a polynomial at the 256 roots of `X^256 + 1` in `Z_q`: after the eight
layers, coefficient `k` of `NTT(a)` is `Σ_i a_i ω_k^i mod q` with `ω_k = rootOf k`
(`ntt_eval`). The proof follows the Cooley-Tukey tree: after `l` layers the block of length
`L = 256 >>> l` that contains position `k` evaluates to the same value at `ω_k` as `a` does
(`nttUpTo_eval`), because layer `l` splits each block with `ζ = zeta (2^l + b)` and
`ω_k^(L/2) ≡ ±ζ` on the two halves (`root_pow`, checked by `decide`).

Evaluation at a root of `X^256 + 1` is multiplicative for negacyclic products
(`evalZ_negacyclic`), so the NTT of `a ⋆ b` is the pointwise product of the NTTs
(`ntt_negacyclic`), the NTT is linear mod `q` (`ntt_linear`), and `w'_approx` of Algorithm 8 is
`Σ_s A_s ⋆ z_s - c ⋆ (t1 · 2^d) mod q` coefficientwise (`wApprox_eq_negacyclic`).
`ntt_invNtt` is the other round trip, `NTT(NTT^{-1}(X)) = X`: layer `7 - k` of Algorithm 41
undoes layer `k` of Algorithm 42 up to a factor `2` (`nttStep_invNttStep`).
-/
namespace Dsig.Emit.MlDsa

set_option autoImplicit false

/-- `Σ_{i < n} f i` over `Int`. -/
def sumZ : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumZ n f + f n

/-- Coefficient `j` of `a b mod (X^256 + 1)` over `Z`, for `j < 256`. -/
def negacyclicZ (a b : Nat → Int) (j : Nat) : Int :=
  sumZ 256 fun i => if i ≤ j then a i * b (j - i) else -(a i * b (256 + j - i))

/-! ## Congruence mod `q` over `Int` -/

/-- `x ≡ y (mod q)`. -/
def CongQ (x y : Int) : Prop := (q : Int) ∣ x - y

namespace CongQ

theorem refl (x : Int) : CongQ x x := by
  unfold CongQ; rw [Int.sub_self]; exact Int.dvd_zero _

theorem of_eq {x y : Int} (h : x = y) : CongQ x y := h ▸ refl x

theorem symm {x y : Int} (h : CongQ x y) : CongQ y x := by
  unfold CongQ at *
  have := Int.dvd_neg.mpr h
  rwa [Int.neg_sub] at this

theorem trans {x y z : Int} (h1 : CongQ x y) (h2 : CongQ y z) : CongQ x z := by
  unfold CongQ at *
  have := Int.dvd_add h1 h2
  rwa [show x - y + (y - z) = x - z by omega] at this

theorem add {a b c d : Int} (h1 : CongQ a b) (h2 : CongQ c d) : CongQ (a + c) (b + d) := by
  unfold CongQ at *
  have := Int.dvd_add h1 h2
  rwa [show a - b + (c - d) = a + c - (b + d) by omega] at this

theorem sub {a b c d : Int} (h1 : CongQ a b) (h2 : CongQ c d) : CongQ (a - c) (b - d) := by
  unfold CongQ at *
  have := Int.dvd_sub h1 h2
  rwa [show a - b - (c - d) = a - c - (b - d) by omega] at this

theorem neg {a b : Int} (h : CongQ a b) : CongQ (-a) (-b) := by
  unfold CongQ at *
  rw [show -a - -b = -(a - b) by omega]
  exact Int.dvd_neg.mpr h

theorem mul {a b c d : Int} (h1 : CongQ a b) (h2 : CongQ c d) : CongQ (a * c) (b * d) := by
  unfold CongQ at *
  rw [show a * c - b * d = (a - b) * c + b * (c - d) by grind]
  exact Int.dvd_add (Int.dvd_trans h1 (Int.dvd_mul_right _ _))
    (Int.dvd_trans h2 (Int.dvd_mul_left _ _))

theorem pow {a b : Int} (h : CongQ a b) : ∀ n : Nat, CongQ (a ^ n) (b ^ n)
  | 0 => by rw [Int.pow_zero, Int.pow_zero]; exact refl _
  | n + 1 => by rw [Int.pow_succ, Int.pow_succ]; exact mul (pow h n) h

theorem q_zero : CongQ (q : Int) 0 := by
  unfold CongQ; rw [Int.sub_zero]; exact Int.dvd_refl _

theorem emod (x : Int) : CongQ (x % (q : Int)) x := by
  unfold CongQ
  rw [Int.emod_def, show x - (q : Int) * (x / q) - x = -((q : Int) * (x / q)) by omega]
  exact Int.dvd_neg.mpr (Int.dvd_mul_right _ _)

theorem natCast_mod (n : Nat) : CongQ ((n % q : Nat) : Int) n := by
  rw [Int.natCast_emod]; exact emod _

theorem toNat_emod (x : Int) : CongQ (((x % (q : Int)).toNat : Nat) : Int) x := by
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]; exact emod _

theorem natCast_sub_of_le {z : Nat} (h : z ≤ q) : CongQ ((q - z : Nat) : Int) (-(z : Int)) := by
  rw [Int.ofNat_sub h]
  exact (sub q_zero (refl _)).trans (of_eq (by omega))

theorem natCast_sub_mod (a : Nat) : CongQ ((q - a % q : Nat) : Int) (-(a : Int)) :=
  (natCast_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ q_pos))).trans (neg (natCast_mod a))

/-- On naturals, the congruence is equality of residues. -/
theorem nat_iff (a b : Nat) : CongQ a b ↔ a % q = b % q := by
  unfold CongQ
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.natCast_emod,
    ← Int.natCast_emod]
  exact Int.ofNat_inj

theorem eq_of_lt {a b : Nat} (h : CongQ a b) (ha : a < q) (hb : b < q) : a = b := by
  have := (nat_iff a b).mp h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

end CongQ

/-! ## Finite sums -/

theorem sumZ_ext {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumZ n f = sumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumZ]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumZ_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → CongQ (f i) (g i)) :
    CongQ (sumZ n f) (sumZ n g) := by
  induction n with
  | zero => exact CongQ.refl _
  | succ n ih => exact CongQ.add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem sumZ_add (n : Nat) (f g : Nat → Int) :
    sumZ n (fun i => f i + g i) = sumZ n f + sumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumZ]; rw [ih]; omega

theorem sumZ_sub (n : Nat) (f g : Nat → Int) :
    sumZ n (fun i => f i - g i) = sumZ n f - sumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumZ]; rw [ih]; omega

theorem sumZ_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumZ n (fun i => c * f i) = c * sumZ n f := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => simp only [sumZ]; rw [ih, Int.mul_add]

theorem sumZ_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumZ n (fun i => f i * c) = sumZ n f * c := by
  rw [Int.mul_comm, ← sumZ_mul_left]
  exact sumZ_ext fun i _ => Int.mul_comm _ _

theorem sumZ_append (m n : Nat) (f : Nat → Int) :
    sumZ (m + n) f = sumZ m f + sumZ n (fun i => f (m + i)) := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => rw [← Nat.add_assoc]; simp only [sumZ]; rw [ih]; omega

theorem sumZ_split (n m : Nat) (h : m ≤ n) (f : Nat → Int) :
    sumZ n f = sumZ m f + sumZ (n - m) (fun i => f (m + i)) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  rw [sumZ_append, show m + d - m = d by omega]

theorem sumZ_two (n : Nat) (f : Nat → Int) :
    sumZ (2 * n) f = sumZ n f + sumZ n (fun i => f (n + i)) := by
  rw [Nat.two_mul]; exact sumZ_append n n f

theorem sumZ_one (f : Nat → Int) : sumZ 1 f = f 0 := by simp [sumZ]

theorem sumZ_comm (n m : Nat) (g : Nat → Nat → Int) :
    sumZ n (fun i => sumZ m (fun j => g i j)) = sumZ m (fun j => sumZ n (fun i => g i j)) := by
  induction n with
  | zero =>
    simp only [sumZ]
    induction m with
    | zero => rfl
    | succ m ih => simp only [sumZ]; rw [← ih]; omega
  | succ n ih => simp only [sumZ]; rw [ih, ← sumZ_add]

theorem sumRange_cast (n : Nat) (f : Nat → Nat) :
    ((sumRange n f : Nat) : Int) = sumZ n fun i => (f i : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      sumZ] at ih ⊢
    rw [Int.natCast_add, ih]

/-! ## Evaluation -/

/-- `Σ_{i < 256} f i · w^i`: the polynomial with coefficients `f` evaluated at `w`. -/
def evalZ (f : Nat → Int) (w : Int) : Int := sumZ 256 fun i => f i * w ^ i

theorem evalZ_congr {f g : Nat → Int} (w : Int) (h : ∀ i, i < 256 → CongQ (f i) (g i)) :
    CongQ (evalZ f w) (evalZ g w) :=
  sumZ_congr fun i hi => CongQ.mul (h i hi) (CongQ.refl _)

/-- Evaluation at a root of `X^256 + 1` takes the negacyclic product to the product. -/
theorem evalZ_negacyclic (a b : Nat → Int) (w : Int) (hw : CongQ (w ^ 256) (-1)) :
    CongQ (evalZ (negacyclicZ a b) w) (evalZ a w * evalZ b w) := by
  have lhs : evalZ (negacyclicZ a b) w = sumZ 256 fun i => sumZ 256 fun j =>
      (if i ≤ j then a i * b (j - i) else -(a i * b (256 + j - i))) * w ^ j := by
    unfold evalZ negacyclicZ
    rw [sumZ_comm]
    exact sumZ_ext fun j _ => (sumZ_mul_right _ _ _).symm
  have rhs : evalZ a w * evalZ b w =
      sumZ 256 fun i => sumZ 256 fun m => a i * w ^ i * (b m * w ^ m) := by
    unfold evalZ
    rw [← sumZ_mul_right]
    exact sumZ_ext fun i _ => (sumZ_mul_left _ _ _).symm
  rw [lhs, rhs]
  refine sumZ_congr fun i hi => ?_
  rw [sumZ_split 256 i (by omega), sumZ_split 256 (256 - i) (by omega),
    show 256 - (256 - i) = i by omega, Int.add_comm (sumZ (256 - i) _)]
  refine CongQ.add (sumZ_congr fun v hv => ?_) (CongQ.of_eq (sumZ_ext fun u _ => ?_))
  · -- the wrapped terms: `w^(256 + v) ≡ -w^v`
    rw [ite_eq_right (by omega), show 256 + v - i = 256 - i + v by omega]
    have hp : w ^ i * w ^ (256 - i + v) = w ^ 256 * w ^ v := by
      rw [← Int.pow_add, ← Int.pow_add, show i + (256 - i + v) = 256 + v by omega]
    have e : a i * w ^ i * (b (256 - i + v) * w ^ (256 - i + v)) =
        a i * b (256 - i + v) * (w ^ 256 * w ^ v) := by
      rw [← hp]; ac_rfl
    rw [e]
    refine CongQ.trans ?_ (CongQ.mul (CongQ.refl _) (CongQ.mul hw (CongQ.refl _))).symm
    exact CongQ.of_eq (by grind)
  · rw [ite_eq_left (by omega), show i + u - i = u by omega, Int.pow_add]
    grind

/-! ## The roots -/

/-- The root of `X^256 + 1` at which coefficient `k` of `NTT(a)` evaluates `a`. -/
def rootOf (k : Nat) : Nat := if k % 2 = 0 then zeta (128 + k / 2) else q - zeta (128 + k / 2)

set_option maxRecDepth 40000 in
/-- `ω_k^(L/2) ≡ ±ζ` for the zeta `ζ` that splits the block of length `L` containing `k` at
    layer `l`, with sign `+` on the lower half. -/
theorem root_pow : ∀ l, l < 8 → ∀ k, k < 256 → rootOf k ^ (128 >>> l) % q =
    if k % (2 * (128 >>> l)) < 128 >>> l then zeta (2 ^ l + k / (2 * (128 >>> l)))
    else q - zeta (2 ^ l + k / (2 * (128 >>> l))) := by decide

set_option maxRecDepth 20000 in
theorem root_pow_256 : ∀ k, k < 256 → rootOf k ^ 256 % q = q - 1 := by decide

theorem root_pow_lo (l : Nat) (hl : l < 8) (k : Nat) (hk : k < 256)
    (h : k % (2 * (128 >>> l)) < 128 >>> l) :
    CongQ ((rootOf k : Int) ^ (128 >>> l)) (zeta (2 ^ l + k / (2 * (128 >>> l)))) := by
  have e := root_pow l hl k hk
  rw [ite_eq_left h] at e
  rw [← Int.natCast_pow, ← e]
  exact (CongQ.natCast_mod _).symm

theorem root_pow_hi (l : Nat) (hl : l < 8) (k : Nat) (hk : k < 256)
    (h : ¬ k % (2 * (128 >>> l)) < 128 >>> l) :
    CongQ ((rootOf k : Int) ^ (128 >>> l)) (-(zeta (2 ^ l + k / (2 * (128 >>> l))) : Int)) := by
  have e := root_pow l hl k hk
  rw [ite_eq_right h] at e
  rw [← Int.natCast_pow]
  exact (CongQ.natCast_mod _).symm.trans (e ▸ CongQ.natCast_sub_of_le (Nat.le_of_lt (zeta_lt _)))

/-- Each `ω_k` is a root of `X^256 + 1` mod `q`. -/
theorem rootOf_pow_256 (k : Nat) (hk : k < 256) : CongQ ((rootOf k : Int) ^ 256) (-1) := by
  rw [← Int.natCast_pow]
  refine (CongQ.natCast_mod _).symm.trans ?_
  rw [root_pow_256 k hk]
  exact CongQ.natCast_sub_of_le (by decide)

/-! ## One forward layer as a congruence -/

theorem layer_consts : ∀ l, l < 8 → 256 >>> l = 2 * (128 >>> l) ∧ 256 >>> (l + 1) = 128 >>> l ∧
    0 < 128 >>> l ∧ 2 * (128 >>> l) * 2 ^ l = 256 := by decide

theorem block_lt {L M b t : Nat} (hLM : 2 * L * M = 256) (hb : b < M) (ht : t < 2 * L) :
    2 * L * b + t < 256 := by
  have := Nat.mul_le_mul_left (2 * L) (show b + 1 ≤ M by omega)
  rw [Nat.mul_succ] at this
  omega

/-- The block of length `L` containing `k` starts at the block of length `2 L` containing `k`,
    or `L` after it. -/
theorem half_block {L k : Nat} (hL : 0 < L) :
    L * (k / L) = 2 * L * (k / (2 * L)) + (if k % (2 * L) < L then 0 else L) := by
  have hk := Nat.div_add_mod k (2 * L)
  have hr := Nat.mod_lt k (show 0 < 2 * L by omega)
  generalize k / (2 * L) = b at hk
  generalize k % (2 * L) = r at hk hr ⊢
  subst hk
  rw [show 2 * L * b + r = L * (2 * b) + r by rw [Nat.mul_comm 2 L, Nat.mul_assoc],
    Nat.mul_add_div hL]
  split
  · rename_i h
    rw [Nat.div_eq_of_lt h, Nat.add_zero, Nat.add_zero, Nat.mul_comm 2 L, Nat.mul_assoc]
  · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega), Nat.mul_add, Nat.mul_one,
      Nat.mul_comm 2 L, Nat.mul_assoc]

theorem nttStep_lo_cong (l L : Nat) (hL : 128 >>> l = L) (hpos : 0 < L) (F : Nat → Nat)
    (b t : Nat) (ht : t < L) :
    CongQ (nttStep l F (2 * L * b + t))
      ((F (2 * L * b + t) : Int) + (zeta (2 ^ l + b) : Int) * F (2 * L * b + t + L)) := by
  have hm : (2 * L * b + t) % (2 * L) = t := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hd : (2 * L * b + t) / (2 * L) = b := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  rw [nttStep_lo l F _ (by rw [hL, hm]; exact ht), hL, hd]
  exact (CongQ.natCast_mod _).trans (CongQ.of_eq (by push_cast; rfl))

theorem nttStep_hi_cong (l L : Nat) (hL : 128 >>> l = L) (hpos : 0 < L) (F : Nat → Nat)
    (b t : Nat) (ht : t < L) :
    CongQ (nttStep l F (2 * L * b + (L + t)))
      ((F (2 * L * b + t) : Int) - (zeta (2 ^ l + b) : Int) * F (2 * L * b + (L + t))) := by
  have hm : (2 * L * b + (L + t)) % (2 * L) = L + t := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hd : (2 * L * b + (L + t)) / (2 * L) = b := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  rw [nttStep_hi l F _ (by rw [hL, hm]; omega), hL, hd,
    show 2 * L * b + (L + t) - L = 2 * L * b + t by omega]
  refine (CongQ.natCast_mod _).trans ?_
  rw [Int.natCast_add]
  refine (CongQ.add (CongQ.refl _) (CongQ.natCast_sub_mod _)).trans (CongQ.of_eq ?_)
  push_cast; omega

/-- `(x + z y) ω ≡ x ω + y (u ω)` when `u ≡ z`: one half of a butterfly, evaluated. -/
theorem butterfly_eval (x y z u ω : Int) (h : CongQ u z) :
    CongQ ((x + z * y) * ω) (x * ω + y * (u * ω)) := by
  refine (CongQ.of_eq (by grind : (x + z * y) * ω = x * ω + y * (z * ω))).trans ?_
  exact CongQ.add (CongQ.refl _) (CongQ.mul (CongQ.refl _) (CongQ.mul h (CongQ.refl _))).symm

/-- One layer, evaluated at `ω_k`: the half block containing `k` after layer `l` evaluates like
    the whole block before it. -/
theorem layer_eval (l : Nat) (hl : l < 8) (F G : Nat → Nat)
    (hG : ∀ p, p < 256 → G p = nttStep l F p) (k : Nat) (hk : k < 256) :
    CongQ (sumZ (128 >>> l) fun t => (G ((128 >>> l) * (k / (128 >>> l)) + t) : Int) *
        (rootOf k : Int) ^ t)
      (sumZ (2 * (128 >>> l)) fun t => (F (2 * (128 >>> l) * (k / (2 * (128 >>> l))) + t) : Int) *
        (rootOf k : Int) ^ t) := by
  obtain ⟨-, -, hpos, hLM⟩ := layer_consts l hl
  have hb := blk_lt hpos hLM hk
  have hhb := half_block (k := k) hpos
  by_cases hr : k % (2 * (128 >>> l)) < 128 >>> l
  · have hω := root_pow_lo l hl k hk hr
    rw [ite_eq_left hr, Nat.add_zero] at hhb
    rw [hhb]
    generalize hL : 128 >>> l = L at *
    generalize k / (2 * L) = b at *
    rw [sumZ_two, ← sumZ_add]
    refine sumZ_congr fun t ht => ?_
    rw [hG _ (block_lt hLM hb (by omega)), Int.pow_add]
    refine (CongQ.mul (nttStep_lo_cong l L hL hpos F b t ht) (CongQ.refl _)).trans ?_
    rw [show 2 * L * b + t + L = 2 * L * b + (L + t) by omega]
    exact butterfly_eval _ _ _ _ _ hω
  · have hω := root_pow_hi l hl k hk hr
    rw [ite_eq_right hr] at hhb
    rw [hhb]
    generalize hL : 128 >>> l = L at *
    generalize k / (2 * L) = b at *
    rw [sumZ_two, ← sumZ_add]
    refine sumZ_congr fun t ht => ?_
    rw [Nat.add_assoc, hG _ (block_lt hLM hb (by omega)), Int.pow_add]
    refine (CongQ.mul (nttStep_hi_cong l L hL hpos F b t ht) (CongQ.refl _)).trans ?_
    rw [Int.sub_eq_add_neg, ← Int.neg_mul]
    exact butterfly_eval _ _ _ _ _ hω

/-- **The Cooley-Tukey invariant.** After `l` layers, the block of length `256 >>> l` containing
    `k` evaluates at `ω_k` to `a(ω_k)`. -/
theorem nttUpTo_eval (a : Poly) (k : Nat) (hk : k < 256) : ∀ l, l ≤ 8 →
    CongQ (sumZ (256 >>> l) fun t =>
        ((nttUpTo l a).getD ((256 >>> l) * (k / (256 >>> l)) + t) 0 : Int) * (rootOf k : Int) ^ t)
      (evalZ (fun i => (a.getD i 0 : Int)) (rootOf k))
  | 0, _ => by
    apply CongQ.of_eq
    simp only [Nat.shiftRight_zero, Nat.div_eq_of_lt hk, Nat.mul_zero, Nat.zero_add, nttUpTo,
      evalZ]
  | l + 1, hl => by
    have ih := nttUpTo_eval a k hk l (by omega)
    obtain ⟨h1, h2, -, -⟩ := layer_consts l (by omega)
    rw [h1] at ih
    rw [h2]
    refine CongQ.trans ?_ ih
    refine layer_eval l (by omega) (fun i => (nttUpTo l a).getD i 0)
      (fun i => (nttUpTo (l + 1) a).getD i 0) (fun p hp => ?_) k hk
    simp only [nttUpTo, nttLayer]
    rw [tab_getD _ hp]

/-- **The NTT evaluates at the roots of `X^256 + 1`.** Coefficient `k` of `NTT(a)` is
    `a(ω_k) mod q`. -/
theorem ntt_eval (a : Poly) (k : Nat) (hk : k < 256) :
    CongQ ((ntt a).getD k 0) (evalZ (fun i => (a.getD i 0 : Int)) (rootOf k)) := by
  have h := nttUpTo_eval a k hk 8 (Nat.le_refl _)
  rw [show (256 >>> 8 : Nat) = 1 from rfl, sumZ_one, Nat.div_one, Nat.one_mul, Nat.add_zero,
    Int.pow_zero, Int.mul_one] at h
  exact h

theorem ntt_tabNat_eval (f : Nat → Nat) (k : Nat) (hk : k < 256) :
    CongQ ((ntt (tab f)).getD k 0) (evalZ (fun i => (f i : Int)) (rootOf k)) :=
  (ntt_eval _ k hk).trans (CongQ.of_eq (sumZ_ext fun i hi => by dsimp only; rw [tab_getD _ hi]))

theorem ntt_tab_eval (f : Nat → Int) (k : Nat) (hk : k < 256) :
    CongQ ((ntt (tab fun j => (f j % (q : Int)).toNat)).getD k 0) (evalZ f (rootOf k)) :=
  (ntt_tabNat_eval _ k hk).trans (evalZ_congr _ fun _ _ => CongQ.toNat_emod _)

/-! ## Linearity and multiplicativity -/

/-- **The NTT is linear mod `q`.** -/
theorem ntt_linear (c d : Int) (f g : Nat → Int) (k : Nat) (hk : k < 256) :
    CongQ ((ntt (tab fun j => ((c * f j + d * g j) % (q : Int)).toNat)).getD k 0)
      (c * (ntt (tab fun j => (f j % (q : Int)).toNat)).getD k 0 +
        d * (ntt (tab fun j => (g j % (q : Int)).toNat)).getD k 0) := by
  refine (ntt_tab_eval _ k hk).trans ?_
  refine CongQ.trans (CongQ.of_eq ?_)
    (CongQ.add (CongQ.mul (CongQ.refl c) (ntt_tab_eval f k hk).symm)
      (CongQ.mul (CongQ.refl d) (ntt_tab_eval g k hk).symm))
  unfold evalZ
  rw [← sumZ_mul_left, ← sumZ_mul_left, ← sumZ_add]
  exact sumZ_ext fun i _ => by grind

/-- `NTT(f + g) = NTT(f) + NTT(g)` on residues. -/
theorem ntt_add_mod (f g : Nat → Nat) (k : Nat) (hk : k < 256) :
    (ntt (tab fun j => (f j + g j) % q)).getD k 0 % q =
      ((ntt (tab f)).getD k 0 + (ntt (tab g)).getD k 0) % q := by
  refine (CongQ.nat_iff _ _).mp ((ntt_tabNat_eval _ k hk).trans ?_)
  refine CongQ.trans ?_ (CongQ.of_eq (Int.natCast_add _ _)).symm
  refine CongQ.trans ?_ (CongQ.add (ntt_tabNat_eval f k hk) (ntt_tabNat_eval g k hk)).symm
  refine (evalZ_congr _ fun i _ => CongQ.natCast_mod _).trans (CongQ.of_eq ?_)
  unfold evalZ
  rw [← sumZ_add]
  exact sumZ_ext fun i _ => by push_cast; grind

/-- **The NTT turns negacyclic products into pointwise products.** -/
theorem ntt_negacyclic (a b : Nat → Int) (k : Nat) (hk : k < 256) :
    (ntt (tab fun j => (negacyclicZ a b j % (q : Int)).toNat)).getD k 0 % q =
      (ntt (tab fun j => (a j % (q : Int)).toNat)).getD k 0 *
        (ntt (tab fun j => (b j % (q : Int)).toNat)).getD k 0 % q := by
  refine (CongQ.nat_iff _ _).mp ((ntt_tab_eval _ k hk).trans ?_)
  rw [Int.natCast_mul]
  exact (evalZ_negacyclic a b _ (rootOf_pow_256 k hk)).trans
    (CongQ.mul (ntt_tab_eval a k hk).symm (ntt_tab_eval b k hk).symm)

/-! ## `w'_approx` without the NTT -/

theorem zHat_getD (g : Nat → Poly) {s : Nat} (hs : s < lCols) :
    ((Array.range lCols).map g).getD s #[] = g s := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, ite_eq_left hs]; rfl

/-- **Algorithm 8 step 9 without the NTT.** Row `r` of `w'_approx` is
    `Σ_s A_rs ⋆ z_s - c ⋆ (t1_r · 2^d) mod q`, for any coefficient-form `A_rs` whose NTT is
    `A_hat_rs` mod `q`. -/
theorem wApprox_eq_negacyclic (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (c : Poly)
    (z : Nat → Nat → Int) (r : Nat) (A : Nat → Nat → Nat)
    (hA : ∀ s, s < lCols → ∀ k, k < 256 → (ntt (tab (A s))).getD k 0 % q = aHat r s k % q)
    (j : Nat) (hj : j < 256) :
    (wApprox aHat t1 c z r).getD j 0 =
      ((sumZ lCols (fun s => negacyclicZ (fun i => (A s i : Int)) (z s) j)
        - negacyclicZ (fun i => ((c.getD i 0 : Nat) : Int)) (fun i => ((t1 r i * 2 ^ dBits : Nat) : Int)) j)
        % (q : Int)).toNat := by
  let W : Nat → Int := fun j =>
    sumZ lCols (fun s => negacyclicZ (fun i => (A s i : Int)) (z s) j)
      - negacyclicZ (fun i => ((c.getD i 0 : Nat) : Int))
          (fun i => ((t1 r i * 2 ^ dBits : Nat) : Int)) j
  let zHat := (Array.range lCols).map fun s => ntt (tab fun j => zModQ (z s j))
  let X : Poly := tab <| wHatCoeff aHat (fun s j => (zHat.getD s #[]).getD j 0)
    (fun j => (ntt c).getD j 0)
    (fun j => (ntt (tab fun j => t1 r j * 2 ^ dBits % q)).getD j 0) r
  have hw : ∀ j, j < 256 → (tab fun j => (W j % (q : Int)).toNat).getD j 0 < q := by
    intro j hj
    rw [tab_getD _ hj]
    have h0 := Int.emod_nonneg (W j) (show (q : Int) ≠ 0 by decide)
    have h1 := Int.emod_lt_of_pos (W j) (show (0 : Int) < q by decide)
    omega
  have hX : ∀ k, k < 256 →
      (ntt (tab fun j => (W j % (q : Int)).toNat)).getD k 0 % q = X.getD k 0 % q := by
    intro k hk
    refine (CongQ.nat_iff _ _).mp ((ntt_tab_eval W k hk).trans ?_)
    rw [tab_getD _ hk]
    unfold wHatCoeff
    refine CongQ.trans ?_ (CongQ.natCast_mod _).symm
    rw [Int.natCast_add, sumRange_cast]
    refine CongQ.trans ?_ (CongQ.add (CongQ.refl _) (CongQ.natCast_sub_mod _)).symm
    rw [← Int.sub_eq_add_neg, Int.natCast_mul]
    -- split the evaluation of `W` into the products
    have split : evalZ W (rootOf k) =
        sumZ lCols (fun s => evalZ (negacyclicZ (fun i => (A s i : Int)) (z s)) (rootOf k)) -
          evalZ (negacyclicZ (fun i => ((c.getD i 0 : Nat) : Int))
            (fun i => ((t1 r i * 2 ^ dBits : Nat) : Int))) (rootOf k) := by
      unfold evalZ
      rw [sumZ_comm, ← sumZ_sub]
      exact sumZ_ext fun i _ => by rw [sumZ_mul_right, Int.sub_mul]
    rw [split]
    have hroot := rootOf_pow_256 k hk
    refine CongQ.sub (sumZ_congr fun s hs => ?_) ?_
    · rw [Int.natCast_mul]
      refine (evalZ_negacyclic _ _ _ hroot).trans (CongQ.mul ?_ ?_)
      · refine ((ntt_tabNat_eval (A s) k hk).symm.trans ?_)
        exact (CongQ.nat_iff _ _).mpr (hA s hs k hk)
      · have e := zHat_getD (fun s => ntt (tab fun j => zModQ (z s j))) hs
        refine (ntt_tab_eval (z s) k hk).symm.trans (CongQ.of_eq ?_)
        exact congrArg (fun P : Poly => ((P.getD k 0 : Nat) : Int)) e.symm
    · refine (evalZ_negacyclic _ _ _ hroot).trans (CongQ.mul (ntt_eval c k hk).symm ?_)
      refine (evalZ_congr _ fun i _ => (CongQ.natCast_mod _).symm).trans ?_
      exact (ntt_tabNat_eval _ k hk).symm
  have key := ntt_eq_imp (tab fun j => (W j % (q : Int)).toNat) X hw hX j hj
  rw [tab_getD _ hj] at key
  exact key.symm

/-! ## `NTT ∘ NTT^{-1} = id` -/

/-- Algorithm 41 layer `l` as a congruence, on both halves. -/
theorem nttStep_cong (l : Nat) (f : Nat → Nat) (j : Nat) :
    CongQ (nttStep l f j)
      (if j % (2 * (128 >>> l)) < 128 >>> l then
        (f j : Int) + zeta (2 ^ l + j / (2 * (128 >>> l))) * f (j + (128 >>> l))
      else (f (j - (128 >>> l)) : Int) - zeta (2 ^ l + j / (2 * (128 >>> l))) * f j) := by
  by_cases hr : j % (2 * (128 >>> l)) < 128 >>> l
  · rw [nttStep_lo l f j hr, ite_eq_left hr]
    exact (CongQ.natCast_mod _).trans (CongQ.of_eq (by push_cast; rfl))
  · rw [nttStep_hi l f j hr, ite_eq_right hr]
    refine (CongQ.natCast_mod _).trans ?_
    rw [Int.natCast_add]
    refine (CongQ.add (CongQ.refl _) (CongQ.natCast_sub_mod _)).trans (CongQ.of_eq ?_)
    push_cast; omega

theorem nttStep_scale (l : Nat) (c : Nat) (f : Nat → Nat) (j : Nat) :
    CongQ (nttStep l (fun i => c * f i % q) j) (c * nttStep l f j) := by
  refine (nttStep_cong l _ j).trans ?_
  refine CongQ.trans ?_ (CongQ.mul (CongQ.refl c) (nttStep_cong l f j)).symm
  split
  · refine (CongQ.add (CongQ.natCast_mod _)
      (CongQ.mul (CongQ.refl _) (CongQ.natCast_mod _))).trans (CongQ.of_eq ?_)
    push_cast; grind
  · refine (CongQ.sub (CongQ.natCast_mod _)
      (CongQ.mul (CongQ.refl _) (CongQ.natCast_mod _))).trans (CongQ.of_eq ?_)
    push_cast; grind

/-- The inverse butterfly as a congruence: `(q - z') (a + (q - b)) ≡ -z' (a - b)`. -/
theorem invBf_cong (z a b : Nat) (hz : z ≤ q) :
    CongQ (((q - z) * ((a + (q - b % q)) % q) % q : Nat) : Int) (-(z : Int) * (a - b)) := by
  refine (CongQ.natCast_mod _).trans ?_
  rw [Int.natCast_mul]
  refine CongQ.mul (CongQ.natCast_sub_of_le hz) ((CongQ.natCast_mod _).trans ?_)
  rw [Int.natCast_add]
  exact (CongQ.add (CongQ.refl _) (CongQ.natCast_sub_mod _)).trans (CongQ.of_eq (by omega))

/-- **The forward-after-inverse butterfly identity.** Layer `7 - k` of Algorithm 41 after
    layer `k` of Algorithm 42 doubles every coefficient. -/
theorem nttStep_invNttStep (k : Nat) (hk : k < 8) (g : Nat → Nat) (j : Nat) (hj : j < 256) :
    CongQ (nttStep (7 - k) (invNttStep k g) j) (2 * (g j : Int)) := by
  have hL := layer_len k hk
  have hLM := layer_LM k hk
  have hpos := layer_len_pos k hk
  have hinv := layer_inv_idx k hk
  have hpair := zeta_pair k hk
  generalize hlen : 1 <<< k = len at hL hLM hpos hinv
  generalize hM : 2 ^ (7 - k) = M at hLM hinv hpair
  have hb := blk_lt hpos hLM hj
  -- `ζ' ζ ≡ -1` for the two zetas of the block
  have hzz : CongQ ((zeta (2 * M - 1 - j / (2 * len)) : Int) * zeta (2 ^ (7 - k) + j / (2 * len)))
      (-1) := by
    rw [hM, ← Int.natCast_mul]
    refine (CongQ.natCast_mod _).symm.trans ?_
    rw [hpair _ hb]
    exact CongQ.natCast_sub_of_le (by decide)
  have key : ∀ x y : Int, CongQ ((zeta (2 ^ (7 - k) + j / (2 * len)) : Int) *
      (-(zeta (2 * M - 1 - j / (2 * len)) : Int) * (x - y))) (x - y) := by
    intro x y
    refine (CongQ.of_eq (by grind)).trans
      ((CongQ.mul (CongQ.neg hzz) (CongQ.refl (x - y))).trans (CongQ.of_eq (by omega)))
  refine (nttStep_cong _ _ j).trans ?_
  rw [hL]
  by_cases hr : j % (2 * len) < len
  · obtain ⟨h1, h2⟩ := idx_lo hpos hr
    rw [ite_eq_left hr]
    have e1 : invNttStep k g j = (g j + g (j + len)) % q := by
      rw [invNttStep_lo _ _ _ (by rw [hlen]; exact hr), hlen]
    have e2 : invNttStep k g (j + len) = (q - zeta (2 * M - 1 - j / (2 * len))) *
        ((g j + (q - g (j + len) % q)) % q) % q := by
      rw [invNttStep_hi _ _ _ (by rw [hlen, h1]; omega), hlen, hinv, h2,
        show j + len - len = j by omega]
    rw [e1, e2]
    refine (CongQ.add (CongQ.natCast_mod _) (CongQ.mul (CongQ.refl _)
      (invBf_cong _ _ _ (Nat.le_of_lt (zeta_lt _))))).trans ?_
    refine (CongQ.add (CongQ.refl _) (key _ _)).trans (CongQ.of_eq ?_)
    push_cast; omega
  · obtain ⟨h1, h2, h3⟩ := idx_hi (j := j) hpos (by omega)
    have hm := Nat.mod_lt j (show 0 < 2 * len by omega)
    rw [ite_eq_right hr]
    have e1 : invNttStep k g (j - len) = (g (j - len) + g j) % q := by
      rw [invNttStep_lo _ _ _ (by rw [hlen, h1]; omega), hlen, show j - len + len = j by omega]
    have e2 : invNttStep k g j = (q - zeta (2 * M - 1 - j / (2 * len))) *
        ((g (j - len) + (q - g j % q)) % q) % q := by
      rw [invNttStep_hi _ _ _ (by rw [hlen]; exact hr), hlen, hinv]
    rw [e1, e2]
    refine (CongQ.sub (CongQ.natCast_mod _) (CongQ.mul (CongQ.refl _)
      (invBf_cong _ _ _ (Nat.le_of_lt (zeta_lt _))))).trans ?_
    refine (CongQ.sub (CongQ.refl _) (key _ _)).trans (CongQ.of_eq ?_)
    push_cast; omega

theorem nttUpTo_invNtt (X : Poly) : ∀ l, l ≤ 8 → ∀ j, j < 256 →
    CongQ ((nttUpTo l (invNtt X)).getD j 0)
      (2 ^ l * 8347681 * ((invNttUpTo (8 - l) X).getD j 0 : Int))
  | 0, _, j, hj => by
    show CongQ (((tab fun j => 8347681 * (invNttUpTo 8 X).getD j 0 % q).getD j 0 : Nat) : Int)
      (2 ^ 0 * 8347681 * ((invNttUpTo (8 - 0) X).getD j 0 : Int))
    rw [tab_getD _ hj]
    refine (CongQ.natCast_mod _).trans (CongQ.of_eq ?_)
    rw [Int.natCast_mul, Int.pow_zero, Int.one_mul]; rfl
  | l + 1, hl, j, hj => by
    have ih := nttUpTo_invNtt X l (by omega)
    simp only [nttUpTo, nttLayer]
    rw [tab_getD _ hj]
    -- the previous layer is `2^l s` times the inverse layer `7 - l`
    have e1 : nttStep l (fun i => (nttUpTo l (invNtt X)).getD i 0) j =
        nttStep l (fun i => 2 ^ l * 8347681 * (invNttUpTo (8 - l) X).getD i 0 % q) j := by
      refine nttStep_congr l (by omega) _ _ (fun i hi => ?_) j hj
      rw [Nat.mod_mod]
      refine (CongQ.nat_iff _ _).mp ((ih i hi).trans ?_)
      refine CongQ.of_eq ?_
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]; rfl
    have e2 : nttStep l (fun i => (invNttUpTo (8 - l) X).getD i 0) j =
        nttStep (7 - (7 - l)) (invNttStep (7 - l) fun i => (invNttUpTo (7 - l) X).getD i 0) j := by
      rw [show 7 - (7 - l) = l by omega]
      refine nttStep_congr l (by omega) _ _ (fun i hi => ?_) j hj
      rw [show 8 - l = (7 - l) + 1 by omega]
      simp only [invNttUpTo, invNttLayer]
      rw [tab_getD _ hi]
    rw [e1]
    refine (nttStep_scale l (2 ^ l * 8347681) _ j).trans ?_
    rw [e2]
    refine (CongQ.mul (CongQ.refl _) (nttStep_invNttStep (7 - l) (by omega) _ j hj)).trans
      (CongQ.of_eq ?_)
    rw [show 8 - (l + 1) = 7 - l by omega, Int.natCast_mul, Int.natCast_pow, Int.pow_succ]
    generalize ((invNttUpTo (7 - l) X).getD j 0 : Int) = x
    generalize (2 : Int) ^ l = y
    grind

/-- **`NTT(NTT^{-1}(X)) = X`** for `X` with coefficients in `[0, q)`. -/
theorem ntt_invNtt (X : Poly) (hX : ∀ j, j < 256 → X.getD j 0 < q) (k : Nat) (hk : k < 256) :
    (ntt (invNtt X)).getD k 0 = X.getD k 0 := by
  refine CongQ.eq_of_lt ?_ (nttUpTo_lt _ 8 k (by decide)) (hX k hk)
  refine (nttUpTo_invNtt X 8 (Nat.le_refl _) k hk).trans ?_
  simp only [Nat.sub_self, invNttUpTo]
  refine (CongQ.mul (CongQ.of_eq (by decide : (2 ^ 8 * 8347681 : Int) = 1 + q * 255))
    (CongQ.refl _)).trans ?_
  refine CongQ.trans (CongQ.mul (CongQ.add (CongQ.refl 1)
    (CongQ.mul CongQ.q_zero (CongQ.refl _))) (CongQ.refl _)) (CongQ.of_eq ?_)
  simp

/-! ## A concrete instance -/

/-- `A = NTT^{-1}(A_hat)` for a pattern `A_hat`, a sparse `c`, small `z`: both sides of
    `wApprox_eq_negacyclic` agree on all 256 coefficients of row `1`. -/
def exampleAHat (r s k : Nat) : Nat := (r * 7919 + s * 104729 + k * k * 31 + 5) % q

/-- `NTT^{-1}(A_hat_{1,s})`, all five columns computed once. -/
def exampleACols : Array Poly := (Array.range lCols).map fun s => invNtt (tab (exampleAHat 1 s))

def exampleC : Poly := tab fun i => if i = 3 then 1 else if i = 200 then q - 1 else 0

def exampleT1 (r j : Nat) : Nat := (j * 37 + r * 11 + 1) % 1024

def exampleZ (s j : Nat) : Int := ((j * 13 + s * 5) % 101 : Nat) - 50

#guard
  let w := wApprox exampleAHat exampleT1 exampleC exampleZ 1
  (List.range 256).all fun j =>
    w.getD j 0 ==
      ((sumZ lCols (fun s => negacyclicZ (fun i => ((exampleACols.getD s #[]).getD i 0 : Int)) (exampleZ s) j)
        - negacyclicZ (fun i => ((exampleC.getD i 0 : Nat) : Int))
            (fun i => ((exampleT1 1 i * 2 ^ dBits : Nat) : Int)) j) % (q : Int)).toNat

#guard (wApprox exampleAHat exampleT1 exampleC exampleZ 1).getD 0 0 != 0

end Dsig.Emit.MlDsa
