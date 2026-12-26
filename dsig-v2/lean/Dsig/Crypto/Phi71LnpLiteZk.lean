import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import Dsig.Crypto.OuterLabHvzk

/-!
# `Dsig.Crypto.Phi71LnpLiteZk` — trace-only binary proof over `Z_p[X]/Phi_71` and its HVZK

Ring `R = Z_p[X]/Phi_71(X)`, `p = 2^61 - 2^54 + 1`, power-basis coefficients `c_0..c_69`. Everything is
proven over `Int` (an `Int` identity implies the identity modulo `p`). Coefficient vectors are
`Nat → Int`; only indices `< 70` (`< 71` for cyclic vectors) are read.

## What is proven

A. Ring layer. `mulPhi71` is the cyclic convolution modulo `X^71 - 1` of the coefficients `0..69`
   followed by `c_k = c'_k - c'_70`; `tr71 c = 71 c_0 - sum_{k<70} c_k`; `conj71` is
   `sigma_{-1} : X ↦ X^70` in coordinates.
   * `phi71_trace_conj_identity`: `Tr(x * sigma_{-1}(y)) = 71 <x, y> - S(x) S(y)`.
   * `conj71_involutive`, `sum70_conj71` (`S(conj y) = S(y) - 71 y_1`), and `conj71_mul`
     (`sigma_{-1}` is multiplicative: proven, via `cycFull_rev` and `cycFull_shift`).
   * `tr71_const` (`Tr(a) = 70 a`), `mulPhi71_const_const`, `mulPhi71_const_left`,
     `tr71_const_negX` (`Tr(a * (-a X)) = a^2`, as `Tr(X) = -1`), `mulPhi71_scale`.
B. Binary chain (unit pair-scales).
   * `binary_chain_identity`: with `E_j = S(b_j)` (`j < m <= 70`) and `e* = S(E)`,
     `sum_j Tr(b_j * 71 conj(b_j)) + Tr(E conj(E)) + Tr(e* * (-e* X)) - 71^2 sum_j S(b_j)
      = 71^2 sum_j sum_i b_{j,i} (b_{j,i} - 1)`; `binary_chain_identity_multi` for several `E`.
   * `binary_of_dvd_noWrap`: bounded entries, no wraparound and `p | sum x_i (x_i - 1)` give
     `x_i ∈ {0, 1}`.
   * `p61_coprime_70_71sq` (kernel `Nat.gcd`), `p61_bezout`, `p61_dvd_cancel`,
     `p61_dvd_cancel_71sq`.
C. First projection, masked, with carries: `masked_lowbits_bijection` (for every `x`,
   `u ↦ bmod (x + u) K` is a bijection of `[-K/2, K/2)`, so `v0` is exactly uniform and
   independent of `x`), `carry_ternary`, `carry_bits`, `projection_rhs_bound`,
   `bits_recompose_range`.
D. Second projection (shifted infinity-norm anti-concentration): `shift_row_exclusive`,
   `shift_row_weight_le_half` (Bin_1 weights `1, 2, 1`), `shift_row_long`, `shift_rows_count`
   and `shift_proj_256`: for every `b` with a coordinate `2T+1`-far from all multiples of `q` and
   every shift `ybar`, the Bin_1 weight of 256-row projections with
   `||Pibar b + ybar mod q||_inf <= T` is at most `2^-256` of the total weight (counting form;
   `rowW` enumerates each row's entries `r ∈ {-1,0,1}^n`, `matW` multiplies independent rows).
E. `box_rejection_exact`: `z = y + v`, `y ∈ [-M, M]`, `|v| <= B`, accept iff `|z| <= M - B`;
   every accepted `z` has exactly one mask preimage and at most `2B` masks are rejected.
F. `slbz_v2_end_to_end_hvzk_simulatable`: over the whole wire transcript
   `(front, ts, tau, v0, tv, zbar, h, w, u, v, z, tail)` — vector components coordinatewise —
   for an honest witness, `real wit coins = sim pub (recode wit coins)` on every accepted real
   coin tuple, and `recode wit` is a bijection (injective and surjective) from accepted real coins
   onto the simulator's coin space. The simulator `simT` reads only `Params`, `PubFns` and its own
   coins. Real formulas: `tau = Tr(g) mod P`, `h = (H(wit) + g) mod P`,
   `v0 = bmod(Pi s + ubar)`, `zbar = Pibar b + ybar`, `w = A y`, `v = (Q(y) + mask) mod P`,
   `z = y + c x`, `tail = F(z)`; the simulator sets `tau = Tr(h) mod P`, `w = A z - c t`,
   `u = solveU(c, z, v)`, `tail = F(z)`.
   `transcripts_independent_of_witness`: two honest witnesses for the same public data give the
   same set of accepted real transcripts. `slbz_v2_hvzk_nonvacuous`: a concrete instance
   (`P = 7`, `K = 2`, small dimensions) with two distinct honest witnesses and inhabited
   accepted real coins, so the hypotheses of Theorem F are satisfiable.

## What is modelled (hypotheses, in `Honest`)

* The hybrid: Module-LWE commitments `ts`, `tv`, the mask `g` behind `h` and the mask of `v` are
  replaced by uniform values modulo `P`. Theorem F is perfect HVZK **in this hybrid**; the
  distance to the real game is the MLWE advantage, which is not treated here.
* The trace character: `Tr(H(wit)) = 0 mod P` for honest witnesses.
* The front end (binary-field part) is simulatable with a bijective coin recoding: hypotheses
  `hfront`, `hfinj`, `hfsurj`, established elsewhere.
* The verifier equation for `u` is an abstract relation `verEq`, with completeness of the honest
  prover (`hcomp`) and unique solvability in `u` for every admissible challenge (`hsolve`).
* Bounds `|Pibar b|_inf <= Bb` and `|c x|_inf <= B` for every admissible challenge `c`.

## What is NOT proven

* Theorem 3 of ePrint 2026/1289 (the modular Johnson–Lindenstrauss bound of the first
  projection, from Gentle [16, Thm 6]); it is cited.
* Module-LWE hardness, and soundness of the OuterLab tail (`tail` is any deterministic `F(z)`).
-/

namespace Dsig.Crypto.Phi71LnpLiteZk

/-! ## Finite sums over `0..n-1` -/

/-- `sumTo n f = f 0 + ... + f (n-1)`. -/
def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_succ (n : Nat) (f : Nat → Int) : sumTo (n + 1) f = sumTo n f + f n := rfl

theorem sumTo_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumTo_add (n : Nat) (f g : Nat → Int) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]; omega

theorem sumTo_sub (n : Nat) (f g : Nat → Int) :
    sumTo n (fun i => f i - g i) = sumTo n f - sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]; omega

theorem sumTo_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumTo n (fun i => c * f i) = c * sumTo n f := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo_succ, sumTo_succ, ih, Int.mul_add]

theorem sumTo_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumTo n (fun i => f i * c) = sumTo n f * c := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo_succ, sumTo_succ, ih, Int.add_mul]

theorem sumTo_const (n : Nat) (c : Int) : sumTo n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo_succ, ih]
    have : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]

theorem sumTo_swap (n m : Nat) (f : Nat → Nat → Int) :
    sumTo n (fun i => sumTo m (fun j => f i j)) = sumTo m (fun j => sumTo n (fun i => f i j)) := by
  induction n with
  | zero =>
    have : sumTo m (fun _ => (0 : Int)) = 0 := by rw [sumTo_const]; simp
    exact this.symm
  | succ n ih =>
    rw [sumTo_succ, ih, ← sumTo_add]
    rfl

theorem sumTo_ite_eq (n k : Nat) (a : Int) :
    sumTo n (fun j => if j = k then a else 0) = if k < n then a else 0 := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo_succ, ih]
    by_cases h1 : k < n
    · have h2 : n ≠ k := by omega
      have h3 : k < n + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : n = k
      · subst h2; simp
      · have h3 : ¬ k < n + 1 := by omega
        simp [h1, h2, h3]

theorem ite_congr_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (a b : Int) :
    (if p then a else b) = (if q then a else b) := by
  by_cases hp : p
  · have hq : q := h.mp hp
    simp only [hp, hq, ↓reduceIte]
  · have hq : ¬ q := fun hq => hp (h.mpr hq)
    simp only [hp, hq, ↓reduceIte]

theorem sumTo_succ_left (n : Nat) (f : Nat → Int) :
    sumTo (n + 1) f = f 0 + sumTo n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo_succ, ih, sumTo_succ]
    omega

theorem sumTo_reflect (n : Nat) (f : Nat → Int) :
    sumTo n (fun i => f (n - 1 - i)) = sumTo n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ_left, sumTo_succ]
    have e : sumTo n (fun i => f (n + 1 - 1 - (i + 1))) = sumTo n (fun i => f (n - 1 - i)) :=
      sumTo_congr (fun i hi => by congr 1; omega)
    have e2 : n + 1 - 1 - 0 = n := by omega
    rw [e, ih, e2]
    omega

/-- Reflection `i ↦ -i mod 71` permutes `0..70`. -/
theorem sumTo_reflect71 (F : Nat → Int) :
    sumTo 71 (fun i => F ((71 - i) % 71)) = sumTo 71 F := by
  rw [sumTo_succ_left, sumTo_succ_left 70 F]
  have e : sumTo 70 (fun i => F ((71 - (i + 1)) % 71))
      = sumTo 70 (fun i => (fun j => F (j + 1)) (70 - 1 - i)) :=
    sumTo_congr (fun i hi => by show F _ = F _; congr 1; omega)
  rw [e, sumTo_reflect 70 (fun j => F (j + 1))]

/-! ## The ring `Z[X]/Phi_71` in power-basis coordinates -/

/-- Zero-extension of a power-basis vector to the 71 cyclic slots. -/
def ext (x : Nat → Int) (i : Nat) : Int := if i < 70 then x i else 0

/-- Cyclic reversal `m ↦ -m mod 71` (the automorphism `X ↦ X^{-1}` on `Z[X]/(X^71 - 1)`). -/
def rev71 (a : Nat → Int) (m : Nat) : Int := a ((71 - m) % 71)

/-- Coefficient `m` of a cyclic bilinear form: `sum over (i, j) in [0,71)^2 with i + j = m mod 71`. -/
def cycW (w : Nat → Nat → Int) (m : Nat) : Int :=
  sumTo 71 (fun i => sumTo 71 (fun j => if (i + j) % 71 = m then w i j else 0))

/-- Cyclic convolution modulo `X^71 - 1`. -/
def cycFull (a b : Nat → Int) (m : Nat) : Int := cycW (fun i j => a i * b j) m

/-- Product in `Z[X]/Phi_71`: cyclic convolution of the coefficients `0..69`, then
`c_k = c'_k - c'_70` (reduction by `Phi_71 = 1 + X + ... + X^70`). -/
def mulPhi71 (x y : Nat → Int) (k : Nat) : Int :=
  cycFull (ext x) (ext y) k - cycFull (ext x) (ext y) 70

/-- The trace `Tr(c) = 71 c_0 - sum_{k<70} c_k` of `GF(p^70)/F_p` in the power basis. -/
def tr71 (c : Nat → Int) : Int := 71 * c 0 - sumTo 70 c

/-- `sigma_{-1}` (`X ↦ X^70`) on power-basis coefficients. -/
def conj71 (y : Nat → Int) (k : Nat) : Int :=
  if k = 0 then y 0 - y 1 else if k = 1 then -y 1 else if k < 70 then y (71 - k) - y 1 else 0

/-- Coefficient sum `S(x)`. -/
def sum70 (x : Nat → Int) : Int := sumTo 70 x

/-- Coefficient inner product `<x, y>`. -/
def dot70 (x y : Nat → Int) : Int := sumTo 70 (fun k => x k * y k)

/-- Constant ring element `a`. -/
def constR (a : Int) (k : Nat) : Int := if k = 0 then a else 0

/-! ### Cyclic sum lemmas -/

theorem cycW_congr {w w' : Nat → Nat → Int} (m : Nat)
    (h : ∀ i j, i < 71 → j < 71 → w i j = w' i j) : cycW w m = cycW w' m := by
  unfold cycW
  apply sumTo_congr; intro i hi
  apply sumTo_congr; intro j hj
  rw [h i j hi hj]

theorem cycW_add (w1 w2 : Nat → Nat → Int) (m : Nat) :
    cycW (fun i j => w1 i j + w2 i j) m = cycW w1 m + cycW w2 m := by
  unfold cycW
  rw [← sumTo_add]; apply sumTo_congr; intro i _
  rw [← sumTo_add]; apply sumTo_congr; intro j _
  by_cases h : (i + j) % 71 = m <;> simp [h]

theorem cycW_sub (w1 w2 : Nat → Nat → Int) (m : Nat) :
    cycW (fun i j => w1 i j - w2 i j) m = cycW w1 m - cycW w2 m := by
  unfold cycW
  rw [← sumTo_sub]; apply sumTo_congr; intro i _
  rw [← sumTo_sub]; apply sumTo_congr; intro j _
  by_cases h : (i + j) % 71 = m <;> simp [h]

theorem cycW_mul_left (c : Int) (w : Nat → Nat → Int) (m : Nat) :
    cycW (fun i j => c * w i j) m = c * cycW w m := by
  unfold cycW
  rw [← sumTo_mul_left]; apply sumTo_congr; intro i _
  rw [← sumTo_mul_left]; apply sumTo_congr; intro j _
  by_cases h : (i + j) % 71 = m <;> simp [h]

/-- Fibre form: coefficient `m` collects `w i (m - i mod 71)`. -/
theorem cycW_slice (w : Nat → Nat → Int) (m : Nat) (hm : m < 71) :
    cycW w m = sumTo 71 (fun i => w i ((m + 71 - i) % 71)) := by
  unfold cycW
  apply sumTo_congr
  intro i hi
  have e : sumTo 71 (fun j => if (i + j) % 71 = m then w i j else 0)
      = sumTo 71 (fun j => if j = (m + 71 - i) % 71 then w i ((m + 71 - i) % 71) else 0) := by
    apply sumTo_congr
    intro j hj
    by_cases h : j = (m + 71 - i) % 71
    · have h' : (i + j) % 71 = m := by omega
      rw [h] at h' ⊢
      simp [h']
    · have h' : ¬ (i + j) % 71 = m := by omega
      simp only [h', h, ↓reduceIte]
  rw [e, sumTo_ite_eq]
  have : (m + 71 - i) % 71 < 71 := Nat.mod_lt _ (by omega)
  simp [this]

/-- Each pair `(i, j)` lands in exactly one cyclic slot. -/
theorem cycW_total (w : Nat → Nat → Int) :
    sumTo 71 (cycW w) = sumTo 71 (fun i => sumTo 71 (fun j => w i j)) := by
  unfold cycW
  rw [sumTo_swap]
  apply sumTo_congr; intro i _
  rw [sumTo_swap]
  apply sumTo_congr; intro j _
  have e : sumTo 71 (fun m => if (i + j) % 71 = m then w i j else 0)
      = sumTo 71 (fun m => if m = (i + j) % 71 then w i j else 0) :=
    sumTo_congr (fun m _ => ite_congr_iff ⟨fun h => h.symm, fun h => h.symm⟩ _ _)
  rw [e, sumTo_ite_eq]
  have : (i + j) % 71 < 71 := Nat.mod_lt _ (by omega)
  simp [this]

/-- A weight depending only on the column sums to the column total in every slot. -/
theorem cycW_col (f : Nat → Int) (m : Nat) (hm : m < 71) :
    cycW (fun _ j => f j) m = sumTo 71 f := by
  unfold cycW
  rw [sumTo_swap]
  apply sumTo_congr; intro j hj
  have e : sumTo 71 (fun i => if (i + j) % 71 = m then f j else 0)
      = sumTo 71 (fun i => if i = (m + 71 - j) % 71 then f j else 0) :=
    sumTo_congr (fun i hi => ite_congr_iff (by omega) _ _)
  rw [e, sumTo_ite_eq]
  have : (m + 71 - j) % 71 < 71 := Nat.mod_lt _ (by omega)
  simp [this]

/-- A weight depending only on the row sums to the row total in every slot. -/
theorem cycW_row (g : Nat → Int) (m : Nat) (hm : m < 71) :
    cycW (fun i _ => g i) m = sumTo 71 g := by
  rw [cycW_slice _ m hm]

theorem sumTo_ext (x : Nat → Int) : sumTo 71 (ext x) = sumTo 70 x := by
  rw [sumTo_succ]
  have e : sumTo 70 (ext x) = sumTo 70 x := sumTo_congr (fun i hi => by simp [ext, hi])
  rw [e]
  simp [ext]

/-! ### Conjugation -/

/-- `conj71 y` is the `Phi_71`-reduction of the cyclic reversal of `y`. -/
theorem ext_conj71 (y : Nat → Int) (j : Nat) (hj : j < 71) :
    ext (conj71 y) j = rev71 (ext y) j - y 1 := by
  rcases (show j = 0 ∨ j = 1 ∨ (2 ≤ j ∧ j < 70) ∨ j = 70 by omega) with h | h | h | h
  · subst h; simp [ext, conj71, rev71]
  · subst h; simp [ext, conj71, rev71]
  · have e : (71 - j) % 71 = 71 - j := by omega
    have h1 : j ≠ 0 := by omega
    have h2 : j ≠ 1 := by omega
    have h3 : j < 70 := by omega
    have h4 : 71 - j < 70 := by omega
    simp [ext, conj71, rev71, e, h1, h2, h3, h4]
  · subst h; simp [ext, rev71]

theorem conj71_involutive (y : Nat → Int) (k : Nat) (hk : k < 70) :
    conj71 (conj71 y) k = y k := by
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with h | h | h
  · subst h; simp [conj71]
  · subst h; simp [conj71]
  · have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    have h2 : 71 - k ≠ 0 := by omega
    have h3 : 71 - k ≠ 1 := by omega
    have h4 : 71 - k < 70 := by omega
    have h5 : 71 - (71 - k) = k := by omega
    simp [conj71, h0, h1, hk, h2, h3, h4, h5]

theorem sum70_conj71 (y : Nat → Int) : sum70 (conj71 y) = sum70 y - 71 * y 1 := by
  unfold sum70
  rw [← sumTo_ext, ← sumTo_ext y]
  have e : sumTo 71 (ext (conj71 y)) = sumTo 71 (fun j => rev71 (ext y) j - y 1) :=
    sumTo_congr (fun j hj => ext_conj71 y j hj)
  rw [e, sumTo_sub, sumTo_const]
  unfold rev71
  rw [sumTo_reflect71 (ext y)]
  omega

/-! ### Conjugation is a ring automorphism -/

theorem cycFull_rev (a b : Nat → Int) (m : Nat) (hm : m < 71) :
    cycFull (rev71 a) (rev71 b) m = cycFull a b ((71 - m) % 71) := by
  unfold cycFull
  rw [cycW_slice _ m hm, cycW_slice _ _ (Nat.mod_lt _ (by omega))]
  rw [← sumTo_reflect71 (fun i => a i * b (((71 - m) % 71 + 71 - i) % 71))]
  apply sumTo_congr; intro i hi
  unfold rev71
  have e : ((71 - m) % 71 + 71 - (71 - i) % 71) % 71 = (71 - (m + 71 - i) % 71) % 71 := by omega
  rw [e]

/-- Shifting both factors by constants changes every cyclic slot by the same amount. -/
theorem cycFull_shift (a b : Nat → Int) (α β : Int) (m : Nat) (hm : m < 71) :
    cycFull (fun i => a i - α) (fun j => b j - β) m
      = cycFull a b m - α * sumTo 71 b - β * sumTo 71 a + 71 * (α * β) := by
  unfold cycFull
  have h0 : cycW (fun i j => (a i - α) * (b j - β)) m
      = cycW (fun i j => a i * b j - α * b j - β * a i + α * β) m :=
    cycW_congr m (fun i j _ _ => by grind)
  have e1 := cycW_add (fun i j => a i * b j - α * b j - β * a i) (fun _ _ => α * β) m
  have e2 := cycW_sub (fun i j => a i * b j - α * b j) (fun i _ => β * a i) m
  have e3 := cycW_sub (fun i j => a i * b j) (fun _ j => α * b j) m
  have e4 := cycW_mul_left α (fun _ j => b j) m
  have e5 := cycW_mul_left β (fun i _ => a i) m
  have e6 := cycW_col b m hm
  have e7 := cycW_row a m hm
  have e8 := cycW_col (fun _ => α * β) m hm
  rw [sumTo_const] at e8
  rw [e6] at e4
  rw [e7] at e5
  rw [h0]
  omega

/-- `sigma_{-1}` is multiplicative: `conj(x y) = conj(x) conj(y)` in `Z[X]/Phi_71`. -/
theorem conj71_mul (x y : Nat → Int) (k : Nat) (hk : k < 70) :
    conj71 (mulPhi71 x y) k = mulPhi71 (conj71 x) (conj71 y) k := by
  have hl : ∀ z, conj71 z k = ext z ((71 - k) % 71) - z 1 := by
    intro z
    have h := ext_conj71 z k (by omega)
    have e : ext (conj71 z) k = conj71 z k := by simp [ext, hk]
    rw [e] at h
    exact h
  have hR : ∀ m, m < 71 → cycFull (ext (conj71 x)) (ext (conj71 y)) m
      = cycFull (fun i => rev71 (ext x) i - x 1) (fun j => rev71 (ext y) j - y 1) m :=
    fun m _ => cycW_congr m (fun i j hi hj => by rw [ext_conj71 x i hi, ext_conj71 y j hj])
  rw [hl]
  unfold mulPhi71
  have e70 : (71 - 70) % 71 = 1 := by decide
  have hC1 := cycFull_rev (ext x) (ext y) 70 (by omega)
  rw [e70] at hC1
  have hCk := cycFull_rev (ext x) (ext y) k (by omega)
  have hRk := hR k (by omega)
  have hR70 := hR 70 (by omega)
  rw [cycFull_shift _ _ _ _ k (by omega)] at hRk
  rw [cycFull_shift _ _ _ _ 70 (by omega)] at hR70
  rw [hRk, hR70]
  by_cases h1 : k = 1
  · subst h1
    have e : (71 - 1) % 71 = 70 := by decide
    rw [e] at hCk ⊢
    simp only [ext, Nat.lt_irrefl, ↓reduceIte]
    omega
  · have h2 : (71 - k) % 71 < 70 := by omega
    simp only [ext, h2, ↓reduceIte]
    omega

/-! ### The trace identity -/

theorem tr71_mulPhi71 (x y : Nat → Int) :
    tr71 (mulPhi71 x y) = 71 * cycFull (ext x) (ext y) 0 - sumTo 71 (cycFull (ext x) (ext y)) := by
  unfold tr71 mulPhi71
  rw [sumTo_sub, sumTo_const, sumTo_succ 70]
  omega

theorem cycFull_total (a b : Nat → Int) :
    sumTo 71 (cycFull a b) = sumTo 71 a * sumTo 71 b := by
  unfold cycFull
  rw [cycW_total]
  rw [← sumTo_mul_right]
  apply sumTo_congr; intro i _
  rw [sumTo_mul_left]

theorem cycFull_conj_zero (x y : Nat → Int) :
    cycFull (ext x) (ext (conj71 y)) 0 = dot70 x y - y 1 * sum70 x := by
  unfold cycFull
  rw [cycW_slice _ 0 (by omega), sumTo_succ]
  have e : sumTo 70 (fun i => ext x i * ext (conj71 y) ((0 + 71 - i) % 71))
      = sumTo 70 (fun i => x i * y i - y 1 * x i) := by
    apply sumTo_congr; intro i hi
    rw [ext_conj71 y _ (Nat.mod_lt _ (by omega))]
    have hx : ext x i = x i := by simp [ext, hi]
    rw [hx]
    unfold rev71
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with h | h | h
    · subst h; simp [ext]; grind
    · subst h; simp [ext]; grind
    · have e1 : (71 - (0 + 71 - i) % 71) % 71 = i := by omega
      rw [e1]; simp [ext, hi]; grind
  rw [e, sumTo_sub, sumTo_mul_left]
  simp [ext, dot70, sum70]

/-- **Theorem A.** `Tr(x * sigma_{-1}(y)) = 71 <x, y> - S(x) S(y)` in `Z[X]/Phi_71`. -/
theorem phi71_trace_conj_identity (x y : Nat → Int) :
    tr71 (mulPhi71 x (conj71 y)) = 71 * dot70 x y - sum70 x * sum70 y := by
  rw [tr71_mulPhi71, cycFull_total, cycFull_conj_zero, sumTo_ext, sumTo_ext]
  have h := sum70_conj71 y
  unfold sum70 at h ⊢
  rw [h]
  grind

/-! ### Scalars, constants and the `-a X` partner -/

/-- Coefficientwise scaling by an integer. -/
def scale (c : Int) (y : Nat → Int) (k : Nat) : Int := c * y k

/-- `f = -a X`, the partner of the constant `a` in the verifier's last trace term. -/
def negX (a : Int) (k : Nat) : Int := if k = 1 then -a else 0

theorem tr71_sub (a b : Nat → Int) : tr71 (fun k => a k - b k) = tr71 a - tr71 b := by
  simp only [tr71, sumTo_sub]; omega

theorem tr71_scale (c : Int) (a : Nat → Int) : tr71 (fun k => c * a k) = c * tr71 a := by
  unfold tr71; rw [sumTo_mul_left]
  rw [Int.mul_sub, Int.mul_left_comm]

theorem tr71_congr {a b : Nat → Int} (h : ∀ k, k < 70 → a k = b k) : tr71 a = tr71 b := by
  unfold tr71; rw [h 0 (by omega), sumTo_congr h]

theorem mulPhi71_scale (c : Int) (x y : Nat → Int) (k : Nat) :
    mulPhi71 x (scale c y) k = c * mulPhi71 x y k := by
  unfold mulPhi71 cycFull
  have e : ∀ m, cycW (fun i j => ext x i * ext (scale c y) j) m
      = c * cycW (fun i j => ext x i * ext y j) m := by
    intro m
    rw [← cycW_mul_left]
    apply cycW_congr; intro i j _ _
    simp only [ext, scale]
    by_cases h : j < 70
    · simp [h]; grind
    · simp [h]
  rw [e, e, Int.mul_sub]

/-- Multiplying by a constant ring element is coefficientwise scaling. -/
theorem mulPhi71_const_left (a : Int) (y : Nat → Int) (k : Nat) (hk : k < 70) :
    mulPhi71 (constR a) y k = a * y k := by
  have key : ∀ m, m < 71 → cycFull (ext (constR a)) (ext y) m = a * ext y m := by
    intro m hm
    unfold cycFull
    rw [cycW_slice _ m hm]
    have e : sumTo 71 (fun i => ext (constR a) i * ext y ((m + 71 - i) % 71))
        = sumTo 71 (fun i => if i = 0 then a * ext y m else 0) := by
      apply sumTo_congr; intro i hi
      by_cases h : i = 0
      · subst h
        have h2 : m % 71 = m := Nat.mod_eq_of_lt hm
        simp [ext, constR, h2]
      · simp [ext, constR, h]
    rw [e, sumTo_ite_eq]; simp
  unfold mulPhi71
  rw [key k (by omega), key 70 (by omega)]
  simp [ext, hk]

/-- `Tr(a) = 70 a` for a constant. -/
theorem tr71_const (a : Int) : tr71 (constR a) = 70 * a := by
  unfold tr71
  have : sumTo 70 (constR a) = a := by
    have e : sumTo 70 (constR a) = sumTo 70 (fun k => if k = 0 then a else 0) := rfl
    rw [e, sumTo_ite_eq]; simp
  rw [this]; simp [constR]; omega

/-- The product of two constants is the constant of the product. -/
theorem mulPhi71_const_const (a b : Int) (k : Nat) (hk : k < 70) :
    mulPhi71 (constR a) (constR b) k = constR (a * b) k := by
  rw [mulPhi71_const_left a _ k hk]
  by_cases h : k = 0 <;> simp [constR, h]

/-- `Tr(X) = -1`, so `Tr(a * (-a X)) = a^2`. -/
theorem tr71_const_negX (a : Int) : tr71 (mulPhi71 (constR a) (negX a)) = a * a := by
  rw [tr71_congr (fun k hk => mulPhi71_const_left a (negX a) k hk)]
  rw [tr71_scale]
  have : tr71 (negX a) = a := by
    unfold tr71
    have e : sumTo 70 (negX a) = sumTo 70 (fun k => if k = 1 then -a else 0) := rfl
    rw [e, sumTo_ite_eq]; simp [negX]
  rw [this]

/-! ## B. The binary chain -/

/-- Padding sum: `sum_{j<n} [j < m] g j = sum_{j<m} g j` for `m <= n`. -/
theorem sumTo_pad (g : Nat → Int) (m : Nat) :
    ∀ n, m ≤ n → sumTo n (fun j => if j < m then g j else 0) = sumTo m g := by
  intro n
  induction n with
  | zero => intro h; have : m = 0 := by omega
            subst this; rfl
  | succ n ih =>
    intro h
    by_cases hm : m ≤ n
    · rw [sumTo_succ, ih hm]
      have : ¬ n < m := by omega
      simp [this]
    · have hm' : m = n + 1 := by omega
      subst hm'
      rw [sumTo_succ, sumTo_succ]
      have e : sumTo n (fun j => if j < n + 1 then g j else 0) = sumTo n g :=
        sumTo_congr (fun j hj => by simp [show j < n + 1 by omega])
      rw [e]; simp

/-- The packing ring `E`: coefficient `j` is `S(b_j)` for `j < m`. -/
def packE (m : Nat) (b : Nat → Nat → Int) (j : Nat) : Int :=
  if j < m then sum70 (b j) else 0

theorem dot_sub_sum (y : Nat → Int) :
    sumTo 70 (fun i => y i * (y i - 1)) = dot70 y y - sum70 y := by
  unfold dot70 sum70
  rw [← sumTo_sub]
  apply sumTo_congr; intro i _
  rw [Int.mul_sub, Int.mul_one]

/-- **Theorem B (binary chain, unit pair-scales).** With `E_j = S(b_j)` and `e* = S(E)`:
`sum_j Tr(b_j * 71 b_j') + Tr(E E') + Tr(e* * (-e* X)) - 71^2 sum_j S(b_j)
  = 71^2 sum_j sum_i b_{j,i} (b_{j,i} - 1)`. -/
theorem binary_chain_identity (m : Nat) (hm : m ≤ 70) (b : Nat → Nat → Int) :
    sumTo m (fun j => tr71 (mulPhi71 (b j) (scale 71 (conj71 (b j)))))
      + tr71 (mulPhi71 (packE m b) (conj71 (packE m b)))
      + tr71 (mulPhi71 (constR (sum70 (packE m b))) (negX (sum70 (packE m b))))
      - 71 ^ 2 * sumTo m (fun j => sum70 (b j))
    = 71 ^ 2 * sumTo m (fun j => sumTo 70 (fun i => b j i * (b j i - 1))) := by
  have h1 : sumTo m (fun j => tr71 (mulPhi71 (b j) (scale 71 (conj71 (b j)))))
      = sumTo m (fun j => 71 * (71 * dot70 (b j) (b j)) - 71 * (sum70 (b j) * sum70 (b j))) := by
    apply sumTo_congr; intro j _
    have e : tr71 (mulPhi71 (b j) (scale 71 (conj71 (b j))))
        = tr71 (fun k => 71 * mulPhi71 (b j) (conj71 (b j)) k) :=
      tr71_congr (fun k _ => mulPhi71_scale 71 _ _ k)
    rw [e, tr71_scale, phi71_trace_conj_identity, Int.mul_sub]
  have h2 : dot70 (packE m b) (packE m b) = sumTo m (fun j => sum70 (b j) * sum70 (b j)) := by
    unfold dot70
    rw [← sumTo_pad _ m 70 hm]
    apply sumTo_congr; intro j _
    by_cases h : j < m <;> simp [packE, h]
  have h3 : sum70 (packE m b) = sumTo m (fun j => sum70 (b j)) := by
    unfold sum70
    rw [← sumTo_pad _ m 70 hm]
    rfl
  have h4 : sumTo m (fun j => sumTo 70 (fun i => b j i * (b j i - 1)))
      = sumTo m (fun j => dot70 (b j) (b j)) - sumTo m (fun j => sum70 (b j)) := by
    rw [← sumTo_sub]; exact sumTo_congr (fun j _ => dot_sub_sum (b j))
  rw [h1, phi71_trace_conj_identity, tr71_const_negX, h2, h3, h4, sumTo_sub, sumTo_mul_left,
    sumTo_mul_left, sumTo_mul_left]
  grind

/-- Several packing rings: ring `r < q` packs `m r <= 70` b-rings `b r 0, ..., b r (m r - 1)`
with its own `E_r`, `e*_r` and `-e*_r X`; the identities add up. -/
theorem binary_chain_identity_multi (q : Nat) (m : Nat → Nat) (hm : ∀ r, r < q → m r ≤ 70)
    (b : Nat → Nat → Nat → Int) :
    sumTo q (fun r =>
      sumTo (m r) (fun j => tr71 (mulPhi71 (b r j) (scale 71 (conj71 (b r j)))))
      + tr71 (mulPhi71 (packE (m r) (b r)) (conj71 (packE (m r) (b r))))
      + tr71 (mulPhi71 (constR (sum70 (packE (m r) (b r)))) (negX (sum70 (packE (m r) (b r)))))
      - 71 ^ 2 * sumTo (m r) (fun j => sum70 (b r j)))
    = 71 ^ 2 * sumTo q (fun r => sumTo (m r) (fun j => sumTo 70 (fun i => b r j i * (b r j i - 1)))) := by
  rw [← sumTo_mul_left]
  exact sumTo_congr (fun r hr => binary_chain_identity (m r) (hm r hr) (b r))

/-! ### From divisibility to `{0, 1}` -/

theorem sumTo_le {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumTo n f ≤ sumTo n g := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ]
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    omega

theorem sumTo_eq_zero_of_nonneg {n : Nat} {f : Nat → Int} (h0 : ∀ i, i < n → 0 ≤ f i)
    (hs : sumTo n f = 0) : ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [sumTo_succ] at hs
    have hn := h0 n (by omega)
    have hsn : 0 ≤ sumTo n f := by
      have := sumTo_le (n := n) (f := fun _ => (0 : Int)) (g := f) (fun i hi => h0 i (by omega))
      rw [sumTo_const] at this; simpa using this
    intro i hi
    by_cases hin : i = n
    · subst hin; omega
    · exact ih (fun j hj => h0 j (by omega)) (by omega) i (by omega)

theorem binTerm_nonneg (v : Int) : 0 ≤ v * (v - 1) := by
  by_cases h : 1 ≤ v
  · exact Int.mul_nonneg (by omega) (by omega)
  · have : v * (v - 1) = (-v) * (1 - v) := by grind
    rw [this]; exact Int.mul_nonneg (by omega) (by omega)

theorem binTerm_le (v T : Int) (h1 : -T ≤ v) (h2 : v ≤ T) : v * (v - 1) ≤ T * (T + 1) := by
  have hT : 0 ≤ T := by omega
  have hTT : 0 ≤ T * (T + 1) := Int.mul_nonneg hT (by omega)
  by_cases hv : 1 ≤ v
  · have a1 : v * (v - 1) ≤ T * (v - 1) := Int.mul_le_mul_of_nonneg_right h2 (by omega)
    have a2 : T * (v - 1) ≤ T * (T + 1) := Int.mul_le_mul_of_nonneg_left (by omega) hT
    omega
  · by_cases hv0 : v = 0
    · subst hv0; simp; omega
    · have e : v * (v - 1) = (-v) * (1 - v) := by grind
      have a1 : (-v) * (1 - v) ≤ T * (1 - v) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have a2 : T * (1 - v) ≤ T * (T + 1) := Int.mul_le_mul_of_nonneg_left (by omega) hT
      omega

theorem eq_zero_of_dvd_small (p s : Int) (hp : 0 < p) (h0 : 0 ≤ s) (h1 : s < p) (hd : p ∣ s) :
    s = 0 := by
  obtain ⟨c, hc⟩ := hd
  by_cases hc1 : 1 ≤ c
  · have : p * 1 ≤ p * c := Int.mul_le_mul_of_nonneg_left hc1 (by omega)
    omega
  · have : p * c ≤ p * 0 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- **No-wraparound binary extraction.** If `|x_i| <= T`, `n T (T + 1) < p` and
`p | sum_{i<n} x_i (x_i - 1)`, then every `x_i` is `0` or `1`. -/
theorem binary_of_dvd_noWrap (x : Nat → Int) (n T : Nat) (p : Int) (hp : 0 < p)
    (hx : ∀ i, i < n → -(T : Int) ≤ x i ∧ x i ≤ T)
    (hwrap : (n : Int) * ((T : Int) * ((T : Int) + 1)) < p)
    (hdvd : p ∣ sumTo n (fun i => x i * (x i - 1))) :
    ∀ i, i < n → x i = 0 ∨ x i = 1 := by
  have hlo : 0 ≤ sumTo n (fun i => x i * (x i - 1)) := by
    have := sumTo_le (n := n) (f := fun _ => (0 : Int)) (g := fun i => x i * (x i - 1))
      (fun i _ => binTerm_nonneg (x i))
    rw [sumTo_const] at this; simpa using this
  have hhi : sumTo n (fun i => x i * (x i - 1)) ≤ (n : Int) * ((T : Int) * ((T : Int) + 1)) := by
    have := sumTo_le (n := n) (f := fun i => x i * (x i - 1))
      (g := fun _ => (T : Int) * ((T : Int) + 1))
      (fun i hi => binTerm_le (x i) T (hx i hi).1 (hx i hi).2)
    rwa [sumTo_const] at this
  have hz := eq_zero_of_dvd_small p _ hp hlo (by omega) hdvd
  have hall := sumTo_eq_zero_of_nonneg (fun i _ => binTerm_nonneg (x i)) hz
  intro i hi
  rcases Int.mul_eq_zero.mp (hall i hi) with h | h
  · left; exact h
  · right; omega

/-- `gcd(70 * 71^2, 2^61 - 2^54 + 1) = 1`, checked by the kernel's `Nat.gcd`. -/
theorem p61_coprime_70_71sq : Nat.gcd (70 * 71 ^ 2) (2 ^ 61 - 2 ^ 54 + 1) = 1 := by decide

/-- Explicit Bezout certificate for `gcd(70 * 71^2, 2^61 - 2^54 + 1) = 1`. -/
theorem p61_bezout :
    (70546839099590587 : Int) * (70 * 71 ^ 2) + (-10881) * (2 ^ 61 - 2 ^ 54 + 1) = 1 := by decide

theorem p61_dvd_cancel (X : Int) (h : (2 ^ 61 - 2 ^ 54 + 1 : Int) ∣ 70 * 71 ^ 2 * X) :
    (2 ^ 61 - 2 ^ 54 + 1 : Int) ∣ X := by
  obtain ⟨c, hc⟩ := h
  refine ⟨70546839099590587 * c + (-10881) * X, ?_⟩
  have hb := p61_bezout
  calc X = ((70546839099590587 : Int) * (70 * 71 ^ 2) + (-10881) * (2 ^ 61 - 2 ^ 54 + 1)) * X := by
          rw [hb, Int.one_mul]
    _ = 70546839099590587 * (70 * 71 ^ 2 * X) + (2 ^ 61 - 2 ^ 54 + 1) * ((-10881) * X) := by grind
    _ = _ := by rw [hc]; grind

/-- `71^2 * X` divisible by `p = 2^61 - 2^54 + 1` forces `p | X` (the unit pair-scale chain). -/
theorem p61_dvd_cancel_71sq (X : Int) (h : (2 ^ 61 - 2 ^ 54 + 1 : Int) ∣ 71 ^ 2 * X) :
    (2 ^ 61 - 2 ^ 54 + 1 : Int) ∣ X := by
  apply p61_dvd_cancel
  obtain ⟨c, hc⟩ := h
  exact ⟨70 * c, by rw [Int.mul_assoc, hc]; grind⟩

/-! ## C. Masked projection with carries -/

/-- Balanced residue of `v` modulo `K`, in `[-K/2, K/2)` for even `K > 0`. -/
def bmod (v K : Int) : Int := (v + K / 2) % K - K / 2

/-- The centred window `[-K/2, K/2)`. -/
def inWindow (K u : Int) : Prop := -(K / 2) ≤ u ∧ u < K / 2

theorem mul_small_zero (K d : Int) (hK : 0 < K) (h1 : -K < K * d) (h2 : K * d < K) : d = 0 := by
  by_cases hd : 1 ≤ d
  · have : K * 1 ≤ K * d := Int.mul_le_mul_of_nonneg_left hd (by omega)
    omega
  · by_cases hd' : d ≤ -1
    · have : K * d ≤ K * (-1) := Int.mul_le_mul_of_nonneg_left hd' (by omega)
      omega
    · omega

theorem bmod_spec (v K : Int) (hK : 0 < K) (hev : K % 2 = 0) :
    v = K * ((v + K / 2) / K) + bmod v K ∧ inWindow K (bmod v K) := by
  have hd := Int.emod_def (v + K / 2) K
  have h0 := Int.emod_nonneg (v + K / 2) (b := K) (by omega)
  have h1 := Int.emod_lt_of_pos (v + K / 2) hK
  unfold bmod inWindow
  omega

theorem bmod_of_window (K w : Int) (hev : K % 2 = 0) (hw : inWindow K w) :
    bmod w K = w := by
  unfold bmod
  unfold inWindow at hw
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem bmod_add_mul (v K q : Int) : bmod (v + K * q) K = bmod v K := by
  unfold bmod
  have : v + K * q + K / 2 = (v + K / 2) + K * q := by omega
  rw [this, Int.add_mul_emod_self_left]

/-- The explicit inverse: `u = bmod (w - x) K` re-masks to `w`. -/
theorem bmod_inv (K x w : Int) (hK : 0 < K) (hev : K % 2 = 0) (hw : inWindow K w) :
    bmod (x + bmod (w - x) K) K = w := by
  obtain ⟨hs, _⟩ := bmod_spec (w - x) K hK hev
  have e : x + bmod (w - x) K = w + K * (-((w - x + K / 2) / K)) := by
    rw [Int.mul_neg]; omega
  rw [e, bmod_add_mul, bmod_of_window K w hev hw]

/-- Existence half of `masked_lowbits_bijection`: every window value is hit. -/
theorem masked_lowbits_preimage_exists (K x w : Int) (hK : 0 < K) (hev : K % 2 = 0)
    (hw : inWindow K w) : ∃ u, inWindow K u ∧ bmod (x + u) K = w :=
  ⟨bmod (w - x) K, (bmod_spec (w - x) K hK hev).2, bmod_inv K x w hK hev hw⟩

/-- Uniqueness half of `masked_lowbits_bijection`. -/
theorem masked_lowbits_preimage_unique (K x u u' : Int) (hK : 0 < K) (hev : K % 2 = 0)
    (hu : inWindow K u) (hu' : inWindow K u') (h : bmod (x + u) K = bmod (x + u') K) :
    u = u' := by
  obtain ⟨h1, _⟩ := bmod_spec (x + u) K hK hev
  obtain ⟨h2, _⟩ := bmod_spec (x + u') K hK hev
  have hd : u - u' = K * ((x + u + K / 2) / K - (x + u' + K / 2) / K) := by
    rw [Int.mul_sub]; omega
  unfold inWindow at hu hu'
  have := mul_small_zero K ((x + u + K / 2) / K - (x + u' + K / 2) / K) hK (by omega) (by omega)
  rw [this, Int.mul_zero] at hd
  omega

/-- **Masked low bits are exactly uniform.** For every `x`, `u ↦ bmod (x + u) K` is a bijection of
the window `[-K/2, K/2)`: each window value has exactly one mask preimage in the window. -/
theorem masked_lowbits_bijection (K x : Int) (hK : 0 < K) (hev : K % 2 = 0) :
    (∀ u, inWindow K u → inWindow K (bmod (x + u) K)) ∧
    (∀ w, inWindow K w → ∃ u, inWindow K u ∧ bmod (x + u) K = w) ∧
    (∀ u u', inWindow K u → inWindow K u' → bmod (x + u) K = bmod (x + u') K → u = u') :=
  ⟨fun u _ => (bmod_spec (x + u) K hK hev).2,
   fun w hw => masked_lowbits_preimage_exists K x w hK hev hw,
   fun u u' hu hu' h => masked_lowbits_preimage_unique K x u u' hK hev hu hu' h⟩

/-- **Carry is ternary.** For `|x| <= K` and `u` in the window, `p = x + u = K v1 + v0` with
`v0 = bmod p K` and `v1 ∈ {-1, 0, 1}`. -/
theorem carry_ternary (K x u : Int) (hK : 0 < K) (hev : K % 2 = 0) (hx1 : -K ≤ x) (hx2 : x ≤ K)
    (hu : inWindow K u) :
    x + u = K * ((x + u - bmod (x + u) K) / K) + bmod (x + u) K ∧
    ((x + u - bmod (x + u) K) / K = -1 ∨ (x + u - bmod (x + u) K) / K = 0 ∨
      (x + u - bmod (x + u) K) / K = 1) := by
  obtain ⟨hs, hwin⟩ := bmod_spec (x + u) K hK hev
  have hq : (x + u - bmod (x + u) K) / K = (x + u + K / 2) / K := by
    have e : x + u - bmod (x + u) K = K * ((x + u + K / 2) / K) := by omega
    rw [e, Int.mul_ediv_cancel_left _ (by omega)]
  rw [hq]
  refine ⟨hs, ?_⟩
  unfold inWindow at hu hwin
  have lo : (-2 : Int) < (x + u + K / 2) / K := by
    apply Int.lt_of_mul_lt_mul_left (a := K) _ (by omega)
    omega
  have hi : (x + u + K / 2) / K < 2 := by
    apply Int.lt_of_mul_lt_mul_left (a := K) _ (by omega)
    omega
  omega

/-- Binary encoding of a ternary carry: `w = [v1 = 1]`, `t = [v1 = -1]`, `w - t = v1`. -/
theorem carry_bits (v1 : Int) (h : v1 = -1 ∨ v1 = 0 ∨ v1 = 1) :
    let w : Int := if v1 = 1 then 1 else 0
    let t : Int := if v1 = -1 then 1 else 0
    (w = 0 ∨ w = 1) ∧ (t = 0 ∨ t = 1) ∧ w - t = v1 ∧ w * t = 0 := by
  rcases h with h | h | h <;> subst h <;> decide

/-- The verifier's second-projection right-hand side is bounded. -/
theorem projection_rhs_bound (K U v0 w t : Int) (k : Nat)
    (hw : w = 0 ∨ w = 1) (ht : t = 0 ∨ t = 1) (hv1 : -(K / 2) ≤ v0) (hv2 : v0 ≤ K / 2)
    (hU1 : 0 ≤ U) (hU2 : U < 2 ^ k) (hK2 : K ≤ 2 ^ k) :
    -(K + K / 2 + 2 ^ k) ≤ K * (w - t) + v0 - (U - K / 2) ∧
      K * (w - t) + v0 - (U - K / 2) ≤ K + K / 2 + 2 ^ k := by
  generalize (2 : Int) ^ k = P at *
  rcases hw with rfl | rfl <;> rcases ht with rfl | rfl <;> simp <;> omega

theorem two_pow_pos (k : Nat) : (0 : Int) < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

/-- `k` binary digits recompose into `[0, 2^k)`. -/
theorem bits_recompose_range (k : Nat) (bits : Nat → Int)
    (hb : ∀ l, l < k → bits l = 0 ∨ bits l = 1) :
    0 ≤ sumTo k (fun l => 2 ^ l * bits l) ∧ sumTo k (fun l => 2 ^ l * bits l) < 2 ^ k := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih =>
    obtain ⟨i1, i2⟩ := ih (fun l hl => hb l (by omega))
    rw [sumTo_succ, Int.pow_succ]
    have hp := two_pow_pos k
    rcases hb k (by omega) with h | h <;> rw [h] <;> simp <;> omega

/-! ## D. Shifted infinity-norm anti-concentration (second projection) -/

/-- `v` is within `T` of a multiple of `q`. -/
def inWin (q T v : Int) : Prop := ∃ m : Int, -T ≤ v - m * q ∧ v - m * q ≤ T

/-- `s` is at distance `> 2T` from every multiple of `q`. -/
def longMod (q T s : Int) : Prop := ∀ m : Int, 2 * T < s - m * q ∨ s - m * q < -(2 * T)

theorem shift_row_exclusive (q T a s : Int) (hs : longMod q T s) :
    ¬ (inWin q T a ∧ inWin q T (a + s)) ∧ ¬ (inWin q T a ∧ inWin q T (a - s)) := by
  constructor
  · rintro ⟨⟨m1, h1, h2⟩, ⟨m2, h3, h4⟩⟩
    have := hs (m2 - m1)
    rw [Int.sub_mul] at this
    omega
  · rintro ⟨⟨m1, h1, h2⟩, ⟨m2, h3, h4⟩⟩
    have := hs (m1 - m2)
    rw [Int.sub_mul] at this
    omega

/-- Decidable form of `inWin` (`(v + T) mod q <= 2T`). -/
def winB (q T v : Int) : Bool := decide ((v + T) % q ≤ 2 * T)

theorem winB_iff (q T v : Int) (hq : 0 < q) : winB q T v = true ↔ inWin q T v := by
  unfold winB inWin
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨(v + T) / q, ?_, ?_⟩
    · have := Int.emod_def (v + T) q
      have := Int.emod_nonneg (v + T) (b := q) (by omega)
      rw [Int.mul_comm]; omega
    · have := Int.emod_def (v + T) q
      rw [Int.mul_comm]; omega
  · rintro ⟨m, h1, h2⟩
    have e : v + T = (v - m * q + T) + q * m := by rw [Int.mul_comm]; omega
    rw [e, Int.add_mul_emod_self_left]
    have := Int.emod_def (v - m * q + T) q
    have hq' := Int.ediv_nonneg (a := v - m * q + T) (b := q) (by omega) (by omega)
    have := Int.mul_nonneg (a := q) (b := (v - m * q + T) / q) (by omega) hq'
    omega

/-- Weighted count over `r ∈ {-1,0,1}^n` with Bin_1 weights `(1, 2, 1)` of the outcomes
`acc + sum_i r_i b_i` accepted by `good`. -/
def rowW (good : Int → Bool) : List Int → Int → Nat
  | [], acc => if good acc then 1 else 0
  | b :: bs, acc => rowW good bs (acc - b) + 2 * rowW good bs acc + rowW good bs (acc + b)

theorem rowW_true (bs : List Int) (acc : Int) : rowW (fun _ => true) bs acc = 4 ^ bs.length := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih => simp only [rowW, ih, List.length_cons, Nat.pow_succ]; omega

theorem rowW_le (good : Int → Bool) (bs : List Int) (acc : Int) :
    rowW good bs acc ≤ 4 ^ bs.length := by
  induction bs generalizing acc with
  | nil => simp only [rowW, List.length_nil, Nat.pow_zero]; split <;> omega
  | cons b bs ih =>
    simp only [rowW, List.length_cons, Nat.pow_succ]
    have := ih (acc - b); have := ih acc; have := ih (acc + b)
    omega

/-- One row, Bin_1 weights: among `r ∈ {-1, 0, 1}` (weights 1, 2, 1) the accepted weight is
at most `2` of `4`, for every shift. -/
theorem shift_row_weight_le_half (q T a s : Int) (hq : 0 < q) (hs : longMod q T s) :
    (if winB q T (a - s) then 1 else 0) + 2 * (if winB q T a then 1 else 0)
      + (if winB q T (a + s) then 1 else 0) ≤ 2 := by
  have hx := shift_row_exclusive q T a s hs
  by_cases ha : winB q T a = true
  · have h1 : winB q T (a + s) = false := by
      cases h : winB q T (a + s)
      · rfl
      · exact absurd ⟨(winB_iff q T a hq).mp ha, (winB_iff q T _ hq).mp h⟩ hx.1
    have h2 : winB q T (a - s) = false := by
      cases h : winB q T (a - s)
      · rfl
      · exact absurd ⟨(winB_iff q T a hq).mp ha, (winB_iff q T _ hq).mp h⟩ hx.2
    simp [ha, h1, h2]
  · have ha' : winB q T a = false := by simpa using ha
    rw [ha']
    cases winB q T (a - s) <;> cases winB q T (a + s) <;> decide

theorem shift_rows_core (q T s : Int) (hq : 0 < q) (hs : longMod q T s) :
    ∀ (bs : List Int) (acc : Int),
      rowW (winB q T) bs (acc - s) + 2 * rowW (winB q T) bs acc + rowW (winB q T) bs (acc + s)
        ≤ 2 * 4 ^ bs.length := by
  intro bs
  induction bs with
  | nil =>
    intro acc
    have := shift_row_weight_le_half q T acc s hq hs
    simpa [rowW] using this
  | cons b bs ih =>
    intro acc
    simp only [rowW, List.length_cons, Nat.pow_succ]
    have e1 : acc - s - b = acc - b - s := by omega
    have e2 : acc - s + b = acc + b - s := by omega
    have e3 : acc + s - b = acc - b + s := by omega
    have e4 : acc + s + b = acc + b + s := by omega
    rw [e1, e2, e3, e4]
    have := ih (acc - b); have := ih acc; have := ih (acc + b)
    omega

/-- A row containing a long coordinate is accepted with weight at most half of `4^n`. -/
theorem shift_row_long (q T s : Int) (hq : 0 < q) (hs : longMod q T s) :
    ∀ (bs : List Int) (acc : Int), s ∈ bs → 2 * rowW (winB q T) bs acc ≤ 4 ^ bs.length := by
  intro bs
  induction bs with
  | nil => intro acc h; simp at h
  | cons b bs ih =>
    intro acc h
    simp only [rowW, List.length_cons, Nat.pow_succ]
    rcases List.mem_cons.mp h with h | h
    · subst h
      have := shift_rows_core q T s hq hs bs acc
      omega
    · have := ih (acc - b) h; have := ih acc h; have := ih (acc + b) h
      omega

/-- Independent rows: the accepted weight is the product of the row weights. -/
def matW (good : Int → Bool) (bs : List Int) : List Int → Nat
  | [] => 1
  | y :: ys => rowW good bs y * matW good bs ys

theorem matW_true (bs ys : List Int) :
    matW (fun _ => true) bs ys = (4 ^ bs.length) ^ ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [matW, rowW_true, ih, List.length_cons, Nat.pow_succ, Nat.mul_comm]

/-- **Shifted infinity-norm anti-concentration, counting form.** For a projection whose rows have
i.i.d. Bin_1 entries over the coordinates `bs` of `b`, row shifts `ys = ybar`, and any coordinate
`s ∈ bs` that is `2T+1`-far from every multiple of `q`: the Bin_1 weight of matrices for which
every output coordinate `sum_i r_i b_i + ybar_l` is within `T` of a multiple of `q`, times
`2^(#rows)`, is at most the total weight `(4^n)^(#rows)`. -/
theorem shift_rows_count (q T s : Int) (hq : 0 < q) (hs : longMod q T s)
    (bs ys : List Int) (hmem : s ∈ bs) :
    2 ^ ys.length * matW (winB q T) bs ys ≤ matW (fun _ => true) bs ys := by
  rw [matW_true]
  induction ys with
  | nil => simp [matW]
  | cons y ys ih =>
    simp only [matW, List.length_cons, Nat.pow_succ]
    have h1 := shift_row_long q T s hq hs bs y hmem
    have e : 2 ^ ys.length * 2 * (rowW (winB q T) bs y * matW (winB q T) bs ys)
        = (2 * rowW (winB q T) bs y) * (2 ^ ys.length * matW (winB q T) bs ys) := by
      rw [Nat.mul_comm (2 ^ ys.length) 2, Nat.mul_assoc, Nat.mul_left_comm (2 ^ ys.length),
        ← Nat.mul_assoc]
    rw [e, Nat.mul_comm ((4 ^ bs.length) ^ ys.length)]
    exact Nat.mul_le_mul h1 ih

/-- The protocol instance: 256 rows give acceptance weight `<= 2^-256` of the total. -/
theorem shift_proj_256 (q T s : Int) (hq : 0 < q) (hs : longMod q T s)
    (bs ys : List Int) (hmem : s ∈ bs) (hlen : ys.length = 256) :
    2 ^ 256 * matW (winB q T) bs ys ≤ matW (fun _ => true) bs ys := by
  have := shift_rows_count q T s hq hs bs ys hmem
  rwa [hlen] at this

/-- `longMod` read off the residue: `s` is more than `2T` from every multiple of `q` exactly when
its residue modulo `q` lies strictly between `2T` and `q - 2T`. -/
theorem longMod_iff (q T s : Int) (hq : 0 < q) :
    longMod q T s ↔ 2 * T < s % q ∧ s % q + 2 * T < q := by
  have hd := Int.emod_def s q
  rw [Int.mul_comm] at hd
  have hr0 := Int.emod_nonneg s (Int.ne_of_gt hq)
  have hr1 := Int.emod_lt_of_pos s hq
  constructor
  · intro h
    have h1 := h (s / q)
    have h2 := h (s / q + 1)
    rw [Int.add_mul, Int.one_mul] at h2
    generalize s % q = r at *
    generalize s / q * q = w at *
    omega
  · rintro ⟨h1, h2⟩ m
    have e : s - m * q = s % q + (s / q - m) * q := by rw [Int.sub_mul]; omega
    rcases Int.lt_trichotomy (s / q - m) 0 with hk | hk | hk
    · have : (s / q - m) * q ≤ (-1) * q := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hq)
      right
      generalize (s / q - m) * q = w at *
      omega
    · rw [hk, Int.zero_mul] at e
      left
      omega
    · have : 1 * q ≤ (s / q - m) * q := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hq)
      left
      generalize (s / q - m) * q = w at *
      omega

/-- A centred representative (`-q ≤ 2s ≤ q`) more than `2T` from zero is long, once `4T < q`. -/
theorem longMod_of_centered (q T s : Int) (hq : 0 < q) (h4 : 4 * T < q)
    (hcen : -q ≤ 2 * s ∧ 2 * s ≤ q) (hfar : 2 * T < s ∨ s < -(2 * T)) : longMod q T s := by
  rw [longMod_iff q T s hq]
  by_cases h : 0 ≤ s
  · have hm : s % q = s := Int.emod_eq_of_lt h (by omega)
    omega
  · have hm : s % q = s + q := by
      have e : (s + q * 1) % q = s % q := Int.add_mul_emod_self_left s q 1
      rw [Int.mul_one] at e
      rw [← e]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    omega

/-- The modulus of the shipped ring, `p = 2^61 - 2^54 + 1` (`LnpLiteShape` reduces modulo it). -/
def shippedQ : Int := 2 ^ 61 - 2 ^ 54 + 1

theorem shippedQ_pos : 0 < shippedQ := by decide

/-- **Long coordinates at the shipped modulus.** `LnpLiteShape::new` admits a shape only when
`n_bc * 2T * (2T + 1) < p` for its `n_bc ≥ 1` binary coefficients (no wraparound of the binary
residual). That leaves `4T < p`, so every coordinate whose centred representative is more than
`2T` from zero is `longMod p T`. -/
theorem shipped_longMod (T s : Int) (nbc : Nat) (hn : 1 ≤ nbc) (hT : 0 ≤ T)
    (hguard : (nbc : Int) * (2 * T) * (2 * T + 1) < shippedQ)
    (hcen : -shippedQ ≤ 2 * s ∧ 2 * s ≤ shippedQ) (hfar : 2 * T < s ∨ s < -(2 * T)) :
    longMod shippedQ T s := by
  have hq := shippedQ_pos
  have h4 : 4 * T < shippedQ := by
    by_cases h0 : T ≤ 0
    · omega
    · have hA : 2 * T * 2 ≤ 2 * T * (2 * T + 1) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hX : 0 ≤ 2 * T * (2 * T + 1) := Int.mul_nonneg (by omega) (by omega)
      have hB : 1 * (2 * T * (2 * T + 1)) ≤ (nbc : Int) * (2 * T * (2 * T + 1)) :=
        Int.mul_le_mul_of_nonneg_right (by omega) hX
      rw [Int.mul_assoc] at hguard
      generalize 2 * T * (2 * T + 1) = X at *
      generalize (nbc : Int) * X = Y at *
      omega
  exact longMod_of_centered shippedQ T s hq h4 hcen hfar

/-- **The second projection's extraction at the shipped modulus.** For a shape that passes the
guard of `LnpLiteShape::new`, a coordinate `s` of `b` whose centred representative is more than
`2T` from zero is accepted by 256 independent rows with weight at most `2^-256` of the total, for
every shift `ys`. -/
theorem shipped_shift_proj_256 (T s : Int) (nbc : Nat) (hn : 1 ≤ nbc) (hT : 0 ≤ T)
    (hguard : (nbc : Int) * (2 * T) * (2 * T + 1) < shippedQ)
    (hcen : -shippedQ ≤ 2 * s ∧ 2 * s ≤ shippedQ) (hfar : 2 * T < s ∨ s < -(2 * T))
    (bs ys : List Int) (hmem : s ∈ bs) (hlen : ys.length = 256) :
    2 ^ 256 * matW (winB shippedQ T) bs ys ≤ matW (fun _ => true) bs ys :=
  shift_proj_256 shippedQ T s shippedQ_pos (shipped_longMod T s nbc hn hT hguard hcen hfar) bs ys hmem hlen

/-! ## E. Box rejection -/

theorem box_preimage_exists (v B M z : Int) (hv1 : -B ≤ v) (hv2 : v ≤ B) (hz1 : -(M - B) ≤ z)
    (hz2 : z ≤ M - B) : ∃ y, -M ≤ y ∧ y ≤ M ∧ y + v = z :=
  ⟨z - v, by omega, by omega, by omega⟩

theorem box_preimage_unique (v z y y' : Int) (h : y + v = z) (h' : y' + v = z) : y = y' := by
  omega

/-- Rejection predicate on the `i`-th mask `y = i - M` (`i < 2M + 1`). -/
def boxRejected (v B M : Int) (i : Nat) : Bool :=
  decide (M - B < ((i : Int) - M) + v) || decide (((i : Int) - M) + v < -(M - B))

/-- **Exact box rejection.** `z = y + v`, `y` uniform on `[-M, M]`, `|v| <= B <= M`, accept iff
`|z| <= M - B`: every accepted `z` has exactly one preimage (so accepted `z` is uniform on the
accept box, independently of `v`), and at most `2B` of the `2M + 1` masks are rejected. -/
theorem box_rejection_exact (v B M : Int) (hv1 : -B ≤ v) (hv2 : v ≤ B) (hBM : B ≤ M) :
    (∀ z, -(M - B) ≤ z → z ≤ M - B → ∃ y, -M ≤ y ∧ y ≤ M ∧ y + v = z) ∧
    (∀ z y y', y + v = z → y' + v = z → y = y') ∧
    (((List.range (2 * M + 1).toNat).filter (boxRejected v B M)).length : Int) ≤ 2 * B := by
  refine ⟨fun z h1 h2 => box_preimage_exists v B M z hv1 hv2 h1 h2,
    fun z y y' h h' => box_preimage_unique v z y y' h h', ?_⟩
  let hiT : Nat := (2 * M - B - v + 1).toNat
  let loT : Nat := (B - v).toNat
  have hsplit : ∀ i, boxRejected v B M i = true →
      (decide (hiT ≤ i) || decide (i < loT)) = true := by
    intro i hi
    simp only [boxRejected, Bool.or_eq_true, decide_eq_true_eq] at hi
    simp only [Bool.or_eq_true, decide_eq_true_eq, hiT, loT]
    omega
  have h1 := Dsig.Crypto.OuterLabHvzk.filter_length_mono (boxRejected v B M)
    (fun i => decide (hiT ≤ i) || decide (i < loT)) hsplit (2 * M + 1).toNat
  have h2 := Dsig.Crypto.OuterLabHvzk.count_filter_or_le (fun i => decide (hiT ≤ i))
    (fun i => decide (i < loT)) (2 * M + 1).toNat
  rw [Dsig.Crypto.OuterLabHvzk.count_ge, Dsig.Crypto.OuterLabHvzk.count_lt] at h2
  have : (((2 * M + 1).toNat - hiT : Nat) : Int) + ((min (2 * M + 1).toNat loT : Nat) : Int)
      ≤ 2 * B := by
    simp only [hiT, loT]
    omega
  omega

/-! ## F. End-to-end HVZK of the whole wire transcript (MLWE hybrid) -/

theorem emod_range (a P : Int) (hP : 0 < P) : 0 ≤ a % P ∧ a % P < P :=
  ⟨Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a hP⟩

/-- Re-masking inverse for a uniform value modulo `P`. -/
theorem modAdd_inv (P a w : Int) (h0 : 0 ≤ w) (h1 : w < P) :
    (a + (w - a) % P) % P = w := by
  have := Int.emod_def (w - a) P
  have e : a + (w - a) % P = w + P * (-((w - a) / P)) := by rw [Int.mul_neg]; omega
  rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]

theorem modAdd_unique (P a u u' : Int) (hP : 0 < P) (hu : 0 ≤ u ∧ u < P) (hu' : 0 ≤ u' ∧ u' < P)
    (h : (a + u) % P = (a + u') % P) : u = u' := by
  have d1 := Int.emod_def (a + u) P
  have d2 := Int.emod_def (a + u') P
  have hd : u - u' = P * ((a + u) / P - (a + u') / P) := by rw [Int.mul_sub]; omega
  have := mul_small_zero P ((a + u) / P - (a + u') / P) hP (by omega) (by omega)
  rw [this, Int.mul_zero] at hd
  omega

theorem tr71_add (a b : Nat → Int) : tr71 (fun k => a k + b k) = tr71 a + tr71 b := by
  simp only [tr71, sumTo_add]; omega

/-- Reducing coefficients modulo `P` preserves the trace modulo `P`; with `Tr(H) = 0 mod P`,
`Tr(h) = Tr(g) mod P` for `h = (H + g) mod P`. -/
theorem tr71_mask_mod (P : Int) (H g h : Nat → Int) (hH : tr71 H % P = 0)
    (hh : ∀ k, k < 70 → h k = (H k + g k) % P) : tr71 h % P = tr71 g % P := by
  have e1 : tr71 h = tr71 (fun k => (H k + g k) - P * ((H k + g k) / P)) :=
    tr71_congr (fun k hk => by rw [hh k hk, Int.emod_def])
  rw [tr71_sub (fun k => H k + g k) (fun k => P * ((H k + g k) / P)), tr71_add,
    tr71_scale] at e1
  have e2 := Int.emod_def (tr71 H) P
  rw [hH] at e2
  have e3 : tr71 h = tr71 g + P * (tr71 H / P - tr71 (fun k => (H k + g k) / P)) := by
    rw [Int.mul_sub]; omega
  rw [e3, Int.add_mul_emod_self_left]

/-- Coefficient vectors. -/
abbrev Vec := Nat → Int

/-- `(A v)_r = sum_{i<n} A r i * v i`. -/
def matVec (A : Nat → Nat → Int) (n : Nat) (v : Vec) (r : Nat) : Int :=
  sumTo n (fun i => A r i * v i)

/-- Coordinates `< n` uniform in `[0, P)`, the rest zero. -/
def modBox (P : Int) (n : Nat) (v : Vec) : Prop :=
  ∀ i, (i < n → 0 ≤ v i ∧ v i < P) ∧ (n ≤ i → v i = 0)

/-- Coordinates `< n` in `[-L, L]`, the rest zero. -/
def symBox (L : Int) (n : Nat) (v : Vec) : Prop :=
  ∀ i, (i < n → -L ≤ v i ∧ v i ≤ L) ∧ (n ≤ i → v i = 0)

/-- Coordinates `< n` in `[-K/2, K/2)`, the rest zero. -/
def winBox (K : Int) (n : Nat) (v : Vec) : Prop :=
  ∀ i, (i < n → inWindow K (v i)) ∧ (n ≤ i → v i = 0)

/-- Public parameters and public statement data. -/
structure Params where
  /-- modulus of the hybrid-uniform values (`2^61 - 2^54 + 1` on the wire) -/
  P : Int
  /-- low-bits modulus of the first projection -/
  K : Int
  nT : Nat
  nS : Nat
  nB : Nat
  nZ : Nat
  nSw : Nat
  nBw : Nat
  Mb : Int
  Bb : Int
  M : Int
  B : Int
  cmax : Int
  Pi : Nat → Nat → Int
  Pibar : Nat → Nat → Int
  A : Nat → Nat → Int
  /-- public image `t = A x` -/
  t : Vec

/-- Challenge space: nonzero, `|c| <= cmax`. -/
def chal (pp : Params) (c : Int) : Prop := c ≠ 0 ∧ -pp.cmax ≤ c ∧ c ≤ pp.cmax

/-- Witness: `s` (first projection), `b` (binary vector, second projection), `x` (short secret). -/
structure Wit where
  s : Vec
  b : Vec
  x : Vec

/-- Public functions available to the simulator. -/
structure PubFns (FS FV TL : Type) where
  simFront : FS → FV
  verEq : Int → Vec → Int → Int → Prop
  solveU : Int → Vec → Int → Int
  tail : Vec → TL

/-- Prover-side functions (may read the witness). -/
structure ProverFns (FC FS FV : Type) where
  realFront : Wit → FC → FV
  recodeFront : Wit → FC → FS
  Hf : Wit → Vec
  Qy : Vec → Int
  proverU : Wit → Vec → Int → Int → Int

/-- Real coins: front-end coins, the hybrid-uniform `ts, g, tv, mask`, the low-bits mask `ubar`,
the box masks `ybar, y`, and the verifier challenge `c`. -/
structure RealCoins (FC : Type) where
  fc : FC
  ts : Vec
  g : Vec
  ubar : Vec
  tv : Vec
  ybar : Vec
  y : Vec
  c : Int
  mask : Int

/-- Simulator coins. -/
structure SimCoins (FS : Type) where
  fs : FS
  ts : Vec
  h : Vec
  v0 : Vec
  tv : Vec
  zbar : Vec
  z : Vec
  c : Int
  v : Int

/-- The wire transcript. -/
structure Transcript (FV TL : Type) where
  front : FV
  ts : Vec
  tau : Int
  v0 : Vec
  tv : Vec
  zbar : Vec
  h : Vec
  w : Vec
  u : Int
  v : Int
  z : Vec
  tail : TL

section Hvzk

variable {FC FS FV TL : Type}

def zOf (pp : Params) (wit : Wit) (y : Vec) (c : Int) : Vec :=
  fun i => if i < pp.nZ then y i + c * wit.x i else 0

def hOf (pp : Params) (pv : ProverFns FC FS FV) (wit : Wit) (g : Vec) : Vec :=
  fun i => if i < 70 then (pv.Hf wit i + g i) % pp.P else 0

def v0Of (pp : Params) (wit : Wit) (ubar : Vec) : Vec :=
  fun i => if i < pp.nS then bmod (matVec pp.Pi pp.nSw wit.s i + ubar i) pp.K else 0

def zbarOf (pp : Params) (wit : Wit) (ybar : Vec) : Vec :=
  fun i => if i < pp.nB then matVec pp.Pibar pp.nBw wit.b i + ybar i else 0

def vOf (pp : Params) (pv : ProverFns FC FS FV) (y : Vec) (mask : Int) : Int :=
  (pv.Qy y + mask) % pp.P

/-- The real transcript, computed from the witness with the protocol formulas. -/
def realT (pp : Params) (pub : PubFns FS FV TL) (pv : ProverFns FC FS FV) (wit : Wit)
    (rc : RealCoins FC) : Transcript FV TL where
  front := pv.realFront wit rc.fc
  ts := rc.ts
  tau := tr71 rc.g % pp.P
  v0 := v0Of pp wit rc.ubar
  tv := rc.tv
  zbar := zbarOf pp wit rc.ybar
  h := hOf pp pv wit rc.g
  w := matVec pp.A pp.nZ rc.y
  u := pv.proverU wit rc.y rc.c rc.mask
  v := vOf pp pv rc.y rc.mask
  z := zOf pp wit rc.y rc.c
  tail := pub.tail (zOf pp wit rc.y rc.c)

/-- The simulator: public data and simulator coins only. -/
def simT (pp : Params) (pub : PubFns FS FV TL) (sc : SimCoins FS) : Transcript FV TL where
  front := pub.simFront sc.fs
  ts := sc.ts
  tau := tr71 sc.h % pp.P
  v0 := sc.v0
  tv := sc.tv
  zbar := sc.zbar
  h := sc.h
  w := fun r => matVec pp.A pp.nZ sc.z r - sc.c * pp.t r
  u := pub.solveU sc.c sc.z sc.v
  v := sc.v
  z := sc.z
  tail := pub.tail sc.z

/-- Coin recoding (analysis only). -/
def recode (pp : Params) (pv : ProverFns FC FS FV) (wit : Wit) (rc : RealCoins FC) : SimCoins FS where
  fs := pv.recodeFront wit rc.fc
  ts := rc.ts
  h := hOf pp pv wit rc.g
  v0 := v0Of pp wit rc.ubar
  tv := rc.tv
  zbar := zbarOf pp wit rc.ybar
  z := zOf pp wit rc.y rc.c
  c := rc.c
  v := vOf pp pv rc.y rc.mask

/-- Real coin tuples that pass both rejection steps. -/
def realOK (pp : Params) (wit : Wit) (rc : RealCoins FC) : Prop :=
  modBox pp.P pp.nT rc.ts ∧ modBox pp.P pp.nT rc.tv ∧ modBox pp.P 70 rc.g ∧
  winBox pp.K pp.nS rc.ubar ∧ symBox pp.Mb pp.nB rc.ybar ∧ symBox pp.M pp.nZ rc.y ∧
  chal pp rc.c ∧ (0 ≤ rc.mask ∧ rc.mask < pp.P) ∧
  symBox (pp.Mb - pp.Bb) pp.nB (zbarOf pp wit rc.ybar) ∧
  symBox (pp.M - pp.B) pp.nZ (zOf pp wit rc.y rc.c)

/-- The simulator's coin space (all uniform). -/
def simOK (pp : Params) (sc : SimCoins FS) : Prop :=
  modBox pp.P pp.nT sc.ts ∧ modBox pp.P pp.nT sc.tv ∧ modBox pp.P 70 sc.h ∧
  winBox pp.K pp.nS sc.v0 ∧ symBox (pp.Mb - pp.Bb) pp.nB sc.zbar ∧
  symBox (pp.M - pp.B) pp.nZ sc.z ∧ chal pp sc.c ∧ (0 ≤ sc.v ∧ sc.v < pp.P)

/-- Honest-witness and public-function hypotheses. -/
structure Honest (pp : Params) (pub : PubFns FS FV TL) (pv : ProverFns FC FS FV) (wit : Wit) :
    Prop where
  hP : 0 < pp.P
  hK : 0 < pp.K
  hKev : pp.K % 2 = 0
  hBb : ∀ i, i < pp.nB → -pp.Bb ≤ matVec pp.Pibar pp.nBw wit.b i ∧
    matVec pp.Pibar pp.nBw wit.b i ≤ pp.Bb
  hB : ∀ c, chal pp c → ∀ i, i < pp.nZ → -pp.B ≤ c * wit.x i ∧ c * wit.x i ≤ pp.B
  /-- `Tr(H(wit)) = 0`. -/
  htr : tr71 (pv.Hf wit) % pp.P = 0
  /-- `t = A x`. -/
  ht : ∀ r, pp.t r = matVec pp.A pp.nZ wit.x r
  /-- completeness of the verifier equation for the honest `u` -/
  hcomp : ∀ y c mask, chal pp c →
    pub.verEq c (zOf pp wit y c) (pv.proverU wit y c mask) (vOf pp pv y mask)
  /-- unique solvability of the verifier equation in `u` -/
  hsolve : ∀ c z u v, chal pp c → (pub.verEq c z u v ↔ u = pub.solveU c z v)
  /-- the front end is perfectly simulatable (established separately) -/
  hfront : ∀ fc, pv.realFront wit fc = pub.simFront (pv.recodeFront wit fc)
  hfinj : ∀ fc fc', pv.recodeFront wit fc = pv.recodeFront wit fc' → fc = fc'
  hfsurj : ∀ fs, ∃ fc, pv.recodeFront wit fc = fs

theorem matVec_zOf (pp : Params) (wit : Wit) (y : Vec) (c : Int) (r : Nat) :
    matVec pp.A pp.nZ (zOf pp wit y c) r
      = matVec pp.A pp.nZ y r + c * matVec pp.A pp.nZ wit.x r := by
  unfold matVec
  rw [← sumTo_mul_left, ← sumTo_add]
  apply sumTo_congr; intro i hi
  simp only [zOf, hi, ↓reduceIte]
  grind

theorem real_eq_sim (pp : Params) (pub : PubFns FS FV TL) (pv : ProverFns FC FS FV) (wit : Wit)
    (hw : Honest pp pub pv wit) (rc : RealCoins FC) (hok : realOK pp wit rc) :
    realT pp pub pv wit rc = simT pp pub (recode pp pv wit rc) := by
  obtain ⟨_, _, _, _, _, _, hc, _, _, _⟩ := hok
  simp only [realT, simT, recode]
  congr 1
  · exact hw.hfront rc.fc
  · exact (tr71_mask_mod pp.P (pv.Hf wit) rc.g (hOf pp pv wit rc.g) hw.htr
      (fun k hk => by simp [hOf, hk])).symm
  · funext r
    rw [matVec_zOf, hw.ht r]
    omega
  · exact (hw.hsolve rc.c _ _ _ hc).mp (hw.hcomp rc.y rc.c rc.mask hc)

theorem recode_ok (pp : Params) (pv : ProverFns FC FS FV) (wit : Wit) (hw : Honest pp pub pv wit)
    (rc : RealCoins FC) (hok : realOK pp wit rc) : simOK pp (recode pp pv wit rc) := by
  obtain ⟨hts, htv, _, _, _, _, hc, _, hzb, hz⟩ := hok
  refine ⟨hts, htv, ?_, ?_, hzb, hz, hc, emod_range _ _ hw.hP⟩
  · intro i
    constructor
    · intro hi; simp only [recode, hOf, hi, ↓reduceIte]; exact emod_range _ _ hw.hP
    · intro hi; simp only [recode, hOf, show ¬ i < 70 by omega, ↓reduceIte]
  · intro i
    constructor
    · intro hi; simp only [recode, v0Of, hi, ↓reduceIte]
      exact (bmod_spec _ _ hw.hK hw.hKev).2
    · intro hi; simp only [recode, v0Of, show ¬ i < pp.nS by omega, ↓reduceIte]

theorem recode_injective (pp : Params) (pv : ProverFns FC FS FV) (wit : Wit)
    (hw : Honest pp pub pv wit) (rc1 rc2 : RealCoins FC) (h1 : realOK pp wit rc1)
    (h2 : realOK pp wit rc2) (h : recode pp pv wit rc1 = recode pp pv wit rc2) : rc1 = rc2 := by
  rcases rc1 with ⟨fc1, ts1, g1, ub1, tv1, yb1, y1, c1, m1⟩
  rcases rc2 with ⟨fc2, ts2, g2, ub2, tv2, yb2, y2, c2, m2⟩
  obtain ⟨_, _, hg1, hu1, hyb1, hy1, _, hm1, _, _⟩ := h1
  obtain ⟨_, _, hg2, hu2, hyb2, hy2, _, hm2, _, _⟩ := h2
  simp only [recode, SimCoins.mk.injEq] at h
  obtain ⟨hfs, hts, hh, hv0, htv, hzb, hz, hc, hv⟩ := h
  simp only at hg1 hu1 hyb1 hy1 hm1 hg2 hu2 hyb2 hy2 hm2
  subst hts htv hc
  have hg : g1 = g2 := by
    funext i
    by_cases hi : i < 70
    · have := congrFun hh i
      simp only [hOf, hi, ↓reduceIte] at this
      exact modAdd_unique pp.P _ _ _ hw.hP ((hg1 i).1 hi) ((hg2 i).1 hi) this
    · rw [(hg1 i).2 (by omega), (hg2 i).2 (by omega)]
  have hub : ub1 = ub2 := by
    funext i
    by_cases hi : i < pp.nS
    · have := congrFun hv0 i
      simp only [v0Of, hi, ↓reduceIte] at this
      exact masked_lowbits_preimage_unique pp.K _ _ _ hw.hK hw.hKev ((hu1 i).1 hi) ((hu2 i).1 hi)
        this
    · rw [(hu1 i).2 (by omega), (hu2 i).2 (by omega)]
  have hyb : yb1 = yb2 := by
    funext i
    by_cases hi : i < pp.nB
    · have := congrFun hzb i
      simp only [zbarOf, hi, ↓reduceIte] at this
      omega
    · rw [(hyb1 i).2 (by omega), (hyb2 i).2 (by omega)]
  have hy : y1 = y2 := by
    funext i
    by_cases hi : i < pp.nZ
    · have := congrFun hz i
      simp only [zOf, hi, ↓reduceIte] at this
      omega
    · rw [(hy1 i).2 (by omega), (hy2 i).2 (by omega)]
  subst hy
  have hm : m1 = m2 := modAdd_unique pp.P _ _ _ hw.hP hm1 hm2 hv
  rw [hw.hfinj fc1 fc2 hfs, hg, hub, hyb, hm]

theorem recode_surjective (pp : Params) (pv : ProverFns FC FS FV) (wit : Wit)
    (hw : Honest pp pub pv wit) (sc : SimCoins FS) (hs : simOK pp sc) :
    ∃ rc, realOK pp wit rc ∧ recode pp pv wit rc = sc := by
  obtain ⟨hts, htv, hh, hv0, hzb, hz, hc, hv⟩ := hs
  obtain ⟨fc, hfc⟩ := hw.hfsurj sc.fs
  let y : Vec := fun i => if i < pp.nZ then sc.z i - sc.c * wit.x i else 0
  let rc : RealCoins FC :=
    { fc := fc, ts := sc.ts, tv := sc.tv, c := sc.c, y := y
      g := fun i => if i < 70 then (sc.h i - pv.Hf wit i) % pp.P else 0
      ubar := fun i => if i < pp.nS then bmod (sc.v0 i - matVec pp.Pi pp.nSw wit.s i) pp.K else 0
      ybar := fun i => if i < pp.nB then sc.zbar i - matVec pp.Pibar pp.nBw wit.b i else 0
      mask := (sc.v - pv.Qy y) % pp.P }
  have hzOf : zOf pp wit y sc.c = sc.z := by
    funext i
    by_cases hi : i < pp.nZ
    · simp only [zOf, y, hi, ↓reduceIte]; omega
    · simp only [zOf, hi, ↓reduceIte]; rw [(hz i).2 (by omega)]
  have hzbOf : zbarOf pp wit rc.ybar = sc.zbar := by
    funext i
    by_cases hi : i < pp.nB
    · simp only [zbarOf, rc, hi, ↓reduceIte]; omega
    · simp only [zbarOf, hi, ↓reduceIte]; rw [(hzb i).2 (by omega)]
  refine ⟨rc, ⟨hts, htv, ?_, ?_, ?_, ?_, hc, emod_range _ _ hw.hP, ?_, ?_⟩, ?_⟩
  · intro i; constructor
    · intro hi; simp only [rc, hi, ↓reduceIte]; exact emod_range _ _ hw.hP
    · intro hi; simp only [rc, show ¬ i < 70 by omega, ↓reduceIte]
  · intro i; constructor
    · intro hi; simp only [rc, hi, ↓reduceIte]; exact (bmod_spec _ _ hw.hK hw.hKev).2
    · intro hi; simp only [rc, show ¬ i < pp.nS by omega, ↓reduceIte]
  · intro i; constructor
    · intro hi; simp only [rc, hi, ↓reduceIte]
      have := (hzb i).1 hi; have := hw.hBb i hi; omega
    · intro hi; simp only [rc, show ¬ i < pp.nB by omega, ↓reduceIte]
  · intro i; constructor
    · intro hi; simp only [rc, y, hi, ↓reduceIte]
      have := (hz i).1 hi; have := hw.hB sc.c hc i hi; omega
    · intro hi; simp only [rc, y, show ¬ i < pp.nZ by omega, ↓reduceIte]
  · rw [hzbOf]; exact hzb
  · show symBox (pp.M - pp.B) pp.nZ (zOf pp wit y sc.c)
    rw [hzOf]; exact hz
  · rcases sc with ⟨fs, ts, h, v0, tv, zbar, z, c, v⟩
    simp only [recode, SimCoins.mk.injEq]
    simp only at hh hv0 hv hfc hzOf hzbOf
    refine ⟨hfc, rfl, ?_, ?_, rfl, hzbOf, hzOf, rfl, ?_⟩
    · funext i
      by_cases hi : i < 70
      · simp only [hOf, rc, hi, ↓reduceIte]
        exact modAdd_inv pp.P _ _ ((hh i).1 hi).1 ((hh i).1 hi).2
      · simp only [hOf, hi, ↓reduceIte]; rw [(hh i).2 (by omega)]
    · funext i
      by_cases hi : i < pp.nS
      · simp only [v0Of, rc, hi, ↓reduceIte]
        exact bmod_inv pp.K _ _ hw.hK hw.hKev ((hv0 i).1 hi)
      · simp only [v0Of, hi, ↓reduceIte]; rw [(hv0 i).2 (by omega)]
    · exact modAdd_inv pp.P _ _ hv.1 hv.2

/-- **Theorem F (perfect HVZK of the whole wire transcript, MLWE hybrid).** For an honest witness:
every accepted real coin tuple gives `real = sim (recode coins)` with `recode coins` in the
simulator's coin space, and `recode` is a bijection from accepted real coins onto that space
(injective and surjective). The simulator `simT` takes only public data and its own coins. -/
theorem slbz_v2_end_to_end_hvzk_simulatable (pp : Params) (pub : PubFns FS FV TL)
    (pv : ProverFns FC FS FV) (wit : Wit) (hw : Honest pp pub pv wit) :
    (∀ rc, realOK pp wit rc →
      realT pp pub pv wit rc = simT pp pub (recode pp pv wit rc) ∧
      simOK pp (recode pp pv wit rc)) ∧
    (∀ rc1 rc2, realOK pp wit rc1 → realOK pp wit rc2 →
      recode pp pv wit rc1 = recode pp pv wit rc2 → rc1 = rc2) ∧
    (∀ sc, simOK pp sc → ∃ rc, realOK pp wit rc ∧ recode pp pv wit rc = sc) :=
  ⟨fun rc h => ⟨real_eq_sim pp pub pv wit hw rc h, recode_ok pp pv wit hw rc h⟩,
   fun rc1 rc2 h1 h2 h => recode_injective pp pv wit hw rc1 rc2 h1 h2 h,
   fun sc hs => recode_surjective pp pv wit hw sc hs⟩

end Hvzk

/-! ## Non-vacuity of Theorem F -/

/-- Corollary of Theorem F: two honest witnesses for the same public data produce the same set of
accepted real transcripts. -/
theorem transcripts_independent_of_witness {FC FS FV TL : Type} (pp : Params)
    (pub : PubFns FS FV TL) (pv : ProverFns FC FS FV) (wit1 wit2 : Wit)
    (h1 : Honest pp pub pv wit1) (h2 : Honest pp pub pv wit2) (T : Transcript FV TL) :
    (∃ rc, realOK pp wit1 rc ∧ realT pp pub pv wit1 rc = T) ↔
      (∃ rc, realOK pp wit2 rc ∧ realT pp pub pv wit2 rc = T) := by
  have dir : ∀ wa wb, Honest pp pub pv wa → Honest pp pub pv wb →
      (∃ rc, realOK pp wa rc ∧ realT pp pub pv wa rc = T) →
      (∃ rc, realOK pp wb rc ∧ realT pp pub pv wb rc = T) := by
    intro wa wb ha hb ⟨rc, hok, hT⟩
    obtain ⟨rc', hok', hrec⟩ := recode_surjective pp pv wb hb _ (recode_ok pp pv wa ha rc hok)
    refine ⟨rc', hok', ?_⟩
    rw [real_eq_sim pp pub pv wb hb rc' hok', hrec, ← real_eq_sim pp pub pv wa ha rc hok, hT]
  exact ⟨dir wit1 wit2 h1 h2, dir wit2 wit1 h2 h1⟩

/-- A small concrete instance: `P = 7`, `K = 2`, `A` the all-ones `1 x 2` row, `t = 1`. -/
def exPP : Params where
  P := 7
  K := 2
  nT := 1
  nS := 1
  nB := 1
  nZ := 2
  nSw := 1
  nBw := 1
  Mb := 2
  Bb := 1
  M := 2
  B := 1
  cmax := 1
  Pi := fun _ _ => 1
  Pibar := fun _ _ => 1
  A := fun _ _ => 1
  t := fun _ => 1

def exQz (z : Vec) : Int := z 0 + z 1

/-- Verifier relation `c u + v = z_0 + z_1`, solved by `u = c (z_0 + z_1 - v)` for `c = ±1`. -/
def exPub : PubFns Unit Unit Int where
  simFront := fun _ => ()
  verEq := fun c z u v => c * u + v = exQz z
  solveU := fun c z v => c * (exQz z - v)
  tail := fun z => z 0 - z 1

/-- `H(wit)` is the constant `x_0`: `Tr = 70 x_0 = 0 mod 7`. -/
def exPv : ProverFns Unit Unit Unit where
  realFront := fun _ _ => ()
  recodeFront := fun _ fc => fc
  Hf := fun wit => constR (wit.x 0)
  Qy := fun y => y 0
  proverU := fun wit y c mask => c * (exQz (zOf exPP wit y c) - (y 0 + mask) % exPP.P)

def exWit1 : Wit where
  s := fun _ => 0
  b := fun _ => 1
  x := fun i => if i = 0 then 1 else 0

def exWit2 : Wit where
  s := fun _ => 3
  b := fun _ => -1
  x := fun i => if i = 1 then 1 else 0

theorem exChal (c : Int) (hc : chal exPP c) : c = 1 ∨ c = -1 := by
  obtain ⟨h0, h1, h2⟩ := hc
  simp only [exPP] at h1 h2
  omega

theorem ex_honest (wit : Wit) (hx : ∀ i, i < 2 → 0 ≤ wit.x i ∧ wit.x i ≤ 1)
    (hx1 : wit.x 0 + wit.x 1 = 1) (hb : -1 ≤ wit.b 0 ∧ wit.b 0 ≤ 1) :
    Honest exPP exPub exPv wit where
  hP := by decide
  hK := by decide
  hKev := by decide
  hBb := by
    intro i hi
    have : i = 0 := by simp only [exPP] at hi; omega
    subst this
    simp [matVec, sumTo, exPP]
    omega
  hB := by
    intro c hc i hi
    simp only [exPP] at hi ⊢
    have := hx i hi
    rcases exChal c hc with rfl | rfl <;> omega
  htr := by
    show tr71 (constR (wit.x 0)) % 7 = 0
    rw [tr71_const]; omega
  ht := by
    intro r
    simp [matVec, sumTo, exPP]
    omega
  hcomp := by
    intro y c mask hc
    show c * (c * (exQz (zOf exPP wit y c) - (y 0 + mask) % 7)) + (y 0 + mask) % 7
      = exQz (zOf exPP wit y c)
    rcases exChal c hc with rfl | rfl <;> omega
  hsolve := by
    intro c z u v hc
    show c * u + v = exQz z ↔ u = c * (exQz z - v)
    rcases exChal c hc with rfl | rfl <;> constructor <;> intro h <;> omega
  hfront := fun _ => rfl
  hfinj := fun _ _ h => h
  hfsurj := fun fs => ⟨fs, rfl⟩

theorem ex_realOK (wit : Wit) (hx : ∀ i, i < 2 → 0 ≤ wit.x i ∧ wit.x i ≤ 1)
    (hb : -1 ≤ wit.b 0 ∧ wit.b 0 ≤ 1) :
    realOK exPP wit
      ({ fc := (), ts := fun _ => 0, g := fun _ => 0, ubar := fun _ => 0, tv := fun _ => 0,
         ybar := fun _ => 0, y := fun _ => 0, c := 1, mask := 0 } : RealCoins Unit) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp [exPP]
  · intro i; simp [exPP]
  · intro i; simp [exPP]
  · intro i; simp [exPP, inWindow]
  · intro i; simp [exPP]
  · intro i; simp [exPP]
  · simp [chal, exPP]
  · simp [exPP]
  · intro i
    constructor
    · intro hi
      have : i = 0 := by simp only [exPP] at hi; omega
      subst this
      simp [zbarOf, matVec, sumTo, exPP]
      omega
    · intro hi
      simp only [exPP] at hi
      simp [zbarOf, exPP, show ¬ i < 1 by omega]
  · intro i
    constructor
    · intro hi
      simp only [exPP] at hi
      have := hx i hi
      simp [zOf, exPP, hi]
      omega
    · intro hi
      simp only [exPP] at hi
      simp [zOf, exPP, show ¬ i < 2 by omega]

theorem exWit_ne : exWit1 ≠ exWit2 := by
  intro h
  have := congrArg (fun w => w.x 0) h
  simp [exWit1, exWit2] at this

/-- **Theorem F is not vacuous.** In the concrete instance both witnesses are honest, distinct,
have accepted real coins, and give the same set of accepted real transcripts. -/
theorem slbz_v2_hvzk_nonvacuous :
    Honest exPP exPub exPv exWit1 ∧ Honest exPP exPub exPv exWit2 ∧ exWit1 ≠ exWit2 ∧
    (∃ rc : RealCoins Unit, realOK exPP exWit1 rc) ∧
    (∃ rc : RealCoins Unit, realOK exPP exWit2 rc) ∧
    ∀ T : Transcript Unit Int,
      (∃ rc, realOK exPP exWit1 rc ∧ realT exPP exPub exPv exWit1 rc = T) ↔
        (∃ rc, realOK exPP exWit2 rc ∧ realT exPP exPub exPv exWit2 rc = T) := by
  have hx1 : ∀ i, i < 2 → 0 ≤ exWit1.x i ∧ exWit1.x i ≤ 1 := by
    intro i _; simp only [exWit1]; split <;> omega
  have hx2 : ∀ i, i < 2 → 0 ≤ exWit2.x i ∧ exWit2.x i ≤ 1 := by
    intro i _; simp only [exWit2]; split <;> omega
  have hb1 : -1 ≤ exWit1.b 0 ∧ exWit1.b 0 ≤ 1 := by decide
  have hb2 : -1 ≤ exWit2.b 0 ∧ exWit2.b 0 ≤ 1 := by decide
  have H1 := ex_honest exWit1 hx1 (by decide) hb1
  have H2 := ex_honest exWit2 hx2 (by decide) hb2
  exact ⟨H1, H2, exWit_ne, ⟨_, ex_realOK exWit1 hx1 hb1⟩, ⟨_, ex_realOK exWit2 hx2 hb2⟩,
    fun T => transcripts_independent_of_witness exPP exPub exPv exWit1 exWit2 H1 H2 T⟩

/-- The Mersenne modulus would give a different ring, even for this single reduction. -/
#tooth tooth_p61_reduction :
    ((2 : Int) ^ 61 - 1) % (2 ^ 61 - 2 ^ 54 + 1) = 2 ^ 54 - 2 ∧
    ((2 : Int) ^ 61 - 1) % (2 ^ 61 - 2 ^ 54 + 1) ≠ 0 := by decide

#assert_std_axioms sumTo_succ sumTo_congr sumTo_add sumTo_sub sumTo_mul_left sumTo_mul_right sumTo_const
#assert_std_axioms sumTo_swap sumTo_ite_eq ite_congr_iff sumTo_succ_left sumTo_reflect sumTo_reflect71
#assert_std_axioms cycW_congr cycW_add cycW_sub cycW_mul_left cycW_slice cycW_total cycW_col cycW_row
#assert_std_axioms sumTo_ext ext_conj71 conj71_involutive sum70_conj71 cycFull_rev cycFull_shift conj71_mul
#assert_std_axioms tr71_mulPhi71 cycFull_total cycFull_conj_zero phi71_trace_conj_identity tr71_sub
#assert_std_axioms tr71_scale tr71_congr mulPhi71_scale mulPhi71_const_left tr71_const mulPhi71_const_const
#assert_std_axioms tr71_const_negX sumTo_pad dot_sub_sum binary_chain_identity binary_chain_identity_multi
#assert_std_axioms sumTo_le sumTo_eq_zero_of_nonneg binTerm_nonneg binTerm_le eq_zero_of_dvd_small
#assert_std_axioms binary_of_dvd_noWrap p61_coprime_70_71sq p61_bezout p61_dvd_cancel p61_dvd_cancel_71sq
#assert_std_axioms mul_small_zero bmod_spec bmod_of_window bmod_add_mul bmod_inv
#assert_std_axioms masked_lowbits_preimage_exists masked_lowbits_preimage_unique masked_lowbits_bijection
#assert_std_axioms carry_ternary carry_bits projection_rhs_bound two_pow_pos bits_recompose_range
#assert_std_axioms shift_row_exclusive winB_iff rowW_true rowW_le shift_row_weight_le_half shift_rows_core
#assert_std_axioms shift_row_long matW_true shift_rows_count shift_proj_256 box_preimage_exists
#assert_std_axioms longMod_iff longMod_of_centered shippedQ_pos shipped_longMod shipped_shift_proj_256
#assert_std_axioms box_preimage_unique box_rejection_exact emod_range modAdd_inv modAdd_unique tr71_add
#assert_std_axioms tr71_mask_mod matVec_zOf real_eq_sim recode_ok recode_injective recode_surjective
#assert_std_axioms slbz_v2_end_to_end_hvzk_simulatable transcripts_independent_of_witness exChal ex_honest
#assert_std_axioms ex_realOK exWit_ne slbz_v2_hvzk_nonvacuous tooth_p61_reduction

end Dsig.Crypto.Phi71LnpLiteZk
