-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSharedAlg
import Dsig.Crypto.RmfeBinExt320
import Dsig.BinField.ChallengeField
import Dsig.Tactics.FieldAlg
import Dsig.Tactics.KernelDecide
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# `Dsig.Piop.TwistFrobeniusOneHot`: one-hotness of bit rows from two evaluations

A digit of an address is a row `a : {0,1}^m → {0,1}` of indicator bits per cycle. Over a field of
characteristic two "the row sums to one" only says that its weight is odd, so a protocol checks the
collision polynomial of Twist and Shout (ePrint 2025/105),

    Δ(j; r, s) = A~(r, j) A~(s, j) - Σ_u A(u, j) eq(r, u) eq(s, u),

which vanishes in `(r, s)` exactly when row `j` has weight at most one. Magnetar (Setty 2026, section
4.4) takes `s = r^2`, coordinate by coordinate. The entries are bits, so the Frobenius map gives
`A~(r^2, j) = A~(r, j)^2`, and `eq(r, u)^3 = C(r) eq(r', u)` with `c_h = 1 + r_h + r_h^2`,
`r'_h = r_h^3 / c_h`, `C(r) = Π c_h`. The polynomial becomes

    Δ*(j; r) = A~(r, j)^3 + C(r) A~(r', j).

* `mle_frobenius_bit`, `eq_cube_diagonal`, `deltaStar_eq_delta`: the three identities.
* `frobForm`: `Σ_{k,k'} M(k, k') eq(r, k) eq(r^2, k')` for any table `M`; `frobForm_zero_count` bounds
  its zeros by `3 m |S|^(m-1)` when `M` is not zero. `Δ*` is this form at the table of pairs of
  distinct set positions (`deltaStar_eq_frobForm`).
* `deltaStar_zero_iff_atMostOne`: `Δ*` vanishes on `S^m` iff the row has weight at most one.
* `frobenius_onehot_sound`: the protocol (`r`, `ρ`, a sum-check of degree 4 over the cycles, two
  evaluations of the committed table) accepts a table with a row of weight two or more on at most a
  `(3m + 5n) / |S|` fraction of the challenges.

`S` is any duplicate-free list of field elements with `1 + x + x^2 ≠ 0`. The field `GF(2^192)` has two
elements that fail this (the primitive cube roots of one, in its subfield `GF(4)`), and so has
`GF(2^320)`; a verifier draws again when it meets one.
-/

namespace Dsig.Piop.Twist.FrobOneHot

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing Dsig.Piop.Twist.Shared

/-! ## 1. Squares, cubes and the diagonal -/

section Ring

variable {R : Type} [LawfulCommRing R]

def sq (x : R) : R := mul x x
def cube (x : R) : R := mul (mul x x) x

/-- `c = 1 + x + x^2`. -/
def cyc (x : R) : R := add (add one x) (mul x x)

/-- `C(r) = Π_h (1 + r_h + r_h^2)`. -/
def cycProd : List R → R
  | [] => one
  | r :: rs => mul (cyc r) (cycProd rs)

/-- An equality up to a multiple of `1 + 1`. -/
theorem eq_of_two_mul (h2 : Char2 R) (q : R) {a b : R} (h : a = add b (mul (add one one) q)) : a = b := by
  rw [h, h2, zero_mul, add_zero]

theorem foldLow_sq (h2 : Char2 R) (v : Nat → R) (r : R) (j : Nat) :
    sq (foldLow v r j) = foldLow (fun k => sq (v k)) (sq r) j := by
  apply eq_of_two_mul h2 (add (mul (mul r r) (sub (mul (v (2 * j)) (v (2 * j))) (mul (v (2 * j + 1)) (v (2 * j)))))
    (mul (mul (v (2 * j)) r) (sub (v (2 * j + 1)) (v (2 * j)))))
  simp only [sq, foldLow]
  field_alg

/-- Squaring is a ring map in characteristic two, so it passes through a multilinear extension. -/
theorem mle_sq (h2 : Char2 R) : ∀ (rs : List R) (v : Nat → R),
    sq (mle v rs) = mle (fun k => sq (v k)) (rs.map sq)
  | [], _ => rfl
  | r :: rs, v => by
    show sq (mle (foldLow v r) rs) = mle (foldLow (fun k => sq (v k)) (sq r)) (rs.map sq)
    rw [mle_sq h2 rs]
    congr 1
    funext j
    exact foldLow_sq h2 v r j

/-- A row of bits on `m` variables. -/
def IsBits (a : Nat → R) (m : Nat) : Prop := ∀ k, k < 2 ^ m → a k = zero ∨ a k = one

theorem sq_of_bit {x : R} (h : x = zero ∨ x = one) : sq x = x := by
  rcases h with rfl | rfl
  · exact zero_mul _
  · exact one_mul _

/-- **The Frobenius map on a row of bits**: `a~(r^2) = a~(r)^2`. -/
theorem mle_frobenius_bit (h2 : Char2 R) (a : Nat → R) (rs : List R) (ha : IsBits a rs.length) :
    mle a (rs.map sq) = sq (mle a rs) := by
  rw [mle_sq h2]
  exact mle_congr _ (fun k hk => (sq_of_bit (ha k (by simpa using hk))).symm)

theorem eqTab_sq (h2 : Char2 R) : ∀ (rs : List R) (u : Nat), eqTab (rs.map sq) u = sq (eqTab rs u)
  | [], _ => (one_mul _).symm
  | r :: rs, u => by
    show mul (if u % 2 = 1 then sq r else sub one (sq r)) (eqTab (rs.map sq) (u / 2))
      = sq (mul (if u % 2 = 1 then r else sub one r) (eqTab rs (u / 2)))
    rw [eqTab_sq h2 rs]
    by_cases h : u % 2 = 1
    · rw [ite_eq_left h, ite_eq_left h]; unfold sq; field_alg
    · rw [ite_eq_right h, ite_eq_right h]
      apply eq_of_two_mul h2 (mul (sub r (mul r r)) (sq (eqTab rs (u / 2))))
      unfold sq; field_alg

end Ring

section Field

variable {R : Type} [LawfulField R]

/-- `r' = r^3 / (1 + r + r^2)`. -/
def rPrime (x : R) : R := mul (cube x) (LawfulField.inv (cyc x))

/-- No coordinate is a primitive cube root of one. -/
def Regular (rs : List R) : Prop := ∀ x, x ∈ rs → cyc x ≠ zero

theorem Regular.tail {r : R} {rs : List R} (h : Regular (r :: rs)) : Regular rs :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem cyc_mul_rPrime {x : R} (h : cyc x ≠ zero) : mul (cyc x) (rPrime x) = cube x := by
  unfold rPrime
  rw [← mul_assoc, mul_comm (cyc x), mul_assoc, LawfulField.mul_inv_cancel _ h, mul_one]

/-- `(1 + x)^3 = c (1 + x')`. -/
theorem cyc_mul_one_sub (h2 : Char2 R) {x : R} (h : cyc x ≠ zero) :
    mul (cyc x) (sub one (rPrime x)) = cube (sub one x) := by
  rw [mul_sub, mul_one, cyc_mul_rPrime h]
  apply eq_of_two_mul h2 (sub (mul x (add one one)) (mul x x))
  unfold cyc cube
  field_alg

/-- **The cube of the equality weight**: `eq(r, u)^3 = C(r) eq(r', u)`. -/
theorem eq_cube_diagonal (h2 : Char2 R) : ∀ (rs : List R), Regular rs → ∀ u : Nat,
    cube (eqTab rs u) = mul (cycProd rs) (eqTab (rs.map rPrime) u)
  | [], _, _ => by show mul (mul one one) one = mul one one; rw [mul_one]
  | r :: rs, h, u => by
    have ih := eq_cube_diagonal h2 rs h.tail (u / 2)
    have hr := h r List.mem_cons_self
    show cube (mul (if u % 2 = 1 then r else sub one r) (eqTab rs (u / 2)))
      = mul (mul (cyc r) (cycProd rs))
          (mul (if u % 2 = 1 then rPrime r else sub one (rPrime r)) (eqTab (rs.map rPrime) (u / 2)))
    have split : ∀ x e : R, cube (mul x e) = mul (cube x) (cube e) := fun x e => by
      unfold cube; field_alg
    have join : ∀ c d x e : R, mul (mul c d) (mul x e) = mul (mul c x) (mul d e) := fun c d x e => by
      field_alg
    rw [split, ih, join]
    by_cases hu : u % 2 = 1
    · rw [ite_eq_left hu, ite_eq_left hu, cyc_mul_rPrime hr]
    · rw [ite_eq_right hu, ite_eq_right hu, cyc_mul_one_sub h2 hr]

/-- The collision polynomial of a row at two points. -/
def delta (a : Nat → R) (r s : List R) : R :=
  sub (mul (mle a r) (mle a s)) (sumTo (fun u => mul (mul (a u) (eqTab r u)) (eqTab s u)) (2 ^ r.length))

/-- `Δ*(r) = a~(r)^3 + C(r) a~(r')`. -/
def deltaStar (a : Nat → R) (r : List R) : R :=
  add (cube (mle a r)) (mul (cycProd r) (mle a (r.map rPrime)))

/-- **`Δ*` is the collision polynomial at `s = r^2`.** -/
theorem deltaStar_eq_delta (h2 : Char2 R) (a : Nat → R) (r : List R) (ha : IsBits a r.length)
    (hr : Regular r) : deltaStar a r = delta a r (r.map sq) := by
  have hdiag : sumTo (fun u => mul (mul (a u) (eqTab r u)) (eqTab (r.map sq) u)) (2 ^ r.length)
      = mul (cycProd r) (mle a (r.map rPrime)) := by
    rw [← sum_eq_mul_eq_mle (r.map rPrime) a, List.length_map, ← sumTo_scale]
    apply sumTo_congr
    intro u _
    rw [eqTab_sq h2, ← mul_assoc (cycProd r), ← eq_cube_diagonal h2 r hr u]
    unfold cube sq; field_alg
  unfold delta deltaStar
  rw [hdiag, mle_frobenius_bit h2 a r ha, sub_char2 h2]
  congr 1
  unfold cube sq; field_alg

end Field

/-! ## 2. The form `Σ M(k, k') eq(r, k) eq(r^2, k')` -/

section Form

variable {R : Type} [LawfulCommRing R]

/-- Bind the low variable of both arguments of a table of pairs. -/
def bfold (M : Nat → Nat → R) (x y : R) : Nat → Nat → R :=
  fun k k' => foldLow (fun i' => foldLow (fun i => M i i') x k) y k'

def bAll (M : Nat → Nat → R) : List R → Nat → Nat → R
  | [] => M
  | r :: rs => bAll (bfold M r (sq r)) rs

/-- `Σ_{k, k'} M(k, k') eq(r, k) eq(r^2, k')`. -/
def frobForm (M : Nat → Nat → R) (rs : List R) : R := bAll M rs 0 0

theorem bAll_snoc (r : R) : ∀ (rs : List R) (M : Nat → Nat → R),
    bAll M (rs ++ [r]) = bfold (bAll M rs) r (sq r)
  | [], _ => rfl
  | a :: rs, M => bAll_snoc r rs (bfold M a (sq a))

/-- The four entries under a pair, as a cubic in `r`. -/
theorem bfold_cubic (M : Nat → Nat → R) (r : R) (k k' : Nat) :
    bfold M r (sq r) k k'
      = add (M (2 * k) (2 * k')) (mul r (add (sub (M (2 * k + 1) (2 * k')) (M (2 * k) (2 * k')))
          (mul r (add (sub (M (2 * k) (2 * k' + 1)) (M (2 * k) (2 * k')))
            (mul r (sub (sub (M (2 * k + 1) (2 * k' + 1)) (M (2 * k) (2 * k' + 1)))
              (sub (M (2 * k + 1) (2 * k')) (M (2 * k) (2 * k'))))))))) := by
  simp only [bfold, foldLow, sq]
  field_alg

theorem bAll_sub : ∀ (rs : List R) (M N : Nat → Nat → R),
    bAll (fun k k' => sub (M k k') (N k k')) rs = fun k k' => sub (bAll M rs k k') (bAll N rs k k')
  | [], _, _ => rfl
  | r :: rs, M, N => by
    show bAll (bfold (fun k k' => sub (M k k') (N k k')) r (sq r)) rs = _
    have : bfold (fun k k' => sub (M k k') (N k k')) r (sq r)
        = fun k k' => sub (bfold M r (sq r) k k') (bfold N r (sq r) k k') := by
      funext k k'
      simp only [bfold, foldLow, sq]
      field_alg
    rw [this, bAll_sub rs]
    rfl

theorem bAll_add : ∀ (rs : List R) (M N : Nat → Nat → R),
    bAll (fun k k' => add (M k k') (N k k')) rs = fun k k' => add (bAll M rs k k') (bAll N rs k k')
  | [], _, _ => rfl
  | r :: rs, M, N => by
    show bAll (bfold (fun k k' => add (M k k') (N k k')) r (sq r)) rs = _
    have : bfold (fun k k' => add (M k k') (N k k')) r (sq r)
        = fun k k' => add (bfold M r (sq r) k k') (bfold N r (sq r) k k') := by
      funext k k'
      simp only [bfold, foldLow, sq]
      field_alg
    rw [this, bAll_add rs]
    rfl

theorem bAll_scale (c : R) : ∀ (rs : List R) (M : Nat → Nat → R),
    bAll (fun k k' => mul c (M k k')) rs = fun k k' => mul c (bAll M rs k k')
  | [], _ => rfl
  | r :: rs, M => by
    show bAll (bfold (fun k k' => mul c (M k k')) r (sq r)) rs = _
    have : bfold (fun k k' => mul c (M k k')) r (sq r) = fun k k' => mul c (bfold M r (sq r) k k') := by
      funext k k'
      simp only [bfold, foldLow, sq]
      field_alg
    rw [this, bAll_scale c rs]
    rfl

theorem frobForm_zero : ∀ rs : List R, frobForm (fun _ _ => zero) rs = zero := by
  have h : ∀ rs : List R, bAll (fun _ _ => (zero : R)) rs = fun _ _ => zero := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      show bAll (bfold (fun _ _ => zero) r (sq r)) rs = _
      have : bfold (fun _ _ => (zero : R)) r (sq r) = fun _ _ => zero := by
        funext k k'
        simp only [bfold, foldLow, sq]
        field_alg
      rw [this, ih]
  intro rs
  exact congrFun (congrFun (h rs) 0) 0

/-- The form of a weighted sum of tables is the weighted sum of the forms. -/
theorem frobForm_sumTo (w : Nat → R) (M : Nat → Nat → Nat → R) (rs : List R) : ∀ N,
    frobForm (fun k k' => sumTo (fun j => mul (w j) (M j k k')) N) rs
      = sumTo (fun j => mul (w j) (frobForm (M j) rs)) N
  | 0 => frobForm_zero rs
  | N + 1 => by
    show bAll (fun k k' => add (sumTo (fun j => mul (w j) (M j k k')) N) (mul (w N) (M N k k'))) rs 0 0 = _
    rw [bAll_add rs (fun k k' => sumTo (fun j => mul (w j) (M j k k')) N) (fun k k' => mul (w N) (M N k k')),
      bAll_scale]
    show add (frobForm (fun k k' => sumTo (fun j => mul (w j) (M j k k')) N) rs) (mul (w N) (frobForm (M N) rs)) = _
    rw [frobForm_sumTo w M rs N]
    rfl

/-- The form depends on the entries below `2^m` alone. -/
theorem frobForm_congr : ∀ (rs : List R) (M N : Nat → Nat → R),
    (∀ k k', k < 2 ^ rs.length → k' < 2 ^ rs.length → M k k' = N k k') → frobForm M rs = frobForm N rs
  | [], _, _, h => h 0 0 (by simp) (by simp)
  | r :: rs, M, N, h => by
    refine frobForm_congr rs (bfold M r (sq r)) (bfold N r (sq r)) (fun k k' hk hk' => ?_)
    have hp : 2 ^ (r :: rs).length = 2 * 2 ^ rs.length := by rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    rw [bfold_cubic, bfold_cubic, h (2 * k) (2 * k') (by omega) (by omega),
      h (2 * k + 1) (2 * k') (by omega) (by omega), h (2 * k) (2 * k' + 1) (by omega) (by omega),
      h (2 * k + 1) (2 * k' + 1) (by omega) (by omega)]

/-- The table of a product: its form is `a~(r) b~(r^2)`. -/
theorem bAll_tensor : ∀ (rs : List R) (a b : Nat → R),
    bAll (fun k k' => mul (a k) (b k')) rs = fun k k' => mul (foldAll a rs k) (foldAll b (rs.map sq) k')
  | [], _, _ => rfl
  | r :: rs, a, b => by
    show bAll (bfold (fun k k' => mul (a k) (b k')) r (sq r)) rs = _
    have : bfold (fun k k' => mul (a k) (b k')) r (sq r)
        = fun k k' => mul (foldLow a r k) (foldLow b (sq r) k') := by
      funext k k'
      simp only [bfold, foldLow, sq]
      field_alg
    rw [this, bAll_tensor rs]
    rfl

end Form

section Diag

variable {R : Type} [LawfulField R]

/-- One step of the diagonal: `(1 + r)^3 c_0 + r^3 c_1 = c ((1 + r') c_0 + r' c_1)`. -/
theorem bfold_diag (h2 : Char2 R) (c : Nat → R) {r : R} (hr : cyc r ≠ zero) :
    bfold (fun k k' => if k = k' then c k else zero) r (sq r)
      = fun k k' => if k = k' then mul (cyc r) (foldLow c (rPrime r) k) else zero := by
  funext k k'
  rw [bfold_cubic]
  have e1 : (2 * k + 1 = 2 * k') = False := by simp; omega
  have e2 : (2 * k = 2 * k' + 1) = False := by simp; omega
  simp only [e1, e2, ite_false]
  by_cases h : k = k'
  · subst h
    simp only [ite_true]
    have hx := cyc_mul_rPrime hr
    have hy : mul (cyc r) (foldLow c (rPrime r) k)
        = add (mul (cyc r) (c (2 * k))) (mul (cube r) (sub (c (2 * k + 1)) (c (2 * k)))) := by
      rw [← hx]; unfold foldLow; field_alg
    rw [hy]
    apply eq_of_two_mul h2 (mul (sub (mul (mul r r) r) (add r (mul r r))) (c (2 * k)))
    unfold cyc cube; field_alg
  · have h1 : (2 * k = 2 * k') = False := by simp; omega
    have h3 : (2 * k + 1 = 2 * k' + 1) = False := by simp; omega
    simp only [h1, h3, h, ite_false]
    field_alg

theorem bAll_diag (h2 : Char2 R) : ∀ (rs : List R), Regular rs → ∀ c : Nat → R,
    bAll (fun k k' => if k = k' then c k else zero) rs
      = fun k k' => if k = k' then mul (cycProd rs) (foldAll c (rs.map rPrime) k) else zero
  | [], _, c => by
    funext k k'
    show (if k = k' then c k else zero) = if k = k' then mul one (c k) else zero
    rw [one_mul]
  | r :: rs, h, c => by
    show bAll (bfold (fun k k' => if k = k' then c k else zero) r (sq r)) rs = _
    rw [bfold_diag h2 c (h r List.mem_cons_self), bAll_diag h2 rs h.tail, foldAll_scale]
    funext k k'
    show (if k = k' then mul (cycProd rs) (mul (cyc r) (foldAll (foldLow c (rPrime r)) (rs.map rPrime) k)) else zero)
      = if k = k' then mul (mul (cyc r) (cycProd rs)) (foldAll (foldLow c (rPrime r)) (rs.map rPrime) k) else zero
    by_cases hk : k = k'
    · rw [ite_eq_left hk, ite_eq_left hk]; field_alg
    · rw [ite_eq_right hk, ite_eq_right hk]

/-- The pairs of distinct set positions of a row. -/
def pairTab (a : Nat → R) (k k' : Nat) : R := if k = k' then zero else mul (a k) (a k')

/-- **`Δ*` is the form of the pairs of distinct set positions.** -/
theorem deltaStar_eq_frobForm (h2 : Char2 R) (a : Nat → R) (rs : List R) (ha : IsBits a rs.length)
    (hr : Regular rs) : deltaStar a rs = frobForm (pairTab a) rs := by
  have hsplit : pairTab a
      = fun k k' => sub (mul (a k) (a k')) (if k = k' then (fun i => mul (a i) (a i)) k else zero) := by
    funext k k'
    unfold pairTab
    by_cases h : k = k'
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, LawfulCommRing.sub_self]
    · rw [ite_eq_right h, ite_eq_right h, LawfulCommRing.sub_zero]
  have hsq : mle (fun i => mul (a i) (a i)) (rs.map rPrime) = mle a (rs.map rPrime) :=
    mle_congr _ (fun k hk => sq_of_bit (ha k (by simpa using hk)))
  unfold frobForm
  rw [hsplit, bAll_sub rs (fun k k' => mul (a k) (a k'))
    (fun k k' => if k = k' then (fun i => mul (a i) (a i)) k else zero), bAll_tensor, bAll_diag h2 rs hr]
  show deltaStar a rs = sub (mul (mle a rs) (mle a (rs.map sq)))
    (mul (cycProd rs) (mle (fun i => mul (a i) (a i)) (rs.map rPrime)))
  rw [hsq, mle_frobenius_bit h2 a rs ha, sub_char2 h2]
  unfold deltaStar
  congr 1
  unfold cube sq; field_alg

end Diag

/-! ## 3. Zeros of the form -/

section Zeros

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- A cubic with a nonzero coefficient has at most three roots. -/
theorem cubic_roots_le_three (S : List R) (hS : S.Nodup) (a b c d : R)
    (h : ¬ (a = zero ∧ b = zero ∧ c = zero ∧ d = zero)) :
    (S.filter (fun r => decide (add a (mul r (add b (mul r (add c (mul r d))))) = zero))).length ≤ 3 := by
  have hz := schwartzZippel_roots_le_deg 3 ⟨[a, b, c, d]⟩ S hS (by simp) (by
    apply Classical.byContradiction
    intro hno
    apply h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Classical.byContradiction <;> intro hne <;> apply hno <;>
      exact ⟨_, by simp, hne⟩)
  have he : S.filter (fun r => decide (add a (mul r (add b (mul r (add c (mul r d))))) = zero))
      = S.filter (fun r => decide ((⟨[a, b, c, d]⟩ : UniPoly R).eval r = zero)) := by
    apply List.filter_congr
    intro r _
    show decide (add a (mul r (add b (mul r (add c (mul r d))))) = zero)
      = decide (add a (mul r (add b (mul r (add c (mul r (add d (mul r zero))))))) = zero)
    rw [LawfulCommRing.mul_zero r, add_zero]
  rw [he]; exact hz

/-- The table of pairs vanishes on `[0, 2^m)^2`. -/
def allZero2 (M : Nat → Nat → R) (m : Nat) : Bool :=
  (List.range (2 ^ m)).all (fun k => (List.range (2 ^ m)).all (fun k' => decide (M k k' = zero)))

theorem allZero2_iff (M : Nat → Nat → R) (m : Nat) :
    allZero2 M m = true ↔ ∀ k k', k < 2 ^ m → k' < 2 ^ m → M k k' = zero := by
  simp only [allZero2, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h k k' hk hk' => h k hk k' hk', fun h k hk k' hk' => h k k' hk hk'⟩

/-- At most three values of the next variable make a partially bound table vanish. -/
theorem bfold_flip (S : List R) (hS : S.Nodup) (M : Nat → Nat → R) (m : Nat)
    (hdead : allZero2 M (m + 1) = false) :
    (S.filter (fun r => allZero2 (bfold M r (sq r)) m)).length ≤ 3 := by
  obtain ⟨x, x', hx, hx', hne⟩ : ∃ x x', x < 2 ^ (m + 1) ∧ x' < 2 ^ (m + 1) ∧ M x x' ≠ zero := by
    apply Classical.byContradiction
    intro hno
    have : allZero2 M (m + 1) = true := (allZero2_iff _ _).mpr (fun k k' hk hk' => by
      apply Classical.byContradiction
      exact fun h => hno ⟨k, k', hk, hk', h⟩)
    rw [this] at hdead
    exact absurd hdead (by decide)
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have hroots := cubic_roots_le_three S hS (M (2 * (x / 2)) (2 * (x' / 2)))
    (sub (M (2 * (x / 2) + 1) (2 * (x' / 2))) (M (2 * (x / 2)) (2 * (x' / 2))))
    (sub (M (2 * (x / 2)) (2 * (x' / 2) + 1)) (M (2 * (x / 2)) (2 * (x' / 2))))
    (sub (sub (M (2 * (x / 2) + 1) (2 * (x' / 2) + 1)) (M (2 * (x / 2)) (2 * (x' / 2) + 1)))
      (sub (M (2 * (x / 2) + 1) (2 * (x' / 2))) (M (2 * (x / 2)) (2 * (x' / 2))))) (by
    rintro ⟨h00, h10, h01, h11⟩
    rw [h00, LawfulCommRing.sub_zero] at h10 h01
    rw [h10, h01, h00, LawfulCommRing.sub_zero, LawfulCommRing.sub_zero, LawfulCommRing.sub_zero] at h11
    apply hne
    rcases (by omega : x = 2 * (x / 2) ∨ x = 2 * (x / 2) + 1) with e | e <;>
    rcases (by omega : x' = 2 * (x' / 2) ∨ x' = 2 * (x' / 2) + 1) with e' | e' <;>
    rw [e, e'] <;> assumption)
  refine Nat.le_trans (length_filter_mono S _ _ (fun r _ hr => ?_)) hroots
  have := (allZero2_iff _ _).mp hr (x / 2) (x' / 2) (by omega) (by omega)
  rw [bfold_cubic] at this
  exact decide_eq_true this

/-- **Zeros of the form.** For a table of pairs that is not zero on `[0, 2^m)^2`,
`Σ M(k, k') eq(r, k) eq(r^2, k')` vanishes for at most `3 m |S|^(m-1)` of the points `r ∈ S^m`. -/
theorem frobForm_zero_count (S : List R) (hS : S.Nodup) (M : Nat → Nat → R) (m : Nat)
    (hne : ∃ k k', k < 2 ^ m ∧ k' < 2 ^ m ∧ M k k' ≠ zero) :
    ((tuples S m).filter (fun rs => decide (frobForm M rs = zero))).length * S.length
      ≤ 3 * m * S.length ^ m := by
  let live : List R → Bool := fun pref => allZero2 (bAll M pref) (m - pref.length)
  have hdead : live [] = false := by
    cases h : live [] with
    | false => rfl
    | true =>
      obtain ⟨k, k', hk, hk', hne⟩ := hne
      exact absurd ((allZero2_iff _ _).mp h k k' hk hk') hne
  have h := rbr_count S live (fun _ => 3) m (fun pref hlen hd => by
      obtain ⟨n, hn⟩ : ∃ n, m - pref.length = n + 1 := ⟨m - pref.length - 1, by omega⟩
      have hd' : allZero2 (bAll M pref) (n + 1) = false := by rw [← hn]; exact hd
      have he : (fun r => live (pref ++ [r])) = fun r => allZero2 (bfold (bAll M pref) r (sq r)) n := by
        funext r
        show allZero2 (bAll M (pref ++ [r])) (m - (pref ++ [r]).length) = _
        rw [bAll_snoc]
        congr 1
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      rw [he]
      exact bfold_flip S hS _ n hd') m [] (by simp) hdead
  rw [countLive_eq_filter_length, degSum_const _ 3 m _ (fun _ _ => rfl), Nat.mul_comm m 3] at h
  have hcongr : (tuples S m).filter (fun rs => live ([] ++ rs))
      = (tuples S m).filter (fun rs => decide (frobForm M rs = zero)) := by
    apply List.filter_congr
    intro rs hrs
    show allZero2 (bAll M rs) (m - rs.length) = decide (bAll M rs 0 0 = zero)
    rw [tuples_length S m rs hrs, Nat.sub_self]
    simp [allZero2]
  rw [hcongr] at h
  exact h

end Zeros

/-! ## 4. Weight at most one -/

section OneHot

variable {R : Type} [LawfulField R] [DecidableEq R]

/-- At most one position of the row is set. -/
def AtMostOne (a : Nat → R) (m : Nat) : Prop :=
  ∀ k k', k < 2 ^ m → k' < 2 ^ m → a k ≠ zero → a k' ≠ zero → k = k'

theorem pairTab_ne_zero_of_not_atMostOne {a : Nat → R} {m : Nat} (h : ¬ AtMostOne a m) :
    ∃ k k', k < 2 ^ m ∧ k' < 2 ^ m ∧ pairTab a k k' ≠ zero := by
  apply Classical.byContradiction
  intro hno
  apply h
  intro k k' hk hk' ha ha'
  apply Classical.byContradiction
  intro hkk
  apply hno
  refine ⟨k, k', hk, hk', ?_⟩
  unfold pairTab
  rw [ite_eq_right hkk]
  exact LawfulIntegralDomain.mul_ne_zero ha ha'

theorem pairTab_eq_zero_of_atMostOne {a : Nat → R} {m : Nat} (h : AtMostOne a m) (k k' : Nat)
    (hk : k < 2 ^ m) (hk' : k' < 2 ^ m) : pairTab a k k' = zero := by
  unfold pairTab
  by_cases hkk : k = k'
  · rw [ite_eq_left hkk]
  · rw [ite_eq_right hkk]
    by_cases ha : a k = zero
    · rw [ha, zero_mul]
    · by_cases ha' : a k' = zero
      · rw [ha', LawfulCommRing.mul_zero]
      · exact absurd (h k k' hk hk' ha ha') hkk

/-- A row of weight at most one passes at every regular point. -/
theorem deltaStar_of_atMostOne (h2 : Char2 R) (a : Nat → R) (rs : List R) (ha : IsBits a rs.length)
    (hr : Regular rs) (h : AtMostOne a rs.length) : deltaStar a rs = zero := by
  rw [deltaStar_eq_frobForm h2 a rs ha hr,
    frobForm_congr rs (pairTab a) (fun _ _ => zero) (pairTab_eq_zero_of_atMostOne h), frobForm_zero]

theorem regular_of_mem_tuples {S : List R} (hgood : ∀ x, x ∈ S → cyc x ≠ zero) : ∀ (m : Nat) (rs : List R),
    rs ∈ tuples S m → Regular rs
  | 0, rs, h => by
    simp only [tuples, List.mem_singleton] at h
    subst h
    exact fun _ hx => absurd hx (List.not_mem_nil)
  | m + 1, rs, h => by
    simp only [tuples, List.mem_flatMap, List.mem_map] at h
    obtain ⟨r, hr, t, ht, rfl⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hgood _ hr
    · exact regular_of_mem_tuples hgood m t ht x hx

/-- **A row of weight two or more passes at no more than `3 m |S|^(m-1)` points.** -/
theorem deltaStar_zero_count (h2 : Char2 R) (S : List R) (hS : S.Nodup) (hgood : ∀ x, x ∈ S → cyc x ≠ zero)
    (a : Nat → R) (m : Nat) (ha : IsBits a m) (h : ¬ AtMostOne a m) :
    ((tuples S m).filter (fun rs => decide (deltaStar a rs = zero))).length * S.length
      ≤ 3 * m * S.length ^ m := by
  have hc := frobForm_zero_count S hS (pairTab a) m (pairTab_ne_zero_of_not_atMostOne h)
  rwa [List.filter_congr (q := fun rs => decide (deltaStar a rs = zero)) (fun rs hrs => by
    rw [deltaStar_eq_frobForm h2 a rs (by rw [tuples_length S m rs hrs]; exact ha)
      (regular_of_mem_tuples hgood m rs hrs)])] at hc

theorem length_filter_add_not {α : Type} (p : α → Bool) : ∀ l : List α,
    l.length = (l.filter p).length + (l.filter (fun x => !p x)).length
  | [] => rfl
  | a :: l => by
    have ih := length_filter_add_not p l
    cases h : p a <;> simp [h] <;> omega

theorem tuples_card {α : Type} (S : List α) : ∀ m : Nat, (tuples S m).length = S.length ^ m
  | 0 => rfl
  | m + 1 => by
    have h := tuples_succ_filter_length S m (fun _ => true)
    have hall : ∀ l : List (List α), l.filter (fun _ => true) = l := fun l => List.filter_eq_self.mpr (fun _ _ => rfl)
    simp only [hall] at h
    rw [h, sum_map_const_nat, tuples_card S m, Nat.pow_succ, Nat.mul_comm]

/-- **`Δ*` vanishes on `S^m` iff the row has weight at most one**, for a challenge set of more
than `3 m` elements. -/
theorem deltaStar_zero_iff_atMostOne (h2 : Char2 R) (S : List R) (hS : S.Nodup)
    (hgood : ∀ x, x ∈ S → cyc x ≠ zero) (m : Nat) (hbig : 3 * m < S.length) (a : Nat → R) (ha : IsBits a m) :
    (∀ rs, rs ∈ tuples S m → deltaStar a rs = zero) ↔ AtMostOne a m := by
  constructor
  · intro hz
    apply Classical.byContradiction
    intro h
    have hc := deltaStar_zero_count h2 S hS hgood a m ha h
    rw [List.filter_eq_self.mpr (fun rs hrs => decide_eq_true (hz rs hrs)), tuples_card,
      Nat.mul_comm] at hc
    have := Nat.le_of_mul_le_mul_right hc (Nat.pow_pos (by omega))
    omega
  · intro h rs hrs
    have hl := tuples_length S m rs hrs
    exact deltaStar_of_atMostOne h2 a rs (by rw [hl]; exact ha) (regular_of_mem_tuples hgood m rs hrs)
      (by rw [hl]; exact h)

/-! ## 5. The protocol -/

/-- Row `j` of a table on `m + n` variables, the position in the low `m`. -/
def row (A : Nat → R) (m j : Nat) : Nat → R := fun u => A (u + 2 ^ m * j)

/-- `Σ_j eq(ρ, j) (x_j^3 + C y_j)` as a summand of the sum-check: `x_j = A~(r, j)`, `y_j = A~(r', j)`. -/
def oneHotTerms (A : Nat → R) (r rho : List R) : List (Term R) :=
  [(one, [Factor.full (eqTab rho), Factor.full (fun j => mle (row A r.length j) r),
      Factor.full (fun j => mle (row A r.length j) r), Factor.full (fun j => mle (row A r.length j) r)]),
   (cycProd r, [Factor.full (eqTab rho), Factor.full (fun j => mle (row A r.length j) (r.map rPrime))])]

theorem oneHotTerms_valid (A : Nat → R) (r rho : List R) : TermsValid (oneHotTerms A r rho) := by
  intro t ht f hf
  simp only [oneHotTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  · rcases hf with rfl | rfl | rfl | rfl <;> exact Factor.full_valid _
  · rcases hf with rfl | rfl <;> exact Factor.full_valid _

theorem oneHotTerms_deg (A : Nat → R) (r rho : List R) :
    ∀ t, t ∈ oneHotTerms A r rho → ∀ i : Nat, termDeg t i ≤ 4 := by
  intro t ht i
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  simp only [oneHotTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> simp

theorem oneHotTerms_eval (A : Nat → R) (r rho : List R) (j : Nat) :
    evalTerms (oneHotTerms A r rho) j = mul (eqTab rho j) (deltaStar (row A r.length j) r) := by
  simp only [oneHotTerms, evalTerms, prodAt, Factor.full, deltaStar, cube]
  field_alg

/-- **The final check** reads the committed table at `(r, z)` and `(r', z)` and nowhere else. -/
theorem oneHotTerms_evalMle (A : Nat → R) (r rho z : List R) (hz : rho.length = z.length) :
    evalMle (oneHotTerms A r rho) z
      = mul (eqPoints rho z)
          (add (cube (mle A (r ++ z))) (mul (cycProd r) (mle A (r.map rPrime ++ z)))) := by
  have e1 : mle (fun j => mle (row A r.length j) r) z = mle A (r ++ z) := (mle_append r z A).symm
  have e2 : mle (fun j => mle (row A r.length j) (r.map rPrime)) z = mle A (r.map rPrime ++ z) := by
    rw [mle_append, List.length_map]; rfl
  simp only [oneHotTerms, evalMle, prodMle, Factor.full, e1, e2, mle_eqTab rho z hz, cube]
  field_alg

theorem oneHot_cubeSum (A : Nat → R) (r rho : List R) :
    cubeSum (oneHotTerms A r rho) rho.length = mle (fun j => deltaStar (row A r.length j) r) rho := by
  rw [← sum_eq_mul_eq_mle]
  exact sumTo_congr _ (fun j _ => oneHotTerms_eval A r rho j)

/-- The challenges split as `(r, ρ, z)`; the prover's messages may depend on all drawn so far.
The verifier runs the rounds from the claim `0` and compares with the two evaluations. -/
def accepts (A : Nat → R) (m n : Nat) (P : List R → List R → List R → UniPoly R) (t : List R) : Bool :=
  let r := t.take m
  let rho := (t.drop m).take n
  let z := (t.drop m).drop n
  decide (scRun (P r rho) (fun _ => 4) [] zero z
    = some (mul (eqPoints rho z) (add (cube (mle A (r ++ z))) (mul (cycProd r) (mle A (r.map rPrime ++ z))))))

/-- **Soundness of the two-evaluation check.** If some cycle's row has weight two or more, then for
any prover strategy the verifier accepts on at most `(3m + n + 4n) |S|^(m + 2n - 1)` of the
challenges. -/
theorem frobenius_onehot_sound (h2 : Char2 R) (S : List R) (hS : S.Nodup)
    (hgood : ∀ x, x ∈ S → cyc x ≠ zero) (m n : Nat) (A : Nat → R)
    (hA : ∀ j, j < 2 ^ n → IsBits (row A m j) m)
    (hbad : ∃ j, j < 2 ^ n ∧ ¬ AtMostOne (row A m j) m)
    (P : List R → List R → List R → UniPoly R) :
    ((tuples S (m + (n + n))).filter (accepts A m n P)).length * S.length
      ≤ (3 * m + (n + 4 * n)) * S.length ^ (m + (n + n)) := by
  obtain ⟨j₀, hj₀, hj₀bad⟩ := hbad
  refine count_compose S m (n + n) (3 * m) (n + 4 * n)
    (fun r => decide (deltaStar (row A m j₀) r = zero)) _
    (deltaStar_zero_count h2 S hS hgood (row A m j₀) m (hA j₀ hj₀) hj₀bad) (fun r hr hne => ?_)
  have hrl := tuples_length S m r hr
  have hne' : deltaStar (row A m j₀) r ≠ zero := of_decide_eq_false hne
  refine count_compose S n n n (4 * n)
    (fun rho => decide (mle (fun j => deltaStar (row A m j) r) rho = zero)) _
    (mle_zero_count S hS _ n ⟨j₀, hj₀, hne'⟩) (fun rho hrho hrhone => ?_)
  have hrhol := tuples_length S n rho hrho
  have hclaim : (zero : R) ≠ cubeSum (oneHotTerms A r rho) n := by
    have hc := oneHot_cubeSum A r rho
    rw [hrhol, hrl] at hc
    rw [hc]
    exact fun h => of_decide_eq_false hrhone h.symm
  have h := sumcheck_sound_terms S hS n (oneHotTerms A r rho) (oneHotTerms_valid A r rho) (fun _ => 4)
    (oneHotTerms_deg A r rho) (P r rho) zero hclaim
  rw [degSum_const _ 4 n 0 (fun _ _ => rfl), Nat.mul_comm n 4] at h
  rwa [List.filter_congr (q := fun z => accepts A m n P (r ++ (rho ++ z))) (fun z hz => by
    have hzl := tuples_length S n z hz
    show _ = accepts A m n P (r ++ (rho ++ z))
    unfold accepts
    rw [List.take_left' hrl, List.drop_left' hrl, List.take_left' hrhol, List.drop_left' hrhol,
      oneHotTerms_evalMle A r rho z (by rw [hrhol, hzl])])] at h

/-- **Completeness**: if every row has weight at most one, the claim `0` is true. -/
theorem frobenius_onehot_complete (h2 : Char2 R) (n : Nat) (A : Nat → R) (r rho : List R)
    (hrho : rho.length = n) (hr : Regular r) (hA : ∀ j, j < 2 ^ n → IsBits (row A r.length j) r.length)
    (h : ∀ j, j < 2 ^ n → AtMostOne (row A r.length j) r.length) :
    cubeSum (oneHotTerms A r rho) n = zero := by
  have hc := oneHot_cubeSum A r rho
  rw [hrho] at hc
  rw [hc, mle_congr (w := fun _ => zero) rho (fun j hj => by
    rw [hrho] at hj
    exact deltaStar_of_atMostOne h2 _ r (hA j hj) hr (h j hj)), mle_const]

end OneHot

/-! ## 6. The two tiers' challenge fields -/

section Tiers

open Dsig.BinField

/-- The elements a verifier of tier `F` may draw: all but the roots of `1 + x + x^2`. -/
noncomputable def drawn (F : ChallengeField) [DecidableEq F.E] : List F.E :=
  F.elems.filter (fun x => decide (cyc x ≠ zero))

/-- At most two of the `2^bits` elements are drawn again. -/
theorem drawn_length (F : ChallengeField) [DecidableEq F.E] : 2 ^ F.bits ≤ (drawn F).length + 2 := by
  have hroots := quad_roots_le_two F.elems F.nodup_elems (one : F.E) one one
    (fun h => LawfulIntegralDomain.zero_ne_one h.1.symm)
  have he : F.elems.filter (fun r => decide (add one (mul r (add one (mul r one))) = zero))
      = F.elems.filter (fun x => !decide (cyc x ≠ zero)) := by
    apply List.filter_congr
    intro x _
    have : add one (mul x (add one (mul x one))) = cyc x := by unfold cyc; field_alg
    rw [this]
    by_cases h : cyc x = zero <;> simp [h]
  rw [he] at hroots
  have hs := length_filter_add_not (fun x => decide (cyc x ≠ zero)) F.elems
  rw [F.length_elems] at hs
  unfold drawn
  omega

/-- **The soundness bound at a tier's challenge field** (`GF(2^192)` at `bin192`, `GF(2^320)` at
`bin320`), with the challenges drawn from all but at most two of its elements. -/
theorem frobenius_onehot_sound_field (F : ChallengeField) [DecidableEq F.E] (m n : Nat) (A : Nat → F.E)
    (hA : ∀ j, j < 2 ^ n → IsBits (row A m j) m)
    (hbad : ∃ j, j < 2 ^ n ∧ ¬ AtMostOne (row A m j) m)
    (P : List F.E → List F.E → List F.E → UniPoly F.E) :
    ((tuples (drawn F) (m + (n + n))).filter (accepts A m n P)).length * (drawn F).length
      ≤ (3 * m + (n + 4 * n)) * (drawn F).length ^ (m + (n + n)) :=
  frobenius_onehot_sound F.char2 (drawn F) (F.nodup_elems.filter _)
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2) m n A hA hbad P

end Tiers

/-! ## 7. Rows that parity accepts -/

section Teeth

open Dsig.Crypto.RmfeBinExt320

/-- The indicator row of a set of positions, over `GF(32)`. -/
def rowOf (s : List Nat) : Nat → F2_5 := fun k => if k ∈ s then one else zero

/-- A point of `GF(32)^2`. -/
def pt : List F2_5 := [F2_5.Y, sq F2_5.Y]

/-- The honest row passes, so the refusals below are about the rows. -/
#tooth tooth_one_hot_passes : deltaStar (rowOf [2]) pt = zero := by kernel_decide

/-- Weight two: refused. -/
#tooth tooth_two_hot_refused : deltaStar (rowOf [0, 3]) pt ≠ zero := by kernel_decide

/-- Weight three: the entries sum to one in characteristic two, and `Δ*` refuses the row. -/
#tooth tooth_three_hot_parity_passes_delta_refuses :
    sumTo (rowOf [0, 1, 3]) 4 = one ∧ deltaStar (rowOf [0, 1, 3]) pt ≠ zero := by kernel_decide

/-- Without the diagonal term the check would refuse the honest row. -/
#tooth tooth_diagonal_term_needed : cube (mle (rowOf [2]) pt) ≠ zero := by kernel_decide

end Teeth

#assert_std_axioms mle_frobenius_bit eq_cube_diagonal deltaStar_eq_delta deltaStar_eq_frobForm
  frobForm_zero_count deltaStar_zero_count deltaStar_zero_iff_atMostOne oneHotTerms_evalMle
  frobenius_onehot_sound frobenius_onehot_complete drawn_length frobenius_onehot_sound_field
  tooth_one_hot_passes tooth_two_hot_refused tooth_three_hot_parity_passes_delta_refuses tooth_diagonal_term_needed

end Dsig.Piop.Twist.FrobOneHot
