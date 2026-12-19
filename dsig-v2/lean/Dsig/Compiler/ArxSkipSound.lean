import Dsig.Compiler.ArxPinned
import Dsig.Spine.IntMulSound
import Dsig.Piop.TwistNodes
import Dsig.Piop.TwistClosedForms

/-!
# `Dsig.Compiler.ArxSkipSound` — the skip zerocheck of packed bit rows, counted round by round

The receiver of `dsig_slab::skip` (`verify`, then the row rounds of
`dsig_slab::word_ops::prove_product_rows` and the last check against `final_weights`) over
several regions of rows, as a `Red` of `Dsig.Spine.IntMulSound` over the elements `E = F.E` of
any challenge field `F` (`Dsig.BinField.ChallengeField`: `GF(2^320)` or `GF(2^192)`), with the
field's pinned coordinates `pins : Dsig.Compiler.ArxPinned.Pinned F` (count `8` at `GF(2^320)`,
`7` at `GF(2^192)`). Characteristic two is `F.char2`; the skip points are constants of `GF(2^64)`
inside `E` (`cstF`, `skipPt`). This is
what `dsig_slab::arx::ArxCo` runs: one region of `2^V` rows when its instance count is a power of
two (`vs = [V]`), else one region per part of `2^(l_p)` instances, largest first.

The skip covers seven bit variables: a row is 128 bits (in `ArxCo`, constraints `2k'` and
`2k' + 1` of one group side by side), bit `j` the value at `s_j = skipPt F j`, and the skip
points `S = {s_0, .., s_127}` are the image of the bytes below `128`, a `GF(2)`-subspace.

Region `m < M = vs.length` has `2^(v_m)` rows (`rv vs m`) of three tables `A_m, B_m, C_m` of 128
bits each (`Rows`), and the regions satisfy the relation when `A_m[x]_j B_m[x]_j = C_m[x]_j` for
every region, row and bit (`regOk`). A row of bits `p` is the polynomial `Σ_j p_j L_j(Z)` of
degree below 128, `L_j` the Lagrange basis of the skip domain `S = s_0 .. s_127` (`rowAt`, the
Rust `bit_weights`); `Λ = s_128 .. s_255` holds the 128 further points (`dotW 256`, the Rust
`point_weights`). The zerocheck point is `τ = pins.point[..d] ++ drawn`, `d = min count V` (`tauOf`,
the Rust `SkipDomain::tau`); `α` is drawn after it (`ArxCo::bind`). With the region scalars
`w_m = α^m Π_{q ≥ v_m} (1 + τ_q)` (`scal`, the Rust `region_scalars`), the zerocheck is Flock's
plain zerocheck of `A B + C` (`A B - C` in characteristic two) with the skip, over the one
polynomial `Q(Z) = Σ_m w_m Σ_{x < 2^(v_m)} eq(τ[..v_m], x) (A_m[x](Z) B_m[x](Z) + C_m[x](Z))`
(`QR`, degree at most 254; `QR_eq` splits it as `P_ab + P_c`, `PabR`, `PcR`).

## Padding

A region padded with zero rows to `2^V` rows (`padRows`) satisfies the relation on `2^V` rows
exactly when it does on its own (`relOk_of_pad`); its `P_ab` and `P_c` over `τ` are its own over
`τ[..v]` times `Π_{q ≥ v} (1 + τ_q)` (`Pab_pad`, `Pc_pad`, from `eqTab_low`), and the extension
of a region's tables at a row point `r` of `V` coordinates carries `Π_{q ≥ v} (1 + r_q)`
(`mle_chi`, `mle_per`). These are where `region_scalars` and `final_weights` come from. A region
of `v ≤ d` row variables reads only pinned coordinates and its scalar's pinned factor is nonzero
(`small_region`).

## The steps

1. `pinRed` (`V - d` challenges, one flip each): the vector zero-check of the `128 M` tables
   `F_(m,j)(hi) = Σ_{lo < 2^d} eq(pins.point[..d], lo) [row lo + 2^d hi of padded region m
   violates bit j]`. They vanish identically exactly when every region satisfies the relation
   (`relOk_of_pinTabs` from `ArxSkip.pins.zero_iff`, with `GF(2)` selectors only, then
   `relOk_of_pad`).
2. `alphaRed` (one challenge `α`, `M - 1` flips): for each `j`, the `M` values `F_(m,j)~(ρ)`
   become `Σ_m α^m F_(m,j)~(ρ)`, a polynomial in `α` of degree below `M` (`vpowRed`). That sum is
   `Q(s_j)` (`alpha_sum`), so the step ends in `skipIn`: `Q` vanishes on `S`.
3. `skipRed` (one challenge `λ`, `255` flips): the prover sends `Q` on `Λ` only, 128 values;
   the receiver's `Q(λ) = Σ_{i<128} sent_i point_weights(λ)_(128 + i)` (`qAt`) is the value of
   the interpolant of degree at most 255 through zero on `S` and the sent values on `Λ`
   (`qAt_eq`). When the true `Q` is not zero on `S`, the difference is a nonzero polynomial
   with at most 256 coefficients (`skip_flip`).
4. `rowsRed`: the degree-3 sum-check `scRed` over the `V` row variables of
   `Σ_m α^m eq(τ, x) χ_(v_m)(x) (A_m~ B_m~ + C_m~)(λ, x[..v_m])` from `Q(λ)`
   (`cubeSum_rowTerms`), `χ_v(x) = Π_{q ≥ v} (1 + x_q)` (`chi`).
5. `finRed`: the sent `(fa_m, fb_m, fc_m)` and the check
   `reduced + Σ_m (fa_m fb_m + fc_m) w'_m = 0` with `w'_m = eq(τ, r) α^m Π_{q ≥ v_m} (1 + r_q)`
   (`finW`, `finalClaim`: the Rust `final_weights` and `final_claim`). The weight carries `α^m`,
   not the region scalar `w_m`: the factor `Π_{q ≥ v_m} (1 + τ_q)` of `w_m` is already in
   `eq(τ, r)` through `χ`.

`skipZerocheck` composes them; `skipZerocheck_sound` is its `Red.Sound` from `regOk` to `finOut`
(`fa_m`, `fb_m`, `fc_m` are the extensions of region `m`'s rows at `(λ, r[..v_m])`),
and `skipZerocheck_count` the count, with `degSum = (V - d) + (M - 1) + 255 + 3 V`;
`skipZerocheck_count_one` is one region.

`dsig_slab::arx::ArxCo::verify_in` runs these computations through `skip::verify`,
`skip::final_weights` and `skip::final_claim`. Not here: the caller's reductions of `fa_m`, `fb_m`
and `fc_m` to the committed table; Fiat–Shamir; the hiding mode. `hvs` (every `v_m ≤ V`) is
discharged by the regions being largest first with `V = v_0` (`skip::prove` asserts it), `hS`
by the challenge set `E`.

The receiver's Lagrange weights are the formula `Π_{k ≠ j} (z - s_k) / Π_{k ≠ j} (s_j - s_k)`
(`lagW`); `lagW_eq_rust` proves it equal to `c Π_{k ≠ j} (z + s_k)` with
`c = (Π_{0 < u < n} s_u)⁻¹` for `n = 2^a`, the form `SkipDomain::lagrange_into` evaluates with
`inv_deriv`; `lagW_bits` and `lagW_points` are its instances `n = 128` (`bit_weights`) and
`n = 256` (`point_weights`). The agreement of the Rust loops with these definitions is by reading only.
-/

namespace Dsig.Compiler.ArxSkipSound

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing Dsig.Piop.Twist Dsig.BinField Dsig.Spine.IntMulSound
  Dsig.Compiler.ArxSkip

open Dsig.Compiler.ArxPinned (Pinned)

variable {F : ChallengeField} (pins : Pinned F)

-- `E`: the challenge field's elements.
set_option hygiene false in
local notation "E" => ChallengeField.E F

/-! ## 0. Reductions: weakening the claims, constant degrees -/

/-- A sound reduction stays sound for a weaker input claim and a stronger output claim. -/
theorem sound_mono {R A B : Type} {ρ : Red R A B} {inA inA' : A → Bool} {outB outB' : B → Bool}
    (h : ρ.Sound inA outB) (hin : ∀ a, inA a = true → inA' a = true)
    (hout : ∀ b, outB' b = true → outB b = true) : ρ.Sound inA' outB' where
  start P a hl := hin a (h.start P a hl)
  finish P a rs hlen hacc := h.finish P a rs hlen (by
    unfold Red.accepts at hacc ⊢
    revert hacc
    cases ρ.run P a rs with
    | none => exact id
    | some b => exact hout b)
  flip := h.flip

theorem degSum_const (c : Nat) : ∀ s n, degSum (fun _ => c) s n = c * n
  | _, 0 => (Nat.mul_zero c).symm
  | s, n + 1 => by
    show c + degSum (fun _ => c) (s + 1) n = c * (n + 1)
    rw [degSum_const c (s + 1) n, Nat.mul_succ, Nat.add_comm]

/-! ## 1. Characteristic two -/

theorem one_add_one : add (one : E) one = zero := F.char2

theorem add_self (a : E) : add a a = zero := by
  have h : add (mul one a) (mul one a) = add a a := by rw [one_mul]
  rw [← h, ← right_distrib, one_add_one, zero_mul]

theorem eq_of_add_eq_zero {a b : E} (h : add a b = zero) : a = b := by
  have e : add (add a b) b = a := by rw [add_assoc, add_self, add_zero]
  rw [h, zero_add] at e
  exact e.symm

theorem neg_eq_self (a : E) : neg a = a := by
  have h : add (add a a) (neg a) = a := by rw [add_assoc, add_right_neg, add_zero]
  rwa [add_self, zero_add] at h

theorem sub_eq_add (a b : E) : sub a b = add a b := by rw [sub_eq_add_neg, neg_eq_self]

local instance mulAssocE : Std.Associative (CommRingOps.mul (R := E)) := ⟨LawfulCommRing.mul_assoc⟩
local instance mulCommE : Std.Commutative (CommRingOps.mul (R := E)) := ⟨LawfulCommRing.mul_comm⟩

theorem bitVal_err (a b c : Bool) :
    add (mul (bitVal a : E) (bitVal b)) (bitVal c) = bitVal ((a && b) ^^ c) := by
  cases a <;> cases b <;> cases c <;>
    simp [bitVal, one_add_one, mul_one, mul_zero, add_zero, zero_add]

theorem mul_bitVal (e : E) (b : Bool) : mul e (bitVal b) = if b then e else zero := by
  cases b
  · exact mul_zero e
  · exact mul_one e

/-! ## 2. Interpolation on the skip points -/

/-! The skip points are bytes of the AES field inside `GF(2^64)` (`ArxSkip.iota`), as constants
of `E`: `cstF` is the ring map `GF(2^64) → E`, additive (`cstF_add`) and injective below `2^64`
(`cstF_inj`) for every challenge field. At `GF(2^320)` it is `ArxSkip.cst` (`cstF_bin320`), so
`skipPt bin320` is `ArxSkip.skipPoint` (`skipPt_bin320`). -/

variable (F) in
/-- The word `w` of `GF(2^64)` as a constant of `E`. -/
def cstF (w : Nat) : E := red F.m (Pol.C (GF2_64.ofNat w))

variable (F) in
/-- The skip point of byte `v`: `ArxSkip.iota v` as a constant of `E` (`SkipDomain::point`). -/
def skipPt (v : Nat) : E := cstF F (iota v)

theorem ofNat_xor {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    add (GF2_64.ofNat x) (GF2_64.ofNat y) = GF2_64.ofNat (x ^^^ y) :=
  GF2_64.ext (by
    rw [GF2_64.add_val]
    simp only [GF2_64.ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hx hy)])

theorem cstF_add {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    add (cstF F a) (cstF F b) = cstF F (a ^^^ b) := by
  rw [cstF, cstF, cstF, ← ofNat_xor ha hb, Pol.C_add, red_add]

theorem cstF_zero : cstF F 0 = zero := by
  rw [cstF, show GF2_64.ofNat 0 = zero from rfl, Pol.C_zero, red_zero]

theorem cstF_one : cstF F 1 = one := by
  rw [cstF, show GF2_64.ofNat 1 = one from rfl, Pol.C_one, red_one]

theorem xor_eq_zero {j k : Nat} (h : j ^^^ k = 0) : j = k :=
  Nat.eq_of_testBit_eq fun i => by
    have := congrArg (Nat.testBit · i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at this
    revert this
    cases j.testBit i <;> cases k.testBit i <;> decide

/-- `cstF` is injective on words: a ring map out of the field `GF(2^64)` into a nonzero ring. -/
theorem cstF_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : cstF F a = cstF F b) :
    a = b := by
  have h1 : red F.m (Pol.C (GF2_64.ofNat (a ^^^ b))) = zero := by
    show cstF F (a ^^^ b) = zero
    rw [← cstF_add ha hb, h, add_self]
  refine xor_eq_zero (Classical.byContradiction fun hne => ?_)
  have hc : GF2_64.ofNat (a ^^^ b) ≠ zero := fun hz => hne (by
    have := congrArg GF2_64.val hz
    rw [show (zero : GF2_64).val = 0 from rfl] at this
    simpa [GF2_64.ofNat, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow ha hb)] using this)
  have h11 : (one : E) = zero := by
    rw [← red_one F.m, ← Pol.C_one, ← LawfulField.mul_inv_cancel _ hc, Pol.C_mul, red_mul, h1,
      zero_mul]
  exact LawfulIntegralDomain.zero_ne_one h11.symm

theorem skipPoint_inj {a b : Nat} (ha : a < 256) (hb : b < 256) (h : skipPt F a = skipPt F b) :
    a = b :=
  iota_inj ha hb (cstF_inj (iota_lt a) (iota_lt b) h)

/-- At `GF(2^320)`, `cstF` is `ArxSkip.cst`. -/
theorem cstF_bin320 (w : Nat) : cstF bin320 w = cst w := (cst_eq_red w).symm

theorem skipPt_bin320 : skipPt bin320 = skipPoint := funext fun v => cstF_bin320 (iota v)

/-- The 256 points `S ++ Λ` (the entries of `skipDomain ++ skipCoset`) are distinct. -/
theorem nodes_distinct {n : Nat} (hn : n ≤ 256) : NodesDistinct (skipPt F) n :=
  fun i j hi hj h => skipPoint_inj (by omega) (by omega) h

/-- The Lagrange weight at `z` of point `j` among the first `n` skip points: the Rust
`SkipDomain::lagrange_into(n, z)[j]` (`bit_weights` for `n = 128`, `point_weights` for
`n = 256`). -/
def lagW (n j : Nat) (z : E) : E :=
  mul (prodSkip (fun k => sub z (skipPt F k)) j n)
    (LawfulField.inv (prodSkip (fun k => sub (skipPt F j) (skipPt F k)) j n))

/-- `Σ_j ys_j lagW n j z`: the value at `z` of the polynomial of degree below `n` through the
values `ys` at the first `n` skip points (the Rust dot products of `verify`). -/
def dotW (n : Nat) (ys : Nat → E) (z : E) : E := sumTo (fun j => mul (ys j) (lagW n j z)) n

theorem dotW_eq_interpAt (n : Nat) (ys : Nat → E) (z : E) :
    dotW n ys z = interpAt (skipPt F) ys n z := rfl

/-- The interpolant takes the given values at the points. -/
theorem dotW_node {n : Nat} (hn : n ≤ 256) (ys : Nat → E) {j : Nat} (hj : j < n) :
    dotW n ys (skipPt F j) = ys j :=
  interpAt_node (skipPt F) ys n (nodes_distinct hn) j hj

/-- It is a polynomial in `z` with at most `n` coefficients (degree at most `n - 1`). -/
theorem dotW_poly (n : Nat) (hn : 0 < n) (ys : Nat → E) :
    (lagrangePoly (skipPt F) ys n).coeffs.length ≤ n ∧
      ∀ z, (lagrangePoly (skipPt F) ys n).eval z = dotW n ys z :=
  ⟨lagrangePoly_length (skipPt F) ys n hn, fun z => lagrangePoly_eval (skipPt F) ys n z⟩

/-! ### The weights the Rust computes

`SkipDomain::lagrange_into(n, z)` returns `inv_deriv[n] Π_{k < n, k ≠ j} (z + s_k)`, with the one
constant `inv_deriv[n] = (Π_{0 < u < n} s_u)⁻¹` (`deriv` in `from_params`) for every `j`. That is
`lagW`: the points `s_k = ι(k)` are the image of a `GF(2)`-subspace, so
`s_j - s_k = s_(j xor k)` and `k ↦ j xor k` permutes `[0, 2^a)`, sending `j` to `0`. -/

/-- `Π_{k < n} f k`. -/
def prodTo (f : Nat → E) : Nat → E
  | 0 => one
  | n + 1 => mul (prodTo f n) (f n)

theorem prodTo_congr {f g : Nat → E} : ∀ n, (∀ k, k < n → f k = g k) → prodTo f n = prodTo g n
  | 0, _ => rfl
  | n + 1, h => by
    show mul (prodTo f n) (f n) = mul (prodTo g n) (g n)
    rw [prodTo_congr n fun k hk => h k (by omega), h n (by omega)]

theorem prodTo_double (f : Nat → E) : ∀ n,
    prodTo f (2 * n) = mul (prodTo (fun k => f (2 * k)) n) (prodTo (fun k => f (2 * k + 1)) n)
  | 0 => (mul_one one).symm
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    show mul (mul (prodTo f (2 * n)) (f (2 * n))) (f (2 * n + 1)) =
      mul (mul (prodTo (fun k => f (2 * k)) n) (f (2 * n)))
        (mul (prodTo (fun k => f (2 * k + 1)) n) (f (2 * n + 1)))
    rw [prodTo_double f n]
    ac_rfl

theorem prodSkip_eq (g : Nat → E) (i : Nat) :
    ∀ n, prodSkip g i n = prodTo (fun k => if k = i then one else g k) n
  | 0 => rfl
  | n + 1 => by
    show mul (prodSkip g i n) _ = mul (prodTo _ n) _
    rw [prodSkip_eq g i n]

theorem xor_two_mul_add (x y b c : Nat) (hb : b < 2) (hc : c < 2) :
    (2 * x + b) ^^^ (2 * y + c) = 2 * (x ^^^ y) + (b ^^^ c) := by
  have hbc : b ^^^ c < 2 := by
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, show (2 * x + b) % 2 = b by omega,
      show (2 * y + c) % 2 = c by omega, show (2 * (x ^^^ y) + (b ^^^ c)) % 2 = b ^^^ c by omega]
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> decide
  | succ i =>
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
      show (2 * x + b) / 2 = x by omega, show (2 * y + c) / 2 = y by omega,
      show (2 * (x ^^^ y) + (b ^^^ c)) / 2 = x ^^^ y by omega, Nat.testBit_xor]

/-- `k ↦ j xor k` permutes `[0, 2^a)`. -/
theorem prodTo_xor : ∀ (a : Nat) (f : Nat → E) (j : Nat), j < 2 ^ a →
    prodTo (fun k => f (j ^^^ k)) (2 ^ a) = prodTo f (2 ^ a)
  | 0, f, j, hj => by
    have : j = 0 := by simp at hj; omega
    subst this
    rfl
  | a + 1, f, j, hj => by
    have hj2 : j / 2 < 2 ^ a := by rw [Nat.pow_succ] at hj; omega
    have hb : j % 2 < 2 := Nat.mod_lt _ (by decide)
    have hjx : ∀ k c, c < 2 → j ^^^ (2 * k + c) = 2 * (j / 2 ^^^ k) + (j % 2 ^^^ c) :=
      fun k c hc => by
        conv => lhs; rw [← Nat.div_add_mod j 2]
        exact xor_two_mul_add _ _ _ _ hb hc
    have L0 : prodTo (fun k => f (j ^^^ (2 * k))) (2 ^ a) =
        prodTo (fun u => f (2 * u + (j % 2 ^^^ 0))) (2 ^ a) := by
      rw [← prodTo_xor a (fun u => f (2 * u + (j % 2 ^^^ 0))) (j / 2) hj2]
      exact prodTo_congr _ fun k _ => congrArg f (hjx k 0 (by decide))
    have L1 : prodTo (fun k => f (j ^^^ (2 * k + 1))) (2 ^ a) =
        prodTo (fun u => f (2 * u + (j % 2 ^^^ 1))) (2 ^ a) := by
      rw [← prodTo_xor a (fun u => f (2 * u + (j % 2 ^^^ 1))) (j / 2) hj2]
      exact prodTo_congr _ fun k _ => congrArg f (hjx k 1 (by decide))
    rw [show 2 ^ (a + 1) = 2 * 2 ^ a by rw [Nat.pow_succ, Nat.mul_comm], prodTo_double,
      prodTo_double, L0, L1]
    rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with h | h <;> rw [h]
    · rfl
    · rw [show (1 : Nat) ^^^ 0 = 1 by decide, show (1 : Nat) ^^^ 1 = 0 by decide, mul_comm]
      rfl

/-- `s_j - s_k = s_(j xor k)`. -/
theorem skipPoint_sub (j k : Nat) : sub (skipPt F j) (skipPt F k) = skipPt F (j ^^^ k) := by
  rw [sub_eq_add, skipPt, skipPt, skipPt, cstF_add (iota_lt j) (iota_lt k), iota_xor]

/-- **The Rust Lagrange weights.** On the first `2^a` skip points, the Lagrange weight of point
`j` at `z` is `c Π_{k ≠ j} (z + s_k)` with `c = (Π_{0 < u < 2^a} s_u)⁻¹`, the same constant for
every `j`. -/
theorem lagW_eq_rust (a : Nat) {j : Nat} (hj : j < 2 ^ a) (z : E) :
    lagW (2 ^ a) j z = mul (LawfulField.inv (prodSkip (skipPt F) 0 (2 ^ a)))
      (prodSkip (fun k => add z (skipPt F k)) j (2 ^ a)) := by
  have hden : prodSkip (fun k => sub (skipPt F j) (skipPt F k)) j (2 ^ a) =
      prodSkip (skipPt F) 0 (2 ^ a) := by
    rw [prodSkip_eq, prodSkip_eq, ← prodTo_xor a (fun u => if u = 0 then one else skipPt F u) j hj]
    refine prodTo_congr _ fun k _ => ?_
    show (if k = j then one else sub (skipPt F j) (skipPt F k)) =
      if j ^^^ k = 0 then one else skipPt F (j ^^^ k)
    by_cases h : k = j
    · subst h
      rw [ite_eq_left rfl, ite_eq_left (Nat.xor_self k)]
    · rw [ite_eq_right h, ite_eq_right fun h0 => h (xor_eq_zero h0).symm, skipPoint_sub]
  unfold lagW
  rw [hden, mul_comm]
  simp only [sub_eq_add]

/-- `bit_weights(z)[j]`: `n = 128`, `inv_deriv[0] = (Π_{0 < u < 128} s_u)⁻¹`. -/
theorem lagW_bits {j : Nat} (hj : j < 128) (z : E) :
    lagW 128 j z = mul (LawfulField.inv (prodSkip (skipPt F) 0 128))
      (prodSkip (fun k => add z (skipPt F k)) j 128) :=
  lagW_eq_rust 7 hj z

/-- `point_weights(z)[j]`: `n = 256`, `inv_deriv[1] = (Π_{0 < u < 256} s_u)⁻¹`. -/
theorem lagW_points {j : Nat} (hj : j < 256) (z : E) :
    lagW 256 j z = mul (LawfulField.inv (prodSkip (skipPt F) 0 256))
      (prodSkip (fun k => add z (skipPt F k)) j 256) :=
  lagW_eq_rust 8 hj z

/-! ## 3. Rows, the relation, and the two polynomials -/

/-- Three tables of rows of 128 bits: bit `j` of row `x`. -/
structure Rows where
  A : Nat → Nat → Bool
  B : Nat → Nat → Bool
  C : Nat → Nat → Bool

/-- Bit `j` of row `x` violates `A ∧ B = C`. -/
def err (t : Rows) (x j : Nat) : Bool := (t.A x j && t.B x j) ^^ t.C x j

/-- Every bit of every row `x < 2^V` has `A ∧ B = C`. -/
def relOk (V : Nat) (t : Rows) : Bool :=
  (List.range (2 ^ V)).all fun x => (List.range 128).all fun j => !err t x j

/-- The pinned prefix of the zerocheck point, `pins.point[..min pins.count V]`. -/
def pin (V : Nat) : List E := pins.point.take (min pins.count V)

/-- The zerocheck point, `SkipDomain::tau(V, drawn)`. -/
def tauOf (V : Nat) (ρ : List E) : List E := pin pins V ++ ρ

theorem pin_length (V : Nat) : (pin pins V).length = min pins.count V := by
  rw [pin, List.length_take, pins.point_length]
  omega

theorem tau_length {V : Nat} {ρ : List E} (h : ρ.length = V - min pins.count V) : (tauOf pins V ρ).length = V := by
  rw [tauOf, List.length_append, pin_length, h]
  omega

/-- A row's polynomial at `z`: `Σ_j p_j L_j(z)` (`bit_weights(z)` against the bits). -/
def rowAt (bits : Nat → Bool) (z : E) : E := dotW 128 (fun j => bitVal (bits j)) z

/-- `P_ab(z) = Σ_x eq(τ, x) A_x(z) B_x(z)`. -/
def Pab (V : Nat) (τ : List E) (t : Rows) (z : E) : E :=
  sumTo (fun x => mul (eqTab τ x) (mul (rowAt (t.A x) z) (rowAt (t.B x) z))) (2 ^ V)

/-- `P_c(z) = Σ_x eq(τ, x) C_x(z)`. -/
def Pc (V : Nat) (τ : List E) (t : Rows) (z : E) : E :=
  sumTo (fun x => mul (eqTab τ x) (rowAt (t.C x) z)) (2 ^ V)

theorem rowAt_node (bits : Nat → Bool) {j : Nat} (hj : j < 128) :
    rowAt bits (skipPt F j) = bitVal (bits j) :=
  dotW_node (by decide) _ hj

variable (F) in
/-- The polynomial of a row. -/
def rowPoly (bits : Nat → Bool) : UniPoly E := lagrangePoly (skipPt F) (fun j => bitVal (bits j)) 128

def PabPoly (V : Nat) (τ : List E) (t : Rows) : UniPoly E :=
  sumPoly (fun x => ((rowPoly F (t.A x)).mul (rowPoly F (t.B x))).scale (eqTab τ x)) (2 ^ V)

def PcPoly (V : Nat) (τ : List E) (t : Rows) : UniPoly E :=
  sumPoly (fun x => (rowPoly F (t.C x)).scale (eqTab τ x)) (2 ^ V)

theorem rowPoly_length (bits : Nat → Bool) : (rowPoly F bits).coeffs.length ≤ 128 :=
  lagrangePoly_length _ _ 128 (by decide)

theorem rowPoly_eval (bits : Nat → Bool) (z : E) : (rowPoly F bits).eval z = rowAt bits z :=
  lagrangePoly_eval _ _ 128 z

theorem scale_length (s : E) (p : UniPoly E) : (p.scale s).coeffs.length = p.coeffs.length :=
  List.length_map _

theorem mul_length_le (p q : UniPoly E) (hp : p.coeffs.length ≤ 128) (hq : q.coeffs.length ≤ 127 + 1) :
    (p.mul q).coeffs.length ≤ 254 + 1 :=
  UniPoly.mulCoeffs_length_le (A := 128) (B := 127) hp hq

/-- `P_ab` has degree at most 254. -/
theorem PabPoly_length (V : Nat) (τ : List E) (t : Rows) : (PabPoly V τ t).coeffs.length ≤ 255 := by
  unfold PabPoly
  refine sumPoly_length_lt _ 254 _ fun x _ => ?_
  rw [scale_length]
  exact mul_length_le _ _ (rowPoly_length _) (rowPoly_length _)

/-- `P_c` has degree at most 127. -/
theorem PcPoly_length (V : Nat) (τ : List E) (t : Rows) : (PcPoly V τ t).coeffs.length ≤ 128 := by
  unfold PcPoly
  refine sumPoly_length_lt _ 127 _ fun x _ => ?_
  rw [scale_length]
  exact rowPoly_length _

theorem PabPoly_eval (V : Nat) (τ : List E) (t : Rows) (z : E) :
    (PabPoly V τ t).eval z = Pab V τ t z := by
  rw [PabPoly, sumPoly_eval]
  exact sumTo_congr _ fun x _ => by rw [UniPoly.eval_scale, UniPoly.eval_mul, rowPoly_eval, rowPoly_eval]

theorem PcPoly_eval (V : Nat) (τ : List E) (t : Rows) (z : E) :
    (PcPoly V τ t).eval z = Pc V τ t z := by
  rw [PcPoly, sumPoly_eval]
  exact sumTo_congr _ fun x _ => by rw [UniPoly.eval_scale, rowPoly_eval]

/-! ## 4. The pinned zero-check -/

/-- `F_j(hi) = Σ_{lo < 2^d} eq(pins.point[..d], lo) [row lo + 2^d hi violates bit j]`. -/
def pinTabs (V : Nat) (t : Rows) (j hi : Nat) : E :=
  sumTo (fun lo => if err t (lo + 2 ^ min pins.count V * hi) j then eqTab (pin pins V) lo else zero)
    (2 ^ min pins.count V)

/-- If every `F_j` vanishes on `[0, 2^(V - d))`, the rows satisfy the relation: the pinned
weights are `GF(2)`-independent (`pins.zero_iff`). -/
theorem relOk_of_pinTabs (V : Nat) (t : Rows)
    (h : (List.range 128).all (fun j => allZero (pinTabs pins V t j) (V - min pins.count V)) = true) :
    relOk V t = true := by
  unfold relOk
  rw [List.all_eq_true]
  intro x hx
  rw [List.all_eq_true]
  intro j hj
  have hz := (allZero_iff _ _).mp (List.all_eq_true.mp h j hj)
  have hx' := List.mem_range.mp hx
  have hpow : 2 ^ V = 2 ^ min pins.count V * 2 ^ (V - min pins.count V) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hhi : x / 2 ^ min pins.count V < 2 ^ (V - min pins.count V) :=
    Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hx')
  have hlo : x % 2 ^ min pins.count V < 2 ^ min pins.count V := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hF := hz _ hhi
  have hb := (pins.zero_iff (min pins.count V) (Nat.min_le_left pins.count V)
    (fun lo => err t (lo + 2 ^ min pins.count V * (x / 2 ^ min pins.count V)) j)).mp hF _ hlo
  simp only [Nat.mod_add_div] at hb
  rw [hb]
  rfl

/-- `Σ_{x < 2^V} eq(pin ++ ρ, x) g(x)` is the extension at `ρ` of the pinned partial sums. -/
theorem sum_split (V : Nat) (ρ : List E) (hρ : ρ.length = V - min pins.count V) (g : Nat → E) :
    sumTo (fun x => mul (eqTab (tauOf pins V ρ) x) (g x)) (2 ^ V) =
      mle (fun hi => sumTo (fun lo => mul (eqTab (pin pins V) lo) (g (lo + 2 ^ min pins.count V * hi)))
        (2 ^ min pins.count V)) ρ := by
  have h1 := sum_eq_mul_eq_mle (tauOf pins V ρ) g
  rw [tau_length pins hρ] at h1
  rw [h1, tauOf, mle_append]
  refine congrArg (mle · ρ) (funext fun hi => ?_)
  rw [← sum_eq_mul_eq_mle (pin pins V), pin_length]

/-- The extension of `F_j` at the drawn coordinates is `P_ab(s_j) + P_c(s_j)`. -/
theorem mle_pinTabs (V : Nat) (t : Rows) (ρ : List E) (hρ : ρ.length = V - min pins.count V) {j : Nat}
    (hj : j < 128) :
    mle (pinTabs pins V t j) ρ =
      add (Pab V (tauOf pins V ρ) t (skipPt F j)) (Pc V (tauOf pins V ρ) t (skipPt F j)) := by
  have e1 : ∀ x, add (mul (eqTab (tauOf pins V ρ) x)
        (mul (rowAt (t.A x) (skipPt F j)) (rowAt (t.B x) (skipPt F j))))
      (mul (eqTab (tauOf pins V ρ) x) (rowAt (t.C x) (skipPt F j))) =
      mul (eqTab (tauOf pins V ρ) x) (bitVal (err t x j)) := fun x => by
    rw [rowAt_node _ hj, rowAt_node _ hj, rowAt_node _ hj, ← left_distrib, bitVal_err]
    rfl
  symm
  unfold Pab Pc
  rw [← sumTo_add, sumTo_congr _ (fun x _ => e1 x), sum_split pins V ρ hρ]
  unfold pinTabs
  refine congrArg (mle · ρ) (funext fun hi => sumTo_congr _ fun lo _ => ?_)
  exact mul_bitVal _ _

/-! ## 5. Regions, padded and weighted -/

/-- The row variables of region `m`: region `m` has `2^(vs[m])` rows. -/
def rv (vs : List Nat) (m : Nat) : Nat := vs.getD m 0

/-- Every region's rows satisfy the relation: `A_m[x]_j B_m[x]_j = C_m[x]_j` for every region
`m`, row `x < 2^(v_m)` and bit `j`. -/
def regOk (vs : List Nat) (t : Nat → Rows) : Bool :=
  (List.range vs.length).all fun m => relOk (rv vs m) (t m)

/-- `Π_{t ∈ l} (1 + t)`, folded from the left as the Rust `region_scalars` and `final_weights`
fold it. -/
def onePlusProd (l : List E) : E := l.foldl (fun acc t => mul acc (add one t)) one

theorem foldl_onePlus : ∀ (l : List E) (acc : E),
    l.foldl (fun acc t => mul acc (add one t)) acc = mul acc (eqTab l 0)
  | [], acc => (mul_one acc).symm
  | y :: l, acc => by
    rw [List.foldl_cons, foldl_onePlus l]
    show _ = mul acc (mul (if 0 % 2 = 1 then y else sub one y) (eqTab l (0 / 2)))
    rw [ite_eq_right (by decide), Nat.zero_div, sub_eq_add, mul_assoc]

/-- In characteristic two, `Π (1 + t_q) = eq(l, 0)`. -/
theorem onePlusProd_eq (l : List E) : onePlusProd l = eqTab l 0 := by
  rw [onePlusProd, foldl_onePlus, one_mul]

theorem onePlusProd_append (l₁ l₂ : List E) :
    onePlusProd (l₁ ++ l₂) = mul (onePlusProd l₁) (onePlusProd l₂) := by
  rw [onePlusProd_eq, onePlusProd_eq, onePlusProd_eq]
  have h := eqTab_append l₁ l₂ 0 0 (Nat.two_pow_pos _)
  rwa [Nat.mul_zero, Nat.add_zero] at h

/-- A row below `2^v`: `eq(τ, x) = eq(τ[..v], x) Π_{q ≥ v} (1 + τ_q)`. -/
theorem eqTab_low (τ : List E) {v x : Nat} (hv : v ≤ τ.length) (hx : x < 2 ^ v) :
    eqTab τ x = mul (eqTab (τ.take v) x) (onePlusProd (τ.drop v)) := by
  have hl : (τ.take v).length = v := by rw [List.length_take]; omega
  have h := eqTab_append (τ.take v) (τ.drop v) x 0 (by rw [hl]; exact hx)
  rw [List.take_append_drop, Nat.mul_zero, Nat.add_zero] at h
  rw [h, onePlusProd_eq]

/-- An `eq`-weighted sum over `2^V` rows of a table that vanishes from row `2^v` on is the sum
over its `2^v` rows at `τ[..v]`, times `Π_{q ≥ v} (1 + τ_q)`. -/
theorem sum_eqTab_low {V v : Nat} (hv : v ≤ V) (τ : List E) (hτ : τ.length = V) (g : Nat → E)
    (hg : ∀ x, 2 ^ v ≤ x → g x = zero) :
    sumTo (fun x => mul (eqTab τ x) (g x)) (2 ^ V) =
      mul (onePlusProd (τ.drop v)) (sumTo (fun x => mul (eqTab (τ.take v) x) (g x)) (2 ^ v)) := by
  have hle : 2 ^ v ≤ 2 ^ V := Nat.pow_le_pow_right (by decide) hv
  rw [show 2 ^ V = 2 ^ v + (2 ^ V - 2 ^ v) by omega,
    sumTo_extend (f := fun x => mul (eqTab τ x) (g x)) (2 ^ v)
      (fun x hx => by rw [hg x hx, mul_zero]), ← sumTo_mul_left]
  exact sumTo_congr _ fun x hx => by
    rw [eqTab_low τ (by omega) hx]
    ac_rfl

/-- A region's rows padded with zero rows: the same rows below `2^v`, none above. -/
def padRows (v : Nat) (r : Rows) : Rows where
  A x j := decide (x < 2 ^ v) && r.A x j
  B x j := decide (x < 2 ^ v) && r.B x j
  C x j := decide (x < 2 ^ v) && r.C x j

theorem relOk_of_pad {v V : Nat} (hv : v ≤ V) (r : Rows) (h : relOk V (padRows v r) = true) :
    relOk v r = true := by
  unfold relOk at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro x hx
  have hx' := List.mem_range.mp hx
  have hle : 2 ^ v ≤ 2 ^ V := Nat.pow_le_pow_right (by decide) hv
  have := h x (List.mem_range.mpr (by omega))
  simpa [err, padRows, hx'] using this

theorem rowAt_false (z : E) : rowAt (fun _ => false) z = zero :=
  sumTo_eq_zero _ fun _ _ => zero_mul _

theorem pad_row_lo (s : Nat → Nat → Bool) {v x : Nat} (hx : x < 2 ^ v) :
    (fun j => decide (x < 2 ^ v) && s x j) = s x :=
  funext fun j => by simp [hx]

theorem pad_row_hi (s : Nat → Nat → Bool) {v x : Nat} (hx : 2 ^ v ≤ x) :
    (fun j => decide (x < 2 ^ v) && s x j) = fun _ => false :=
  funext fun j => by simp [show ¬ x < 2 ^ v by omega]

/-- Padding a region to `2^V` rows multiplies its `P_ab` by `Π_{q ≥ v} (1 + τ_q)`. -/
theorem Pab_pad {V v : Nat} (hv : v ≤ V) (τ : List E) (hτ : τ.length = V) (r : Rows) (z : E) :
    Pab V τ (padRows v r) z = mul (onePlusProd (τ.drop v)) (Pab v (τ.take v) r z) := by
  unfold Pab
  rw [sum_eqTab_low hv τ hτ (fun x => mul (rowAt ((padRows v r).A x) z) (rowAt ((padRows v r).B x) z))
    (fun x hx => by
      show mul (rowAt (fun j => decide (x < 2 ^ v) && r.A x j) z) _ = zero
      rw [pad_row_hi r.A hx, rowAt_false, zero_mul])]
  refine congrArg _ (sumTo_congr _ fun x hx => ?_)
  show mul _ (mul (rowAt (fun j => decide (x < 2 ^ v) && r.A x j) z)
    (rowAt (fun j => decide (x < 2 ^ v) && r.B x j) z)) = _
  rw [pad_row_lo r.A hx, pad_row_lo r.B hx]

/-- Padding a region to `2^V` rows multiplies its `P_c` by `Π_{q ≥ v} (1 + τ_q)`. -/
theorem Pc_pad {V v : Nat} (hv : v ≤ V) (τ : List E) (hτ : τ.length = V) (r : Rows) (z : E) :
    Pc V τ (padRows v r) z = mul (onePlusProd (τ.drop v)) (Pc v (τ.take v) r z) := by
  unfold Pc
  rw [sum_eqTab_low hv τ hτ (fun x => rowAt ((padRows v r).C x) z)
    (fun x hx => by
      show rowAt (fun j => decide (x < 2 ^ v) && r.C x j) z = zero
      rw [pad_row_hi r.C hx, rowAt_false])]
  refine congrArg _ (sumTo_congr _ fun x hx => ?_)
  show mul _ (rowAt (fun j => decide (x < 2 ^ v) && r.C x j) z) = _
  rw [pad_row_lo r.C hx]

/-- The scalar of region `m`: `α^m Π_{q ≥ v_m} (1 + τ_q)` (the Rust `region_scalars`). -/
def scal (vs : List Nat) (τ : List E) (α : E) (m : Nat) : E :=
  mul (npow α m) (onePlusProd (τ.drop (rv vs m)))

/-- `P_ab(z) = Σ_m w_m Σ_{x < 2^(v_m)} eq(τ[..v_m], x) A_m[x](z) B_m[x](z)`, `w_m = scal m`. -/
def PabR (vs : List Nat) (τ : List E) (α : E) (t : Nat → Rows) (z : E) : E :=
  sumTo (fun m => mul (scal vs τ α m) (Pab (rv vs m) (τ.take (rv vs m)) (t m) z)) vs.length

/-- `P_c(z) = Σ_m w_m Σ_{x < 2^(v_m)} eq(τ[..v_m], x) C_m[x](z)`. -/
def PcR (vs : List Nat) (τ : List E) (α : E) (t : Nat → Rows) (z : E) : E :=
  sumTo (fun m => mul (scal vs τ α m) (Pc (rv vs m) (τ.take (rv vs m)) (t m) z)) vs.length

def PabRPoly (vs : List Nat) (τ : List E) (α : E) (t : Nat → Rows) : UniPoly E :=
  sumPoly (fun m => (PabPoly (rv vs m) (τ.take (rv vs m)) (t m)).scale (scal vs τ α m)) vs.length

def PcRPoly (vs : List Nat) (τ : List E) (α : E) (t : Nat → Rows) : UniPoly E :=
  sumPoly (fun m => (PcPoly (rv vs m) (τ.take (rv vs m)) (t m)).scale (scal vs τ α m)) vs.length

theorem PabRPoly_length (vs : List Nat) (τ : List E) (α : E) (t : Nat → Rows) :
    (PabRPoly vs τ α t).coeffs.length ≤ 255 :=
  sumPoly_length_lt _ 254 _ fun _ _ => by rw [scale_length]; exact PabPoly_length _ _ _

theorem PcRPoly_length (vs : List Nat) (τ : List E) (α : E) (t : Nat → Rows) :
    (PcRPoly vs τ α t).coeffs.length ≤ 128 :=
  sumPoly_length_lt _ 127 _ fun _ _ => by rw [scale_length]; exact PcPoly_length _ _ _

theorem PabRPoly_eval (vs : List Nat) (τ : List E) (α : E) (t : Nat → Rows) (z : E) :
    (PabRPoly vs τ α t).eval z = PabR vs τ α t z := by
  rw [PabRPoly, sumPoly_eval]
  exact sumTo_congr _ fun _ _ => by rw [UniPoly.eval_scale, PabPoly_eval]

theorem PcRPoly_eval (vs : List Nat) (τ : List E) (α : E) (t : Nat → Rows) (z : E) :
    (PcRPoly vs τ α t).eval z = PcR vs τ α t z := by
  rw [PcRPoly, sumPoly_eval]
  exact sumTo_congr _ fun _ _ => by rw [UniPoly.eval_scale, PcPoly_eval]

/-- `Q(z) = Σ_m w_m Σ_{x < 2^(v_m)} eq(τ[..v_m], x) (A_m[x](z) B_m[x](z) + C_m[x](z))`: the one
polynomial of the zerocheck of `A B + C` (Flock's plain zerocheck with the skip; `A B - C` in
characteristic two). It has degree at most 254 and vanishes on `S` for every `τ` and `α`
exactly when every region satisfies the relation (the pinned step and `alpha_sum`). -/
def QR (vs : List Nat) (τ : List E) (α : E) (t : Nat → Rows) (z : E) : E :=
  sumTo (fun m => mul (scal vs τ α m)
    (sumTo (fun x => mul (eqTab (τ.take (rv vs m)) x)
      (add (mul (rowAt ((t m).A x) z) (rowAt ((t m).B x) z)) (rowAt ((t m).C x) z)))
      (2 ^ rv vs m))) vs.length

theorem QR_eq (vs : List Nat) (τ : List E) (α : E) (t : Nat → Rows) (z : E) :
    QR vs τ α t z = add (PabR vs τ α t z) (PcR vs τ α t z) := by
  unfold QR PabR PcR Pab Pc
  rw [← sumTo_add]
  refine sumTo_congr _ fun m _ => ?_
  rw [← left_distrib, ← sumTo_add]
  exact congrArg _ (sumTo_congr _ fun x _ => left_distrib _ _ _)

/-- **A region of fewer than `d = min pins.count V` row variables.** Its rows meet only pinned
coordinates (`τ[..v] = pins.point[..v]`), and its scalar's product over `q ≥ v` is the pinned
constant `Π_{v ≤ q < d} (1 + pins.point_q)`, which is nonzero, times the drawn part. -/
theorem small_region (V v : Nat) (ρ : List E) (hv : v ≤ min pins.count V) :
    (tauOf pins V ρ).take v = pins.point.take v ∧
      onePlusProd ((tauOf pins V ρ).drop v) = mul (onePlusProd ((pin pins V).drop v)) (onePlusProd ρ) ∧
      onePlusProd ((pin pins V).drop v) ≠ zero := by
  have hl : v ≤ (pin pins V).length := by rw [pin_length]; exact hv
  refine ⟨?_, ?_, ?_⟩
  · rw [tauOf, List.take_append_of_le_length hl, pin, List.take_take, Nat.min_eq_left hv]
  · rw [tauOf, List.drop_append_of_le_length hl, onePlusProd_append]
  · have hpairs : ∀ p ∈ ((pins.point.zip pins.gens).take (min pins.count V)).drop v,
        mul p.1 (add one p.2) = p.2 :=
      fun p hp => pins.spec p (List.mem_of_mem_take (List.mem_of_mem_drop hp))
    have e : (pin pins V).drop v = (((pins.point.zip pins.gens).take (min pins.count V)).drop v).map Prod.fst := by
      rw [List.map_drop, pins.pairs_fst, pin]
    rw [e, onePlusProd_eq, eqTab_eq_mono _ hpairs, monoTab_zero, mul_one]
    exact prodL_ne_zero _ hpairs

/-! ## 6. The pinned zero-check and the region challenge -/

/-- Table `k`: `F_(k % 128)` of region `k / 128`, padded to `2^V` rows. -/
def regTabs (V : Nat) (vs : List Nat) (t : Nat → Rows) (k : Nat) : Nat → E :=
  pinTabs pins V (padRows (rv vs (k / 128)) (t (k / 128))) (k % 128)

/-- The vector zero-check of the `128 M` tables over the `V - d` drawn coordinates. -/
def pinRed (V : Nat) (vs : List Nat) : Red E (Nat → Rows) ((Nat → Rows) × List E) :=
  vzeroRed (V - min pins.count V) (128 * vs.length) (regTabs pins V vs) (fun _ => true)

/-- Values `cs x j m` (`j < K`, `m < M`) all zero. -/
def vpowIn {X : Type} (K M : Nat) (cs : X → Nat → Nat → E) (ok : X → Bool) (x : X) : Bool :=
  ok x && (List.range K).all fun j => (List.range M).all fun m => decide (cs x j m = zero)

/-- For each `j < K`, `Σ_{m < M} α^m cs x j m = 0`. -/
def vpowOut {X : Type} (K M : Nat) (cs : X → Nat → Nat → E) (ok : X → Bool) (o : X × E) : Bool :=
  ok o.1 && (List.range K).all fun j =>
    decide (sumTo (fun m => mul (npow o.2 m) (cs o.1 j m)) M = zero)

/-- Batching by the powers of one challenge `α`, for `K` claims at once: the values
`cs x j m`, claimed zero, become `Σ_m α^m cs x j m = 0` for each `j`. -/
def vpowRed {X : Type} (K M : Nat) (cs : X → Nat → Nat → E) (ok : X → Bool) : Red E X (X × E) where
  N := 1
  deg := fun _ => M - 1
  run _ x rs := some (x, rs.headD zero)
  live _ x pref := match pref with
    | [] => vpowIn K M cs ok x
    | α :: _ => vpowOut K M cs ok (x, α)

theorem vpowRed_sound {X : Type} (K M : Nat) (cs : X → Nat → Nat → E) (ok : X → Bool) :
    (vpowRed K M cs ok).Sound (vpowIn K M cs ok) (vpowOut K M cs ok) where
  start _ _ hl := hl
  finish P x rs hlen hacc := by
    simp only [vpowRed] at hlen
    match rs, hlen with
    | [α], _ => simpa only [Red.accepts, vpowRed, List.headD] using hacc
  flip S hS P x pref hlen hdead := by
    simp only [vpowRed] at hlen
    match pref, hlen with
    | [], _ =>
      simp only [vpowRed, List.nil_append] at hdead ⊢
      cases hok : ok x with
      | false =>
        simp only [vpowOut, hok, Bool.false_and]
        exact filter_false_length S _
      | true =>
        obtain ⟨j, hj, m, hm, hne⟩ : ∃ j, j < K ∧ ∃ m, m < M ∧ cs x j m ≠ zero :=
          Classical.byContradiction fun hno => by
            have : vpowIn K M cs ok x = true := by
              simp only [vpowIn, hok, Bool.true_and, List.all_eq_true, List.mem_range,
                decide_eq_true_eq]
              exact fun j hj m hm => Classical.byContradiction fun h => hno ⟨j, hj, m, hm, h⟩
            rw [this] at hdead
            cases hdead
        have hp : ∀ α, (⟨(List.range M).map (cs x j)⟩ : UniPoly E).eval α =
            sumTo (fun m => mul (npow α m) (cs x j m)) M := fun α => evalCoeffs_range _ α M
        refine Nat.le_trans (length_filter_mono S _ _ fun r _ hr => ?_)
          (schwartzZippel_roots_le_deg (M - 1) ⟨(List.range M).map (cs x j)⟩ S hS
            (by show ((List.range M).map (cs x j)).length ≤ M - 1 + 1; simp; omega)
            ⟨cs x j m, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩, hne⟩)
        simp only [vpowOut, hok, Bool.true_and, List.all_eq_true, List.mem_range,
          decide_eq_true_eq] at hr
        exact decide_eq_true (by rw [hp]; exact hr j hj)

/-- What the region challenge batches: the extension at `ρ` of `F_j` of region `m`. -/
def alphaCs (V : Nat) (vs : List Nat) (o : (Nat → Rows) × List E) (j m : Nat) : E :=
  mle (pinTabs pins V (padRows (rv vs m) (o.1 m)) j) o.2

def lenOk (V : Nat) (o : (Nat → Rows) × List E) : Bool := decide (o.2.length = V - min pins.count V)

/-- The claim between the drawn coordinates and `α`: every `F_j` of every region vanishes at
`ρ`. -/
def alphaIn (V : Nat) (vs : List Nat) : (Nat → Rows) × List E → Bool :=
  vpowIn 128 vs.length (alphaCs pins V vs) (lenOk pins V)

/-- The region challenge `α` (drawn with the coordinates of `τ`, after them: `ArxCo::bind`). -/
def alphaRed (V : Nat) (vs : List Nat) : Red E ((Nat → Rows) × List E) (((Nat → Rows) × List E) × E) :=
  vpowRed 128 vs.length (alphaCs pins V vs) (lenOk pins V)

/-- From the regions' relation, through the pinned weights' `GF(2)`-independence for each
region padded to `2^V` rows. -/
theorem pinRed_sound (V : Nat) (vs : List Nat) (hvs : ∀ m, m < vs.length → rv vs m ≤ V) :
    (pinRed pins V vs).Sound (regOk vs) (alphaIn pins V vs) :=
  sound_mono (vzeroRed_sound (V - min pins.count V) (128 * vs.length) (regTabs pins V vs) (fun _ => true))
    (fun t h => by
      simp only [Bool.true_and, List.all_eq_true, List.mem_range] at h
      unfold regOk
      rw [List.all_eq_true]
      intro m hm
      have hm' := List.mem_range.mp hm
      refine relOk_of_pad (hvs m hm') _ (relOk_of_pinTabs pins V _ ?_)
      rw [List.all_eq_true]
      intro j hj
      have hj' := List.mem_range.mp hj
      have hk := h (j + 128 * m) (by omega)
      unfold regTabs at hk
      rwa [show (j + 128 * m) / 128 = m by omega, show (j + 128 * m) % 128 = j by omega] at hk)
    (fun o h => by
      simp only [alphaIn, vpowIn, lenOk, alphaCs, Bool.and_eq_true, List.all_eq_true,
        List.mem_range, decide_eq_true_eq] at h
      simp only [Bool.true_and, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        decide_eq_true_eq]
      exact ⟨h.1, fun k hk => by unfold regTabs; exact of_decide_eq_true (h.2 (k % 128) (Nat.mod_lt _ (by decide)) (k / 128) (by omega))⟩)

/-- The batched sum of the region challenge is `P_ab(s_j) + P_c(s_j)` with the region scalars. -/
theorem alpha_sum (V : Nat) (vs : List Nat) (hvs : ∀ m, m < vs.length → rv vs m ≤ V)
    (o : (Nat → Rows) × List E) (hρ : o.2.length = V - min pins.count V) (α : E) {j : Nat} (hj : j < 128) :
    sumTo (fun m => mul (npow α m) (alphaCs pins V vs o j m)) vs.length =
      QR vs (tauOf pins V o.2) α o.1 (skipPt F j) := by
  rw [QR_eq]
  unfold PabR PcR
  rw [← sumTo_add]
  refine sumTo_congr _ fun m hm => ?_
  unfold alphaCs scal
  rw [mle_pinTabs pins V _ o.2 hρ hj, Pab_pad (hvs m hm) _ (tau_length pins hρ),
    Pc_pad (hvs m hm) _ (tau_length pins hρ), ← left_distrib, ← left_distrib, mul_assoc]

/-- The claim after the region challenge: `Q` vanishes on `S`, with the region scalars at
`τ = pin ++ ρ` and `α`. -/
def skipIn (V : Nat) (vs : List Nat) (a : ((Nat → Rows) × List E) × E) : Bool :=
  decide (a.1.2.length = V - min pins.count V) &&
    (List.range 128).all fun j => decide (QR vs (tauOf pins V a.1.2) a.2 a.1.1 (skipPt F j) = zero)

theorem alphaRed_sound (V : Nat) (vs : List Nat) (hvs : ∀ m, m < vs.length → rv vs m ≤ V) :
    (alphaRed pins V vs).Sound (alphaIn pins V vs) (skipIn pins V vs) :=
  sound_mono (vpowRed_sound 128 vs.length (alphaCs pins V vs) (lenOk pins V)) (fun _ h => h)
    (fun a h => by
      simp only [skipIn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range] at h
      simp only [vpowOut, lenOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range]
      refine ⟨h.1, fun j hj => ?_⟩
      rw [alpha_sum pins V vs hvs a.1 h.1 a.2 hj, h.2 j hj])

/-! ## 7. The skip round -/

/-- What the row rounds carry: the regions' rows, the drawn coordinates, `α` and `λ`. -/
structure Ctx (F : ChallengeField) where
  t : Nat → Rows
  rho : List E
  alpha : E
  lam : E

/-- Region `m`'s polynomial at `λ` as a table over its rows: `A_m~(λ, x)`. -/
def aLam (c : Ctx F) (m : Nat) (x : Nat) : E := rowAt ((c.t m).A x) c.lam

def bLam (c : Ctx F) (m : Nat) (x : Nat) : E := rowAt ((c.t m).B x) c.lam

def cLam (c : Ctx F) (m : Nat) (x : Nat) : E := rowAt ((c.t m).C x) c.lam

variable (F) in
/-- `χ_v(x) = Π_{q ≥ v} (1 + x_q)` on the cube: one on the first `2^v` rows, zero above. -/
def chi (v x : Nat) : E := if x < 2 ^ v then one else zero

/-- Region `m`'s product term of the row rounds: `α^m eq(τ, x) χ_(v_m)(x) A_m~(λ, x[..v_m])
B_m~(λ, x[..v_m])`, the last two factors free of the variables `q ≥ v_m` and `χ` free of the
others, so every variable has degree at most 3. -/
def regionTerm (V : Nat) (vs : List Nat) (c : Ctx F) (m : Nat) : Term E :=
  (npow c.alpha m,
    [Factor.full (eqTab (tauOf pins V c.rho)), ⟨chi F (rv vs m), fun i => decide (rv vs m ≤ i)⟩,
      ⟨fun x => aLam c m (x % 2 ^ rv vs m), fun i => decide (i < rv vs m)⟩,
      ⟨fun x => bLam c m (x % 2 ^ rv vs m), fun i => decide (i < rv vs m)⟩])

/-- Region `m`'s linear term: `α^m eq(τ, x) χ_(v_m)(x) C_m~(λ, x[..v_m])`. -/
def regionTermC (V : Nat) (vs : List Nat) (c : Ctx F) (m : Nat) : Term E :=
  (npow c.alpha m,
    [Factor.full (eqTab (tauOf pins V c.rho)), ⟨chi F (rv vs m), fun i => decide (rv vs m ≤ i)⟩,
      ⟨fun x => cLam c m (x % 2 ^ rv vs m), fun i => decide (i < rv vs m)⟩])

/-- The row rounds' summand over the `V` row variables:
`Σ_m α^m eq(τ, x) χ_(v_m)(x) (A_m~ B_m~ + C_m~)(λ, x[..v_m])`. -/
def rowTerms (V : Nat) (vs : List Nat) (c : Ctx F) : List (Term E) :=
  (List.range vs.length).map (regionTerm pins V vs c) ++ (List.range vs.length).map (regionTermC pins V vs c)

/-- The side claim carried through the row rounds: `ρ` has `V - d` entries. -/
def rowOk (V : Nat) (c : Ctx F) : Bool := decide (c.rho.length = V - min pins.count V)

theorem evalTerms_range (f : Nat → Term E) (x : Nat) : ∀ M,
    evalTerms ((List.range M).map f) x = sumTo (fun m => mul (f m).1 (prodAt (f m).2 x)) M
  | 0 => by simp [evalTerms]; rfl
  | M + 1 => by
    rw [List.range_succ, List.map_append, evalTerms_append, evalTerms_range f x M]
    show _ = add (sumTo _ M) _
    simp only [List.map_cons, List.map_nil, evalTerms, add_zero]

theorem evalMle_range (f : Nat → Term E) (rs : List E) : ∀ M,
    evalMle ((List.range M).map f) rs = sumTo (fun m => mul (f m).1 (prodMle (f m).2 rs)) M
  | 0 => by simp [evalMle]; rfl
  | M + 1 => by
    rw [List.range_succ, List.map_append, evalMle_append, evalMle_range f rs M]
    show _ = add (sumTo _ M) _
    simp only [List.map_cons, List.map_nil, evalMle, add_zero]

/-- The row rounds sum to `Q(λ)`. -/
theorem cubeSum_rowTerms (V : Nat) (vs : List Nat) (hvs : ∀ m, m < vs.length → rv vs m ≤ V)
    (c : Ctx F) (hρ : c.rho.length = V - min pins.count V) :
    cubeSum (rowTerms pins V vs c) V = QR vs (tauOf pins V c.rho) c.alpha c.t c.lam := by
  have e : ∀ x, evalTerms (rowTerms pins V vs c) x =
      add (sumTo (fun m => mul (regionTerm pins V vs c m).1 (prodAt (regionTerm pins V vs c m).2 x))
          vs.length)
        (sumTo (fun m => mul (regionTermC pins V vs c m).1 (prodAt (regionTermC pins V vs c m).2 x))
          vs.length) := fun x => by
    rw [rowTerms, evalTerms_append, evalTerms_range, evalTerms_range]
  unfold cubeSum
  rw [sumTo_congr _ fun x _ => e x, sumTo_add, QR_eq]
  unfold PabR PcR
  congr 1
  · rw [sumTo_comm]
    refine sumTo_congr _ fun m hm => ?_
    have hv := hvs m hm
    simp only [regionTerm, prodAt, Factor.full, mul_one]
    rw [sumTo_mul_left,
      sum_eqTab_low hv _ (tau_length pins hρ)
        (fun x => mul (chi F (rv vs m) x)
          (mul (aLam c m (x % 2 ^ rv vs m)) (bLam c m (x % 2 ^ rv vs m))))
        (fun x hx => by rw [chi, ite_eq_right (by omega), zero_mul]),
      scal, mul_assoc]
    refine congrArg _ (congrArg _ (sumTo_congr _ fun x hx => ?_))
    rw [chi, ite_eq_left hx, one_mul, Nat.mod_eq_of_lt hx]
    rfl
  · rw [sumTo_comm]
    refine sumTo_congr _ fun m hm => ?_
    have hv := hvs m hm
    simp only [regionTermC, prodAt, Factor.full, mul_one]
    rw [sumTo_mul_left,
      sum_eqTab_low hv _ (tau_length pins hρ)
        (fun x => mul (chi F (rv vs m) x) (cLam c m (x % 2 ^ rv vs m)))
        (fun x hx => by rw [chi, ite_eq_right (by omega), zero_mul]),
      scal, mul_assoc]
    refine congrArg _ (congrArg _ (sumTo_congr _ fun x hx => ?_))
    rw [chi, ite_eq_left hx, one_mul, Nat.mod_eq_of_lt hx]
    rfl

/-- The receiver's `Q(λ)` from the 128 sent values `Q` on `Λ`:
`Σ_{i<128} sent_i point_weights(λ)_(128 + i)`. -/
def qAt (msg : List E) (lam : E) : E :=
  sumTo (fun i => mul (msg.getD i zero) (lagW 256 (128 + i) lam)) 128

/-- The receiver's values on the 256 points: zero on `S`, the message on `Λ`. -/
def qVals (msg : List E) (j : Nat) : E := if j < 128 then zero else msg.getD (j - 128) zero

/-- `qAt` is the value at `λ` of the polynomial of degree below 256 through `qVals`. -/
theorem qAt_eq (msg : List E) (lam : E) : qAt msg lam = dotW 256 (qVals msg) lam := by
  unfold dotW qAt
  rw [show (256 : Nat) = 128 + 128 from rfl, Twist.sumTo_add_len,
    sumTo_eq_zero (f := fun j => mul (qVals msg j) (lagW (128 + 128) j lam)) 128
      (fun j hj => by
        show mul (qVals msg j) _ = zero
        rw [qVals, ite_eq_left hj, zero_mul]),
    zero_add]
  exact sumTo_congr _ fun i _ => by
    show _ = mul (qVals msg (128 + i)) _
    rw [qVals, ite_eq_right (by omega), show 128 + i - 128 = i by omega]

/-- `verify`: the 128 sent values, `Q` on `Λ`; at the challenge `λ`, the receiver's claim for
the row rounds is `qAt`. A message of another length is refused. -/
def skipRun (a : ((Nat → Rows) × List E) × E) (msg : List E) (lam : E) : Option (Ctx F × E) :=
  if msg.length = 128 then some (⟨a.1.1, a.1.2, a.2, lam⟩, qAt msg lam) else none

/-- After `λ`: the receiver's value is the true `Q(λ)`. -/
def skipLive (V : Nat) (vs : List Nat) (a : ((Nat → Rows) × List E) × E) (msg : List E)
    (lam : E) : Bool :=
  match skipRun a msg lam with
  | some b => scIn V (rowTerms pins V vs) (rowOk pins V) b
  | none => false

/-- The skip round: message of step `1`, one challenge, `255` flips. -/
def skipRed (V : Nat) (vs : List Nat) : Red E (((Nat → Rows) × List E) × E) (Ctx F × E) where
  N := 1
  deg := fun _ => 255
  run P a rs := match rs with
    | [lam] => skipRun a (P [] 1) lam
    | _ => none
  live P a pref := match pref with
    | [] => skipIn pins V vs a
    | lam :: _ => skipLive pins V vs a (P [] 1) lam

theorem sub_length_le (p q : UniPoly E) {n : Nat} (hp : p.coeffs.length ≤ n)
    (hq : q.coeffs.length ≤ n) : (p.sub q).coeffs.length ≤ n :=
  Nat.le_trans (UniPoly.subCoeffs_length_le p.coeffs q.coeffs) (Nat.max_le.mpr ⟨hp, hq⟩)

/-- `Q` as a polynomial: `P_ab - P_c`, which is `P_ab + P_c` in characteristic two. -/
def QRPoly (vs : List Nat) (τ : List E) (α : E) (t : Nat → Rows) : UniPoly E :=
  (PabRPoly vs τ α t).sub (PcRPoly vs τ α t)

/-- `Q` has degree at most 254. -/
theorem QRPoly_length (vs : List Nat) (τ : List E) (α : E) (t : Nat → Rows) :
    (QRPoly vs τ α t).coeffs.length ≤ 255 :=
  sub_length_le _ _ (PabRPoly_length _ _ _ _) (Nat.le_trans (PcRPoly_length _ _ _ _) (by decide))

theorem QRPoly_eval (vs : List Nat) (τ : List E) (α : E) (t : Nat → Rows) (z : E) :
    (QRPoly vs τ α t).eval z = QR vs τ α t z := by
  rw [QRPoly, UniPoly.eval_sub, PabRPoly_eval, PcRPoly_eval, sub_eq_add, QR_eq]

/-- From a false `skipIn`, at most 255 values of `λ` make the receiver's `Q(λ)` the true one:
the receiver's polynomial is zero on `S` and has degree at most 255, the true `Q` is not zero
on `S`, so their difference is a nonzero polynomial with at most 256 coefficients. -/
theorem skip_flip (V : Nat) (vs : List Nat) (hvs : ∀ m, m < vs.length → rv vs m ≤ V)
    (S : List E) (hS : S.Nodup) (a : ((Nat → Rows) × List E) × E) (msg : List E)
    (hdead : skipIn pins V vs a = false) :
    (S.filter fun lam => skipLive pins V vs a msg lam).length ≤ 255 := by
  have none_case : (∀ lam, skipLive pins V vs a msg lam = false) →
      (S.filter fun lam => skipLive pins V vs a msg lam).length ≤ 255 := fun h =>
    Nat.le_trans (length_filter_mono S _ (fun _ => false) fun r _ hr => by rw [h r] at hr; exact hr)
      (filter_false_length S 255)
  by_cases hm : msg.length = 128
  case neg => exact none_case fun lam => by simp only [skipLive, skipRun, hm, ite_false]
  by_cases hlen : a.1.2.length = V - min pins.count V
  case neg =>
    exact none_case fun lam => by
      simp only [skipLive, skipRun, hm, ite_true, scIn, rowOk, hlen, decide_false,
        Bool.false_and]
  obtain ⟨j, hj, hne⟩ : ∃ j, j < 128 ∧ QR vs (tauOf pins V a.1.2) a.2 a.1.1 (skipPt F j) ≠ zero :=
    Classical.byContradiction fun hno => by
      have : skipIn pins V vs a = true := by
        simp only [skipIn, hlen, decide_true, Bool.true_and, List.all_eq_true, List.mem_range,
          decide_eq_true_eq]
        exact fun j hj => Classical.byContradiction fun h => hno ⟨j, hj, h⟩
      rw [this] at hdead
      cases hdead
  obtain ⟨D, hDd⟩ : ∃ D, D = (lagrangePoly (skipPt F) (qVals msg) 256).sub
      (QRPoly vs (tauOf pins V a.1.2) a.2 a.1.1) := ⟨_, rfl⟩
  have hD : ∀ z, D.eval z = sub (qAt msg z) (QR vs (tauOf pins V a.1.2) a.2 a.1.1 z) := fun z => by
    rw [hDd, UniPoly.eval_sub, lagrangePoly_eval, QRPoly_eval, qAt_eq, dotW_eq_interpAt]
  have hnz : ∃ c ∈ D.coeffs, c ≠ zero := Classical.byContradiction fun hno => by
    have h1 : D.eval (skipPt F j) = zero :=
      UniPoly.evalCoeffs_eq_zero_of_all_zero (skipPt F j) D.coeffs fun c hc =>
        Classical.byContradiction fun h => hno ⟨c, hc, h⟩
    rw [hD, qAt_eq, dotW_node (Nat.le_refl _) _ (by omega), qVals, ite_eq_left hj, sub_eq_add,
      zero_add] at h1
    exact hne h1
  have hlenD : D.coeffs.length ≤ 255 + 1 := by
    rw [hDd]
    exact sub_length_le _ _ (lagrangePoly_length (skipPt F) _ 256 (by decide))
      (Nat.le_succ_of_le (QRPoly_length _ _ _ _))
  refine Nat.le_trans (length_filter_mono S _ _ fun lam _ hl => ?_)
    (schwartzZippel_roots_le_deg 255 D S hS hlenD hnz)
  have e : skipLive pins V vs a msg lam =
      scIn V (rowTerms pins V vs) (rowOk pins V) (⟨a.1.1, a.1.2, a.2, lam⟩, qAt msg lam) := by
    unfold skipLive skipRun
    rw [ite_eq_left hm]
  rw [e] at hl
  unfold scIn at hl
  simp only [Bool.and_eq_true] at hl
  have h2' := of_decide_eq_true hl.2
  rw [cubeSum_rowTerms pins V vs hvs _ hlen] at h2'
  exact decide_eq_true (by rw [hD, h2', sub_self])

theorem skipRed_sound (V : Nat) (vs : List Nat) (hvs : ∀ m, m < vs.length → rv vs m ≤ V) :
    (skipRed pins V vs).Sound (skipIn pins V vs) (scIn V (rowTerms pins V vs) (rowOk pins V)) where
  start _ _ hl := hl
  finish P a rs hlen hacc := by
    match rs, hlen with
    | [lam], _ =>
      unfold Red.accepts at hacc
      show skipLive pins V vs a (P [] 1) lam = true
      have e : (skipRed pins V vs).run P a [lam] = skipRun a (P [] 1) lam := rfl
      rw [e] at hacc
      unfold skipLive
      revert hacc
      cases skipRun a (P [] 1) lam <;> exact id
  flip S hS P a pref hlen hdead := by
    have hp : pref = [] := List.eq_nil_of_length_eq_zero (by
      have : pref.length < 1 := hlen
      omega)
    subst hp
    exact skip_flip pins V vs hvs S hS a (P [] 1) hdead

/-! ## 8. The row rounds and the last check -/

theorem lt_mul_iff {P b c d : Nat} (hb : b < P) : b + P * c < P * d ↔ c < d := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hc
    have := Nat.mul_le_mul_left P (Nat.not_lt.mp hc)
    omega
  · intro h
    have := Nat.mul_le_mul_left P (show c + 1 ≤ d by omega)
    rw [Nat.mul_succ] at this
    omega

/-- `χ_v` does not depend on the variables below `v`. -/
theorem chi_valid (v : Nat) : (⟨chi F v, fun i => decide (v ≤ i)⟩ : Factor E).Valid := by
  intro i hi a b hb
  have hi' : i < v := by simpa using hi
  obtain ⟨k, rfl⟩ : ∃ k, v = i + 1 + k := ⟨v - i - 1, by omega⟩
  have hv : 2 ^ (i + 1 + k) = 2 ^ i * (2 * 2 ^ k) := by
    rw [Nat.pow_add, Nat.pow_succ, Nat.mul_assoc]
  have hiff : b + 2 ^ i * (2 * a) < 2 ^ (i + 1 + k) ↔ b + 2 ^ i * (2 * a + 1) < 2 ^ (i + 1 + k) := by
    rw [hv, lt_mul_iff hb, lt_mul_iff hb]
    omega
  show chi F _ _ = chi F _ _
  unfold chi
  by_cases h : b + 2 ^ i * (2 * a) < 2 ^ (i + 1 + k)
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]

/-- A table read through `x % 2^v` does not depend on the variables from `v` on. -/
theorem per_valid (v : Nat) (f : Nat → E) :
    (⟨fun x => f (x % 2 ^ v), fun i => decide (i < v)⟩ : Factor E).Valid := by
  intro i hi a b _
  have hi' : v ≤ i := by simpa using hi
  obtain ⟨k, rfl⟩ : ∃ k, i = v + k := ⟨i - v, by omega⟩
  show f _ = f _
  rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left]

theorem regionTerm_deg (V : Nat) (vs : List Nat) (c : Ctx F) (m i : Nat) :
    termDeg (regionTerm pins V vs c m) i ≤ 3 := by
  by_cases h : rv vs m ≤ i
  · simp [termDeg, regionTerm, Factor.full, h, Nat.not_lt.mpr h]
  · simp [termDeg, regionTerm, Factor.full, h, Nat.not_le.mp h]

theorem regionTermC_deg (V : Nat) (vs : List Nat) (c : Ctx F) (m i : Nat) :
    termDeg (regionTermC pins V vs c m) i ≤ 3 := by
  by_cases h : rv vs m ≤ i
  · simp [termDeg, regionTermC, Factor.full, h, Nat.not_lt.mpr h]
  · simp [termDeg, regionTermC, Factor.full, h, Nat.not_le.mp h]

/-- The degree-3 sum-check over the `V` row variables (`prove_product_rows`, messages of step
`2`). -/
def rowsRed (V : Nat) (vs : List Nat) : Red E (Ctx F × E) (Ctx F × List E × E) :=
  scRed 2 V (fun _ => 3) (rowTerms pins V vs) (rowOk pins V)

theorem rowsRed_sound (V : Nat) (vs : List Nat) :
    (rowsRed pins V vs).Sound (scIn V (rowTerms pins V vs) (rowOk pins V)) (scOut V (rowTerms pins V vs) (rowOk pins V)) :=
  scRed_sound 2 V _ _ _
    (fun c t ht f hf => by
      simp only [rowTerms, List.mem_append, List.mem_map, List.mem_range] at ht
      rcases ht with ⟨m, _, rfl⟩ | ⟨m, _, rfl⟩
      · simp only [regionTerm, List.mem_cons, List.mem_nil_iff, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · exact Factor.full_valid _
        · exact chi_valid _
        · exact per_valid (rv vs m) (aLam c m)
        · exact per_valid (rv vs m) (bLam c m)
      · simp only [regionTermC, List.mem_cons, List.mem_nil_iff, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact Factor.full_valid _
        · exact chi_valid _
        · exact per_valid (rv vs m) (cLam c m))
    (fun c t ht i => by
      simp only [rowTerms, List.mem_append, List.mem_map, List.mem_range] at ht
      rcases ht with ⟨m, _, rfl⟩ | ⟨m, _, rfl⟩
      · exact regionTerm_deg pins V vs c m i
      · exact regionTermC_deg pins V vs c m i)

theorem mle_chi (v : Nat) (rs : List E) (hv : v ≤ rs.length) :
    mle (chi F v) rs = onePlusProd (rs.drop v) := by
  have hl : (rs.take v).length = v := by rw [List.length_take]; omega
  conv => lhs; rw [← List.take_append_drop v rs]
  rw [mle_append, hl]
  have e : ∀ hi, mle (fun lo => chi F v (lo + 2 ^ v * hi)) (rs.take v) =
      if hi = 0 then one else zero := fun hi => by
    rw [mle_congr (w := fun _ => if hi = 0 then one else zero) _ (fun lo hlo => ?_), mle_const]
    rw [hl] at hlo
    unfold chi
    cases hi with
    | zero => simp [hlo]
    | succ k => rw [ite_eq_right (by rw [Nat.mul_succ]; omega), ite_eq_right (by omega)]
  rw [mle_congr (w := fun hi => if hi = 0 then one else zero) _ (fun hi _ => e hi),
    ← sum_eq_mul_eq_mle, onePlusProd_eq,
    sumTo_single (k := 0) _ (Nat.two_pow_pos _) (fun i _ hi => by rw [ite_eq_right hi, mul_zero]),
    ite_eq_left rfl, mul_one]

theorem mle_per (v : Nat) (f : Nat → E) (rs : List E) (hv : v ≤ rs.length) :
    mle (fun x => f (x % 2 ^ v)) rs = mle f (rs.take v) := by
  have hl : (rs.take v).length = v := by rw [List.length_take]; omega
  conv => lhs; rw [← List.take_append_drop v rs]
  rw [mle_append, hl]
  rw [mle_congr (w := fun _ => mle f (rs.take v)) _ (fun hi _ => mle_congr _ fun lo hlo => by
      rw [hl] at hlo
      show f ((lo + 2 ^ v * hi) % 2 ^ v) = f lo
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]),
    mle_const]

/-- `final_weights`: `eq(τ, r) α^m Π_{q ≥ v_m} (1 + r_q)`. -/
def finW (vs : List Nat) (τ r : List E) (α : E) (m : Nat) : E :=
  mul (mul (eqPoints τ r) (npow α m)) (onePlusProd (r.drop (rv vs m)))

/-- `final_claim`: `Σ_m (fa_m fb_m + fc_m) w_m`. -/
def finalClaim (vs : List Nat) (τ r : List E) (α : E) (fa fb fc : Nat → E) : E :=
  sumTo (fun m => mul (add (mul (fa m) (fb m)) (fc m)) (finW vs τ r α m)) vs.length

/-- What the last check leaves: the row-rounds context, the row point `r`, and each region's
sent `(fa_m, fb_m, fc_m)`. -/
structure FinOut (F : ChallengeField) where
  c : Ctx F
  r : List E
  fa : Nat → E
  fb : Nat → E
  fc : Nat → E

/-- The last check: the sent triples `(fa_m, fb_m, fc_m)` (message of step `3`, `3 M` values)
and `reduced + final_claim(final_weights, fa fb + fc) = 0` (`ArxCo::verify_in`). -/
def finCheck (V : Nat) (vs : List Nat) (o : Ctx F × List E × E) (msg : List E) : Option (FinOut F) :=
  if msg.length = 3 * vs.length ∧
      add o.2.2 (finalClaim vs (tauOf pins V o.1.rho) o.2.1 o.1.alpha (fun m => msg.getD (3 * m) zero)
        (fun m => msg.getD (3 * m + 1) zero) (fun m => msg.getD (3 * m + 2) zero)) = zero then
    some ⟨o.1, o.2.1, fun m => msg.getD (3 * m) zero, fun m => msg.getD (3 * m + 1) zero,
      fun m => msg.getD (3 * m + 2) zero⟩
  else none

def finRed (V : Nat) (vs : List Nat) : Red E (Ctx F × List E × E) (FinOut F) :=
  Red.step 3 (finCheck pins V vs) (scOut V (rowTerms pins V vs) (rowOk pins V))

/-- What is left for the caller: `ρ` has `V - d` entries, `r` has `V` entries, and `fa_m`,
`fb_m`, `fc_m` are the extensions of region `m`'s polynomials at `(λ, r[..v_m])`. -/
def finOut (V : Nat) (vs : List Nat) (o : FinOut F) : Bool :=
  rowOk pins V o.c && decide (o.r.length = V) && (List.range vs.length).all fun m =>
    decide (o.fa m = mle (aLam o.c m) (o.r.take (rv vs m))) &&
      decide (o.fb m = mle (bLam o.c m) (o.r.take (rv vs m))) &&
      decide (o.fc m = mle (cLam o.c m) (o.r.take (rv vs m)))

theorem finRed_sound (V : Nat) (vs : List Nat) (hvs : ∀ m, m < vs.length → rv vs m ≤ V) :
    (finRed pins V vs).Sound (scOut V (rowTerms pins V vs) (rowOk pins V)) (finOut pins V vs) :=
  Red.step_sound 3 _ _ _ fun o msg b hf hout => by
    unfold finCheck at hf
    split at hf
    · rename_i hchk
      cases hf
      simp only [finOut, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range] at hout
      obtain ⟨⟨hok, hr⟩, hfab⟩ := hout
      have hρ : o.1.rho.length = V - min pins.count V := by
        simp only [rowOk, decide_eq_true_eq] at hok
        exact hok
      simp only [scOut, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hok, hr⟩, ?_⟩
      rw [eq_of_add_eq_zero hchk.2]
      unfold finalClaim rowTerms
      rw [evalMle_append, evalMle_range, evalMle_range, ← sumTo_add]
      refine sumTo_congr _ fun m hm => ?_
      obtain ⟨⟨hfa, hfb⟩, hfc⟩ := hfab m hm
      have hv : rv vs m ≤ o.2.1.length := by rw [hr]; exact hvs m hm
      simp only [regionTerm, regionTermC, prodMle, Factor.full, mul_one]
      rw [hfa, hfb, hfc, mle_eqTab _ _ (by rw [tau_length pins hρ, hr]), mle_chi _ _ hv,
        mle_per _ _ _ hv, mle_per _ _ _ hv, mle_per _ _ _ hv, finW, right_distrib]
      ac_rfl
    · cases hf

/-! ## 9. The composition and its count -/

/-- The skip zerocheck of the regions `vs` (`2^(v_m)` rows each, `V ≥ v_m`): the pinned
zero-check, the region challenge, the skip round, the row rounds and the last check. -/
def skipZerocheck (V : Nat) (vs : List Nat) : Red E (Nat → Rows) (FinOut F) :=
  (pinRed pins V vs).comp ((alphaRed pins V vs).comp ((skipRed pins V vs).comp ((rowsRed pins V vs).comp (finRed pins V vs))))

theorem skipZerocheck_sound (V : Nat) (vs : List Nat) (hvs : ∀ m, m < vs.length → rv vs m ≤ V) :
    (skipZerocheck pins V vs).Sound (regOk vs) (finOut pins V vs) :=
  Red.comp_sound (pinRed_sound pins V vs hvs) (Red.comp_sound (alphaRed_sound pins V vs hvs)
    (Red.comp_sound (skipRed_sound pins V vs hvs)
      (Red.comp_sound (rowsRed_sound pins V vs) (finRed_sound pins V vs hvs))))

theorem skipZerocheck_N (V : Nat) (vs : List Nat) :
    (skipZerocheck pins V vs).N = (V - min pins.count V) + 1 + 1 + V := by
  show (V - min pins.count V) + (1 + (1 + (V + 0))) = _
  omega

theorem skipZerocheck_degSum (V : Nat) (vs : List Nat) :
    degSum (skipZerocheck pins V vs).deg 0 (skipZerocheck pins V vs).N =
      (V - min pins.count V) + (vs.length - 1) + 255 + 3 * V := by
  unfold skipZerocheck
  rw [Red.comp_degSum, Red.comp_degSum, Red.comp_degSum, Red.comp_degSum]
  show degSum (fun _ => 1) 0 (V - min pins.count V) + (degSum (fun _ => vs.length - 1) 0 1 +
    (degSum (fun _ => 255) 0 1 + (degSum (fun _ => 3) 0 V + degSum (fun _ => 0) 0 0))) = _
  rw [degSum_const, degSum_const, degSum_const, degSum_const, degSum_const]
  omega

/-- **The skip zerocheck of several regions, counted.** Regions `m < M = vs.length` of
`2^(v_m)` rows (`t m`, three tables of 128 bits each), not all satisfying `A ∧ B = C` on every
bit of every row (`regOk vs t = false`), against any prover strategy `P`: among the `|S|^N`
challenge tuples drawn from a duplicate-free list `S` of field elements
(`N = (V - d) + 1 + 1 + V`, `d = min pins.count V`: the drawn coordinates of `τ`, `α`, `λ`, the row
rounds), the fraction on which the receiver accepts and is left with true claims (`finOut`:
`fa_m`, `fb_m`, `fc_m` the extensions of region `m`'s polynomials `A_m, B_m, C_m` at
`(λ, r[..v_m])`) is at most `((V - d) + (M - 1) + 255 + 3 V) / |S|`.

The receiver is `ArxCo::verify_in` through `skip::verify` and `final_weights`/`final_claim`;
one region (`vs = [V]`, as when the instance count is a power of two) is
`skipZerocheck_count_one`.

Hypotheses: `hvs` (every region has at most `V` row variables) is discharged by the regions
being listed largest first with `V = v_0` (the assertion of `skip::prove`, `ArxCo::region_vars`);
`hS` by the caller's challenge set (all of `E`, `2^bits` elements); `ht` is the case the count is
about. Not covered here: the caller's reductions of `fa_m`, `fb_m` and `fc_m` to the committed
table (the slot weights and the positions sum-check of `dsig_slab::arx`), the Fiat–Shamir
transcript and the hiding mode. The receiver's Lagrange weights `lagW` are the Rust
`lagrange_into` form `c Π_{k ≠ j} (z + s_k)` by `lagW_points` and `lagW_bits`; that the Rust
loops compute these definitions is by reading. -/
theorem skipZerocheck_count (V : Nat) (vs : List Nat) (hvs : ∀ m, m < vs.length → rv vs m ≤ V)
    (S : List E) (hS : S.Nodup) (P : Strat E) (t : Nat → Rows) (ht : regOk vs t = false) :
    ((tuples S ((V - min pins.count V) + 1 + 1 + V)).filter
        ((skipZerocheck pins V vs).accepts (finOut pins V vs) P t)).length * S.length ≤
      ((V - min pins.count V) + (vs.length - 1) + 255 + 3 * V) *
        S.length ^ ((V - min pins.count V) + 1 + 1 + V) := by
  have h := Red.count (skipZerocheck_sound pins V vs hvs) S hS P t ht
  rwa [skipZerocheck_degSum, skipZerocheck_N] at h

/-- One region of `2^V` rows: the count is `((V - d) + 255 + 3 V) / |S|`. -/
theorem skipZerocheck_count_one (V : Nat) (S : List E) (hS : S.Nodup) (P : Strat E) (t : Rows)
    (ht : relOk V t = false) :
    ((tuples S ((V - min pins.count V) + 1 + 1 + V)).filter
        ((skipZerocheck pins V [V]).accepts (finOut pins V [V]) P fun _ => t)).length * S.length ≤
      ((V - min pins.count V) + 255 + 3 * V) * S.length ^ ((V - min pins.count V) + 1 + 1 + V) := by
  have h := skipZerocheck_count pins V [V] (fun m hm => by
      simp only [List.length_singleton] at hm
      simp [rv, show m = 0 by omega]) S hS P (fun _ => t)
    (by simpa [regOk, rv] using ht)
  simpa using h

#assert_std_axioms sound_mono nodes_distinct dotW_node dotW_poly prodTo_xor cstF_add cstF_inj skipPoint_inj skipPt_bin320 skipPoint_sub
  lagW_eq_rust lagW_bits lagW_points PabPoly_length PabPoly_eval relOk_of_pinTabs sum_split
  mle_pinTabs onePlusProd_eq eqTab_low sum_eqTab_low relOk_of_pad Pab_pad Pc_pad PabRPoly_length
  PabRPoly_eval QR_eq small_region vpowRed_sound pinRed_sound alpha_sum alphaRed_sound
  cubeSum_rowTerms qAt_eq QRPoly_length QRPoly_eval skip_flip skipRed_sound chi_valid per_valid
  rowsRed_sound mle_chi mle_per finRed_sound skipZerocheck_sound skipZerocheck_degSum
  skipZerocheck_count skipZerocheck_count_one

end Dsig.Compiler.ArxSkipSound
