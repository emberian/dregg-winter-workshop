import Dsig.Crypto.Gf162Field
import Dsig.Crypto.OuterLabSound
import Dsig.Tactics

/-!
# `Dsig.Crypto.LaBinius71Reduction` — Security Reduction for the 2-Tier `SpineLaBinius71` (`SLB1`) Opening

Machine-checked reduction for the hybrid `R_243 = Z[X]/(X^162 + X^81 + 1)` (Tier-0) → `Ring71`
`OuterLab` (Tier-1) spine compressor of `crates/dsig-compress/src/labinius71.rs`.

1. **Mod-2 extraction without `ZeroCheck::Bool` (§1–§2).**
   `R243 := K m243Z` is `Z[X]/Φ_243` and `Gf162 := K m243` is `GF(2)[X]/Φ̄_243`, a field
   (`Gf162Field.irreducible_m243`, with `ord_243(2) = 162 = φ(243)` in `Gf162Field.ord243_two`).
   `pi2 : R243 → Gf162` (coefficientwise reduction mod 2) is a ring homomorphism
   (`pi2_add`, `pi2_mul`, `pi2_neg`, `pi2_sub`, `pi2_zero`, `pi2_one`), proved by naturality of
   polynomial product and remainder (`map_modg`, `map_pmul`). Hence for ANY integer witness `zs`
   and any `{0,1}` lift `betaHat` of `beta`, `pi2 (Σ_j betaHat_j z_j) = Σ_j beta_j (pi2 z_j)`
   (`labinius71_parity_fold`), and the blinding `+ 2m` vanishes (`pi2_blinded_parity`). No
   booleanity hypothesis on `zs` appears anywhere.
2. **No-wrap lifts (§3).** `centered_lift_unique`: two integers in the centred window
   `[-(p-1)/2, (p-1)/2]` that agree modulo `p` are equal. Instantiated at `p61`
   (`crt_no_wrap_p61`, `blinded_parity_no_wrap_p61`): the CRT combination is an exact integer
   equation, and the parity of the published `P'` is the parity of `<z, betaHat>`.
   Falsifier `wrap_flips_parity_p61`: one step past the window, reduction mod the odd `p61`
   flips the parity.
3. **Parity binding with 64-trial `row_fold_nonce` grinding (§4).**
   `C243` (weight-46 supports, `|C243| = C(162, 46)`, `C243_length`, `C243_nodup`) is the mod-2
   image of the `R_243` challenge set. `rowFold_parity_sz`: for a false row-evaluation vector
   `ΔY ≠ 0`, at most `|C243|^(m-1)` challenge tuples satisfy `Σ_i chal(c_i) ΔY_i = 0`.
   `grind_union_bound`: `T` independent random-oracle draws multiply the bad count by at most `T`.
   `rowFold_grind64_sound`: with `T = 64` the accepting fraction is `< 2^-129`, because
   `64 · 2^129 < C(162, 46)` (`grind64_lt_C243`, kernel-checked via `pascal_eq_binom`).
4. **2-transcript Tier-0 extractor (§5).** `extractLaBinius71Sis` maps two accepting
   transcripts that differ only in row challenge `i` to a relaxed opening
   `A (z - z') = (c_i - c'_i) t_i` (`extractLaBinius71Sis_relaxed_opening`); if it is
   inconsistent with an opening of `t_i`, the difference is a nonzero Module-SIS solution
   (`inconsistent_opening_gives_sis`) with norm `≤ 2 b_ext + D b_W` (`sis_solution_norm_bound`),
   nonzero modulo `q` whenever that bound is below `q/2` (`sis_solution_nonzero_mod_q`).
5. **Committed-root opening game (§6).** `committedRoot_opening_sound`: with the
   `proof.root = expected_root` check, a false evaluation acceptance yields a Tier-1 binding
   break, a Tier-0 Module-SIS break, or a challenge bad event. Negative separation
   `missing_root_check_allows_rogue_witness`: dropping that check accepts a rogue table
   `T' ≠ T` for `expected_root = root(T)` on every challenge, with a perfectly binding
   commitment (no break of any kind exists).
6. **`L4`: `fold_nonce < 64` grinding in `OuterLab` (§7).** `outerLab_fold_grind64_sound`:
   the 64-trial degree-2 fold soundness over `C_{28,9}` is `< 2^-123`;
   `outerLab_grind64_not_below_2_124` shows the single-draw `2^-129` figure does not survive
   grinding (`|C_{28,9}| < 2^131`).
-/

namespace Dsig.Crypto.LaBinius71Reduction

set_option autoImplicit false
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false

open Dsig.Piop CommRingOps LawfulCommRing Dsig.BinField
open Dsig.Crypto.Gf162Field
open Dsig.Crypto.OuterLabSound (tupleList tupleList_length tupleList_mem_length AffPoly affOfList
  affOfList_eval affPoly_sz_bound)
open Dsig.Crypto.OuterWrap (rdot)

/-! ## §1. Naturality of the polynomial quotient along a coefficient ring map -/

section Naturality

variable {F G : Type} [CommRingOps F] [CommRingOps G] (f : F → G)
variable (hadd : ∀ a b, f (add a b) = add (f a) (f b))
variable (hmul : ∀ a b, f (mul a b) = mul (f a) (f b))
variable (hneg : ∀ a, f (neg a) = neg (f a))
variable (hzero : f zero = zero)

include hadd in
theorem map_padd : ∀ p q : List F, (padd p q).map f = padd (p.map f) (q.map f)
  | [], q => by simp [padd]
  | a :: p, [] => by simp [padd]
  | a :: p, b :: q => by simp [padd, hadd, map_padd p q]

include hmul in
theorem map_psmul (c : F) : ∀ p : List F, (psmul c p).map f = psmul (f c) (p.map f)
  | [] => rfl
  | a :: p => by simp [psmul, hmul, map_psmul c p]

include hneg in
theorem map_pneg : ∀ p : List F, (pneg p).map f = pneg (p.map f)
  | [] => rfl
  | a :: p => by simp [pneg, hneg, map_pneg p]

include hadd hmul hzero in
theorem map_pmul : ∀ p q : List F, (pmul p q).map f = pmul (p.map f) (q.map f)
  | [], _ => rfl
  | a :: p, q => by
    simp only [pmul, List.map_cons]
    rw [map_padd f hadd, map_psmul f hmul, List.map_cons, hzero, map_pmul p q]

theorem map_dropLast (l : List F) : l.dropLast.map f = (l.map f).dropLast := List.map_dropLast

include hzero in
theorem map_getLastD (l : List F) : f (l.getLastD zero) = (l.map f).getLastD zero := by
  rw [← hzero, List.getLastD_map]

include hadd hmul hneg hzero in
theorem map_mulXmod (g v : List F) : (mulXmod g v).map f = mulXmod (g.map f) (v.map f) := by
  unfold mulXmod
  rw [map_padd f hadd, map_dropLast, List.map_cons, hzero, map_psmul f hmul, hneg,
    map_getLastD f hzero]

include hadd in
theorem map_addHead (c : F) : ∀ v : List F, (addHead c v).map f = addHead (f c) (v.map f)
  | [] => rfl
  | a :: v => by simp [addHead, hadd]

include hadd hmul hneg hzero in
theorem map_modg (g : List F) : ∀ p : List F, (modg g p).map f = modg (g.map f) (p.map f)
  | [] => by simp [modg, hzero]
  | c :: p => by
    simp only [modg, List.map_cons]
    rw [map_addHead f hadd, map_mulXmod f hadd hmul hneg hzero, map_modg g p]

end Naturality

/-! ## §1b. `R_243 = Z[X]/Φ_243` and the reduction `pi2 : R_243 → GF(2^162)` -/

/-- Low coefficients of `X^162 + X^81 + 1` over `Z`. -/
def low243Z : List Int := (List.range 162).map fun i => if i = 0 ∨ i = 81 then (1 : Int) else 0

/-- The modulus `Φ_243 = X^162 + X^81 + 1` over `Z`. -/
def m243Z : Modulus Int := ⟨low243Z, by decide⟩

/-- `R_243 = Z[X] / (X^162 + X^81 + 1)`, the `LaBinius71` Tier-0 ring over `Z`. -/
abbrev R243 : Type := K m243Z

/-- Parity of an integer, as an element of `GF(2)`. -/
def mod2 (n : Int) : GF2 := GF2.ofBool (n % 2 == 1)

theorem mod2_add (a b : Int) : mod2 (add a b) = add (mod2 a) (mod2 b) := by
  show GF2.ofBool ((a + b) % 2 == 1) = GF2.ofBool (Bool.xor (a % 2 == 1) (b % 2 == 1))
  apply congrArg GF2.ofBool
  rcases Int.emod_two_eq a with ha | ha <;>
  rcases Int.emod_two_eq b with hb | hb <;>
  · have : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2
    rw [this, ha, hb]; decide

theorem mod2_mul (a b : Int) : mod2 (mul a b) = mul (mod2 a) (mod2 b) := by
  show GF2.ofBool ((a * b) % 2 == 1) = GF2.ofBool ((a % 2 == 1) && (b % 2 == 1))
  apply congrArg GF2.ofBool
  rw [Int.mul_emod a b 2]
  rcases Int.emod_two_eq a with ha | ha <;>
  rcases Int.emod_two_eq b with hb | hb <;>
  · rw [ha, hb]; decide

theorem mod2_neg (a : Int) : mod2 (neg a) = neg (mod2 a) := by
  show GF2.ofBool ((-a) % 2 == 1) = GF2.ofBool (a % 2 == 1)
  apply congrArg GF2.ofBool
  rcases Int.emod_two_eq a with ha | ha
  · have : (-a) % 2 = 0 := by omega
    rw [this, ha]
  · have : (-a) % 2 = 1 := by omega
    rw [this, ha]

theorem mod2_zero : mod2 (zero : Int) = zero := rfl
theorem mod2_one : mod2 (one : Int) = one := rfl

theorem mod2_sub (a b : Int) : mod2 (sub a b) = sub (mod2 a) (mod2 b) := by
  show mod2 (a - b) = add (mod2 a) (neg (mod2 b))
  rw [← mod2_neg, ← mod2_add]; show mod2 (a - b) = mod2 (a + -b); rw [Int.sub_eq_add_neg]

theorem low243Z_mod2 : low243Z.map mod2 = W.low243 := by decide +kernel

/-- Coefficientwise reduction mod 2, `R_243 → GF(2^162)`. -/
def pi2 (a : R243) : Gf162 := ⟨a.1.map mod2, by rw [List.length_map, a.2]; rfl⟩

theorem pi2_val (a : R243) : (pi2 a).1 = a.1.map mod2 := rfl

theorem pi2_add (a b : R243) : pi2 (add a b) = add (pi2 a) (pi2 b) :=
  K.ext (map_padd mod2 mod2_add a.1 b.1)

theorem pi2_neg (a : R243) : pi2 (neg a) = neg (pi2 a) :=
  K.ext (map_pneg mod2 mod2_neg a.1)

theorem pi2_sub (a b : R243) : pi2 (sub a b) = sub (pi2 a) (pi2 b) :=
  K.ext (by
    show (padd a.1 (pneg b.1)).map mod2 = padd (a.1.map mod2) (pneg (b.1.map mod2))
    rw [map_padd mod2 mod2_add, map_pneg mod2 mod2_neg])

theorem pi2_mul (a b : R243) : pi2 (mul a b) = mul (pi2 a) (pi2 b) :=
  K.ext (by
    show (modg low243Z (pmul a.1 b.1)).map mod2 = modg W.low243 (pmul (a.1.map mod2) (b.1.map mod2))
    rw [map_modg mod2 mod2_add mod2_mul mod2_neg mod2_zero, low243Z_mod2,
      map_pmul mod2 mod2_add mod2_mul mod2_zero])

theorem pi2_zero : pi2 (zero : R243) = zero :=
  K.ext (by
    show (List.replicate 162 (0 : Int)).map mod2 = List.replicate 162 (zero : GF2)
    rw [List.map_replicate]; rfl)

theorem pi2_one : pi2 (one : R243) = one :=
  K.ext (by
    show (modg low243Z [(1 : Int)]).map mod2 = modg W.low243 [(one : GF2)]
    rw [map_modg mod2 mod2_add mod2_mul mod2_neg mod2_zero, low243Z_mod2]; rfl)

/-- **`pi2` is a ring homomorphism `Z[X]/Φ_243 → GF(2)[X]/Φ̄_243 = GF(2^162)`.** -/
theorem pi2_ring_hom :
    (∀ a b : R243, pi2 (add a b) = add (pi2 a) (pi2 b)) ∧
    (∀ a b : R243, pi2 (mul a b) = mul (pi2 a) (pi2 b)) ∧
    (∀ a b : R243, pi2 (sub a b) = sub (pi2 a) (pi2 b)) ∧
    (∀ a : R243, pi2 (neg a) = neg (pi2 a)) ∧
    pi2 (zero : R243) = zero ∧ pi2 (one : R243) = one :=
  ⟨pi2_add, pi2_mul, pi2_sub, pi2_neg, pi2_zero, pi2_one⟩

/-! ## §2. Parity folding with zero booleanity check -/

/-- `Σ_j x_j y_j` over a ring. -/
def dotR {R : Type} [CommRingOps R] : List R → List R → R
  | [], _ => zero
  | _ :: _, [] => zero
  | x :: xs, y :: ys => add (mul x y) (dotR xs ys)

theorem pi2_dotR : ∀ (xs ys : List R243), pi2 (dotR xs ys) = dotR (xs.map pi2) (ys.map pi2)
  | [], _ => pi2_zero
  | _ :: _, [] => pi2_zero
  | x :: xs, y :: ys => by
    simp only [dotR, List.map_cons]
    rw [pi2_add, pi2_mul, pi2_dotR xs ys]

/-- The `{0, 1}` integer lift `betaHat` of a `GF(2^162)` element. -/
def lift01 (a : Gf162) : R243 :=
  ⟨a.1.map (fun b => cond (GF2.toBool b) (1 : Int) 0), by rw [List.length_map, a.2]; rfl⟩

theorem pi2_lift01 (a : Gf162) : pi2 (lift01 a) = a := by
  apply K.ext
  show (a.1.map fun b => cond (GF2.toBool b) (1 : Int) 0).map mod2 = a.1
  rw [List.map_map]
  conv => rhs; rw [← List.map_id a.1]
  apply List.map_congr_left
  intro b _
  cases b <;> rfl

/-- **Parity folding (`labinius71_parity_fold`).** For ANY integer Tier-0 witness columns `zs`
(no booleanity hypothesis) and any `{0,1}` lift `betaHat` of the column weights `beta`,
`pi2 (Σ_j betaHat_j z_j) = Σ_j beta_j · pi2 z_j` in `GF(2^162)`: the canonical bit table
`b := zs mod 2` satisfies the linear claim the parity check tests. -/
theorem labinius71_parity_fold (beta : List Gf162) (zs : List R243) :
    pi2 (dotR (beta.map lift01) zs) = dotR beta (zs.map pi2) := by
  rw [pi2_dotR, List.map_map]
  have : (pi2 ∘ lift01) = id := funext pi2_lift01
  rw [this, List.map_id]

/-- **Blinding is parity-neutral.** `pi2 (P + 2 m) = pi2 P` for every integer mask `m`. -/
theorem pi2_blinded_parity (P m : R243) : pi2 (add P (mul (add one one) m)) = pi2 P := by
  rw [pi2_add, pi2_mul, pi2_add, pi2_one]
  have h2 : (add (one : Gf162) one) = zero := by decide +kernel
  rw [h2, LawfulCommRing.zero_mul, LawfulCommRing.add_zero]

/-- Row folding over `Z` commutes with reduction mod 2: `pi2 (Σ_i c_i W_i) = Σ_i pi2 c_i · pi2 W_i`. -/
theorem labinius71_row_fold_mod2 (cs ws : List R243) :
    pi2 (dotR cs ws) = dotR (cs.map pi2) (ws.map pi2) := pi2_dotR cs ws

/-- A ternary challenge coefficient `c ∈ {-1, 0, 1}` reduces to its support bit. -/
theorem mod2_ternary (c : Int) (hc : c = -1 ∨ c = 0 ∨ c = 1) : mod2 c = GF2.ofBool (c != 0) := by
  rcases hc with rfl | rfl | rfl <;> rfl

/-! ## §3. No-wrap lifts modulo an odd prime -/

/-- **Centred-lift uniqueness.** Integers in `[-(p-1)/2, (p-1)/2]` congruent modulo `p` are equal. -/
theorem centered_lift_unique (p x y : Int) (hp : 0 < p)
    (hx : 2 * x ≤ p - 1 ∧ -(p - 1) ≤ 2 * x) (hy : 2 * y ≤ p - 1 ∧ -(p - 1) ≤ 2 * y)
    (hmod : x % p = y % p) : x = y := by
  have hdvd : p ∣ x - y := Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, Int.sub_self, Int.zero_emod])
  obtain ⟨k, hk⟩ := hdvd
  rcases Int.lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have : p * k ≤ p * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · subst hk0; omega
  · have : p * 1 ≤ p * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- `p61 = 2^61 - 2^54 + 1`, odd. -/
theorem p61_odd : (Dsig.Piop.p61 : Int) % 2 = 1 := by decide +kernel

/-- **CRT no-wrap (`crt_wrap ≤ (p61 - 1)/2`).** If the integer value `E` of the CRT combination
`F^{(r)} z - Σ_i c_i t_i^{(r)} - p_r h^{(r)}` is bounded by `crtWrap ≤ (p61 - 1)/2` and vanishes
modulo `p61` (what `OuterLab` proves), it vanishes over `Z`. -/
theorem crt_no_wrap_p61 (E crtWrap : Int) (hE : -crtWrap ≤ E ∧ E ≤ crtWrap)
    (hwrap : 2 * crtWrap ≤ (Dsig.Piop.p61 : Int) - 1) (hmod : E % (Dsig.Piop.p61 : Int) = 0) :
    E = 0 := by
  have hp : (0 : Int) < Dsig.Piop.p61 := by decide
  exact centered_lift_unique (Dsig.Piop.p61 : Int) E 0 hp ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (by rw [hmod]; rfl)

/-- **Blinded-parity no-wrap (`|P + 2 mask_raw| ≤ par_wrap ≤ (p61 - 1)/2`).** If the integer
`P + 2m` is in the centred window, the published centred `P'` agrees with it modulo `p61`, and
`P'` is in range, then `P' = P + 2m` and `P' ≡ P (mod 2)`. -/
theorem blinded_parity_no_wrap_p61 (P m P' parWrap : Int)
    (hval : -parWrap ≤ P + 2 * m ∧ P + 2 * m ≤ parWrap)
    (hwrap : 2 * parWrap ≤ (Dsig.Piop.p61 : Int) - 1)
    (hP' : 2 * P' ≤ (Dsig.Piop.p61 : Int) - 1 ∧ -((Dsig.Piop.p61 : Int) - 1) ≤ 2 * P')
    (hmod : P' % (Dsig.Piop.p61 : Int) = (P + 2 * m) % (Dsig.Piop.p61 : Int)) :
    P' = P + 2 * m ∧ P' % 2 = P % 2 := by
  have hp : (0 : Int) < Dsig.Piop.p61 := by decide
  have h := centered_lift_unique (Dsig.Piop.p61 : Int) P' (P + 2 * m) hp hP' ⟨by omega, by omega⟩ hmod
  exact ⟨h, by omega⟩

/-- **Falsifier (`wrap_flips_parity_p61`).** One step outside the centred window the parity
check is wrong: `v = (p61 + 1)/2` and its centred representative `v - p61` agree modulo `p61`
but have opposite parity (`p61` is odd), so without `par_wrap < (p61 - 1)/2` the parity of the
opened `P'` says nothing about `<z, betaHat>`. -/
theorem wrap_flips_parity_p61 :
    let p : Int := Dsig.Piop.p61
    let v : Int := (p + 1) / 2
    v % p = (v - p) % p ∧ 2 * (v - p) ≤ p - 1 ∧ -(p - 1) ≤ 2 * (v - p) ∧
      p - 1 < 2 * v ∧ v % 2 ≠ (v - p) % 2 := by
  decide +kernel

/-! ## §4. Parity binding over `GF(2^162)` and 64-trial `row_fold_nonce` grinding -/

/-- Binomial coefficients by Pascal's rule. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, w + 1 => binom n w + binom n (w + 1)

/-- Row `n` of Pascal's triangle, for kernel evaluation. -/
def pascal : Nat → List Nat
  | 0 => [1]
  | n + 1 => List.zipWith (· + ·) (pascal n ++ [0]) (0 :: pascal n)

theorem pascal_length : ∀ n, (pascal n).length = n + 1
  | 0 => rfl
  | n + 1 => by simp [pascal, List.length_zipWith, pascal_length n]

theorem binom_gt : ∀ n w, n < w → binom n w = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, w + 1, h => by
    rw [binom, binom_gt n w (by omega), binom_gt n (w + 1) (by omega)]

theorem zipWith_add_getD : ∀ (l1 l2 : List Nat), l1.length = l2.length → ∀ w,
    (List.zipWith (· + ·) l1 l2).getD w 0 = l1.getD w 0 + l2.getD w 0
  | [], [], _, w => by simp
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l1, b :: l2, h, 0 => by simp
  | a :: l1, b :: l2, h, w + 1 => by
    simp only [List.zipWith_cons_cons, List.getD_cons_succ]
    exact zipWith_add_getD l1 l2 (by simpa using h) w

theorem getD_append_zero : ∀ (l : List Nat) (w : Nat), (l ++ [0]).getD w 0 = l.getD w 0
  | [], 0 => rfl
  | [], w + 1 => by simp
  | a :: l, 0 => rfl
  | a :: l, w + 1 => by
    simp only [List.cons_append, List.getD_cons_succ]; exact getD_append_zero l w

theorem pascal_getD : ∀ n w, (pascal n).getD w 0 = binom n w
  | 0, 0 => rfl
  | 0, w + 1 => by simp [pascal, binom]
  | n + 1, w => by
    rw [pascal, zipWith_add_getD _ _ (by simp [pascal_length]), getD_append_zero, pascal_getD n w]
    cases w with
    | zero => simp [binom]
    | succ w' => rw [List.getD_cons_succ, pascal_getD n w', binom, Nat.add_comm]

theorem pascal_eq_binom (n w : Nat) : binom n w = (pascal n).getD w 0 := (pascal_getD n w).symm

/-- **`64 · 2^129 < C(162, 46) < 2^136`** (`log2 C(162,46) = 135.597`): 64-trial grinding leaves
`< 2^-129` for the parity-binding step. -/
theorem grind64_lt_C243 : 64 * 2 ^ 129 < binom 162 46 ∧ binom 162 46 < 2 ^ 136 := by
  rw [pascal_eq_binom]; decide +kernel

/-! ### The challenge set `C243` (mod-2 images of weight-46 challenges) -/

/-- All `0/1` vectors of length `n` with exactly `w` ones. -/
def suppVecs : Nat → Nat → List (List GF2)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (suppVecs n 0).map (GF2.ofBool false :: ·)
  | n + 1, w + 1 => (suppVecs n (w + 1)).map (GF2.ofBool false :: ·) ++
      (suppVecs n w).map (GF2.ofBool true :: ·)

theorem suppVecs_length : ∀ n w, (suppVecs n w).length = binom n w
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, 0 => by simp [suppVecs, suppVecs_length n 0, binom]
  | n + 1, w + 1 => by
    simp [suppVecs, suppVecs_length n (w + 1), suppVecs_length n w, binom, Nat.add_comm]

theorem suppVecs_mem_length : ∀ n w v, v ∈ suppVecs n w → v.length = n
  | 0, 0, v, h => by simp [suppVecs] at h; subst h; rfl
  | 0, _ + 1, v, h => by simp [suppVecs] at h
  | n + 1, 0, v, h => by
    simp only [suppVecs, List.mem_map] at h
    obtain ⟨u, hu, rfl⟩ := h
    simp [suppVecs_mem_length n 0 u hu]
  | n + 1, w + 1, v, h => by
    simp only [suppVecs, List.mem_append, List.mem_map] at h
    rcases h with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · simp [suppVecs_mem_length n (w + 1) u hu]
    · simp [suppVecs_mem_length n w u hu]

theorem suppVecs_nodup : ∀ n w, (suppVecs n w).Nodup
  | 0, 0 => by simp [suppVecs]
  | 0, _ + 1 => by simp [suppVecs]
  | n + 1, 0 => by
    simp only [suppVecs]
    exact List.Pairwise.map _ (fun a b hab h => hab (List.cons.inj h).2) (suppVecs_nodup n 0)
  | n + 1, w + 1 => by
    simp only [suppVecs]
    rw [List.nodup_append]
    refine ⟨List.Pairwise.map _ (fun a b hab h => hab (List.cons.inj h).2) (suppVecs_nodup n (w + 1)),
      List.Pairwise.map _ (fun a b hab h => hab (List.cons.inj h).2) (suppVecs_nodup n w), ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_map] at hx hy
    obtain ⟨u, _, rfl⟩ := hx
    obtain ⟨u', _, rfl⟩ := hy
    exact absurd (List.cons.inj hxy).1 (by decide)

/-- Pad/truncate a coefficient list to an element of `GF(2^162)`. -/
def toGf162 (v : List GF2) : Gf162 :=
  ⟨(v ++ List.replicate 162 zero).take 162, by simp [m243, W.low243, W.length_toVec]⟩

theorem toGf162_inj (u v : List GF2) (hu : u.length = 162) (hv : v.length = 162)
    (h : toGf162 u = toGf162 v) : u = v := by
  have := congrArg Subtype.val h
  simp only [toGf162] at this
  rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at this
  exact this

/-- `C243`: the `GF(2^162)` images `chal_to_gf162(c)` of the weight-46 `R_243` challenges
(the support indicator, since `c_k ∈ {-1, 0, 1}` reduces to `c_k ≠ 0`, `mod2_ternary`). -/
def C243 : List Gf162 := (suppVecs 162 46).map toGf162

theorem C243_length : C243.length = binom 162 46 := by
  rw [C243, List.length_map, suppVecs_length]

theorem C243_nodup : C243.Nodup := by
  unfold C243
  exact nodup_map_of_inj_on toGf162 _ (suppVecs_nodup 162 46) fun u hu v hv h =>
    toGf162_inj u v (suppVecs_mem_length _ _ _ hu) (suppVecs_mem_length _ _ _ hv) h

/-! ### Linear Schwartz–Zippel for the row-fold parity check -/

section SZ

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

theorem affOfList_nonZero_of_mem {k : Nat} (c0 : F) :
    ∀ (lin : List F), lin.length = k → (∃ a ∈ lin, a ≠ zero) →
      (affOfList lin k c0).NonZero := by
  induction k with
  | zero =>
    intro lin hl ⟨a, ha, _⟩
    have : lin = [] := List.eq_nil_of_length_eq_zero hl
    subst this; cases ha
  | succ k ih =>
    intro lin hl ⟨a, ha, hne⟩
    cases lin with
    | nil => cases ha
    | cons b bs =>
      simp only [affOfList, AffPoly.NonZero]
      rcases List.mem_cons.mp ha with rfl | hmem
      · left; exact hne
      · right; exact ih bs (Nat.succ.inj hl) ⟨a, hmem, hne⟩

/-- **Row-fold parity binding (single draw).** If the prover's row evaluations differ from the
true ones by `ΔY ≠ 0`, at most `|S|^(m-1)` row-challenge tuples `c ∈ S^m` satisfy
`Σ_i ΔY_i · c_i = 0` (`S` any set of distinct field elements, e.g. `C243`). -/
theorem rowFold_parity_sz (S : List F) (hS : S.Nodup) (dY : List F) (m : Nat) (hm : dY.length = m)
    (hne : ∃ a ∈ dY, a ≠ zero) :
    ((tupleList S m).filter fun cs => decide (rdot dY cs = zero)).length * S.length ≤
      S.length ^ m := by
  have h := affPoly_sz_bound S hS (affOfList dY m zero) (affOfList_nonZero_of_mem zero dY hm hne)
  have hcongr : ((tupleList S m).filter fun cs => decide (rdot dY cs = zero)) =
      (tupleList S m).filter fun xs => decide ((affOfList dY m zero).eval xs = zero) := by
    apply List.filter_congr
    intro cs hcs
    rw [affOfList_eval zero dY m cs hm (tupleList_mem_length S m cs hcs), add_zero]
  rw [hcongr]; exact h

end SZ

/-! ### Random-oracle grinding: union bound over `T` independent draws -/

theorem length_filter_flatMap_cons {A : Type} (C : List A) (L : List (List A))
    (p : List A → Bool) :
    ((C.flatMap fun a => L.map (a :: ·)).filter p).length =
      (C.map fun a => (L.filter fun l => p (a :: l)).length).sum := by
  induction C with
  | nil => rfl
  | cons a C ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.map_cons,
      List.sum_cons, List.filter_map, List.length_map]
    rfl

theorem sum_le_of_split {A : Type} (C : List A) (f : A → Nat) (bad : A → Bool) (hi lo : Nat)
    (hf : ∀ a ∈ C, f a ≤ if bad a then hi else lo) :
    (C.map f).sum ≤ (C.filter bad).length * hi + C.length * lo := by
  induction C with
  | nil => simp
  | cons a C ih =>
    have ih' := ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
    have ha := hf a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
    cases hb : bad a
    · rw [hb] at ha; simp only [Bool.false_eq_true, ↓reduceIte] at ha ⊢
      rw [Nat.succ_mul]; omega
    · rw [hb] at ha; simp only [↓reduceIte, List.length_cons] at ha ⊢
      rw [Nat.succ_mul, Nat.succ_mul]; omega

/-- **Grinding union bound (`grind_union_bound`).** If one random-oracle draw from `C` is bad
for at most a `num/den` fraction (`|bad| · den ≤ num · |C|`), then among `T` independent draws
(the `T` nonce-indexed oracle outputs a grinding prover can try), the tuples containing at least
one bad draw are at most a `T · num / den` fraction. -/
theorem grind_union_bound {A : Type} (C : List A) (bad : A → Bool) (num den : Nat)
    (hbad : (C.filter bad).length * den ≤ num * C.length) :
    ∀ T, ((tupleList C T).filter fun ds => ds.any bad).length * den ≤ T * num * C.length ^ T
  | 0 => by simp [tupleList]
  | T + 1 => by
    have ih := grind_union_bound C bad num den hbad T
    show ((C.flatMap fun a => (tupleList C T).map (a :: ·)).filter fun ds => ds.any bad).length * den
      ≤ (T + 1) * num * C.length ^ (T + 1)
    rw [length_filter_flatMap_cons]
    have hsplit := sum_le_of_split C
      (fun a => ((tupleList C T).filter fun l => (a :: l).any bad).length) bad
      (C.length ^ T) ((tupleList C T).filter fun ds => ds.any bad).length
      (fun a _ => by
        cases hb : bad a
        · simp only [List.any_cons, hb, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          exact Nat.le_refl _
        · simp only [List.any_cons, hb, Bool.true_or, ↓reduceIte]
          exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (tupleList_length C T)))
    have h1 := Nat.mul_le_mul_right den hsplit
    rw [Nat.add_mul] at h1
    have h2 : (C.filter bad).length * C.length ^ T * den ≤ num * C.length * C.length ^ T := by
      rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right _ hbad
    have h3 : C.length * ((tupleList C T).filter fun ds => ds.any bad).length * den ≤
        C.length * (T * num * C.length ^ T) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ ih
    have e : num * C.length * C.length ^ T + C.length * (T * num * C.length ^ T) =
        (T + 1) * num * C.length ^ (T + 1) := by
      rw [Nat.pow_succ, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have : C.length * (T * num * C.length ^ T) = T * num * (C.length ^ T * C.length) := by
        rw [Nat.mul_comm (C.length ^ T) C.length, ← Nat.mul_assoc, Nat.mul_comm C.length]
        rw [Nat.mul_assoc]
      rw [this, Nat.add_comm, Nat.mul_assoc num, Nat.mul_comm C.length (C.length ^ T)]
    omega

/-- **64-trial `row_fold_nonce` parity binding (`rowFold_grind64_sound`).** For a false row
evaluation vector `ΔY ≠ 0` (`m` rows), over the `64` oracle draws `c^{(0)}, …, c^{(63)} ∈ C243^m`
that a prover grinding `row_fold_nonce < 64` can choose among, the fraction of draw tuples in
which SOME nonce passes `Σ_i chal(c_i) ΔY_i = 0` is `< 2^-129`. -/
theorem rowFold_grind64_sound (dY : List Gf162) (m : Nat) (hm : dY.length = m)
    (hne : ∃ a ∈ dY, a ≠ zero) :
    let coins := tupleList C243 m
    let bad : List Gf162 → Bool := fun cs => decide (rdot dY cs = zero)
    ((tupleList coins 64).filter fun ds => ds.any bad).length * 2 ^ 129 <
      (tupleList coins 64).length := by
  intro coins bad
  have hsz := rowFold_parity_sz C243 C243_nodup dY m hm hne
  have hcoins : coins.length = C243.length ^ m := tupleList_length C243 m
  have hbad : (coins.filter bad).length * C243.length ≤ 1 * coins.length := by
    rw [hcoins, Nat.one_mul]; exact hsz
  have hg := grind_union_bound coins bad 1 C243.length hbad 64
  rw [tupleList_length]
  have hC : 64 * 2 ^ 129 < C243.length := by rw [C243_length]; exact grind64_lt_C243.1
  have hpos : 0 < coins.length ^ 64 := by
    rw [hcoins]; apply Nat.pow_pos; apply Nat.pow_pos; rw [C243_length]; decide +kernel
  refine Nat.lt_of_not_le fun hge => ?_
  have h3 : coins.length ^ 64 * C243.length ≤
      ((tupleList coins 64).filter fun ds => ds.any bad).length * 2 ^ 129 * C243.length :=
    Nat.mul_le_mul_right _ hge
  have h4 : ((tupleList coins 64).filter fun ds => ds.any bad).length * 2 ^ 129 * C243.length ≤
      64 * 1 * coins.length ^ 64 * 2 ^ 129 := by
    have := Nat.mul_le_mul_right (2 ^ 129) hg
    rwa [Nat.mul_right_comm (List.length _) C243.length (2 ^ 129)] at this
  have h5 : 64 * 1 * coins.length ^ 64 * 2 ^ 129 < coins.length ^ 64 * C243.length := by
    have e : 64 * 1 * coins.length ^ 64 * 2 ^ 129 = coins.length ^ 64 * (64 * 2 ^ 129) := by
      rw [Nat.mul_one, Nat.mul_comm 64 (coins.length ^ 64), Nat.mul_assoc]
    rw [e]; exact Nat.mul_lt_mul_of_pos_left hC hpos
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h3 h4) h5)

/-! ## §5. Two-transcript Tier-0 relaxed Module-SIS extractor -/

section Extractor

variable {R : Type} [LawfulCommRing R]

/-- `Σ_{j < n} u_j v_j`. -/
def dotN (n : Nat) (u v : Nat → R) : R :=
  (List.range n).foldr (fun j acc => add (mul (u j) (v j)) acc) zero

/-- Row `k` of `A z`. -/
def matVec (A : Nat → Nat → R) (n : Nat) (z : Nat → R) (k : Nat) : R := dotN n (A k) z

/-- Row `k` of the folded commitment `Σ_i c_i t_i`. -/
def foldCommit : List R → List (Nat → R) → Nat → R
  | c :: cs, t :: ts, k => add (mul c (t k)) (foldCommit cs ts k)
  | _, _, _ => zero

/-- Tier-0 acceptance of `(c, z)`: `A z = Σ_i c_i t_i` on all `kappa` rows. -/
def Tier0Accepts (A : Nat → Nat → R) (n kappa : Nat) (cs : List R) (ts : List (Nat → R))
    (z : Nat → R) : Prop :=
  ∀ k, k < kappa → matVec A n z k = foldCommit cs ts k

theorem dotN_sub (n : Nat) (u v w : Nat → R) :
    dotN n u (fun j => sub (v j) (w j)) = sub (dotN n u v) (dotN n u w) := by
  unfold dotN
  induction (List.range n) with
  | nil => simp only [List.foldr_nil]; field_alg
  | cons j js ih => simp only [List.foldr_cons]; rw [ih]; field_alg

theorem dotN_smul (n : Nat) (u w : Nat → R) (d : R) :
    dotN n u (fun j => mul d (w j)) = mul d (dotN n u w) := by
  unfold dotN
  induction (List.range n) with
  | nil => simp only [List.foldr_nil]; field_alg
  | cons j js ih => simp only [List.foldr_cons]; rw [ih]; field_alg

theorem dotN_zero_right (n : Nat) (u : Nat → R) : dotN n u (fun _ => zero) = zero := by
  unfold dotN
  induction (List.range n) with
  | nil => rfl
  | cons j js ih => simp only [List.foldr_cons]; rw [ih]; field_alg

theorem foldCommit_split (pre : List R) (tpre : List (Nat → R)) (c : R) (t : Nat → R)
    (post : List R) (tpost : List (Nat → R)) (hl : pre.length = tpre.length) (k : Nat) :
    foldCommit (pre ++ c :: post) (tpre ++ t :: tpost) k =
      add (foldCommit pre tpre k) (add (mul c (t k)) (foldCommit post tpost k)) := by
  induction pre generalizing tpre with
  | nil =>
    cases tpre with
    | nil => simp only [List.nil_append, foldCommit]; field_alg
    | cons _ _ => simp at hl
  | cons a pre ih =>
    cases tpre with
    | nil => simp at hl
    | cons b tpre =>
      simp only [List.cons_append, foldCommit]
      rw [ih tpre (by simpa using hl)]; field_alg

/-- **The extractor.** From two accepting transcripts `(z, c)`, `(z', c')` that differ only in
row challenge `i`, output the relaxed opening `(z - z', c_i - c'_i)`. -/
def extractLaBinius71Sis (z z' : Nat → R) (ci ci' : R) : (Nat → R) × R :=
  (fun j => sub (z j) (z' j), sub ci ci')

/-- **Relaxed opening (`extractLaBinius71Sis_relaxed_opening`).** Two accepting Tier-0 transcripts
on the same commitments `t` whose challenges differ only in row `i` yield
`A (z - z') = (c_i - c'_i) t_i`. -/
theorem extractLaBinius71Sis_relaxed_opening (A : Nat → Nat → R) (n kappa : Nat)
    (pre post : List R) (tpre tpost : List (Nat → R)) (ti : Nat → R) (ci ci' : R)
    (z z' : Nat → R) (hl : pre.length = tpre.length)
    (hacc : Tier0Accepts A n kappa (pre ++ ci :: post) (tpre ++ ti :: tpost) z)
    (hacc' : Tier0Accepts A n kappa (pre ++ ci' :: post) (tpre ++ ti :: tpost) z') :
    let e := extractLaBinius71Sis z z' ci ci'
    ∀ k, k < kappa → matVec A n e.1 k = mul e.2 (ti k) := by
  intro e k hk
  show dotN n (A k) (fun j => sub (z j) (z' j)) = mul (sub ci ci') (ti k)
  rw [dotN_sub]
  have h1 := hacc k hk
  have h2 := hacc' k hk
  unfold matVec at h1 h2
  rw [h1, h2, foldCommit_split pre tpre ci ti post tpost hl,
    foldCommit_split pre tpre ci' ti post tpost hl]
  field_alg

/-- **Inconsistent opening ⇒ Module-SIS (`inconsistent_opening_gives_sis`).** If the relaxed
opening `(w, d)` of `t_i` disagrees with an opening `A W = t_i` (`w_j ≠ d W_j` for some `j`),
then `x := w - d W` is a nonzero vector with `A x = 0`. -/
theorem inconsistent_opening_gives_sis (A : Nat → Nat → R) (n kappa : Nat) (ti W w : Nat → R) (d : R)
    (hrel : ∀ k, k < kappa → matVec A n w k = mul d (ti k))
    (hW : ∀ k, k < kappa → matVec A n W k = ti k)
    (hincons : ∃ j, j < n ∧ w j ≠ mul d (W j)) :
    let x : Nat → R := fun j => sub (w j) (mul d (W j))
    (∀ k, k < kappa → matVec A n x k = zero) ∧ ∃ j, j < n ∧ x j ≠ zero := by
  intro x
  refine ⟨fun k hk => ?_, ?_⟩
  · show dotN n (A k) (fun j => sub (w j) (mul d (W j))) = zero
    rw [dotN_sub, dotN_smul]
    have h1 := hrel k hk
    have h2 := hW k hk
    unfold matVec at h1 h2
    rw [h1, h2]; field_alg
  · obtain ⟨j, hj, hne⟩ := hincons
    exact ⟨j, hj, fun h0 => hne (by
      have : w j = add (sub (w j) (mul d (W j))) (mul d (W j)) := by field_alg
      rw [this]; show add (x j) _ = _; rw [h0]; field_alg)⟩

/-- **Norm bound (`sis_solution_norm_bound`).** For any norm with the triangle inequality and
`‖d · a‖ ≤ wt d · ‖a‖`: if both transcripts satisfy the Tier-1 `OuterLab` JL-extracted bound
`‖z_j‖, ‖z'_j‖ ≤ bExt`, then `‖(z - z')_j‖ ≤ 2 bExt`; with `wt (c_i - c'_i) ≤ D` and
`‖W_j‖ ≤ bW`, the Module-SIS solution has `‖x_j‖ ≤ 2 bExt + D bW`. -/
theorem sis_solution_norm_bound (nrm : R → Nat) (wt : R → Nat)
    (htri : ∀ a b, nrm (sub a b) ≤ nrm a + nrm b) (hmul : ∀ d a, nrm (mul d a) ≤ wt d * nrm a)
    (z z' W : Nat → R) (ci ci' : R) (bExt bW D : Nat) (j : Nat)
    (hz : nrm (z j) ≤ bExt) (hz' : nrm (z' j) ≤ bExt) (hW : nrm (W j) ≤ bW)
    (hD : wt (sub ci ci') ≤ D) :
    let e := extractLaBinius71Sis z z' ci ci'
    nrm (e.1 j) ≤ 2 * bExt ∧ nrm (sub (e.1 j) (mul e.2 (W j))) ≤ 2 * bExt + D * bW := by
  intro e
  have h1 : nrm (e.1 j) ≤ 2 * bExt := by
    show nrm (sub (z j) (z' j)) ≤ 2 * bExt
    have := htri (z j) (z' j); omega
  refine ⟨h1, ?_⟩
  have h2 := htri (e.1 j) (mul e.2 (W j))
  have h3 : nrm (mul e.2 (W j)) ≤ D * bW :=
    Nat.le_trans (hmul _ _) (Nat.mul_le_mul hD hW)
  omega

end Extractor

/-! ### The parity check binds the row evaluations -/

section ParityBinding

variable {R : Type} [LawfulCommRing R]

theorem dotN_succ (n : Nat) (u v : Nat → R) :
    dotN (n + 1) u v = add (dotN n u v) (mul (u n) (v n)) := by
  unfold dotN
  rw [List.range_succ, List.foldr_append]
  simp only [List.foldr_cons, List.foldr_nil]
  generalize hz : mul (u n) (v n) = z
  induction (List.range n) with
  | nil => simp only [List.foldr_nil]; field_alg
  | cons j js ih => simp only [List.foldr_cons]; rw [ih]; field_alg

/-- Interchange of a double sum. -/
theorem dotN_swap (n m : Nat) (b c : Nat → R) (W : Nat → Nat → R) :
    dotN n b (fun j => dotN m c (fun i => W i j)) = dotN m c (fun i => dotN n b (W i)) := by
  induction n with
  | zero =>
    show (zero : R) = dotN m c (fun _ => zero)
    rw [dotN_zero_right]
  | succ n ih =>
    rw [dotN_succ, ih]
    have : ∀ i, dotN (n + 1) b (W i) = add (dotN n b (W i)) (mul (b n) (W i n)) :=
      fun i => dotN_succ n b (W i)
    simp only [this]
    clear this ih
    induction m with
    | zero => show add (zero : R) (mul (b n) zero) = zero; field_alg
    | succ m ihm =>
      rw [dotN_succ, dotN_succ, dotN_succ, ← ihm]; field_alg

end ParityBinding

theorem pi2_dotN (n : Nat) (u v : Nat → R243) :
    pi2 (dotN n u v) = dotN n (fun j => pi2 (u j)) (fun j => pi2 (v j)) := by
  unfold dotN
  induction (List.range n) with
  | nil => exact pi2_zero
  | cons j js ih => simp only [List.foldr_cons]; rw [pi2_add, pi2_mul, ih]

/-- **Parity check binds the row evaluations (`parity_check_binds_row_evals`).** Let the Tier-0
witness `W` (any integers: no booleanity) fold over `Z` to `z_j = Σ_i c_i W_{ij}` (the exact
integer equation `crt_no_wrap_p61` delivers), and let the verifier's parity check pass:
`pi2 (Σ_j betaHat_j z_j) = Σ_i chal(c_i) Y_i`. Then with the true row evaluations
`Ytrue_i = Σ_j beta_j (W_{ij} mod 2)` of the canonical bit table,
`Σ_i chal(c_i) (Y_i - Ytrue_i) = 0`, the event `rowFold_parity_sz` / `rowFold_grind64_sound`
bound unless `Y = Ytrue`. -/
theorem parity_check_binds_row_evals (m n : Nat) (c : Nat → R243) (W : Nat → Nat → R243)
    (beta Y : Nat → Gf162)
    (hcheck : pi2 (dotN n (fun j => lift01 (beta j)) (fun j => dotN m c (fun i => W i j))) =
      dotN m (fun i => pi2 (c i)) Y) :
    dotN m (fun i => pi2 (c i)) (fun i => sub (Y i) (dotN n beta (fun j => pi2 (W i j)))) =
      zero := by
  rw [dotN_sub, ← hcheck, dotN_swap, pi2_dotN]
  have hl : (fun j => pi2 (lift01 (beta j))) = beta := funext fun j => pi2_lift01 (beta j)
  have hin : ∀ i, pi2 (dotN n (fun j => lift01 (beta j)) (W i)) =
      dotN n beta (fun j => pi2 (W i j)) := fun i => by rw [pi2_dotN, hl]
  simp only [hin]
  exact LawfulCommRing.sub_self _

/-- **Nonzero modulo `q` (`sis_solution_nonzero_mod_q`).** A nonzero integer coefficient with
`2 |x| < q` (the Rust `2 · beta_t0 < R243_Q` no-wrap check) is nonzero modulo `q`, so the
extracted vector is a valid Module-SIS solution over `R_q`. -/
theorem sis_solution_nonzero_mod_q (x q : Int) (hq : 0 < q) (hx : x ≠ 0)
    (hb : 2 * x < q ∧ -q < 2 * x) : x % q ≠ 0 := by
  intro h
  have := centered_lift_unique q x 0 hq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by rw [h]; rfl)
  exact hx this

/-- `R243_Q = 30133 · 26731 · 25759` (`labinius71.rs:95`). -/
def r243Q : Nat := 30133 * 26731 * 25759

theorem r243Q_value : r243Q = 20748493859257 ∧ 2 ^ 44 < r243Q ∧ r243Q < 2 ^ 45 := by decide

/-! ## §6. Committed-root opening game -/

section RootGame

variable {Root Table Stmt Body Coins : Type}

/-- The `SLB1` opening verifier with an expected (externally trusted) root. With
`checkRoot = true` it is `verify_spine_labinius71` (`proof.root == expected_root`, then the inner
Tier-1/Tier-0 verification against that root); with `checkRoot = false` it is the pre-fix
`SpineLaBinius71Verifier::finish` that verified against `proof.root`. -/
def verifyOpening (checkRoot : Bool) (inner : Root → Stmt → Body → Coins → Prop)
    (expectedRoot : Root) (st : Stmt) (proofRoot : Root) (body : Body) (coins : Coins) : Prop :=
  (checkRoot = true → proofRoot = expectedRoot) ∧ inner proofRoot st body coins

/-- **Positive soundness (`committedRoot_opening_sound`).** Let the inner verifier be sound in
the sense of the rest of this file: an accepting run at root `R` either opens `R` to a table
on which the statement holds, or breaks Tier-1 binding, or breaks Tier-0 Module-SIS (§5), or
hits a challenge bad event (§4). If `T₀` is committed at `expectedRoot` and the statement is
false on `T₀`, then with the root check, acceptance implies a binding break, a Module-SIS
break, or a bad challenge event. -/
theorem committedRoot_opening_sound
    (inner : Root → Stmt → Body → Coins → Prop) (Committed : Root → Table → Prop)
    (Holds : Stmt → Table → Prop) (tier1Break tier0Break : Prop) (badChal : Coins → Prop)
    (hinner : ∀ R st b c, inner R st b c →
      (∃ T, Committed R T ∧ Holds st T) ∨ tier1Break ∨ tier0Break ∨ badChal c)
    (hbind : ∀ R T T', Committed R T → Committed R T' → T = T' ∨ tier1Break)
    (expectedRoot : Root) (T₀ : Table) (hT₀ : Committed expectedRoot T₀)
    (st : Stmt) (hfalse : ¬ Holds st T₀)
    (proofRoot : Root) (body : Body) (coins : Coins)
    (hacc : verifyOpening true inner expectedRoot st proofRoot body coins) :
    tier1Break ∨ tier0Break ∨ badChal coins := by
  obtain ⟨hroot, hin⟩ := hacc
  have hr := hroot rfl
  subst hr
  rcases hinner _ st body coins hin with ⟨T, hT, hH⟩ | h | h | h
  · rcases hbind _ T T₀ hT hT₀ with rfl | h
    · exact absurd hH hfalse
    · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- **Negative separation (`missing_root_check_allows_rogue_witness`, the unchecked-root finding).**
Instantiate with a perfectly binding commitment (`root(T) = T`, so no Tier-1 or Module-SIS break
exists) and a perfectly sound inner verifier (it accepts exactly when the statement holds on
the table at the root it is given; no bad challenge exists). For the trusted table `T = [false]`
and the statement "bit 0 is set", the rogue table `T' = [true] ≠ T` opened at its own root is
accepted for `expected_root = root(T)` by the verifier without the root check on EVERY challenge
(probability 1), while the statement is false on `T` and the checked verifier rejects. -/
theorem missing_root_check_allows_rogue_witness :
    let T : List Bool := [false]
    let T' : List Bool := [true]
    let root : List Bool → List Bool := id
    let Committed : List Bool → List Bool → Prop := fun R t => R = root t
    let Holds : Unit → List Bool → Prop := fun _ t => t.head? = some true
    let inner : List Bool → Unit → Unit → Nat → Prop := fun R st _ _ => Holds st R
    T' ≠ T ∧ Committed (root T') T' ∧ ¬ Holds () T ∧
      (∀ coins : Nat, verifyOpening false inner (root T) () (root T') () coins) ∧
      (∀ coins : Nat, ¬ verifyOpening true inner (root T) () (root T') () coins) ∧
      (∀ R t t', Committed R t → Committed R t' → t = t') ∧
      (∀ R st b c, inner R st b c → ∃ t, Committed R t ∧ Holds st t) := by
  refine ⟨by decide, rfl, by decide, fun _ => ⟨fun h => absurd h (by decide), rfl⟩,
    fun _ h => absurd (h.1 rfl) (by decide), fun R t t' h h' => ?_, fun R _ _ _ h => ⟨R, rfl, h⟩⟩
  simp only [id] at h h'; rw [← h, ← h']

end RootGame

/-- Concrete `SLB1` inner verifier at committed root `R`: `R` commits to Tier-0 row commitments
`t` (up to `tier1Break`), `z` is the integer-folded Tier-0 witness extracted by Tier-1 `OuterLab`
whose parity projection passes `pi2 (Σ_j lift01(beta_j) z_j) = Σ_i pi2(c_i) Y_i`, and either `z`
agrees with the honest integer fold `Σ_i c_i W_{ij}` of `R`'s canonical row witness `W` or a
second transcript fork provides an inconsistent relaxed opening `(w, d)` of some row `i₀ < m`
(`A w = d t_{i₀}` with `w_j ≠ d W_{i₀,j}`). -/
def slb1InnerAccepts {Root : Type}
    (A : Nat → Nat → R243) (m n kappa : Nat)
    (RowWitnessOf : Root → (Nat → Nat → R243) → (Nat → Nat → R243) → Prop)
    (tier1Break : Prop)
    (R : Root) (stmt : (Nat → Gf162) × (Nat → Gf162))
    (z : Nat → R243) (c : Nat → R243) : Prop :=
  tier1Break ∨
    ∃ (t : Nat → Nat → R243) (W : Nat → Nat → R243),
      RowWitnessOf R t W ∧
      (∀ i, i < m → ∀ k, k < kappa → matVec A n (W i) k = t i k) ∧
      pi2 (dotN n (fun j => lift01 (stmt.1 j)) z) = dotN m (fun i => pi2 (c i)) stmt.2 ∧
      ((∀ j, j < n → z j = dotN m c (fun i => W i j)) ∨
        ∃ (i₀ : Nat) (w : Nat → R243) (d : R243),
          i₀ < m ∧ (∀ k, k < kappa → matVec A n w k = mul d (t i₀ k)) ∧
          ∃ j, j < n ∧ w j ≠ mul d (W i₀ j))

/-- **Concrete `SLB1` committed-root soundness (`slb1_committedRoot_concrete_sound`).**
Composes `verifyOpening true` (`proofRoot = expectedRoot`), `inconsistent_opening_gives_sis` (§5),
and `parity_check_binds_row_evals` (§4) with NO abstract `hinner` hypothesis: if `expectedRoot`
commits uniquely to `(t₀, W₀)` (up to `tier1Break`), then any accepting `SLB1` proof yields:
1. a Tier-1 binding/extraction break `tier1Break`, OR
2. an explicit nonzero Tier-0 Module-SIS solution `x` (`A x = 0` and `∃ j < n, x_j ≠ 0`), OR
3. the concrete `GF(2^162)` parity Schwartz–Zippel zero-dot relation
   `Σ_i pi2(c_i) (Y_i - Σ_j beta_j pi2(W_{0,i,j})) = 0` (which for `Y ≠ Ytrue` is bounded `< 2^-129`
   under 64-trial grinding by `rowFold_grind64_sound` / `rowFold_grind64_error_lt_2_128`). -/
theorem slb1_committedRoot_concrete_sound {Root : Type}
    (A : Nat → Nat → R243) (m n kappa : Nat)
    (RowWitnessOf : Root → (Nat → Nat → R243) → (Nat → Nat → R243) → Prop)
    (tier1Break : Prop)
    (hbind : ∀ R t W t' W', RowWitnessOf R t W → RowWitnessOf R t' W' →
      (t = t' ∧ W = W') ∨ tier1Break)
    (expectedRoot proofRoot : Root)
    (t₀ W₀ : Nat → Nat → R243) (hR₀ : RowWitnessOf expectedRoot t₀ W₀)
    (beta Y : Nat → Gf162)
    (z c : Nat → R243)
    (hacc : verifyOpening true (slb1InnerAccepts A m n kappa RowWitnessOf tier1Break)
      expectedRoot (beta, Y) proofRoot z c) :
    tier1Break ∨
    (∃ x : Nat → R243, (∀ k, k < kappa → matVec A n x k = zero) ∧ ∃ j, j < n ∧ x j ≠ zero) ∨
    dotN m (fun i => pi2 (c i)) (fun i => sub (Y i) (dotN n beta (fun j => pi2 (W₀ i j)))) = zero := by
  obtain ⟨hroot, hin⟩ := hacc
  have hr := hroot rfl
  subst hr
  rcases hin with h1 | ⟨t, W, hRW, hAW, hpar, hfold⟩
  · exact Or.inl h1
  · rcases hbind _ t W t₀ W₀ hRW hR₀ with ⟨rfl, rfl⟩ | h1
    · rcases hfold with hz | ⟨i₀, w, d, hi₀, hrel, hincons⟩
      · right; right
        have hzeq : dotN n (fun j => lift01 (beta j)) z =
            dotN n (fun j => lift01 (beta j)) (fun j => dotN m c (fun i => W i j)) := by
          unfold dotN
          have hlist : ∀ l : List Nat, (∀ j ∈ l, z j = dotN m c (fun i => W i j)) →
              l.foldr (fun j acc => add (mul (lift01 (beta j)) (z j)) acc) zero =
              l.foldr (fun j acc => add (mul (lift01 (beta j)) (dotN m c (fun i => W i j))) acc) zero := by
            intro l hl
            induction l with
            | nil => rfl
            | cons j js ih =>
              simp only [List.foldr_cons]
              rw [hl j List.mem_cons_self, ih (fun j' hj' => hl j' (List.mem_cons_of_mem j hj'))]
          exact hlist (List.range n) (fun j hj => hz j (List.mem_range.mp hj))
        rw [hzeq] at hpar
        exact parity_check_binds_row_evals m n c W beta Y hpar
      · right; left
        exact ⟨_, inconsistent_opening_gives_sis A n kappa (t i₀) (W i₀) w d hrel (hAW i₀ hi₀) hincons⟩
    · exact Or.inl h1

/-- **Parity-binding error with 64-trial grinding is `< 2^-128`.** The row-fold term
`64 / C(162, 46) < 2^-129`, leaving `> 2^-129` of the `2^-128` budget for the remaining
`GF(2^320)` sumcheck and `OuterLab` terms. -/
theorem rowFold_grind64_error_lt_2_128 :
    64 * 2 ^ 129 < binom 162 46 ∧ 64 * 2 ^ 128 + 2 ^ 128 * 2 ^ 7 < binom 162 46 := by
  rw [pascal_eq_binom]; decide +kernel

/-! ## §7. `L4`: `fold_nonce < 64` grinding in `OuterLab` over `C_{28,9}` -/

/-- **`L4` (`outerLab_fold_grind64_sound`).** For a false folded linear relation, over the `64`
oracle draws a prover grinding `fold_nonce < 64` can choose among (each draw a tuple in
`C_{28,9}^{r-1}`), the fraction of draw tuples in which SOME nonce passes the degree-2 fold check
is `< 2^-123` (`64 · 2 / |C_{28,9}|`, `|C_{28,9}| > 2^130`). -/
theorem outerLab_fold_grind64_sound
    (l0 u0 : List (K m71)) (ls us : List (List (K m71)))
    (rhs : K m71) (hVal : List (K m71))
    (hlu : ls.length = us.length)
    (hh : hVal.length = ls.length + (ls.length +
      (Dsig.Crypto.OuterLabSound.hCrossCoeffs
        (List.replicate ls.length (zero : K m71))).length))
    (hne : Dsig.Crypto.OuterLabSound.vdotBlocks (l0 :: ls) (u0 :: us) ≠ rhs) :
    let coins := tupleList chalSet28_9 ls.length
    let bad : List (K m71) → Bool := fun cs =>
      decide (rdot (Dsig.Crypto.OuterLabSound.foldBlocks (l0 :: ls) cs)
        (Dsig.Crypto.OuterLabSound.foldBlocks (u0 :: us) cs) =
        Dsig.Crypto.OuterLabSound.evalFoldedRhs rhs hVal cs)
    ((tupleList coins 64).filter fun ds => ds.any bad).length * 2 ^ 123 <
      (tupleList coins 64).length := by
  intro coins bad
  have hsz := Dsig.Crypto.OuterLabSound.outerLab_fold_multivar_bound chalSet28_9
    (chalSplitSet_nodup 28 9) l0 u0 ls us rhs hVal hlu hh hne
  have hcoins : coins.length = chalSet28_9.length ^ ls.length := tupleList_length _ _
  have hbad : (coins.filter bad).length * chalSet28_9.length ≤ 2 * coins.length := by
    rw [hcoins]; exact hsz
  have hg := grind_union_bound coins bad 2 chalSet28_9.length hbad 64
  rw [tupleList_length]
  have hC : 2 * 2 ^ 129 < chalSet28_9.length := by
    rw [chalSplitSet_length]; exact chalSplit_28_9_strict_bound
  have hpos : 0 < coins.length ^ 64 := by
    rw [hcoins]; apply Nat.pow_pos; apply Nat.pow_pos; omega
  refine Nat.lt_of_not_le fun hge => ?_
  have h3 : coins.length ^ 64 * chalSet28_9.length ≤
      ((tupleList coins 64).filter fun ds => ds.any bad).length * 2 ^ 123 * chalSet28_9.length :=
    Nat.mul_le_mul_right _ hge
  have h4 : ((tupleList coins 64).filter fun ds => ds.any bad).length * 2 ^ 123 *
      chalSet28_9.length ≤ 64 * 2 * coins.length ^ 64 * 2 ^ 123 := by
    have := Nat.mul_le_mul_right (2 ^ 123) hg
    rwa [Nat.mul_right_comm (List.length _) chalSet28_9.length (2 ^ 123)] at this
  have h5 : 64 * 2 * coins.length ^ 64 * 2 ^ 123 < coins.length ^ 64 * chalSet28_9.length := by
    have e : 64 * 2 * coins.length ^ 64 * 2 ^ 123 = coins.length ^ 64 * (2 * 2 ^ 129) := by
      rw [Nat.mul_comm (64 * 2) (coins.length ^ 64), Nat.mul_assoc]
    rw [e]; exact Nat.mul_lt_mul_of_pos_left hC hpos
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h3 h4) h5)

/-- **`L4` tightness (`outerLab_grind64_not_below_2_124`).** `|C_{28,9}| < 2^131`, so the union
bound `64 · 2 / |C_{28,9}|` exceeds `2^-124`: the single-draw `2^-129` figure of
`outerLab_fold_multivar_28_9_sound` does not describe the deployed `fold_nonce < 64` verifier,
whose certified figure is `2^-123`. -/
theorem outerLab_grind64_not_below_2_124 :
    chalSet28_9.length < 2 ^ 131 ∧ 2 ^ 124 * (64 * 2) > chalSet28_9.length := by
  rw [chalSplitSet_length]; constructor <;> decide +kernel


/--
info: [IACR-AUDIT PASS] Dsig.Crypto.LaBinius71Reduction.pi2_ring_hom | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.LaBinius71Reduction.labinius71_parity_fold | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.LaBinius71Reduction.pi2_blinded_parity | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.LaBinius71Reduction.parity_check_binds_row_evals | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.Crypto.LaBinius71Reduction.dotN, Dsig.Crypto.LaBinius71Reduction.lift01, Dsig.Crypto.LaBinius71Reduction.pi2, param:W, param:beta, param:c]
[IACR-AUDIT PASS] Dsig.Crypto.LaBinius71Reduction.crt_no_wrap_p61 | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [struct:And]
[IACR-AUDIT PASS] Dsig.Crypto.LaBinius71Reduction.blinded_parity_no_wrap_p61 | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 4 | pred_hyps: [struct:And]
[IACR-AUDIT PASS] Dsig.Crypto.LaBinius71Reduction.wrap_flips_parity_p61 | axioms: [none] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.LaBinius71Reduction.grind64_lt_C243 | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.LaBinius71Reduction.rowFold_parity_sz | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.LaBinius71Reduction.grind_union_bound | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.LaBinius71Reduction.rowFold_grind64_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.LaBinius71Reduction.extractLaBinius71Sis_relaxed_opening | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [Dsig.Crypto.LaBinius71Reduction.Tier0Accepts]
[IACR-AUDIT PASS] Dsig.Crypto.LaBinius71Reduction.inconsistent_opening_gives_sis | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [Dsig.Crypto.LaBinius71Reduction.matVec, param:W, param:ti, param:w]
[IACR-AUDIT PASS] Dsig.Crypto.LaBinius71Reduction.sis_solution_norm_bound | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 6 | pred_hyps: [param:W, param:nrm, param:wt, param:z, param:z']
[IACR-AUDIT PASS] Dsig.Crypto.LaBinius71Reduction.sis_solution_nonzero_mod_q | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [struct:And]
[IACR-AUDIT PASS] Dsig.Crypto.LaBinius71Reduction.committedRoot_opening_sound | axioms: [none] | vacuity: clean | prop_hyps: 5 | pred_hyps: [Dsig.Crypto.LaBinius71Reduction.verifyOpening, param:Committed, param:Holds, param:badChal, param:inner, param:tier0Break, param:tier1Break]
[IACR-AUDIT PASS] Dsig.Crypto.LaBinius71Reduction.missing_root_check_allows_rogue_witness | axioms: [none] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.LaBinius71Reduction.outerLab_fold_grind64_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [Dsig.Crypto.OuterLabSound.hCrossCoeffs, Dsig.Crypto.OuterLabSound.vdotBlocks]
[IACR-AUDIT PASS] Dsig.Crypto.LaBinius71Reduction.outerLab_grind64_not_below_2_124 | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
-/
#guard_msgs in
#audit_iacr_theorems [
  pi2_ring_hom,
  labinius71_parity_fold,
  pi2_blinded_parity,
  parity_check_binds_row_evals,
  crt_no_wrap_p61,
  blinded_parity_no_wrap_p61,
  wrap_flips_parity_p61,
  grind64_lt_C243,
  rowFold_parity_sz,
  grind_union_bound,
  rowFold_grind64_sound,
  extractLaBinius71Sis_relaxed_opening,
  inconsistent_opening_gives_sis,
  sis_solution_norm_bound,
  sis_solution_nonzero_mod_q,
  committedRoot_opening_sound,
  missing_root_check_allows_rogue_witness,
  outerLab_fold_grind64_sound,
  outerLab_grind64_not_below_2_124
]

end Dsig.Crypto.LaBinius71Reduction
