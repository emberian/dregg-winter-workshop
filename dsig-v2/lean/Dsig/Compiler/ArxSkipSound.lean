import Dsig.Compiler.ArxSkip
import Dsig.Spine.IntMulSound
import Dsig.Piop.TwistNodes
import Dsig.Piop.TwistClosedForms

/-!
# `Dsig.Compiler.ArxSkipSound` — the skip zerocheck of packed bit rows, counted round by round

The receiver of `dsig_slab::skip` (`verify`, then the row rounds of
`dsig_slab::word_ops::prove_product_rows` and the last check against `final_weights`), for one
region of `2^V` rows, as a `Red` of `Dsig.Spine.IntMulSound` over `E = BinExt320`.

Rows `x < 2^V` of three tables `A, B, C` of 64 bits each (`Rows`) satisfy the relation when
`A[x]_j B[x]_j = C[x]_j` for every row and bit (`relOk`). A row of bits `p` is the polynomial
`Σ_j p_j L_j(Z)` of degree below 64, `L_j` the Lagrange basis of the skip domain
`S = skipPoint 0 .. 63` (`rowAt`, the Rust `bit_weights`); `Λ = skipPoint 64 .. 127` holds the
64 further points (`dotW 128`, the Rust `point_weights`). The zerocheck point is
`τ = pinPoint[..d] ++ drawn`, `d = min 8 V` (`tauOf`, the Rust `SkipDomain::tau`), and
`P_ab(Z) = Σ_x eq(τ, x) A_x(Z) B_x(Z)`, `P_c(Z) = Σ_x eq(τ, x) C_x(Z)` (`Pab`, `Pc`).

## The steps

1. `pinRed` (`V - d` challenges, one flip each): the vector zero-check of the 64 tables
   `F_j(hi) = Σ_{lo < 2^d} eq(pinPoint[..d], lo) [row lo + 2^d hi violates bit j]`. They vanish
   identically exactly when the rows satisfy the relation (`relOk_of_pinTabs`, from
   `ArxSkip.pinned_zero_iff`), and the extension of `F_j` at the drawn coordinates is
   `P_ab(s_j) + P_c(s_j)` (`mle_pinTabs`). So the step ends in `skipIn`: `P_ab = P_c` on `S`.
2. `skipRed` (one challenge `λ`, `127` flips): the prover's 128 values, `P_c` on `S` then `P_ab`
   on `Λ`; the receiver reads `pc = Σ_j L_j(λ) cS_j` and `pab` from the Lagrange weights of
   the 128 points. Its two polynomials agree on `S` by construction, so when the true ones do
   not, one of the differences is a nonzero polynomial with at most 128 coefficients
   (`skip_flip`).
3. `rowsRed`: the degree-3 sum-check `scRed` over the `V` row variables of
   `eq(τ, x) A_x(λ) B_x(λ)` from `pab`.
4. `finRed`: the sent `fa, fb` and the check `c' = eq(τ, r) fa fb` (`final_weights` and
   `final_claim` for one region).

`skipZerocheck` composes them; `skipZerocheck_sound` is its `Red.Sound` from `relOk` to
`finOut` (`fa`, `fb` are the extensions of the rows at `(λ, r)` and `pc = P_c(λ)`), and
`skipZerocheck_count` the count, with `degSum = (V - d) + 127 + 3 V`.

`dsig_slab::arx::ArxCo::verify_in` runs these computations through `skip::verify`,
`skip::final_weights` and `skip::final_claim`. Not here: several regions of `2^{v_m}` rows with
the scalars `α^m Π_{q ≥ v_m} (1 + τ_q)` of `region_scalars` and the extra challenge `α`; the
caller's reductions of `fa`, `fb` and `pc` to the committed table; Fiat–Shamir; the hiding mode.

The receiver's Lagrange weights are the formula `Π_{k ≠ j} (z - s_k) / Π_{k ≠ j} (s_j - s_k)`
(`lagW`); the Rust `lagrange_into` evaluates `c Π_{k ≠ j} (z + s_k)` with `c` the inverse of the
product of the nonzero points, the same number on a `GF(2)`-subspace. That equality, the
`GF(2)`-subspace property of the points, and the agreement of the Rust loops with these
definitions are by reading only.
-/

namespace Dsig.Compiler.ArxSkipSound

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing Dsig.Piop.Twist Dsig.BinField Dsig.Spine.IntMulSound
  Dsig.Compiler.ArxSkip

/-- The challenge field. -/
abbrev E := BinExt320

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

theorem one_add_one : add (one : E) one = zero := by decide +kernel

theorem add_self (a : E) : add a a = zero := by
  have h : add (mul one a) (mul one a) = add a a := by rw [one_mul]
  rw [← h, ← right_distrib, one_add_one, zero_mul]

theorem eq_of_add_eq_zero {a b : E} (h : add a b = zero) : a = b := by
  have e : add (add a b) b = a := by rw [add_assoc, add_self, add_zero]
  rw [h, zero_add] at e
  exact e.symm

theorem bitVal_err (a b c : Bool) :
    add (mul (bitVal a : E) (bitVal b)) (bitVal c) = bitVal ((a && b) ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem mul_bitVal (e : E) (b : Bool) : mul e (bitVal b) = if b then e else zero := by
  cases b
  · exact mul_zero e
  · exact mul_one e

/-! ## 2. Interpolation on the skip points -/

theorem skipPoint_inj {a b : Nat} (ha : a < 256) (hb : b < 256) (h : skipPoint a = skipPoint b) :
    a = b := by
  refine iota_inj ha hb ?_
  have h0 := congrArg (coefW 0) h
  have c : ∀ v, coefW 0 (skipPoint v) = iota v := fun v => Nat.mod_eq_of_lt (iota_lt v)
  rwa [c, c] at h0

/-- The 128 points `S ++ Λ` (the entries of `skipDomain ++ skipCoset`) are distinct. -/
theorem nodes_distinct {n : Nat} (hn : n ≤ 128) : NodesDistinct skipPoint n :=
  fun i j hi hj h => skipPoint_inj (by omega) (by omega) h

/-- The Lagrange weight at `z` of point `j` among the first `n` skip points: the Rust
`SkipDomain::lagrange_into(n, z)[j]` (`bit_weights` for `n = 64`, `point_weights` for
`n = 128`). -/
def lagW (n j : Nat) (z : E) : E :=
  mul (prodSkip (fun k => sub z (skipPoint k)) j n)
    (LawfulField.inv (prodSkip (fun k => sub (skipPoint j) (skipPoint k)) j n))

/-- `Σ_j ys_j lagW n j z`: the value at `z` of the polynomial of degree below `n` through the
values `ys` at the first `n` skip points (the Rust dot products of `verify`). -/
def dotW (n : Nat) (ys : Nat → E) (z : E) : E := sumTo (fun j => mul (ys j) (lagW n j z)) n

theorem dotW_eq_interpAt (n : Nat) (ys : Nat → E) (z : E) :
    dotW n ys z = interpAt skipPoint ys n z := rfl

/-- The interpolant takes the given values at the points. -/
theorem dotW_node {n : Nat} (hn : n ≤ 128) (ys : Nat → E) {j : Nat} (hj : j < n) :
    dotW n ys (skipPoint j) = ys j :=
  interpAt_node skipPoint ys n (nodes_distinct hn) j hj

/-- It is a polynomial in `z` with at most `n` coefficients (degree at most `n - 1`). -/
theorem dotW_poly (n : Nat) (hn : 0 < n) (ys : Nat → E) :
    (lagrangePoly skipPoint ys n).coeffs.length ≤ n ∧
      ∀ z, (lagrangePoly skipPoint ys n).eval z = dotW n ys z :=
  ⟨lagrangePoly_length skipPoint ys n hn, fun z => lagrangePoly_eval skipPoint ys n z⟩

/-! ## 3. Rows, the relation, and the two polynomials -/

/-- Three tables of rows of 64 bits: bit `j` of row `x`. -/
structure Rows where
  A : Nat → Nat → Bool
  B : Nat → Nat → Bool
  C : Nat → Nat → Bool

/-- Bit `j` of row `x` violates `A ∧ B = C`. -/
def err (t : Rows) (x j : Nat) : Bool := (t.A x j && t.B x j) ^^ t.C x j

/-- Every bit of every row `x < 2^V` has `A ∧ B = C`. -/
def relOk (V : Nat) (t : Rows) : Bool :=
  (List.range (2 ^ V)).all fun x => (List.range 64).all fun j => !err t x j

/-- The pinned prefix of the zerocheck point, `pinPoint[..min 8 V]`. -/
def pin (V : Nat) : List E := pinPoint.take (min 8 V)

/-- The zerocheck point, `SkipDomain::tau(V, drawn)`. -/
def tauOf (V : Nat) (ρ : List E) : List E := pin V ++ ρ

theorem pin_length (V : Nat) : (pin V).length = min 8 V := by
  rw [pin, List.length_take, pinPoint_length]
  omega

theorem tau_length {V : Nat} {ρ : List E} (h : ρ.length = V - min 8 V) : (tauOf V ρ).length = V := by
  rw [tauOf, List.length_append, pin_length, h]
  omega

/-- A row's polynomial at `z`: `Σ_j p_j L_j(z)` (`bit_weights(z)` against the bits). -/
def rowAt (bits : Nat → Bool) (z : E) : E := dotW 64 (fun j => bitVal (bits j)) z

/-- `P_ab(z) = Σ_x eq(τ, x) A_x(z) B_x(z)`. -/
def Pab (V : Nat) (τ : List E) (t : Rows) (z : E) : E :=
  sumTo (fun x => mul (eqTab τ x) (mul (rowAt (t.A x) z) (rowAt (t.B x) z))) (2 ^ V)

/-- `P_c(z) = Σ_x eq(τ, x) C_x(z)`. -/
def Pc (V : Nat) (τ : List E) (t : Rows) (z : E) : E :=
  sumTo (fun x => mul (eqTab τ x) (rowAt (t.C x) z)) (2 ^ V)

theorem rowAt_node (bits : Nat → Bool) {j : Nat} (hj : j < 64) :
    rowAt bits (skipPoint j) = bitVal (bits j) :=
  dotW_node (by decide) _ hj

/-- The polynomial of a row. -/
def rowPoly (bits : Nat → Bool) : UniPoly E := lagrangePoly skipPoint (fun j => bitVal (bits j)) 64

def PabPoly (V : Nat) (τ : List E) (t : Rows) : UniPoly E :=
  sumPoly (fun x => ((rowPoly (t.A x)).mul (rowPoly (t.B x))).scale (eqTab τ x)) (2 ^ V)

def PcPoly (V : Nat) (τ : List E) (t : Rows) : UniPoly E :=
  sumPoly (fun x => (rowPoly (t.C x)).scale (eqTab τ x)) (2 ^ V)

theorem rowPoly_length (bits : Nat → Bool) : (rowPoly bits).coeffs.length ≤ 64 :=
  lagrangePoly_length _ _ 64 (by decide)

theorem rowPoly_eval (bits : Nat → Bool) (z : E) : (rowPoly bits).eval z = rowAt bits z :=
  lagrangePoly_eval _ _ 64 z

theorem scale_length (s : E) (p : UniPoly E) : (p.scale s).coeffs.length = p.coeffs.length :=
  List.length_map _

theorem mul_length_le (p q : UniPoly E) (hp : p.coeffs.length ≤ 64) (hq : q.coeffs.length ≤ 63 + 1) :
    (p.mul q).coeffs.length ≤ 126 + 1 :=
  UniPoly.mulCoeffs_length_le (A := 64) (B := 63) hp hq

/-- `P_ab` has degree at most 126. -/
theorem PabPoly_length (V : Nat) (τ : List E) (t : Rows) : (PabPoly V τ t).coeffs.length ≤ 127 := by
  unfold PabPoly
  refine sumPoly_length_lt _ 126 _ fun x _ => ?_
  rw [scale_length]
  exact mul_length_le _ _ (rowPoly_length _) (rowPoly_length _)

/-- `P_c` has degree at most 63. -/
theorem PcPoly_length (V : Nat) (τ : List E) (t : Rows) : (PcPoly V τ t).coeffs.length ≤ 64 := by
  unfold PcPoly
  refine sumPoly_length_lt _ 63 _ fun x _ => ?_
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

/-- `F_j(hi) = Σ_{lo < 2^d} eq(pinPoint[..d], lo) [row lo + 2^d hi violates bit j]`. -/
def pinTabs (V : Nat) (t : Rows) (j hi : Nat) : E :=
  sumTo (fun lo => if err t (lo + 2 ^ min 8 V * hi) j then eqTab (pin V) lo else zero)
    (2 ^ min 8 V)

/-- If every `F_j` vanishes on `[0, 2^(V - d))`, the rows satisfy the relation: the pinned
weights are `GF(2)`-independent (`pinned_zero_iff`). -/
theorem relOk_of_pinTabs (V : Nat) (t : Rows)
    (h : (List.range 64).all (fun j => allZero (pinTabs V t j) (V - min 8 V)) = true) :
    relOk V t = true := by
  unfold relOk
  rw [List.all_eq_true]
  intro x hx
  rw [List.all_eq_true]
  intro j hj
  have hz := (allZero_iff _ _).mp (List.all_eq_true.mp h j hj)
  have hx' := List.mem_range.mp hx
  have hpow : 2 ^ V = 2 ^ min 8 V * 2 ^ (V - min 8 V) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hhi : x / 2 ^ min 8 V < 2 ^ (V - min 8 V) :=
    Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hx')
  have hlo : x % 2 ^ min 8 V < 2 ^ min 8 V := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hF := hz _ hhi
  have hb := (pinned_zero_iff (min 8 V) (Nat.min_le_left 8 V)
    (fun lo => err t (lo + 2 ^ min 8 V * (x / 2 ^ min 8 V)) j)).mp hF _ hlo
  simp only [Nat.mod_add_div] at hb
  rw [hb]
  rfl

/-- `Σ_{x < 2^V} eq(pin ++ ρ, x) g(x)` is the extension at `ρ` of the pinned partial sums. -/
theorem sum_split (V : Nat) (ρ : List E) (hρ : ρ.length = V - min 8 V) (g : Nat → E) :
    sumTo (fun x => mul (eqTab (tauOf V ρ) x) (g x)) (2 ^ V) =
      mle (fun hi => sumTo (fun lo => mul (eqTab (pin V) lo) (g (lo + 2 ^ min 8 V * hi)))
        (2 ^ min 8 V)) ρ := by
  have h1 := sum_eq_mul_eq_mle (tauOf V ρ) g
  rw [tau_length hρ] at h1
  rw [h1, tauOf, mle_append]
  refine congrArg (mle · ρ) (funext fun hi => ?_)
  rw [← sum_eq_mul_eq_mle (pin V), pin_length]

/-- The extension of `F_j` at the drawn coordinates is `P_ab(s_j) + P_c(s_j)`. -/
theorem mle_pinTabs (V : Nat) (t : Rows) (ρ : List E) (hρ : ρ.length = V - min 8 V) {j : Nat}
    (hj : j < 64) :
    mle (pinTabs V t j) ρ =
      add (Pab V (tauOf V ρ) t (skipPoint j)) (Pc V (tauOf V ρ) t (skipPoint j)) := by
  have e1 : ∀ x, add (mul (eqTab (tauOf V ρ) x)
        (mul (rowAt (t.A x) (skipPoint j)) (rowAt (t.B x) (skipPoint j))))
      (mul (eqTab (tauOf V ρ) x) (rowAt (t.C x) (skipPoint j))) =
      mul (eqTab (tauOf V ρ) x) (bitVal (err t x j)) := fun x => by
    rw [rowAt_node _ hj, rowAt_node _ hj, rowAt_node _ hj, ← left_distrib, bitVal_err]
    rfl
  symm
  unfold Pab Pc
  rw [← sumTo_add, sumTo_congr _ (fun x _ => e1 x), sum_split V ρ hρ]
  unfold pinTabs
  refine congrArg (mle · ρ) (funext fun hi => sumTo_congr _ fun lo _ => ?_)
  exact mul_bitVal _ _

/-- The claim after the pinned zero-check: `P_ab = P_c` on `S` at `τ = pin ++ ρ`. -/
def skipIn (V : Nat) (a : Rows × List E) : Bool :=
  decide (a.2.length = V - min 8 V) &&
    (List.range 64).all fun j =>
      decide (Pab V (tauOf V a.2) a.1 (skipPoint j) = Pc V (tauOf V a.2) a.1 (skipPoint j))

/-- The vector zero-check of the 64 tables `F_j` over the `V - d` drawn coordinates. -/
def pinRed (V : Nat) : Red E Rows (Rows × List E) :=
  vzeroRed (V - min 8 V) 64 (pinTabs V) (fun _ => true)

theorem pinRed_sound (V : Nat) : (pinRed V).Sound (relOk V) (skipIn V) :=
  sound_mono (vzeroRed_sound (V - min 8 V) 64 (pinTabs V) (fun _ => true))
    (fun t h => relOk_of_pinTabs V t (by simpa only [Bool.true_and] using h))
    (fun b h => by
      simp only [skipIn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range] at h
      simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range]
      refine ⟨h.1, fun j hj => ?_⟩
      rw [mle_pinTabs V b.1 b.2 h.1 hj, h.2 j hj, add_self])

/-! ## 5. The skip round -/

/-- What the row rounds carry: the rows, the drawn coordinates, `λ`, and `pc`. -/
abbrev Ctx := Rows × List E × E × E

/-- A row's polynomial at `λ`, as a table over the rows: `A~(λ, x)`. -/
def aLam (c : Ctx) (x : Nat) : E := rowAt (c.1.A x) c.2.2.1

def bLam (c : Ctx) (x : Nat) : E := rowAt (c.1.B x) c.2.2.1

/-- The row rounds' summand `eq(τ, x) A~(λ, x) B~(λ, x)`. -/
def rowTerms (V : Nat) (c : Ctx) : List (Term E) :=
  [(one, [Factor.full (eqTab (tauOf V c.2.1)), Factor.full (aLam c), Factor.full (bLam c)])]

/-- The claim carried through the row rounds: `ρ` has `V - d` entries and `pc = P_c(λ)`. -/
def rowOk (V : Nat) (c : Ctx) : Bool :=
  decide (c.2.1.length = V - min 8 V) && decide (c.2.2.2 = Pc V (tauOf V c.2.1) c.1 c.2.2.1)

theorem cubeSum_rowTerms (V : Nat) (c : Ctx) :
    cubeSum (rowTerms V c) V = Pab V (tauOf V c.2.1) c.1 c.2.2.1 := by
  unfold cubeSum Pab
  refine sumTo_congr _ fun x _ => ?_
  simp only [rowTerms, evalTerms, prodAt, Factor.full, one_mul, mul_one, add_zero]
  rfl

/-- `verify`: the 128 sent values, `P_c` on `S` then `P_ab` on `Λ`; at the challenge `λ`,
`c_at_lambda = Σ_{j<64} sent_j bit_weights(λ)_j` and
`ab_at_lambda = Σ_{k<128} sent_k point_weights(λ)_k`. A message of another length is refused. -/
def skipRun (a : Rows × List E) (msg : List E) (lam : E) : Option (Ctx × E) :=
  if msg.length = 128 then
    some ((a.1, a.2, lam, dotW 64 (fun j => msg.getD j zero) lam),
      dotW 128 (fun j => msg.getD j zero) lam)
  else none

/-- After `λ`: the receiver's two values are the true ones. -/
def skipLive (V : Nat) (a : Rows × List E) (msg : List E) (lam : E) : Bool :=
  match skipRun a msg lam with
  | some b => scIn V (rowTerms V) (rowOk V) b
  | none => false

/-- The skip round: message of step `1`, one challenge, `127` flips. -/
def skipRed (V : Nat) : Red E (Rows × List E) (Ctx × E) where
  N := 1
  deg := fun _ => 127
  run P a rs := match rs with
    | [lam] => skipRun a (P [] 1) lam
    | _ => none
  live P a pref := match pref with
    | [] => skipIn V a
    | lam :: _ => skipLive V a (P [] 1) lam

theorem sub_length_le (p q : UniPoly E) {n : Nat} (hp : p.coeffs.length ≤ n)
    (hq : q.coeffs.length ≤ n) : (p.sub q).coeffs.length ≤ n :=
  Nat.le_trans (UniPoly.subCoeffs_length_le p.coeffs q.coeffs) (Nat.max_le.mpr ⟨hp, hq⟩)

/-- Two differences with at most 128 coefficients, not both vanishing identically: the values
where both vanish are at most 127 of any duplicate-free list. -/
theorem two_poly_count (S : List E) (hS : S.Nodup) (live : E → Bool) (Dab Dc : UniPoly E)
    (hab : Dab.coeffs.length ≤ 127 + 1) (hc : Dc.coeffs.length ≤ 127 + 1)
    (hlive : ∀ lam, live lam = true → Dab.eval lam = zero ∧ Dc.eval lam = zero)
    (hnz : (∀ z, Dab.eval z = zero) → (∀ z, Dc.eval z = zero) → False) :
    (S.filter live).length ≤ 127 := by
  have roots : ∀ D : UniPoly E, D.coeffs.length ≤ 127 + 1 → (∃ c ∈ D.coeffs, c ≠ zero) →
      (∀ lam, live lam = true → D.eval lam = zero) → (S.filter live).length ≤ 127 :=
    fun D hD hne hroot =>
      Nat.le_trans (length_filter_mono S _ _ fun r _ hr => decide_eq_true (hroot r hr))
        (schwartzZippel_roots_le_deg 127 D S hS hD hne)
  have allz : ∀ D : UniPoly E, ¬ (∃ c ∈ D.coeffs, c ≠ zero) → ∀ z, D.eval z = zero :=
    fun D h z => UniPoly.evalCoeffs_eq_zero_of_all_zero z D.coeffs fun c hc =>
      Classical.byContradiction fun hne => h ⟨c, hc, hne⟩
  by_cases h1 : ∃ c ∈ Dab.coeffs, c ≠ zero
  · exact roots Dab hab h1 fun lam h => (hlive lam h).1
  by_cases h2 : ∃ c ∈ Dc.coeffs, c ≠ zero
  · exact roots Dc hc h2 fun lam h => (hlive lam h).2
  exact (hnz (allz Dab h1) (allz Dc h2)).elim

/-- From a false `skipIn`, at most 127 values of `λ` leave both of the receiver's values true. -/
theorem skip_flip (V : Nat) (S : List E) (hS : S.Nodup) (a : Rows × List E) (msg : List E)
    (hdead : skipIn V a = false) : (S.filter fun lam => skipLive V a msg lam).length ≤ 127 := by
  have none_case : (∀ lam, skipLive V a msg lam = false) →
      (S.filter fun lam => skipLive V a msg lam).length ≤ 127 := fun h =>
    Nat.le_trans (length_filter_mono S _ (fun _ => false) fun r _ hr => by rw [h r] at hr; exact hr)
      (filter_false_length S 127)
  by_cases hm : msg.length = 128
  case neg => exact none_case fun lam => by simp only [skipLive, skipRun, hm, ite_false]
  by_cases hlen : a.2.length = V - min 8 V
  case neg =>
    exact none_case fun lam => by
      simp only [skipLive, skipRun, hm, ite_true, scIn, rowOk, hlen, decide_false,
        Bool.false_and]
  obtain ⟨j, hj, hne⟩ : ∃ j, j < 64 ∧ Pab V (tauOf V a.2) a.1 (skipPoint j) ≠
      Pc V (tauOf V a.2) a.1 (skipPoint j) :=
    Classical.byContradiction fun hno => by
      have : skipIn V a = true := by
        simp only [skipIn, hlen, decide_true, Bool.true_and, List.all_eq_true, List.mem_range,
          decide_eq_true_eq]
        exact fun j hj => Classical.byContradiction fun h => hno ⟨j, hj, h⟩
      rw [this] at hdead
      cases hdead
  have hDab : ∀ z, ((lagrangePoly skipPoint (fun j => msg.getD j zero) 128).sub
      (PabPoly V (tauOf V a.2) a.1)).eval z =
      sub (dotW 128 (fun j => msg.getD j zero) z) (Pab V (tauOf V a.2) a.1 z) := fun z => by
    rw [UniPoly.eval_sub, lagrangePoly_eval, PabPoly_eval, dotW_eq_interpAt]
  have hDc : ∀ z, ((lagrangePoly skipPoint (fun j => msg.getD j zero) 64).sub
      (PcPoly V (tauOf V a.2) a.1)).eval z =
      sub (dotW 64 (fun j => msg.getD j zero) z) (Pc V (tauOf V a.2) a.1 z) := fun z => by
    rw [UniPoly.eval_sub, lagrangePoly_eval, PcPoly_eval, dotW_eq_interpAt]
  refine two_poly_count S hS (fun lam => skipLive V a msg lam)
    ((lagrangePoly skipPoint (fun j => msg.getD j zero) 128).sub (PabPoly V (tauOf V a.2) a.1))
    ((lagrangePoly skipPoint (fun j => msg.getD j zero) 64).sub (PcPoly V (tauOf V a.2) a.1))
    (sub_length_le _ _ (lagrangePoly_length skipPoint _ 128 (by decide))
      (Nat.le_succ_of_le (PabPoly_length _ _ _)))
    (sub_length_le _ _ (Nat.le_trans (lagrangePoly_length skipPoint _ 64 (by decide)) (by decide))
      (Nat.le_trans (PcPoly_length _ _ _) (by decide)))
    (fun lam hl => ?_) (fun e1 e2 => ?_)
  · have e : skipLive V a msg lam = scIn V (rowTerms V) (rowOk V)
        ((a.1, a.2, lam, dotW 64 (fun j => msg.getD j zero) lam),
          dotW 128 (fun j => msg.getD j zero) lam) := by
      unfold skipLive skipRun
      rw [ite_eq_left hm]
    rw [e] at hl
    unfold scIn rowOk at hl
    simp only [Bool.and_eq_true] at hl
    obtain ⟨⟨_, h1⟩, h2⟩ := hl
    have h1' := of_decide_eq_true h1
    have h2' := of_decide_eq_true h2
    rw [cubeSum_rowTerms] at h2'
    exact ⟨by rw [hDab, h2', sub_self], by rw [hDc, h1', sub_self]⟩
  · have f1 := e1 (skipPoint j)
    have f2 := e2 (skipPoint j)
    rw [hDab, dotW_node (Nat.le_refl _) _ (by omega)] at f1
    rw [hDc, dotW_node (by decide) _ hj] at f2
    exact hne ((LawfulCommRing.eq_of_sub_eq_zero f1).symm.trans (LawfulCommRing.eq_of_sub_eq_zero f2))

theorem skipRed_sound (V : Nat) :
    (skipRed V).Sound (skipIn V) (scIn V (rowTerms V) (rowOk V)) where
  start _ _ hl := hl
  finish P a rs hlen hacc := by
    match rs, hlen with
    | [lam], _ =>
      unfold Red.accepts at hacc
      show skipLive V a (P [] 1) lam = true
      have e : (skipRed V).run P a [lam] = skipRun a (P [] 1) lam := rfl
      rw [e] at hacc
      unfold skipLive
      revert hacc
      cases skipRun a (P [] 1) lam <;> exact id
  flip S hS P a pref hlen hdead := by
    have hp : pref = [] := List.eq_nil_of_length_eq_zero (by
      have : pref.length < 1 := hlen
      omega)
    subst hp
    exact skip_flip V S hS a (P [] 1) hdead

/-! ## 6. The row rounds and the last check -/

/-- The degree-3 sum-check over the `V` row variables (`prove_product_rows`, messages of step
`2`). -/
def rowsRed (V : Nat) : Red E (Ctx × E) (Ctx × List E × E) :=
  scRed 2 V (fun _ => 3) (rowTerms V) (rowOk V)

theorem rowsRed_sound (V : Nat) :
    (rowsRed V).Sound (scIn V (rowTerms V) (rowOk V)) (scOut V (rowTerms V) (rowOk V)) :=
  scRed_sound 2 V _ _ _
    (fun c t ht f hf => by
      simp only [rowTerms, List.mem_singleton] at ht
      subst ht
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> exact Factor.full_valid _)
    (fun c t ht i => by
      simp only [rowTerms, List.mem_singleton] at ht
      subst ht
      simp [termDeg, Factor.full])

/-- The last check of one region: the sent `fa, fb` (message of step `3`) and
`c' = eq(τ, r) fa fb` (`final_weights` and `final_claim`). -/
def finCheck (V : Nat) (o : Ctx × List E × E) (msg : List E) : Option (Ctx × List E × E × E) :=
  match msg with
  | [fa, fb] =>
    if o.2.2 = mul (eqPoints (tauOf V o.1.2.1) o.2.1) (mul fa fb) then some (o.1, o.2.1, fa, fb)
    else none
  | _ => none

def finRed (V : Nat) : Red E (Ctx × List E × E) (Ctx × List E × E × E) :=
  Red.step 3 (finCheck V) (scOut V (rowTerms V) (rowOk V))

/-- What is left for the caller: `ρ` has `V - d` entries, `pc = P_c(λ)`, `r` has `V` entries,
and `fa`, `fb` are the extensions of the rows' polynomials at `(λ, r)`. -/
def finOut (V : Nat) (o : Ctx × List E × E × E) : Bool :=
  rowOk V o.1 && decide (o.2.1.length = V) && decide (o.2.2.1 = mle (aLam o.1) o.2.1) &&
    decide (o.2.2.2 = mle (bLam o.1) o.2.1)

theorem finRed_sound (V : Nat) : (finRed V).Sound (scOut V (rowTerms V) (rowOk V)) (finOut V) :=
  Red.step_sound 3 _ _ _ fun o msg b hf hout => by
    match msg, hf with
    | [fa, fb], hf =>
      simp only [finCheck] at hf
      split at hf
      · rename_i hchk
        cases hf
        simp only [finOut, rowOk, Bool.and_eq_true, decide_eq_true_eq] at hout
        obtain ⟨⟨⟨⟨hρ, hpc⟩, hr⟩, hfa⟩, hfb⟩ := hout
        simp only [scOut, rowOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨hρ, hpc⟩, hr⟩, ?_⟩
        rw [hchk, hfa, hfb]
        simp only [rowTerms, evalMle, prodMle, Factor.full, one_mul, mul_one, add_zero]
        rw [mle_eqTab _ _ (by rw [tau_length hρ, hr])]
      · cases hf

/-! ## 7. The composition and its count -/

/-- The skip zerocheck of one region of `2^V` rows: the pinned zero-check, the skip round, the
row rounds and the last check. -/
def skipZerocheck (V : Nat) : Red E Rows (Ctx × List E × E × E) :=
  (pinRed V).comp ((skipRed V).comp ((rowsRed V).comp (finRed V)))

theorem skipZerocheck_sound (V : Nat) : (skipZerocheck V).Sound (relOk V) (finOut V) :=
  Red.comp_sound (pinRed_sound V)
    (Red.comp_sound (skipRed_sound V) (Red.comp_sound (rowsRed_sound V) (finRed_sound V)))

theorem skipZerocheck_N (V : Nat) : (skipZerocheck V).N = (V - min 8 V) + 1 + V := by
  show (V - min 8 V) + (1 + (V + 0)) = _
  omega

theorem skipZerocheck_degSum (V : Nat) :
    degSum (skipZerocheck V).deg 0 (skipZerocheck V).N = (V - min 8 V) + 127 + 3 * V := by
  unfold skipZerocheck
  rw [Red.comp_degSum, Red.comp_degSum, Red.comp_degSum]
  show degSum (fun _ => 1) 0 (V - min 8 V) + (degSum (fun _ => 127) 0 1 +
    (degSum (fun _ => 3) 0 V + degSum (fun _ => 0) 0 0)) = _
  rw [degSum_const, degSum_const, degSum_const, degSum_const]
  omega

/-- **The skip zerocheck, counted.** Rows `t` of `2^V` rows that do not satisfy
`A ∧ B = C` on every bit (`relOk V t = false`), against any prover strategy `P`: among the
`|S|^N` challenge tuples drawn from a duplicate-free list `S` of field elements
(`N = (V - d) + 1 + V`, `d = min 8 V`), the fraction on which the receiver accepts and is left
with true claims (`finOut`: `fa`, `fb` the extensions of the rows' polynomials at `(λ, r)` and
`pc = P_c(λ)`) is at most `((V - d) + 127 + 3 V) / |S|`.

Hypotheses: `hS` is discharged by the caller's choice of challenge set (all of `E`, `2^320`
elements, for the drawn coordinates, `λ` and the row rounds); `ht` is the case the count is
about. Not covered here: the caller's reductions of `fa`, `fb` and `pc` to the committed table
(the slot weights and the positions sum-check of `dsig_slab::arx`), several regions with the
scalars of `region_scalars`, the Fiat–Shamir transcript, and the hiding mode. -/
theorem skipZerocheck_count (V : Nat) (S : List E) (hS : S.Nodup) (P : Strat E) (t : Rows)
    (ht : relOk V t = false) :
    ((tuples S ((V - min 8 V) + 1 + V)).filter ((skipZerocheck V).accepts (finOut V) P t)).length *
        S.length ≤ ((V - min 8 V) + 127 + 3 * V) * S.length ^ ((V - min 8 V) + 1 + V) := by
  have h := Red.count (skipZerocheck_sound V) S hS P t ht
  rwa [skipZerocheck_degSum, skipZerocheck_N] at h

#assert_std_axioms sound_mono nodes_distinct dotW_node dotW_poly PabPoly_length PabPoly_eval
  relOk_of_pinTabs sum_split mle_pinTabs pinRed_sound skip_flip skipRed_sound rowsRed_sound
  finRed_sound skipZerocheck_sound skipZerocheck_degSum skipZerocheck_count

end Dsig.Compiler.ArxSkipSound
