-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.HotwireWindow

/-!
# The terms of Hotwire's row sum-check

`Rows` in `dsig-slab/src/hotwire_link.rs` runs one sum-check over the rows of a table of one-hot
chunks, `Σ_g Σ_term weight_term(g) · body_term(forms_term(g)) = target`. A `Linear` form is a
coefficient per stored indicator of one chunk (`lin`, `linF`); the prover applies it to a packed
row and the verifier to the row's opened bit columns, and `Reads` is the one fact both uses share.

Each `Body` is laid out here as a sum of products of such forms, with its value on any row:

* `directT` (`shifted(0, x)`, `Body::Direct`): the product of `⟨eq(x_i, ·), e_i⟩`, which is
  `HotwireCarry.phi ws es 0 x` (`evalWith_directT`).
* `chainT` (`shifted(l, x)`, `Body::Carry`): entry `[0][0]` of the product of the carry matrices
  `Λ_i[a][b]`, a sum over the carries between the chunks; it is `phi ws es l x`
  (`evalWith_carryT`). `carryFold` is the Rust's fold of the starting row `[1, 0]`.
* `overflowT` (`overflow(l)`, `Body::Overflow`): the scan `g_i + p_i · carry`, which is
  `HotwireCarry.overflow ws es l` (`evalWith_overflowT`).
* `addrT` (`byte_address`, `Body::Address`): the sum of the chunks' address forms; on a one-hot
  row it is the bits of the base against the claim's bit weights (`addrV_base`).
* `mirrorT` (`mirror`, `Body::Mirror`): `Σ_i α_i x_i y_i + Σ_i α_i π(r_i)`, which in
  characteristic 2 is the weighted sum of the chunks' mirror defects (`mirror_val`).

`rterm` multiplies a body by its public weight over the rows. Every term has at most one more
factor than the chunks, or three (`Rows::degree`). `rows_sumcheck` is the last stage of both
verifiers: a wrong claimed sum passes the rounds and the final check on at most `degree · n` of
`|S|^n` points.
-/

namespace Dsig.Piop.HotwireRows

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.PointerLink CommRingOps LawfulCommRing
open Dsig.Piop.Twist.Shared (prodWith evalWith mulF TLen TFull)
open Dsig.Piop.TwistPorts (Digit chainEntry)
open Dsig.Piop.HotwireCarry

/-! ## Linear forms of one row -/

section Forms

variable {R : Type} [LawfulCommRing R]

/-- `Linear`: a coefficient per stored indicator of one chunk, applied to the chunk `e`. -/
def lin (c e : Nat → R) (n : Nat) : R := sumTo (fun v => mul (c v) (e v)) n

/-- The same form over the rows of the table: `E i g v` is entry `v` of chunk `i` on row `g`. -/
def linF (E : Nat → Nat → Nat → R) (i : Nat) (c : Nat → R) (n : Nat) : Factor R :=
  Factor.full (fun g => lin c (E i g) n)

/-- An evaluation of the factors that reads every form on the chunk vectors `es`. -/
abbrev Reads (E : Nat → Nat → Nat → R) (φ : Factor R → R) (es : Nat → Nat → R) : Prop :=
  ∀ (i : Nat) (c : Nat → R) (n : Nat), φ (linF E i c n) = lin c (es i) n

/-- The chunks of row `g`. -/
def rowOf (E : Nat → Nat → Nat → R) (g : Nat) : Nat → Nat → R := fun i v => E i g v

/-- The bit columns of a row at the point `z`: `RowProof::bits` when the openings are true. -/
def opened (E : Nat → Nat → Nat → R) (z : List R) : Nat → Nat → R :=
  fun i v => mle (fun g => E i g v) z

/-- `Linear::packed`: the prover's use, on a row. -/
theorem reads_row (E : Nat → Nat → Nat → R) (g : Nat) :
    Reads E (fun f => f.tab g) (rowOf E g) := fun _ _ _ => rfl

/-- `Linear::opened`: the verifier's use, on the opened columns. -/
theorem reads_open (E : Nat → Nat → Nat → R) (z : List R) :
    Reads E (fun f => mle f.tab z) (opened E z) := by
  intro i c n
  show mle (fun g => sumTo (fun v => mul (c v) (E i g v)) n) z
    = sumTo (fun v => mul (c v) (mle (fun g => E i g v) z)) n
  rw [mle_sumTo (fun v g => mul (c v) (E i g v)) z n]
  exact sumTo_congr n (fun v _ => mle_scale _ _ _)

theorem shift0 (es : Nat → Nat → R) : (fun i => es (0 + i)) = es :=
  funext (fun i => congrArg es (Nat.zero_add i))

theorem lin_eq_mle (x : List R) (e : Nat → R) : lin (eqTab x) e (2 ^ x.length) = mle e x :=
  sum_eq_mul_eq_mle x e

/-- A form on a one-hot chunk reads its coefficient at the hot entry. -/
theorem lin_single (c e : Nat → R) (a n : Nat) (ha : a < n)
    (he : ∀ v, v < n → e v = Shared.ind a v) : lin c e n = c a := by
  have h1 : sumTo (fun v => mul (c v) (e v)) n = sumTo (fun v => mul (c v) (Shared.ind a v)) n :=
    sumTo_congr n (fun v hv => by
      show mul (c v) (e v) = mul (c v) (Shared.ind a v)
      rw [he v hv])
  have h2 : sumTo (fun v => mul (c v) (Shared.ind (R := R) a v)) n = mul (c a) (Shared.ind a a) :=
    Shared.sumTo_single _ a (fun v hv => by
      show mul (c v) (if v = a then one else zero) = zero
      rw [ite_eq_right hv, LawfulCommRing.mul_zero]) n ha
  show sumTo (fun v => mul (c v) (e v)) n = c a
  rw [h1, h2]
  show mul (c a) (if a = a then one else zero) = c a
  rw [ite_eq_left rfl, mul_one]

end Forms

/-! ## Terms with one more factor, and their sums -/

section Framework

variable {R : Type} [LawfulCommRing R]

/-- One `Term` of `Rows`: a public weight over the rows times a body on the row's forms. -/
def rterm (wt : Nat → R) (body : List (Term R)) : List (Term R) := mulF body (Factor.full wt)

theorem evalTerms_rterm (wt : Nat → R) (body : List (Term R)) (g : Nat) :
    evalTerms (rterm wt body) g = mul (evalWith (fun f => f.tab g) body) (wt g) := by
  rw [Shared.evalTerms_eq]
  exact Shared.evalWith_mulF _ _ _

theorem evalMle_rterm (wt : Nat → R) (body : List (Term R)) (z : List R) :
    evalMle (rterm wt body) z = mul (evalWith (fun f => mle f.tab z) body) (mle wt z) := by
  rw [Shared.evalMle_eq]
  exact Shared.evalWith_mulF _ _ _

theorem evalMle_append (ts ts' : List (Term R)) (z : List R) :
    evalMle (ts ++ ts') z = add (evalMle ts z) (evalMle ts' z) := by
  rw [Shared.evalMle_eq, Shared.evalMle_eq, Shared.evalMle_eq, Shared.evalWith_append]

theorem cubeSum_append (ts ts' : List (Term R)) (n : Nat) :
    cubeSum (ts ++ ts') n = add (cubeSum ts n) (cubeSum ts' n) := by
  show sumTo (evalTerms (ts ++ ts')) (2 ^ n) = add (sumTo (evalTerms ts) (2 ^ n)) (sumTo (evalTerms ts') (2 ^ n))
  rw [← sumTo_add]
  exact sumTo_congr _ (fun g _ => by
    show evalTerms (ts ++ ts') g = add (evalTerms ts g) (evalTerms ts' g)
    rw [Shared.evalTerms_eq, Shared.evalTerms_eq, Shared.evalTerms_eq, Shared.evalWith_append])

/-- `Σ_g F(g) · wt(g)` over the cube of `n` row variables. -/
def rowSum (n : Nat) (F wt : Nat → R) : R := sumTo (fun g => mul (F g) (wt g)) (2 ^ n)

theorem cubeSum_rterm (wt : Nat → R) (body : List (Term R)) (n : Nat) (V : Nat → R)
    (hV : ∀ g, evalWith (fun f => f.tab g) body = V g) :
    cubeSum (rterm wt body) n = rowSum n V wt :=
  sumTo_congr _ (fun g _ => by
    show evalTerms (rterm wt body) g = mul (V g) (wt g)
    rw [evalTerms_rterm, hV g])

theorem rowSum_congr (n : Nat) {F G : Nat → R} (wt : Nat → R) (h : ∀ g, F g = G g) :
    rowSum n F wt = rowSum n G wt :=
  sumTo_congr _ (fun g _ => by
    show mul (F g) (wt g) = mul (G g) (wt g)
    rw [h g])

theorem rowSum_add (n : Nat) (F a b : Nat → R) :
    rowSum n F (fun g => add (a g) (b g)) = add (rowSum n F a) (rowSum n F b) := by
  show sumTo (fun g => mul (F g) (add (a g) (b g))) (2 ^ n)
    = add (sumTo (fun g => mul (F g) (a g)) (2 ^ n)) (sumTo (fun g => mul (F g) (b g)) (2 ^ n))
  rw [← sumTo_add]
  exact sumTo_congr _ (fun g _ => left_distrib _ _ _)

theorem rowSum_zero (n : Nat) (F : Nat → R) : rowSum n F (fun _ => zero) = zero :=
  sumTo_eq_zero _ (fun g _ => LawfulCommRing.mul_zero (F g))

theorem rowSum_sum (n : Nat) (F c : Nat → R) (p : Nat → Nat → R) (M : Nat) :
    rowSum n F (fun g => sumTo (fun k => mul (c k) (p k g)) M)
      = sumTo (fun k => mul (c k) (rowSum n F (p k))) M := by
  have h1 : ∀ g, mul (F g) (sumTo (fun k => mul (c k) (p k g)) M)
      = sumTo (fun k => mul (c k) (mul (F g) (p k g))) M := fun g => by
    rw [← Shared.sumTo_scale]
    exact sumTo_congr _ (fun k _ => by
      show mul (F g) (mul (c k) (p k g)) = mul (c k) (mul (F g) (p k g))
      field_alg)
  have h2 : ∀ k, mul (c k) (sumTo (fun g => mul (F g) (p k g)) (2 ^ n))
      = sumTo (fun g => mul (c k) (mul (F g) (p k g))) (2 ^ n) :=
    fun k => (Shared.sumTo_scale _ _ _).symm
  show sumTo (fun g => mul (F g) (sumTo (fun k => mul (c k) (p k g)) M)) (2 ^ n)
    = sumTo (fun k => mul (c k) (sumTo (fun g => mul (F g) (p k g)) (2 ^ n))) M
  rw [sumTo_congr _ (fun g _ => h1 g), sumTo_congr _ (fun k _ => h2 k)]
  exact Shared.sumTo_swap (fun g k => mul (c k) (mul (F g) (p k g))) (2 ^ n) M

theorem sumTo_mul_sub (c f g : Nat → R) (n : Nat) :
    sumTo (fun k => mul (c k) (sub (f k) (g k))) n
      = sub (sumTo (fun k => mul (c k) (f k)) n) (sumTo (fun k => mul (c k) (g k)) n) := by
  rw [← pl_sumTo_sub]
  exact sumTo_congr _ (fun k _ => LawfulCommRing.mul_sub _ _ _)

theorem tfull_single (c : R) (fs : List (Factor R)) (h : ∀ f, f ∈ fs → f.dep = fun _ => true) :
    TFull [(c, fs)] := by
  intro t ht f hf
  rw [List.mem_singleton.mp ht] at hf
  exact h f hf

theorem tlen_single (K : Nat) (c : R) (fs : List (Factor R)) (h : fs.length ≤ K) :
    TLen K [(c, fs)] := by
  intro t ht
  rw [List.mem_singleton.mp ht]
  exact h

theorem tfull_rterm {body : List (Term R)} (h : TFull body) (wt : Nat → R) :
    TFull (rterm wt body) := Shared.tfull_mulF h _ rfl

theorem tlen_rterm {K : Nat} {body : List (Term R)} (h : TLen K body) (wt : Nat → R) :
    TLen (K + 1) (rterm wt body) := Shared.tlen_mulF h _

end Framework

/-! ## `shifted(0, x)`: the product of the chunks' forms -/

section Direct

variable {R : Type} [LawfulCommRing R] (E : Nat → Nat → Nat → R)

/-- The forms of `shifted(0, x)`: per chunk, the coefficients `eq_table(x_i)`. -/
def directFs : List Nat → Nat → List R → List (Factor R)
  | [], _, _ => []
  | w :: ws, i0, x => linF E i0 (eqTab (x.take w)) (2 ^ w) :: directFs ws (i0 + 1) (x.drop w)

/-- `Body::Direct` on those forms. -/
def directT (ws : List Nat) (x : List R) : List (Term R) := [(one, directFs E ws 0 x)]

theorem entry_zero_zero (w : Nat) (e f : Nat → R) :
    Digit.entry ⟨w, 0, e, f⟩ 0 0 = lin f e (2 ^ w) := by
  unfold lin Digit.entry
  rw [Shared.vsum_eq_sumTo]
  apply sumTo_congr
  intro v hv
  have hv' : v < 2 ^ w := hv
  show (if v / 2 ^ w = 0 then mul (e v) (f (v % 2 ^ w)) else zero) = mul (f v) (e v)
  rw [ite_eq_left (Nat.div_eq_of_lt hv'), Nat.mod_eq_of_lt hv', mul_comm]

theorem entry_zero_one (w : Nat) (e f : Nat → R) : Digit.entry ⟨w, 0, e, f⟩ 0 1 = zero := by
  unfold Digit.entry
  apply TwistPorts.vsum_zero_of
  intro v hv
  have hv' : v < 2 ^ w := hv
  have hne : ¬ v / 2 ^ w = 1 := by rw [Nat.div_eq_of_lt hv']; decide
  show (if v / 2 ^ w = 1 then mul (e v) (f (v % 2 ^ w)) else zero) = zero
  rw [ite_eq_right hne]

theorem digits_zero : ∀ (ws : List Nat) (i : Nat), digits ws 0 i = 0
  | [], _ => rfl
  | w :: _, 0 => Nat.zero_mod _
  | w :: ws, i + 1 => by
    show digits ws (0 / 2 ^ w) i = 0
    rw [Nat.zero_div]
    exact digits_zero ws i

variable {E}

theorem prodWith_directFs {φ : Factor R → R} {es : Nat → Nat → R} (hφ : Reads E φ es) :
    ∀ (ws : List Nat) (i0 : Nat) (x : List R),
    prodWith φ (directFs E ws i0 x)
      = chainEntry (Shared.digsX ws (fun _ => 0) (fun i => es (i0 + i)) x) 0 0
  | [], _, _ => by
    show (one : R) = (if 0 = 0 then one else zero)
    rw [ite_eq_left rfl]
  | w :: ws, i0, x => by
    have ih := prodWith_directFs hφ ws (i0 + 1) (x.drop w)
    have hsh : (fun i => es (i0 + 1 + i)) = fun i => es (i0 + (i + 1)) :=
      funext (fun i => congrArg es (by omega))
    rw [hsh] at ih
    show mul (φ (linF E i0 (eqTab (x.take w)) (2 ^ w))) (prodWith φ (directFs E ws (i0 + 1) (x.drop w)))
      = add (mul (Digit.entry ⟨w, 0, es i0, eqTab (x.take w)⟩ 0 0)
            (chainEntry (Shared.digsX ws (fun _ => 0) (fun i => es (i0 + (i + 1))) (x.drop w)) 0 0))
          (mul (Digit.entry ⟨w, 0, es i0, eqTab (x.take w)⟩ 0 1)
            (chainEntry (Shared.digsX ws (fun _ => 0) (fun i => es (i0 + (i + 1))) (x.drop w)) 1 0))
    rw [hφ i0 (eqTab (x.take w)) (2 ^ w), ih, entry_zero_zero, entry_zero_one,
      LawfulCommRing.zero_mul, add_zero]

/-- **`shifted(0, x)` is `phi` at offset zero**, on any row: no carry can be generated. -/
theorem evalWith_directT {φ : Factor R → R} {es : Nat → Nat → R} (hφ : Reads E φ es)
    (ws : List Nat) (x : List R) : evalWith φ (directT E ws x) = phi ws es 0 x := by
  show add (mul one (prodWith φ (directFs E ws 0 x))) zero
    = chainEntry (Shared.digsX ws (digits ws 0) es x) 0 0
  rw [prodWith_directFs hφ, shift0 es, show digits ws 0 = fun _ => 0 from funext (digits_zero ws),
    one_mul, add_zero]

theorem directFs_length : ∀ (ws : List Nat) (i0 : Nat) (x : List R),
    (directFs E ws i0 x).length = ws.length
  | [], _, _ => rfl
  | w :: ws, i0, x => by
    show (directFs E ws (i0 + 1) (x.drop w)).length + 1 = ws.length + 1
    rw [directFs_length ws]

theorem directFs_full : ∀ (ws : List Nat) (i0 : Nat) (x : List R) (f : Factor R),
    f ∈ directFs E ws i0 x → f.dep = fun _ => true
  | [], _, _, f, hf => absurd hf List.not_mem_nil
  | w :: ws, i0, x, f, hf => by
    have hf' : f ∈ linF E i0 (eqTab (x.take w)) (2 ^ w) :: directFs E ws (i0 + 1) (x.drop w) := hf
    rcases List.mem_cons.mp hf' with rfl | h
    · rfl
    · exact directFs_full ws (i0 + 1) (x.drop w) f h

theorem tfull_directT (ws : List Nat) (x : List R) : TFull (directT E ws x) :=
  tfull_single _ _ (directFs_full ws 0 x)

theorem tlen_directT (ws : List Nat) (x : List R) : TLen ws.length (directT E ws x) :=
  tlen_single _ _ _ (Nat.le_of_eq (directFs_length ws 0 x))

end Direct

/-! ## `shifted(l, x)`: the carry chain -/

section Carry

variable {R : Type} [LawfulCommRing R] (E : Nat → Nat → Nat → R)

/-- `Linear::new(first, radix, |v| if sum / radix == outgoing { eq[sum % radix] } else { ZERO })`
with `sum = v + digit + incoming`: the coefficients of `Λ[a][b]`. -/
def entC (w l : Nat) (f : Nat → R) (a b : Nat) : Nat → R :=
  fun v => if (v + l + a) / 2 ^ w = b then f ((v + l + a) % 2 ^ w) else zero

theorem lin_entC (w l : Nat) (f e : Nat → R) (a b : Nat) :
    lin (entC w l f a b) e (2 ^ w) = Digit.entry ⟨w, l, e, f⟩ a b := by
  unfold lin Digit.entry
  rw [Shared.vsum_eq_sumTo]
  apply sumTo_congr
  intro v _
  show mul (if (v + l + a) / 2 ^ w = b then f ((v + l + a) % 2 ^ w) else zero) (e v)
    = (if (v + l + a) / 2 ^ w = b then mul (e v) (f ((v + l + a) % 2 ^ w)) else zero)
  by_cases h : (v + l + a) / 2 ^ w = b
  · rw [ite_eq_left h, ite_eq_left h, mul_comm]
  · rw [ite_eq_right h, ite_eq_right h, LawfulCommRing.zero_mul]

/-- Entry `[c][b]` of the product of the chunks' carry matrices, as a sum over the carries
between them of products of one form per chunk. -/
def chainT : List Nat → (Nat → Nat) → Nat → List R → Nat → Nat → List (Term R)
  | [], _, _, _, c, b => if c = b then [(one, [])] else []
  | w :: ws, ls, i0, x, c, b =>
    mulF (chainT ws (fun i => ls (i + 1)) (i0 + 1) (x.drop w) 0 b)
        (linF E i0 (entC w (ls 0) (eqTab (x.take w)) c 0) (2 ^ w))
      ++ mulF (chainT ws (fun i => ls (i + 1)) (i0 + 1) (x.drop w) 1 b)
        (linF E i0 (entC w (ls 0) (eqTab (x.take w)) c 1) (2 ^ w))

variable {E}

theorem evalWith_chainT {φ : Factor R → R} {es : Nat → Nat → R} (hφ : Reads E φ es) :
    ∀ (ws : List Nat) (ls : Nat → Nat) (i0 : Nat) (x : List R) (c b : Nat),
    evalWith φ (chainT E ws ls i0 x c b)
      = chainEntry (Shared.digsX ws ls (fun i => es (i0 + i)) x) c b
  | [], _, _, _, c, b => by
    show evalWith φ (if c = b then [(one, [])] else []) = (if c = b then one else zero)
    by_cases h : c = b
    · rw [ite_eq_left h, ite_eq_left h]
      show add (mul one one) zero = (one : R)
      rw [mul_one, add_zero]
    · rw [ite_eq_right h, ite_eq_right h]
      rfl
  | w :: ws, ls, i0, x, c, b => by
    have ih := fun c' => evalWith_chainT hφ ws (fun i => ls (i + 1)) (i0 + 1) (x.drop w) c' b
    have hsh : (fun i => es (i0 + 1 + i)) = fun i => es (i0 + (i + 1)) :=
      funext (fun i => congrArg es (by omega))
    rw [hsh] at ih
    show evalWith φ (mulF (chainT E ws (fun i => ls (i + 1)) (i0 + 1) (x.drop w) 0 b)
          (linF E i0 (entC w (ls 0) (eqTab (x.take w)) c 0) (2 ^ w))
        ++ mulF (chainT E ws (fun i => ls (i + 1)) (i0 + 1) (x.drop w) 1 b)
          (linF E i0 (entC w (ls 0) (eqTab (x.take w)) c 1) (2 ^ w)))
      = add (mul (Digit.entry ⟨w, ls 0, es i0, eqTab (x.take w)⟩ c 0)
            (chainEntry (Shared.digsX ws (fun i => ls (i + 1)) (fun i => es (i0 + (i + 1))) (x.drop w)) 0 b))
          (mul (Digit.entry ⟨w, ls 0, es i0, eqTab (x.take w)⟩ c 1)
            (chainEntry (Shared.digsX ws (fun i => ls (i + 1)) (fun i => es (i0 + (i + 1))) (x.drop w)) 1 b))
    rw [Shared.evalWith_append, Shared.evalWith_mulF, Shared.evalWith_mulF, ih 0, ih 1,
      hφ i0 (entC w (ls 0) (eqTab (x.take w)) c 0) (2 ^ w),
      hφ i0 (entC w (ls 0) (eqTab (x.take w)) c 1) (2 ^ w), lin_entC, lin_entC]
    field_alg

/-- **`shifted(l, x)` is `phi`**, on any row. -/
theorem evalWith_carryT {φ : Factor R → R} {es : Nat → Nat → R} (hφ : Reads E φ es)
    (ws : List Nat) (l : Nat) (x : List R) :
    evalWith φ (chainT E ws (digits ws l) 0 x 0 0) = phi ws es l x := by
  show evalWith φ (chainT E ws (digits ws l) 0 x 0 0)
    = chainEntry (Shared.digsX ws (digits ws l) es x) 0 0
  rw [evalWith_chainT hφ, shift0 es]

theorem tfull_chainT : ∀ (ws : List Nat) (ls : Nat → Nat) (i0 : Nat) (x : List R) (c b : Nat),
    TFull (chainT E ws ls i0 x c b)
  | [], _, _, _, c, b => by
    show TFull (if c = b then [(one, [])] else [])
    by_cases h : c = b
    · rw [ite_eq_left h]
      exact tfull_single _ _ (fun f hf => absurd hf List.not_mem_nil)
    · rw [ite_eq_right h]
      intro t ht
      exact absurd ht List.not_mem_nil
  | w :: ws, ls, i0, x, c, b =>
    Shared.tfull_append (Shared.tfull_mulF (tfull_chainT ws _ _ _ 0 b) _ rfl)
      (Shared.tfull_mulF (tfull_chainT ws _ _ _ 1 b) _ rfl)

theorem tlen_chainT : ∀ (ws : List Nat) (ls : Nat → Nat) (i0 : Nat) (x : List R) (c b : Nat),
    TLen ws.length (chainT E ws ls i0 x c b)
  | [], _, _, _, c, b => by
    show TLen 0 (if c = b then [(one, [])] else [])
    by_cases h : c = b
    · rw [ite_eq_left h]
      exact tlen_single _ _ _ (Nat.le_refl 0)
    · rw [ite_eq_right h]
      intro t ht
      exact absurd ht List.not_mem_nil
  | w :: ws, ls, i0, x, c, b =>
    Shared.tlen_append (Shared.tlen_mulF (tlen_chainT ws _ _ _ 0 b) _)
      (Shared.tlen_mulF (tlen_chainT ws _ _ _ 1 b) _)

/-- `Body::Carry`: `row = m.left_mul_vec(row)` over the chunks' matrices. -/
def carryFold : R × R → List (Digit R) → R × R
  | s, [] => s
  | (s0, s1), D :: Ds =>
    carryFold (add (mul s0 (D.entry 0 0)) (mul s1 (D.entry 1 0)),
      add (mul s0 (D.entry 0 1)) (mul s1 (D.entry 1 1))) Ds

theorem carryFold_eq : ∀ (Ds : List (Digit R)) (s0 s1 : R),
    carryFold (s0, s1) Ds
      = (add (mul s0 (chainEntry Ds 0 0)) (mul s1 (chainEntry Ds 1 0)),
         add (mul s0 (chainEntry Ds 0 1)) (mul s1 (chainEntry Ds 1 1)))
  | [], s0, s1 => by
    show (s0, s1) = (add (mul s0 (if 0 = 0 then one else zero)) (mul s1 (if 1 = 0 then one else zero)),
      add (mul s0 (if 0 = 1 then one else zero)) (mul s1 (if 1 = 1 then one else zero)))
    simp only [↓reduceIte, Nat.one_ne_zero, Nat.zero_ne_one, mul_one, LawfulCommRing.mul_zero,
      add_zero, zero_add]
  | D :: Ds, s0, s1 => by
    show carryFold (add (mul s0 (D.entry 0 0)) (mul s1 (D.entry 1 0)),
      add (mul s0 (D.entry 0 1)) (mul s1 (D.entry 1 1))) Ds = _
    rw [carryFold_eq Ds]
    show (_, _) = (add (mul s0 (add (mul (D.entry 0 0) (chainEntry Ds 0 0)) (mul (D.entry 0 1) (chainEntry Ds 1 0))))
        (mul s1 (add (mul (D.entry 1 0) (chainEntry Ds 0 0)) (mul (D.entry 1 1) (chainEntry Ds 1 0)))),
      add (mul s0 (add (mul (D.entry 0 0) (chainEntry Ds 0 1)) (mul (D.entry 0 1) (chainEntry Ds 1 1))))
        (mul s1 (add (mul (D.entry 1 0) (chainEntry Ds 0 1)) (mul (D.entry 1 1) (chainEntry Ds 1 1)))))
    congr 1 <;> field_alg

/-- The Rust's fold from `[ONE, ZERO]`, entry 0, is the chain's `[0][0]` entry. -/
theorem carryFold_fst (Ds : List (Digit R)) : (carryFold (one, zero) Ds).1 = chainEntry Ds 0 0 := by
  rw [carryFold_eq]
  show add (mul one (chainEntry Ds 0 0)) (mul zero (chainEntry Ds 1 0)) = chainEntry Ds 0 0
  rw [one_mul, LawfulCommRing.zero_mul, add_zero]

end Carry

/-! ## `overflow(l)`: generate and propagate -/

section Overflow

variable {R : Type} [LawfulCommRing R] (E : Nat → Nat → Nat → R)

/-- `Linear::new(first, radix, |v| F::from_bit(v + digit >= radix))`. -/
def genC (w u : Nat) : Nat → R := fun v => bitVal (decide (2 ^ w ≤ v + u))

/-- `Linear::new(first, radix, |v| F::from_bit(v + digit + 1 == radix))`. -/
def propC (w u : Nat) : Nat → R := fun v => bitVal (decide (v + u + 1 = 2 ^ w))

theorem lin_genC (w u : Nat) (e : Nat → R) : lin (genC w u) e (2 ^ w) = generate w u e :=
  sumTo_congr _ (fun v _ => bitVal_mul_ite (2 ^ w ≤ v + u) (e v))

theorem lin_propC (w u : Nat) (e : Nat → R) : lin (propC w u) e (2 ^ w) = propagate w u e :=
  sumTo_congr _ (fun v _ => bitVal_mul_ite (v + u + 1 = 2 ^ w) (e v))

/-- The scan `carry ← g_i + p_i · carry` as terms, low chunk first. -/
def scanT : List Nat → (Nat → Nat) → Nat → List (Term R) → List (Term R)
  | [], _, _, acc => acc
  | w :: ws, ls, i0, acc =>
    scanT ws (fun i => ls (i + 1)) (i0 + 1)
      ((one, [linF E i0 (genC w (ls 0)) (2 ^ w)]) :: mulF acc (linF E i0 (propC w (ls 0)) (2 ^ w)))

/-- `Body::Overflow`: `values.chunks_exact(2).fold(ZERO, |carry, gp| gp[0] + gp[1] * carry)`, from
any carry. -/
def scanV : List Nat → (Nat → Nat) → (Nat → Nat → R) → R → R
  | [], _, _, k => k
  | w :: ws, ls, es, k => scanV ws (fun i => ls (i + 1)) (fun i => es (i + 1)) (step w (ls 0) (es 0) k)

/-- `overflow(l)` with its body. -/
def overflowT (ws : List Nat) (l : Nat) : List (Term R) := scanT E ws (digits ws l) 0 []

variable {E}

theorem evalWith_scanT {φ : Factor R → R} {es : Nat → Nat → R} (hφ : Reads E φ es) :
    ∀ (ws : List Nat) (ls : Nat → Nat) (i0 : Nat) (acc : List (Term R)),
    evalWith φ (scanT E ws ls i0 acc) = scanV ws ls (fun i => es (i0 + i)) (evalWith φ acc)
  | [], _, _, _ => rfl
  | w :: ws, ls, i0, acc => by
    have ih := evalWith_scanT hφ ws (fun i => ls (i + 1)) (i0 + 1)
      ((one, [linF E i0 (genC w (ls 0)) (2 ^ w)]) :: mulF acc (linF E i0 (propC w (ls 0)) (2 ^ w)))
    have hsh : (fun i => es (i0 + 1 + i)) = fun i => es (i0 + (i + 1)) :=
      funext (fun i => congrArg es (by omega))
    rw [hsh] at ih
    show evalWith φ (scanT E ws (fun i => ls (i + 1)) (i0 + 1)
        ((one, [linF E i0 (genC w (ls 0)) (2 ^ w)]) :: mulF acc (linF E i0 (propC w (ls 0)) (2 ^ w))))
      = scanV ws (fun i => ls (i + 1)) (fun i => es (i0 + (i + 1))) (step w (ls 0) (es i0) (evalWith φ acc))
    rw [ih]
    congr 1
    show add (mul one (mul (φ (linF E i0 (genC w (ls 0)) (2 ^ w))) one))
        (evalWith φ (mulF acc (linF E i0 (propC w (ls 0)) (2 ^ w))))
      = add (generate w (ls 0) (es i0)) (mul (propagate w (ls 0) (es i0)) (evalWith φ acc))
    rw [Shared.evalWith_mulF, hφ i0 (genC w (ls 0)) (2 ^ w), hφ i0 (propC w (ls 0)) (2 ^ w),
      lin_genC, lin_propC]
    field_alg

/-- The Rust's fold over the offset's digits is `HotwireCarry.scan`, for an offset inside the
address space. -/
theorem scanV_eq_scan : ∀ (ws : List Nat) (es : Nat → Nat → R) (l : Nat) (k : R),
    l < 2 ^ ws.sum → scanV ws (digits ws l) es k = scan ws es l k
  | [], es, l, k, hl => by
    have hl0 : l = 0 := by simpa using hl
    subst hl0
    show k = (if 0 = 0 then k else one)
    rw [ite_eq_left rfl]
  | w :: ws, es, l, k, hl => by
    have h : l / 2 ^ w < 2 ^ ws.sum := by
      rw [List.sum_cons, Nat.pow_add, Nat.mul_comm] at hl
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).2 hl
    show scanV ws (digits ws (l / 2 ^ w)) (fun i => es (i + 1)) (step w (l % 2 ^ w) (es 0) k)
      = scan ws (fun i => es (i + 1)) (l / 2 ^ w) (step w (l % 2 ^ w) (es 0) k)
    exact scanV_eq_scan ws (fun i => es (i + 1)) (l / 2 ^ w) _ h

/-- **`overflow(l)` is `HotwireCarry.overflow`**, on any row. -/
theorem evalWith_overflowT {φ : Factor R → R} {es : Nat → Nat → R} (hφ : Reads E φ es)
    (ws : List Nat) (l : Nat) (hl : l < 2 ^ ws.sum) :
    evalWith φ (overflowT E ws l) = overflow ws es l := by
  have e0 : evalWith φ ([] : List (Term R)) = zero := rfl
  show evalWith φ (scanT E ws (digits ws l) 0 []) = scan ws es l zero
  rw [evalWith_scanT hφ, shift0 es, e0, scanV_eq_scan ws es l _ hl]

theorem tfull_scanT : ∀ (ws : List Nat) (ls : Nat → Nat) (i0 : Nat) (acc : List (Term R)),
    TFull acc → TFull (scanT E ws ls i0 acc)
  | [], _, _, _, h => h
  | w :: ws, ls, i0, acc, h =>
    tfull_scanT ws _ (i0 + 1) _ (fun t ht f hf => by
      rcases List.mem_cons.mp ht with rfl | ht'
      · have hf' : f ∈ [linF E i0 (genC w (ls 0)) (2 ^ w)] := hf
        rw [List.mem_singleton.mp hf']
        rfl
      · exact Shared.tfull_mulF h _ rfl t ht' f hf)

theorem tlen_scanT : ∀ (ws : List Nat) (ls : Nat → Nat) (i0 : Nat) (acc : List (Term R)) (j : Nat),
    TLen j acc → TLen (j + ws.length) (scanT E ws ls i0 acc)
  | [], _, _, _, _, h => h
  | w :: ws, ls, i0, acc, j, h => by
    have hstep : TLen (j + 1)
        ((one, [linF E i0 (genC w (ls 0)) (2 ^ w)]) :: mulF acc (linF E i0 (propC w (ls 0)) (2 ^ w))) :=
      fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact Nat.succ_le_succ (Nat.zero_le j)
        · exact Shared.tlen_mulF h _ t ht'
    have := tlen_scanT ws (fun i => ls (i + 1)) (i0 + 1) _ (j + 1) hstep
    rw [List.length_cons, show j + (ws.length + 1) = j + 1 + ws.length by omega]
    exact this

theorem tfull_overflowT (ws : List Nat) (l : Nat) : TFull (overflowT E ws l) :=
  tfull_scanT ws _ 0 [] (fun t ht => absurd ht List.not_mem_nil)

theorem tlen_overflowT (ws : List Nat) (l : Nat) : TLen ws.length (overflowT E ws l) := by
  have := tlen_scanT (E := E) ws (digits ws l) 0 [] 0 (fun t ht => absurd ht List.not_mem_nil)
  rwa [Nat.zero_add] at this

end Overflow

/-! ## `byte_address`: the bits of the base -/

section Address

variable {R : Type} [LawfulCommRing R] (E : Nat → Nat → Nat → R)

/-- `Linear::new(first, radix, |v| Σ_{b : v bit b} weights[3 + shift + b])`, `weights` the `eq`
table of the claim's six bit coordinates. -/
def addrC (pt : List R) (sh w : Nat) : Nat → R :=
  fun v => sumTo (fun b => if v.testBit b = true then eqTab pt (3 + sh + b) else zero) w

/-- `Body::Address` on one form per chunk. -/
def addrT (pt : List R) : List Nat → Nat → Nat → List (Term R)
  | [], _, _ => []
  | w :: ws, i0, sh => (one, [linF E i0 (addrC pt sh w) (2 ^ w)]) :: addrT pt ws (i0 + 1) (sh + w)

/-- The sum of the address forms on a row. -/
def addrV (pt : List R) : List Nat → Nat → (Nat → Nat → R) → R
  | [], _, _ => zero
  | w :: ws, sh, es =>
    add (lin (addrC pt sh w) (es 0) (2 ^ w)) (addrV pt ws (sh + w) (fun i => es (i + 1)))

variable {E}

theorem evalWith_addrT {φ : Factor R → R} {es : Nat → Nat → R} (hφ : Reads E φ es) (pt : List R) :
    ∀ (ws : List Nat) (i0 sh : Nat),
    evalWith φ (addrT E pt ws i0 sh) = addrV pt ws sh (fun i => es (i0 + i))
  | [], _, _ => rfl
  | w :: ws, i0, sh => by
    have ih := evalWith_addrT hφ pt ws (i0 + 1) (sh + w)
    have hsh : (fun i => es (i0 + 1 + i)) = fun i => es (i0 + (i + 1)) :=
      funext (fun i => congrArg es (by omega))
    rw [hsh] at ih
    show add (mul one (mul (φ (linF E i0 (addrC pt sh w) (2 ^ w))) one))
        (evalWith φ (addrT E pt ws (i0 + 1) (sh + w)))
      = add (lin (addrC pt sh w) (es i0) (2 ^ w)) (addrV pt ws (sh + w) (fun i => es (i0 + (i + 1))))
    rw [ih, hφ i0 (addrC pt sh w) (2 ^ w), mul_one, one_mul]

/-- **On a one-hot row the address forms read the bits of the base**: bit `t` of the word index
weighs `eq(pt, 3 + sh + t)`, the bit `3 + t` of the byte address when `sh = 0`. -/
theorem addrV_base (pt : List R) : ∀ (ws : List Nat) (sh : Nat) (es : Nat → Nat → R)
    (as : Nat → Nat), Base ws es as →
    addrV pt ws sh es = sumTo (fun t =>
      if (Shared.baseOf ws as).testBit t = true then eqTab pt (3 + sh + t) else zero) ws.sum
  | [], _, _, _, _ => rfl
  | w :: ws, sh, es, as, h => by
    have h0 := h 0 (Nat.succ_pos _)
    have h0a : as 0 < 2 ^ w := h0.1
    have h0e : ∀ v, v < 2 ^ w → es 0 v = Shared.ind (as 0) v := h0.2
    have ht : Base ws (fun i => es (i + 1)) (fun i => as (i + 1)) :=
      fun i hi => h (i + 1) (Nat.succ_lt_succ hi)
    have ih := addrV_base pt ws (sh + w) (fun i => es (i + 1)) (fun i => as (i + 1)) ht
    have hlow : ∀ t, t < w →
        (as 0 + 2 ^ w * Shared.baseOf ws (fun i => as (i + 1))).testBit t = (as 0).testBit t :=
      fun t ht' => by
        rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ h0a, ite_eq_left ht']
    have hhigh : ∀ t, (as 0 + 2 ^ w * Shared.baseOf ws (fun i => as (i + 1))).testBit (w + t)
        = (Shared.baseOf ws (fun i => as (i + 1))).testBit t :=
      fun t => by
        rw [Nat.add_comm (as 0), Nat.testBit_two_pow_mul_add _ h0a,
          ite_eq_right (by omega), Nat.add_sub_cancel_left]
    show add (lin (addrC pt sh w) (es 0) (2 ^ w)) (addrV pt ws (sh + w) (fun i => es (i + 1)))
      = sumTo (fun t => if (as 0 + 2 ^ w * Shared.baseOf ws (fun i => as (i + 1))).testBit t = true
          then eqTab pt (3 + sh + t) else zero) (w + ws.sum)
    rw [ih, lin_single _ _ (as 0) _ h0a h0e, Shared.sumTo_split]
    congr 1
    · exact sumTo_congr _ (fun t ht' => by
        show (if (as 0).testBit t = true then eqTab pt (3 + sh + t) else zero)
          = if (as 0 + 2 ^ w * Shared.baseOf ws (fun i => as (i + 1))).testBit t = true
              then eqTab pt (3 + sh + t) else zero
        rw [hlow t ht'])
    · exact sumTo_congr _ (fun t _ => by
        show (if (Shared.baseOf ws (fun i => as (i + 1))).testBit t = true
            then eqTab pt (3 + (sh + w) + t) else zero)
          = if (as 0 + 2 ^ w * Shared.baseOf ws (fun i => as (i + 1))).testBit (w + t) = true
              then eqTab pt (3 + sh + (w + t)) else zero
        rw [hhigh t, show 3 + sh + (w + t) = 3 + (sh + w) + t by omega])

theorem tfull_addrT (pt : List R) : ∀ (ws : List Nat) (i0 sh : Nat), TFull (addrT E pt ws i0 sh)
  | [], _, _ => fun t ht => absurd ht List.not_mem_nil
  | w :: ws, i0, sh => fun t ht f hf => by
    rcases List.mem_cons.mp ht with rfl | ht'
    · have hf' : f ∈ [linF E i0 (addrC pt sh w) (2 ^ w)] := hf
      rw [List.mem_singleton.mp hf']
      rfl
    · exact tfull_addrT pt ws (i0 + 1) (sh + w) t ht' f hf

theorem tlen_addrT (pt : List R) : ∀ (ws : List Nat) (i0 sh : Nat), TLen 1 (addrT E pt ws i0 sh)
  | [], _, _ => fun t ht => absurd ht List.not_mem_nil
  | w :: ws, i0, sh => fun t ht => by
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact Nat.le_refl 1
    · exact tlen_addrT pt ws (i0 + 1) (sh + w) t ht'

end Address

/-! ## `mirror`: one product per chunk and the public target -/

section Mirror

/-- The first address bit of chunk `i` (`Digits::chunks`). -/
def shiftOf (ws : List Nat) (i : Nat) : Nat := (ws.take i).sum

theorem shiftOf_le : ∀ (ws : List Nat) (i : Nat), i < ws.length →
    shiftOf ws i + ws.getD i 0 ≤ ws.sum
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | w :: ws, 0, _ => by
    show 0 + w ≤ w + ws.sum
    omega
  | w :: ws, i + 1, h => by
    have := shiftOf_le ws i (Nat.lt_of_succ_lt_succ h)
    show w + shiftOf ws i + ws.getD i 0 ≤ w + ws.sum
    omega

/-- The widest chunk. -/
def wmax (ws : List Nat) : Nat := ws.foldr max 0

theorem getD_le_wmax : ∀ (ws : List Nat) (i : Nat), i < ws.length → ws.getD i 0 ≤ wmax ws
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | w :: ws, 0, _ => Nat.le_max_left w (wmax ws)
  | w :: ws, i + 1, h =>
    Nat.le_trans (getD_le_wmax ws i (Nat.lt_of_succ_lt_succ h)) (Nat.le_max_right w (wmax ws))

variable {R : Type} [LawfulIntegralDomain R]

/-- The coordinates of chunk `i` in the index point. -/
def slice (ws : List Nat) (r : List R) (i : Nat) : List R :=
  (r.drop (shiftOf ws i)).take (ws.getD i 0)

theorem slice_length (ws : List Nat) (r : List R) (hr : r.length = ws.sum) (i : Nat)
    (hi : i < ws.length) : (slice ws r i).length = ws.getD i 0 := by
  have := shiftOf_le ws i hi
  show ((r.drop (shiftOf ws i)).take (ws.getD i 0)).length = ws.getD i 0
  rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]

/-- `mirror_tables`: the `eq` table read backwards. -/
def revC (x : List R) : Nat → R := fun v => eqTab x (2 ^ x.length - 1 - v)

theorem lin_rev_eq_mle (h2 : Char2 R) (x : List R) (e : Nat → R) :
    lin (revC x) e (2 ^ x.length) = mle e (mirrorPt x) := by
  rw [MirrorOneHot.mirrorPt_char2 h2, ← sum_eq_mul_eq_mle, List.length_map]
  exact sumTo_congr _ (fun v hv => by
    show mul (eqTab x (2 ^ x.length - 1 - v)) (e v) = mul (eqTab (x.map (add one)) v) (e v)
    rw [MirrorOneHot.reversed_weights h2 x v hv])

variable (E : Nat → Nat → Nat → R)

/-- `Digits::mirror` with `Body::Mirror { alpha, target }`: a product of the direct and the
reflected form per chunk, and the constant `target = Σ_i α_i π(r_i)`. -/
def mirrorT (ws : List Nat) (r α : List R) : List (Term R) :=
  (List.range ws.length).map (fun i =>
      (α.getD i zero, [linF E i (eqTab (slice ws r i)) (2 ^ ws.getD i 0),
        linF E i (revC (slice ws r i)) (2 ^ ws.getD i 0)]))
    ++ [(sumTo (fun i => mul (α.getD i zero) (piW (slice ws r i))) ws.length, [])]

/-- `mirror_product(alpha, direct, reflected) + target` on a row's forms. -/
def mirrorV (ws : List Nat) (r α : List R) (es : Nat → Nat → R) : R :=
  add (sumTo (fun i => mul (α.getD i zero)
        (mul (lin (eqTab (slice ws r i)) (es i) (2 ^ ws.getD i 0))
          (lin (revC (slice ws r i)) (es i) (2 ^ ws.getD i 0)))) ws.length)
    (sumTo (fun i => mul (α.getD i zero) (piW (slice ws r i))) ws.length)

variable {E}

theorem evalWith_mirrorT {φ : Factor R → R} {es : Nat → Nat → R} (hφ : Reads E φ es)
    (ws : List Nat) (r α : List R) : evalWith φ (mirrorT E ws r α) = mirrorV ws r α es := by
  unfold mirrorT mirrorV
  rw [Shared.evalWith_append, Shared.evalWith_range]
  congr 1
  · apply sumTo_congr
    intro i _
    show mul (α.getD i zero) (mul (φ (linF E i (eqTab (slice ws r i)) (2 ^ ws.getD i 0)))
        (mul (φ (linF E i (revC (slice ws r i)) (2 ^ ws.getD i 0))) one)) = _
    rw [hφ i (eqTab (slice ws r i)) (2 ^ ws.getD i 0), hφ i (revC (slice ws r i)) (2 ^ ws.getD i 0),
      mul_one]
  · show add (mul (sumTo (fun i => mul (α.getD i zero) (piW (slice ws r i))) ws.length) one) zero = _
    rw [mul_one, add_zero]

/-- **The mirror body is the weighted sum of the chunks' mirror defects**, in characteristic 2,
on any row. -/
theorem mirror_val (h2 : Char2 R) (ws : List Nat) (r α : List R) (hr : r.length = ws.sum)
    (es : Nat → Nat → R) :
    mirrorV ws r α es
      = sumTo (fun i => mul (α.getD i zero) (mirrorDefect (es i) (slice ws r i))) ws.length := by
  unfold mirrorV
  rw [← sumTo_add]
  apply sumTo_congr
  intro i hi
  have hl := slice_length ws r hr i hi
  show add (mul (α.getD i zero) (mul (lin (eqTab (slice ws r i)) (es i) (2 ^ ws.getD i 0))
        (lin (revC (slice ws r i)) (es i) (2 ^ ws.getD i 0))))
      (mul (α.getD i zero) (piW (slice ws r i)))
    = mul (α.getD i zero) (sub (mul (mle (es i) (slice ws r i))
        (mle (es i) (mirrorPt (slice ws r i)))) (piW (slice ws r i)))
  rw [← hl, lin_eq_mle, lin_rev_eq_mle h2, sub_char2 h2]
  field_alg

theorem tfull_mirrorT (ws : List Nat) (r α : List R) : TFull (mirrorT E ws r α) :=
  Shared.tfull_append
    (fun t ht f hf => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> rfl)
    (tfull_single _ _ (fun f hf => absurd hf List.not_mem_nil))

theorem tlen_mirrorT (ws : List Nat) (r α : List R) : TLen 2 (mirrorT E ws r α) :=
  Shared.tlen_append
    (fun t ht => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      exact Nat.le_refl 2)
    (tlen_single _ _ _ (Nat.zero_le 2))

/-- The mirror defect of chunk `i` of row `u`, on the first `T` rows. -/
def mirDef (E : Nat → Nat → Nat → R) (ws : List Nat) (T : Nat) (i u : Nat) (r : List R) : R :=
  if u < T then slotDefect E (fun i => ws.getD i 0) (shiftOf ws) i u r else zero

/-- **The mirror term's sum is the batched defect** of the first `T` rows at `τ`, with the
chunk weights `α`: `PointerLink.batchedDefect` of `mirDef`. -/
theorem rowSum_mirror (h2 : Char2 R) (E : Nat → Nat → Nat → R) (ws : List Nat) (T : Nat)
    (r α τ : List R) (hr : r.length = ws.sum) :
    rowSum τ.length (fun g => mirrorV ws r α (rowOf E g)) (winW 0 T (eqTab τ))
      = batchedDefect (mirDef E ws T) ws.length r τ α := by
  have hrow : ∀ g, mul (mirrorV ws r α (rowOf E g)) (winW 0 T (eqTab τ) g)
      = mul (eqTab τ g) (sumTo (fun i => mul (α.getD i zero) (mirDef E ws T i g r)) ws.length) :=
    fun g => by
      rw [mirror_val h2 ws r α hr, winW_zero]
      by_cases hg : g < T
      · rw [ite_eq_left hg, mul_comm]
        congr 1
        exact sumTo_congr _ (fun i _ => by
          show mul (α.getD i zero) (mirrorDefect (E i g) (slice ws r i))
            = mul (α.getD i zero) (if g < T then mirrorDefect (E i g) (slice ws r i) else zero)
          rw [ite_eq_left hg])
      · have hz : sumTo (fun i => mul (α.getD i zero) (mirDef E ws T i g r)) ws.length = zero :=
          sumTo_eq_zero _ (fun i _ => by
            show mul (α.getD i zero) (if g < T then _ else zero) = zero
            rw [ite_eq_right hg, LawfulCommRing.mul_zero])
        rw [ite_eq_right hg, hz, LawfulCommRing.mul_zero, LawfulCommRing.mul_zero]
  show sumTo (fun g => mul (mirrorV ws r α (rowOf E g)) (winW 0 T (eqTab τ) g)) (2 ^ τ.length)
    = linComb zero ((List.range ws.length).map (fun q => mle (fun u => mirDef E ws T q u r) τ)) α
  rw [sumTo_congr _ (fun g _ => hrow g), sum_eq_mul_eq_mle, Wide.linComb_range,
    mle_sumTo (fun i g => mul (α.getD i zero) (mirDef E ws T i g r))]
  exact sumTo_congr _ (fun i _ => mle_scale _ _ _)

end Mirror

/-! ## Counting -/

section Counting

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- An affine form with a nonzero constant or a nonzero coefficient vanishes on at most
`|S|^(n-1)` of the scalar tuples. -/
theorem affine_count (S : List R) (hS : S.Nodup) (as : List R) (a₀ : R)
    (hne : a₀ ≠ zero ∨ ∃ a, a ∈ as ∧ a ≠ zero) :
    ((tuples S as.length).filter (fun gs => decide (linComb a₀ as gs = zero))).length * S.length
      ≤ 1 * S.length ^ as.length := by
  rw [Nat.one_mul]
  by_cases h : ∃ a, a ∈ as ∧ a ≠ zero
  · exact Shared.affine_zero_count S hS as a₀ h
  · have hz : ∀ a, a ∈ as → a = zero :=
      fun a ha => Classical.byContradiction (fun hn => h ⟨a, ha, hn⟩)
    have h0 : a₀ ≠ zero := hne.resolve_right h
    have hnil : (tuples S as.length).filter (fun gs => decide (linComb a₀ as gs = zero)) = [] :=
      List.filter_eq_nil_iff.mpr (fun gs _ hg => h0 (by
        rw [← Shared.linComb_allZero a₀ as gs hz]
        exact of_decide_eq_true hg))
    rw [hnil]
    simp

/-- A stage in which nothing can go wrong. -/
theorem count_none {α : Type} (S : List α) (a : Nat) :
    ((tuples S a).filter (fun _ => false)).length * S.length ≤ 0 * S.length ^ a := by
  rw [List.filter_eq_nil_iff.mpr (fun _ _ h => by simp at h)]
  simp

/-- **The row rounds.** If the claimed sum is wrong, the round checks and the final check
against the terms' extensions pass on at most `deg · n` of `|S|^n` points, whatever the prover
sends. `term` is the verifier's own value at the point, equal to the terms' extensions. -/
theorem rows_sumcheck (S : List R) (hS : S.Nodup) (n deg : Nat) (ts : List (Term R))
    (hfull : TFull ts) (hlen : TLen deg ts) (target : R)
    (hne : sub (cubeSum ts n) target ≠ zero) (Pz : List R → UniPoly R) (term : List R → R)
    (hterm : ∀ z, z.length = n → evalMle ts z = term z) :
    ((tuples S n).filter (fun z => decide
      (scRun Pz (fun _ => deg) [] target z = some (term z)))).length * S.length
      ≤ deg * n * S.length ^ n := by
  have hfalse : target ≠ cubeSum ts n := fun he => hne (by rw [he, LawfulCommRing.sub_self])
  have h := sumcheck_sound_terms S hS n ts (Shared.tfull_valid hfull) (fun _ => deg)
    (fun t ht i => Nat.le_trans (Shared.termDeg_le_len t i) (hlen t ht)) Pz target hfalse
  rw [degSum_const _ deg n 0 (fun _ _ => rfl), Nat.mul_comm n deg] at h
  rwa [List.filter_congr (q := fun z => decide
      (scRun Pz (fun _ => deg) [] target z = some (term z)))
    (fun z hz => by rw [hterm z (tuples_length S n z hz)])] at h

end Counting

#assert_std_axioms reads_row reads_open lin_single evalTerms_rterm evalMle_rterm evalMle_append
  cubeSum_append cubeSum_rterm rowSum_add rowSum_zero rowSum_sum sumTo_mul_sub
#assert_std_axioms evalWith_directT tfull_directT tlen_directT evalWith_chainT evalWith_carryT
  tfull_chainT tlen_chainT carryFold_eq carryFold_fst
#assert_std_axioms evalWith_scanT scanV_eq_scan evalWith_overflowT tfull_overflowT tlen_overflowT
  evalWith_addrT addrV_base tfull_addrT tlen_addrT
#assert_std_axioms shiftOf_le getD_le_wmax slice_length lin_rev_eq_mle evalWith_mirrorT mirror_val
  tfull_mirrorT tlen_mirrorT rowSum_mirror affine_count count_none rows_sumcheck

end Dsig.Piop.HotwireRows
