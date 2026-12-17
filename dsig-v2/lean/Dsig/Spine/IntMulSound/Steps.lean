/-
# `Dsig.Spine.IntMulSound.Steps` — the multiplier's steps up to the bit batching, and the mask

The receiver's steps of `dsig_slab::intmul::IntMulCo` as reductions of
`Dsig.Spine.IntMulSound` (step numbers as in the protocol: root 1, variable-base tree 2, columns
3, Frobenius step 4, base forest 5, linear tree 6, bit batching 7, gather 8, mask 9). The trees
are `Dsig.Spine.IntMulSound.treeRed`; steps 7 and 8 are `Dsig.Spine.IntMulSound.Bits`.

* `rootRed_sound` (step 1): the two root tables, unequal on some row, leave a false tree claim
  at `(r0, y0)` except on `n` values.
* `colRed_sound` (steps 3 and 4, `Cols` a family of leaf columns `sel(b_c, base_c)` whose
  bases square `j_c` times to their product term's base): from the variable-base tree's leaf
  claim to the mask claims `A` (the leaf identity
  `Σ eq(ρ, c) q_c = s_v + 1 + Σ eq(ρ, c) (ŝ_c + 1)`) and `C` (`Q = Σ eq(γ, c) q_c^(2^j_c)`), the
  sent product bases `Âbar_k = Abar_k~(r2)` and the sent `B_k = Σ_{c ∈ k} W_c(r2) b_c~(r2)`
  (`bSum`), through the batching `γ` of the Frobenius images of the columns (`kb`) and the cubic
  sum-check of `Σ_x Σ_c W_c(x) (1 + b_c(x) (Abar(x) + 1))` (`3 n`), whose final check is
  `frobCheck`: `Σ_c W_c(r2) + Σ_k (Âbar_k + 1) B_k`.
* `selLeaf_mle`: the leaves `sel(bit, G)` of the base forest and of the linear tree, with public
  constants `G`, have the extension `1 + Σ_col eq(ρ, col) (G_col + 1) bit_col~(r)`; the
  receiver does not check the leaves: `L = s + 1` goes to the bit batching as a claim.
* `forestBatch_sound` (step 5's batching): sent product bases `Âbar_k`, one of them false,
  leave a false claim on the forest's root layer at `(r2, μ)` except on `κ` values; the forest
  itself is `treeRed` over `n + κ` root variables.
* `maskRed_sound` (step 9, `Mask` the committed mask segment, slot `c` the field element of its
  `2^9` bits): the leaf identity and the twisted mask value, as linear forms in the mask's bits
  against public weights (`maskA_linear`, `maskC_linear`), batched by `η_m` (one value) and
  reduced by the quadratic sum-check over `kb + 9` variables to the mask segment's extension.

The link from these definitions to `verify_in` in `crates/dsig-slab/src/intmul.rs` is by
reading only.
-/
import Dsig.Spine.IntMulSound

namespace Dsig.Spine.IntMulSound

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.BinField (sqIter npow)

/-! ## 1. The root comparison (step 1) -/

section Root

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The root: the variable-base roots `lay LV n kb` and the linear roots `lay LC n kc`, claimed
equal on every row, become at the row point `r0` and the sent `y0` (step `0`) the two tree
claims `y0 = V~(r0)` and `y0 = C~(r0)`. -/
def rootRed (n kb kc : Nat) (LV LC : Nat → R) : Red R Unit ((List R × R) × (List R × R)) :=
  (zeroRed n (fun _ x => sub (lay LV n kb x) (lay LC n kc x)) (fun _ => true)).comp
    (Red.step 0 (fun o msg => some ((o.2, msg.getD 0 zero), (o.2, msg.getD 0 zero)))
      (fun o => true && decide (o.2.length = n)
        && decide (mle (fun x => sub (lay LV n kb x) (lay LC n kc x)) o.2 = zero)))

/-- **The root comparison.** If the two root tables differ on some row, the root leaves a false
tree claim except on at most `n` of the `n` coordinates' values, one per coordinate. -/
theorem rootRed_sound (n kb kc : Nat) (LV LC : Nat → R) :
    (rootRed n kb kc LV LC).Sound
      (fun _ => true && allZero (fun x => sub (lay LV n kb x) (lay LC n kc x)) n)
      (fun cl => treeIn LV n kb cl.1 && treeIn LC n kc cl.2) :=
  Red.comp_sound (zeroRed_sound n _ _) (Red.step_sound 0 _ _ _ fun o msg b hb hout => by
    cases hb
    simp only [treeIn, Bool.and_eq_true, decide_eq_true_eq] at hout
    simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hout.1.1, ?_⟩
    rw [mle_sub, ← hout.1.2, ← hout.2.2, LawfulCommRing.sub_self])

theorem rootRed_degSum (n kb kc : Nat) (LV LC : Nat → R) :
    degSum (rootRed n kb kc LV LC).deg 0 (rootRed n kb kc LV LC).N = n := by
  simp only [rootRed, Red.comp_degSum]
  show degSum (fun _ => 1) 0 n + degSum _ 0 0 = n
  rw [degSum_const _ 1 n 0 (fun _ _ => rfl), Nat.mul_one]
  rfl

theorem allZero_false_of_ne (v : Nat → R) (n x : Nat) (hx : x < 2 ^ n) (hv : v x ≠ zero) :
    allZero v n = false := by
  cases h : allZero v n with
  | false => rfl
  | true => exact absurd ((allZero_iff v n).1 h x hx) hv

end Root

/-! ## 2. The leaf columns and the Frobenius step (steps 3 and 4) -/

section Columns

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The variable-base tree's leaf columns: `LB` columns over `2^n` rows, column `c` a bit table
`bits c` and a base table `base c`, its leaf `sel (bits c x) (base c x)`; `jc c` squarings take
its base to the base of its product term `kc c < K`, `abar (kc c)` (`twisted_leaf_column` with
`i + j = lb - 1`). -/
structure Cols (R : Type) where
  K : Nat
  LB : Nat
  kc : Nat → Nat
  jc : Nat → Nat
  bits : Nat → Nat → Bool
  base : Nat → Nat → R
  abar : Nat → Nat → R

/-- The relation the columns' bases satisfy (true of the multiplier's columns by construction). -/
def Cols.OK (C : Cols R) : Prop :=
  ∀ c, c < C.LB → C.kc c < C.K ∧ ∀ x, sqIter (C.base c x) (C.jc c) = C.abar (C.kc c) x

/-- Column `c` as a table over rows. -/
def Cols.col (C : Cols R) (c : Nat) : Nat → R := fun x => Dsig.Spine.IntMulExponent.sel (C.bits c x) (C.base c x)

/-- The leaf table on `n + kb` variables, rows low: column `c` at `x + 2^n c`, ones past `LB`. -/
def Cols.leaf (C : Cols R) (n : Nat) : Nat → R := fun y =>
  if y / 2 ^ n < C.LB then C.col (y / 2 ^ n) (y % 2 ^ n) else one

/-- The bit table of column `c` as field elements. -/
def Cols.bitTab (C : Cols R) (c : Nat) : Nat → R := fun x => bitVal (C.bits c x)

open Dsig.Spine.IntMulExponent (sel sqIter_mul sqIter_add_char2 sqIter_one')

omit [DecidableEq R] in
theorem sumTo_mul_left' (c : R) (f : Nat → R) : ∀ n,
    sumTo (fun i => mul c (f i)) n = mul c (sumTo f n)
  | 0 => (LawfulCommRing.mul_zero c).symm
  | n + 1 => by
    show add (sumTo _ n) (mul c (f n)) = mul c (add (sumTo f n) (f n))
    rw [sumTo_mul_left' c f n, left_distrib]

omit [DecidableEq R] in
/-- A sum whose terms vanish from `M` on stops at `M`. -/
theorem sumTo_stop (f : Nat → R) (M : Nat) (hf : ∀ i, M ≤ i → f i = zero) :
    ∀ N, M ≤ N → sumTo f N = sumTo f M
  | 0, h => by rw [show M = 0 by omega]
  | N + 1, h => by
    by_cases hM : M = N + 1
    · rw [hM]
    · show add (sumTo f N) (f N) = _
      rw [hf N (by omega), add_zero, sumTo_stop f M hf N (by omega)]

omit [DecidableEq R] in
theorem sum_eqTab (rho : List R) : sumTo (eqTab rho) (2 ^ rho.length) = one := by
  have h := sum_eq_mul_eq_mle rho (fun _ => one)
  rw [mle_const] at h
  rw [← h]
  exact sumTo_congr _ fun x _ => (mul_one _).symm

omit [DecidableEq R] in
theorem sqIter_sumTo' (h2 : Char2 R) (j : Nat) (f : Nat → R) :
    ∀ N, sqIter (sumTo f N) j = sumTo (fun x => sqIter (f x) j) N
  | 0 => Dsig.Spine.IntMulExponent.sqIter_zero' j
  | N + 1 => by
    show sqIter (add (sumTo f N) (f N)) j = add _ _
    rw [sqIter_add_char2 h2, sqIter_sumTo' h2 j f N]

omit [DecidableEq R] in
theorem sqIter_sub_one (h2 : Char2 R) (r : R) (j : Nat) :
    sqIter (sub one r) j = sub one (sqIter r j) := by
  rw [sub_char2 h2, sub_char2 h2, sqIter_add_char2 h2, sqIter_one']

omit [DecidableEq R] in
/-- The Frobenius map on an `eq` table: `eq(r, x)^(2^j) = eq(r^(2^j), x)`. -/
theorem sqIter_eqTab (h2 : Char2 R) (j : Nat) :
    ∀ (rs : List R) (x : Nat), sqIter (eqTab rs x) j = eqTab (rs.map fun r => sqIter r j) x
  | [], _ => sqIter_one' j
  | r :: rs, x => by
    show sqIter (mul (if x % 2 = 1 then r else sub one r) (eqTab rs (x / 2))) j
      = mul (if x % 2 = 1 then sqIter r j else sub one (sqIter r j)) (eqTab _ (x / 2))
    rw [sqIter_mul, sqIter_eqTab h2 j rs]
    split
    · rfl
    · rw [sqIter_sub_one h2]

omit [DecidableEq R] in
theorem sel_char2 (h2 : Char2 R) (b : Bool) (A : R) :
    sel b A = add one (mul (bitVal b) (add A one)) := by
  cases b
  · show one = add one (mul zero _)
    rw [LawfulCommRing.zero_mul, add_zero]
  · show A = add one (mul one (add A one))
    rw [one_mul, add_comm A one, add_cancel_left_char2 h2]

omit [DecidableEq R] in
theorem sqIter_sel (b : Bool) (A : R) (j : Nat) : sqIter (sel b A) j = sel b (sqIter A j) := by
  cases b
  · exact sqIter_one' j
  · rfl

omit [DecidableEq R] in
theorem sqIter_eq_zero : ∀ (j : Nat) (z : R), sqIter z j = zero → z = zero
  | 0, _, h => h
  | j + 1, z, h => by
    have := sqIter_eq_zero j (mul z z) h
    rcases LawfulIntegralDomain.mul_eq_zero z z this with h' | h' <;> exact h'

omit [DecidableEq R] in
/-- The Frobenius map is injective. -/
theorem sqIter_inj (h2 : Char2 R) (j : Nat) {a b : R} (h : sqIter a j = sqIter b j) : a = b := by
  have hz : sqIter (add a b) j = zero := by rw [sqIter_add_char2 h2, h, add_self_char2 h2]
  have := sqIter_eq_zero j _ hz
  rw [← add_cancel_left_char2 h2 a b, this, add_zero]

omit [DecidableEq R] in
/-- **The leaf claim in terms of the columns.** With rows low and columns high, the extension
of the leaf table at `(r1, ρ)` is `1 + Σ_{c < LB} eq(ρ, c) (s_c + 1)` with `s_c = col_c~(r1)`. -/
theorem leaf_mle (h2 : Char2 R) (C : Cols R) (n kb : Nat) (r1 rho : List R) (h1 : r1.length = n)
    (hr : rho.length = kb) (hLB : C.LB ≤ 2 ^ kb) :
    mle (C.leaf n) (r1 ++ rho)
      = add one (sumTo (fun c => mul (eqTab rho c) (add (mle (C.col c) r1) one)) C.LB) := by
  rw [mle_append]
  have hin : ∀ hi, mle (fun lo => C.leaf n (lo + 2 ^ r1.length * hi)) r1
      = add one (if hi < C.LB then add (mle (C.col hi) r1) one else zero) := by
    intro hi
    have hc : mle (fun lo => C.leaf n (lo + 2 ^ r1.length * hi)) r1
        = mle (fun lo => if hi < C.LB then C.col hi lo else one) r1 := by
      apply mle_congr
      intro lo hlo
      rw [h1] at hlo ⊢
      have e1 : (lo + 2 ^ n * hi) / 2 ^ n = hi := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlo, Nat.zero_add]
      have e2 : (lo + 2 ^ n * hi) % 2 ^ n = lo := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
      simp only [Cols.leaf, e1, e2]
    rw [hc]
    split
    · rw [add_comm (mle _ r1) one, add_cancel_left_char2 h2]
    · rw [mle_const, add_zero]
  rw [show (fun hi => mle (fun lo => C.leaf n (lo + 2 ^ r1.length * hi)) r1)
      = fun hi => add one (if hi < C.LB then add (mle (C.col hi) r1) one else zero) from funext hin]
  rw [← sum_eq_mul_eq_mle, hr]
  have : (fun x => mul (eqTab rho x) (add one (if x < C.LB then add (mle (C.col x) r1) one else zero)))
      = fun x => add (eqTab rho x)
          (mul (eqTab rho x) (if x < C.LB then add (mle (C.col x) r1) one else zero)) := by
    funext x; rw [left_distrib, mul_one]
  rw [this, sumTo_add, ← hr, sum_eqTab, hr,
    sumTo_stop _ C.LB (fun i hi => by rw [ite_eq_right (by omega), LawfulCommRing.mul_zero]) _ hLB]
  congr 1
  exact sumTo_congr _ fun c hc => by rw [ite_eq_left hc]

omit [DecidableEq R] in
/-- **The Frobenius step on one column.** `j` squarings of `s_c = col_c~(r1)` are the sum over
rows of `eq(r1^(2^j), x) (1 + b_c(x) (Abar(x) + 1))` (`twisted_leaf_column`). -/
theorem col_frobenius (h2 : Char2 R) (C : Cols R) (hC : C.OK) (c : Nat) (hc : c < C.LB)
    (r1 : List R) :
    sqIter (mle (C.col c) r1) (C.jc c)
      = sumTo (fun x => mul (eqTab (r1.map fun r => sqIter r (C.jc c)) x)
          (add one (mul (C.bitTab c x) (add (C.abar (C.kc c) x) one)))) (2 ^ r1.length) := by
  rw [← sum_eq_mul_eq_mle, sqIter_sumTo' h2]
  apply sumTo_congr
  intro x _
  rw [sqIter_mul, sqIter_eqTab h2, Cols.col, sqIter_sel, (hC c hc).2 x, sel_char2 h2]
  rfl

/-- The summand of the Frobenius sum-check for column `c`: `W_c (1 + b_c (Abar + 1))` as three
products, `W_c = eq(γ, c) eq(r1^(2^j_c), ·)`. -/
def frobCol (C : Cols R) (r1 γ : List R) (c : Nat) : List (Term R) :=
  [(eqTab γ c, [Factor.full (eqTab (r1.map fun r => sqIter r (C.jc c)))]),
   (eqTab γ c, [Factor.full (eqTab (r1.map fun r => sqIter r (C.jc c))), Factor.full (C.bitTab c),
     Factor.full (C.abar (C.kc c))]),
   (eqTab γ c, [Factor.full (eqTab (r1.map fun r => sqIter r (C.jc c))), Factor.full (C.bitTab c)])]

/-- The Frobenius summand over the first `m` columns. -/
def frobTerms (C : Cols R) (r1 γ : List R) : Nat → List (Term R)
  | 0 => []
  | m + 1 => frobTerms C r1 γ m ++ frobCol C r1 γ m

omit [DecidableEq R] in
theorem alg3 (w e b a : R) :
    add (mul w (mul e one)) (add (mul w (mul e (mul b (mul a one))))
      (add (mul w (mul e (mul b one))) zero))
      = mul w (mul e (add one (mul b (add a one)))) := by
  simp only [mul_one, add_zero, left_distrib]

omit [DecidableEq R] in
theorem cubeSum_append' (a b : List (Term R)) (m : Nat) :
    cubeSum (a ++ b) m = add (cubeSum a m) (cubeSum b m) := by
  unfold cubeSum
  rw [← sumTo_add]
  exact sumTo_congr _ fun x _ => evalTerms_append a b x

omit [DecidableEq R] in
theorem cubeSum_frobTerms (h2 : Char2 R) (C : Cols R) (hC : C.OK) (r1 γ : List R) :
    ∀ m, m ≤ C.LB → cubeSum (frobTerms C r1 γ m) r1.length
      = sumTo (fun c => mul (eqTab γ c) (sqIter (mle (C.col c) r1) (C.jc c))) m
  | 0, _ => by simp [frobTerms, cubeSum, sumTo_eq_zero]; exact sumTo_eq_zero _ fun _ _ => rfl
  | m + 1, hm => by
    rw [frobTerms, cubeSum_append', cubeSum_frobTerms h2 C hC r1 γ m (by omega)]
    show _ = add _ _
    congr 1
    show cubeSum (frobCol C r1 γ m) r1.length = mul (eqTab γ m) (sqIter (mle (C.col m) r1) (C.jc m))
    rw [col_frobenius h2 C hC m (by omega), ← sumTo_mul_left']
    unfold cubeSum
    exact sumTo_congr _ fun x _ => alg3 _ _ _ _

omit [DecidableEq R] in
theorem evalMle_frobTerms (h2 : Char2 R) (C : Cols R) (r1 γ r2 : List R)
    (hl : r1.length = r2.length) : ∀ m,
    evalMle (frobTerms C r1 γ m) r2
      = sumTo (fun c => mul (mul (eqTab γ c) (eqPoints (r1.map fun r => sqIter r (C.jc c)) r2))
          (add one (mul (mle (C.bitTab c) r2) (add (mle (C.abar (C.kc c)) r2) one)))) m
  | 0 => rfl
  | m + 1 => by
    rw [frobTerms, evalMle_append, evalMle_frobTerms h2 C r1 γ r2 hl m]
    show _ = add _ _
    congr 1
    show evalMle (frobCol C r1 γ m) r2 = mul (mul (eqTab γ m)
      (eqPoints (r1.map fun r => sqIter r (C.jc m)) r2))
      (add one (mul (mle (C.bitTab m) r2) (add (mle (C.abar (C.kc m)) r2) one)))
    rw [← mle_eqTab _ _ (by rw [List.length_map, hl]), mul_assoc]
    exact alg3 _ _ _ _

omit [DecidableEq R] in
theorem frobTerms_valid (C : Cols R) (r1 γ : List R) : ∀ m, TermsValid (frobTerms C r1 γ m)
  | 0 => fun t ht => by cases ht
  | m + 1 => fun t ht f hf => by
    rw [frobTerms, List.mem_append] at ht
    rcases ht with ht | ht
    · exact frobTerms_valid C r1 γ m t ht f hf
    · simp only [frobCol, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf <;>
        (try rcases hf with rfl | rfl | rfl) <;> (try rcases hf with rfl | rfl) <;>
        (try subst hf) <;> exact Factor.full_valid _

omit [DecidableEq R] in
theorem frobTerms_deg (C : Cols R) (r1 γ : List R) :
    ∀ m t, t ∈ frobTerms C r1 γ m → ∀ i, termDeg t i ≤ 3
  | 0 => fun t ht => by cases ht
  | m + 1 => fun t ht i => by
    rw [frobTerms, List.mem_append] at ht
    rcases ht with ht | ht
    · exact frobTerms_deg C r1 γ m t ht i
    · simp only [frobCol, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> simp [termDeg, Factor.full]

omit [DecidableEq R] in
theorem sumTo_delta (g : Nat → R) (a : Nat) (v : R) :
    ∀ K, a < K → sumTo (fun k => mul (g k) (if a = k then v else zero)) K = mul (g a) v
  | 0, h => absurd h (Nat.not_lt_zero _)
  | K + 1, h => by
    show add (sumTo _ K) (mul (g K) (if a = K then v else zero)) = _
    by_cases haK : a = K
    · subst haK
      rw [ite_eq_left rfl, sumTo_eq_zero _ fun k hk => by
        rw [ite_eq_right (by omega), LawfulCommRing.mul_zero], zero_add]
    · rw [ite_eq_right haK, LawfulCommRing.mul_zero, add_zero, sumTo_delta g a v K (by omega)]

omit [DecidableEq R] in
/-- Regroup a sum over columns by their product term. -/
theorem sumTo_regroup (key : Nat → Nat) (g f : Nat → R) (K : Nat) :
    ∀ LB, (∀ c, c < LB → key c < K) →
      sumTo (fun c => mul (g (key c)) (f c)) LB
        = sumTo (fun k => mul (g k) (sumTo (fun c => if key c = k then f c else zero) LB)) K
  | 0, _ => (sumTo_eq_zero _ fun k _ => LawfulCommRing.mul_zero _).symm
  | LB + 1, h => by
    show add (sumTo _ LB) (mul (g (key LB)) (f LB))
      = sumTo (fun k => mul (g k) (add (sumTo (fun c => if key c = k then f c else zero) LB)
          (if key LB = k then f LB else zero))) K
    rw [sumTo_regroup key g f K LB (fun c hc => h c (by omega))]
    rw [show (fun k => mul (g k) (add (sumTo (fun c => if key c = k then f c else zero) LB)
          (if key LB = k then f LB else zero)))
        = fun k => add (mul (g k) (sumTo (fun c => if key c = k then f c else zero) LB))
          (mul (g k) (if key LB = k then f LB else zero)) from funext fun k => left_distrib _ _ _,
      sumTo_add, sumTo_delta g (key LB) (f LB) K (h LB (by omega))]

/-! ### The column phase as one reduction -/

/-- The context after the columns are sent: `(r1, ρ, s_v, ŝ)`. -/
abbrev Ctx3 (R : Type) := List R × List R × R × List R

/-- The sent column value `ŝ_c`. -/
def sHatAt (x : Ctx3 R) (c : Nat) : R := x.2.2.2.getD c zero

/-- The leaf identity as a claim on the mask slots `q`:
`Σ_{c < LB} eq(ρ, c) q_c = s_v + 1 + Σ_{c < LB} eq(ρ, c) (ŝ_c + 1)`. -/
def claimA (C : Cols R) (q : Nat → R) (x : Ctx3 R) : Bool :=
  decide (sumTo (fun c => mul (eqTab x.2.1 c) (q c)) C.LB
    = add (add x.2.2.1 one) (sumTo (fun c => mul (eqTab x.2.1 c) (add (sHatAt x c) one)) C.LB))

def ok3 (C : Cols R) (q : Nat → R) (n kb : Nat) (x : Ctx3 R) : Bool :=
  decide (x.1.length = n) && decide (x.2.1.length = kb) && claimA C q x

/-- The column defects after the Frobenius map: `(ŝ_c + q_c)^(2^j_c) - s_c^(2^j_c)`. -/
def dTab (C : Cols R) (q : Nat → R) (x : Ctx3 R) : Nat → R := fun c =>
  if c < C.LB then sub (sqIter (add (sHatAt x c) (q c)) (C.jc c)) (sqIter (mle (C.col c) x.1) (C.jc c))
  else zero

/-- Step 3: the columns `ŝ` (step `3`) after the leaf claim at `(r1, ρ)`. -/
def colsStep (n kb : Nat) (o : List R × R) (msg : List R) : Option (Ctx3 R) :=
  if o.1.length = n + kb then some (o.1.take n, o.1.drop n, o.2, msg) else none

/-- The context of the Frobenius sum-check: `((x3, γ), Q)`. -/
abbrev Ctx4 (R : Type) := (Ctx3 R × List R) × R

/-- The mask part of the twisted claim: `Q = Σ_{c < LB} eq(γ, c) q_c^(2^j_c)`. -/
def claimC (C : Cols R) (q : Nat → R) (x : Ctx4 R) : Bool :=
  decide (x.2 = sumTo (fun c => mul (eqTab x.1.2 c) (sqIter (q c) (C.jc c))) C.LB)

def ok4 (C : Cols R) (q : Nat → R) (n kb : Nat) (x : Ctx4 R) : Bool :=
  ok3 C q n kb x.1.1 && decide (x.1.2.length = kb) && claimC C q x

/-- Step 4: `Q` (step `4`) after `γ`; the twisted claim `Σ eq(γ, c) ŝ_c^(2^j_c) + Q`. -/
def twistStep (C : Cols R) (o : Ctx3 R × List R) (msg : List R) : Option (Ctx4 R × R) :=
  some ((o, msg.getD 0 zero),
    add (sumTo (fun c => mul (eqTab o.2 c) (sqIter (sHatAt o.1 c) (C.jc c))) C.LB) (msg.getD 0 zero))

/-- `W_c(r2) = eq(γ, c) eq(r1^(2^j_c), r2)`: the weight of column `c` at the Frobenius
sum-check's point. -/
def wCol (C : Cols R) (r1 γ r2 : List R) (c : Nat) : R :=
  mul (eqTab γ c) (eqPoints (r1.map fun r => sqIter r (C.jc c)) r2)

/-- `B_k = Σ_{c ∈ k} W_c(r2) b_c~(r2)`: product `k`'s column weights against its bits'
extensions at `r2`. -/
def bSum (C : Cols R) (r1 γ r2 : List R) (k : Nat) : R :=
  sumTo (fun c => if C.kc c = k then mul (wCol C r1 γ r2 c) (mle (C.bitTab c) r2) else zero) C.LB

/-- The receiver's final check of the Frobenius sum-check on the sent `Âbar_k` and `B_k`:
`Σ_c W_c(r2) + Σ_k (Âbar_k + 1) B_k`. -/
def frobCheck (C : Cols R) (r1 γ r2 : List R) (Ahat B : Nat → R) : R :=
  add (sumTo (wCol C r1 γ r2) C.LB) (sumTo (fun k => mul (add (Ahat k) one) (B k)) C.K)

/-- The sent `Âbar_k~(r2)` (positions `k < K`) and `B_k` (positions `K + k`), step `5`. -/
def frobFinal (C : Cols R) (n : Nat) (o : Ctx4 R × List R × R) (msg : List R) :
    Option (Ctx4 R × List R × List R) :=
  if o.2.1.length = n ∧ o.2.2 = frobCheck C o.1.1.1.1 o.1.1.2 o.2.1 (fun k => msg.getD k zero)
      (fun k => msg.getD (C.K + k) zero)
  then some (o.1, o.2.1, msg) else none

/-- What the column phase ends in: the mask claims `A` and `C`, the sent product bases are
`Abar_k~(r2)` and the sent `B_k` are `bSum`. -/
def colOut (C : Cols R) (q : Nat → R) (n kb : Nat) (o : Ctx4 R × List R × List R) : Bool :=
  ok4 C q n kb o.1 && decide (o.2.1.length = n)
    && (List.range C.K).all (fun k => decide (o.2.2.getD k zero = mle (C.abar k) o.2.1))
    && (List.range C.K).all (fun k =>
      decide (o.2.2.getD (C.K + k) zero = bSum C o.1.1.1.1 o.1.1.2 o.2.1 k))

/-- The column phase: steps 3 and 4 of the multiplier, from the variable-base tree's leaf claim
to `colOut`. -/
def colRed (C : Cols R) (q : Nat → R) (n kb : Nat) : Red R (List R × R) (Ctx4 R × List R × List R) :=
  ((((Red.step 3 (colsStep n kb) (treeIn (C.leaf n) (n + kb) 0)).comp
    (zeroRed kb (dTab C q) (ok3 C q n kb))).comp
    (Red.step 4 (twistStep C) (fun o => ok3 C q n kb o.1 && decide (o.2.length = kb)
      && decide (mle (dTab C q o.1) o.2 = zero)))).comp
    (scRed 6 n (fun _ => 3) (fun x : Ctx4 R => frobTerms C x.1.1.1 x.1.2 C.LB) (ok4 C q n kb))).comp
    (Red.step 5 (frobFinal C n) (scOut n (fun x : Ctx4 R => frobTerms C x.1.1.1 x.1.2 C.LB) (ok4 C q n kb)))

/-- **Columns and the Frobenius step.** A false leaf claim of the variable-base tree leaves a
false claim among the mask claims `A`, `C`, the sent product bases and the sent `B_k`, except on
at most
`kb + 3 n` challenge values: `kb` for the column batching `γ`, `3 n` for the cubic sum-check.
Hypotheses: `h2` (characteristic 2) and `hC` (the columns' bases square to their product's
base) hold for the multiplier's field and columns; `hLB` is the shape's column count. -/
theorem colRed_sound (h2 : Char2 R) (C : Cols R) (hC : C.OK) (q : Nat → R) (n kb : Nat)
    (hLB : C.LB ≤ 2 ^ kb) :
    (colRed C q n kb).Sound (treeIn (C.leaf n) (n + kb) 0) (colOut C q n kb) := by
  have s3 := Red.step_sound (R := R) 3 (colsStep n kb) (treeIn (C.leaf n) (n + kb) 0)
    (fun x => ok3 C q n kb x && allZero (dTab C q x) kb) (fun o msg x hx hout => by
      simp only [colsStep] at hx
      split at hx
      · next hl =>
        cases hx
        simp only [ok3, claimA, Bool.and_eq_true, decide_eq_true_eq] at hout
        obtain ⟨⟨⟨hr1, hrho⟩, hA⟩, hz⟩ := hout
        have hcol : ∀ c, c < C.LB → add (msg.getD c zero) (q c) = mle (C.col c) (o.1.take n) := by
          intro c hc
          have := (allZero_iff _ _).1 hz c (by omega)
          simp only [dTab, ite_eq_left hc] at this
          exact sqIter_inj h2 _ (eq_of_sub_eq_zero this)
        simp only [treeIn, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hl, ?_⟩
        show o.2 = mle (C.leaf n) o.1
        have hpt : o.1 = o.1.take n ++ o.1.drop n := (List.take_append_drop n o.1).symm
        rw [hpt, leaf_mle h2 C n kb _ _ hr1 hrho hLB]
        have hsum : sumTo (fun c => mul (eqTab (o.1.drop n) c) (add (mle (C.col c) (o.1.take n)) one)) C.LB
            = add (sumTo (fun c => mul (eqTab (o.1.drop n) c) (add (msg.getD c zero) one)) C.LB)
                (sumTo (fun c => mul (eqTab (o.1.drop n) c) (q c)) C.LB) := by
          rw [← sumTo_add]
          apply sumTo_congr
          intro c hc
          show _ = add _ _
          rw [← hcol c hc, ← left_distrib, add_assoc, add_comm (q c) one, ← add_assoc]
        rw [hsum]
        simp only [sHatAt] at hA
        rw [hA, add_comm (add o.2 one), add_cancel_left_char2 h2, add_comm o.2 one,
          add_cancel_left_char2 h2]
      · cases hx)
  have z := zeroRed_sound (R := R) kb (dTab C q) (ok3 C q n kb)
  have s4 := Red.step_sound (R := R) 4 (twistStep C)
    (fun o => ok3 C q n kb o.1 && decide (o.2.length = kb) && decide (mle (dTab C q o.1) o.2 = zero))
    (scIn n (fun x : Ctx4 R => frobTerms C x.1.1.1 x.1.2 C.LB) (ok4 C q n kb))
    (fun o msg x hx hout => by
      simp only [twistStep] at hx
      cases hx
      simp only [scIn, ok4, ok3, claimC, Bool.and_eq_true, decide_eq_true_eq] at hout
      obtain ⟨⟨⟨⟨⟨hr1, hrho⟩, hA⟩, hγ⟩, hQ⟩, hT⟩ := hout
      simp only [ok3, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨hr1, hrho⟩, hA⟩, hγ⟩, ?_⟩
      rw [← hr1, cubeSum_frobTerms h2 C hC _ _ C.LB (Nat.le_refl _)] at hT
      rw [← sum_eq_mul_eq_mle, hγ,
        sumTo_stop _ C.LB (fun c hc => by simp only [dTab, ite_eq_right (show ¬ c < C.LB by omega),
          LawfulCommRing.mul_zero]) _ hLB]
      have e : ∀ c, c < C.LB → mul (eqTab o.2 c) (dTab C q o.1 c)
          = add (add (mul (eqTab o.2 c) (sqIter (sHatAt o.1 c) (C.jc c)))
              (mul (eqTab o.2 c) (sqIter (q c) (C.jc c))))
            (mul (eqTab o.2 c) (sqIter (mle (C.col c) o.1.1) (C.jc c))) := by
        intro c hc
        simp only [dTab, ite_eq_left hc]
        rw [sub_char2 h2, sqIter_add_char2 h2, left_distrib, left_distrib]
      rw [sumTo_congr _ e, sumTo_add, sumTo_add, ← hQ, ← hT, add_self_char2 h2])
  have sc := scRed_sound (R := R) 6 n (fun _ => 3) (fun x : Ctx4 R => frobTerms C x.1.1.1 x.1.2 C.LB)
    (ok4 C q n kb) (fun x => frobTerms_valid C _ _ _) (fun x t ht i => frobTerms_deg C _ _ _ t ht i)
  have s5 := Red.step_sound (R := R) 5 (frobFinal C n)
    (scOut n (fun x : Ctx4 R => frobTerms C x.1.1.1 x.1.2 C.LB) (ok4 C q n kb)) (colOut C q n kb)
    (fun o msg x hx hout => by
      simp only [frobFinal] at hx
      split at hx
      · next hc =>
        cases hx
        simp only [colOut, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
          at hout
        obtain ⟨⟨⟨hok, hr2⟩, hE⟩, hF⟩ := hout
        have hok' := hok
        simp only [ok4, ok3, Bool.and_eq_true, decide_eq_true_eq] at hok'
        simp only [scOut, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hok, hc.1⟩, ?_⟩
        rw [hc.2, evalMle_frobTerms h2 C _ _ _ (by rw [hok'.1.1.1.1, hr2])]
        unfold frobCheck wCol
        have hW : ∀ c, mul (mul (eqTab o.1.1.2 c) (eqPoints (o.1.1.1.1.map fun r => sqIter r (C.jc c)) o.2.1))
              (add one (mul (mle (C.bitTab c) o.2.1) (add (mle (C.abar (C.kc c)) o.2.1) one)))
            = add (mul (eqTab o.1.1.2 c) (eqPoints (o.1.1.1.1.map fun r => sqIter r (C.jc c)) o.2.1))
              (mul (add (mle (C.abar (C.kc c)) o.2.1) one)
                (mul (mul (eqTab o.1.1.2 c) (eqPoints (o.1.1.1.1.map fun r => sqIter r (C.jc c)) o.2.1))
                  (mle (C.bitTab c) o.2.1))) := by
          intro c
          rw [left_distrib, mul_one, mul_comm (mle (C.bitTab c) o.2.1), ← mul_assoc,
            mul_comm _ (add (mle (C.abar (C.kc c)) o.2.1) one), mul_assoc]
        rw [sumTo_congr _ fun c _ => hW c, sumTo_add]
        congr 1
        rw [sumTo_regroup C.kc (fun k => add (mle (C.abar k) o.2.1) one) _ C.K C.LB
          (fun c hc => (hC c hc).1)]
        apply sumTo_congr
        intro k hk
        show mul (add (msg.getD k zero) one) (msg.getD (C.K + k) zero) = _
        rw [hE k hk, hF k hk]
        rfl
      · cases hx)
  exact Red.comp_sound (Red.comp_sound (Red.comp_sound (Red.comp_sound s3 z) s4) sc) s5

theorem colRed_degSum (C : Cols R) (q : Nat → R) (n kb : Nat) :
    degSum (colRed C q n kb).deg 0 (colRed C q n kb).N = kb + 3 * n := by
  simp only [colRed, Red.comp_degSum]
  show degSum _ 0 0 + degSum (fun _ => 1) 0 kb + degSum _ 0 0 + degSum (fun _ => 3) 0 n
    + degSum _ 0 0 = _
  rw [degSum_const _ 1 kb 0 (fun _ _ => rfl), degSum_const _ 3 n 0 (fun _ _ => rfl)]
  simp only [degSum]
  omega

end Columns
/-! ## 3. Leaves with public constants -/

section SelLeaves

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

open Dsig.Spine.IntMulExponent (sel)

/-- Leaf columns with public constants: on `w` column variables, column `col` (when `present`)
has the leaf `sel (bit col x) (G col)`; absent columns are ones. The base forest's columns are
`k + 2^κ s` with `G = g^(u_k 2^(s + lb_k - 1))`, the linear tree's `off_j + s` with
`G = g^(v_j 2^s)`. -/
structure SelCols (R : Type) where
  w : Nat
  present : Nat → Bool
  bit : Nat → Nat → Bool
  G : Nat → R

def SelCols.leaf (S : SelCols R) (n : Nat) : Nat → R := fun y =>
  if S.present (y / 2 ^ n) then sel (S.bit (y / 2 ^ n) (y % 2 ^ n)) (S.G (y / 2 ^ n)) else one

def SelCols.bitTab (S : SelCols R) (col : Nat) : Nat → R := fun x => bitVal (S.bit col x)

/-- The weighted sum the receiver rebuilds from the sent bit evaluations `e`. -/
def SelCols.rebuild (S : SelCols R) (ρ : List R) (e : Nat → R) : R :=
  sumTo (fun col => if S.present col then mul (eqTab ρ col) (mul (add (S.G col) one) (e col))
    else zero) (2 ^ S.w)

omit [DecidableEq R] in
theorem selLeaf_mle (h2 : Char2 R) (S : SelCols R) (n : Nat) (r ρ : List R) (hr : r.length = n)
    (hρ : ρ.length = S.w) :
    mle (S.leaf n) (r ++ ρ) = add one (S.rebuild ρ (fun col => mle (S.bitTab col) r)) := by
  rw [mle_append]
  have hin : ∀ hi, mle (fun lo => S.leaf n (lo + 2 ^ r.length * hi)) r
      = add one (if S.present hi then mul (add (S.G hi) one) (mle (S.bitTab hi) r) else zero) := by
    intro hi
    have hc : mle (fun lo => S.leaf n (lo + 2 ^ r.length * hi)) r
        = mle (fun lo => if S.present hi then add one (mul (S.bitTab hi lo) (add (S.G hi) one))
            else one) r := by
      apply mle_congr
      intro lo hlo
      rw [hr] at hlo ⊢
      have e1 : (lo + 2 ^ n * hi) / 2 ^ n = hi := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlo, Nat.zero_add]
      have e2 : (lo + 2 ^ n * hi) % 2 ^ n = lo := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
      simp only [SelCols.leaf, e1, e2]
      split
      · rw [sel_char2 h2]; rfl
      · rfl
    rw [hc]
    split
    · rw [mle_affine, mul_comm]
    · rw [mle_const, add_zero]
  rw [show (fun hi => mle (fun lo => S.leaf n (lo + 2 ^ r.length * hi)) r)
      = fun hi => add one (if S.present hi then mul (add (S.G hi) one) (mle (S.bitTab hi) r)
          else zero) from funext hin]
  rw [← sum_eq_mul_eq_mle, hρ]
  rw [show (fun x => mul (eqTab ρ x) (add one (if S.present x then mul (add (S.G x) one)
        (mle (S.bitTab x) r) else zero)))
      = fun x => add (eqTab ρ x) (if S.present x then mul (eqTab ρ x) (mul (add (S.G x) one)
        (mle (S.bitTab x) r)) else zero) from funext fun x => by
    rw [left_distrib, mul_one]
    split
    · rfl
    · rw [LawfulCommRing.mul_zero]]
  rw [sumTo_add, ← hρ, sum_eqTab, hρ]
  rfl

end SelLeaves

/-! ## 5. The mask reduction (step 9) -/

section MaskSec

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

open Dsig.Spine.IntMulExponent (sqIter_mul sqIter_one')

/-- The committed mask segment: `2^kb` slots of `2^9` bits, slot `c` the field element
`q_c = Σ_{β < 512} bit_{β + 512 c} basis_β`; `LB` slots are used, slot `c` twisted `jc c` times. -/
structure Mask (R : Type) where
  kb : Nat
  LB : Nat
  jc : Nat → Nat
  basis : Nat → R
  mbit : Nat → Bool

def Mask.tab (Mk : Mask R) : Nat → R := fun y => bitVal (Mk.mbit y)

def Mask.q (Mk : Mask R) (c : Nat) : R := sumTo (fun β => mul (Mk.tab (β + 512 * c)) (Mk.basis β)) 512

/-- The public weights of the leaf identity's mask side, `eq(ρ_v, c) basis_β`. -/
def Mask.wA (Mk : Mask R) (ρ : List R) : Nat → R := fun y =>
  if y / 512 < Mk.LB then mul (eqTab ρ (y / 512)) (Mk.basis (y % 512)) else zero

/-- The public weights of the twisted mask value, `eq(γ, c) basis_β^(2^j_c)`. -/
def Mask.wC (Mk : Mask R) (γ : List R) : Nat → R := fun y =>
  if y / 512 < Mk.LB then mul (eqTab γ (y / 512)) (sqIter (Mk.basis (y % 512)) (Mk.jc (y / 512)))
  else zero

omit [DecidableEq R] in
theorem sqIter_bitVal (b : Bool) (j : Nat) : sqIter (bitVal b : R) j = bitVal b := by
  cases b
  · exact Dsig.Spine.IntMulExponent.sqIter_zero' j
  · exact sqIter_one' j

omit [DecidableEq R] in
/-- A sum over the used slots of a slot weight times the slot's value, as a sum over the mask's
bits against public weights. -/
theorem mask_linear (Mk : Mask R) (hLB : Mk.LB ≤ 2 ^ Mk.kb) (e : Nat → R) (f : Nat → Nat → R)
    (hf : ∀ c, c < Mk.LB → e c = sumTo (fun β => mul (Mk.tab (β + 512 * c)) (f c β)) 512) :
    sumTo e Mk.LB
      = sumTo (fun y => mul (if y / 512 < Mk.LB then f (y / 512) (y % 512) else zero) (Mk.tab y))
          (2 ^ (9 + Mk.kb)) := by
  rw [Nat.pow_add, show 2 ^ 9 = 512 from rfl, sumTo_split _ 512,
    sumTo_stop _ Mk.LB (fun c hc => sumTo_eq_zero _ fun β hβ => by
      rw [show (β + 512 * c) / 512 = c by omega, ite_eq_right (by omega), LawfulCommRing.zero_mul])
      _ hLB]
  apply sumTo_congr
  intro c hc
  rw [hf c hc]
  apply sumTo_congr
  intro β hβ
  rw [show (β + 512 * c) / 512 = c by omega, show (β + 512 * c) % 512 = β by omega, ite_eq_left hc,
    mul_comm]

omit [DecidableEq R] in
theorem maskA_linear (Mk : Mask R) (hLB : Mk.LB ≤ 2 ^ Mk.kb) (ρ : List R) :
    sumTo (fun c => mul (eqTab ρ c) (Mk.q c)) Mk.LB
      = sumTo (fun y => mul (Mk.wA ρ y) (Mk.tab y)) (2 ^ (9 + Mk.kb)) := by
  rw [mask_linear Mk hLB _ (fun c β => mul (eqTab ρ c) (Mk.basis β)) (fun c _ => by
    rw [Mask.q, ← sumTo_mul_left']
    exact sumTo_congr _ fun β _ => by rw [mul_left_comm' (eqTab ρ c)])]
  rfl

omit [DecidableEq R] in
theorem maskC_linear (h2 : Char2 R) (Mk : Mask R) (hLB : Mk.LB ≤ 2 ^ Mk.kb) (γ : List R) :
    sumTo (fun c => mul (eqTab γ c) (sqIter (Mk.q c) (Mk.jc c))) Mk.LB
      = sumTo (fun y => mul (Mk.wC γ y) (Mk.tab y)) (2 ^ (9 + Mk.kb)) := by
  rw [mask_linear Mk hLB _ (fun c β => mul (eqTab γ c) (sqIter (Mk.basis β) (Mk.jc c))) (fun c _ => by
    rw [Mask.q, sqIter_sumTo' h2, ← sumTo_mul_left']
    exact sumTo_congr _ fun β _ => by
      rw [sqIter_mul, Mask.tab, sqIter_bitVal, mul_left_comm' (eqTab γ c)])]
  rfl

/-- The mask's two claims at the context `x`: the leaf identity's slot sum is `valA x` and the
twisted slot sum is `Qv x`; their defects, batched by `η_m`. -/
def Mask.defects {X : Type} (Mk : Mask R) (rhoV gam : X → List R) (valA Qv : X → R) (x : X) :
    List R :=
  [sub (valA x) (sumTo (fun c => mul (eqTab (rhoV x) c) (Mk.q c)) Mk.LB),
   sub (Qv x) (sumTo (fun c => mul (eqTab (gam x) c) (sqIter (Mk.q c) (Mk.jc c))) Mk.LB)]

/-- The weights of the batched mask claim, `wA + η_m wC`. -/
def Mask.weights {X : Type} (Mk : Mask R) (rhoV gam : X → List R) (c : X × R) : Nat → R :=
  fun y => add (Mk.wA (rhoV c.1) y) (mul c.2 (Mk.wC (gam c.1) y))

def Mask.terms {X : Type} (Mk : Mask R) (rhoV gam : X → List R) (c : X × R) : List (Term R) :=
  [(one, [Factor.full (Mk.weights rhoV gam c), Factor.full Mk.tab])]

/-- The receiver's last check of the mask sum-check: the sent mask value `v` (step `tagF`) and
its own weight extension. -/
def maskFinal {X : Type} (Mk : Mask R) (rhoV gam : X → List R) (o : (X × R) × List R × R)
    (msg : List R) : Option ((X × R) × List R × R) :=
  if o.2.1.length = 9 + Mk.kb ∧ o.2.2 = mul (mle (Mk.weights rhoV gam o.1) o.2.1) (msg.getD 0 zero)
  then some (o.1, o.2.1, msg.getD 0 zero) else none

/-- What the mask reduction ends in: the sent value is the mask segment's extension at `ρ_m`,
the claim the polynomial commitment discharges. -/
def Mask.out {X : Type} (Mk : Mask R) (ok : X → Bool) (o : (X × R) × List R × R) : Bool :=
  ok o.1.1 && decide (o.2.1.length = 9 + Mk.kb) && decide (o.2.2 = mle Mk.tab o.2.1)

/-- The mask reduction (step 9): `η_m`, then the quadratic sum-check of
`Σ_y (wA + η_m wC)(y) bit(y)` over the mask's `kb + 9` variables (rounds of step `tagR`), the
mask value (step `tagF`). -/
def maskRed {X : Type} (Mk : Mask R) (rhoV gam : X → List R) (valA Qv : X → R) (ok : X → Bool)
    (tagR tagF : Nat) : Red R X ((X × R) × List R × R) :=
  (((powRed 2 (Mk.defects rhoV gam valA Qv) ok).comp
    (Red.step 0 (fun c (_ : List R) => some (c, add (valA c.1) (mul c.2 (Qv c.1))))
      (fun c => ok c.1 && decide (UniPoly.eval ⟨Mk.defects rhoV gam valA Qv c.1⟩ c.2 = zero)))).comp
    (scRed tagR (9 + Mk.kb) (fun _ => 2) (Mk.terms rhoV gam) (fun c => ok c.1))).comp
    (Red.step tagF (maskFinal Mk rhoV gam) (scOut (9 + Mk.kb) (Mk.terms rhoV gam) (fun c => ok c.1)))

/-- **The mask reduction.** If the leaf identity or the twisted mask value is false of the
committed mask, the mask claim at the end is false except on at most `1 + 2 (kb + 9)` challenge
values. Hypotheses: `h2` and `hLB` as for `colRed_sound`. -/
theorem maskRed_sound {X : Type} (h2 : Char2 R) (Mk : Mask R) (hLB : Mk.LB ≤ 2 ^ Mk.kb)
    (rhoV gam : X → List R) (valA Qv : X → R) (ok : X → Bool) (tagR tagF : Nat) :
    (maskRed Mk rhoV gam valA Qv ok tagR tagF).Sound
      (fun x => ok x && (Mk.defects rhoV gam valA Qv x).all (fun c => decide (c = zero)))
      (Mk.out ok) := by
  have pw := powRed_sound (R := R) 2 (Mk.defects rhoV gam valA Qv) ok (fun _ => Nat.le_refl _)
  have st := Red.step_sound (R := R) 0 (fun c (_ : List R) => some (c, add (valA c.1) (mul c.2 (Qv c.1))))
    (fun c : X × R => ok c.1 && decide (UniPoly.eval ⟨Mk.defects rhoV gam valA Qv c.1⟩ c.2 = zero))
    (scIn (9 + Mk.kb) (Mk.terms rhoV gam) (fun c => ok c.1)) (fun c _ b hb hout => by
      cases hb
      simp only [scIn, Bool.and_eq_true, decide_eq_true_eq] at hout
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hout.1, ?_⟩
      have hcs : cubeSum (Mk.terms rhoV gam c) (9 + Mk.kb)
          = add (sumTo (fun c' => mul (eqTab (rhoV c.1) c') (Mk.q c')) Mk.LB)
              (mul c.2 (sumTo (fun c' => mul (eqTab (gam c.1) c') (sqIter (Mk.q c') (Mk.jc c'))) Mk.LB)) := by
        rw [Mask.terms, cubeSum_single, maskA_linear Mk hLB, maskC_linear h2 Mk hLB,
          ← sumTo_mul_left', ← sumTo_add]
        apply sumTo_congr
        intro y _
        simp only [Mask.weights]
        rw [right_distrib, mul_assoc]
      have ht := hout.2
      rw [hcs] at ht
      show add (sub (valA c.1) _) (mul c.2 (add (sub (Qv c.1) _) (mul c.2 zero))) = zero
      rw [LawfulCommRing.mul_zero, add_zero, LawfulCommRing.mul_sub, add_sub_sub_comm, ht,
        LawfulCommRing.sub_self])
  have sc := scRed_sound (R := R) tagR (9 + Mk.kb) (fun _ => 2) (Mk.terms rhoV gam) (fun c => ok c.1)
    (fun c t ht f hf => by
      simp only [Mask.terms, List.mem_singleton] at ht
      subst ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> exact Factor.full_valid _)
    (fun c t ht i => by
      simp only [Mask.terms, List.mem_singleton] at ht
      subst ht
      simp [termDeg, Factor.full])
  have fin := Red.step_sound (R := R) tagF (maskFinal Mk rhoV gam)
    (scOut (9 + Mk.kb) (Mk.terms rhoV gam) (fun c => ok c.1)) (Mk.out ok) (fun o msg b hb hout => by
      simp only [maskFinal] at hb
      split at hb
      · next hc =>
        cases hb
        simp only [Mask.out, Bool.and_eq_true, decide_eq_true_eq] at hout
        simp only [scOut, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hout.1.1, hc.1⟩, ?_⟩
        rw [hc.2, Mask.terms, evalMle_single, hout.2]
      · cases hb)
  exact Red.comp_sound (Red.comp_sound (Red.comp_sound pw st) sc) fin

theorem maskRed_degSum {X : Type} (Mk : Mask R) (rhoV gam : X → List R) (valA Qv : X → R)
    (ok : X → Bool) (tagR tagF : Nat) :
    degSum (maskRed Mk rhoV gam valA Qv ok tagR tagF).deg 0
      (maskRed Mk rhoV gam valA Qv ok tagR tagF).N = 1 + 2 * (Mk.kb + 9) := by
  simp only [maskRed, Red.comp_degSum]
  show degSum (fun _ => 2 - 1) 0 1 + degSum _ 0 0 + degSum (fun _ => 2) 0 (9 + Mk.kb)
    + degSum _ 0 0 = _
  rw [degSum_const _ 2 (9 + Mk.kb) 0 (fun _ _ => rfl)]
  simp only [degSum]
  omega

end MaskSec

/-! ## 4. The base forest's batching (step 5) -/

section Forest

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The forest's batched root value `Σ_{k < 2^κ} eq(μ, k) Âbar_k`, padded trees (`k ≥ K`, all
leaves one) contributing `1`. -/
def forestValue (K : Nat) (μ : List R) (Ahat : Nat → R) : R :=
  sumTo (fun k => mul (eqTab μ k) (if k < K then Ahat k else one)) (2 ^ μ.length)

/-- The defects of the sent product bases at `r2`. -/
def forestDefect {X : Type} (K : Nat) (abar : Nat → Nat → R) (r2 : X → List R) (Ahat : X → Nat → R)
    (x : X) : Nat → R :=
  fun k => if k < K then sub (Ahat x k) (mle (abar k) (r2 x)) else zero

/-- The forest's batching (step 5): `μ` on `κ` coordinates, then the claim on the forest's root
layer at `(r2, μ)`, the context `x` carried alongside. -/
def forestBatch {X : Type} (n κ K : Nat) (abar : Nat → Nat → R)
    (r2 : X → List R) (Ahat : X → Nat → R) (ok : X → Bool) : Red R X ((List R × R) × X) :=
  (zeroRed κ (forestDefect K abar r2 Ahat) (fun x => ok x && decide ((r2 x).length = n))).comp
    (Red.step 0 (fun o (_ : List R) => some ((r2 o.1 ++ o.2, forestValue K o.2 (Ahat o.1)), o.1))
      (fun o => (ok o.1 && decide ((r2 o.1).length = n)) && decide (o.2.length = κ)
        && decide (mle (forestDefect K abar r2 Ahat o.1) o.2 = zero)))

/-- **The forest's batching.** If some sent product base `Âbar_k` is not `Abar_k~(r2)`, the
forest root claim at `(r2, μ)` is false except on at most `κ` values. Hypothesis `hroot`: the
forest's root layer is `Abar_k` on tree `k < K` and one on the padded trees `K ≤ k < 2^κ`,
which `Dsig.Spine.IntMulSound.Plan.root_forest` proves for the multiplier's forest leaves. -/
theorem forestBatch_sound {X : Type} (n κ ka K : Nat) (FL : Nat → R) (abar : Nat → Nat → R)
    (hroot : ∀ x k, x < 2 ^ n → k < 2 ^ κ →
      lay FL (n + κ) ka (x + 2 ^ n * k) = if k < K then abar k x else one)
    (r2 : X → List R) (Ahat : X → Nat → R) (ok : X → Bool) :
    (forestBatch n κ K abar r2 Ahat ok).Sound
      (fun x => (ok x && decide ((r2 x).length = n)) && allZero (forestDefect K abar r2 Ahat x) κ)
      (fun ac => treeIn FL (n + κ) ka ac.1 && (ok ac.2 && decide ((r2 ac.2).length = n))) :=
  Red.comp_sound (zeroRed_sound κ _ _) (Red.step_sound 0 _ _ _ fun o _ b hb hout => by
    cases hb
    simp only [treeIn, Bool.and_eq_true, decide_eq_true_eq, List.length_append] at hout
    obtain ⟨⟨hlen, hval⟩, hok, hr2⟩ := hout
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hμ : o.2.length = κ := by omega
    refine ⟨⟨⟨hok, hr2⟩, hμ⟩, ?_⟩
    rw [mle_append, hr2] at hval
    have hcol : ∀ k, k < 2 ^ κ → mle (fun lo => lay FL (n + κ) ka (lo + 2 ^ n * k)) (r2 o.1)
        = if k < K then mle (abar k) (r2 o.1) else one := by
      intro k hkκ
      split
      · next hk =>
        apply mle_congr
        intro lo hlo
        rw [hr2] at hlo
        rw [hroot lo k hlo hkκ, ite_eq_left hk]
      · next hk =>
        rw [← mle_const one (r2 o.1)]
        apply mle_congr
        intro lo hlo
        rw [hr2] at hlo
        rw [hroot lo k hlo hkκ, ite_eq_right hk]
    rw [mle_congr o.2 (w := fun k => if k < K then mle (abar k) (r2 o.1) else one)
        (fun k hk => hcol k (by rw [hμ] at hk; exact hk)),
      ← sum_eq_mul_eq_mle] at hval
    rw [← sum_eq_mul_eq_mle, forestValue] at *
    rw [← LawfulCommRing.sub_self (sumTo (fun k => mul (eqTab o.2 k)
      (if k < K then mle (abar k) (r2 o.1) else one)) (2 ^ o.2.length))]
    conv => rhs; arg 1; rw [← hval]
    rw [← sumTo_sub']
    apply sumTo_congr
    intro k _
    unfold forestDefect
    split
    · rw [LawfulCommRing.mul_sub]
    · rw [LawfulCommRing.mul_zero, LawfulCommRing.sub_self])

theorem forestBatch_degSum {X : Type} (n κ K : Nat) (abar : Nat → Nat → R) (r2 : X → List R)
    (Ahat : X → Nat → R) (ok : X → Bool) :
    degSum (forestBatch n κ K abar r2 Ahat ok).deg 0 (forestBatch n κ K abar r2 Ahat ok).N = κ := by
  simp only [forestBatch, Red.comp_degSum]
  show degSum (fun _ => 1) 0 κ + degSum _ 0 0 = κ
  rw [degSum_const _ 1 κ 0 (fun _ _ => rfl), Nat.mul_one]
  rfl

end Forest

end Dsig.Spine.IntMulSound
