import Dsig.Sheetpan.Weight
import Dsig.Sheetpan.FiberReading

/-!
# `Dsig.Sheetpan.WeightSound`: the weight rows compute the verifier's weight

`weight_sound`: on every table that satisfies `Weight.weight`, the weight that
the rows leave, or whose product with the final value they compare with the
last claim, is `sum_(i < 320) c_i prod_j (1 + r_j + z_j ^ (2 ^ i))`.
`weight_frobEval`: where the `c_i` are the ring coefficients at `alpha`, that
is `BinPcsVerify.frobEval` of the claim's word coordinates at the coins.
-/

namespace Dsig.Sheetpan.WeightSound

open Lean.Grind
open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (rsum)
open Dsig.Spine.BinPcsVerify (frobEval frobCoeffs powersAlpha)
open Dsig.Spine.BinPcsVerifyEval (prodT cAt frobEval_eq rsum_congr' rsum_blocks)
open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Weight
open Dsig.Sheetpan.Fibers (Sched bySched)
open Dsig.Sheetpan.Forest (P lin)
open Dsig.Sheetpan.ForestSound (tsum)
open Dsig.Sheetpan.FibersSound

set_option autoImplicit false

set_option maxRecDepth 8000

attribute [local instance] instE

/-- The element in the five words from word `b`. -/
def at' (w : Seg) (b : Nat) : E := reading.ext (w b) (w (b + 1)) (w (b + 2)) (w (b + 3)) (w (b + 4))

theorem cell_at (sv : Nat) (w : Seg) (l s : Nat) : cell reading sv w l s = at' w ((l * 2 ^ sv + s) * 8) := rfl

/-! ## Powers and products -/

theorem pow_double (x : E) : ∀ n : Nat, x ^ (2 * n) = (x * x) ^ n
  | 0 => by rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Semiring.pow_succ, Semiring.pow_succ, pow_double x n, Semiring.pow_succ]
    grind

theorem pow_sq : ∀ (i : Nat) (x : E), x ^ 2 ^ i = sqIter x i
  | 0, x => pow_one' x
  | i + 1, x => by rw [Nat.pow_succ', pow_double, pow_sq i]; rfl

theorem prodT_snoc : ∀ (A B : List E) (a b : E), A.length = B.length →
    prodT (A ++ [a]) (B ++ [b]) = prodT A B * (a + b)
  | [], [], a, b, _ => by show (a + b) * (1 : E) = (1 : E) * (a + b); grind
  | x :: A, y :: B, a, b, h => by
    show (x + y) * prodT (A ++ [a]) (B ++ [b]) = (x + y) * prodT A B * (a + b)
    rw [prodT_snoc A B a b (by simpa using h)]; grind
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

/-- The summand for exponent `i`: `c prod_(j<n) (1 + r_j + z_j ^ (2 ^ i))`. -/
def term (c : E) (r z : Nat → E) (i n : Nat) : E :=
  c * prodT ((List.range n).map fun j => 1 + r j) ((List.range n).map fun j => sqIter (z j) i)

theorem term_succ (c : E) (r z : Nat → E) (i n : Nat) : term c r z i (n + 1) = term c r z i n * (1 + r n + sqIter (z n) i) := by
  simp only [term, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  rw [prodT_snoc _ _ _ _ (by simp)]; grind

theorem foldr_rsum (f : Nat → E) : ∀ n, (List.range n).foldr (fun i acc => f i + acc) 0 = rsum n f
  | 0 => rfl
  | n + 1 => by
    have init : ∀ (xs : List Nat) (z : E), xs.foldr (fun i acc => f i + acc) z = xs.foldr (fun i acc => f i + acc) 0 + z := by
      intro xs z
      induction xs with
      | nil => simp only [List.foldr_nil]; grind
      | cons b xs ih => simp only [List.foldr_cons]; rw [ih]; grind
    rw [List.range_succ, List.foldr_append, init, foldr_rsum f n]
    simp only [List.foldr_cons, List.foldr_nil]
    show rsum n f + (f n + 0) = rsum n f + f n; grind

theorem copy_eq {seg : Nat → Seg} {ps : List Nat} {src stride to' count : Nat} {base : Ex}
    (h : ((copyOf src base stride to' count).inst ps []).Holds seg) (i : Nat) (hi : i < count) :
    at' (seg 0) (to' + i * 8) = at' (seg src) (base.eval ps [] + i * 2 ^ stride) := by
  have g : ∀ j, j < 5 → seg 0 (to' + i * 8 + j) = seg src (base.eval ps [] + i * 2 ^ stride + j) := fun j hj =>
    (h i hi (j, j) (by
      show (j, j) ∈ (ofList _).eval pairInst _ _
      rw [eval_ofList, List.map_map]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)).symm
  have g0 := g 0 (by decide)
  simp only [Nat.add_zero] at g0
  simp only [at', g0, g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide)]

section
variable {seg : Nat → Seg} {lv coeff point coin close claim value sel : Nat}

/-- **The weight.** -/
theorem weight_sound (h2 : sel < 2)
    (h : (weight.piece [lv, coeff, point, coin, close, claim, value, sel]).Holds reading seg) :
    let n := dim (.of sel)
    let c := fun i => at' (seg 1) ((coeff + i) * 8)
    let z := fun j => at' (seg 2) (point + j * 8)
    let r := fun j => at' (seg 1) (coin + j * 64)
    let W := rsum 320 fun i => term (c i) r z i n
    (close = 0 → at' (seg 0) (globalWord n) = W) ∧
      (close ≠ 0 → at' (seg 1) (claim * 8) = W * at' (seg 1) value) := by
  intro n c z r W
  have hn : n = 21 ∨ n = 22 := by
    rcases show sel = 0 ∨ sel = 1 by omega with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  generalize hps : [lv, coeff, point, coin, close, claim, value, sel] = ps at h
  have e1 : (P 1).eval ps [] = coeff := by subst hps; rfl
  have e2 : (P 2).eval ps [] = point := by subst hps; rfl
  have e3 : (P 3).eval ps [] = coin := by subst hps; rfl
  have e4 : (P 4).eval ps [] = close := by subst hps; rfl
  have e5 : (P 5).eval ps [] = claim := by subst hps; rfl
  have e6 : (P 6).eval ps [] = value := by subst hps; rfl
  have hp : (weight.piece ps).items = (weightItems n).eval TItem.inst ps [] := by
    have e : (P 7).eval ps [] = sel := by subst hps; rfl
    simp only [weight, Tmpl.piece]
    rw [bySched_eval _ _ _ _ _ (by rw [e]; exact h2), e]
  have linkOf : ∀ l : TLink, .link (l.inst ps []) ∈ (weight.piece ps).items → (l.inst ps []).Holds seg := fun l hl =>
    h.2 _ (List.mem_filterMap.2 ⟨_, hl, rfl⟩)
  have always : ∀ l ∈ (List.range lanes).map coeffLink ++ [pointLink n] ++ (List.range ((n + 7) / 8)).map (coinLink n),
      (l.inst ps []).Holds seg := fun l hl => linkOf l (by
    rw [hp]; simp only [weightItems, Many.eval, List.mem_append]
    exact .inl (mem_ofList _ _ _ (List.mem_map_of_mem (f := TItem.link) hl)))
  have regionRows : ∀ x ∈ (Many.app (ofList (rows n)) (.app (.when (P 4) (.one (closeRow n)))
      (.when (1 - P 4) (.one (leaveRow n))))).eval TRow.inst ps [], x.Holds reading 9 (seg 0) := by
    refine (h.1 (({ seg := 0, laneVars := P 0, slotVars := 9, rows := .app (ofList (rows n)) (.app (.when (P 4) (.one (closeRow n)))
      (.when (1 - P 4) (.one (leaveRow n)))) } : TRegion).inst ps []) (List.mem_filterMap.2 ⟨.region _, ?_, rfl⟩)).1
    rw [hp]; simp only [weightItems, Many.eval, List.mem_append]
    exact .inr (.inr (List.mem_singleton_self _))
  have row : ∀ x ∈ rows n, (x.inst ps []).Holds reading 9 (seg 0) := fun x hx =>
    regionRows _ (by simp only [Many.eval, List.mem_append]; exact .inl (mem_ofList _ _ _ hx))
  let X := fun l s => cell reading 9 (seg 0) l s
  -- What the links bring.
  have hc : ∀ l, l < 16 → ∀ i, i < 20 → X l i = c (20 * l + i) := by
    intro l hl i hi
    have := copy_eq (always (coeffLink l) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_range.2 hl))))) i hi
    have : at' (seg 0) (l * 512 * 8 + i * 8) = at' (seg 1) (((P 1).eval ps [] + l * 20) * 8 + i * 2 ^ 3) := this
    rw [e1] at this
    show at' (seg 0) ((l * 2 ^ 9 + i) * 8) = at' (seg 1) ((coeff + (20 * l + i)) * 8)
    rw [show (l * 2 ^ 9 + i) * 8 = l * 512 * 8 + i * 8 by omega, this]; congr 1; omega
  have hz0 : ∀ j, j < n → X 0 (20 + j) = z j := by
    intro j hj
    have := copy_eq (always (pointLink n) (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))) j hj
    have : at' (seg 0) (20 * 8 + j * 8) = at' (seg 2) ((P 2).eval ps [] + j * 2 ^ 3) := this
    rw [e2] at this
    show at' (seg 0) ((0 * 2 ^ 9 + (20 + j)) * 8) = _
    rw [show (0 * 2 ^ 9 + (20 + j)) * 8 = 20 * 8 + j * 8 by omega, this]
  have evalGlobal : ∀ l j, Term.eval reading 9 (seg 0) l ((global j).inst ps []) = at' (seg 0) (globalWord j) := fun l j => by
    refine (pow_one' _).trans ?_
    show at' (seg 0) ((j / 8 * 2 ^ 9 + (504 + j % 8)) * 8) = at' (seg 0) ((j / 8 * 512 + 504 + j % 8) * 8)
    rw [show j / 8 * 2 ^ 9 + (504 + j % 8) = j / 8 * 512 + 504 + j % 8 by omega]
  have hr : ∀ j, j < n → at' (seg 0) (globalWord j) = r j := by
    intro j hj
    have := copy_eq (always (coinLink n (j / 8)) (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 (by omega)))))
      (j % 8) (by omega)
    have : at' (seg 0) (globalWord (8 * (j / 8)) + j % 8 * 8) = at' (seg 1) ((P 3).eval ps [] + 64 * (8 * (j / 8)) + j % 8 * 2 ^ 6) := this
    rw [e3] at this
    simp only [globalWord] at this ⊢
    rw [show (j / 8 * 512 + 504 + j % 8) * 8 = (8 * (j / 8) / 8 * 512 + 504 + 8 * (j / 8) % 8) * 8 + j % 8 * 8 by omega, this]
    show _ = at' (seg 1) (coin + j * 64); congr 1; omega
  -- The rows.
  have evalSame : ∀ l s, Term.eval reading 9 (seg 0) l (({ slot := .lit s } : TTerm).inst ps []) = X l s := fun l s => pow_one' _
  have advance : ∀ l, l + 1 < 16 → ∀ j, j < n → X (l + 1) (20 + j) = X l (20 + j) ^ 2 ^ 20 := by
    intro l hl j hj
    have r := row_sum (l := l + 1) (row (advanceRow j) (by
      simp only [rows, List.mem_append]; exact .inl (.inl (List.mem_map_of_mem (List.mem_range.2 hj)))))
      (by show 1 ≤ l + 1; omega) (by show l + 1 < 1 + 15; omega)
    have back : Term.eval reading 9 (seg 0) (l + 1) (({ slot := .lit (pointAt j), frob := .lit powers, lane := .shift 0 1 } : TTerm).inst ps []) =
        X l (20 + j) ^ 2 ^ 20 := by
      show cell reading 9 (seg 0) ((((l + 1 : Nat) : Int) + (((0 : Nat) : Int) - ((1 : Nat) : Int))).toNat) (20 + j) ^ 2 ^ 20 = _
      rw [show (((l + 1 : Nat) : Int) + (((0 : Nat) : Int) - ((1 : Nat) : Int))).toNat = l by omega]
    simp only [tsum_cons, tsum_nil, evalSame, back, k0] at r
    have := self_add (X l (20 + j) ^ 2 ^ 20)
    simp only [pointAt, powers] at r
    generalize X l (20 + j) ^ 2 ^ 20 = y at *
    grind
  have hz : ∀ l, l < 16 → ∀ j, j < n → ∀ i, X l (20 + j) ^ 2 ^ i = sqIter (z j) (20 * l + i) := by
    intro l
    induction l with
    | zero => intro _ j hj i; rw [hz0 j hj, pow_sq, Nat.mul_zero, Nat.zero_add]
    | succ l ih =>
      intro hl j hj i
      rw [advance l hl j hj, ih (by omega) j hj 20, pow_sq, BinExt320.sqIter_add,
        show 20 * l + 20 + i = 20 * (l + 1) + i by omega]
  have product : ∀ l, l < 16 → ∀ i, i < 20 → ∀ j, j < n →
      X l (productAt n i j) = X l (if j = 0 then i else productAt n i (j - 1)) * (1 + r j + sqIter (z j) (20 * l + i)) := by
    intro l hl i hi j hj
    have rr := row_sum (l := l) (row (productRow n i j) (by
      simp only [rows, List.mem_append]
      exact .inl (.inr (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map_of_mem (List.mem_range.2 hj)⟩))))
      (Nat.zero_le _) (by show l < 0 + 16; omega)
    have zt : Term.eval reading 9 (seg 0) l (({ slot := .lit (pointAt j), frob := .lit i } : TTerm).inst ps []) =
        sqIter (z j) (20 * l + i) := hz l hl j hj i
    have one : Limbs.eval reading Forest.one = 1 := by
      show Limbs.eval reading (Fibers.word 1) = _; rw [word_eval, up_one]
    simp only [tsum_cons, tsum_nil, evalSame, evalGlobal, zt, hr j hj, one, k0] at rr
    grind
  have terms : ∀ l, l < 16 → ∀ i, i < 20 → ∀ j, j < n → X l (productAt n i j) = term (c (20 * l + i)) r z (20 * l + i) (j + 1) := by
    intro l hl i hi j
    induction j with
    | zero =>
      intro hj
      rw [product l hl i hi 0 hj, term_succ]
      simp only [ite_true, hc l hl i hi, term, List.range_zero, List.map_nil]
      show _ = c (20 * l + i) * (1 : E) * _; grind
    | succ j ih =>
      intro hj
      rw [product l hl i hi (j + 1) hj, term_succ, if_neg (by omega), Nat.add_sub_cancel, ih (by omega)]
  have sums : ∀ l, l < 16 → X l (sumAt n) = rsum 20 fun i => term (c (20 * l + i)) r z (20 * l + i) n := by
    intro l hl
    have rr := row_sum (l := l) (row (sumRow n) (by simp [rows])) (Nat.zero_le _) (by show l < 0 + 16; omega)
    rw [tsum_cons, evalSame] at rr
    have m : tsum reading 9 (seg 0) l ps [] ((List.range powers).map fun i => ({ slot := .lit (productAt n i (n - 1)) } : TTerm)) =
        rsum 20 fun i => X l (productAt n i (n - 1)) := by
      rw [← foldr_rsum]; simp only [tsum, List.foldr_map, evalSame]; rfl
    rw [m] at rr
    simp only [tsum_nil, k0] at rr
    have e : (rsum 20 fun i => X l (productAt n i (n - 1))) = rsum 20 fun i => term (c (20 * l + i)) r z (20 * l + i) n :=
      rsum_congr' 20 fun i hi => by rw [terms l hl i hi (n - 1) (by omega), show n - 1 + 1 = n by omega]
    rw [e] at rr
    have := self_add (rsum 20 fun i => term (c (20 * l + i)) r z (20 * l + i) n)
    grind
  have hW : (rsum 16 fun l => X l (sumAt n)) = W := by
    rw [rsum_congr' 16 fun l hl => sums l hl]
    exact (rsum_blocks (fun i => term (c i) r z i n) 20 16).symm
  have htotal : ∀ l, tsum reading 9 (seg 0) l ps [] ((List.range lanes).map fun l => ({ slot := .lit (sumAt n), lane := .fixed (.lit l) } : TTerm)) = W := by
    intro l
    rw [← hW, ← foldr_rsum]; simp only [tsum, List.foldr_map]
    have : ∀ k, Term.eval reading 9 (seg 0) l (({ slot := .lit (sumAt n), lane := .fixed (.lit k) } : TTerm).inst ps []) = X k (sumAt n) :=
      fun k => pow_one' _
    simp only [this]; rfl
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have rr := row_sum (l := 0) (regionRows ((leaveRow n).inst ps []) (by
      have : (1 - P 4 : Ex).eval ps [] ≠ 0 := by show 1 - (P 4).eval ps [] ≠ 0; rw [e4]; omega
      simp only [Many.eval, List.mem_append, if_neg this]
      exact .inr (.inr (List.mem_singleton_self _)))) (Nat.zero_le _) (by show 0 < 0 + 1; omega)
    have one : Limbs.eval reading Forest.one = 1 := by
      show Limbs.eval reading (Fibers.word 1) = _; rw [word_eval, up_one]
    simp only [htotal, tsum_cons, tsum_nil, evalGlobal, one, k0] at rr
    grind
  · have w4 : (P 4).eval ps [] ≠ 0 := by rw [e4]; exact h0
    have rr := row_sum (l := 0) (regionRows ((closeRow n).inst ps []) (by simp [Many.eval, w4]))
      (Nat.zero_le _) (by show 0 < 0 + 1; omega)
    have hclaim := copy_eq (linkOf (claimLink n) (by rw [hp]; simp [weightItems, Many.eval, w4, TItem.inst])) 0 (by decide)
    have hvalue := copy_eq (linkOf (valueLink n) (by rw [hp]; simp [weightItems, Many.eval, w4, TItem.inst])) 0 (by decide)
    have hclaim : at' (seg 0) (globalWord n + 0 * 8) = at' (seg 1) ((P 5).eval ps [] * 8 + 0 * 2 ^ 3) := hclaim
    have hvalue : at' (seg 0) (globalWord (n + 1) + 0 * 8) = at' (seg 1) ((P 6).eval ps [] + 0 * 2 ^ 3) := hvalue
    simp only [Nat.zero_mul, Nat.add_zero, e5, e6] at hclaim hvalue
    simp only [htotal, tsum_cons, tsum_nil, evalGlobal, k0, hclaim, hvalue] at rr
    grind

/-- Where the coefficients are the ring coefficients at `alpha`, the weight is
    the verifier's. -/
theorem weight_frobEval (alpha : E) (c r z : Nat → E) (n : Nat) (hc : ∀ i, i < 320 → c i = cAt alpha i) :
    (rsum 320 fun i => term (c i) r z i n) =
      frobEval (frobCoeffs (powersAlpha alpha)) ((List.range n).map r) ((List.range n).map z) 1 := by
  rw [frobEval_eq]
  refine rsum_congr' 320 fun i hi => ?_
  have one : ∀ i, sqIter (1 : E) i = 1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => show sqIter ((1 : E) * 1) i = 1; rw [show (1 : E) * 1 = 1 by grind]; exact ih
  show c i * _ = cAt alpha i * (sqIter (1 : E) i * _)
  rw [one, hc i hi, List.map_map, List.map_map]
  show _ = cAt alpha i * ((1 : E) * prodT ((List.range n).map fun j => 1 + r j) ((List.range n).map fun j => sqIter (z j) i))
  grind

end

#assert_std_axioms weight_sound weight_frobEval

end Dsig.Sheetpan.WeightSound
