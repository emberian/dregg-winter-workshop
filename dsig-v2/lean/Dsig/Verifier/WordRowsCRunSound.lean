import Dsig.Verifier.WordRowsCRun
import Dsig.Verifier.WiringCRunSound

/-! # The compiled word-row receiver is sound

`Dsig.Verifier.WordRowsC.receive` is what `dsig-slab` runs for `WordAndCo` after its header
(`word_rows_lean::receive`, called by `WordAndCo::verify_in`). `WordRowsCRun.receive_model` gives
its verdict at the model of `Dsig.Verifier.WordRowsCDyn` as the two final checks at the
specification's values. Here:

* `rows_lt`, `rows_nodup`: the active rows of a word system are distinct positions inside its
  row space (from the placement, `WordSys.placed_facts`), so the outer zero-check's row weight
  `WordSys.rowDot` at a Boolean point is the indicator of an active row;
* `eqLow_eq_sum`: the receiver's six-coordinate `eqLow` is `Σ_b eq(x, b) eq(y, b)`, the bit part
  of `eq`'s multilinear extension (characteristic two).
-/

namespace Dsig.Verifier.WordRowsCRunSound

open Dsig.Verifier.WordRowsC hiding zero one bit eqBit top roundNext
open Dsig.Verifier.WordRowsCDyn
open Dsig.Verifier.WordRowsCRun
open Dsig.Verifier.WordRowsSpec
open Dsig.Verifier.WordRowsCWords (decode WordsOk)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound (eqVec eqVec_eq_eqTab sumTo_comm_local sumTo_unique)
open Dsig.Verifier.WiringSpec (sumList sumList_map_congr)

set_option autoImplicit false

/-! ## The active rows are distinct positions in the row space -/

section rows

/-- Sub-cubes laid out consecutively from `c`, each listing increasing positions inside its own
interval `[base, base + 2^vars)`, list increasing positions. -/
theorem layoutFrom_sorted (g : Placed → List Nat) : ∀ (its : List Item) (c : Nat),
    (∀ P ∈ layoutFrom c its, (g P).Pairwise (· < ·) ∧ ∀ a ∈ g P, P.base ≤ a ∧ a < P.base + 2 ^ P.vars) →
    ((layoutFrom c its).flatMap g).Pairwise (· < ·)
  | [], _, _ => by simp [layoutFrom]
  | it :: rest, c, h => by
    simp only [layoutFrom, List.flatMap_cons]
    have h0 := h ⟨it.kind, it.tv, it.iv, c⟩ (by simp [layoutFrom])
    have hr : ∀ P ∈ layoutFrom (c + 2 ^ it.vars) rest,
        (g P).Pairwise (· < ·) ∧ ∀ a ∈ g P, P.base ≤ a ∧ a < P.base + 2 ^ P.vars :=
      fun P hP => h P (by simp [layoutFrom, hP])
    refine List.pairwise_append.2 ⟨h0.1, layoutFrom_sorted g rest _ hr, fun a ha b hb => ?_⟩
    obtain ⟨P, hP, hbP⟩ := List.mem_flatMap.1 hb
    obtain ⟨-, -, -, -, -, hbase, -⟩ := layoutFrom_mem rest _ P hP
    have h1 := (h0.2 a ha).2
    have h2 := ((hr P hP).2 b hbP).1
    have hv : (⟨it.kind, it.tv, it.iv, c⟩ : Placed).vars = it.vars := rfl
    simp only at h1
    rw [hv] at h1
    omega

/-- The rows of one placed sub-cube are increasing positions inside it. -/
theorem itemRows_sorted (S : WordSys) (P : Placed) (hP : P ∈ S.placed) :
    (S.itemRows (fun p _ => [p]) (fun _ _ p _ => [p]) P).Pairwise (· < ·) ∧
      ∀ a ∈ S.itemRows (fun p _ => [p]) (fun _ _ p _ => [p]) P, P.base ≤ a ∧ a < P.base + 2 ^ P.vars := by
  obtain ⟨-, -, hkind⟩ := S.placed_facts P hP
  have hv : P.vars = P.tv + P.iv := rfl
  unfold WordSys.itemRows
  rcases hkind with ⟨hk, hiv, hf⟩ | ⟨b, hk, hc, hT⟩
  · rw [hk]
    dsimp only
    have hpow : 2 ^ P.tv = 2 ^ P.vars := by rw [hv, hiv, Nat.add_zero]
    refine ⟨List.pairwise_flatMap.2 ⟨fun _ _ => List.pairwise_singleton _ _, ?_⟩, fun a ha => ?_⟩
    · refine (List.pairwise_lt_range).imp_of_mem (fun {i j} _ _ hij => ?_)
      intro x hx y hy
      simp only [List.mem_singleton] at hx hy
      omega
    · obtain ⟨i, hi, ha⟩ := List.mem_flatMap.1 ha
      simp only [List.mem_singleton, List.mem_range] at ha hi
      omega
  · rw [hk]
    dsimp only
    generalize S.blocks.getD b default = B at hc hT ⊢
    have hinner : ∀ k, ((List.range B.rows.length).flatMap fun t =>
        [P.base + (t + 2 ^ P.tv * k)]).Pairwise (· < ·) := fun k =>
      List.pairwise_flatMap.2 ⟨fun _ _ => List.pairwise_singleton _ _,
        (List.pairwise_lt_range).imp_of_mem (fun {i j} _ _ hij x hx y hy => by
          simp only [List.mem_singleton] at hx hy; omega)⟩
    have hmem : ∀ k a, a ∈ ((List.range B.rows.length).flatMap fun t => [P.base + (t + 2 ^ P.tv * k)]) →
        ∃ t, t < B.rows.length ∧ a = P.base + (t + 2 ^ P.tv * k) := fun k a ha => by
      obtain ⟨t, ht, ha⟩ := List.mem_flatMap.1 ha
      exact ⟨t, List.mem_range.1 ht, List.mem_singleton.1 ha⟩
    refine ⟨List.pairwise_flatMap.2 ⟨fun k _ => hinner k, ?_⟩, fun a ha => ?_⟩
    · refine (List.pairwise_lt_range).imp_of_mem (fun {k k'} _ _ hkk x hx y hy => ?_)
      obtain ⟨t, ht, rfl⟩ := hmem k x hx
      obtain ⟨t', -, rfl⟩ := hmem k' y hy
      have : 2 ^ P.tv * k + 2 ^ P.tv ≤ 2 ^ P.tv * k' := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hkk
      omega
    · obtain ⟨k, hk', ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨t, ht, rfl⟩ := hmem k a ha
      have hpos := pos_lt t k P.tv P.iv (by omega) (by have := List.mem_range.1 hk'; omega)
      rw [← hv] at hpos
      omega

/-- **The active rows of a word system are increasing positions**, sub-cube after sub-cube. -/
theorem rows_sorted (S : WordSys) : S.rows.Pairwise (· < ·) :=
  layoutFrom_sorted _ S.plan 0 (fun P hP => itemRows_sorted S P hP)

/-- **The active rows of a word system are distinct.** -/
theorem rows_nodup (S : WordSys) : S.rows.Nodup :=
  (rows_sorted S).imp (fun h => Nat.ne_of_lt h)

/-- **The active rows lie in the row space.** -/
theorem rows_lt (S : WordSys) : ∀ p ∈ S.rows, p < 2 ^ S.rowVars := by
  intro p hp
  obtain ⟨P, hP, hpP⟩ := List.mem_flatMap.1 hp
  exact itemRows_pos S (fun p _ => [p]) (fun _ _ p _ => [p]) id
    (fun _ _ _ h => List.mem_singleton.1 h) (fun _ _ _ _ _ h => List.mem_singleton.1 h) P hP p hpP

end rows

/-! ## `eqLow` is the bit part of `eq`'s multilinear extension -/

section eqlow

variable {F : Type} [LawfulCommRing F]

/-- `Π_u (1 + x_u + y_u)` over the shorter of the two lists. -/
def eqProd : List F → List F → F
  | a :: as, b :: bs => mul (add (add one a) b) (eqProd as bs)
  | _, _ => one

/-- **`Σ_{b < 2^n} eq(x, b) eq(y, b) = Π_u (1 + x_u + y_u)`** in characteristic two. -/
theorem eqVec_dot (h2 : Char2 F) : ∀ (x y : List F), x.length = y.length →
    sumTo (fun b => mul (eqVec x b) (eqVec y b)) (2 ^ x.length) = eqProd x y
  | [], [], _ => by show add zero (mul one one) = one; rw [zero_add, one_mul]
  | a :: as, b :: bs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, sumTo_mul_split]
    have e : ∀ hi, sumTo (fun lo => mul (eqVec (a :: as) (lo + 2 * hi)) (eqVec (b :: bs) (lo + 2 * hi))) 2 =
        mul (add (add one a) b) (mul (eqVec as hi) (eqVec bs hi)) := fun hi => by
      have e0 : (0 + 2 * hi) % 2 = 0 := by omega
      have e1 : (1 + 2 * hi) % 2 = 1 := by omega
      have d0 : (0 + 2 * hi) / 2 = hi := by omega
      have d1 : (1 + 2 * hi) / 2 = hi := by omega
      show add (add zero (mul (eqVec (a :: as) (0 + 2 * hi)) (eqVec (b :: bs) (0 + 2 * hi))))
        (mul (eqVec (a :: as) (1 + 2 * hi)) (eqVec (b :: bs) (1 + 2 * hi))) = _
      simp only [eqVec, e0, e1, d0, d1]
      simp only [Nat.zero_ne_one, ↓reduceIte]
      have : add (add zero (mul (mul (add one a) (eqVec as hi)) (mul (add one b) (eqVec bs hi))))
            (mul (mul a (eqVec as hi)) (mul b (eqVec bs hi))) =
          add (mul (add (add one a) b) (mul (eqVec as hi) (eqVec bs hi)))
            (add (mul (mul a b) (mul (eqVec as hi) (eqVec bs hi))) (mul (mul a b) (mul (eqVec as hi) (eqVec bs hi)))) := by
        field_alg
      rw [this, add_self_char2 h2, add_zero]
    rw [sumTo_congr _ (fun hi _ => e hi), sumTo_mul_left, eqVec_dot h2 as bs h]
    rfl
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)

omit [LawfulCommRing F] in
/-- **The receiver's `eqLow` is `Σ_{b < 64} eq(x, b) eq(y, b)`** for six coordinates each, in
characteristic two: the multilinear extension of `b ↦ eq(x, b)` at `y`. -/
theorem eqLow_eq_sum {F : Type} [LawfulField F] (h2 : Char2 F) (x y : List F) (hx : x.length = 6) (hy : y.length = 6) :
    eqLow x y = sumTo (fun b => mul (eqVec x b) (eqVec y b)) 64 := by
  rw [show (64 : Nat) = 2 ^ x.length by rw [hx], eqVec_dot h2 x y (by rw [hx, hy])]
  match x, y, hx, hy with
  | [x0, x1, x2, x3, x4, x5], [y0, y1, y2, y3, y4, y5], _, _ =>
    simp only [eqLow, eqProd, List.range_succ, List.range_zero, List.nil_append, List.foldl_cons,
      List.foldl_nil, List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
    generalize add (add one x0) y0 = c0
    generalize add (add one x1) y1 = c1
    generalize add (add one x2) y2 = c2
    generalize add (add one x3) y3 = c3
    generalize add (add one x4) y4 = c4
    generalize add (add one x5) y5 = c5
    field_alg

omit [LawfulCommRing F] in
/-- `eqLow x y` is the multilinear extension of `b ↦ eq(x, b)` at `y`. -/
theorem eqLow_eq_mle {F : Type} [LawfulField F] (h2 : Char2 F) (x y : List F) (hx : x.length = 6)
    (hy : y.length = 6) : eqLow x y = mle (fun b => eqVec x b) y := by
  rw [eqLow_eq_sum h2 x y hx hy, ← sum_eq_mul_eq_mle y, hy]
  exact sumTo_congr _ fun b _ => by rw [eqVec_eq_eqTab h2 y, mul_comm]

end eqlow

/-! ## The tables the receiver's checks are about -/

section tables

variable {F : Type} [LawfulField F]

/-- The side weights that select side `s` alone. -/
def unitSides (s : Nat) : List F := (List.range 3).map fun k => if k = s then one else zero

/-- The combination of the three sides with weights `sides` at bit-row `y = 64 · row + bit`, on
the table `m` (`m (64 · word + bit)` the bit of a word): `Σ_x M(y, x) m(x)` over the shifted
words the system reads, plus the constants' bit column. -/
def sideComb (W : WordSys) (m : Nat → F) (sides : List F) (y : Nat) : F :=
  add (sumTo (fun x => mul (matrix W.entries sides y x) (m x)) (2 ^ (6 + W.wordVars)))
    (column W.consts sides y)

/-- Side `s` (`A`, `B`, `C` for `0, 1, 2`) at bit-row `y`: the XOR of its shifted words and its
constant, read from `m`. -/
def sideVal (W : WordSys) (m : Nat → F) (s y : Nat) : F := sideComb W m (unitSides s) y

/-- `A · B + C` at bit-row `y`; a row `(A & B) ^ C = 0` holds of a Boolean `m` exactly when
this is zero at its 64 bits. -/
def gateAt (W : WordSys) (m : Nat → F) (y : Nat) : F :=
  add (mul (sideVal W m 0 y) (sideVal W m 1 y)) (sideVal W m 2 y)

/-- The gate on the bit-rows of active rows (with multiplicity), zero elsewhere. -/
def maskedGate (W : WordSys) (m : Nat → F) (y : Nat) : F :=
  sumList (W.rows.map fun p => if y / 64 = p then gateAt W m y else zero)

/-- The outer zero-check's weight at `τ`: `eq(τ, y)` on the bit-rows of active rows. -/
def rowMask (W : WordSys) (τ : List F) (y : Nat) : F :=
  sumList (W.rows.map fun p => if y / 64 = p then eqVec τ y else zero)

/-- The outer sum-check's summand: `rowMask · A · B + rowMask · C`. -/
def outerTerms (W : WordSys) (m : Nat → F) (τ : List F) : List (Term F) :=
  [(one, [Factor.full (rowMask W τ), Factor.full (sideVal W m 0), Factor.full (sideVal W m 1)]),
   (one, [Factor.full (rowMask W τ), Factor.full (sideVal W m 2)])]

/-- The inner sum-check's summand at the outer point `r`: the step weight's column times `m`. -/
def innerTerms (W : WordSys) (m : Nat → F) (sides r : List F) : List (Term F) :=
  [(one, [Factor.full (fun x => mle (fun y => matrix W.entries sides y x) r), Factor.full m])]

theorem unitSides_getD (s k : Nat) :
    sideW (unitSides s : List F) k = if k < 3 ∧ k = s then one else zero := by
  unfold sideW unitSides
  by_cases hk : k < 3
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; simp [hk]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; simp [hk]

theorem sideW_sidesOf (γ : F) (k : Nat) :
    sideW (sidesOf γ) k = add (add (sideW (unitSides 0) k) (mul γ (sideW (unitSides 1) k)))
      (mul (mul γ γ) (sideW (unitSides 2) k)) := by
  simp only [unitSides_getD]
  rcases k with _ | _ | _ | k
  · show one = _; simp; field_alg
  · show γ = _; simp; field_alg
  · show mul γ γ = _; simp; field_alg
  · show zero = _; simp; field_alg

theorem ite_lin3 (P : Prop) [Decidable P] (γ a b c d : F) (h : a = add (add b (mul γ c)) (mul (mul γ γ) d)) :
    (if P then a else zero) =
      add (add (if P then b else zero) (mul γ (if P then c else zero))) (mul (mul γ γ) (if P then d else zero)) := by
  by_cases hP : P
  · simp only [ite_eq_left hP]; exact h
  · simp only [ite_eq_right hP]; field_alg

theorem cell_sidesOf (γ : F) (e : Entry) (y x : Nat) :
    e.cell (sidesOf γ) y x = add (add (e.cell (unitSides 0) y x) (mul γ (e.cell (unitSides 1) y x)))
      (mul (mul γ γ) (e.cell (unitSides 2) y x)) :=
  ite_lin3 _ γ _ _ _ _ (sideW_sidesOf γ e.side)

theorem constCell_sidesOf (γ : F) (c : ConstEntry) (y : Nat) :
    c.cell (sidesOf γ) y = add (add (c.cell (unitSides 0) y) (mul γ (c.cell (unitSides 1) y)))
      (mul (mul γ γ) (c.cell (unitSides 2) y)) :=
  ite_lin3 _ γ _ _ _ _ (sideW_sidesOf γ c.side)

/-- `Σ (a + γ b + γ² c) = Σ a + γ Σ b + γ² Σ c` over a list. -/
theorem sumList_lin3 {α : Type} (l : List α) (γ : F) (f g h : α → F) :
    sumList (l.map fun a => add (add (f a) (mul γ (g a))) (mul (mul γ γ) (h a))) =
      add (add (sumList (l.map f)) (mul γ (sumList (l.map g)))) (mul (mul γ γ) (sumList (l.map h))) := by
  rw [sumList_add, sumList_add, sumList_mul_left, sumList_mul_left]

/-- `Σ (a + γ b + γ² c) = Σ a + γ Σ b + γ² Σ c` over a range. -/
theorem sumTo_lin3 (n : Nat) (γ : F) (f g h : Nat → F) :
    sumTo (fun a => add (add (f a) (mul γ (g a))) (mul (mul γ γ) (h a))) n =
      add (add (sumTo f n) (mul γ (sumTo g n))) (mul (mul γ γ) (sumTo h n)) := by
  rw [sumTo_add, sumTo_add, sumTo_mul_left, sumTo_mul_left]

/-- **The inner claim's sides are the three sides weighted `1, γ, γ²`.** -/
theorem sideComb_sidesOf (W : WordSys) (m : Nat → F) (γ : F) (y : Nat) :
    sideComb W m (sidesOf γ) y =
      add (add (sideVal W m 0 y) (mul γ (sideVal W m 1 y))) (mul (mul γ γ) (sideVal W m 2 y)) := by
  unfold sideVal sideComb
  have hM : ∀ x, mul (matrix W.entries (sidesOf γ) y x) (m x) =
      add (add (mul (matrix W.entries (unitSides 0) y x) (m x)) (mul γ (mul (matrix W.entries (unitSides 1) y x) (m x))))
        (mul (mul γ γ) (mul (matrix W.entries (unitSides 2) y x) (m x))) := fun x => by
    unfold matrix
    rw [sumList_map_congr _ _ _ (fun e _ => cell_sidesOf γ e y x), sumList_lin3]
    field_alg
  have hC : column W.consts (sidesOf γ) y = add (add (column W.consts (unitSides 0) y)
      (mul γ (column W.consts (unitSides 1) y))) (mul (mul γ γ) (column W.consts (unitSides 2) y)) := by
    unfold column
    rw [sumList_map_congr _ _ _ (fun c _ => constCell_sidesOf γ c y), sumList_lin3]
  rw [sumTo_congr _ (fun x _ => hM x), sumTo_lin3, hC]
  field_alg

/-- The multilinear extension of `f + γ g + γ² h`. -/
theorem mle_lin3 (γ : F) (f g h : Nat → F) (r : List F) :
    mle (fun y => add (add (f y) (mul γ (g y))) (mul (mul γ γ) (h y))) r =
      add (add (mle f r) (mul γ (mle g r))) (mul (mul γ γ) (mle h r)) := by
  rw [← sum_eq_mul_eq_mle r, ← sum_eq_mul_eq_mle r f, ← sum_eq_mul_eq_mle r g, ← sum_eq_mul_eq_mle r h,
    ← sumTo_lin3]
  exact sumTo_congr _ fun y _ => by field_alg

/-- **The inner sum-check's target.** At an outer point of `6 + rowVars` coordinates, the
extension of the sides weighted `sides` is the inner summand's sum plus the constant offset. -/
theorem inner_target (h2 : Char2 F) (W : WordSys) (m : Nat → F) (sides r : List F)
    (hr : r.length = 6 + W.rowVars) :
    mle (sideComb W m sides) r = add (cubeSum (innerTerms W m sides r) (6 + W.wordVars)) (W.constSum sides r) := by
  rw [WordSys.constSum_eq_mle h2 W sides r hr, ← sum_eq_mul_eq_mle r, ← sum_eq_mul_eq_mle r (column W.consts sides)]
  unfold sideComb
  rw [sumTo_congr _ (fun y _ => left_distrib _ _ _), sumTo_add]
  congr 1
  rw [sumTo_congr _ (fun y _ => (sumTo_mul_left _ _ _).symm), sumTo_comm_local]
  unfold cubeSum
  apply sumTo_congr
  intro x _
  simp only [innerTerms, evalTerms, prodAt, Factor.full]
  rw [← sum_eq_mul_eq_mle r (fun y => matrix W.entries sides y x),
    show ∀ a b : F, add (mul one (mul a (mul b one))) zero = mul b a from fun a b => by field_alg,
    ← sumTo_mul_left]
  exact sumTo_congr _ fun y _ => by field_alg

/-- **The inner sum-check's final value** is the step weight times the extension of `m`. -/
theorem evalMle_inner (h2 : Char2 F) (W : WordSys) (hok : W.ok) (m : Nat → F) (sides r ρ : List F)
    (hr : r.length = 6 + W.rowVars) (hρ : ρ.length = 6 + W.wordVars) :
    evalMle (innerTerms W m sides r) ρ = mul (W.weight sides r ρ) (mle m ρ) := by
  rw [WordSys.weight_eq_mle h2 W hok sides r ρ hr hρ]
  simp only [innerTerms, evalMle, prodMle, Factor.full]
  field_alg

theorem evalMle_outer (W : WordSys) (m : Nat → F) (τ r : List F) :
    evalMle (outerTerms W m τ) r = mul (mle (rowMask W τ) r)
      (add (mul (mle (sideVal W m 0) r) (mle (sideVal W m 1) r)) (mle (sideVal W m 2) r)) := by
  simp only [outerTerms, evalMle, prodMle, Factor.full]
  field_alg

/-- **The outer sum-check's sum is the masked gate's extension at `τ`.** -/
theorem cubeSum_outer (h2 : Char2 F) (W : WordSys) (m : Nat → F) (τ : List F) (n : Nat)
    (hτ : τ.length = n) :
    cubeSum (outerTerms W m τ) n = mle (maskedGate W m) τ := by
  rw [← sum_eq_mul_eq_mle τ, hτ]
  unfold cubeSum
  apply sumTo_congr
  intro y _
  simp only [outerTerms, evalTerms, prodAt, Factor.full]
  unfold maskedGate rowMask
  rw [← sumList_mul_left, ← eqVec_eq_eqTab h2]
  have : ∀ g : F, mul (sumList (W.rows.map fun p => if y / 64 = p then eqVec τ y else zero)) g =
      sumList (W.rows.map fun p => mul (eqVec τ y) (if y / 64 = p then g else zero)) := fun g => by
    rw [mul_comm, ← sumList_mul_left]
    exact sumList_map_congr _ _ _ fun p _ => by split <;> field_alg
  rw [show ∀ a b c d : F, add (mul one (mul a (mul b (mul c one)))) (add (mul one (mul a (mul d one))) zero)
      = mul a (add (mul b c) d) from fun a b c d => by field_alg, this]
  rfl

/-- **The outer weight's extension** at `r` is `eqLow(τ_j, r_j) · rowDot(τ_i, r_i)`, the value
the receiver's outer check multiplies by. -/
theorem mle_rowMask (h2 : Char2 F) (W : WordSys) (τ r : List F) (hτ : τ.length = 6 + W.rowVars)
    (hr : r.length = 6 + W.rowVars) :
    mle (rowMask W τ) r = mul (eqLow (τ.take 6) (r.take 6)) (W.rowDot (τ.drop 6) (r.drop 6)) := by
  rw [← sum_eq_mul_eq_mle r, hr]
  unfold rowMask
  rw [sumTo_congr _ (fun y _ => by rw [← sumList_mul_left]), sumTo_sumList]
  unfold WordSys.rowDot
  rw [← sumList_mul_left]
  apply sumList_map_congr
  intro p hp
  have hpl := rows_lt W p hp
  rw [show 2 ^ (6 + W.rowVars) = 64 * 2 ^ W.rowVars by rw [Nat.pow_add], sumTo_mul_split _ 64]
  rw [sumTo_unique _ _ p hpl (fun hi _ hne => sumTo_eq_zero _ fun lo hlo => by
    rw [ite_eq_right (show ¬ ((lo + 64 * hi) / 64 = p) by omega), LawfulCommRing.mul_zero])]
  rw [eqLow_eq_sum h2 _ _ (by simp; omega) (by simp; omega), mul_comm (sumTo _ _), ← sumTo_mul_left]
  apply sumTo_congr
  intro lo hlo
  rw [ite_eq_left (show (lo + 64 * p) / 64 = p by omega), ← eqVec_eq_eqTab h2 r,
    eqVec_split r lo p (by omega) hlo, eqVec_split τ lo p (by omega) hlo]
  field_alg

/-- In a list without repeats, the indicator sum at a member is the value. -/
theorem sumList_ite_nodup {α : Type} [DecidableEq α] (v : F) (p : α) :
    ∀ l : List α, l.Nodup → p ∈ l → sumList (l.map fun q => if p = q then v else zero) = v
  | [], _, h => absurd h (by simp)
  | q :: l, hn, hp => by
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, sumList]
    by_cases hq : p = q
    · subst hq
      rw [ite_eq_left rfl, sumList_map_congr l _ (fun _ => zero) (fun q' hq' =>
        ite_eq_right (by intro h; subst h; exact hn.1 hq'))]
      have : sumList (l.map fun _ => (zero : F)) = zero := by
        induction l with
        | nil => rfl
        | cons _ _ ih => simp only [List.map_cons, sumList]; rw [ih (by simp_all) (by simp_all), add_zero]
      rw [this, add_zero]
    · rw [ite_eq_right hq, zero_add]
      exact sumList_ite_nodup v p l hn.2 (by simpa [hq] using hp)

/-- **A false active row makes the masked gate nonzero** at one of its bits. -/
theorem maskedGate_ne (W : WordSys) (m : Nat → F)
    (hfalse : ∃ p ∈ W.rows, ∃ b, b < 64 ∧ gateAt W m (64 * p + b) ≠ zero) :
    ∃ y, y < 2 ^ (6 + W.rowVars) ∧ maskedGate W m y ≠ zero := by
  obtain ⟨p, hp, b, hb, hg⟩ := hfalse
  have hpl := rows_lt W p hp
  refine ⟨64 * p + b, by rw [Nat.pow_add]; omega, ?_⟩
  unfold maskedGate
  rw [show (64 * p + b) / 64 = p by omega, sumList_ite_nodup _ p W.rows (rows_nodup W) hp]
  exact hg

end tables

#assert_std_axioms layoutFrom_sorted itemRows_sorted rows_sorted rows_nodup rows_lt eqVec_dot eqLow_eq_sum eqLow_eq_mle
  sideComb_sidesOf mle_lin3 inner_target evalMle_inner evalMle_outer cubeSum_outer mle_rowMask maskedGate_ne

end Dsig.Verifier.WordRowsCRunSound
