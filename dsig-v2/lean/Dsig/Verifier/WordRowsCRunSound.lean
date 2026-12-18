import Dsig.Verifier.WordRowsCRun
import Dsig.Verifier.WiringCRunSound

/-! # The compiled word-row receiver is sound

`Dsig.Verifier.WordRowsC.receive` is what `dsig-slab` runs for `WordAndCo` and `SimdWordAndCo`
after their headers (`word_rows_lean::receive`, called by their `verify_in`; the lane variables
are statement word `7`). `WordRowsCRun.receive_model` gives its verdict at the model of
`Dsig.Verifier.WordRowsCDyn` as the two final checks at the specification's values. Here:

* `rows_lt`, `rows_nodup`: the active rows of a word system are distinct positions inside its
  row space (from the placement, `WordSys.placed_facts`), so the outer zero-check's row weight
  `WordSys.rowDot` at a Boolean point is the indicator of an active row;
* `eqLow_eq_sum`: the receiver's six-coordinate `eqLow` is `Σ_b eq(x, b) eq(y, b)`, the bit part
  of `eq`'s multilinear extension (characteristic two);
* `sideVal`, `gateAt`: the sides `A, B, C` of the decoded system at a bit-row of a table `m` and
  the gate `A · B + C` a false row makes nonzero; `outerTerms`, `innerTerms`: the summands of the
  receiver's two sum-checks, with `cubeSum_outer`, `mle_rowMask`, `inner_target`,
  `evalMle_inner` relating them to what the receiver computes;
* `lane`, `laneFold`, `sideValL`, `maskedGateL`, `rowMaskL`: the same tables over the `n + lv`
  outer variables, lane `y / 2^n` at bit-row `y % 2^n`, with `mle_rowMaskL` (the row weight
  times `eq(τ_l, r_l)`), `mle_sideValL` (the lanes' sides at `r` are the sides of the lanes
  folded at `r_l`) and `mle_laneFold` (`m*~(ρ) = m~(ρ ‖ r_l)`);
* `accept_reads`: what an accepting run says at a tuple `τ ‖ r ‖ γ ‖ ρ` (`receive_model` read
  there);
* `receive_sound_lanes`: the count, for any lane count. Over the challenge tuples, the compiled
  receiver accepts a table one of whose lanes has a false active row, with a true claim on the
  segment, on at most `(N + 3N + 2 + 2(6 + wv)) |S|^(2N + 1 + 6 + wv) / |S|` of them
  (`N = 6 + rowVars + lv`), for every prover strategy; `receive_sound` is its flat case. Both
  are theorems about the definition that runs, at the model of `Dsig.Verifier.WordRowsCDyn`.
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
open Dsig.Spine.IntMulSound (scRunC scStratC scRun_stratC)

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

/-- Lane `l` of a table whose lanes have `K` variables each: `x ↦ m (x + 2^K l)`. -/
def lane (m : Nat → F) (K l : Nat) : Nat → F := fun x => m (x + 2 ^ K * l)

/-- The lanes folded at `rl`: `x ↦ Σ_l eq(rl, l) m (x + 2^K l)`, the table the inner sum-check
reads after the outer rounds fixed the lane coordinates at `rl`. -/
def laneFold (m : Nat → F) (K : Nat) (rl : List F) : Nat → F := fun x => mle (fun l => m (x + 2 ^ K * l)) rl

/-- Side `s` at the outer index `y` of `n + lv` variables (`n = 6 + rowVars`): lane `y / 2^n` of
`m` (its words have `6 + wv` variables) at bit-row `y % 2^n`. -/
def sideValL (W : WordSys) (m : Nat → F) (n s y : Nat) : F :=
  sideVal W (lane m (6 + W.wordVars) (y / 2 ^ n)) s (y % 2 ^ n)

/-- The masked gate of lane `y / 2^n` at bit-row `y % 2^n`. -/
def maskedGateL (W : WordSys) (m : Nat → F) (n y : Nat) : F :=
  maskedGate W (lane m (6 + W.wordVars) (y / 2 ^ n)) (y % 2 ^ n)

/-- The outer weight over `n + lv` variables: the row mask at `τ`'s first `n` coordinates times
`eq` of the lane coordinates. -/
def rowMaskL (W : WordSys) (n : Nat) (τ : List F) (y : Nat) : F :=
  mul (rowMask W (τ.take n) (y % 2 ^ n)) (eqVec (τ.drop n) (y / 2 ^ n))

/-- The outer sum-check's summand over `n + lv` variables: `rowMaskL · A · B + rowMaskL · C`, the
sides of each lane. -/
def outerTerms (W : WordSys) (m : Nat → F) (n : Nat) (τ : List F) : List (Term F) :=
  [(one, [Factor.full (rowMaskL W n τ), Factor.full (sideValL W m n 0), Factor.full (sideValL W m n 1)]),
   (one, [Factor.full (rowMaskL W n τ), Factor.full (sideValL W m n 2)])]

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

theorem evalMle_outer (W : WordSys) (m : Nat → F) (n : Nat) (τ r : List F) :
    evalMle (outerTerms W m n τ) r = mul (mle (rowMaskL W n τ) r)
      (add (mul (mle (sideValL W m n 0) r) (mle (sideValL W m n 1) r)) (mle (sideValL W m n 2) r)) := by
  simp only [outerTerms, evalMle, prodMle, Factor.full]
  field_alg

/-- An indicator sum times `g` is the value times the indicator sum of `g`. -/
theorem sumList_ite_mul (l : List Nat) (k : Nat) (a g : F) :
    mul (sumList (l.map fun p => if k = p then a else zero)) g =
      mul a (sumList (l.map fun p => if k = p then g else zero)) := by
  rw [mul_comm, ← sumList_mul_left, ← sumList_mul_left]
  exact sumList_map_congr _ _ _ fun p _ => by split <;> field_alg

/-- **The outer sum-check's sum is the lanes' masked gate's extension at `τ`** (`N = n + lv`
variables, lane `y / 2^n` at bit-row `y % 2^n`). -/
theorem cubeSum_outer (h2 : Char2 F) (W : WordSys) (m : Nat → F) (n : Nat) (τ : List F) (N : Nat)
    (hτ : τ.length = N) (hn : n ≤ N) :
    cubeSum (outerTerms W m n τ) N = mle (maskedGateL W m n) τ := by
  rw [← sum_eq_mul_eq_mle τ, hτ]
  unfold cubeSum
  apply sumTo_congr
  intro y _
  simp only [outerTerms, evalTerms, prodAt, Factor.full]
  have hl : (τ.take n).length = n := by simp; omega
  rw [← eqVec_eq_eqTab h2, WiringSumsSplit.eqVec_split τ n y (by omega), eqVec_mod (τ.take n) y, hl]
  unfold maskedGateL maskedGate rowMaskL rowMask sideValL gateAt
  generalize y % 2 ^ n = yl
  generalize y / 2 ^ n = yh
  rw [show ∀ R e A B C : F, add (mul one (mul (mul R e) (mul A (mul B one))))
      (add (mul one (mul (mul R e) (mul C one))) zero) = mul e (mul R (add (mul A B) C))
      from fun _ _ _ _ _ => by field_alg, sumList_ite_mul]
  field_alg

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

theorem split_mod {n lo : Nat} (hi : Nat) (hlo : lo < 2 ^ n) : (lo + 2 ^ n * hi) % 2 ^ n = lo := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]

theorem split_div {n lo : Nat} (hi : Nat) (hlo : lo < 2 ^ n) : (lo + 2 ^ n * hi) / 2 ^ n = hi := by
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlo, Nat.zero_add]

/-- **A false active row of one lane makes the lanes' masked gate nonzero.** -/
theorem maskedGateL_ne (W : WordSys) (m : Nat → F) (lv : Nat)
    (hfalse : ∃ l, l < 2 ^ lv ∧ ∃ p ∈ W.rows, ∃ b, b < 64 ∧
      gateAt W (lane m (6 + W.wordVars) l) (64 * p + b) ≠ zero) :
    ∃ y, y < 2 ^ (6 + W.rowVars + lv) ∧ maskedGateL W m (6 + W.rowVars) y ≠ zero := by
  obtain ⟨l, hl, hf⟩ := hfalse
  obtain ⟨y, hy, hne⟩ := maskedGate_ne W _ hf
  refine ⟨y + 2 ^ (6 + W.rowVars) * l, ?_, ?_⟩
  · have h1 : 2 ^ (6 + W.rowVars) * (l + 1) ≤ 2 ^ (6 + W.rowVars) * 2 ^ lv := Nat.mul_le_mul_left _ hl
    rw [Nat.mul_succ] at h1
    rw [Nat.pow_add 2 (6 + W.rowVars) lv]
    omega
  · unfold maskedGateL
    rw [split_mod l hy, split_div l hy]
    exact hne

/-- `Π_{u < k} (1 + x_u + y_u)` is `prodTo` of the factors. -/
theorem eqLanes_prodTo (x y : List F) : ∀ k,
    eqLanes x y k = prodTo (fun u => add (add one (x.getD u zero)) (y.getD u zero)) k
  | 0 => rfl
  | k + 1 => by
    unfold eqLanes
    rw [List.range_succ, List.foldl_append]
    show mul ((List.range k).foldl _ one) _ = _
    rw [show (List.range k).foldl _ one = eqLanes x y k from rfl, eqLanes_prodTo x y k]
    rfl

theorem eqProd_prodTo : ∀ (x y : List F), x.length = y.length →
    eqProd x y = prodTo (fun u => add (add one (x.getD u zero)) (y.getD u zero)) x.length
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.length_cons, prodTo_succ_left]
    show mul _ (eqProd as bs) = _
    rw [eqProd_prodTo as bs h]
    rfl
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)

/-- The receiver's `eqLanes` of `k` coordinates each is `eqProd`. -/
theorem eqLanes_eq (x y : List F) (k : Nat) (hx : x.length = k) (hy : y.length = k) :
    eqLanes x y k = eqProd x y := by
  rw [eqLanes_prodTo, eqProd_prodTo x y (hx.trans hy.symm), hx]

/-- **The outer weight's extension over the lanes** at `r` is the row weight's at the first `n`
coordinates times `eq(τ_l, r_l)`, the value the receiver's outer check multiplies by. -/
theorem mle_rowMaskL (h2 : Char2 F) (W : WordSys) (τ r : List F) (n lv : Nat) (hn : n = 6 + W.rowVars)
    (hτ : τ.length = n + lv) (hr : r.length = n + lv) :
    mle (rowMaskL W n τ) r = mul (mul (eqLow ((τ.take n).take 6) ((r.take n).take 6))
      (W.rowDot ((τ.take n).drop 6) ((r.take n).drop 6))) (eqProd (τ.drop n) (r.drop n)) := by
  have hrn : (r.take n).length = n := by simp; omega
  have hτn : (τ.take n).length = n := by simp; omega
  conv => lhs; rw [← List.take_append_drop n r]
  rw [mle_append, hrn]
  have e : ∀ hi, mle (fun lo => rowMaskL W n τ (lo + 2 ^ n * hi)) (r.take n) =
      mul (eqVec (τ.drop n) hi) (mle (rowMask W (τ.take n)) (r.take n)) := fun hi => by
    rw [← mle_scale]
    apply mle_congr
    intro lo hlo
    rw [hrn] at hlo
    unfold rowMaskL
    rw [split_mod hi hlo, split_div hi hlo, mul_comm]
  rw [funext e, mle_scale_right, mle_rowMask h2 W _ _ (by rw [hτn, hn]) (by rw [hrn, hn]), mul_comm]
  congr 1
  rw [← sum_eq_mul_eq_mle, ← eqVec_dot h2 (τ.drop n) (r.drop n) (by simp; omega),
    show (τ.drop n).length = (r.drop n).length by simp; omega]
  exact sumTo_congr _ fun b _ => by rw [← eqVec_eq_eqTab h2, mul_comm]

/-- **The sides over the lanes**: the extension of side `s` of every lane at `r` is the extension
of side `s` of the lanes folded at `r_l` (`laneFold`) at the first `n` coordinates. -/
theorem mle_sideValL (W : WordSys) (m : Nat → F) (n s : Nat) (r : List F) (hn : n ≤ r.length) :
    mle (sideValL W m n s) r = mle (sideVal W (laneFold m (6 + W.wordVars) (r.drop n)) s) (r.take n) := by
  have hrn : (r.take n).length = n := by simp; omega
  conv => lhs; rw [← List.take_append_drop n r]
  rw [mle_append, hrn]
  have e : ∀ hi, mle (fun lo => sideValL W m n s (lo + 2 ^ n * hi)) (r.take n) =
      mle (fun lo => sideVal W (lane m (6 + W.wordVars) hi) s lo) (r.take n) := fun hi => by
    apply mle_congr
    intro lo hlo
    rw [hrn] at hlo
    unfold sideValL
    rw [split_mod hi hlo, split_div hi hlo]
  rw [funext e, mle_swap (fun hi lo => sideVal W (lane m (6 + W.wordVars) hi) s lo)]
  congr 1
  funext lo
  unfold sideVal sideComb lane laneFold
  rw [mle_add, mle_const,
    mle_sumTo (fun x hi => mul (matrix W.entries (unitSides s) lo x) (m (x + 2 ^ (6 + W.wordVars) * hi)))]
  congr 1
  exact sumTo_congr _ fun x _ => mle_scale _ _ _

/-- **The claimed value over the lanes**: `m~(ρ ‖ r_l)` is the folded table's extension at `ρ`. -/
theorem mle_laneFold (m : Nat → F) (ρ rl : List F) :
    mle (laneFold m ρ.length rl) ρ = mle m (ρ ++ rl) := by
  rw [mle_append]
  unfold laneFold
  exact mle_swap (fun lo hi => m (lo + 2 ^ ρ.length * hi)) ρ rl

end tables

/-! ## Counting pieces -/

section counting

open Dsig.Verifier.WiringCRunSound (filter_len_mono)

variable {F : Type} [LawfulField F]

/-- `a + γ b + γ² c`. -/
def linAt (a b c γ : F) : F := add (add a (mul γ b)) (mul (mul γ γ) c)

omit [LawfulField F] in
theorem tuples_one {α : Type} (S : List α) : tuples S 1 = S.map fun r => [r] := by
  show S.flatMap (fun r => [([] : List α)].map fun rs => r :: rs) = _
  induction S with
  | nil => rfl
  | cons a S ih =>
    simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.singleton_append] at ih ⊢
    rw [ih]

omit [LawfulField F] in
theorem count_one {α : Type} (S : List α) (d : α) (q : α → Bool) :
    ((tuples S 1).filter fun g => q (g.getD 0 d)).length = (S.filter q).length := by
  rw [tuples_one, List.filter_map, List.length_map]
  rfl

/-- **Two quadratics in `γ` that differ agree at at most two challenges.** -/
theorem quad_count [DecidableEq F] (S : List F) (hS : S.Nodup) (a b c a' b' c' : F)
    (hne : ¬ (a = a' ∧ b = b' ∧ c = c')) :
    (S.filter fun γ => decide (linAt a b c γ = linAt a' b' c' γ)).length ≤ 2 := by
  have hnz : ∃ e ∈ [sub a a', sub b b', sub c c'], e ≠ zero := by
    by_cases ha : a = a'
    · by_cases hb : b = b'
      · exact ⟨sub c c', by simp, fun h0 => hne ⟨ha, hb, eq_of_sub_eq_zero h0⟩⟩
      · exact ⟨sub b b', by simp, fun h0 => hb (eq_of_sub_eq_zero h0)⟩
    · exact ⟨sub a a', by simp, fun h0 => ha (eq_of_sub_eq_zero h0)⟩
  refine Nat.le_trans (length_filter_mono S _ _ fun γ _ hγ => ?_)
    (schwartzZippel_roots_le_deg 2 ⟨[sub a a', sub b b', sub c c']⟩ S hS (by simp) hnz)
  have h : linAt a b c γ = linAt a' b' c' γ := of_decide_eq_true hγ
  apply decide_eq_true
  have e : UniPoly.eval ⟨[sub a a', sub b b', sub c c']⟩ γ = sub (linAt a b c γ) (linAt a' b' c' γ) := by
    show add (sub a a') (mul γ (add (sub b b') (mul γ (add (sub c c') (mul γ zero))))) = _
    unfold linAt
    field_alg
  rw [e, h, LawfulCommRing.sub_self]

/-- The nodes `0, 1, a, a + 1` are distinct for `a ∉ {0, 1}` in characteristic two. -/
theorem nodes_distinct (h2 : Char2 F) (a : F) (h0 : a ≠ zero) (h1 : a ≠ one) :
    NodesDistinct (wNode a) 4 := by
  have f1 : (zero : F) ≠ one := LawfulIntegralDomain.zero_ne_one
  have f2 : add a one ≠ zero := fun h => h1 (WiringCRun.eq_of_add_eq_zero h2 a one h)
  have f3 : add a one ≠ one := fun h => h0 (by
    have := congrArg (fun x => add x one) h
    simpa only [add_assoc, add_self_char2 h2, add_zero] using this)
  have f4 : a ≠ add a one := fun h => f1 (by
    have := congrArg (add a) h
    rwa [add_self_char2 h2, add_cancel_left_char2 h2] at this)
  intro i j hi hj h
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
  simp only [wNode, Nat.reduceEqDiff, reduceIte] at h
  all_goals first
    | rfl
    | exact absurd h f1
    | exact absurd h.symm f1
    | exact absurd h.symm h0
    | exact absurd h h0
    | exact absurd h.symm f2
    | exact absurd h f2
    | exact absurd h.symm h1
    | exact absurd h h1
    | exact absurd h.symm f3
    | exact absurd h f3
    | exact absurd h f4
    | exact absurd h.symm f4

variable (W : WordSys) (m : Nat → F)

theorem outer_valid (n : Nat) (τ : List F) : TermsValid (outerTerms W m n τ) := by
  intro t ht f hf
  simp only [outerTerms, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact Factor.full_valid _
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl <;> exact Factor.full_valid _

theorem outer_deg (n : Nat) (τ : List F) : ∀ t ∈ outerTerms W m n τ, ∀ i, termDeg t i ≤ 3 := by
  intro t ht i
  simp only [outerTerms, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl <;> simp [termDeg, Factor.full]

theorem inner_valid (sides r : List F) : TermsValid (innerTerms W m sides r) := by
  intro t ht f hf
  simp only [innerTerms, List.mem_cons, List.mem_nil_iff, or_false] at ht
  subst ht
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> exact Factor.full_valid _

theorem inner_deg (sides r : List F) : ∀ t ∈ innerTerms W m sides r, ∀ i, termDeg t i ≤ 2 := by
  intro t ht i
  simp only [innerTerms, List.mem_cons, List.mem_nil_iff, or_false] at ht
  subst ht
  simp [termDeg, Factor.full]

end counting

/-! ## Reading a challenge tuple -/

section reading

variable {F : Type} [LawfulField F]

/-- The environment with the challenges `ch`. -/
def withCh (env : Env F) (ch : List F) : Env F := { env with ch := ch }

theorem nodeRun_congr (a : F) (Q1 Q2 : List F → List F) : ∀ (rs pref : List F) (c : F),
    (∀ j, j < rs.length → Q1 (pref ++ rs.take j) = Q2 (pref ++ rs.take j)) →
    nodeRun a Q1 pref c rs = nodeRun a Q2 pref c rs
  | [], _, _, _ => rfl
  | r :: rs, pref, c, h => by
    have h0 : Q1 pref = Q2 pref := by simpa using h 0 (by simp)
    simp only [nodeRun]
    rw [h0]
    exact nodeRun_congr a Q1 Q2 rs (pref ++ [r]) _ (fun j hj => by
      simpa [List.take_succ_cons, List.append_assoc] using h (j + 1) (by simp; omega))

theorem scRunC_congr (P1 P2 : List F → List F) (D : Nat) : ∀ (rs pref : List F) (c : F),
    (∀ j, j < rs.length → P1 (pref ++ rs.take j) = P2 (pref ++ rs.take j)) →
    scRunC P1 D pref c rs = scRunC P2 D pref c rs
  | [], _, _, _ => rfl
  | r :: rs, pref, c, h => by
    have h0 : P1 pref = P2 pref := by simpa using h 0 (by simp)
    simp only [scRunC]
    rw [h0]
    exact scRunC_congr P1 P2 D rs (pref ++ [r]) _ (fun j hj => by
      simpa [List.take_succ_cons, List.append_assoc] using h (j + 1) (by simp; omega))

theorem seg_eq (l : List F) (a k : Nat) (h : a + k ≤ l.length) : seg l a k = (l.drop a).take k := by
  apply List.ext_getElem
  · simp [seg_length]; omega
  · intro i h1 h2
    rw [seg_length] at h1
    simp only [seg, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl

theorem seg_left (l1 l2 : List F) (a k : Nat) (h : a + k ≤ l1.length) :
    seg (l1 ++ l2) a k = (l1.drop a).take k := by
  rw [seg_eq _ _ _ (by simp; omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

theorem seg_right (l1 l2 : List F) (a k : Nat) : seg (l1 ++ l2) (l1.length + a) k = seg l2 a k := by
  unfold seg
  apply List.map_congr_left
  intro i _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getD_eq_getElem?_getD]
  congr 2
  omega

/-- How the receiver reads a tuple `τ ‖ r ‖ γ ‖ ρ` (`|τ| = |r| = N = n + lv`, `n = 6 + rv`,
`|ρ| = M`): the row coordinates are the first `n` of `τ` and `r`, the lane coordinates the rest. -/
theorem split_reads (τ r ρ : List F) (γ : F) (n rv lv N M : Nat) (hn : n = 6 + rv) (hN : N = n + lv)
    (hτ : τ.length = N) (hr : r.length = N) (hρ : ρ.length = M) :
    seg (τ ++ (r ++ (γ :: ρ))) 0 6 = (τ.take n).take 6 ∧ seg (τ ++ (r ++ (γ :: ρ))) 6 rv = (τ.take n).drop 6 ∧
      seg (τ ++ (r ++ (γ :: ρ))) N N = r ∧ seg (τ ++ (r ++ (γ :: ρ))) N n = r.take n ∧
      seg (τ ++ (r ++ (γ :: ρ))) N 6 = (r.take n).take 6 ∧
      seg (τ ++ (r ++ (γ :: ρ))) (N + 6) rv = (r.take n).drop 6 ∧
      seg (τ ++ (r ++ (γ :: ρ))) n lv = τ.drop n ∧ seg (τ ++ (r ++ (γ :: ρ))) (N + n) lv = r.drop n ∧
      (τ ++ (r ++ (γ :: ρ))).getD (2 * N) zero = γ ∧
      seg (τ ++ (r ++ (γ :: ρ))) (2 * N + 1) M = ρ ∧
      (τ ++ (r ++ (γ :: ρ))).take (2 * N) = τ ++ r ∧
      (∀ j, j ≤ N → (τ ++ (r ++ (γ :: ρ))).take (N + j) = τ ++ r.take j) ∧
      (∀ j, j ≤ M → (τ ++ (r ++ (γ :: ρ))).take (2 * N + 1 + j) = τ ++ (r ++ (γ :: ρ.take j))) := by
  have hR : ∀ a k, a + k ≤ N → seg (τ ++ (r ++ (γ :: ρ))) (N + a) k = (r.drop a).take k := fun a k h => by
    rw [show N + a = τ.length + a by omega, seg_right, seg_left _ _ _ _ (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [seg_left _ _ _ _ (by omega), List.drop_zero, List.take_take, Nat.min_eq_left (by omega)]
  · rw [seg_left _ _ _ _ (by omega), List.drop_take, show n - 6 = rv by omega]
  · have h := hR 0 N (by omega)
    rw [Nat.add_zero, List.drop_zero, List.take_of_length_le (by omega)] at h
    exact h
  · have h := hR 0 n (by omega)
    rwa [Nat.add_zero, List.drop_zero] at h
  · have h := hR 0 6 (by omega)
    rw [Nat.add_zero, List.drop_zero] at h
    rw [h, List.take_take, Nat.min_eq_left (by omega)]
  · rw [hR 6 rv (by omega), List.drop_take, show n - 6 = rv by omega]
  · rw [seg_left _ _ _ _ (by omega), List.take_of_length_le (by simp; omega)]
  · rw [hR n lv (by omega), List.take_of_length_le (by simp; omega)]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp [hτ, hr, show 2 * N - N - N = 0 by omega]
  · rw [seg_eq _ _ _ (by simp; omega), show 2 * N + 1 = τ.length + (r.length + 1) by omega,
      ← List.drop_drop, List.drop_left, ← List.drop_drop, List.drop_left]
    simp [List.take_of_length_le, hρ]
  · rw [show 2 * N = τ.length + r.length by omega, List.take_append,
      List.take_of_length_le (by omega), List.take_append, List.take_of_length_le (by omega)]
    simp
  · intro j hj
    rw [show N + j = τ.length + j by omega, List.take_append,
      List.take_of_length_le (by omega), List.take_append_of_le_length (by omega)]
    simp
  · intro j hj
    rw [show 2 * N + 1 + j = τ.length + (r.length + (1 + j)) by omega, List.take_append,
      List.take_of_length_le (by omega), List.take_append, List.take_of_length_le (by omega)]
    simp [Nat.add_comm 1 j]

end reading

/-! ## What an accepting run says -/

section accept

variable {F : Type} [LawfulField F]

/-- The outer messages the strategy sends after `τ` and the outer challenges `p`. -/
noncomputable def Qτ (env : Env F) (τ p : List F) : List F :=
  (List.range 3).map fun i => (env.P (τ ++ p) 0).getD i zero

/-- The final `A, B, C` the strategy sends after `τ ‖ r`. -/
noncomputable def finAt (env : Env F) (τ r : List F) (k : Nat) : F := (env.P (τ ++ r) 1).getD k zero

/-- The inner messages the strategy sends after `τ ‖ r ‖ γ` and the inner challenges `p`. -/
noncomputable def Pin (env : Env F) (τ r : List F) (γ : F) : Dsig.Spine.IntMulSound.Strat F :=
  fun p _ => env.P (τ ++ (r ++ (γ :: p))) 2

/-- The words `receive` admits are well formed: `WordsOk`. -/
theorem wordsOk_of_recv (env : Env F) (hrecv : recvOk (Model env) = true) : WordsOk env.w := by
  have hwd : ∀ i, Ops.word (Model env) i = Ops.word (WordRowsCSound.Model (plainEnv env)) i := fun _ => rfl
  have hr := hrecv
  rw [recvOk_words hwd] at hr
  simp only [recvOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  exact WordRowsCWords.wordsOk_sound (env := plainEnv env) hr.1.1.1

/-- **What an accepting run of `receive` at the tuple `τ ‖ r ‖ γ ‖ ρ` says** (`|τ| = |r| = N`,
`n = 6 + rv` row coordinates then `lv` lane coordinates): the outer rounds from `0` end at
`(A B + C) · eqLow(τ_j, r_j) · rowDot(τ_i, r_i) · eq(τ_l, r_l)`, and the inner rounds from
`A + γ B + γ² C + constSum(r_j ‖ r_i)` end at `v · weight(r_j ‖ r_i, ρ)` (`receive_model` read at
the tuple). -/
theorem accept_reads (h2 : Char2 F) (env : Env F) (hrecv : recvOk (Model env) = true)
    (τ r ρ : List F) (γ : F) (hτ : τ.length = nAll env) (hr : r.length = nAll env) (hρ : ρ.length = nIn env)
    (hacc : (receive (H := Model (withCh env (τ ++ (r ++ (γ :: ρ))))) (⟨[], 0, true⟩ : St F)).ok = true)
    (hfit : (receive (H := Model (withCh env (τ ++ (r ++ (γ :: ρ))))) (⟨[], 0, true⟩ : St F)).s.length < 2 ^ 62) :
    nodeRun (env.nd 2) (Qτ env τ) [] zero r =
        mul (add (mul (finAt env τ r 0) (finAt env τ r 1)) (finAt env τ r 2))
          (mul (mul (eqLow ((τ.take (nOut env)).take 6) ((r.take (nOut env)).take 6))
            ((decode env.w).rowDot ((τ.take (nOut env)).drop 6) ((r.take (nOut env)).drop 6)))
            (eqProd (τ.drop (nOut env)) (r.drop (nOut env)))) ∧
      scRunC (fun p => Pin env τ r γ p 2) 2 []
          (add (linAt (finAt env τ r 0) (finAt env τ r 1) (finAt env τ r 2) γ)
            ((decode env.w).constSum (sidesOf γ) (r.take (nOut env)))) ρ =
        mul (val (withCh env (τ ++ (r ++ (γ :: ρ)))))
          ((decode env.w).weight (sidesOf γ) (r.take (nOut env)) ρ) := by
  have hrecv' : recvOk (Model (withCh env (τ ++ (r ++ (γ :: ρ))))) = true :=
    (@recvOk_words (Model (withCh env (τ ++ (r ++ (γ :: ρ))))) (St F) (Model env) (St F)
      (model (withCh env (τ ++ (r ++ (γ :: ρ))))).toOps (model env).toOps (fun _ => rfl)).trans hrecv
  obtain ⟨hout, hin⟩ := (receive_model (withCh env (τ ++ (r ++ (γ :: ρ)))) h2 hrecv' hfit).1 hacc
  have hAv : nAll env = nOut env + lanes env := rfl
  obtain ⟨s1, s2, s3, s3n, s4, s5, s5l, s5r, s6, s7, s8, s9, s10⟩ := split_reads τ r ρ γ (nOut env)
    (decode env.w).rowVars (lanes env) (nAll env) (nIn env) rfl rfl hτ hr hρ
  have hA : nAll (withCh env (τ ++ (r ++ (γ :: ρ)))) = nAll env := rfl
  have hO : nOut (withCh env (τ ++ (r ++ (γ :: ρ)))) = nOut env := rfl
  have hL : lanes (withCh env (τ ++ (r ++ (γ :: ρ)))) = lanes env := rfl
  have hfin : ∀ k, fin (withCh env (τ ++ (r ++ (γ :: ρ)))) k = finAt env τ r k := fun k => by
    unfold fin finAt; rw [hA]
    exact congrArg (fun l => (env.P l 1).getD k zero) s8
  have hgam : gam (withCh env (τ ++ (r ++ (γ :: ρ)))) = γ := by unfold gam; rw [hA]; exact s6
  constructor
  · unfold outerCheck at hout
    simp only [hA, hO, hL, show (withCh env (τ ++ (r ++ (γ :: ρ)))).ch = τ ++ (r ++ (γ :: ρ)) from rfl,
      show (withCh env (τ ++ (r ++ (γ :: ρ)))).w = env.w from rfl,
      show (withCh env (τ ++ (r ++ (γ :: ρ)))).nd = env.nd from rfl, s1, s2, s3, s4, s5, s5l, s5r, hfin] at hout
    rw [eqLanes_eq _ _ _ (by simp; omega) (by simp; omega)] at hout
    rw [← WiringCRun.eq_of_add_eq_zero h2 _ _ hout]
    apply nodeRun_congr
    intro j hj
    simp only [List.nil_append, Qo, Qτ, List.length_take, Nat.min_eq_left (show j ≤ r.length by omega)]
    rw [hA, show (withCh env (τ ++ (r ++ (γ :: ρ)))).ch = τ ++ (r ++ (γ :: ρ)) from rfl, s9 j (by omega)]
    rfl
  · unfold innerCheck at hin
    simp only [hA, hO, show nIn (withCh env (τ ++ (r ++ (γ :: ρ)))) = nIn env from rfl,
      show (withCh env (τ ++ (r ++ (γ :: ρ)))).ch = τ ++ (r ++ (γ :: ρ)) from rfl,
      show (withCh env (τ ++ (r ++ (γ :: ρ)))).w = env.w from rfl, s3n, s7, hfin, hgam] at hin
    rw [← WiringCRun.eq_of_add_eq_zero h2 _ _ hin]
    unfold linAt
    apply scRunC_congr
    intro j hj
    rw [hρ] at hj
    simp only [List.nil_append, Qi, Pin, List.length_take, Nat.min_eq_left (show j ≤ ρ.length by omega)]
    rw [hA, show (withCh env (τ ++ (r ++ (γ :: ρ)))).ch = τ ++ (r ++ (γ :: ρ)) from rfl, s10 j (by omega)]
    rfl

end accept

/-! ## Soundness of the definition that runs -/

section sound

open Dsig.Verifier.WiringCRunSound (filter_len_mono)

variable {F : Type} [LawfulField F]

/-- `A + γ B + γ² C` of the finals the strategy sends after `τ ‖ r`. -/
noncomputable def linF (env : Env F) (τ r : List F) (γ : F) : F :=
  linAt (finAt env τ r 0) (finAt env τ r 1) (finAt env τ r 2) γ

/-- `A~(r) + γ B~(r) + γ² C~(r)`: the same at the lanes' sides' true values. -/
def linT (W : WordSys) (m : Nat → F) (n : Nat) (r : List F) (γ : F) : F :=
  linAt (mle (sideValL W m n 0) r) (mle (sideValL W m n 1) r) (mle (sideValL W m n 2) r) γ

/-- **Soundness of the definition that runs, with lanes.** `WordRowsC.receive` with `lv` lane
variables (statement word `7`; `SimdWordAndCo` runs `2^lv` lanes of one word system, `WordAndCo`
has `lv = 0`) draws `τ` of `N = n + lv` coordinates (`n = 6 + rowVars`), runs `N` outer rounds
(challenges `r`), draws `γ` and runs `6 + wv` inner rounds (challenges `ρ`); it returns the claim
`(ρ ‖ r_l, v)` on the segment, `r_l` the last `lv` outer challenges. The segment is a table `m`
whose lane `l` is `x ↦ m (x + 2^(6 + wv) l)`. Over the challenges `ch ∈ S^(2N + 1 + 6 + wv)`,
run against any prover strategy `env.P`, on statement words `env.w` the receiver admits and a
table `m` one of whose lanes has a false active row of `W = decode env.w` (`A · B + C ≠ 0` at one
of its 64 bits, `gateAt`): the tuples on which the compiled receiver accepts and its returned
claim is true of `m` (`v = m~(ρ ‖ r_l)`) are at most `(N + 3N + 2 + 2(6 + wv)) |S|^(2N + 1 + 6 + wv) / |S|`.

The bound is the composition (`Dsig.Piop.Twist.count_compose`) over `τ ‖ r ‖ γ ‖ ρ`:
* `τ`, `N`: the outer sum `Σ_y eq(τ, y) [y active] (A B + C)(y)` over every lane is the
  extension of the lanes' masked gate at `τ` (`cubeSum_outer`), which is not the zero table
  (`maskedGateL_ne`), so it vanishes at at most `N |S|^N / |S|` of the `τ` (`mle_zero_count`);
* `r`, `3N`: at any other `τ` the claim `0` is false, and the outer rounds (degree three, at
  the nodes `0, 1, a, a + 1`, `nodes_distinct`) end at the summand's value at `r` on at most
  `3N |S|^N / |S|` of the `r` for every strategy (`sumcheck_sound_terms_nodes`); an accepting
  run whose finals are the lanes' sides' values ends there (`accept_reads`, `mle_rowMaskL`:
  the outer weight's extension is the row weight times `eq(τ_l, r_l)`), so at any other `r` the
  finals differ from them;
* `γ`, `2`: two different quadratics `A + γ B + γ² C` agree at at most two `γ` (`quad_count`);
* `ρ`, `2(6 + wv)`: the lanes' sides at `r` are the sides of the lanes folded at `r_l` at
  `r_j ‖ r_i` (`mle_sideValL`), so at any other `γ` the inner claim is not the inner sum of the
  folded table (`inner_target`), and the inner rounds end at `weight · m*~(ρ)` on at most
  `2(6 + wv) |S|^(6 + wv) / |S|` of the `ρ` (`sumcheck_sound_terms`, `scRun_stratC`), which an
  accepting run whose claim is true does (`accept_reads`, `evalMle_inner`, `mle_laneFold`:
  `m*~(ρ) = m~(ρ ‖ r_l)`).

Hypotheses and who discharges them: `Char2 F` (`GF(2^64)` and its extensions); `hrecv`,
`receive`'s own first check (it refuses otherwise); `hnd`, the environment's node `2` is
neither `0` nor `1` (`domain_node(2)` of `GF(2^64)` is the bit pattern `2`, the generator `x`);
`hS`, the challenge set has no repeats; `hfalse`, the false row of some lane. The scratch bound
of `receive_model` is the conjunct `s.length < 2 ^ 62` of the counted event: every run the Rust
`Arena` finishes keeps its scratch in a `Vec<u64>`. The prover strategy is arbitrary. -/
theorem receive_sound_lanes [DecidableEq F] (h2 : Char2 F) (env : Env F) (hrecv : recvOk (Model env) = true)
    (hnd : env.nd 2 ≠ zero ∧ env.nd 2 ≠ one) (S : List F) (hS : S.Nodup) (m : Nat → F)
    (hfalse : ∃ l, l < 2 ^ lanes env ∧ ∃ p ∈ (decode env.w).rows, ∃ b, b < 64 ∧
      gateAt (decode env.w) (fun x => m (x + 2 ^ nIn env * l)) (64 * p + b) ≠ zero) :
    ((tuples S (2 * nAll env + 1 + nIn env)).filter fun ch =>
        (receive (H := Model (withCh env ch)) (⟨[], 0, true⟩ : St F)).ok &&
        decide ((receive (H := Model (withCh env ch)) (⟨[], 0, true⟩ : St F)).s.length < 2 ^ 62) &&
        decide (val (withCh env ch) =
          mle m (seg ch (2 * nAll env + 1) (nIn env) ++ seg ch (nAll env + nOut env) (lanes env)))).length
      * S.length
    ≤ (nAll env + 3 * nAll env + 2 + 2 * nIn env) * S.length ^ (2 * nAll env + 1 + nIn env) := by
  have hok : (decode env.w).ok := (wordsOk_of_recv env hrecv).ok
  have hNv : nOut env = 6 + (decode env.w).rowVars := rfl
  have hAv : nAll env = nOut env + lanes env := rfl
  rw [show 2 * nAll env + 1 + nIn env = nAll env + (nAll env + (1 + nIn env)) by omega,
    show nAll env + 3 * nAll env + 2 + 2 * nIn env = nAll env + (3 * nAll env + (2 + 2 * nIn env)) by omega]
  refine count_compose S (nAll env) (nAll env + (1 + nIn env)) (nAll env) (3 * nAll env + (2 + 2 * nIn env))
    (fun τ => decide (mle (maskedGateL (decode env.w) m (nOut env)) τ = zero)) _
    (mle_zero_count S hS _ _ (maskedGateL_ne _ m (lanes env) hfalse)) ?_
  intro τ hτS hτ0
  have hτl : τ.length = nAll env := tuples_length S _ τ hτS
  have hgood : (zero : F) ≠ cubeSum (outerTerms (decode env.w) m (nOut env) τ) (nAll env) := by
    rw [cubeSum_outer h2 _ m _ τ _ hτl (by omega)]
    intro h
    rw [← h] at hτ0
    simp at hτ0
  refine count_compose S (nAll env) (1 + nIn env) (3 * nAll env) (2 + 2 * nIn env)
    (fun r => decide (nodeRun (env.nd 2) (Qτ env τ) [] zero r =
      evalMle (outerTerms (decode env.w) m (nOut env) τ) r)) _ ?_ ?_
  · -- the outer rounds
    have h := sumcheck_sound_terms_nodes S hS (wNode (env.nd 2)) (by simp [wNode]) (by simp [wNode]) (nAll env)
      (outerTerms (decode env.w) m (nOut env) τ) (outer_valid _ m _ τ) (fun _ => 3)
      (fun _ => nodes_distinct h2 _ hnd.1 hnd.2) (outer_deg _ m _ τ) (Qτ env τ) zero hgood
    rw [degSum_const _ 3 _ 0 (fun _ _ => rfl), Nat.mul_comm (nAll env) 3] at h
    refine Nat.le_trans (Nat.le_of_eq ?_) h
    congr 2
    apply List.filter_congr
    intro rs _
    rw [scRunNodes_eq_nodeRun _ _ (fun p => by simp [Qτ]) rs [] zero]
    simp
  intro r hrS hr0
  have hrl : r.length = nAll env := tuples_length S _ r hrS
  have hle : nOut env ≤ r.length := by omega
  have hrn : (r.take (nOut env)).length = 6 + (decode env.w).rowVars := by simp; omega
  by_cases htrue : finAt env τ r 0 = mle (sideValL (decode env.w) m (nOut env) 0) r ∧
      finAt env τ r 1 = mle (sideValL (decode env.w) m (nOut env) 1) r ∧
      finAt env τ r 2 = mle (sideValL (decode env.w) m (nOut env) 2) r
  · -- the finals are the sides' values at `r`: no run accepts
    refine Nat.le_trans (Nat.mul_le_mul_right _ (filter_len_mono _ (fun _ => false) _ ?_)) ?_
    rotate_left
    · have e : ∀ l : List (List F), (l.filter fun _ => false).length = 0 := fun l => by
        induction l with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      rw [e]
      simp
    intro s hs hB
    exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
    obtain ⟨⟨hacc, hfit⟩, -⟩ := hB
    have hsl := tuples_length S _ s hs
    obtain ⟨γ, ρ, rfl⟩ : ∃ γ ρ, s = γ :: ρ := by
      cases s with
      | nil => simp at hsl; omega
      | cons γ ρ => exact ⟨γ, ρ, rfl⟩
    have hρl : ρ.length = nIn env := by simp at hsl; omega
    have ha := (accept_reads h2 env hrecv τ r ρ γ hτl hrl hρl hacc hfit).1
    rw [ha, evalMle_outer, mle_rowMaskL h2 _ τ r (nOut env) (lanes env) hNv hτl hrl, ← htrue.1, ← htrue.2.1,
      ← htrue.2.2] at hr0
    exact absurd (mul_comm _ _) (of_decide_eq_false hr0)
  · refine count_compose S 1 (nIn env) 2 (2 * nIn env)
      (fun g => decide (linF env τ r (g.getD 0 zero) = linT (decode env.w) m (nOut env) r (g.getD 0 zero))) _ ?_ ?_
    · -- `γ`
      have hc1 := count_one S zero (fun γ => decide (linF env τ r γ = linT (decode env.w) m (nOut env) r γ))
      rw [hc1, Nat.pow_one]
      exact Nat.mul_le_mul_right _ (quad_count S hS _ _ _ _ _ _ htrue)
    intro g hgS hg0
    obtain ⟨γ, rfl⟩ : ∃ γ, g = [γ] := by
      have hgl := tuples_length S 1 g hgS
      match g, hgl with
      | [γ], _ => exact ⟨γ, rfl⟩
    have hc : add (linF env τ r γ) ((decode env.w).constSum (sidesOf γ) (r.take (nOut env))) ≠
        cubeSum (innerTerms (decode env.w) (laneFold m (6 + (decode env.w).wordVars) (r.drop (nOut env)))
          (sidesOf γ) (r.take (nOut env))) (nIn env) := by
      intro h
      have h' : add (linF env τ r γ) ((decode env.w).constSum (sidesOf γ) (r.take (nOut env))) =
          cubeSum (innerTerms (decode env.w) (laneFold m (6 + (decode env.w).wordVars) (r.drop (nOut env)))
            (sidesOf γ) (r.take (nOut env))) (6 + (decode env.w).wordVars) := h
      have ht := inner_target h2 (decode env.w) (laneFold m (6 + (decode env.w).wordVars) (r.drop (nOut env)))
        (sidesOf γ) (r.take (nOut env)) hrn
      rw [funext (sideComb_sidesOf _ (laneFold m (6 + (decode env.w).wordVars) (r.drop (nOut env))) γ), mle_lin3,
        ← h', add_assoc (linF env τ r γ), add_self_char2 h2, add_zero] at ht
      have hT : linT (decode env.w) m (nOut env) r γ = linF env τ r γ := by
        unfold linT linAt
        rw [mle_sideValL _ m _ 0 r hle, mle_sideValL _ m _ 1 r hle, mle_sideValL _ m _ 2 r hle]
        exact ht
      simp only [List.getD_cons_zero] at hg0
      rw [hT] at hg0
      simp at hg0
    have h := sumcheck_sound_terms S hS (nIn env)
      (innerTerms (decode env.w) (laneFold m (6 + (decode env.w).wordVars) (r.drop (nOut env)))
        (sidesOf γ) (r.take (nOut env)))
      (inner_valid _ _ _ _) (fun _ => 2) (inner_deg _ _ _ _)
      (fun pref => ⟨scStratC (Pin env τ r γ) 2 2
        (add (linF env τ r γ) ((decode env.w).constSum (sidesOf γ) (r.take (nOut env)))) pref 2⟩) _ hc
    rw [degSum_const _ 2 _ 0 (fun _ _ => rfl), Nat.mul_comm (nIn env) 2] at h
    refine Nat.le_trans (Nat.mul_le_mul_right _ (filter_len_mono _ _ _ (fun ρ hρS hB => ?_))) h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.cons_append, List.nil_append] at hB
    obtain ⟨⟨hacc, hfit⟩, hval⟩ := hB
    have hρl : ρ.length = nIn env := tuples_length S _ ρ hρS
    have hin := (accept_reads h2 env hrecv τ r ρ γ hτl hrl hρl hacc hfit).2
    obtain ⟨-, -, -, -, -, -, -, s5r, -, s7, -⟩ := split_reads τ r ρ γ (nOut env) (decode env.w).rowVars
      (lanes env) (nAll env) (nIn env) rfl rfl hτl hrl hρl
    rw [s7, s5r] at hval
    have hv : mle m (ρ ++ r.drop (nOut env)) =
        mle (laneFold m (6 + (decode env.w).wordVars) (r.drop (nOut env))) ρ := by
      rw [← mle_laneFold, hρl]
      rfl
    apply decide_eq_true
    rw [scRun_stratC (Pin env τ r γ) 2 2 (by decide)
      (add (linF env τ r γ) ((decode env.w).constSum (sidesOf γ) (r.take (nOut env))))
      ρ [] (add (linF env τ r γ) ((decode env.w).constSum (sidesOf γ) (r.take (nOut env)))) rfl]
    unfold linF
    rw [hin, evalMle_inner h2 _ hok _ _ (r.take (nOut env)) ρ hrn hρl, hval, hv, mul_comm]

/-- **Soundness of the definition that runs, flat**: `receive_sound_lanes` at no lane variables
(word `7` is `0`, what `WordAndCo::verify_in` writes: `word_rows_lean::receive(.., 0, ..)`), where
the claim is `(ρ, m~(ρ))` and the false row is of `m` itself. -/
theorem receive_sound [DecidableEq F] (h2 : Char2 F) (env : Env F) (hrecv : recvOk (Model env) = true)
    (hlanes : lanes env = 0) (hnd : env.nd 2 ≠ zero ∧ env.nd 2 ≠ one) (S : List F) (hS : S.Nodup) (m : Nat → F)
    (hfalse : ∃ p ∈ (decode env.w).rows, ∃ b, b < 64 ∧ gateAt (decode env.w) m (64 * p + b) ≠ zero) :
    ((tuples S (2 * nOut env + 1 + nIn env)).filter fun ch =>
        (receive (H := Model (withCh env ch)) (⟨[], 0, true⟩ : St F)).ok &&
        decide ((receive (H := Model (withCh env ch)) (⟨[], 0, true⟩ : St F)).s.length < 2 ^ 62) &&
        decide (val (withCh env ch) = mle m (seg ch (2 * nOut env + 1) (nIn env)))).length * S.length
      ≤ (nOut env + 3 * nOut env + 2 + 2 * nIn env) * S.length ^ (2 * nOut env + 1 + nIn env) := by
  have h := receive_sound_lanes h2 env hrecv hnd S hS m
    ⟨0, by rw [hlanes]; decide, by simpa only [Nat.mul_zero, Nat.add_zero] using hfalse⟩
  have hA : nAll env = nOut env := by unfold nAll; rw [hlanes, Nat.add_zero]
  have hz : ∀ (ch : List F) (a : Nat), seg ch a 0 = [] := fun _ _ => rfl
  simp only [hA, hlanes, hz, List.append_nil] at h
  exact h

end sound

#assert_std_axioms layoutFrom_sorted itemRows_sorted rows_sorted rows_nodup rows_lt eqVec_dot eqLow_eq_sum eqLow_eq_mle
  sideComb_sidesOf mle_lin3 inner_target evalMle_inner evalMle_outer cubeSum_outer mle_rowMask maskedGate_ne
  tuples_one count_one quad_count nodes_distinct outer_valid outer_deg inner_valid inner_deg nodeRun_congr scRunC_congr
  seg_eq seg_left seg_right split_reads wordsOk_of_recv accept_reads receive_sound_lanes receive_sound
  sumList_ite_mul split_mod split_div maskedGateL_ne eqLanes_prodTo eqProd_prodTo eqLanes_eq mle_rowMaskL
  mle_sideValL mle_laneFold

end Dsig.Verifier.WordRowsCRunSound
