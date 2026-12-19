import Dsig.Verifier.WordRowsCRun
import Dsig.Verifier.WiringCRunSound

/-! # The compiled word-row receiver is sound

`Dsig.Verifier.WordRowsC.receive` is what `dsig-slab` runs for `WordAndCo` and `SimdWordAndCo`
after their headers (`word_rows_lean::receive`, called by their `verify_in`; the lane variables
are statement word `7`). `WordRowsCRun.receive_model` gives its verdict at the model of
`Dsig.Verifier.WordRowsCDyn` as the two final checks at the specification's values. Here:

* `rows_lt`, `rows_nodup`: the active rows of a word system are distinct positions inside its
  row space (from the placement, `WordSys.placed_facts`);
* `eqLow_eq_mle`, `eqLanes_eq`: the receiver's `eqLow` and `eqLanes` are `eq`'s multilinear
  extension over their coordinates (characteristic two);
* `sideVal`, `gateAt`: the sides `A, B, C` of a word system at a bit-row of a table `m` and the
  gate `A · B + C` a false product row makes nonzero; `outerTerms`, `innerTerms2`: the summands of
  the receiver's two sum-checks (the inner one over the product rows at `r` and the linear rows at
  their point `τ'`, the latter times `γ^3`), with `cubeSum_outer`, `inner_target`,
  `evalMle_inner2` relating them to what the receiver computes;
* `lane`, `laneFold`, `sideValL`, `gateL`: the same tables over the `n + lv` outer variables, lane
  `y / 2^n` at bit-row `y % 2^n`, with `mle_sideValL` (the lanes' sides at `r` are the sides of the
  lanes folded at `r_l`) and `mle_laneFold` (`m*~(ρ) = m~(ρ ‖ r_l)`);
* `accept_reads`: what an accepting run says at a tuple `τ ‖ r ‖ τ' ‖ γ ‖ ρ` (`receive_model` read
  there);
* `receive_sound_lanes`: the count, for any lane count. Over the challenge tuples, the compiled
  receiver accepts a table one of whose lanes has a false active product row or a linear row with
  a nonzero side, with a true claim on the segment, on at most
  `(N + 3N + lv + nLin + 5 + 2(6 + wv)) |S|^(2N + nLin + 1 + 6 + wv) / |S|` of them
  (`N = 6 + rowVars + lv`, `nLin` the linear rows' point), for every prover strategy;
  `receive_sound` is its flat case. Both are theorems about the definition that runs, at the model
  of `Dsig.Verifier.WordRowsCDyn`. `WordRowsSplit.split_false` supplies the hypothesis from a false
  row of the system the two statements were split from.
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


/-- Lane `l` of a table whose lanes have `K` variables each: `x ↦ m (x + 2^K l)`. -/
def lane (m : Nat → F) (K l : Nat) : Nat → F := fun x => m (x + 2 ^ K * l)

/-- The lanes folded at `rl`: `x ↦ Σ_l eq(rl, l) m (x + 2^K l)`, the table the inner sum-check
reads after the outer rounds fixed the lane coordinates at `rl`. -/
def laneFold (m : Nat → F) (K : Nat) (rl : List F) : Nat → F := fun x => mle (fun l => m (x + 2 ^ K * l)) rl

/-- Side `s` at the outer index `y` of `n + lv` variables (`n = 6 + rowVars`): lane `y / 2^n` of
`m` (its words have `6 + wv` variables) at bit-row `y % 2^n`. -/
def sideValL (W : WordSys) (m : Nat → F) (n s y : Nat) : F :=
  sideVal W (lane m (6 + W.wordVars) (y / 2 ^ n)) s (y % 2 ^ n)

/-- The gate of lane `y / 2^n` at bit-row `y % 2^n` (zero at a bit-row no item places: its sides
have no entries). -/
def gateL (W : WordSys) (m : Nat → F) (n y : Nat) : F :=
  gateAt W (lane m (6 + W.wordVars) (y / 2 ^ n)) (y % 2 ^ n)

/-- The outer weight over `n + lv` variables: `eq(τ, y)`, every bit-row of every lane. -/
def outerEqL (n : Nat) (τ : List F) (y : Nat) : F :=
  mul (eqVec (τ.take n) (y % 2 ^ n)) (eqVec (τ.drop n) (y / 2 ^ n))

/-- The outer sum-check's summand over `n + lv` variables: `eq · A · B + eq · C`, the sides of each
lane. -/
def outerTerms (W : WordSys) (m : Nat → F) (n : Nat) (τ : List F) : List (Term F) :=
  [(one, [Factor.full (outerEqL n τ), Factor.full (sideValL W m n 0), Factor.full (sideValL W m n 1)]),
   (one, [Factor.full (outerEqL n τ), Factor.full (sideValL W m n 2)])]

/-- The inner sum-check's summand at the outer point `r`: the step weight's column times `m`. -/
def innerTerms (W : WordSys) (m : Nat → F) (sides r : List F) : List (Term F) :=
  [(one, [Factor.full (fun x => mle (fun y => matrix W.entries sides y x) r), Factor.full m])]

/-- The inner sum-check's summand with the linear rows: the product rows' column at `r` plus `g`
times the linear rows' (`WL`) at their point `τ'`, times `m`. -/
def innerTerms2 (W WL : WordSys) (m : Nat → F) (sides r : List F) (g : F) (τ' : List F) : List (Term F) :=
  [(one, [Factor.full (fun x => add (mle (fun y => matrix W.entries sides y x) r)
      (mul g (mle (fun y => matrix WL.entries sides y x) τ'))), Factor.full m])]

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
    evalMle (outerTerms W m n τ) r = mul (mle (outerEqL n τ) r)
      (add (mul (mle (sideValL W m n 0) r) (mle (sideValL W m n 1) r)) (mle (sideValL W m n 2) r)) := by
  simp only [outerTerms, evalMle, prodMle, Factor.full]
  field_alg

/-- An indicator sum times `g` is the value times the indicator sum of `g`. -/
theorem sumList_ite_mul (l : List Nat) (k : Nat) (a g : F) :
    mul (sumList (l.map fun p => if k = p then a else zero)) g =
      mul a (sumList (l.map fun p => if k = p then g else zero)) := by
  rw [mul_comm, ← sumList_mul_left, ← sumList_mul_left]
  exact sumList_map_congr _ _ _ fun p _ => by split <;> field_alg

/-- **The outer sum-check's sum is the lanes' gate's extension at `τ`** (`N = n + lv` variables,
lane `y / 2^n` at bit-row `y % 2^n`). -/
theorem cubeSum_outer (h2 : Char2 F) (W : WordSys) (m : Nat → F) (n : Nat) (τ : List F) (N : Nat)
    (hτ : τ.length = N) (hn : n ≤ N) :
    cubeSum (outerTerms W m n τ) N = mle (gateL W m n) τ := by
  rw [← sum_eq_mul_eq_mle τ, hτ]
  unfold cubeSum
  apply sumTo_congr
  intro y _
  simp only [outerTerms, evalTerms, prodAt, Factor.full]
  have hl : (τ.take n).length = n := by simp; omega
  rw [← eqVec_eq_eqTab h2, WiringSumsSplit.eqVec_split τ n y (by omega), eqVec_mod (τ.take n) y, hl]
  unfold gateL outerEqL sideValL gateAt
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

/-- **A false active row's bit** lies in the row space. -/
theorem gate_ne (W : WordSys) (m : Nat → F)
    (hfalse : ∃ p ∈ W.rows, ∃ b, b < 64 ∧ gateAt W m (64 * p + b) ≠ zero) :
    ∃ y, y < 2 ^ (6 + W.rowVars) ∧ gateAt W m y ≠ zero := by
  obtain ⟨p, hp, b, hb, hg⟩ := hfalse
  have hpl := rows_lt W p hp
  exact ⟨64 * p + b, by rw [Nat.pow_add]; omega, hg⟩

theorem split_mod {n lo : Nat} (hi : Nat) (hlo : lo < 2 ^ n) : (lo + 2 ^ n * hi) % 2 ^ n = lo := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]

theorem split_div {n lo : Nat} (hi : Nat) (hlo : lo < 2 ^ n) : (lo + 2 ^ n * hi) / 2 ^ n = hi := by
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlo, Nat.zero_add]

/-- **A false active row of one lane makes the lanes' gate nonzero.** -/
theorem gateL_ne (W : WordSys) (m : Nat → F) (lv : Nat)
    (hfalse : ∃ l, l < 2 ^ lv ∧ ∃ p ∈ W.rows, ∃ b, b < 64 ∧
      gateAt W (lane m (6 + W.wordVars) l) (64 * p + b) ≠ zero) :
    ∃ y, y < 2 ^ (6 + W.rowVars + lv) ∧ gateL W m (6 + W.rowVars) y ≠ zero := by
  obtain ⟨l, hl, hf⟩ := hfalse
  obtain ⟨y, hy, hne⟩ := gate_ne W _ hf
  refine ⟨y + 2 ^ (6 + W.rowVars) * l, ?_, ?_⟩
  · have h1 : 2 ^ (6 + W.rowVars) * (l + 1) ≤ 2 ^ (6 + W.rowVars) * 2 ^ lv := Nat.mul_le_mul_left _ hl
    rw [Nat.mul_succ] at h1
    rw [Nat.pow_add 2 (6 + W.rowVars) lv]
    omega
  · unfold gateL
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

/-- `eqProd` of two appended pairs of equal lengths is the product. -/
theorem eqProd_append : ∀ (a b c d : List F), a.length = c.length →
    eqProd (a ++ b) (c ++ d) = mul (eqProd a c) (eqProd b d)
  | [], b, [], d, _ => by show eqProd b d = mul one (eqProd b d); rw [one_mul]
  | x :: a, b, y :: c, d, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    show mul (add (add one x) y) (eqProd (a ++ b) (c ++ d)) = mul (mul (add (add one x) y) (eqProd a c)) (eqProd b d)
    rw [eqProd_append a b c d h, mul_assoc]
  | [], _, _ :: _, _, h => absurd h (by simp)
  | _ :: _, _, [], _, h => absurd h (by simp)

/-- The receiver's `eqLow` of six coordinates each is `eqProd`. -/
theorem eqLow_eq_eqProd {F : Type} [LawfulField F] (h2 : Char2 F) (x y : List F) (hx : x.length = 6)
    (hy : y.length = 6) : eqLow x y = eqProd x y := by
  rw [eqLow_eq_sum h2 x y hx hy, show (64 : Nat) = 2 ^ x.length by rw [hx], eqVec_dot h2 x y (by rw [hx, hy])]

/-- **The outer weight's extension over the lanes** at `r` is `eq(τ_j, r_j) · eq(τ_i, r_i) ·
eq(τ_l, r_l)`, the value the receiver's outer check multiplies by. -/
theorem mle_outerEqL (h2 : Char2 F) (τ r : List F) (n lv : Nat) (hn6 : 6 ≤ n)
    (hτ : τ.length = n + lv) (hr : r.length = n + lv) :
    mle (outerEqL n τ) r = mul (mul (eqLow ((τ.take n).take 6) ((r.take n).take 6))
      (eqProd ((τ.take n).drop 6) ((r.take n).drop 6))) (eqProd (τ.drop n) (r.drop n)) := by
  have hrn : (r.take n).length = n := by simp; omega
  have hτn : (τ.take n).length = n := by simp; omega
  have emle : ∀ x y : List F, x.length = y.length → mle (fun b => eqVec x b) y = eqProd x y := fun x y h => by
    rw [← sum_eq_mul_eq_mle, ← eqVec_dot h2 x y h, ← h]
    exact sumTo_congr _ fun b _ => by rw [← eqVec_eq_eqTab h2, mul_comm]
  conv => lhs; rw [← List.take_append_drop n r]
  rw [mle_append, hrn]
  have e : ∀ hi, mle (fun lo => outerEqL n τ (lo + 2 ^ n * hi)) (r.take n) =
      mul (eqVec (τ.drop n) hi) (mle (fun lo => eqVec (τ.take n) lo) (r.take n)) := fun hi => by
    rw [← mle_scale]
    apply mle_congr
    intro lo hlo
    rw [hrn] at hlo
    unfold outerEqL
    rw [split_mod hi hlo, split_div hi hlo, mul_comm]
  rw [funext e, mle_scale_right, emle _ _ (by simp; omega), emle _ _ (by rw [hτn, hrn]), mul_comm]
  congr 1
  conv => lhs; rw [← List.take_append_drop 6 (τ.take n), ← List.take_append_drop 6 (r.take n)]
  rw [eqProd_append _ _ _ _ (by simp; omega), eqLow_eq_eqProd h2 _ _ (by simp; omega) (by simp; omega)]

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

/-- `a + γ b + γ² c + γ^3 (d + γ e + γ² f)`. -/
def lin6 (a b c d e f γ : F) : F := add (linAt a b c γ) (mul (mul (mul γ γ) γ) (linAt d e f γ))

/-- **Two quintics in `γ` that differ agree at at most five challenges.** -/
theorem quint_count [DecidableEq F] (S : List F) (hS : S.Nodup) (a b c d e f a' b' c' d' e' f' : F)
    (hne : ¬ (a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f')) :
    (S.filter fun γ => decide (lin6 a b c d e f γ = lin6 a' b' c' d' e' f' γ)).length ≤ 5 := by
  have hnz : ∃ x ∈ [sub a a', sub b b', sub c c', sub d d', sub e e', sub f f'], x ≠ zero := by
    by_cases ha : a = a'
    · by_cases hb : b = b'
      · by_cases hc : c = c'
        · by_cases hd : d = d'
          · by_cases he : e = e'
            · exact ⟨sub f f', by simp, fun h0 => hne ⟨ha, hb, hc, hd, he, eq_of_sub_eq_zero h0⟩⟩
            · exact ⟨sub e e', by simp, fun h0 => he (eq_of_sub_eq_zero h0)⟩
          · exact ⟨sub d d', by simp, fun h0 => hd (eq_of_sub_eq_zero h0)⟩
        · exact ⟨sub c c', by simp, fun h0 => hc (eq_of_sub_eq_zero h0)⟩
      · exact ⟨sub b b', by simp, fun h0 => hb (eq_of_sub_eq_zero h0)⟩
    · exact ⟨sub a a', by simp, fun h0 => ha (eq_of_sub_eq_zero h0)⟩
  refine Nat.le_trans (length_filter_mono S _ _ fun γ _ hγ => ?_)
    (schwartzZippel_roots_le_deg 5 ⟨[sub a a', sub b b', sub c c', sub d d', sub e e', sub f f']⟩ S hS (by simp) hnz)
  have h : lin6 a b c d e f γ = lin6 a' b' c' d' e' f' γ := of_decide_eq_true hγ
  apply decide_eq_true
  have e' : UniPoly.eval ⟨[sub a a', sub b b', sub c c', sub d d', sub e e', sub f f']⟩ γ =
      sub (lin6 a b c d e f γ) (lin6 a' b' c' d' e' f' γ) := by
    show add (sub a a') (mul γ (add (sub b b') (mul γ (add (sub c c') (mul γ (add (sub d d')
      (mul γ (add (sub e e') (mul γ (add (sub f f') (mul γ zero))))))))))) = _
    unfold lin6 linAt
    field_alg
  rw [e', h, LawfulCommRing.sub_self]

theorem inner2_valid (W WL : WordSys) (m : Nat → F) (sides r : List F) (g : F) (τ' : List F) :
    TermsValid (innerTerms2 W WL m sides r g τ') := by
  intro t ht f hf
  simp only [innerTerms2, List.mem_cons, List.mem_nil_iff, or_false] at ht
  subst ht
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> exact Factor.full_valid _

theorem inner2_deg (W WL : WordSys) (m : Nat → F) (sides r : List F) (g : F) (τ' : List F) :
    ∀ t ∈ innerTerms2 W WL m sides r g τ', ∀ i, termDeg t i ≤ 2 := by
  intro t ht i
  simp only [innerTerms2, List.mem_cons, List.mem_nil_iff, or_false] at ht
  subst ht
  simp [termDeg, Factor.full]

/-- The combined summand's sum is the product rows' plus `g` times the linear rows'. -/
theorem cubeSum_inner2 (W WL : WordSys) (m : Nat → F) (sides r : List F) (g : F) (τ' : List F) (K : Nat) :
    cubeSum (innerTerms2 W WL m sides r g τ') K =
      add (cubeSum (innerTerms W m sides r) K) (mul g (cubeSum (innerTerms WL m sides τ') K)) := by
  unfold cubeSum
  rw [← sumTo_mul_left, ← sumTo_add]
  apply sumTo_congr
  intro x _
  simp only [innerTerms2, innerTerms, evalTerms, prodAt, Factor.full]
  field_alg

/-- The combined summand's extension at `ρ`: `(weight + g weight') · m~(ρ)`. -/
theorem evalMle_inner2 (W WL : WordSys) (m : Nat → F) (sides r : List F) (g : F) (τ' ρ : List F) :
    evalMle (innerTerms2 W WL m sides r g τ') ρ =
      mul (add (mle (fun x => mle (fun y => matrix W.entries sides y x) r) ρ)
        (mul g (mle (fun x => mle (fun y => matrix WL.entries sides y x) τ') ρ))) (mle m ρ) := by
  simp only [innerTerms2, evalMle, prodMle, Factor.full]
  rw [mle_add, mle_scale]
  field_alg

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
theorem split_reads (τ r τ' ρ : List F) (γ : F) (n rv lv N L M : Nat) (hn : n = 6 + rv) (hN : N = n + lv)
    (hτ : τ.length = N) (hr : r.length = N) (hτ' : τ'.length = L) (hρ : ρ.length = M) :
    seg (τ ++ (r ++ (τ' ++ (γ :: ρ)))) 0 6 = (τ.take n).take 6 ∧
      seg (τ ++ (r ++ (τ' ++ (γ :: ρ)))) 6 rv = (τ.take n).drop 6 ∧
      seg (τ ++ (r ++ (τ' ++ (γ :: ρ)))) N N = r ∧ seg (τ ++ (r ++ (τ' ++ (γ :: ρ)))) N n = r.take n ∧
      seg (τ ++ (r ++ (τ' ++ (γ :: ρ)))) N 6 = (r.take n).take 6 ∧
      seg (τ ++ (r ++ (τ' ++ (γ :: ρ)))) (N + 6) rv = (r.take n).drop 6 ∧
      seg (τ ++ (r ++ (τ' ++ (γ :: ρ)))) n lv = τ.drop n ∧
      seg (τ ++ (r ++ (τ' ++ (γ :: ρ)))) (N + n) lv = r.drop n ∧
      seg (τ ++ (r ++ (τ' ++ (γ :: ρ)))) (2 * N) L = τ' ∧
      (τ ++ (r ++ (τ' ++ (γ :: ρ)))).getD (2 * N + L) zero = γ ∧
      seg (τ ++ (r ++ (τ' ++ (γ :: ρ)))) (2 * N + L + 1) M = ρ ∧
      (τ ++ (r ++ (τ' ++ (γ :: ρ)))).take (2 * N) = τ ++ r ∧
      (∀ j, j ≤ N → (τ ++ (r ++ (τ' ++ (γ :: ρ)))).take (N + j) = τ ++ r.take j) ∧
      (∀ j, j ≤ M → (τ ++ (r ++ (τ' ++ (γ :: ρ)))).take (2 * N + L + 1 + j) = τ ++ (r ++ (τ' ++ (γ :: ρ.take j)))) := by
  have hR : ∀ a k, a + k ≤ N → seg (τ ++ (r ++ (τ' ++ (γ :: ρ)))) (N + a) k = (r.drop a).take k := fun a k h => by
    rw [show N + a = τ.length + a by omega, seg_right, seg_left _ _ _ _ (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · rw [show 2 * N = τ.length + (r.length + 0) by omega, seg_right, seg_right, seg_left _ _ _ _ (by omega)]
    simp [List.take_of_length_le, hτ']
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    simp [hτ, hr, hτ', show 2 * N + L - N - N - L = 0 by omega]
  · rw [seg_eq _ _ _ (by simp; omega), show 2 * N + L + 1 = τ.length + (r.length + (τ'.length + 1)) by omega,
      ← List.drop_drop, List.drop_left, ← List.drop_drop, List.drop_left, ← List.drop_drop, List.drop_left]
    simp [List.take_of_length_le, hρ]
  · rw [show 2 * N = τ.length + r.length by omega, List.take_append,
      List.take_of_length_le (by omega), List.take_append, List.take_of_length_le (by omega)]
    simp
  · intro j hj
    rw [show N + j = τ.length + j by omega, List.take_append,
      List.take_of_length_le (by omega), List.take_append_of_le_length (by omega)]
    simp
  · intro j hj
    rw [show 2 * N + L + 1 + j = τ.length + (r.length + (τ'.length + (1 + j))) by omega, List.take_append,
      List.take_of_length_le (by omega), List.take_append, List.take_of_length_le (by omega),
      List.take_append, List.take_of_length_le (by omega)]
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

/-- The inner messages the strategy sends after `τ ‖ r ‖ τ' ‖ γ` and the inner challenges `p`. -/
noncomputable def Pin (env : Env F) (τ r τ' : List F) (γ : F) : Dsig.Spine.IntMulSound.Strat F :=
  fun p _ => env.P (τ ++ (r ++ (τ' ++ (γ :: p)))) 2

/-- The linear rows' system: their statement's (`decode (linW env)`), or no rows without one. -/
noncomputable def linSys (env : Env F) : WordSys :=
  if env.w 8 = 0 then { wordCount := (decode env.w).wordCount } else decode (linW env)

/-- The words `receive` admits are well formed: `WordsOk`. -/
theorem wordsOk_of_recv (env : Env F) (hrecv : recvOk (Model env) = true) : WordsOk env.w := by
  have hwd : ∀ i, Ops.word (Model env) i = Ops.word (WordRowsCSound.Model (plainEnv env)) i := fun _ => rfl
  have hr := hrecv
  rw [recvOk_words hwd] at hr
  simp only [recvOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  exact WordRowsCWords.wordsOk_sound (env := plainEnv env) hr.1.1.1.1

/-- `linOk` of the words `receive` admits. -/
theorem linOk_of_recv (env : Env F) (hrecv : recvOk (Model env) = true) : linOk (Model env) = true := by
  simp only [recvOk, Bool.and_eq_true] at hrecv; exact hrecv.2

/-- The linear rows' system is well formed, of the product rows' word variables, its rows placed. -/
theorem linSys_facts (env : Env F) (hrecv : recvOk (Model env) = true) :
    (linSys env).ok ∧ (linSys env).wordVars = (decode env.w).wordVars ∧
      nLin env = (if env.w 8 = 0 then 0 else 6 + (linSys env).rowVars) := by
  unfold linSys nLin
  by_cases h0 : env.w 8 = 0
  · simp only [h0, ↓reduceIte, and_true]
    refine ⟨?_, rfl⟩
    unfold WordSys.ok
    simp
  · simp only [h0, ↓reduceIte, and_true]
    obtain ⟨hw, -, -, hwv⟩ := lin_facts env (linOk_of_recv env hrecv) h0
    exact ⟨hw.ok, hwv⟩

/-- `linConst` and `linWeight` are the linear rows' system's. -/
theorem linConst_eq (env : Env F) : linConst env =
    (linSys env).constSum (sidesOf (gam env)) (seg env.ch (2 * nAll env) (nLin env)) := by
  unfold linConst linSys
  by_cases h0 : env.w 8 = 0
  · simp [h0, WordSys.constSum, WordSys.consts, constOf, WordSys.itemRows, WordSys.placed, WordSys.plan,
      WordSys.items, layoutFrom, sizeSum, sumList]
  · simp [h0]

theorem linWeight_eq (env : Env F) : linWeight env =
    (linSys env).weight (sidesOf (gam env)) (seg env.ch (2 * nAll env) (nLin env))
      (seg env.ch (2 * nAll env + nLin env + 1) (nIn env)) := by
  unfold linWeight linSys
  by_cases h0 : env.w 8 = 0
  · simp [h0, WordSys.weight, WordSys.entries, weightOf, WordSys.itemRows, WordSys.placed, WordSys.plan,
      WordSys.items, layoutFrom, sizeSum, sumList]
  · simp [h0]

/-- `γ^3`. -/
def cube (γ : F) : F := mul (mul γ γ) γ

/-- **What an accepting run of `receive` at the tuple `τ ‖ r ‖ τ' ‖ γ ‖ ρ` says** (`|τ| = |r| = N`,
`n = 6 + rv` row coordinates then `lv` lane coordinates, `|τ'| = nLin`): the outer rounds from `0`
end at `(A B + C) · eq(τ, r)`, and the inner rounds from `A + γ B + γ² C + constSum(r_j ‖ r_i) +
γ^3 constSum'(τ')` end at `v · (weight(r_j ‖ r_i, ρ) + γ^3 weight'(τ', ρ))` (`receive_model` read
at the tuple). -/
theorem accept_reads (h2 : Char2 F) (env : Env F) (hrecv : recvOk (Model env) = true)
    (τ r τ' ρ : List F) (γ : F) (hτ : τ.length = nAll env) (hr : r.length = nAll env) (hτ' : τ'.length = nLin env)
    (hρ : ρ.length = nIn env)
    (hacc : (receive (H := Model (withCh env (τ ++ (r ++ (τ' ++ (γ :: ρ)))))) (⟨[], 0, true⟩ : St F)).ok = true) :
    nodeRun (env.nd 2) (Qτ env τ) [] zero r =
        mul (add (mul (finAt env τ r 0) (finAt env τ r 1)) (finAt env τ r 2))
          (mul (mul (eqLow ((τ.take (nOut env)).take 6) ((r.take (nOut env)).take 6))
            (eqProd ((τ.take (nOut env)).drop 6) ((r.take (nOut env)).drop 6)))
            (eqProd (τ.drop (nOut env)) (r.drop (nOut env)))) ∧
      scRunC (fun p => Pin env τ r τ' γ p 2) 2 []
          (add (add (linAt (finAt env τ r 0) (finAt env τ r 1) (finAt env τ r 2) γ)
            ((decode env.w).constSum (sidesOf γ) (r.take (nOut env)))) (mul (cube γ) ((linSys env).constSum (sidesOf γ) τ')))
          ρ =
        mul (val (withCh env (τ ++ (r ++ (τ' ++ (γ :: ρ))))))
          (add ((decode env.w).weight (sidesOf γ) (r.take (nOut env)) ρ) (mul (cube γ) ((linSys env).weight (sidesOf γ) τ' ρ))) := by
  have hrecv' : recvOk (Model (withCh env (τ ++ (r ++ (τ' ++ (γ :: ρ)))))) = true :=
    (@recvOk_words (Model (withCh env (τ ++ (r ++ (τ' ++ (γ :: ρ)))))) (St F) (Model env) (St F)
      (model (withCh env (τ ++ (r ++ (τ' ++ (γ :: ρ)))))).toOps (model env).toOps (fun _ => rfl)).trans hrecv
  obtain ⟨hout, hin⟩ := (receive_model (withCh env (τ ++ (r ++ (τ' ++ (γ :: ρ))))) h2 hrecv').2.1 hacc
  have hAv : nAll env = nOut env + lanes env := rfl
  obtain ⟨s1, s2, s3, s3n, s4, s5, s5l, s5r, sτ', s6, s7, s8, s9, s10⟩ := split_reads τ r τ' ρ γ (nOut env)
    (decode env.w).rowVars (lanes env) (nAll env) (nLin env) (nIn env) rfl rfl hτ hr hτ' hρ
  have hA : nAll (withCh env (τ ++ (r ++ (τ' ++ (γ :: ρ))))) = nAll env := rfl
  have hO : nOut (withCh env (τ ++ (r ++ (τ' ++ (γ :: ρ))))) = nOut env := rfl
  have hL : lanes (withCh env (τ ++ (r ++ (τ' ++ (γ :: ρ))))) = lanes env := rfl
  have hLn : nLin (withCh env (τ ++ (r ++ (τ' ++ (γ :: ρ))))) = nLin env := rfl
  have hch : (withCh env (τ ++ (r ++ (τ' ++ (γ :: ρ))))).ch = τ ++ (r ++ (τ' ++ (γ :: ρ))) := rfl
  have hfin : ∀ k, fin (withCh env (τ ++ (r ++ (τ' ++ (γ :: ρ))))) k = finAt env τ r k := fun k => by
    unfold fin finAt; rw [hA]
    exact congrArg (fun l => (env.P l 1).getD k zero) s8
  have hgam : gam (withCh env (τ ++ (r ++ (τ' ++ (γ :: ρ))))) = γ := by unfold gam; rw [hA, hLn]; exact s6
  constructor
  · unfold outerCheck at hout
    simp only [hA, hO, hL, hch, show (withCh env (τ ++ (r ++ (τ' ++ (γ :: ρ))))).w = env.w from rfl,
      show (withCh env (τ ++ (r ++ (τ' ++ (γ :: ρ))))).nd = env.nd from rfl, s1, s2, s3, s4, s5, s5l, s5r, hfin] at hout
    have hl1 : ((τ.take (nOut env)).drop 6).length = (decode env.w).rowVars := by
      simp only [List.length_drop, List.length_take, hτ]; unfold nAll nOut; omega
    have hl2 : ((r.take (nOut env)).drop 6).length = (decode env.w).rowVars := by
      simp only [List.length_drop, List.length_take, hr]; unfold nAll nOut; omega
    have hl3 : (τ.drop (nOut env)).length = lanes env := by simp only [List.length_drop, hτ]; unfold nAll; omega
    have hl4 : (r.drop (nOut env)).length = lanes env := by simp only [List.length_drop, hr]; unfold nAll; omega
    rw [eqLanes_eq _ _ _ hl1 hl2, eqLanes_eq _ _ _ hl3 hl4] at hout
    rw [← WiringCRun.eq_of_add_eq_zero h2 _ _ hout]
    apply nodeRun_congr
    intro j hj
    simp only [List.nil_append, Qo, Qτ, List.length_take, Nat.min_eq_left (show j ≤ r.length by omega)]
    rw [hA, hch, s9 j (by omega)]
    rfl
  · unfold innerCheck at hin
    rw [linConst_eq, linWeight_eq] at hin
    simp only [hA, hO, hLn, show nIn (withCh env (τ ++ (r ++ (τ' ++ (γ :: ρ))))) = nIn env from rfl, hch,
      show (withCh env (τ ++ (r ++ (τ' ++ (γ :: ρ))))).w = env.w from rfl, s3n, sτ', s7, hfin, hgam,
      show linSys (withCh env (τ ++ (r ++ (τ' ++ (γ :: ρ))))) = linSys env from rfl] at hin
    unfold gam3 at hin
    rw [hgam] at hin
    unfold cube
    rw [← WiringCRun.eq_of_add_eq_zero h2 _ _ hin]
    unfold linAt
    apply scRunC_congr
    intro j hj
    rw [hρ] at hj
    simp only [List.nil_append, Qi, Pin, List.length_take, Nat.min_eq_left (show j ≤ ρ.length by omega)]
    rw [hA, hLn, hch, s10 j (by omega)]
    rfl

end accept

/-! ## Soundness of the definition that runs -/

section sound

open Dsig.Verifier.WiringCRunSound (filter_len_mono)

variable {F : Type} [LawfulField F]

/-- `A + γ B + γ² C` of the finals the strategy sends after `τ ‖ r`. -/
noncomputable def linF (env : Env F) (τ r : List F) (γ : F) : F :=
  linAt (finAt env τ r 0) (finAt env τ r 1) (finAt env τ r 2) γ

/-- An accepting run whose returned claim is true of `m`, at the tuple `ch`. -/
noncomputable def accTrue [DecidableEq F] (env : Env F) (m : Nat → F) (ch : List F) : Bool :=
  (receive (H := Model (withCh env ch)) (⟨[], 0, true⟩ : St F)).ok &&
    decide (val (withCh env ch) =
      mle m (seg ch (2 * nAll env + nLin env + 1) (nIn env) ++ seg ch (nAll env + nOut env) (lanes env)))

omit [LawfulField F] in
/-- No tuple passes the false filter. -/
theorem none_count {α : Type} (S : List α) (a : Nat) :
    ((tuples S a).filter fun _ => false).length * S.length ≤ 0 * S.length ^ a := by
  have e : ((tuples S a).filter fun _ => false) = [] := List.filter_eq_nil_iff.mpr (fun _ _ => by simp)
  rw [e]
  simp

/-- The product rows' side `k` over the lanes at `r` (true value of the final `k`). -/
def tP (W : WordSys) (m : Nat → F) (n : Nat) (r : List F) (k : Nat) : F := mle (sideValL W m n k) r

/-- The linear rows' side `k` at `τ'`, of the lanes folded at `r_l`. -/
def tL (WL : WordSys) (m : Nat → F) (K n : Nat) (r τ' : List F) (k : Nat) : F :=
  mle (sideVal WL (laneFold m K (r.drop n)) k) τ'

/-- **A side of the lanes folded at `rl`** at a bit-row is the lanes' sides there, folded. -/
theorem sideVal_laneFold (W : WordSys) (m : Nat → F) (K s y : Nat) (rl : List F) :
    sideVal W (laneFold m K rl) s y = mle (fun l => sideVal W (lane m K l) s y) rl := by
  unfold sideVal sideComb lane laneFold
  rw [mle_add, mle_const, mle_sumTo (fun x l => mul (matrix W.entries (unitSides s) y x) (m (x + 2 ^ K * l)))]
  congr 1
  exact sumTo_congr _ fun x _ => (mle_scale _ _ _).symm

/-- The linear rows' inner target, at any point when there are none (their system has no entries). -/
theorem lin_target (h2 : Char2 F) (env : Env F) (hrecv : recvOk (Model env) = true) (mf : Nat → F)
    (sides τ' : List F) (hτ' : τ'.length = nLin env) :
    mle (sideComb (linSys env) mf sides) τ' =
      add (cubeSum (innerTerms (linSys env) mf sides τ') (nIn env)) ((linSys env).constSum sides τ') := by
  obtain ⟨-, hwv, hnL⟩ := linSys_facts env hrecv
  by_cases h0 : env.w 8 = 0
  · have hS : linSys env = { wordCount := (decode env.w).wordCount } := by simp [linSys, h0]
    have he : (linSys env).entries = [] := by
      rw [hS]; simp [WordSys.entries, WordSys.itemRows, WordSys.placed, WordSys.plan, WordSys.items, layoutFrom]
    have hc : (linSys env).consts = [] := by
      rw [hS]; simp [WordSys.consts, WordSys.itemRows, WordSys.placed, WordSys.plan, WordSys.items, layoutFrom]
    have hz : ∀ y, sideComb (linSys env) mf sides y = zero := fun y => by
      unfold sideComb matrix column
      rw [he, hc]
      simp only [List.map_nil, sumList]
      rw [sumTo_eq_zero _ (fun x _ => LawfulCommRing.zero_mul _), zero_add]
    rw [funext hz, mle_const]
    unfold cubeSum WordSys.constSum constOf
    rw [hc]
    simp only [innerTerms, evalTerms, prodAt, Factor.full, matrix, he, List.map_nil, sumList]
    rw [sumTo_eq_zero _ (fun x _ => by rw [mle_const]; field_alg)]
    field_alg
  · rw [show nLin env = 6 + (linSys env).rowVars by rw [hnL]; simp [h0]] at hτ'
    rw [show nIn env = 6 + (linSys env).wordVars by rw [hwv]; rfl]
    exact inner_target h2 _ mf sides τ' hτ'

/-- The linear rows' weight column's extension is their step weight (zero when there are none). -/
theorem lin_eval (h2 : Char2 F) (env : Env F) (hrecv : recvOk (Model env) = true) (sides τ' ρ : List F)
    (hτ' : τ'.length = nLin env) (hρ : ρ.length = nIn env) :
    mle (fun x => mle (fun y => matrix (linSys env).entries sides y x) τ') ρ = (linSys env).weight sides τ' ρ := by
  obtain ⟨hokL, hwv, hnL⟩ := linSys_facts env hrecv
  by_cases h0 : env.w 8 = 0
  · have hS : linSys env = { wordCount := (decode env.w).wordCount } := by simp [linSys, h0]
    have he : (linSys env).entries = [] := by
      rw [hS]; simp [WordSys.entries, WordSys.itemRows, WordSys.placed, WordSys.plan, WordSys.items, layoutFrom]
    unfold WordSys.weight weightOf matrix
    rw [he]
    simp [sumList, mle_const]
  · rw [show nLin env = 6 + (linSys env).rowVars by rw [hnL]; simp [h0]] at hτ'
    exact (WordSys.weight_eq_mle h2 _ hokL sides τ' ρ hτ' (by rw [hρ, hwv]; rfl)).symm

/-- **The inner half**: at `τ ‖ r ‖ τ'` with finals and linear sides that are not all the true
values (`hdiff`), the challenges `γ ‖ ρ` on which the run accepts with a true claim are at most
`(5 + 2(6 + wv)) |S|^(1 + 6 + wv) / |S|`: five `γ` where the two quintics agree (`quint_count`),
then the inner sum-check from a false claim (`sumcheck_sound_terms`). -/
theorem inner_count [DecidableEq F] (h2 : Char2 F) (env : Env F) (hrecv : recvOk (Model env) = true)
    (S : List F) (hS : S.Nodup) (m : Nat → F) (τ r τ' : List F) (hτl : τ.length = nAll env)
    (hrl : r.length = nAll env) (hτ'l : τ'.length = nLin env)
    (hdiff : ¬ (finAt env τ r 0 = tP (decode env.w) m (nOut env) r 0 ∧ finAt env τ r 1 = tP (decode env.w) m (nOut env) r 1 ∧
      finAt env τ r 2 = tP (decode env.w) m (nOut env) r 2 ∧
      zero = tL (linSys env) m (nIn env) (nOut env) r τ' 0 ∧ zero = tL (linSys env) m (nIn env) (nOut env) r τ' 1 ∧
      zero = tL (linSys env) m (nIn env) (nOut env) r τ' 2)) :
    ((tuples S (1 + nIn env)).filter fun s => accTrue env m (τ ++ (r ++ (τ' ++ s)))).length * S.length
      ≤ (5 + 2 * nIn env) * S.length ^ (1 + nIn env) := by
  have hok : (decode env.w).ok := (wordsOk_of_recv env hrecv).ok
  have hNv : nOut env = 6 + (decode env.w).rowVars := rfl
  have hle : nOut env ≤ r.length := by rw [hrl]; unfold nAll; omega
  have hrn : (r.take (nOut env)).length = 6 + (decode env.w).rowVars := by simp; omega
  let W := decode env.w
  let WL := linSys env
  let mf := laneFold m (6 + W.wordVars) (r.drop (nOut env))
  let lin6T := fun γ => lin6 (tP W m (nOut env) r 0) (tP W m (nOut env) r 1) (tP W m (nOut env) r 2)
    (tL WL m (nIn env) (nOut env) r τ' 0) (tL WL m (nIn env) (nOut env) r τ' 1) (tL WL m (nIn env) (nOut env) r τ' 2) γ
  refine count_compose S 1 (nIn env) 5 (2 * nIn env)
    (fun g => decide (lin6 (finAt env τ r 0) (finAt env τ r 1) (finAt env τ r 2) zero zero zero (g.getD 0 zero) =
      lin6T (g.getD 0 zero))) _ ?_ ?_
  · have hc1 := count_one S zero (fun γ => decide (lin6 (finAt env τ r 0) (finAt env τ r 1) (finAt env τ r 2) zero zero zero γ =
      lin6T γ))
    rw [hc1, Nat.pow_one]
    exact Nat.mul_le_mul_right _ (quint_count S hS _ _ _ _ _ _ _ _ _ _ _ _ hdiff)
  intro g hgS hg0
  obtain ⟨γ, rfl⟩ : ∃ γ, g = [γ] := by
    have hgl := tuples_length S 1 g hgS
    match g, hgl with
    | [γ], _ => exact ⟨γ, rfl⟩
  simp only [List.getD_cons_zero] at hg0
  let claim := add (add (linF env τ r γ) (W.constSum (sidesOf γ) (r.take (nOut env)))) (mul (cube γ) (WL.constSum (sidesOf γ) τ'))
  have hc : claim ≠ cubeSum (innerTerms2 W WL mf (sidesOf γ) (r.take (nOut env)) (cube γ) τ') (nIn env) := by
    intro h
    simp only [claim] at h
    rw [cubeSum_inner2] at h
    have ht1 := inner_target h2 W mf (sidesOf γ) (r.take (nOut env)) hrn
    have ht2 := lin_target h2 env hrecv mf (sidesOf γ) τ' hτ'l
    rw [funext (sideComb_sidesOf _ mf γ), mle_lin3] at ht1 ht2
    have e1 : linAt (tP W m (nOut env) r 0) (tP W m (nOut env) r 1) (tP W m (nOut env) r 2) γ =
        add (cubeSum (innerTerms W mf (sidesOf γ) (r.take (nOut env))) (nIn env)) (W.constSum (sidesOf γ) (r.take (nOut env))) := by
      unfold tP linAt
      rw [mle_sideValL _ m _ 0 r hle, mle_sideValL _ m _ 1 r hle, mle_sideValL _ m _ 2 r hle]
      exact ht1
    have e2 : linAt (tL WL m (nIn env) (nOut env) r τ' 0) (tL WL m (nIn env) (nOut env) r τ' 1)
        (tL WL m (nIn env) (nOut env) r τ' 2) γ =
        add (cubeSum (innerTerms WL mf (sidesOf γ) τ') (nIn env)) (WL.constSum (sidesOf γ) τ') := by
      unfold tL linAt
      exact ht2
    have key : lin6T γ = lin6 (finAt env τ r 0) (finAt env τ r 1) (finAt env τ r 2) zero zero zero γ := by
      show add (linAt _ _ _ γ) (mul (mul (mul γ γ) γ) (linAt _ _ _ γ)) =
        add (linAt _ _ _ γ) (mul (mul (mul γ γ) γ) (linAt zero zero zero γ))
      rw [e1, e2]
      have hz : linAt (zero : F) zero zero γ = zero := by unfold linAt; field_alg
      rw [hz]
      generalize cubeSum (innerTerms W mf (sidesOf γ) (r.take (nOut env))) (nIn env) = cP at h ⊢
      generalize cubeSum (innerTerms WL mf (sidesOf γ) τ') (nIn env) = cL at h ⊢
      generalize W.constSum (sidesOf γ) (r.take (nOut env)) = kP at h ⊢
      generalize WL.constSum (sidesOf γ) τ' = kL at h ⊢
      have h' : add (add (linF env τ r γ) kP) (mul (cube γ) kL) = add cP (mul (cube γ) cL) := h
      unfold cube at h'
      unfold linF at h'
      calc add (add cP kP) (mul (mul (mul γ γ) γ) (add cL kL))
          = add (add cP (mul (mul (mul γ γ) γ) cL)) (add kP (mul (mul (mul γ γ) γ) kL)) := by field_alg
        _ = add (add (add (linAt (finAt env τ r 0) (finAt env τ r 1) (finAt env τ r 2) γ) kP)
              (mul (mul (mul γ γ) γ) kL)) (add kP (mul (mul (mul γ γ) γ) kL)) := by rw [h']
        _ = add (linAt (finAt env τ r 0) (finAt env τ r 1) (finAt env τ r 2) γ)
              (add (add kP (mul (mul (mul γ γ) γ) kL)) (add kP (mul (mul (mul γ γ) γ) kL))) := by field_alg
        _ = add (linAt (finAt env τ r 0) (finAt env τ r 1) (finAt env τ r 2) γ) (mul (mul (mul γ γ) γ) zero) := by
              rw [add_self_char2 h2]; field_alg
    rw [key] at hg0
    simp at hg0
  have h := sumcheck_sound_terms S hS (nIn env)
    (innerTerms2 W WL mf (sidesOf γ) (r.take (nOut env)) (cube γ) τ')
    (inner2_valid _ _ _ _ _ _ _) (fun _ => 2) (inner2_deg _ _ _ _ _ _ _)
    (fun pref => ⟨scStratC (Pin env τ r τ' γ) 2 2 claim pref 2⟩) _ hc
  rw [degSum_const _ 2 _ 0 (fun _ _ => rfl), Nat.mul_comm (nIn env) 2] at h
  refine Nat.le_trans (Nat.mul_le_mul_right _ (filter_len_mono _ _ _ (fun ρ hρS hB => ?_))) h
  unfold accTrue at hB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.cons_append, List.nil_append] at hB
  obtain ⟨hacc, hval⟩ := hB
  have hρl : ρ.length = nIn env := tuples_length S _ ρ hρS
  have hin := (accept_reads h2 env hrecv τ r τ' ρ γ hτl hrl hτ'l hρl hacc).2
  obtain ⟨-, -, -, -, -, -, -, s5r, -, -, s7, -⟩ := split_reads τ r τ' ρ γ (nOut env) (decode env.w).rowVars
    (lanes env) (nAll env) (nLin env) (nIn env) rfl rfl hτl hrl hτ'l hρl
  rw [s7, s5r] at hval
  have hv : mle m (ρ ++ r.drop (nOut env)) = mle mf ρ := by
    rw [← mle_laneFold, hρl]
    rfl
  apply decide_eq_true
  rw [scRun_stratC (Pin env τ r τ' γ) 2 2 (by decide) claim ρ [] claim rfl]
  unfold claim linF
  rw [hin, evalMle_inner2, lin_eval h2 env hrecv _ τ' ρ hτ'l hρl,
    ← WordSys.weight_eq_mle h2 W hok _ _ _ hrn (by rw [hρl]; rfl), hval, hv, mul_comm]

/-- **Soundness of the definition that runs, with lanes.** `WordRowsC.receive` with `lv` lane
variables (statement word `7`; `SimdWordAndCo` runs `2^lv` lanes of one word system, `WordAndCo`
has `lv = 0`) draws `τ` of `N = n + lv` coordinates (`n = 6 + rowVars`), runs `N` outer rounds
(challenges `r`), draws the linear rows' point `τ'` (`nLin` coordinates: six bit and their row
variables, none without linear rows) and `γ`, and runs `6 + wv` inner rounds (challenges `ρ`); it
returns the claim `(ρ ‖ r_l, v)` on the segment, `r_l` the last `lv` outer challenges. The segment
is a table `m` whose lane `l` is `x ↦ m (x + 2^(6 + wv) l)`. Over the challenges
`ch ∈ S^(2N + nLin + 1 + 6 + wv)`, run against any prover strategy `env.P`, on statement words
`env.w` the receiver admits and a table `m` one of whose lanes has a false active row of the
product rows `W = decode env.w` (`A · B + C ≠ 0` at one of its 64 bits, `gateAt`) or a nonzero side
of a linear row (`linSys env`, the statement from word `8`: each of its rows says that its three
sides vanish): the tuples on which the compiled receiver accepts and its returned claim is true of
`m` (`v = m~(ρ ‖ r_l)`) are at most
`(N + 3N + lv + nLin + 5 + 2(6 + wv)) |S|^(2N + nLin + 1 + 6 + wv) / |S|`.

The bound is the composition (`Dsig.Piop.Twist.count_compose`) over `τ ‖ r ‖ τ' ‖ γ ‖ ρ`, in two
cases.
* A false product row: `τ`, `N`: the outer sum `Σ_y eq(τ, y) (A B + C)(y)` over every lane is the
  extension of the lanes' gate at `τ` (`cubeSum_outer`), which is not the zero table
  (`gateL_ne`); `r`, `3N`: at any other `τ` the claim `0` is false and the outer rounds end at the
  summand's value on at most `3N |S|^N / |S|` of the `r` (`sumcheck_sound_terms_nodes`), so at any
  other `r` an accepting run's finals differ from the sides' values (`accept_reads`,
  `mle_outerEqL`); then `inner_count`.
* Every product row holds and a linear row's side is not zero: `r`, `lv`: that side's value folded
  over the lanes at `r_l` vanishes on at most `lv |S|^N / |S|` of the `r` (`mle_zero_count`,
  `sideVal_laneFold`); `τ'`, `nLin`: if the finals are the sides' values, the folded side's
  extension vanishes at at most `nLin |S|^nLin / |S|` of the `τ'`; then `inner_count`.

Hypotheses and who discharges them: `Char2 F` (`GF(2^64)` and its extensions); `hrecv`,
`receive`'s own first check (it refuses otherwise); `hnd`, the environment's node `2` is
neither `0` nor `1` (`domain_node(2)` of `GF(2^64)` is the bit pattern `2`, the generator `x`);
`hS`, the challenge set has no repeats; `hfalse`, the false row of some lane. Nothing is assumed
of the run's lengths: the code refuses a scratch list of `2 ^ 58` entries after the step weights
(`receive_model`). The prover strategy is arbitrary. -/
theorem receive_sound_lanes [DecidableEq F] (h2 : Char2 F) (env : Env F) (hrecv : recvOk (Model env) = true)
    (hnd : env.nd 2 ≠ zero ∧ env.nd 2 ≠ one) (S : List F) (hS : S.Nodup) (m : Nat → F)
    (hfalse : (∃ l, l < 2 ^ lanes env ∧ ∃ p ∈ (decode env.w).rows, ∃ b, b < 64 ∧
        gateAt (decode env.w) (lane m (nIn env) l) (64 * p + b) ≠ zero) ∨
      (∃ l, l < 2 ^ lanes env ∧ ∃ y, y < 2 ^ nLin env ∧ ∃ s, s < 3 ∧
        sideVal (linSys env) (lane m (nIn env) l) s y ≠ zero)) :
    ((tuples S (2 * nAll env + nLin env + 1 + nIn env)).filter fun ch => accTrue env m ch).length * S.length
    ≤ (nAll env + 3 * nAll env + lanes env + nLin env + 5 + 2 * nIn env) *
        S.length ^ (2 * nAll env + nLin env + 1 + nIn env) := by
  have hNv : nOut env = 6 + (decode env.w).rowVars := rfl
  have hAv : nAll env = nOut env + lanes env := rfl
  have hsplit : 2 * nAll env + nLin env + 1 + nIn env = nAll env + (nAll env + (nLin env + (1 + nIn env))) := by omega
  rw [hsplit]
  have hcongr : ∀ (τ r τ' s : List F), accTrue env m (τ ++ (r ++ (τ' ++ s))) = accTrue env m (τ ++ (r ++ (τ' ++ s))) :=
    fun _ _ _ _ => rfl
  by_cases hP : ∃ l, l < 2 ^ lanes env ∧ ∃ p ∈ (decode env.w).rows, ∃ b, b < 64 ∧
      gateAt (decode env.w) (lane m (nIn env) l) (64 * p + b) ≠ zero
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_right _
      (show nAll env + (3 * nAll env + (0 + (5 + 2 * nIn env))) ≤ _ by omega))
    refine count_compose S (nAll env) (nAll env + (nLin env + (1 + nIn env))) (nAll env)
      (3 * nAll env + (0 + (5 + 2 * nIn env)))
      (fun τ => decide (mle (gateL (decode env.w) m (nOut env)) τ = zero)) _
      (mle_zero_count S hS _ _ (gateL_ne _ m (lanes env) hP)) ?_
    intro τ hτS hτ0
    have hτl : τ.length = nAll env := tuples_length S _ τ hτS
    have hgood : (zero : F) ≠ cubeSum (outerTerms (decode env.w) m (nOut env) τ) (nAll env) := by
      rw [cubeSum_outer h2 _ m _ τ _ hτl (by omega)]
      intro h
      rw [← h] at hτ0
      simp at hτ0
    refine count_compose S (nAll env) (nLin env + (1 + nIn env)) (3 * nAll env) (0 + (5 + 2 * nIn env))
      (fun r => decide (nodeRun (env.nd 2) (Qτ env τ) [] zero r =
        evalMle (outerTerms (decode env.w) m (nOut env) τ) r)) _ ?_ ?_
    · have h := sumcheck_sound_terms_nodes S hS (wNode (env.nd 2)) (by simp [wNode]) (by simp [wNode]) (nAll env)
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
    by_cases htrue : finAt env τ r 0 = tP (decode env.w) m (nOut env) r 0 ∧
        finAt env τ r 1 = tP (decode env.w) m (nOut env) r 1 ∧ finAt env τ r 2 = tP (decode env.w) m (nOut env) r 2
    · refine Nat.le_trans (Nat.mul_le_mul_right _ (filter_len_mono _ (fun _ => false) _ ?_)) ?_
      rotate_left
      · have e : ∀ l : List (List F), (l.filter fun _ => false).length = 0 := fun l => by
          induction l with
          | nil => rfl
          | cons _ _ ih => simp [ih]
        rw [e]
        simp
      intro s hs hB
      exfalso
      unfold accTrue at hB
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
      obtain ⟨hacc, -⟩ := hB
      have hsl := tuples_length S _ s hs
      obtain ⟨τ', γ, ρ, rfl, hτ'l⟩ : ∃ τ' γ ρ, s = τ' ++ (γ :: ρ) ∧ τ'.length = nLin env := by
        refine ⟨s.take (nLin env), s.getD (nLin env) zero, s.drop (nLin env + 1), ?_, by simp; omega⟩
        conv => lhs; rw [← List.take_append_drop (nLin env) s]
        congr 1
        rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        simp
      have hρl : ρ.length = nIn env := by simp at hsl; omega
      have ha := (accept_reads h2 env hrecv τ r τ' ρ γ hτl hrl hτ'l hρl hacc).1
      rw [ha, evalMle_outer, mle_outerEqL h2 τ r (nOut env) (lanes env) (by omega) hτl hrl] at hr0
      unfold tP at htrue
      rw [← htrue.1, ← htrue.2.1, ← htrue.2.2] at hr0
      exact absurd (mul_comm _ _) (of_decide_eq_false hr0)
    · refine count_compose S (nLin env) (1 + nIn env) 0 (5 + 2 * nIn env) (fun _ => false) _ (none_count S _) ?_
      intro τ' hτ'S _
      have hτ'l : τ'.length = nLin env := tuples_length S _ τ' hτ'S
      exact inner_count h2 env hrecv S hS m τ r τ' hτl hrl hτ'l
        (fun h => htrue ⟨h.1, h.2.1, h.2.2.1⟩)
  · obtain ⟨l, hl, y, hy, s, hs, hne⟩ := hfalse.resolve_left hP
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right _
      (show 0 + (lanes env + (nLin env + (5 + 2 * nIn env))) ≤ _ by omega))
    refine count_compose S (nAll env) (nAll env + (nLin env + (1 + nIn env))) 0
      (lanes env + (nLin env + (5 + 2 * nIn env))) (fun _ => false) _ (none_count S _) ?_
    intro τ hτS _
    have hτl : τ.length = nAll env := tuples_length S _ τ hτS
    let v : Nat → F := fun l' => sideVal (linSys env) (lane m (nIn env) l') s y
    refine count_compose S (nAll env) (nLin env + (1 + nIn env)) (lanes env) (nLin env + (5 + 2 * nIn env))
      (fun r => decide (mle v (r.drop (nOut env)) = zero)) _ ?_ ?_
    · rw [hAv]
      have h0 := count_compose S (nOut env) (lanes env) 0 (lanes env) (fun _ => false)
        (fun r => decide (mle v (r.drop (nOut env)) = zero)) (none_count S _) (fun p hp _ => by
          have hpl : p.length = nOut env := tuples_length S _ p hp
          have e : ∀ q : List F, (p ++ q).drop (nOut env) = q := fun q => by
            rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
          simp only [e]
          exact mle_zero_count S hS v (lanes env) ⟨l, hl, hne⟩)
      simpa using h0
    intro r hrS hr0
    have hrl : r.length = nAll env := tuples_length S _ r hrS
    have hfold : sideVal (linSys env) (laneFold m (nIn env) (r.drop (nOut env))) s y ≠ zero := by
      rw [sideVal_laneFold]
      intro h
      simp [v, h] at hr0
    by_cases htrue : finAt env τ r 0 = tP (decode env.w) m (nOut env) r 0 ∧
        finAt env τ r 1 = tP (decode env.w) m (nOut env) r 1 ∧ finAt env τ r 2 = tP (decode env.w) m (nOut env) r 2
    · refine count_compose S (nLin env) (1 + nIn env) (nLin env) (5 + 2 * nIn env)
        (fun τ' => decide (mle (sideVal (linSys env) (laneFold m (nIn env) (r.drop (nOut env))) s) τ' = zero)) _
        (mle_zero_count S hS _ _ ⟨y, hy, hfold⟩) ?_
      intro τ' hτ'S hτ'0
      have hτ'l : τ'.length = nLin env := tuples_length S _ τ' hτ'S
      refine inner_count h2 env hrecv S hS m τ r τ' hτl hrl hτ'l (fun h => ?_)
      have hz : tL (linSys env) m (nIn env) (nOut env) r τ' s = zero := by
        rcases s with _ | _ | _ | s
        · exact h.2.2.2.1.symm
        · exact h.2.2.2.2.1.symm
        · exact h.2.2.2.2.2.symm
        · omega
      unfold tL at hz
      simp [hz] at hτ'0
    · refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (show 0 + (5 + 2 * nIn env) ≤ nLin env + (5 + 2 * nIn env) by omega))
      refine count_compose S (nLin env) (1 + nIn env) 0 (5 + 2 * nIn env) (fun _ => false) _ (none_count S _) ?_
      intro τ' hτ'S _
      have hτ'l : τ'.length = nLin env := tuples_length S _ τ' hτ'S
      exact inner_count h2 env hrecv S hS m τ r τ' hτl hrl hτ'l
        (fun h => htrue ⟨h.1, h.2.1, h.2.2.1⟩)

/-- **Soundness of the definition that runs, flat**: `receive_sound_lanes` at no lane variables
(word `7` is `0`, what `WordAndCo::verify_in` writes: `word_rows_lean::receive(.., 0, ..)`), where
the claim is `(ρ, m~(ρ))` and the false row is of `m` itself. -/
theorem receive_sound [DecidableEq F] (h2 : Char2 F) (env : Env F) (hrecv : recvOk (Model env) = true)
    (hlanes : lanes env = 0) (hnd : env.nd 2 ≠ zero ∧ env.nd 2 ≠ one) (S : List F) (hS : S.Nodup) (m : Nat → F)
    (hfalse : (∃ p ∈ (decode env.w).rows, ∃ b, b < 64 ∧ gateAt (decode env.w) m (64 * p + b) ≠ zero) ∨
      (∃ y, y < 2 ^ nLin env ∧ ∃ s, s < 3 ∧ sideVal (linSys env) m s y ≠ zero)) :
    ((tuples S (2 * nOut env + nLin env + 1 + nIn env)).filter fun ch => accTrue env m ch).length * S.length
      ≤ (nOut env + 3 * nOut env + nLin env + 5 + 2 * nIn env) * S.length ^ (2 * nOut env + nLin env + 1 + nIn env) := by
  have hA : nAll env = nOut env := by unfold nAll; rw [hlanes, Nat.add_zero]
  have hlm : lane m (nIn env) 0 = m := by funext x; simp [lane]
  have h := receive_sound_lanes h2 env hrecv hnd S hS m (by
    rcases hfalse with h | h
    · exact Or.inl ⟨0, by rw [hlanes]; decide, by rw [hlm]; exact h⟩
    · exact Or.inr ⟨0, by rw [hlanes]; decide, by rw [hlm]; exact h⟩)
  rw [hA, hlanes, Nat.add_zero] at h
  exact h

end sound

#assert_std_axioms layoutFrom_sorted itemRows_sorted rows_sorted rows_nodup rows_lt eqVec_dot eqLow_eq_sum eqLow_eq_mle
  sideComb_sidesOf mle_lin3 inner_target evalMle_inner evalMle_outer cubeSum_outer gate_ne
  tuples_one count_one quad_count nodes_distinct outer_valid outer_deg inner_valid inner_deg nodeRun_congr scRunC_congr
  seg_eq seg_left seg_right split_reads wordsOk_of_recv accept_reads receive_sound_lanes receive_sound
  sumList_ite_mul split_mod split_div gateL_ne eqLanes_prodTo eqProd_prodTo eqLanes_eq mle_outerEqL eqProd_append
  eqLow_eq_eqProd quint_count inner2_valid inner2_deg cubeSum_inner2 evalMle_inner2 linSys_facts linConst_eq linWeight_eq
  sideVal_laneFold lin_target lin_eval inner_count
  mle_sideValL mle_laneFold

end Dsig.Verifier.WordRowsCRunSound
