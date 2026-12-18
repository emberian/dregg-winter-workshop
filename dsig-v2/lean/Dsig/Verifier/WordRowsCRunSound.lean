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

#assert_std_axioms layoutFrom_sorted itemRows_sorted rows_sorted rows_nodup rows_lt eqVec_dot eqLow_eq_sum eqLow_eq_mle

end Dsig.Verifier.WordRowsCRunSound
