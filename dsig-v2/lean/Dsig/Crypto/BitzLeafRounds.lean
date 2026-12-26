-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.BitzZkBridge

/-! # Honest quadratic rounds of the BitZ leaf reduction

Each summand in `zk_leaf` multiplies two multilinear tables. Compute its
three coefficients from the two endpoint reads of each table, then sum
over the remaining Boolean coordinates. This works for any number of
terms, including the two GKR mask terms. -/

namespace Dsig.Crypto.BitzZkBridge

open Lean.Grind Dsig.Crypto.ZkSumcheckChar2
open Dsig.Crypto.BitzZkGkrCompose (uQuad ev_uQuad cube_upd_below roundPoint_eq_upd
  consistent_of_round_cube)
set_option autoImplicit false

variable {F : Type} [CommRing F] {n : Nat}

/-- An n-variable multilinear factor. -/
structure LeafFactor (F : Type) [CommRing F] (n : Nat) where
  val : (Nat → F) → F
  window : ∀ u v, (∀ j, j < n → u j = v j) → val u = val v
  affine : ∀ y k, k < n → ∀ X, val (upd y k X) =
    val (upd y k 0) + (val (upd y k 1) - val (upd y k 0)) * X

abbrev LeafTerms (F : Type) [CommRing F] (n : Nat) :=
  List (LeafFactor F n × LeafFactor F n)

def leafSum : LeafTerms F n → (Nat → F) → F
  | [], _ => 0
  | (a, b) :: ts, y => a.val y * b.val y + leafSum ts y

def leafCoeffs : LeafTerms F n → (Nat → F) → Nat → Nat → F
  | [], _, _, _ => 0
  | (a, b) :: ts, y, k, i =>
    let a₀ := a.val (upd y k 0)
    let b₀ := b.val (upd y k 0)
    let da := a.val (upd y k 1) - a₀
    let db := b.val (upd y k 1) - b₀
    uQuad (a₀ * b₀) (a₀ * db + da * b₀) (da * db) i + leafCoeffs ts y k i

theorem leafCoeffs_eval (ts : LeafTerms F n) (y : Nat → F) (k : Nat) (hk : k < n) (X : F) :
    ev 2 (leafCoeffs ts y k) X = leafSum ts (upd y k X) := by
  induction ts with
  | nil => simp [ev, psum, leafCoeffs, leafSum] <;> grind
  | cons t ts ih =>
    obtain ⟨a, b⟩ := t
    rw [show leafCoeffs ((a, b) :: ts) y k = (fun i => leafCoeffs ((a, b) :: ts) y k i) from rfl]
    simp only [leafCoeffs]
    simp only [ev_add, ev_uQuad, ih, leafSum, a.affine y k hk X, b.affine y k hk X]
    grind

def leafRounds (ts : LeafTerms F n) (r : Nat → F) (k i : Nat) : F :=
  cube (fun y => leafCoeffs ts y k i) (k + 1) (n - (k + 1)) (roundPoint r k 0)

private theorem evSum (p : (Nat → F) → Nat → F) (X : F) :
    ∀ m lo y, ev 2 (fun i => cube (fun z => p z i) lo m y) X =
      cube (fun z => ev 2 (p z) X) lo m y
  | 0, _, _ => rfl
  | m + 1, lo, y => by simp only [cube, ev_add, evSum p X m]

theorem leafRounds_consistent (ts : LeafTerms F n) (hn : 0 < n)
    (deg : Nat → Nat) (hd : ∀ k, k < n → deg k = 2) (r : Nat → F) :
    Consistent n deg r (leafRounds ts r) (cube (leafSum ts) 0 n (fun _ => 0)) (leafSum ts r) := by
  refine consistent_of_round_cube hn deg r _ (leafSum ts) ?_ ?_
  · intro u v huv
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨a, b⟩ := t
      rw [leafSum, leafSum, a.window u v huv, b.window u v huv, ih]
  · intro k hk X
    rw [hd k hk, roundPoint_eq_upd r k X, cube_upd_below _ _ _ _ _ _ (by omega)]
    unfold leafRounds
    rw [evSum (fun y => leafCoeffs ts y k)]
    simp only [leafCoeffs_eval ts _ k hk]

/-- Populate the model's honest prover. The claim only concerns the
unblinded half. The last value is tied to the two opened lanes and
triples. No intermediate round equation is required. -/
theorem leafHonest_of_products {X : Type} (C : Coins F) (M : Model F X)
    (hn : 0 < C.n) (hd : ∀ k, k < C.n → C.deg k = 2)
    (terms : X → (Nat → F × F × F) → (Nat → F × F × F) →
      (Nat → Nat → Bool) → (Nat → Nat → Bool) → LeafTerms F C.n)
    (rounds : ∀ x h c d m, M.W x h c d m = leafRounds (terms x h c d m) C.r)
    (blind : ∀ x h c d m y, leafSum (terms x h c d m) (upd y (C.n - 1) 1) = 0)
    (claim : ∀ x h c d m,
      cube (fun y => leafSum (terms x h c d m) (upd y (C.n - 1) 0)) 0 (C.n - 1) (fun _ => 0) =
        M.leafClaim (lastH C M x h) (lastC C M x c))
    (final : ∀ x h c d m, leafSum (terms x h c d m) C.r =
      M.leafFinal (lanesD C M x d) (lanesM C M x m) (lastH C M x h) (lastC C M x c)) :
    LeafHonest C M := by
  intro x h c d m
  rw [rounds, ← claim x h c d m, ← final x h c d m]
  have peel := BitzZkLeaf.cube_peel_last (leafSum (terms x h c d m)) (C.n - 1) 0 (fun _ => 0)
  simp only [Nat.sub_add_cancel hn, Nat.zero_add, blind, show ∀ a : F, a + 0 = a by intro a; grind] at peel
  rw [← peel]
  exact leafRounds_consistent _ hn _ hd _

#assert_std_axioms leafCoeffs_eval leafRounds_consistent leafHonest_of_products

end Dsig.Crypto.BitzZkBridge
