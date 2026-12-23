-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Infer.SparseMoeRouting
import Dsig.Tooth

/-!
# What a mixture-of-experts receipt establishes

The network of `dreggference_moe_verify::net::forward` is a program that asks for matrix products and computes everything else itself
(`Net`): which experts a request goes to, the normalization, the activation functions, the gates, the residuals. The prover answers
from the weights (`Net.run`). The verifier answers from the receipt and keeps each answer as a claim (`Net.replay`).

* `replay_exact`: if the claims are the weights' products, the replayed outputs are the network's. Nothing between two products needs a
  proof, and there is no output of one product that is not the next one's input.
* `accepted`: so an accepted receipt with other outputs has a product that is not the weights', which the proofs of the products
  (`Window.window_bound` and the opening) are about.
* `receipt_exists`: and the honest run's products are always replayed.
* `run_unread`: weights the run did not ask for play no part, so neither prover nor auditor reads them.
* `routed_is_dense`: the sum over the routed experts is the sum over all of them with the others' gates at zero.
-/

namespace Dreggference.Moe.Receipt
open Dsig.Infer.SparseMoeRouting
set_option autoImplicit false

/-- A network, by the products it asks for. `Id` names a matrix. -/
inductive Net (Id α : Type) where
  | done (a : α)
  | ask (id : Id) (x : List Int) (next : List Int → Net Id α)

/-- A product that was asked for and the answer. -/
structure Step (Id : Type) where
  id : Id
  x : List Int
  y : List Int

variable {Id α : Type}

/-- The network over weights: `mul id x` is `x Wᵀ` for the matrix of that name. -/
def Net.run (mul : Id → List Int → List Int) : Net Id α → α
  | done a => a
  | ask id x next => (next (mul id x)).run mul

/-- The products of a run. -/
def Net.steps (mul : Id → List Int → List Int) : Net Id α → List (Step Id)
  | done _ => []
  | ask id x next => ⟨id, x, mul id x⟩ :: (next (mul id x)).steps mul

/-- The network over a receipt's products: its outputs and the claims made on the way. Refuses products too few or left over. -/
def Net.replay : Net Id α → List (List Int) → Option (α × List (Step Id))
  | done a, [] => some (a, [])
  | done _, _ :: _ => none
  | ask _ _ _, [] => none
  | ask id x next, y :: ys => ((next y).replay ys).map fun r => (r.1, ⟨id, x, y⟩ :: r.2)

theorem replay_exact (mul : Id → List Int → List Int) : ∀ (net : Net Id α) (ys : List (List Int)) (a : α) (claims : List (Step Id)),
    net.replay ys = some (a, claims) → (∀ s ∈ claims, s.y = mul s.id s.x) → a = net.run mul ∧ claims = net.steps mul
  | .done _, [], _, _, h, _ => by
    simp only [Net.replay, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  | .ask id x next, y :: ys, a, claims, h, truth => by
    simp only [Net.replay, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨b, rest⟩, hr, rfl, rfl⟩ := h
    have hy : y = mul id x := truth _ List.mem_cons_self
    subst hy
    have ih := replay_exact mul (next (mul id x)) ys b rest hr fun s hs => truth s (List.mem_cons_of_mem _ hs)
    exact ⟨ih.1, by rw [Net.steps, ih.2]⟩

/-- **What an accepted receipt means.** Its outputs are the network's over the release's weights, or one of its products is false. -/
theorem accepted (mul : Id → List Int → List Int) {net : Net Id α} {ys : List (List Int)} {a : α} {claims : List (Step Id)}
    (h : net.replay ys = some (a, claims)) : a = net.run mul ∨ ∃ s ∈ claims, s.y ≠ mul s.id s.x := by
  by_cases truth : ∀ s ∈ claims, s.y = mul s.id s.x
  · exact .inl (replay_exact mul net ys a claims h truth).1
  · obtain ⟨s, hs⟩ := Classical.not_forall.mp truth
    exact .inr ⟨s, Classical.not_imp.mp hs⟩

theorem receipt_exists (mul : Id → List Int → List Int) : ∀ net : Net Id α,
    net.replay ((net.steps mul).map Step.y) = some (net.run mul, net.steps mul)
  | .done _ => rfl
  | .ask id x next => by
    simp only [Net.steps, List.map_cons, Net.replay, receipt_exists mul (next (mul id x)), Option.map_some, Net.run]

/-- Other weights that agree on the products of the run give the same run. -/
theorem run_unread (mul mul' : Id → List Int → List Int) : ∀ net : Net Id α,
    (∀ s ∈ net.steps mul, mul' s.id s.x = s.y) → net.run mul' = net.run mul ∧ net.steps mul' = net.steps mul
  | .done _, _ => ⟨rfl, rfl⟩
  | .ask id x next, h => by
    have e : mul' id x = mul id x := h _ List.mem_cons_self
    have ih := run_unread mul mul' (next (mul id x)) fun s hs => h s (List.mem_cons_of_mem _ hs)
    exact ⟨by simp only [Net.run, e, ih.1], by simp only [Net.steps, e, ih.2]⟩

/-! ## Routing -/

theorem sum_filter (f : Nat → Int) (keep : Nat → Bool) : ∀ l : List Nat,
    (l.map fun e => if keep e then f e else 0).sum = ((l.filter keep).map f).sum
  | [] => rfl
  | e :: l => by
    rw [List.map_cons, List.sum_cons, sum_filter f keep l, List.filter_cons]
    split <;> simp_all

/-- What a block adds for its experts: every expert's output under a gate that is zero outside the top `k`, or the routed ones' alone,
in the order of their numbers. `S` is any list that passes the verifier's check of the logits. -/
theorem routed_is_dense {g : Nat → Int} {E k : Nat} {S : List Nat} (top : IsTopK g E k S) {R : List Nat} (true_ : IsTopK g E k R)
    (gate out : Nat → Int) :
    ((List.range E).map fun e => (if e ∈ R then gate e else 0) * out e).sum =
      (((List.range E).filter fun e => decide (e ∈ S)).map fun e => gate e * out e).sum := by
  rw [← sum_filter]
  congr 1
  apply List.map_congr_left
  intro e _
  have : (e ∈ R) = (e ∈ S) := propext (topK_routing_sound true_ top e)
  simp only [this, decide_eq_true_eq]
  split
  · rfl
  · exact Int.zero_mul _

/-- Without the claim that one product's output is the next one's input, two true products do not make a run: here the second is asked
of another vector. -/
#tooth tooth_unchained_products :
    let double : Unit → List Int → List Int := fun _ x => x.map (2 * ·)
    let net : Net Unit (List Int) := .ask () [1] fun y => .ask () y .done
    double () [1] = [2] ∧ double () [5] = [10] ∧ net.run double ≠ [10] := by decide

#assert_std_axioms replay_exact accepted receipt_exists run_unread routed_is_dense tooth_unchained_products

end Dreggference.Moe.Receipt
