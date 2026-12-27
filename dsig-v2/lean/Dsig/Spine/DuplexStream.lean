-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.LazyPermutation

/-!
# Consecutive squeezes conditional on a permutation log

The first input is fresh. After each reply the duplex applies an injective
padding operation to obtain its next input. Compare the whole stream to
independent states. At each step charge previously used replies and replies
whose padding would return to an exposed input. The test may use the entire
stream. Its conditional probabilities on different first replies need not
have a common small upper bound.
-/

namespace Dsig.Spine.FiatShamir.Lazy
open Dsig.Emit Dsig.Piop.Twist
set_option autoImplicit false
set_option exponentiation.threshold 2048
open scoped Classical

private theorem fiber_cap {l : Log} {x : S} (hx : ¬ Seen l false x) :
    ∃ k, (worlds l).length = (unused l false).length * k ∧
      ∀ y, (worlds ((x,y) :: l)).length ≤ k := by
  obtain ⟨k, hk, hf⟩ := fresh_uniform l false x hx
  refine ⟨k, hk, ?_⟩
  intro y
  let atY := fun a : S => decide (a = y)
  have h : (unused l false).countP atY ≤ 1 := by
    rw [List.countP_eq_length_filter]
    have nd : ((unused l false).filter atY).Nodup := (allStates_nodup.filter _).filter _
    apply nd.length_le_of_subset (l₂ := [y])
    intro a ha
    exact List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp ha).2)
  have e := hf atY
  rw [List.countP_eq_length_filter, ← worlds_step] at e
  exact Nat.le_trans (Nat.le_of_eq e)
    (Nat.le_trans (Nat.mul_le_mul_right k h) (Nat.le_of_eq (Nat.one_mul k)))

private theorem sum_fibers {α β : Type} (ys : List α) (fiber : α → List β)
    (f : β → Bool) (d k : Nat) (g : α → Nat)
    (h : ∀ y, (fiber y).countP f * d ≤ g y * k) :
    (ys.flatMap fiber).countP f * d ≤ (ys.map g).sum * k := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons, List.countP_append, Nat.add_mul, List.map_cons, List.sum_cons,
      Nat.add_mul]
    exact Nat.add_le_add (h y) ih

/-- Average a reply-dependent bound over all states, paying one unit per
previous edge for sampling without replacement. No division by the mass
of an incomplete log occurs. -/
theorem average_next (l : Log) (x : S) (hx : ¬ Seen l false x)
    (f : World → Bool) (d : Nat) (g : S → Nat)
    (h : ∀ y, (worlds ((x,y) :: l)).countP f * d ≤ g y * (worlds ((x,y) :: l)).length) :
    (worlds l).countP f * d * allStates.length ≤
      ((allStates.map g).sum + l.length * d) * (worlds l).length := by
  obtain ⟨k, hk, hcap⟩ := fiber_cap hx
  have hs : (worlds l).countP f * d ≤ (allStates.map g).sum * k := by
    have p := append_fibers l false x allStates allStates_nodup (fun _ _ => allStates_mem _)
    rw [List.countP_eq_length_filter, ← (p.filter f).length_eq, ← List.countP_eq_length_filter]
    exact sum_fibers allStates _ f d k g fun y =>
      Nat.le_trans (h y) (Nat.mul_le_mul_left _ (hcap y))
  apply Nat.le_trans (Nat.mul_le_mul_left _ (unused_length l false))
  rw [Nat.mul_add, Nat.add_mul]
  apply Nat.add_le_add
  · have rearrange (g k u w : Nat) (e : w = u*k) : g*k*u = g*w := by rw [e]; ac_rfl
    exact Nat.le_trans (Nat.mul_le_mul_right _ hs) (Nat.le_of_eq (rearrange _ _ _ _ hk))
  · have rearrange (w d m : Nat) : w*d*m = m*d*w := by ac_rfl
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ List.countP_le_length))
      (Nat.le_of_eq (rearrange _ _ _))

/-- Starting at `x`, take the first output and apply `pad` before each
further call. -/
def stream (pad p : S → S) : Nat → S → List S
  | 0, _ => []
  | n+1, x => p x :: stream pad p n (pad (p x))

theorem stream_length (pad p : S → S) (n : Nat) (x : S) :
    (stream pad p n x).length = n := by
  induction n generalizing x <;> simp [stream, *]

private theorem blocked_count (states : List S) (ndup : states.Nodup) (pad : S → S) (inj : Function.Injective pad) (xs : List S) :
    states.countP (fun y => decide (pad y ∈ xs)) ≤ xs.length := by
  rw [List.countP_eq_length_filter, ← List.length_map (f := pad)]
  have nd : ((states.filter fun y => decide (pad y ∈ xs)).map pad).Nodup :=
    (ndup.filter _).map pad (fun _ _ ne h => ne (inj h))
  apply nd.length_le_of_subset
  intro v hv
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
  exact of_decide_eq_true (List.mem_filter.mp hy).2

private theorem sum_step {α : Type} (l : List α) (g : α → Nat) (bad : α → Bool)
    (N c d : Nat) :
    (l.map fun y => g y * N + c + if bad y then d else 0).sum =
      (l.map g).sum * N + l.length * c + l.countP bad * d := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.length_cons,
      Nat.succ_mul, List.countP_cons, Nat.add_mul, Nat.add_mul]
    cases bad a <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.one_mul] <;> omega

private theorem stream_arith (n T N a : Nat) :
    a * N + N * (2*n*T*N^n) + T * (N^n * N) + T * (N^n * N) =
      a * N + 2*(n+1)*T*N^(n+1) := by
  rw [Nat.pow_succ, Nat.mul_succ 2 n, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2 T,
    Nat.two_mul (T * _)]
  ac_rfl

-- Abstract over the state list and the conditional worlds during induction.
-- Kernel conversion then never has to expose an element of the enumeration.
private theorem stream_aux (states : List S) (nd : states.Nodup) (ws : Log → List World)
    (condition : ∀ l x y σ, σ ∈ ws ((x,y)::l) → ofOrdering σ x = y)
    (average : ∀ (l : Log) (x : S), ¬ Seen l false x →
      ∀ (f : World → Bool) (d : Nat) (g : S → Nat),
        (∀ y, (ws ((x,y) :: l)).countP f * d ≤ g y * (ws ((x,y) :: l)).length) →
        (ws l).countP f * d * states.length ≤
          ((states.map g).sum + l.length * d) * (ws l).length)
    (pad : S → S) (inj : Function.Injective pad) (T n : Nat)
    (l : Log) (x : S) (hx : ¬ Seen l false x) (hl : l.length + n ≤ T) (f : List S → Bool) :
    (ws l).countP (fun σ => f (stream pad (ofOrdering σ) n x)) * states.length^n * states.length ≤
      ((tuples states n).countP f * states.length + 2*n*T*states.length^n) * (ws l).length := by
  let N := states.length
  induction n generalizing l x f with
  | zero =>
    have one (ws : List World) (N : Nat) (b : Bool) :
        ws.countP (fun _ => b) * N ≤ (if b then 1 else 0) * N * ws.length := by
      cases b <;> simp [Nat.mul_comm]
    simp only [stream, tuples, List.countP_singleton, Nat.pow_zero, Nat.mul_one,
      Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    exact one _ _ _
  | succ n ih =>
    let old := x :: l.map (key false)
    let bad := fun y => decide (pad y ∈ old)
    let I := fun y => (tuples states n).countP (fun ys => f (y :: ys))
    let d := N^n * N
    let g := fun y => I y * N + 2*n*T*N^n + if bad y then d else 0
    let event := fun σ => f (stream pad (ofOrdering σ) (n+1) x)
    have bound (y : S) :
        (ws ((x,y) :: l)).countP event * d ≤ g y * (ws ((x,y) :: l)).length := by
      by_cases stale : pad y ∈ old
      · have big : d ≤ g y := by simp [g, bad, stale]
        rw [Nat.mul_comm _ d]
        exact Nat.mul_le_mul big List.countP_le_length
      · have fresh : ¬ Seen ((x,y)::l) false (pad y) := stale
        have eq : (ws ((x,y)::l)).countP event = (ws ((x,y)::l)).countP
            (fun σ => f (y :: stream pad (ofOrdering σ) n (pad y))) := by
          apply List.countP_congr
          intro σ hs
          have hy : ofOrdering σ x = y := condition l x y σ hs
          simp only [event, stream, hy]
        rw [eq]
        have tail := ih ((x,y)::l) _ fresh (by rw [List.length_cons]; omega) (fun ys => f (y::ys))
        simp only [g, bad, stale, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        unfold d
        rw [← Nat.mul_assoc]
        exact tail
    have coin : (states.map I).sum = (tuples states (n+1)).countP f := by
      rw [tuples, List.countP_flatMap]
      simp only [I, List.countP_map, Function.comp_def]
    have nbad : states.countP bad ≤ T := by
      exact Nat.le_trans (blocked_count states nd pad inj old)
        (by simp only [old, List.length_cons, List.length_map]; omega)
    have av := average l x hx event d g bound
    rw [Nat.pow_succ states.length n]
    apply Nat.le_trans av
    apply Nat.mul_le_mul_right
    unfold g
    rw [sum_step states I bad, coin]
    apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ nbad) _)
      (Nat.mul_le_mul_right _ (show l.length ≤ T by omega)))
    have arith := stream_arith n T N ((tuples states (n+1)).countP f)
    rw [Nat.pow_succ N n] at arith
    exact Nat.le_of_eq arith

/-- The eager permutation experiment, restricted by an arbitrary log,
versus `n` independent states. For `N = 2^1600` and at most `T` exposed
edges, the additive error is at most `2 n T / N`. -/
theorem stream_count (pad : S → S) (inj : Function.Injective pad) (T n : Nat)
    (l : Log) (x : S) (hx : ¬ Seen l false x) (hl : l.length + n ≤ T) (f : List S → Bool) :
    let N := allStates.length
    (worlds l).countP (fun σ => f (stream pad (ofOrdering σ) n x)) * N^n * N ≤
      ((tuples allStates n).countP f * N + 2*n*T*N^n) * (worlds l).length := by
  exact stream_aux allStates allStates_nodup worlds
    (fun _ x y _ h => (mem_worlds.mp h).2 (x,y) List.mem_cons_self)
    average_next pad inj T n l x hx hl f

/-- The actual padding of an empty duplex call. -/
def padEmpty (s : S) : S := xorByteKs (xorByteKs s 0 Duplex.domain) (keccakRate - 1) 0x80

theorem padEmpty_inj : Function.Injective padEmpty := by
  have inv (s : S) : padEmpty (padEmpty s) = s := by
    simp [padEmpty, keccakRate, xorByteKs, xorLaneKs, UInt64.xor_assoc]
  intro a b h
  rw [← inv a, h, inv]

/-- The second call is a genuine additional exposure. For example at the
identity ordering it receives the padded first reply. -/
theorem two_calls (x : S) :
    stream padEmpty (ofOrdering allStates) 2 x = [x, padEmpty x] := by
  simp only [stream, (identity_world _).2.1]

#assert_std_axioms average_next stream_count padEmpty_inj two_calls
end Dsig.Spine.FiatShamir.Lazy
