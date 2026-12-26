-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Decider.Sound

/-!
# The two reduced equations in the recursive span's registered matrices

Witness columns 0 to 7 hold the two opened pairs, selectors and targets.
The receiver recomputes them from the authenticated public tables. The
remaining two rows check the half-frame sums in columns 8 and 9.
-/

namespace SolanaLift.Decider

open Dsig.BinField Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Piop.MosaicGbf2Acc

set_option autoImplicit false

/-- Matrix index 4u + g, with u even for the witness and odd for the frame. -/
def reducedCircuit : DeciderCircuit where
  mA := (List.range 256).map fun i => if i ∈ [0,8,33,41] then one else zero
  mB := (List.range 256).map fun i => if i ∈ [16,49] then one else zero
  mC := (List.range 256).map fun i =>
    if i ∈ [0,24,33,57,66,75] ∨ (i % 8 = 6 ∧ i < 128) ∨ (i % 8 = 7 ∧ 128 ≤ i)
    then one else zero
  mD := List.replicate 256 zero
  lenA := by simp
  lenB := by simp
  lenC := by simp
  lenD := by rw [List.length_replicate]

private def activeCols (m : List K192) (g : Nat) : List Nat :=
  (List.range 64).filter fun u => decide (m.getD (g + 4*u) zero ≠ zero)

private theorem eval_active (m z : List K192) (g : Nat) :
    evalGateLin m z g = (activeCols m g).foldl
      (fun acc u => add acc (mul (m.getD (g + 4*u) zero) (z.getD u zero))) zero := by
  unfold evalGateLin activeCols
  generalize List.range 64 = us
  suffices ∀ a : K192, us.foldl (fun acc u => add acc (mul (m.getD (g + 4*u) zero) (z.getD u zero))) a =
      (us.filter fun u => decide (m.getD (g + 4*u) zero ≠ zero)).foldl
        (fun acc u => add acc (mul (m.getD (g + 4*u) zero) (z.getD u zero))) a from this zero
  induction us with
  | nil => intro a; rfl
  | cons u us ih =>
    intro a
    by_cases h : m.getD (g + 4*u) zero = zero
    · simp only [List.filter_cons, List.foldl_cons, h, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
      exact ih a
    · simp only [List.filter_cons, List.foldl_cons, decide_eq_true h, ↓reduceIte]
      exact ih _

private theorem reduced_iff (a b r y : K192) :
    add (mul (add a b) r) (add a y) = zero ↔ mleEvalPoly [a,b] [r] = y := by
  change add (mul (add a b) r) (add a y) = zero ↔ add a (mul r (sub b a)) = y
  rw [k192_sub_eq_add, add_comm b a, mul_comm (add a b) r, ← add_assoc,
      add_comm (mul r (add a b)) a, ← k192_sub_eq_add _ y]
  exact ⟨eq_of_sub_eq_zero, fun h => by rw [h, sub_self]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem reduced_gate_pair (z : List K192) :
    (gateDefect reducedCircuit z 0 = zero ∧ gateDefect reducedCircuit z 1 = zero) ↔
    (mleEvalPoly [z.getD 0 zero, z.getD 2 zero] [z.getD 4 zero] = z.getD 6 zero ∧
     mleEvalPoly [z.getD 8 zero, z.getD 10 zero] [z.getD 12 zero] = z.getD 14 zero) := by
  have a0 : activeCols reducedCircuit.mA 0 = [0,2] := by decide +kernel
  have b0 : activeCols reducedCircuit.mB 0 = [4] := by decide +kernel
  have c0 : activeCols reducedCircuit.mC 0 = [0,6] := by decide +kernel
  have d0 : evalGateConst reducedCircuit.mD 0 = zero := by decide +kernel
  have a1 : activeCols reducedCircuit.mA 1 = [8,10] := by decide +kernel
  have b1 : activeCols reducedCircuit.mB 1 = [12] := by decide +kernel
  have c1 : activeCols reducedCircuit.mC 1 = [8,14] := by decide +kernel
  have d1 : evalGateConst reducedCircuit.mD 1 = zero := by decide +kernel
  simp only [gateDefect, eval_active, a0, b0, c0, d0, a1, b1, c1, d1, add_zero,
    List.foldl_cons, List.foldl_nil, zero_add]
  have coefA0 : reducedCircuit.mA.getD (0 + 4*0) zero = one := rfl
  have coefA2 : reducedCircuit.mA.getD (0 + 4*2) zero = one := rfl
  have coefB4 : reducedCircuit.mB.getD (0 + 4*4) zero = one := rfl
  have coefC0 : reducedCircuit.mC.getD (0 + 4*0) zero = one := rfl
  have coefC6 : reducedCircuit.mC.getD (0 + 4*6) zero = one := rfl
  have coefA8 : reducedCircuit.mA.getD (1 + 4*8) zero = one := rfl
  have coefA10 : reducedCircuit.mA.getD (1 + 4*10) zero = one := rfl
  have coefB12 : reducedCircuit.mB.getD (1 + 4*12) zero = one := rfl
  have coefC8 : reducedCircuit.mC.getD (1 + 4*8) zero = one := rfl
  have coefC14 : reducedCircuit.mC.getD (1 + 4*14) zero = one := rfl
  simp only [coefA0, coefA2, coefB4, coefC0, coefC6, coefA8, coefA10, coefB12,
    coefC8, coefC14, one_mul, reduced_iff]

/-- Each of the two independent selectors is forced by a satisfying
assignment of the concrete matrix relation. -/
theorem pendingReducedFold_discharge (f : List UInt8) (a b r y c d s t : K192)
    (rest : List K192)
    (h : circuitSatisfied reducedCircuit f (a::b::r::y::c::d::s::t::rest)) :
    mleEvalPoly [a,b] [r] = y ∧ mleEvalPoly [c,d] [s] = t := by
  unfold circuitSatisfied checkCircuitSatisfied at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact (reduced_gate_pair _).mp ⟨h.2 0 (by decide), h.2 1 (by decide)⟩

/-- On a registered account, the first two rows check exactly the two
pending reduced claims for the supplied opening, unless the key collides,
the final values are not that opening's evaluations (`openingWrong`, which
nothing here excludes), or a challenge hit a coincidence. -/
theorem accepted_pendingReducedFold
    {state proof opener p : List UInt8}
    (valid : ValidDecidedStateAccount state proof opener p)
    (pin : (state.drop 8).take 32 = reducedCircuit.deciderKeyId)
    (a b r y c d s t : K192) (rest : List K192) (hlen : rest.length = 24)
    (opened : (p.drop offWitRoot0).take 32 = assignmentRoot (a::b::r::y::c::d::s::t::rest)) :
    KeyCollision reducedCircuit p ∨
    (replay p).openingWrong reducedCircuit (a::b::r::y::c::d::s::t::rest) ∨
    (replay p).coincidence reducedCircuit ((state.drop 136).take 256)
      (a::b::r::y::c::d::s::t::rest) ∨
    (mleEvalPoly [a,b] [r] = y ∧ mleEvalPoly [c,d] [s] = t) := by
  obtain ⟨_, _, _, _, _, _, conclusion⟩ :=
    decider_sound_binds_frame_and_mosvk valid reducedCircuit pin
      (a::b::r::y::c::d::s::t::rest) (by simp [hlen]) opened
  rcases conclusion with coll | ⟨_, _, sat | wrong | co⟩
  · exact .inl coll
  · exact .inr (.inr (.inr (pendingReducedFold_discharge _ _ _ _ _ _ _ _ _ _ sat)))
  · exact .inr (.inl wrong)
  · exact .inr (.inr (.inl co))

/-- At the unique-decoding agreement threshold on the joint 8+12 bit
query space, count ordered samples with replacement. This accounts for
one joint sample on each iteration, including repeated indices. -/
theorem joint_query_count_120 {good : Nat} (h : good * 32 ≤ (256 * 4096) * 17) :
    good ^ numQueries * 2 ^ 120 < (256 * 4096) ^ numQueries := by
  have le : good ≤ 557056 := by omega
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le numQueries)) (by decide +kernel)

/-- The two 16-word sums used by the host for witness slots 8 and 9. -/
def frameHalf (f : List UInt8) (start : Nat) : K192 :=
  (List.range' start 16).foldl (fun a i => add a ((framePubTable f).getD i zero)) zero

private def columnStep (z : List K192) (a : K192) (u : Nat) : K192 :=
  add a (z.getD u zero)

private theorem eval_ones (z : List K192) (g : Nat) (us : List Nat)
    (cols : activeCols reducedCircuit.mC g = us)
    (ones : us.all (fun i => decide (reducedCircuit.mC.getD (g + 4*i) zero = one)) = true) :
    evalGateLin reducedCircuit.mC z g = us.foldl (columnStep z) zero := by
  rw [eval_active, cols]
  clear cols
  suffices ∀ a : K192, us.foldl
      (fun acc u => add acc (mul (reducedCircuit.mC.getD (g + 4*u) zero) (z.getD u zero))) a =
      us.foldl (columnStep z) a from this zero
  induction us with
  | nil => intro a; rfl
  | cons u us ih =>
    intro a
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ones
    rw [List.foldl_cons, List.foldl_cons, ones.1, one_mul]
    exact ih ones.2 _

private theorem column_seed (z : List K192) (us : List Nat) (a b : K192) :
    us.foldl (columnStep z) (add a b) = add a (us.foldl (columnStep z) b) := by
  induction us generalizing b with
  | nil => rfl
  | cons u us ih =>
    simp only [List.foldl_cons, columnStep, add_assoc]
    exact ih _

private theorem sum_zero_iff (a b : K192) : add a b = zero ↔ a = b := by
  rw [← k192_sub_eq_add]
  exact ⟨eq_of_sub_eq_zero, fun h => by rw [h, sub_self]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem frame_rows (z : List K192) :
    (gateDefect reducedCircuit z 2 = zero ∧ gateDefect reducedCircuit z 3 = zero) ↔
    (z.getD 16 zero = ([1,3,5,7,9,11,13,15] ++ [17,19,21,23,25,27,29,31]).foldl
      (columnStep z) zero ∧
     z.getD 18 zero = [33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63].foldl
      (columnStep z) zero) := by
  have a2 : activeCols reducedCircuit.mA 2 = [] := by decide +kernel
  have a3 : activeCols reducedCircuit.mA 3 = [] := by decide +kernel
  have d2 : evalGateConst reducedCircuit.mD 2 = zero := by decide +kernel
  have d3 : evalGateConst reducedCircuit.mD 3 = zero := by decide +kernel
  have c2 := eval_ones z 2 ([1,3,5,7,9,11,13,15] ++ 16 :: [17,19,21,23,25,27,29,31])
    (by decide +kernel) (by decide +kernel)
  have c3 := eval_ones z 3 (18 :: [33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63])
    (by decide +kernel) (by decide +kernel)
  unfold gateDefect
  rw [c2, c3, d2, d3, eval_active reducedCircuit.mA z 2, eval_active reducedCircuit.mA z 3,
    a2, a3, List.foldl_nil, List.foldl_nil, zero_mul, zero_mul, add_zero, add_zero,
    zero_add, zero_add, List.foldl_append, List.foldl_append]
  apply and_congr
  · rw [List.foldl_cons]
    unfold columnStep
    rw [add_comm _ (z.getD 16 zero)]
    exact (congrArg (· = zero) (column_seed z _ _ _)).to_iff.trans (sum_zero_iff _ _)
  · rw [List.foldl_cons, columnStep, zero_add]
    have h := column_seed z [33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63]
      (z.getD 18 zero) zero
    rw [add_zero] at h
    rw [h, sum_zero_iff]

/- Exact four-row characterization for the assignment assembled by the
receiver. Both selector claims and both halves of the public frame are
checked. This algebraic equivalence uses no probability assumption. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem reduced_assignment_iff (f : List UInt8) (hf : f.length = frameBytes)
    (a b r y c d s t lo hi : K192) :
    circuitSatisfied reducedCircuit f
      (a::b::r::y::c::d::s::t::lo::hi::List.replicate 22 zero) ↔
    (mleEvalPoly [a,b] [r] = y ∧ mleEvalPoly [c,d] [s] = t) ∧
    (lo = frameHalf f 0 ∧ hi = frameHalf f 16) := by
  let z := interleaveTables (a::b::r::y::c::d::s::t::lo::hi::List.replicate 22 zero)
    (framePubTable f)
  have all : circuitSatisfied reducedCircuit f
      (a::b::r::y::c::d::s::t::lo::hi::List.replicate 22 zero) ↔
      (gateDefect reducedCircuit z 0 = zero ∧ gateDefect reducedCircuit z 1 = zero) ∧
      (gateDefect reducedCircuit z 2 = zero ∧ gateDefect reducedCircuit z 3 = zero) := by
    simp only [circuitSatisfied, checkCircuitSatisfied, hf, beq_self_eq_true,
      List.length_cons, List.length_replicate, Bool.true_and, show List.range 4 = [0,1,2,3] from rfl,
      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    rfl
  rw [all, reduced_gate_pair, frame_rows]
  rfl

#assert_std_axioms
  reduced_assignment_iff
  accepted_pendingReducedFold
  joint_query_count_120
  reduced_gate_pair
  pendingReducedFold_discharge

end SolanaLift.Decider
