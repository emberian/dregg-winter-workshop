-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Decider.Reduced

/-!
# Query coverage and receipt continuity

Splitting a query range at a crank boundary preserves both the verdict
and the final digest. Equal header digests fix the frame and each batch
digest. Once the batches are checked this also fixes every query byte,
unless two of the hashes computed on these inputs collide.
-/

namespace SolanaLift.Decider

open Dsig (CollisionIn)
open Dsig.BinField

set_option autoImplicit false

private def follow (a : Bool × List UInt8) (f : List UInt8 → Bool × List UInt8) :
    Bool × List UInt8 := (a.1 && (f a.2).1, (f a.2).2)

private theorem split_range (p : List UInt8) (x y : List K192) (u v : K192)
    (m n q : Nat) (seed : List UInt8) :
    verifyQueryRange p x y u v (m+n) q seed =
    follow (verifyQueryRange p x y u v m q seed)
      (verifyQueryRange p x y u v n (q+m)) := by
  induction m generalizing q seed with
  | zero => simp only [Nat.zero_add, Nat.add_zero, verifyQueryRange, follow, Bool.true_and]
  | succ m ih =>
    simp only [Nat.succ_add, verifyQueryRange]
    rw [ih]
    have shift : q + 1 + m = q + (m+1) := by omega
    simp only [follow, shift, Bool.and_assoc]

/-- A crank checks the next 33 queries starting at the previous digest. -/
def crankRanges (p : List UInt8) (r : Replay) :
    Nat → Nat → List UInt8 → Bool × List UInt8
  | 0, _, seed => (true,seed)
  | n+1, q, seed =>
    follow (verifyQueryRange p r.tailPoint (r.matrixPoint ++ r.rs) r.witness
      (r.matrices.select r.rs) crankQueries q seed) (crankRanges p r n (q+crankQueries))

theorem crankRanges_exact (p : List UInt8) (r : Replay) (n q : Nat) (seed : List UInt8) :
    crankRanges p r n q seed =
    verifyQueryRange p r.tailPoint (r.matrixPoint ++ r.rs) r.witness
      (r.matrices.select r.rs) (n * crankQueries) q seed := by
  induction n generalizing q seed with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [crankRanges, Nat.succ_mul, Nat.add_comm (n*crankQueries) crankQueries, split_range]
    exact congrArg (follow _) (funext (ih (q+crankQueries)))

theorem four_cranks_cover_all_queries (p : List UInt8) (r : Replay) :
    (crankRanges p r 4 0 r.querySeed).1 = r.queries p := by
  rw [crankRanges_exact]
  rfl

def batchSlice (p : List UInt8) (b : Nat) : List UInt8 :=
  (p.drop (headerPrefixBytes + b * crankBatchBytes)).take crankBatchBytes

private theorem batch_hash (p : List UInt8) (valid : verifyBatchCommitments p = true)
    (b : Nat) (hb : b < numCranks) :
    Dsig.Sha256.sha256 (batchSlice p b) =
      ((p.take headerPrefixBytes).drop (offBatchHashes + 32*b)).take 32 := by
  have h := List.all_eq_true.mp valid b (List.mem_range.mpr hb)
  have le : 32 ≤ headerPrefixBytes - (offBatchHashes + 32*b) := by
    change b < 4 at hb
    change 32 ≤ 1432 - (1304 + 32*b)
    omega
  rw [List.drop_take, List.take_take, Nat.min_eq_left le]
  exact beq_iff_eq.mp h

private theorem eq_or_collision (a b : List UInt8)
    (h : Dsig.Sha256.sha256 a = Dsig.Sha256.sha256 b) :
    a = b ∨ CollisionIn Dsig.Sha256.sha256 [a,b] := by
  by_cases e : a = b
  · exact .inl e
  · exact .inr ⟨a, by simp, b, by simp, e, h⟩

/-- Explicit locations of the only two digests used here. -/
theorem header_binds_crank (p p' : List UInt8)
    (pin : payloadHeaderSha256 p = payloadHeaderSha256 p')
    (a : verifyBatchCommitments p = true) (a' : verifyBatchCommitments p' = true)
    (b : Nat) (hb : b < numCranks) :
    (p.take frameBytes = p'.take frameBytes ∧ batchSlice p b = batchSlice p' b) ∨
    CollisionIn Dsig.Sha256.sha256 [p.take headerPrefixBytes, p'.take headerPrefixBytes] ∨
    CollisionIn Dsig.Sha256.sha256 [batchSlice p b, batchSlice p' b] := by
  rcases eq_or_collision _ _ pin with head | coll
  · have f := congrArg (List.take frameBytes) head
    have le : frameBytes ≤ headerPrefixBytes := by decide
    simp only [List.take_take, Nat.min_eq_left le] at f
    have same := batch_hash p a b hb
    rw [head, ← batch_hash p' a' b hb] at same
    rcases eq_or_collision _ _ same with h | h
    · exact .inl ⟨f,h⟩
    · exact .inr (.inr h)
  · exact .inr (.inl coll)

/-- The canonical receipt of a complete sequence of checks. This version
starts with the individual predicates and the four consecutive ranges. -/
theorem four_cranks_build_valid_account {p proof opener : List UInt8}
    (length : p.length = payloadBytes)
    (descriptor : canonicalDescriptor p = true)
    (algebra : (replay p).algebra (p.take frameBytes) = true)
    (batches : verifyBatchCommitments p = true)
    (checked : (crankRanges p (replay p) 4 0 (replay p).querySeed).1 = true)
    (hp : proof.length = 32) (ho : opener.length = 32) :
    ValidDecidedStateAccount (buildDecidedStateAccount proof opener p) proof opener p := by
  apply buildDecidedStateAccount_valid _ hp ho
  rw [four_cranks_cover_all_queries] at checked
  simp only [deciderAcceptsPayload, length, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, descriptor, algebra, batches, checked, Bool.true_and]

/-- The frame stored in a checked receipt stays fixed when a subsequently
read proof still matches its pinned header. No condition on the witness
or the algebraic events is needed for this byte equality. -/
theorem pinned_receipt_frame {state proof opener p : List UInt8}
    (valid : ValidDecidedStateAccount state proof opener p) (current : List UInt8)
    (pin : (state.drop 72).take 32 = payloadHeaderSha256 current) :
    (state.drop 136).take frameBytes = current.take frameBytes ∨
    CollisionIn Dsig.Sha256.sha256 [p.take headerPrefixBytes, current.take headerPrefixBytes] := by
  rcases eq_or_collision _ _ (valid.digestEq.symm.trans pin) with e | e
  · have h := congrArg (List.take frameBytes) e
    have le : frameBytes ≤ headerPrefixBytes := by decide
    simp only [List.take_take, Nat.min_eq_left le] at h
    exact .inl (valid.frameEq.trans h)
  · exact .inr e

open Dsig.Piop CommRingOps
open Dsig.Piop.MosaicGbf2Acc

/-- The eight coefficients are public evaluations of the two authenticated
boundary tables and the two selector challenges and answers. -/
structure ReducedOpening where
  e0 : K192
  e1 : K192
  re : K192
  ce : K192
  s0 : K192
  s1 : K192
  rs : K192
  cs : K192

def ReducedOpening.assignment (v : ReducedOpening) (f : List UInt8) : List K192 :=
  v.e0 :: v.e1 :: v.re :: v.ce :: v.s0 :: v.s1 :: v.rs :: v.cs ::
    frameHalf f 0 :: frameHalf f 16 :: List.replicate 22 zero

/-- The fixed span receiver can reconstruct the entire assignment. Here
it checks both reduced equations and compares the derived witness root
with the one in the payload. This gives an explicit satisfying opening
on the exact receipt frame. No extraction or random sampling premise is
needed for this particular registered relation. -/
theorem registered_span_satisfying_opening {p proof opener frame : List UInt8}
    (v : ReducedOpening)
    (length : p.length = payloadBytes) (expected : p.take frameBytes = frame)
    (descriptor : canonicalDescriptor p = true)
    (pin : payloadDeciderKeyId p = reducedCircuit.deciderKeyId)
    (algebra : (replay p).algebra frame = true)
    (batches : verifyBatchCommitments p = true)
    (checked : (crankRanges p (replay p) 4 0 (replay p).querySeed).1 = true)
    (hp : proof.length = 32) (ho : opener.length = 32)
    (eval : mleEvalPoly [v.e0, v.e1] [v.re] = v.ce)
    (matrix : mleEvalPoly [v.s0, v.s1] [v.rs] = v.cs)
    (commitment : (p.drop offWitRoot0).take 32 = assignmentRoot (v.assignment frame)) :
    let state := buildDecidedStateAccount proof opener p
    ValidDecidedStateAccount state proof opener p ∧
    (state.drop 136).take frameBytes = frame ∧
    (state.drop 8).take 32 = reducedCircuit.deciderKeyId ∧
    (KeyCollision reducedCircuit p ∨
      ((p.drop offGbfRoot).take 32 = reducedCircuit.gbfRoot ∧
       ∃ w, (p.drop offWitRoot0).take 32 = assignmentRoot w ∧
         circuitSatisfied reducedCircuit ((state.drop 136).take frameBytes) w)) := by
  intro state
  have hf : frame.length = frameBytes := by
    rw [← expected, List.length_take, length]
    decide
  rw [← expected] at algebra
  have valid := four_cranks_build_valid_account length descriptor algebra batches checked hp ho
  have key := valid.keyIdEq.trans pin
  have f := valid.frameEq.trans expected
  refine ⟨valid, f, key, ?_⟩
  have hw : (v.assignment frame).length = 32 := by
    simp [ReducedOpening.assignment]
  obtain ⟨_, _, _, _, _, _, result⟩ :=
    decider_sound_binds_frame_and_mosvk valid reducedCircuit key (v.assignment frame) hw commitment
  rcases result with collision | ⟨structureRoot, witnessRoot, _⟩
  · exact .inl collision
  · refine .inr ⟨structureRoot, v.assignment frame, witnessRoot, ?_⟩
    rw [show (state.drop 136).take frameBytes = frame from f]
    exact (reduced_assignment_iff frame hf v.e0 v.e1 v.re v.ce v.s0 v.s1 v.rs v.cs
      (frameHalf frame 0) (frameHalf frame 16)).mpr
      ⟨⟨eval, matrix⟩, rfl, rfl⟩

#assert_std_axioms
  registered_span_satisfying_opening
  four_cranks_build_valid_account
  pinned_receipt_frame
  crankRanges_exact
  four_cranks_cover_all_queries
  header_binds_crank

end SolanaLift.Decider
