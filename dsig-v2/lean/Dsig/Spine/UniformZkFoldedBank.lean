-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.UniformZkByteCount
import Dsig.Spine.BinPcsVerifyEval

/-! # The folded ZKU1 bank at the receiver

The claim on the code-order words evaluates the random combination of
the sparse queries in the replay. One successful combination gives one
polynomial equation. If a sparse query fails, the replay challenge is
in a set of at most (query count - 1) distinct field elements for that
fixed table and query array. This does not assign a distribution to a
Fiat–Shamir challenge or assert consistency of the PCS opening. -/

namespace Dsig.Spine.UniformZkFoldedBank
open Dsig.BinField Dsig.Piop CommRingOps LawfulCommRing Dsig.Emit
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Emit.Duplex (Permutation)
open Dsig.Spine.BinPcsVerify Dsig.Spine.UniformZkByteCodec
open Dsig.Spine.UniformZkByteVerify Dsig.Spine.UniformZkByteCount
open Dsig.Spine.FiatShamir
open Dsig.Compiler.SlabCircuit
open Dsig.ConcreteSecurity.BinPcsPlan (Destination)
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Read one slot of the bank on a candidate code-order table. The five
words can straddle a break between two ranges of the reserved layout. -/
def bankAt (u : UniformPlanConfig) (rp : ReservedPlacement) (table : Nat → GF2_64)
    (s : Nat) : E :=
  let x : Nat → E := fun j => ofLimb0 (table (u.codeIndex (bankWordIndex rp j)))
  let y := BinExt320.Y
  add (x (5*s)) (mul y (add (x (5*s+1)) (mul y (add (x (5*s+2))
    (mul y (add (x (5*s+3)) (mul y (x (5*s+4)))))))))

private def dot (b : Nat → E) (a : Array E) : Nat → E
  | 0 => zero
  | n+1 => add (dot b a n) (mul (a.getD n zero) (b n))

private theorem dot_init (b : Nat → E) (n : Nat) :
    dot b (Array.replicate n zero) n = zero := by
  suffices h : ∀ k, k ≤ n → dot b (Array.replicate n zero) k = zero from h n (by omega)
  intro k
  induction k with
  | zero => intro; rfl
  | succ k ih =>
    intro hk
    have h : k < n := hk
    simp [dot, ih (by omega), h, zero_mul, add_zero]

private theorem dot_update (b : Nat → E) (a : Array E) (i : Nat) (hi : i < a.size)
    (c : E) (n : Nat) :
    dot b (a.set! i (add (a.getD i zero) c)) n =
      add (dot b a n) (if i < n then mul c (b i) else zero) := by
  induction n with
  | zero => simp [dot, add_zero]
  | succ n ih =>
    simp only [dot]
    rw [ih]
    by_cases h : i = n
    · subst n
      simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds_self_of_lt hi, Option.getD_some,
        Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, add_zero, right_distrib, add_assoc]
    · have he : i < n + 1 ↔ i < n := by omega
      simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds_ne h, he, add_assoc]
      rw [add_comm (if i < n then _ else _)]

private def termStep (n : Nat) (p : E) (co : Option (Array E)) (term : Nat × E) :=
  let (s, c) := term
  match co with
  | none => none
  | some arr =>
    if s < n then some (arr.set! s (add (arr.getD s zero) (mul p c)))
    else none

private theorem term_sound (b : Nat → E) (n : Nat) (p : E) (xs : List (Nat × E))
    (a out : Array E) (sz : a.size = n)
    (h : xs.foldl (termStep n p) (some a) = some out) :
    out.size = n ∧ dot b out n = add (dot b a n) (mul p (bankDot b xs)) := by
  have dead (ys : List (Nat × E)) : ys.foldl (termStep n p) none = none := by
    induction ys with
    | nil => rfl
    | cons t ts ih => exact ih
  induction xs generalizing a with
  | nil =>
    cases h
    exact ⟨sz, by rw [bankDot, mul_zero, add_zero]⟩
  | cons t ts ih =>
    obtain ⟨i,c⟩ := t
    simp only [List.foldl_cons, termStep] at h
    split at h
    · rename_i lt
      obtain ⟨len, eq⟩ := ih _ (by simp [sz]) h
      refine ⟨len, ?_⟩
      rw [eq, dot_update b a i (by omega), ite_eq_left lt, bankDot, left_distrib, mul_assoc, add_assoc]
    · rw [dead] at h
      contradiction

private abbrev Acc := Array E × E × E

private def queryStep (n : Nat) (lam : E) (st : Option Acc) (q : SparseQuery) :=
  match st with
  | none => none
  | some (coeffs, val, pow) =>
    match q.terms.foldl (termStep n pow) (some coeffs) with
    | none => none
    | some arr => some (arr, add val (mul pow q.value), mul pow lam)

private theorem queries_sound (b : Nat → E) (n : Nat) (lam : E) (xs : List SparseQuery)
    (a : Array E) (v p : E) (out : Acc) (sz : a.size = n)
    (h : xs.foldl (queryStep n lam) (some (a,v,p)) = some out) :
    dot b out.1 n = add (dot b a n)
      (mul p (rlc lam (xs.map fun q => bankDot b q.terms))) ∧
    out.2.1 = add v (mul p (rlc lam (xs.map SparseQuery.value))) := by
  have dead (ys : List SparseQuery) : ys.foldl (queryStep n lam) none = none := by
    induction ys with
    | nil => rfl
    | cons _ _ ih => exact ih
  induction xs generalizing a v p with
  | nil =>
    cases h
    simp only [List.map_nil, rlc, UniPoly.evalCoeffs, mul_zero, add_zero, and_self]
  | cons q qs ih =>
    rw [List.foldl_cons, queryStep] at h
    cases he : q.terms.foldl (termStep n p) (some a) with
    | none => rw [he] at h; exact absurd ((dead qs).symm.trans h) (by simp)
    | some a' =>
      rw [he] at h
      obtain ⟨len, eq⟩ := term_sound b n p q.terms a a' sz he
      obtain ⟨ha, hv⟩ := ih a' (add v (mul p q.value)) (mul p lam) len h
      rw [ha, hv, eq]
      simp only [List.map_cons, rlc, UniPoly.evalCoeffs, left_distrib, mul_assoc, add_assoc, and_self]

private def emit (rp : ReservedPlacement) (a : Array E) (acc : List (Nat × E)) (s : Nat) :=
  let c := a.getD s zero
  if c == zero then acc else
    let w1 := mulY c
    let w2 := mulY w1
    let w3 := mulY w2
    let w4 := mulY w3
    (bankWordIndex rp (5*s+4), w4) :: (bankWordIndex rp (5*s+3), w3) ::
    (bankWordIndex rp (5*s+2), w2) :: (bankWordIndex rp (5*s+1), w1) ::
    (bankWordIndex rp (5*s), c) :: acc

private def mapped (u : UniformPlanConfig) (xs : List (Nat × E)) :=
  xs.map fun (i,c) => (u.codeIndex i, c)

private theorem emitted (u : UniformPlanConfig) (rp : ReservedPlacement) (table : Nat → GF2_64)
    (a : Array E) (n : Nat) :
    wordTrue table (mapped u ((List.range n).foldl (emit rp a) []).reverse) =
      dot (bankAt u rp table) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, emit, dot]
    dsimp only
    split
    · rename_i hz
      rw [ih, beq_iff_eq.mp hz, zero_mul, add_zero]
    · simp only [wordTrue, mapped, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
      rw [ih]
      simp only [bankAt, BinPcsVerifyEval.mulY_eq]
      field_alg

/-- Recover the equation tested at the actual draw of the folded word.
The premise about the table is exactly the word component of the opening. -/
theorem sparse_of_folded [Permutation] (r : StatementReplay) (u : UniformPlanConfig)
    (rp : ReservedPlacement) (wc : WordClaim) (t : Transcript) (table : Nat → GF2_64)
    (folded : Folded r u rp (some wc) t)
    (word : wc.value = wordTrue table wc.terms) :
    sparseTest (bankAt u rp table) r.queries r.beforeFold.challengeExt.1 = true := by
  obtain ⟨raw, run, map⟩ := folded
  let lam := r.beforeFold.challengeExt.1
  let n := r.numMasks
  let b := bankAt u rp table
  let init : Acc := (Array.replicate n zero, zero, one)
  let result := r.queries.foldl (queryStep n lam) (some init)
  unfold foldBankQueries at run
  split at run
  · cases run; cases map
  change (match result with
    | none => none
    | some (a,v,_) =>
      let terms := ((List.range n).foldl (emit rp a) []).reverse
      if terms.isEmpty then
        if v == zero then some (none, r.beforeFold.challengeExt.2) else none
      else some (some (WordClaim.mk terms v), r.beforeFold.challengeExt.2)) = some (raw,t) at run
  cases he : result with
  | none => rw [he] at run; contradiction
  | some out =>
    obtain ⟨a,v,p⟩ := out
    rw [he] at run
    dsimp only at run
    split at run
    · split at run
      · cases run; cases map
      · contradiction
    · cases run
      cases map
      unfold result at he
      rw [← Array.foldl_toList] at he
      obtain ⟨hd,hv⟩ := queries_sound b n lam r.queries.toList _ _ _ _ (Array.size_replicate (n := n) (v := (zero : E))) he
      simp only [dot_init, zero_add, one_mul] at hd hv
      have hw : v = dot b a n := word.trans (emitted u rp table a n)
      exact decide_eq_true (hd.symm.trans (hw.symm.trans hv))

/-- The receiver gets every individual equation or an explicitly bounded
set of successful challenges containing the draw of this execution. -/
theorem receiver [Permutation] {c : SlabCircuit} {pubIo : Array UInt64} {dest : Destination}
    {bytes : ByteArray} {v : Zku1Verified} {wc : WordClaim}
    (h : verifyUniformSlabZkWith c pubIo ByteArray.empty none dest bytes = .ok v)
    (live : v.codeWordClaim = some wc)
    (table : Nat → GF2_64) (word : wc.value = wordTrue table wc.terms) :
    let b := bankAt v.plan v.reserved table
    let qs := v.replay.queries
    BankHolds b qs ∨
      (¬ BankHolds b qs) ∧
      v.replay.beforeFold.challengeExt.1 ∈ BinExt320.elems.filter (sparseTest b qs) ∧
      (BinExt320.elems.filter (sparseTest b qs)).length ≤ qs.size - 1 := by
  intro b qs
  by_cases ok : BankHolds b qs
  · exact .inl ok
  have hf := (verifyUniformSlabZkWith_folded h).1
  rw [live] at hf
  exact .inr ⟨ok, List.mem_filter.mpr ⟨BinExt320.mem_elems _, sparse_of_folded _ _ _ _ _ _ hf word⟩,
    Nat.le_of_not_gt fun many => ok (bankHolds_of_count _ BinExt320.nodup_elems many)⟩

/-- The actual byte-count comparison on a world with a folded bank.
The family still has to agree with this execution. Its bank is now read
from the candidate table. The alternative counts field elements for
these fixed queries, not permutations. -/
theorem compare_run_or_roots {worlds : List UniformZkByteCount.World} {c : SlabCircuit} {pubIo : Array UInt64}
    {dest : Destination} {A : Strategy ByteArray} {σ : UniformZkByteCount.World} {v : Zku1Verified}
    {F : StatementFamily} {wc : WordClaim} (hs : σ ∈ worlds)
    (h : runAt c pubIo dest A σ = .ok v) (live : v.codeWordClaim = some wc)
    (table : Nat → GF2_64) (word : wc.value = wordTrue table wc.terms)
    (hf : F.Follows v (bankAt v.plan v.reserved table)) :
    let b := bankAt v.plan v.reserved table
    let qs := v.replay.queries
    letI := Permutation.of (ofOrdering σ)
    compareAt F b v.plan.toUniformPlanSpec (reads worlds c pubIo dest A) (joint v) = true ∨
      (¬ BankHolds b qs) ∧
      v.replay.beforeFold.challengeExt.1 ∈ BinExt320.elems.filter (sparseTest b qs) ∧
      (BinExt320.elems.filter (sparseTest b qs)).length ≤ qs.size - 1 := by
  letI := Permutation.of (ofOrdering σ)
  have run : verifyUniformSlabZkWith c pubIo ByteArray.empty none dest
      (A.run (ofOrdering σ) (ofOrderingInv σ)).1 = .ok v := h
  exact (receiver run live table word).imp_left fun hb => compare_run hs h hb hf

/-- For one query the exceptional set is empty. -/
theorem one_query [Permutation] {r : StatementReplay} {u : UniformPlanConfig}
    {rp : ReservedPlacement} {wc : WordClaim} {t : Transcript} {table : Nat → GF2_64}
    (folded : Folded r u rp (some wc) t) (word : wc.value = wordTrue table wc.terms)
    (oneQuery : r.queries.size = 1) : BankHolds (bankAt u rp table) r.queries := by
  have ok := sparse_of_folded _ _ _ _ _ _ folded word
  apply bankHolds_of_count [r.beforeFold.challengeExt.1] (by simp)
  simp [oneQuery, ok]

/-- The emitted five-limb claim is live on a single unit coefficient.
This evaluates the very same expansion and transpose as the wire fold. -/
theorem live_slot (u : UniformPlanConfig) (rp : ReservedPlacement) (table : Nat → GF2_64) :
    let a := #[(one : E)]
    let terms := mapped u (emit rp a [] 0).reverse
    terms.length = 5 ∧ wordTrue table terms = bankAt u rp table 0 := by
  intro a terms
  constructor
  · have nz : (one : E) ≠ zero := Ne.symm LawfulIntegralDomain.zero_ne_one
    simp [terms, mapped, emit, a, nz]
  · have h := emitted u rp table a 1
    change wordTrue table terms = add zero (mul (one : E) (bankAt u rp table 0)) at h
    rwa [one_mul, zero_add] at h

#assert_std_axioms sparse_of_folded receiver compare_run_or_roots one_query live_slot
end Dsig.Spine.UniformZkFoldedBank
