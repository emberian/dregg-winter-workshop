import Dsig.Logic.WfsNonGround
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# `Dsig.Logic.WfsLoglinearJoin` — Deterministic Loglinear Multi-Way Sorted Join & Guarded-Complement Table Certificates

A 100%-deterministic, comparison-counted sorted-table multi-way join and well-founded
table-certificate checker for safe normal Datalog (`Dsig.Logic.WfsNonGround`), replacing
hash-table buckets with binary search over a canonically sorted fact array `A : Array Fact`.

## Contents
1. **Sorted-Table Binary Search (`lowerBoundCounted`, `bsearchFactCounted`, `bsearchRelPrefixCounted`)**:
   Fuel-bounded deterministic binary search over the lexicographic order `lexOrd` on `Fact`.
   Point lookups take at most `Nat.log2 A.size + 2` comparisons; arbitrary relation + bound-prefix
   range queries `[lo, hi)` take at most `2 * (Nat.log2 A.size + 1)` comparisons.
2. **Arbitrary `k`-Literal Multi-Way Sorted Join (`joinSortedCounted`)**:
   Evaluates safe clauses of any body arity (`k = 0, 1, 2, 3, ...`, including cyclic triangle
   joins `R(x,y), S(y,z), T(z,x)`) by extracting maximal bound argument prefixes and probing
   sorted index ranges `[lo, hi)`, with zero hash tables and zero collision pathology.
3. **Unconditional Linear-Time Counted Single-Rank Checker (`checkSingleCounted`)**:
   Exact single-pass array scan over ground rules for arbitrary atom counts `n : Nat`.
4. **Headline Theorem 1 — Exactness (`checkTableLoglinear_iff`)**:
   `(∃ ranks, checkTableLoglinear P db A status ranks = true)` holds iff `(P, db)` is well-formed,
   `A` is a strictly sorted typed closed positive envelope, `status.size = A.size`, and
   `(A, status)` equals the exact well-founded model `model P db N` over every domain `N`
   covering `(P, db, A)`.
5. **Headline Theorem 2 — Deterministic Loglinear Bound (`checkTableLoglinear_steps_le`)**:
   Explicit worst-case comparison/visit upper bound
   `steps ≤ 2 * (P.clauses.length + db.length + A.size + joinCandidates + activeRules + activeLits) * (Nat.log2 A.size + 3)`
   (plus data-complexity form separating fixed-schema overhead `c₂`).
6. **Headline Theorem 3 — Guarded-Complement / Sparse-Negation Extension (`GuardedTableCert`)**:
   Extends positive-envelope soundness with a stratum cut `g`: rules whose head is omitted from
   `A` remain sound whenever blocked by a certified true guard of rank `< g`, lifting ranks by
   inserting `H_N \ A` at cut `g`. Includes exact soundness/completeness (`guardedTableCert_sound`,
   `guardedTableCert_iff`), a concrete `N`-user `O(N)` vs `Ω(N²)` separation theorem
   (`sparse_complement_separation`), a verified 3-way cyclic triangle join example, and a `#tooth`
   refutation (`unguarded_omission_unsound`) showing why dropping the guard breaks soundness.
-/

namespace Dsig.Logic.WfsLoglinearJoin

open Dsig.Logic.WfsDualRank Dsig.Logic.WfsSingleRank Dsig.Logic.WfsNonGround Dsig.Datalog.Positive Std
set_option autoImplicit false

local instance : Ord Fact := lexOrd

/-! ## 1. Lexicographic Order & Prefix Monotonicity -/

private theorem list_compare_take_ne_gt : ∀ (k : Nat) (xs ys : List Nat),
    compare xs ys ≠ .gt → compare (xs.take k) (ys.take k) ≠ .gt
  | 0, _, _, _ => by simp
  | _ + 1, [], [], _ => by simp
  | _ + 1, [], _ :: _, _ => by simp [compare, Ord.compare, List.compareLex]
  | _ + 1, _ :: _, [], h => by simp [compare, Ord.compare, List.compareLex] at h
  | k + 1, x :: xs, y :: ys, h => by
    simp only [List.take_succ_cons, compare, Ord.compare, List.compareLex] at h ⊢
    cases hxy : compareOfLessAndEq x y with
    | lt => simp
    | gt => simp [hxy] at h
    | eq =>
      simp only [hxy] at h ⊢
      exact list_compare_take_ne_gt k xs ys h

/-- Truncating argument lists to a fixed prefix length `k` is monotone with respect to `lexOrd`. -/
theorem fact_take_ne_gt {f g : Fact} (k : Nat) (h : compare f g ≠ .gt) :
    compare (f.1, f.2.take k) (g.1, g.2.take k) ≠ .gt := by
  change (compare f.1 g.1).then (compare f.2 g.2) ≠ .gt at h
  change (compare f.1 g.1).then (compare (f.2.take k) (g.2.take k)) ≠ .gt
  cases hr : compare f.1 g.1 with
  | lt => simp
  | gt => simp [hr] at h
  | eq =>
    simp only [hr] at h ⊢
    exact list_compare_take_ne_gt k f.2 g.2 h

/-- Strict monotonicity of indexing into an `Ordered` list. -/
theorem ordered_getElem_lt {xs : List Fact} (ho : Ordered xs) {i j : Nat}
    (hij : i < j) (hj : j < xs.length) :
    compare xs[i] xs[j] = .lt := by
  exact List.pairwise_iff_getElem.mp ho i j (by omega) hj hij

theorem ordered_getElem_ne_gt {xs : List Fact} (ho : Ordered xs) {i j : Nat}
    (hij : i ≤ j) (hj : j < xs.length) :
    compare xs[i] xs[j] ≠ .gt := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · simp [compare_self]
  · rw [ordered_getElem_lt ho hlt hj]; decide

/-! ## 2. Deterministic Comparison-Counted Binary Search -/

/-- Elementary binary-log upper bound `n < 2 ^ (Nat.log2 n + 1)` for every `n : Nat`. -/
theorem lt_two_pow_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  by_cases h : n = 0
  · subst h; decide
  · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

/-- Fuel-bounded binary search for the partition point of a downward-closed predicate `p`
on `[lo, hi)`, returning `(partitionIdx, comparisons)`. -/
def lowerBoundLoop (p : Nat → Bool) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, lo, _, steps => (lo, steps)
  | fuel + 1, lo, hi, steps =>
    if lo < hi then
      let mid := lo + (hi - lo) / 2
      if p mid then
        lowerBoundLoop p fuel (mid + 1) hi (steps + 1)
      else
        lowerBoundLoop p fuel lo mid (steps + 1)
    else
      (lo, steps)

/-- Deterministic comparison-counted lower bound on `[0, n)`. -/
def lowerBoundCounted (p : Nat → Bool) (n : Nat) : Nat × Nat :=
  lowerBoundLoop p (Nat.log2 n + 1) 0 n 0

private theorem lowerBoundLoop_steps_le (p : Nat → Bool) :
    ∀ (fuel lo hi steps : Nat), (lowerBoundLoop p fuel lo hi steps).2 ≤ steps + fuel
  | 0, _, _, steps => Nat.le_refl _
  | fuel + 1, lo, hi, steps => by
    unfold lowerBoundLoop
    split
    · dsimp only
      split
      · have := lowerBoundLoop_steps_le p fuel (lo + (hi - lo) / 2 + 1) hi (steps + 1)
        omega
      · have := lowerBoundLoop_steps_le p fuel lo (lo + (hi - lo) / 2) (steps + 1)
        omega
    · omega

private theorem lowerBoundLoop_spec (p : Nat → Bool) (n : Nat)
    (hmono : ∀ i j, i ≤ j → j < n → p j = true → p i = true) :
    ∀ (fuel lo hi steps : Nat),
      lo ≤ hi → hi ≤ n → hi - lo < 2 ^ fuel →
      (∀ i, i < lo → p i = true) →
      (∀ i, hi ≤ i → i < n → p i = false) →
      let res := (lowerBoundLoop p fuel lo hi steps).1
      res ≤ n ∧ (∀ i, i < res → p i = true) ∧ (∀ i, res ≤ i → i < n → p i = false)
  | 0, lo, hi, _, hle, hhin, hspan, hlow, hhigh => by
    have heq : lo = hi := by simp at hspan; omega
    subst heq
    exact ⟨hhin, hlow, hhigh⟩
  | fuel + 1, lo, hi, steps, hle, hhin, hspan, hlow, hhigh => by
    unfold lowerBoundLoop
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte]
      let mid := lo + (hi - lo) / 2
      have hmid_lt : mid < hi := by omega
      have hmid_n : mid < n := by omega
      cases hpm : p mid with
      | true =>
        simp only [↓reduceIte]
        apply lowerBoundLoop_spec p n hmono fuel (mid + 1) hi (steps + 1)
          (by omega) hhin (by rw [Nat.pow_succ] at hspan; omega)
        · intro i hi_lt
          exact hmono i mid (by omega) hmid_n hpm
        · exact hhigh
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply lowerBoundLoop_spec p n hmono fuel lo mid (steps + 1)
          (by omega) (by omega) (by rw [Nat.pow_succ] at hspan; omega) hlow
        · intro i hge hin
          apply Classical.byContradiction; intro htrue
          have hpt : p i = true := by cases hpi : p i <;> simp_all
          have := hmono mid i hge hin hpt
          exact Bool.noConfusion (hpm.symm.trans this)
    · simp only [hlt, ↓reduceIte]
      have heq : lo = hi := by omega
      subst heq
      exact ⟨hhin, hlow, hhigh⟩

theorem lowerBoundCounted_steps_le (p : Nat → Bool) (n : Nat) :
    (lowerBoundCounted p n).2 ≤ Nat.log2 n + 1 := by
  simpa [lowerBoundCounted] using lowerBoundLoop_steps_le p (Nat.log2 n + 1) 0 n 0

theorem lowerBoundCounted_spec (p : Nat → Bool) (n : Nat)
    (hmono : ∀ i j, i ≤ j → j < n → p j = true → p i = true) :
    let res := (lowerBoundCounted p n).1
    res ≤ n ∧ (∀ i, i < res → p i = true) ∧ (∀ i, res ≤ i → i < n → p i = false) := by
  apply lowerBoundLoop_spec p n hmono (Nat.log2 n + 1) 0 n 0
    (Nat.zero_le n) (Nat.le_refl n) (by simpa using lt_two_pow_log2_succ n)
  · intro i hi; omega
  · intro i h1 h2; omega

/-- Deterministic comparison-counted point lookup `bsearchFactCounted A f` on a sorted
fact array `A`. Performs at most `Nat.log2 A.size + 2` comparisons. -/
def bsearchFactCounted (A : Array Fact) (f : Fact) : Option Nat × Nat :=
  let (lo, s) := lowerBoundCounted (fun i => compare (A.getD i (0, [])) f == .lt) A.size
  if h : lo < A.size then
    if compare A[lo] f == .eq then (some lo, s + 1) else (none, s + 1)
  else
    (none, s + 1)

theorem bsearchFactCounted_steps_le (A : Array Fact) (f : Fact) :
    (bsearchFactCounted A f).2 ≤ Nat.log2 A.size + 2 := by
  unfold bsearchFactCounted
  dsimp only
  have h := lowerBoundCounted_steps_le (fun i => compare (A.getD i (0, [])) f == .lt) A.size
  split
  · split <;> dsimp only <;> omega
  · dsimp only; omega

theorem bsearchFactCounted_spec {A : Array Fact} (ho : Ordered A.toList) (f : Fact) :
    (bsearchFactCounted A f).1 =
      if f ∈ A.toList then some (A.toList.idxOf f) else none := by
  let p := fun i => compare (A.getD i (0, [])) f == .lt
  have hmono : ∀ i j, i ≤ j → j < A.size → p j = true → p i = true := by
    intro i j hij hj hpj
    have hiA : i < A.size := by omega
    have hiL : i < A.toList.length := by simpa using hiA
    have hjL : j < A.toList.length := by simpa using hj
    simp only [p, beq_iff_eq, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hiA,
      Array.getElem?_eq_getElem hj, Option.getD_some] at hpj ⊢
    have hle := ordered_getElem_ne_gt ho hij hjL
    have hgi : A.toList[i] = A[i] := rfl
    have hgj : A.toList[j] = A[j] := rfl
    rw [hgi, hgj] at hle
    cases hc : compare A[i] A[j] with
    | gt => exact absurd hc hle
    | eq =>
      have heq : A[i] = A[j] := compare_eq_iff_eq.mp hc
      simpa [heq] using hpj
    | lt => exact TransCmp.lt_trans hc hpj
  obtain ⟨hlo_le, hlow, hhigh⟩ := lowerBoundCounted_spec p A.size hmono
  unfold bsearchFactCounted
  dsimp only
  change (if h : (lowerBoundCounted p A.size).1 < A.size then
    if compare A[(lowerBoundCounted p A.size).1] f == .eq then
      (some (lowerBoundCounted p A.size).1, (lowerBoundCounted p A.size).2 + 1)
    else (none, (lowerBoundCounted p A.size).2 + 1)
    else (none, (lowerBoundCounted p A.size).2 + 1)).1 = _
  generalize hloEq : (lowerBoundCounted p A.size).1 = lo at hlo_le hlow hhigh ⊢
  have hget : ∀ i (hi : i < A.size), A.getD i (0, []) = A[i] := fun i hi => by
    simp [Array.getD_eq_getD_getElem?, hi]
  by_cases hmem : f ∈ A.toList
  · simp only [hmem, ↓reduceIte]
    let idx := A.toList.idxOf f
    have hidx_lt : idx < A.size := by
      have := List.idxOf_lt_length_iff.mpr hmem
      simpa using this
    have hidx_eq : A[idx] = f := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
    have hlo_le_idx : lo ≤ idx := by
      apply Classical.byContradiction; intro hgt
      have hp := hlow idx (by omega)
      simp only [p, hget idx hidx_lt, hidx_eq, compare_self, beq_iff_eq] at hp
      cases hp
    have hidx_le_lo : idx ≤ lo := by
      apply Classical.byContradiction; intro hgt
      have hlt : lo < idx := by omega
      have hcmp := ordered_getElem_lt ho hlt (by simpa using hidx_lt)
      have hne := hhigh lo (Nat.le_refl lo) (by omega)
      simp only [p, hget lo (by omega), beq_eq_false_iff_ne] at hne
      have : compare A[lo] f = .lt := by simpa [hidx_eq] using hcmp
      exact hne this
    have heq : lo = idx := Nat.le_antisymm hlo_le_idx hidx_le_lo
    subst heq
    simp only [hidx_lt, hidx_eq, compare_self, beq_self_eq_true, ↓reduceDIte, ↓reduceIte]
    rfl
  · simp only [hmem, ↓reduceIte]
    by_cases hlt : lo < A.size
    · simp only [hlt, ↓reduceDIte]
      have hne : compare A[lo] f ≠ .eq := by
        intro heq
        have hf : A[lo] = f := compare_eq_iff_eq.mp heq
        exact hmem (hf ▸ Array.getElem_mem_toList hlt)
      simp [hne]
    · simp [hlt]

/-- Deterministic comparison-counted range binary search `bsearchRelPrefixCounted A rel pref`,
returning `((lo, hi), comparisons)` for the exact contiguous slice of facts in `A` matching
relation `rel` and argument prefix `pref`. Performs at most `2 * (Nat.log2 A.size + 1)` comparisons. -/
def bsearchRelPrefixCounted (A : Array Fact) (rel : Nat) (pref : List Nat) : (Nat × Nat) × Nat :=
  let pLo := fun i =>
    let g := A.getD i (0, [])
    compare (g.1, g.2.take pref.length) (rel, pref) == .lt
  let pHi := fun i =>
    let g := A.getD i (0, [])
    compare (g.1, g.2.take pref.length) (rel, pref) != .gt
  let (lo, s₁) := lowerBoundCounted pLo A.size
  let (hi, s₂) := lowerBoundCounted pHi A.size
  ((lo, hi), s₁ + s₂)

theorem bsearchRelPrefixCounted_steps_le (A : Array Fact) (rel : Nat) (pref : List Nat) :
    (bsearchRelPrefixCounted A rel pref).2 ≤ 2 * (Nat.log2 A.size + 1) := by
  unfold bsearchRelPrefixCounted
  dsimp only
  have h1 := lowerBoundCounted_steps_le
    (fun i => compare ((A.getD i (0, [])).1, (A.getD i (0, [])).2.take pref.length) (rel, pref) == .lt) A.size
  have h2 := lowerBoundCounted_steps_le
    (fun i => compare ((A.getD i (0, [])).1, (A.getD i (0, [])).2.take pref.length) (rel, pref) != .gt) A.size
  omega

theorem bsearchRelPrefixCounted_spec {A : Array Fact} (ho : Ordered A.toList)
    (rel : Nat) (pref : List Nat) :
    let ((lo, hi), _) := bsearchRelPrefixCounted A rel pref
    lo ≤ hi ∧ hi ≤ A.size ∧
    ∀ i (hiA : i < A.size),
      (lo ≤ i ∧ i < hi) ↔ (A[i].1 = rel ∧ A[i].2.take pref.length = pref) := by
  let key (i : Nat) : Fact :=
    let g := A.getD i (0, [])
    (g.1, g.2.take pref.length)
  let pLo := fun i => compare (key i) (rel, pref) == .lt
  let pHi := fun i => compare (key i) (rel, pref) != .gt
  have hkey_mono : ∀ i j, i ≤ j → j < A.size → compare (key i) (key j) ≠ .gt := by
    intro i j hij hj
    have hi : i < A.size := by omega
    have hfg := ordered_getElem_ne_gt ho hij (by simpa using hj)
    have htake := fact_take_ne_gt pref.length hfg
    simpa [key, Array.getD_eq_getD_getElem?, hi, hj] using htake
  have hmonoLo : ∀ i j, i ≤ j → j < A.size → pLo j = true → pLo i = true := by
    intro i j hij hj hpj
    simp only [pLo, beq_iff_eq] at hpj ⊢
    have hle := hkey_mono i j hij hj
    cases hc : compare (key i) (key j) with
    | gt => exact absurd hc hle
    | eq =>
      have heq : key i = key j := compare_eq_iff_eq.mp hc
      simpa [heq] using hpj
    | lt => exact TransCmp.lt_trans hc hpj
  have hmonoHi : ∀ i j, i ≤ j → j < A.size → pHi j = true → pHi i = true := by
    intro i j hij hj hpj
    simp only [pHi, bne_iff_ne, ne_eq] at hpj ⊢
    have hle := hkey_mono i j hij hj
    cases hc1 : compare (key i) (key j) with
    | gt => exact absurd hc1 hle
    | eq =>
      have heq : key i = key j := compare_eq_iff_eq.mp hc1
      simpa [heq] using hpj
    | lt =>
      cases hc2 : compare (key j) (rel, pref) with
      | gt => exact absurd hc2 hpj
      | eq =>
        have heq : key j = (rel, pref) := compare_eq_iff_eq.mp hc2
        rw [← heq, hc1]; decide
      | lt =>
        rw [TransCmp.lt_trans hc1 hc2]; decide
  obtain ⟨hlo_le, hlowLo, hhighLo⟩ := lowerBoundCounted_spec pLo A.size hmonoLo
  obtain ⟨hhi_le, hlowHi, hhighHi⟩ := lowerBoundCounted_spec pHi A.size hmonoHi
  unfold bsearchRelPrefixCounted
  dsimp only
  change (lowerBoundCounted pLo A.size).1 ≤ (lowerBoundCounted pHi A.size).1 ∧
    (lowerBoundCounted pHi A.size).1 ≤ A.size ∧
    ∀ i (hiA : i < A.size),
      ((lowerBoundCounted pLo A.size).1 ≤ i ∧ i < (lowerBoundCounted pHi A.size).1) ↔
      (A[i].1 = rel ∧ A[i].2.take pref.length = pref)
  generalize hloEq : (lowerBoundCounted pLo A.size).1 = lo at hlo_le hlowLo hhighLo ⊢
  generalize hhiEq : (lowerBoundCounted pHi A.size).1 = hi at hhi_le hlowHi hhighHi ⊢
  have hlo_le_hi : lo ≤ hi := by
    apply Classical.byContradiction; intro hgt
    have hp1 := hlowLo hi (by omega)
    have hp2 := hhighHi hi (Nat.le_refl hi) (by omega)
    simp only [pLo, beq_iff_eq] at hp1
    simp only [pHi, bne_eq_false_iff_eq] at hp2
    rw [hp1] at hp2
    cases hp2
  refine ⟨hlo_le_hi, hhi_le, fun i hiA => ?_⟩
  have hkeyEq : key i = (A[i].1, A[i].2.take pref.length) := by
    simp [key, Array.getD_eq_getD_getElem?, hiA]
  constructor
  · rintro ⟨h1, h2⟩
    have hnotLt := hhighLo i h1 hiA
    have hnotGt := hlowHi i h2
    simp only [pLo, beq_eq_false_iff_ne] at hnotLt
    simp only [pHi, bne_iff_ne, ne_eq] at hnotGt
    have hcmp : compare (key i) (rel, pref) = .eq := by
      cases hc : compare (key i) (rel, pref) <;> simp_all
    have heq := compare_eq_iff_eq.mp hcmp
    rw [hkeyEq] at heq
    exact Prod.mk.inj heq
  · rintro ⟨hrel, hpref⟩
    have heq : key i = (rel, pref) := by rw [hkeyEq, hrel, hpref]
    constructor
    · apply Classical.byContradiction; intro hlt
      have hp := hlowLo i (by omega)
      simp only [pLo, heq, compare_self, beq_iff_eq] at hp
      cases hp
    · apply Classical.byContradiction; intro hge
      have hp := hhighHi i (by omega) hiA
      simp only [pHi, heq, compare_self, bne_eq_false_iff_eq] at hp
      cases hp

/-! ## 3. Deterministic Multi-Way Sorted Join (`joinSortedCounted`) -/

/-- Extract the longest prefix of `args` whose terms are already determined (either constants
or variables bound in partial substitution `s`). -/
def boundPrefix (s : Env) : List Term → List Nat
  | [] => []
  | .const c :: ts => c :: boundPrefix s ts
  | .var v :: ts =>
    match s v with
    | some x => x :: boundPrefix s ts
    | none => []

theorem boundPrefix_fits {s : Env} {e : Nat → Nat} (hs : Fits s e) :
    ∀ (ts : List Term) (xs : List Nat),
      ts.map (Term.eval e) = xs → xs.take (boundPrefix s ts).length = boundPrefix s ts
  | [], xs, h => by simp [boundPrefix]
  | .const c :: ts, xs, h => by
    cases xs with
    | nil => simp at h
    | cons x xs' =>
      simp only [List.map_cons, List.cons.injEq, Term.eval] at h
      obtain ⟨rfl, ht⟩ := h
      simp [boundPrefix, boundPrefix_fits hs ts xs' ht]
  | .var v :: ts, xs, h => by
    cases xs with
    | nil => simp at h
    | cons x xs' =>
      simp only [List.map_cons, List.cons.injEq, Term.eval] at h
      obtain ⟨hev, ht⟩ := h
      cases hsv : s v with
      | none => simp [boundPrefix, hsv]
      | some y =>
        have hyx : y = x := (hs v y hsv).symm.trans hev
        subst hyx
        simp [boundPrefix, hsv, boundPrefix_fits hs ts xs' ht]

/-- Output of the deterministic multi-way sorted join, carrying matched environments,
exact candidate rows inspected, and exact comparison/check steps. -/
structure JoinOut where
  envs : List Env
  candidates : Nat
  comparisons : Nat

/-- Structural helper scanning `len` consecutive rows starting at `pos` in sorted array `A`,
joining each matching row against `recurse`. -/
def scanRange (A : Array Fact) (a : Atom) (s : Env) (recurse : Env → JoinOut) :
    Nat → Nat → List Env → Nat → Nat → JoinOut
  | _, 0, accEnvs, accCands, accComps => ⟨accEnvs, accCands, accComps⟩
  | pos, len + 1, accEnvs, accCands, accComps =>
    let f := A.getD pos (0, [])
    match bindArgs a.args f.2 s with
    | none => scanRange A a s recurse (pos + 1) len accEnvs (accCands + 1) (accComps + 1)
    | some u =>
      let sub := recurse u
      scanRange A a s recurse (pos + 1) len (accEnvs ++ sub.envs)
        (accCands + 1 + sub.candidates) (accComps + 1 + sub.comparisons)

/-- Arbitrary `k`-literal deterministic multi-way sorted join over sorted array `A`.
Works uniformly for `k = 0, 1, 2, 3, ...`, including cyclic multi-way joins (e.g. triangles). -/
def joinSortedCounted (A : Array Fact) : List Atom → Env → JoinOut
  | [], s => ⟨[s], 0, 0⟩
  | a :: bs, s =>
    let ((lo, hi), bSteps) := bsearchRelPrefixCounted A a.rel (boundPrefix s a.args)
    scanRange A a s (joinSortedCounted A bs) lo (hi - lo) [] 0 bSteps

private theorem mem_scanRange_iff (A : Array Fact) (a : Atom) (s : Env)
    (recurse : Env → JoinOut) :
    ∀ (pos len : Nat) (accEnvs : List Env) (accCands accComps : Nat) (u : Env),
      u ∈ (scanRange A a s recurse pos len accEnvs accCands accComps).envs ↔
        u ∈ accEnvs ∨
        ∃ i, pos ≤ i ∧ i < pos + len ∧
          ∃ w, bindArgs a.args (A.getD i (0, [])).2 s = some w ∧ u ∈ (recurse w).envs
  | pos, 0, accEnvs, _, _, u => by
    simp only [scanRange]
    constructor
    · exact Or.inl
    · rintro (h | ⟨i, h1, h2, _⟩)
      · exact h
      · omega
  | pos, len + 1, accEnvs, accCands, accComps, u => by
    dsimp only [scanRange]
    cases hb : bindArgs a.args (A.getD pos (0, [])).2 s with
    | none =>
      dsimp only
      rw [mem_scanRange_iff A a s recurse (pos + 1) len]
      constructor
      · rintro (h | ⟨i, h1, h2, w, hw, hu⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, by omega, w, hw, hu⟩
      · rintro (h | ⟨i, h1, h2, w, hw, hu⟩)
        · exact Or.inl h
        · by_cases hi : i = pos
          · subst hi; rw [hb] at hw; cases hw
          · exact Or.inr ⟨i, by omega, by omega, w, hw, hu⟩
    | some v =>
      dsimp only
      rw [mem_scanRange_iff A a s recurse (pos + 1) len]
      simp only [List.mem_append]
      constructor
      · rintro ((h | hv) | ⟨i, h1, h2, w, hw, hu⟩)
        · exact Or.inl h
        · exact Or.inr ⟨pos, Nat.le_refl pos, by omega, v, hb, hv⟩
        · exact Or.inr ⟨i, by omega, by omega, w, hw, hu⟩
      · rintro (h | ⟨i, h1, h2, w, hw, hu⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hi : i = pos
          · subst hi
            rw [hb] at hw; cases hw
            exact Or.inl (Or.inr hu)
          · exact Or.inr ⟨i, by omega, by omega, w, hw, hu⟩

/-- **Exact Join Soundness & Completeness (`mem_joinSortedCounted_iff`)**:
Over any strictly sorted array `A`, `joinSortedCounted` produces exactly the partial
substitutions extending `s` that ground every positive body atom into `A`. -/
theorem mem_joinSortedCounted_iff {A : Array Fact} (ho : Ordered A.toList)
    (bs : List Atom) (s : Env) (e : Nat → Nat) :
    (∃ u ∈ (joinSortedCounted A bs s).envs, Fits u e) ↔
      Fits s e ∧ ∀ b ∈ bs, ground b e ∈ A.toList := by
  induction bs generalizing s with
  | nil => simp [joinSortedCounted]
  | cons a bs ih =>
    unfold joinSortedCounted
    have hspec := bsearchRelPrefixCounted_spec ho a.rel (boundPrefix s a.args)
    dsimp only at hspec ⊢
    obtain ⟨hlo_le, hhi_le, hslice⟩ := hspec
    generalize hloEq : (bsearchRelPrefixCounted A a.rel (boundPrefix s a.args)).1.1 = lo at hlo_le hslice ⊢
    generalize hhiEq : (bsearchRelPrefixCounted A a.rel (boundPrefix s a.args)).1.2 = hi at hlo_le hhi_le hslice ⊢
    have hspan : lo + (hi - lo) = hi := by omega
    rw [List.forall_mem_cons]
    constructor
    · rintro ⟨u, hu, he⟩
      rcases (mem_scanRange_iff A a s (joinSortedCounted A bs) lo (hi - lo) [] 0 _ u).mp hu with
        h | ⟨i, h1, h2, w, hw, huw⟩
      · cases h
      · have hiA : i < A.size := by omega
        have hget : A.getD i (0, []) = A[i] := by simp [Array.getD_eq_getD_getElem?, hiA]
        rw [hget] at hw
        obtain ⟨hwe, hbs⟩ := (ih w).mp ⟨u, huw, he⟩
        obtain ⟨hs, hargs⟩ := (bind_iff a.args A[i].2 s e).mp ⟨w, hw, hwe⟩
        have hrel : A[i].1 = a.rel := ((hslice i hiA).mp ⟨h1, by omega⟩).1
        have hgf : ground a e = A[i] := Prod.ext hrel.symm hargs
        exact ⟨hs, hgf ▸ Array.getElem_mem_toList hiA, hbs⟩
    · rintro ⟨hs, ha, hbs⟩
      obtain ⟨w, hw, hwe⟩ := (bind_iff a.args (ground a e).2 s e).mpr ⟨hs, rfl⟩
      obtain ⟨u, hu, he⟩ := (ih w).mpr ⟨hwe, hbs⟩
      let idx := A.toList.idxOf (ground a e)
      have hidx_lt : idx < A.size := by
        have := List.idxOf_lt_length_iff.mpr ha
        simpa using this
      have hidx_eq : A[idx] = ground a e := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
      have hpref : A[idx].1 = a.rel ∧
          A[idx].2.take (boundPrefix s a.args).length = boundPrefix s a.args := by
        rw [hidx_eq]
        exact ⟨rfl, boundPrefix_fits hs a.args (ground a e).2 rfl⟩
      have ⟨h1, h2⟩ := (hslice idx hidx_lt).mpr hpref
      refine ⟨u, (mem_scanRange_iff A a s (joinSortedCounted A bs) lo (hi - lo) [] 0 _ u).mpr
        (Or.inr ⟨idx, h1, by omega, w, ?_, hu⟩), he⟩
      simpa [Array.getD_eq_getD_getElem?, hidx_lt, hidx_eq] using hw

private theorem bindArgs_binds {ts : List Term} {xs : List Nat} {s u : Env}
    (h : bindArgs ts xs s = some u) (v : Nat)
    (hv : s v ≠ none ∨ Term.var v ∈ ts) : u v ≠ none := by
  induction ts generalizing xs s with
  | nil => cases xs <;> simp [bindArgs] at h hv; subst u; exact hv
  | cons t ts ih =>
    cases xs with
    | nil => cases t <;> simp [bindArgs] at h
    | cons x xs =>
      cases t with
      | const c =>
        rw [bindArgs] at h
        split at h
        · exact ih h (by simpa using hv)
        · contradiction
      | var w =>
        rw [bindArgs] at h
        split at h
        · apply ih h
          by_cases he : v = w
          · simp [he]
          · simpa [he] using hv
        · contradiction

theorem joinSortedCounted_bound {A : Array Fact} {bs : List Atom} {s u : Env}
    (h : u ∈ (joinSortedCounted A bs s).envs) (v : Nat)
    (hv : s v ≠ none ∨ Term.var v ∈ used bs) : u v ≠ none := by
  induction bs generalizing s with
  | nil =>
    simp only [joinSortedCounted, List.mem_singleton] at h
    subst h
    simpa [used] using hv
  | cons a bs ih =>
    unfold joinSortedCounted at h
    rcases (mem_scanRange_iff A a s (joinSortedCounted A bs) _ _ [] 0 _ u).mp h with
      hnil | ⟨i, _, _, w, hw, huw⟩
    · cases hnil
    · apply ih huw
      simp only [used, List.flatMap_cons, List.mem_append] at hv
      exact (or_assoc.symm.mp hv).imp (bindArgs_binds hw v) id

/-- Exact deterministic comparison-count invariant for `scanRange`. -/
private theorem scanRange_bound (A : Array Fact) (a : Atom) (s : Env)
    (recurse : Env → JoinOut) (B : Nat)
    (hrec : ∀ u, (recurse u).comparisons ≤ B + (recurse u).candidates * (B + 1)) :
    ∀ (pos len : Nat) (accEnvs : List Env) (accCands accComps : Nat),
      accComps ≤ B + accCands * (B + 1) →
      let res := scanRange A a s recurse pos len accEnvs accCands accComps
      res.comparisons ≤ B + res.candidates * (B + 1)
  | _, 0, _, _, _, hacc => hacc
  | pos, len + 1, accEnvs, accCands, accComps, hacc => by
    dsimp only [scanRange]
    cases hb : bindArgs a.args (A.getD pos (0, [])).2 s with
    | none =>
      dsimp only
      apply scanRange_bound A a s recurse B hrec (pos + 1) len accEnvs (accCands + 1) (accComps + 1)
      have hmul : (accCands + 1) * (B + 1) = accCands * (B + 1) + (B + 1) := Nat.succ_mul _ _
      omega
    | some u =>
      dsimp only
      apply scanRange_bound A a s recurse B hrec (pos + 1) len
        (accEnvs ++ (recurse u).envs)
        (accCands + 1 + (recurse u).candidates)
        (accComps + 1 + (recurse u).comparisons)
      have hr := hrec u
      have hmul : (accCands + 1 + (recurse u).candidates) * (B + 1) =
          accCands * (B + 1) + (B + 1) + (recurse u).candidates * (B + 1) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega

/-- **Worst-Case Deterministic Loglinear Join Comparison Bound**:
Every `k`-literal sorted join takes at most `(1 + candidates) * (2 * Nat.log2 A.size + 3)`
comparisons, with ZERO hash tables and ZERO collision pathology. -/
theorem joinSortedCounted_comparisons_le (A : Array Fact) (bs : List Atom) (s : Env) :
    let res := joinSortedCounted A bs s
    res.comparisons ≤ 2 * (Nat.log2 A.size + 1) + res.candidates * (2 * Nat.log2 A.size + 3) := by
  let B := 2 * (Nat.log2 A.size + 1)
  have hB : B + 1 = 2 * Nat.log2 A.size + 3 := by omega
  change (joinSortedCounted A bs s).comparisons ≤ B + (joinSortedCounted A bs s).candidates * (2 * Nat.log2 A.size + 3)
  rw [← hB]
  induction bs generalizing s with
  | nil => simp [joinSortedCounted]
  | cons a bs ih =>
    dsimp only [joinSortedCounted]
    apply scanRange_bound A a s (joinSortedCounted A bs) B ih
    have hb := bsearchRelPrefixCounted_steps_le A a.rel (boundPrefix s a.args)
    have h0 : 0 * (B + 1) = 0 := Nat.zero_mul _
    omega

/-! ## 4. Counted Rule Encoding via Binary Search -/

def lookupPosCounted (A : Array Fact) : List Fact → List Nat × Nat
  | [] => ([], 0)
  | f :: fs =>
    let (idxOpt, s₁) := bsearchFactCounted A f
    let (rest, s₂) := lookupPosCounted A fs
    (idxOpt.getD A.size :: rest, s₁ + s₂)

def lookupNegCounted (A : Array Fact) : List Fact → List Nat × Nat
  | [] => ([], 0)
  | f :: fs =>
    let (idxOpt, s₁) := bsearchFactCounted A f
    let (rest, s₂) := lookupNegCounted A fs
    match idxOpt with
    | some idx => (idx :: rest, s₁ + s₂)
    | none => (rest, s₁ + s₂)

def encodeInstanceCounted (A : Array Fact) (r : Instance) : GroundRule × Nat :=
  let (hOpt, sh) := bsearchFactCounted A r.head
  let (ps, sp) := lookupPosCounted A r.pos
  let (ns, sn) := lookupNegCounted A r.neg
  (⟨hOpt.getD A.size, ps, ns⟩, sh + sp + sn)

private theorem lookupPosCounted_spec {A : Array Fact} (ho : Ordered A.toList) (fs : List Fact) :
    (lookupPosCounted A fs).1 = fs.map (number A.toList) ∧
    (lookupPosCounted A fs).2 ≤ fs.length * (Nat.log2 A.size + 2) := by
  induction fs with
  | nil => simp [lookupPosCounted]
  | cons f fs ih =>
    dsimp only [lookupPosCounted]
    have hb := bsearchFactCounted_spec ho f
    have hs := bsearchFactCounted_steps_le A f
    have hnum : (bsearchFactCounted A f).1.getD A.size = number A.toList f := by
      rw [hb, number_eq ho.nodup]
      split
      · rfl
      · rw [← Array.length_toList]; exact (List.idxOf_eq_length (by assumption)).symm
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, hnum, ih.1]
    · rw [List.length_cons, Nat.succ_mul]
      omega

private theorem lookupNegCounted_spec {A : Array Fact} (ho : Ordered A.toList) (fs : List Fact) :
    (lookupNegCounted A fs).1 = (fs.map (number A.toList)).filter (· < A.size) ∧
    (lookupNegCounted A fs).1.length ≤ fs.length ∧
    (lookupNegCounted A fs).2 ≤ fs.length * (Nat.log2 A.size + 2) := by
  induction fs with
  | nil => simp [lookupNegCounted]
  | cons f fs ih =>
    dsimp only [lookupNegCounted]
    have hb := bsearchFactCounted_spec ho f
    have hs := bsearchFactCounted_steps_le A f
    have hnum := number_eq ho.nodup f
    cases hopt : (bsearchFactCounted A f).1 with
    | some idx =>
      dsimp only
      have hmem : f ∈ A.toList ∧ A.toList.idxOf f = idx := by
        rw [hopt] at hb
        split at hb
        · exact ⟨by assumption, (Option.some.inj hb).symm⟩
        · cases hb
      have hlt : number A.toList f < A.size := by
        rw [hnum, hmem.2]
        have := List.idxOf_lt_length_iff.mpr hmem.1
        simpa [hmem.2] using this
      have hval : number A.toList f = idx := by rw [hnum, hmem.2]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_cons, List.filter_cons, decide_eq_true hlt, hval, ih.1]; rfl
      · simp only [List.length_cons]; omega
      · rw [List.length_cons, Nat.succ_mul]; omega
    | none =>
      dsimp only
      have hnmem : f ∉ A.toList := by
        rw [hopt] at hb
        split at hb
        · cases hb
        · assumption
      have hnlt : ¬ (number A.toList f < A.size) := by
        rw [hnum, List.idxOf_eq_length hnmem]; simp
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_cons, List.filter_cons, decide_eq_false hnlt, ih.1]; rfl
      · simp only [List.length_cons]; omega
      · rw [List.length_cons, Nat.succ_mul]; omega

private theorem lookupPosCounted_steps_le (A : Array Fact) (fs : List Fact) :
    (lookupPosCounted A fs).2 ≤ fs.length * (Nat.log2 A.size + 2) ∧
    (lookupPosCounted A fs).1.length = fs.length := by
  induction fs with
  | nil => simp [lookupPosCounted]
  | cons f fs ih =>
    dsimp only [lookupPosCounted]
    have hs := bsearchFactCounted_steps_le A f
    rw [List.length_cons, Nat.succ_mul]
    simp only [List.length_cons]
    exact ⟨by omega, by omega⟩

private theorem lookupNegCounted_steps_le (A : Array Fact) (fs : List Fact) :
    (lookupNegCounted A fs).2 ≤ fs.length * (Nat.log2 A.size + 2) ∧
    (lookupNegCounted A fs).1.length ≤ fs.length := by
  induction fs with
  | nil => simp [lookupNegCounted]
  | cons f fs ih =>
    dsimp only [lookupNegCounted]
    have hs := bsearchFactCounted_steps_le A f
    cases (bsearchFactCounted A f).1 with
    | some _ => dsimp only; rw [List.length_cons, Nat.succ_mul]; simp only [List.length_cons]; exact ⟨by omega, by omega⟩
    | none => dsimp only; rw [List.length_cons, Nat.succ_mul]; exact ⟨by omega, by omega⟩

theorem encodeInstanceCounted_spec {A : Array Fact} (ho : Ordered A.toList) (r : Instance) :
    (encodeInstanceCounted A r).1 = encode (number A.toList) A.size r := by
  dsimp only [encodeInstanceCounted, encode]
  have hb := bsearchFactCounted_spec ho r.head
  have hnum : (bsearchFactCounted A r.head).1.getD A.size = number A.toList r.head := by
    rw [hb, number_eq ho.nodup]
    split
    · rfl
    · rw [← Array.length_toList]; exact (List.idxOf_eq_length (by assumption)).symm
  rw [hnum, (lookupPosCounted_spec ho r.pos).1, (lookupNegCounted_spec ho r.neg).1]

theorem encodeInstanceCounted_steps_le (A : Array Fact) (r : Instance) :
    (encodeInstanceCounted A r).2 ≤ (1 + r.pos.length + r.neg.length) * (Nat.log2 A.size + 2) ∧
    (encodeInstanceCounted A r).1.pos.length + (encodeInstanceCounted A r).1.neg.length ≤
      r.pos.length + r.neg.length := by
  unfold encodeInstanceCounted
  dsimp only
  have h1 := bsearchFactCounted_steps_le A r.head
  have h2 := lookupPosCounted_steps_le A r.pos
  have h3 := lookupNegCounted_steps_le A r.neg
  have hmul : (1 + r.pos.length + r.neg.length) * (Nat.log2 A.size + 2) =
      (Nat.log2 A.size + 2) + r.pos.length * (Nat.log2 A.size + 2) +
      r.neg.length * (Nat.log2 A.size + 2) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  exact ⟨by omega, by omega⟩

/-- Materialized ground active program built purely by deterministic binary search. -/
structure BuiltProgram where
  prog : GroundProgram
  joinCandidates : Nat
  activeRules : Nat
  activeLits : Nat
  steps : Nat

def encodeInstancesCounted (A : Array Fact) : List Instance → List GroundRule × Nat × Nat
  | [] => ([], 0, 0)
  | r :: rs =>
    let (gr, s₁) := encodeInstanceCounted A r
    let (grs, lits, s₂) := encodeInstancesCounted A rs
    (gr :: grs, r.pos.length + r.neg.length + lits, s₁ + s₂)

private theorem encodeInstancesCounted_props (A : Array Fact) (rs : List Instance) :
    (encodeInstancesCounted A rs).1.length = rs.length ∧
    literalCount (encodeInstancesCounted A rs).1 ≤ (encodeInstancesCounted A rs).2.1 ∧
    (encodeInstancesCounted A rs).2.2 ≤
      (rs.length + (encodeInstancesCounted A rs).2.1) * (Nat.log2 A.size + 2) := by
  induction rs with
  | nil => simp [encodeInstancesCounted, literalCount]
  | cons r rs ih =>
    have h1 := (encodeInstanceCounted_steps_le A r).1
    have h2 := (encodeInstanceCounted_steps_le A r).2
    have hlen := ih.1
    have hlit := ih.2.1
    have hst := ih.2.2
    unfold encodeInstancesCounted
    rcases hrec : encodeInstancesCounted A rs with ⟨grs, lits, s₂⟩
    rw [hrec] at hlen hlit hst
    dsimp only at hlen hlit hst ⊢
    simp only [List.length_cons, literalCount, List.map_cons, List.sum_cons] at hlit ⊢
    have hmul : (rs.length + 1 + (r.pos.length + r.neg.length + lits)) *
        (Nat.log2 A.size + 2) =
        (1 + r.pos.length + r.neg.length) * (Nat.log2 A.size + 2) +
        (rs.length + lits) * (Nat.log2 A.size + 2) := by
      rw [← Nat.add_mul]
      congr 1; omega
    exact ⟨by omega, by omega, by omega⟩

private theorem encodeInstancesCounted_eq {A : Array Fact} (ho : Ordered A.toList)
    (rs : List Instance) :
    (encodeInstancesCounted A rs).1 = rs.map (encode (number A.toList) A.size) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp [encodeInstancesCounted, encodeInstanceCounted_spec ho, ih]

def buildClausesCounted (A : Array Fact) : List Clause → List Instance × Nat × Nat
  | [] => ([], 0, 0)
  | c :: cs =>
    let j := joinSortedCounted A c.pos (fun _ => none)
    let insts := j.envs.map fun u => c.instantiate (total u)
    let (rest, cands, comps) := buildClausesCounted A cs
    (insts ++ rest, j.candidates + cands, j.comparisons + comps)

private theorem buildClausesCounted_bound (A : Array Fact) (cs : List Clause) :
    let (_, cands, comps) := buildClausesCounted A cs
    comps ≤ cs.length * (2 * (Nat.log2 A.size + 1)) + cands * (2 * Nat.log2 A.size + 3) := by
  induction cs with
  | nil => simp [buildClausesCounted]
  | cons c cs ih =>
    dsimp only [buildClausesCounted]
    have hj := joinSortedCounted_comparisons_le A c.pos (fun _ => none)
    dsimp only at hj ih
    rw [List.length_cons, Nat.succ_mul, Nat.add_mul]
    omega

/-- Build the ground active program of `(P, db, A)` deterministically via sorted-table
multi-way joins and binary-search fact indexing. -/
def buildSortedProgramCounted (P : Schema) (db : List Fact) (A : Array Fact) : BuiltProgram :=
  let edbInsts := db.map fun f => ⟨f, [], []⟩
  let (idbInsts, joinCands, joinComps) := buildClausesCounted A P.clauses
  let allInsts := edbInsts ++ idbInsts
  let (rules, lits, encSteps) := encodeInstancesCounted A allInsts
  ⟨⟨A.size, rules⟩, joinCands, rules.length, lits, joinComps + encSteps⟩

theorem mem_buildClauses_iff {A : Array Fact} (ho : Ordered A.toList)
    (cs : List Clause) (wf : ∀ c ∈ cs, c.Safe) (r : Instance) :
    r ∈ (buildClausesCounted A cs).1 ↔
      ∃ c ∈ cs, ∃ e : Nat → Nat, (∀ b ∈ c.pos, ground b e ∈ A.toList) ∧ c.instantiate e = r := by
  induction cs with
  | nil => simp [buildClausesCounted]
  | cons c cs ih =>
    simp only [buildClausesCounted, List.mem_append, List.mem_map, List.mem_cons]
    rw [ih (fun c' hc' => wf c' (List.mem_cons_of_mem c hc'))]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨c', hc', e, hp, rfl⟩)
      · have ht : Fits u (total u) := fun v x hx => by simp [total, hx]
        exact ⟨c, Or.inl rfl, total u,
          ((mem_joinSortedCounted_iff ho c.pos (fun _ => none) (total u)).mp ⟨u, hu, ht⟩).2, rfl⟩
      · exact ⟨c', Or.inr hc', e, hp, rfl⟩
    · rintro ⟨c', (hc'eq | hc'), e, hp, rfl⟩
      · subst hc'eq
        left
        obtain ⟨u, hu, he'⟩ := (mem_joinSortedCounted_iff ho c'.pos (fun _ => none) e).mpr
          ⟨by simp [Fits], hp⟩
        have agree (a : Atom) (ha : a ∈ c'.head :: c'.neg ∨ a ∈ c'.pos) :
            ground a (total u) = ground a e := by
          unfold ground
          apply congrArg (Prod.mk a.rel)
          apply List.map_eq_map_iff.mpr
          rintro (_ | v) hv
          · rfl
          · have hm : Term.var v ∈ used c'.pos := by
              rcases ha with h | h
              · exact wf c' List.mem_cons_self v (List.mem_flatMap.mpr ⟨a, h, hv⟩)
              · exact List.mem_flatMap.mpr ⟨a, h, hv⟩
            have hne := joinSortedCounted_bound hu v (Or.inr hm)
            cases h : u v with
            | none => contradiction
            | some x => simp [Term.eval, total, h, he' v x h]
        refine ⟨u, hu, ?_⟩
        simp only [Clause.instantiate, Instance.mk.injEq, List.map_eq_map_iff]
        exact ⟨agree _ (by simp), fun a ha => agree a (.inr ha), fun a ha => agree a (by simp [ha])⟩
      · exact Or.inr ⟨c', hc', e, hp, rfl⟩

/-- When `A` is strictly sorted and `(P, db)` is well-formed, `buildSortedProgramCounted`
produces the exact same ground rule set as `WfsNonGround.activeProgram`. -/
theorem buildSortedProgram_rules_iff {P : Schema} {db : List Fact} {A : Array Fact}
    (wf : WF P db) (ho : Ordered A.toList) (r : GroundRule) :
    r ∈ (buildSortedProgramCounted P db A).prog.rules ↔
      r ∈ (activeProgram P db A.toList).rules := by
  unfold buildSortedProgramCounted activeProgram
  dsimp only
  rw [encodeInstancesCounted_eq ho, List.mem_map, List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q, (mem_instances_iff wf q).mpr ?_, rfl⟩
    rcases List.mem_append.mp hq with hedb | hidb
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hedb
      exact Or.inl ⟨f, hf, rfl⟩
    · exact Or.inr ((mem_buildClauses_iff ho P.clauses (fun c hc => (wf.2 c hc).1) q).mp hidb)
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q, List.mem_append.mpr ?_, rfl⟩
    rcases (mem_instances_iff wf q).mp hq with ⟨f, hf, rfl⟩ | hidb
    · exact Or.inl (List.mem_map.mpr ⟨f, hf, rfl⟩)
    · exact Or.inr ((mem_buildClauses_iff ho P.clauses (fun c hc => (wf.2 c hc).1) q).mpr hidb)

/-! ## 5. Unconditional Counted Single-Rank Checker (`checkSingleCounted`) -/

private structure BodyAcc where
  inside : Bool
  holds : Bool
  earlier : Bool
  blocked : Bool
  possible : Bool
  visits : Nat

private def bodyInit : BodyAcc := ⟨true, true, true, false, true, 0⟩

@[inline] private def bodyPos (n : Nat) (t f : AtomSet) (k : Nat → Nat)
    (h : Nat) (s : BodyAcc) (a : Nat) : BodyAcc :=
  let ta := t a
  let fa := f a
  let ka := k a
  let lt := decide (ka < h)
  ⟨s.inside && decide (a < n), s.holds && ta, s.earlier && (ta && lt),
    s.blocked || (fa && decide (ka ≤ h)), s.possible && (!fa && lt), s.visits + 1⟩

@[inline] private def bodyNeg (n : Nat) (t f : AtomSet) (k : Nat → Nat)
    (h : Nat) (s : BodyAcc) (a : Nat) : BodyAcc :=
  let ta := t a
  let fa := f a
  let lt := decide (k a < h)
  ⟨s.inside && decide (a < n), s.holds && fa, s.earlier && (fa && lt),
    s.blocked || (ta && lt), s.possible && !ta, s.visits + 1⟩

private structure ScanAcc where
  ok : Bool
  marks : Array Bool
  visits : Nat

@[inline] private def scanRule (n : Nat) (t f : AtomSet) (k : Nat → Nat) :
    ScanAcc → GroundRule → ScanAcc
  | ⟨ok, marks, visits⟩, r =>
    let h := k r.head
    let pos := r.pos.foldl (bodyPos n t f k h) bodyInit
    let body := r.neg.foldl (bodyNeg n t f k h) pos
    let th := t r.head
    let good := decide (r.head < n) && body.inside && (!body.holds || th) &&
      (!f r.head || body.blocked)
    let mark := if th then body.earlier else body.possible
    let marks' := if mark then marks.setIfInBounds r.head true else marks
    ⟨ok && good, marks', visits + 1 + body.visits⟩

private def finishScan (n : Nat) (f : AtomSet) (k : Nat → Nat) (s : ScanAcc) : Bool × Nat :=
  n.fold (fun a _ (acc : Bool × Nat) =>
    (acc.1 && (decide (k a < n) && (f a || s.marks.getD a false)), acc.2 + 1)) (s.ok, s.visits)

/-- Unconditional single-pass counted checker for `SingleRankCert`, valid for every `G.numAtoms : Nat`
(including `0` and values `≥ 2^32`). -/
def checkSingleCounted (G : GroundProgram) (status : Array WfsVal) (ranks : Array Nat) : Bool × Nat :=
  if status.size == G.numAtoms && ranks.size == G.numAtoms then
    let n := G.numAtoms
    let t := trueSet status
    let f := falseSet status
    let k := fun a => ranks.getD a 0
    let s := G.rules.foldl (scanRule n t f k) ⟨true, Array.replicate n false, n⟩
    finishScan n f k s
  else (false, 0)

private def ruleAdmissible (n : Nat) (t f : AtomSet) (k : Nat → Nat) (r : GroundRule) : Bool :=
  decide (r.head < n) && r.pos.all (· < n) && r.neg.all (· < n) &&
  (!(r.pos.all t && r.neg.all f) || t r.head) &&
  (!f r.head || r.pos.any (fun b => f b && decide (k b ≤ k r.head)) ||
    r.neg.any (fun c => t c && decide (k c < k r.head)))

private def ruleSupports (t f : AtomSet) (k : Nat → Nat) (r : GroundRule) : Bool :=
  if t r.head then
    r.pos.all (fun b => t b && decide (k b < k r.head)) &&
    r.neg.all (fun c => f c && decide (k c < k r.head))
  else
    r.neg.all (fun c => !t c) &&
    r.pos.all (fun b => !f b && decide (k b < k r.head))

private theorem bodyPos_eq (n : Nat) (t f : AtomSet) (k : Nat → Nat) (h : Nat)
    (xs : List Nat) (s : BodyAcc) :
    xs.foldl (bodyPos n t f k h) s =
      ⟨s.inside && xs.all (· < n), s.holds && xs.all t,
       s.earlier && xs.all (fun b => t b && decide (k b < h)),
       s.blocked || xs.any (fun b => f b && decide (k b ≤ h)),
       s.possible && xs.all (fun b => !f b && decide (k b < h)), s.visits + xs.length⟩ := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp [bodyPos, Bool.and_assoc, Bool.or_assoc, Nat.add_assoc, Nat.add_comm 1]

private theorem bodyNeg_eq (n : Nat) (t f : AtomSet) (k : Nat → Nat) (h : Nat)
    (xs : List Nat) (s : BodyAcc) :
    xs.foldl (bodyNeg n t f k h) s =
      ⟨s.inside && xs.all (· < n), s.holds && xs.all f,
       s.earlier && xs.all (fun c => f c && decide (k c < h)),
       s.blocked || xs.any (fun c => t c && decide (k c < h)),
       s.possible && xs.all (fun c => !t c), s.visits + xs.length⟩ := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp [bodyNeg, Bool.and_assoc, Bool.or_assoc, Nat.add_assoc, Nat.add_comm 1]

private theorem scanRule_eq (n : Nat) (t f : AtomSet) (k : Nat → Nat) (s : ScanAcc) (r : GroundRule) :
    scanRule n t f k s r =
      ⟨s.ok && ruleAdmissible n t f k r,
        if ruleSupports t f k r then s.marks.setIfInBounds r.head true else s.marks,
        s.visits + 1 + (r.pos.length + r.neg.length)⟩ := by
  cases s
  simp [scanRule, bodyNeg_eq, bodyPos_eq, bodyInit, ruleAdmissible, ruleSupports,
    Bool.and_assoc, Bool.or_assoc, Bool.and_comm, Bool.and_left_comm]

private theorem setMark_getD (s : Array Bool) (x a : Nat) (ha : a < s.size) :
    (s.setIfInBounds x true).getD a false = (s.getD a false || decide (x = a)) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : x = a
  · subst x; simp [ha]
  · simp [h]

private theorem scanRules_eq (n : Nat) (t f : AtomSet) (k : Nat → Nat)
    (rs : List GroundRule) (s : ScanAcc) :
    let out := rs.foldl (scanRule n t f k) s
    out.ok = (s.ok && rs.all (ruleAdmissible n t f k)) ∧
    (∀ a, a < s.marks.size → out.marks.getD a false =
      (s.marks.getD a false || rs.any fun r => decide (r.head = a) && ruleSupports t f k r)) ∧
    out.visits = s.visits + rs.length + literalCount rs := by
  induction rs generalizing s with
  | nil => simp [literalCount]
  | cons r rs ih =>
    simp only [List.foldl_cons]
    obtain ⟨hok, hmarks, hcost⟩ := ih (scanRule n t f k s r)
    refine ⟨?_, ?_, ?_⟩
    · rw [hok, scanRule_eq]; simp [Bool.and_assoc]
    · intro a ha
      have hsize : a < (scanRule n t f k s r).marks.size := by
        rw [scanRule_eq]; split <;> simpa
      rw [hmarks a hsize, scanRule_eq]
      cases h : ruleSupports t f k r <;> simp [h, setMark_getD _ _ _ ha, Bool.or_assoc]
    · rw [hcost, scanRule_eq]
      simp only [List.length_cons, literalCount, List.map_cons, List.sum_cons]
      omega

private theorem finishScan_eq (n : Nat) (f : AtomSet) (k : Nat → Nat) (s : ScanAcc) :
    finishScan n f k s =
      (s.ok && (List.range n).all (fun a => decide (k a < n) && (f a || s.marks.getD a false)),
        s.visits + n) := by
  let test := fun a => decide (k a < n) && (f a || s.marks.getD a false)
  suffices ∀ m : Nat, m.fold (fun a _ (acc : Bool × Nat) =>
      (acc.1 && test a, acc.2 + 1)) (s.ok, s.visits) =
      (s.ok && (List.range m).all test, s.visits + m) from this n
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.fold_succ, ih]
    simp [List.range_succ, Bool.and_assoc, Nat.add_assoc]

theorem checkSingleCounted_steps_le (G : GroundProgram) (status : Array WfsVal) (ranks : Array Nat) :
    (checkSingleCounted G status ranks).2 ≤ 2 * G.numAtoms + G.rules.length + literalCount G.rules := by
  unfold checkSingleCounted
  split
  · dsimp only
    rw [finishScan_eq]
    obtain ⟨_, _, hcost⟩ := scanRules_eq G.numAtoms (trueSet status) (falseSet status)
      (fun a => ranks.getD a 0) G.rules ⟨true, Array.replicate G.numAtoms false, G.numAtoms⟩
    dsimp only at hcost ⊢
    omega
  · simp

theorem checkSingleCounted_iff (G : GroundProgram) (status : Array WfsVal) (ranks : Array Nat) :
    (checkSingleCounted G status ranks).1 = true ↔
      InRange G ∧ status.size = G.numAtoms ∧ ranks.size = G.numAtoms ∧
      SingleRankCert G (trueSet status) (falseSet status) (fun a => ranks.getD a 0) := by
  have hstatus : status.size = G.numAtoms →
      ∀ a, (trueSet status a = true → a < G.numAtoms) ∧
           (falseSet status a = true → a < G.numAtoms) ∧
           ¬ (trueSet status a = true ∧ falseSet status a = true) := by
    intro hs a
    by_cases h : a < G.numAtoms
    · simp [trueSet, falseSet, h]; grind
    · have ha : status.size ≤ a := by omega
      simp [trueSet, falseSet, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none ha]
  have hadm (r : GroundRule) :
      ruleAdmissible G.numAtoms (trueSet status) (falseSet status) (fun a => ranks.getD a 0) r = true ↔
      (r.head < G.numAtoms ∧ (∀ b ∈ r.pos, b < G.numAtoms) ∧ (∀ c ∈ r.neg, c < G.numAtoms)) ∧
      ((∀ b ∈ r.pos, trueSet status b = true) → (∀ c ∈ r.neg, falseSet status c = true) →
        trueSet status r.head = true) ∧
      (falseSet status r.head = true →
        (∃ b ∈ r.pos, falseSet status b = true ∧ ranks.getD b 0 ≤ ranks.getD r.head 0) ∨
        (∃ c ∈ r.neg, trueSet status c = true ∧ ranks.getD c 0 < ranks.getD r.head 0)) := by
    simp only [ruleAdmissible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
    grind
  unfold checkSingleCounted
  by_cases hsz : status.size = G.numAtoms ∧ ranks.size = G.numAtoms
  · have hcond : (status.size == G.numAtoms && ranks.size == G.numAtoms) = true := by
      simp [hsz]
    simp only [hcond, ↓reduceIte, finishScan_eq]
    obtain ⟨hok, hmarks, _⟩ := scanRules_eq G.numAtoms (trueSet status) (falseSet status)
      (fun a => ranks.getD a 0) G.rules ⟨true, Array.replicate G.numAtoms false, G.numAtoms⟩
    simp only [hok, Bool.true_and, Bool.and_eq_true, List.all_eq_true, hadm, List.mem_range,
      decide_eq_true_eq, Bool.or_eq_true]
    have hmk (a : Nat) (ha : a < G.numAtoms) :
        ((G.rules.foldl (scanRule G.numAtoms (trueSet status) (falseSet status)
          (fun x => ranks.getD x 0))
          ⟨true, Array.replicate G.numAtoms false, G.numAtoms⟩).marks.getD a false = true) ↔
        ∃ r ∈ G.rules, r.head = a ∧
          ruleSupports (trueSet status) (falseSet status) (fun x => ranks.getD x 0) r = true := by
      rw [hmarks a (by simpa)]
      simp [Array.getD_eq_getD_getElem?, ha, List.any_eq_true]
    constructor
    · rintro ⟨hrules, hatoms⟩
      refine ⟨fun r hr => (hrules r hr).1, hsz.1, hsz.2,
        ⟨⟨fun a => (hstatus hsz.1 a).1, fun a => (hstatus hsz.1 a).2.1,
          fun a _ => (hstatus hsz.1 a).2.2, fun a ha => (hatoms a ha).1,
          fun r hr => (hrules r hr).2.1, ?_, ?_⟩, ?_⟩⟩
      · intro a ht
        have ha := (hstatus hsz.1 a).1 ht
        have hm := (hatoms a ha).2.resolve_left fun hf => (hstatus hsz.1 a).2.2 ⟨ht, hf⟩
        obtain ⟨r, hr, he, hs⟩ := (hmk a ha).mp hm
        exact ⟨r, hr, he, by simpa [ruleSupports, he, ht] using hs⟩
      · rintro a hf r hr rfl
        exact (hrules r hr).2.2 hf
      · intro a ha ht hf
        have hm := (hatoms a ha).2.resolve_left (by simp [hf])
        obtain ⟨r, hr, he, hs⟩ := (hmk a ha).mp hm
        exact ⟨r, hr, he, by simpa [ruleSupports, he, ht] using hs⟩
    · rintro ⟨hrange, _, _, cert⟩
      refine ⟨fun r hr => ⟨hrange r hr, cert.closed_t r hr,
        fun hf => cert.f_unfounded r.head hf r hr rfl⟩, fun a ha => ⟨cert.bounded_rank a ha, ?_⟩⟩
      cases hf : falseSet status a with
      | true => exact Or.inl rfl
      | false =>
        right
        apply (hmk a ha).mpr
        cases ht : trueSet status a with
        | true =>
          obtain ⟨r, hr, he, hp, hn⟩ := cert.t_rank a ht
          refine ⟨r, hr, he, ?_⟩
          simp only [ruleSupports, he, ht, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
            decide_eq_true_eq]
          exact ⟨hp, hn⟩
        | false =>
          obtain ⟨r, hr, he, hn, hp⟩ := cert.u_rank a ha ht hf
          refine ⟨r, hr, he, ?_⟩
          simp only [ruleSupports, he, ht, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq]
          exact ⟨hn, hp⟩
  · have hcond : (status.size == G.numAtoms && ranks.size == G.numAtoms) = false := by
      cases h1 : (status.size == G.numAtoms) <;> cases h2 : (ranks.size == G.numAtoms) <;> simp_all
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, false_iff]
    rintro ⟨_, h1, h2, _⟩
    exact hsz ⟨h1, h2⟩

/-! ## 6. Full Deterministic Loglinear Checker & Headline Theorems 1 & 2 -/

/-- Counted adjacent-pair sortedness check over `A : Array Fact`. -/
def sortedArrayLoop (A : Array Fact) : Nat → Nat → Nat → Bool × Nat
  | _, 0, steps => (true, steps)
  | i, rem + 1, steps =>
    if compare (A.getD i (0, [])) (A.getD (i + 1) (0, [])) == .lt then
      sortedArrayLoop A (i + 1) rem (steps + 1)
    else
      (false, steps + 1)

def sortedArrayCounted (A : Array Fact) : Bool × Nat :=
  if A.size ≤ 1 then (true, 0) else sortedArrayLoop A 0 (A.size - 1) 0

private theorem sortedArrayLoop_steps_le (A : Array Fact) :
    ∀ (i rem steps : Nat), (sortedArrayLoop A i rem steps).2 ≤ steps + rem
  | _, 0, steps => Nat.le_refl _
  | i, rem + 1, steps => by
    unfold sortedArrayLoop
    split
    · have := sortedArrayLoop_steps_le A (i + 1) rem (steps + 1); omega
    · omega

private theorem sortedArrayLoop_iff (A : Array Fact) :
    ∀ (i rem steps : Nat), i + rem < A.size →
      ((sortedArrayLoop A i rem steps).1 = true ↔
        ∀ j (hj1 : j + 1 < A.size), i ≤ j → j < i + rem → compare A[j] A[j + 1] = .lt)
  | i, 0, _, _ => by
    simp only [sortedArrayLoop, Nat.add_zero, true_iff]
    intro j _ h1 h2; omega
  | i, rem + 1, steps, hlt => by
    unfold sortedArrayLoop
    have hi : i < A.size := by omega
    have hi1 : i + 1 < A.size := by omega
    have hget0 : A.getD i (0, []) = A[i] := by simp [Array.getD_eq_getD_getElem?, hi]
    have hget1 : A.getD (i + 1) (0, []) = A[i + 1] := by simp [Array.getD_eq_getD_getElem?, hi1]
    rw [hget0, hget1]
    by_cases hcmp : compare A[i] A[i + 1] = .lt
    · simp only [hcmp, beq_self_eq_true, ↓reduceIte]
      rw [sortedArrayLoop_iff A (i + 1) rem (steps + 1) (by omega)]
      constructor
      · intro h j hj1 h1 h2
        by_cases he : j = i
        · subst he; exact hcmp
        · exact h j hj1 (by omega) (by omega)
      · intro h j hj1 h1 h2
        exact h j hj1 (by omega) (by omega)
    · have hne : (compare A[i] A[i + 1] == .lt) = false := beq_false_of_ne hcmp
      simp only [hne, Bool.false_eq_true, ↓reduceIte, false_iff]
      intro h
      exact hcmp (h i hi1 (Nat.le_refl i) (by omega))

theorem sortedArrayCounted_steps_le (A : Array Fact) :
    (sortedArrayCounted A).2 ≤ A.size := by
  unfold sortedArrayCounted
  split
  · exact Nat.zero_le _
  · have := sortedArrayLoop_steps_le A 0 (A.size - 1) 0; omega

theorem sortedArrayCounted_iff (A : Array Fact) :
    (sortedArrayCounted A).1 = true ↔ Ordered A.toList := by
  unfold sortedArrayCounted
  by_cases hle : A.size ≤ 1
  · simp only [hle, ↓reduceIte, true_iff]
    apply List.pairwise_iff_getElem.mpr
    intro i j _ hj hij
    simp only [Array.length_toList] at hj
    omega
  · simp only [hle, ↓reduceIte]
    rw [sortedArrayLoop_iff A 0 (A.size - 1) 0 (by omega)]
    unfold Ordered
    rw [List.pairwise_iff_getElem]
    constructor
    · intro hadj i j hi hj hij
      simp only [Array.length_toList] at hi hj
      suffices ∀ d (hd : i + d + 1 < A.size), compare A[i] A[i + d + 1] = .lt by
        have hstep := this (j - i - 1) (by omega)
        have hidx : i + (j - i - 1) + 1 = j := by omega
        simpa [hidx] using hstep
      intro d
      induction d with
      | zero =>
        intro hd
        have := hadj i hd (Nat.zero_le i) (by omega)
        simpa using this
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := hadj (i + d + 1) hd (Nat.zero_le _) (by omega)
        exact TransCmp.lt_trans h1 h2
    · intro hpair j hj1 _ hj
      exact hpair j (j + 1) (by simp; omega) (by simp; omega) (by omega)

/-- Output of `checkTableLoglinearCounted`: Boolean verdict plus exact deterministic
comparison/visit count and join/program work metrics. -/
structure CheckStats where
  ok : Bool
  steps : Nat
  joinCandidates : Nat
  activeRules : Nat
  activeLits : Nat
  deriving Repr

/-- **Deterministic Comparison-Counted Sorted-Table Multi-Way Join & WFS Certificate Checker**.
Validates `(P, db, A)`, checks sortedness of `A` in `≤ A.size` comparisons, evaluates all
safe clauses via binary-search range joins `joinSortedCounted` + point lookups `bsearchFactCounted`,
and verifies the single-rank WFS certificate via `checkSingleCounted`. -/
def checkTableLoglinearCounted (P : Schema) (db : List Fact) (A : Array Fact)
    (status : Array WfsVal) (ranks : Array Nat) : CheckStats :=
  let (isSorted, sortSteps) := sortedArrayCounted A
  if valid P db && isSorted && A.toList.all (fun f => P.arity[f.1]? == some f.2.length) then
    let built := buildSortedProgramCounted P db A
    let (ok, checkSteps) := checkSingleCounted built.prog status ranks
    ⟨ok, sortSteps + built.steps + checkSteps,
      built.joinCandidates, built.activeRules, built.activeLits⟩
  else
    ⟨false, sortSteps, 0, 0, 0⟩

/-- Boolean verdict of the deterministic loglinear sorted-table WFS checker. -/
def checkTableLoglinear (P : Schema) (db : List Fact) (A : Array Fact)
    (status : Array WfsVal) (ranks : Array Nat) : Bool :=
  (checkTableLoglinearCounted P db A status ranks).ok

/-- Three-valued model reported by a sorted table `A` and `WfsVal` status array.
Facts outside `A` are reported false (`(false, true)`). -/
def reportedWfs (A : Array Fact) (status : Array WfsVal) (x : Fact) : Bool × Bool :=
  (extend A.toList false (trueSet status) x, extend A.toList true (falseSet status) x)

/-- Two ground programs with the same atom count and identical rule membership admit
precisely the same `SingleRankCert`s and `InRange` property. -/
theorem singleRankCert_congr_rules {G₁ G₂ : GroundProgram}
    (hn : G₁.numAtoms = G₂.numAtoms) (hr : ∀ r, r ∈ G₁.rules ↔ r ∈ G₂.rules)
    (t f : AtomSet) (k : Nat → Nat) :
    SingleRankCert G₁ t f k ↔ SingleRankCert G₂ t f k := by
  have fwd : ∀ (P Q : GroundProgram), P.numAtoms = Q.numAtoms → (∀ r, r ∈ P.rules ↔ r ∈ Q.rules) →
      SingleRankCert P t f k → SingleRankCert Q t f k := by
    intro P Q hnum hmem c
    refine ⟨⟨fun a h => hnum ▸ c.bounded_t a h, fun a h => hnum ▸ c.bounded_f a h,
      fun a ha => c.disjoint a (hnum ▸ ha), fun a ha => hnum ▸ c.bounded_rank a (hnum ▸ ha),
      fun r h => c.closed_t r ((hmem r).mpr h),
      fun a ht => let ⟨r, h, rest⟩ := c.t_rank a ht; ⟨r, (hmem r).mp h, rest⟩,
      fun a hf r h he => c.f_unfounded a hf r ((hmem r).mpr h) he⟩,
      fun a ha ht hf => let ⟨r, h, rest⟩ := c.u_rank a (hnum ▸ ha) ht hf; ⟨r, (hmem r).mp h, rest⟩⟩
  exact ⟨fwd G₁ G₂ hn hr, fwd G₂ G₁ hn.symm (fun r => (hr r).symm)⟩

theorem inRange_congr_rules {G₁ G₂ : GroundProgram}
    (hn : G₁.numAtoms = G₂.numAtoms) (hr : ∀ r, r ∈ G₁.rules ↔ r ∈ G₂.rules) :
    InRange G₁ ↔ InRange G₂ := by
  constructor
  · intro h r hmem; rw [← hn]; exact h r ((hr r).mpr hmem)
  · intro h r hmem; rw [hn]; exact h r ((hr r).mp hmem)

/-- An explicit domain bound covering all constants in `P`, `db`, and `A`. -/
private def coveringDomain (P : Schema) (db A : List Fact) : Nat :=
  1 + (constants P db ++ A.flatMap Prod.snd).foldl Nat.max 0

private theorem le_foldl_max : ∀ (xs : List Nat) (acc : Nat),
    acc ≤ xs.foldl Nat.max acc ∧ ∀ x ∈ xs, x ≤ xs.foldl Nat.max acc
  | [], acc => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | x :: xs, acc => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := le_foldl_max xs (Nat.max acc x)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 y hy'

private theorem covers_coveringDomain (P : Schema) (db A : List Fact) :
    Covers P db A (coveringDomain P db A) := by
  have h := (le_foldl_max (constants P db ++ A.flatMap Prod.snd) 0).2
  refine ⟨fun x hx => ?_, fun f hf x hx => ?_⟩
  · have := h x (List.mem_append_left _ hx); unfold coveringDomain; omega
  · have := h x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, hx⟩))
    unfold coveringDomain; omega

/-- **Headline Theorem 1 — Exactness (`checkTableLoglinear_iff`)**:
A sorted table `A` and status array `status` admit a rank array accepted by
`checkTableLoglinear` iff `(P, db)` is well-formed, `A` is a strictly sorted typed
closed positive envelope, `status.size = A.size`, and `(A, status)` agrees with the
exact well-founded model of `(P, db)` over EVERY domain `N` covering `(P, db, A)`. -/
theorem checkTableLoglinear_iff (P : Schema) (db : List Fact) (A : Array Fact)
    (status : Array WfsVal) :
    (∃ ranks, checkTableLoglinear P db A status ranks = true) ↔
      WF P db ∧ Ordered A.toList ∧ (∀ f ∈ A.toList, typed P f) ∧ Closed P db A.toList ∧
      status.size = A.size ∧
      ∀ N, Covers P db A.toList N → reportedWfs A status = model P db N := by
  have hsingle (ranks : Array Nat) :
      checkTableLoglinear P db A status ranks = true ↔
      WF P db ∧ Ordered A.toList ∧ (∀ f ∈ A.toList, typed P f) ∧ Closed P db A.toList ∧
      status.size = A.size ∧ ranks.size = A.size ∧
      SingleRankCert (activeProgram P db A.toList) (trueSet status) (falseSet status)
        (fun a => ranks.getD a 0) := by
    unfold checkTableLoglinear checkTableLoglinearCounted
    by_cases hpre : WF P db ∧ Ordered A.toList ∧ ∀ f ∈ A.toList, typed P f
    · have hb : (valid P db && (sortedArrayCounted A).1 &&
          A.toList.all (fun f => P.arity[f.1]? == some f.2.length)) = true := by
        simp only [Bool.and_eq_true, valid_iff, sortedArrayCounted_iff, List.all_eq_true, beq_iff_eq]
        exact ⟨⟨hpre.1, hpre.2.1⟩, hpre.2.2⟩
      simp only [hb, ↓reduceIte]
      rw [checkSingleCounted_iff]
      have hnum : (buildSortedProgramCounted P db A).prog.numAtoms = (activeProgram P db A.toList).numAtoms := by
        simp [buildSortedProgramCounted, activeProgram]
      have hmem := buildSortedProgram_rules_iff hpre.1 hpre.2.1
      rw [inRange_congr_rules hnum hmem, range_iff hpre.1 hpre.2.1.nodup,
          singleRankCert_congr_rules hnum hmem]
      change Closed P db A.toList ∧ status.size = A.size ∧ ranks.size = A.size ∧
        SingleRankCert (activeProgram P db A.toList) (trueSet status) (falseSet status)
          (fun a => ranks.getD a 0) ↔ _
      exact ⟨fun h => ⟨hpre.1, hpre.2.1, hpre.2.2, h⟩, fun h => h.2.2.2⟩
    · have hb : (valid P db && (sortedArrayCounted A).1 &&
          A.toList.all (fun f => P.arity[f.1]? == some f.2.length)) = false := by
        cases h : (valid P db && (sortedArrayCounted A).1 &&
            A.toList.all (fun f => P.arity[f.1]? == some f.2.length)) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, valid_iff, sortedArrayCounted_iff, List.all_eq_true, beq_iff_eq] at h
          exact False.elim (hpre ⟨h.1.1, h.1.2, h.2⟩)
      simp only [hb, Bool.false_eq_true, ↓reduceIte, false_iff]
      rintro ⟨h1, h2, h3, _⟩
      exact hpre ⟨h1, h2, h3⟩
  constructor
  · rintro ⟨ranks, hok⟩
    obtain ⟨hwf, ho, hty, hcl, hsz, _, hcert⟩ := (hsingle ranks).mp hok
    refine ⟨hwf, ho, hty, hcl, hsz, fun N hcov => ?_⟩
    let H := herbrand P N
    have nh : H.Nodup := (ordered_canon _).nodup
    have sub : A.toList ⊆ H := fun x hx => mem_canon.mpr (mem_allFacts.mpr
      ⟨hty x hx, fun y hy => List.mem_range.mpr (hcov.2 x hx y hy)⟩)
    have hfull := full_range hwf hcov.1
    have hlifted := lift_certificate hwf ho.nodup nh sub hcl hcert
    obtain ⟨ht, hf⟩ := (wfsSingleRank_iff hfull _ _).mp ⟨_, hlifted⟩
    funext x
    by_cases hx : x ∈ H
    · have te := ht (number H x)
      have fe := hf (number H x)
      simp only [liftSet, view_get nh _ _ hx] at te fe
      exact Prod.ext
        (te.trans (by simp only [model, extend, show x ∈ herbrand P N from hx, ↓reduceIte]; rfl))
        (fe.trans (by simp only [model, extend, show x ∈ herbrand P N from hx, ↓reduceIte]; rfl))
    · have ha : x ∉ A.toList := fun h => hx (sub h)
      simp [reportedWfs, model, extend, ha, show x ∉ herbrand P N from hx]
  · rintro ⟨hwf, ho, hty, hcl, hsz, hmod⟩
    let N := coveringDomain P db A.toList
    have hcov : Covers P db A.toList N := covers_coveringDomain P db A.toList
    have hmeq := hmod N hcov
    let G := activeProgram P db A.toList
    have hrange : InRange G := (range_iff hwf ho.nodup).mpr hcl
    have hspec := modelRank_spec hrange
    let H := herbrand P N
    have nh : H.Nodup := (ordered_canon _).nodup
    have sub : A.toList ⊆ H := fun x hx => mem_canon.mpr (mem_allFacts.mpr
      ⟨hty x hx, fun y hy => List.mem_range.mpr (hcov.2 x hx y hy)⟩)
    have hfull := full_range hwf hcov.1
    have hlifted := lift_certificate hwf ho.nodup nh sub hcl hspec
    obtain ⟨htH, hfH⟩ := (wfsSingleRank_iff hfull _ _).mp ⟨_, hlifted⟩
    have htEq : trueSet status = wfsT G := by
      funext i
      by_cases hi : i < A.size
      · have hmemA : A[i] ∈ A.toList := Array.getElem_mem_toList hi
        have hmemH : A[i] ∈ H := sub hmemA
        have hnumA : number A.toList A[i] = i := by
          have h1 : A[i] = A.toList[i]'(by simpa using hi) := rfl
          rw [h1]; exact numbered ho.nodup (by simpa using hi)
        have h1 := congrArg Prod.fst (congrFun hmeq A[i])
        have h2 := htH (number H A[i])
        simp only [reportedWfs, model, extend, hmemA, show A[i] ∈ herbrand P N from hmemH,
          ↓reduceIte, hnumA] at h1
        simp only [liftSet, view_get nh _ _ hmemH, extend, hmemA, ↓reduceIte, hnumA] at h2
        exact h1.trans h2.symm
      · have h1 : trueSet status i = false := by
          simp [trueSet, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (show status.size ≤ i by omega)]
        have h2 : wfsT G i = false := Bool.eq_false_iff.mpr fun h =>
          hi (by simpa [G, activeProgram] using wfs_bounded_T G h)
        exact h1.trans h2.symm
    have hfEq : falseSet status = wfsF G := by
      funext i
      by_cases hi : i < A.size
      · have hmemA : A[i] ∈ A.toList := Array.getElem_mem_toList hi
        have hmemH : A[i] ∈ H := sub hmemA
        have hnumA : number A.toList A[i] = i := by
          have h1 : A[i] = A.toList[i]'(by simpa using hi) := rfl
          rw [h1]; exact numbered ho.nodup (by simpa using hi)
        have h1 := congrArg Prod.snd (congrFun hmeq A[i])
        have h2 := hfH (number H A[i])
        simp only [reportedWfs, model, extend, hmemA, show A[i] ∈ herbrand P N from hmemH,
          ↓reduceIte, hnumA] at h1
        simp only [liftSet, view_get nh _ _ hmemH, extend, hmemA, ↓reduceIte, hnumA] at h2
        exact h1.trans h2.symm
      · have h1 : falseSet status i = false := by
          simp [falseSet, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (show status.size ≤ i by omega)]
        have h2 : wfsF G i = false := Bool.eq_false_iff.mpr fun h =>
          hi (by simpa [G, activeProgram] using wfs_bounded_F G h)
        exact h1.trans h2.symm
    let ranks : Array Nat := Array.ofFn fun i : Fin A.size => modelRank G i.val
    refine ⟨ranks, (hsingle ranks).mpr ⟨hwf, ho, hty, hcl, hsz, by simp [ranks], ?_⟩⟩
    rw [htEq, hfEq]
    have hread (a : Nat) (ha : a < G.numAtoms) : ranks.getD a 0 = modelRank G a := by
      have ha' : a < A.size := by simpa [G, activeProgram] using ha
      simp [ranks, Array.getD_eq_getD_getElem?, ha']
    refine ⟨⟨hspec.bounded_t, hspec.bounded_f, hspec.disjoint,
      fun a ha => by rw [hread a ha]; exact hspec.bounded_rank a ha, hspec.closed_t, ?_, ?_⟩, ?_⟩
    · intro a ht
      obtain ⟨r, hr, he, hp, hn⟩ := hspec.t_rank a ht
      refine ⟨r, hr, he, fun b hb => ?_, fun c hc => ?_⟩
      · rw [hread b ((hrange r hr).2.1 b hb), hread a (hspec.bounded_t a ht)]; exact hp b hb
      · rw [hread c ((hrange r hr).2.2 c hc), hread a (hspec.bounded_t a ht)]; exact hn c hc
    · intro a hf r hr he
      rcases hspec.f_unfounded a hf r hr he with ⟨b, hb, fb, hle⟩ | ⟨c, hc, tc, hlt⟩
      · exact Or.inl ⟨b, hb, fb, by
          rw [hread b ((hrange r hr).2.1 b hb), hread a (hspec.bounded_f a hf)]; exact hle⟩
      · exact Or.inr ⟨c, hc, tc, by
          rw [hread c ((hrange r hr).2.2 c hc), hread a (hspec.bounded_f a hf)]; exact hlt⟩
    · intro a ha ht hf
      obtain ⟨r, hr, he, hn, hp⟩ := hspec.u_rank a ha ht hf
      refine ⟨r, hr, he, hn, fun b hb => ?_⟩
      rw [hread b ((hrange r hr).2.1 b hb), hread a ha]; exact hp b hb

/-- **Headline Theorem 2 — Deterministic Loglinear Worst-Case Complexity Bound (`checkTableLoglinear_steps_le`)**:
For EVERY schema `P`, database `db`, table `A`, status array, and rank array (valid or invalid),
the total comparison and scan count is bounded deterministically by
`2 * (P.clauses.length + db.length + A.size + joinCandidates + activeRules + activeLits) * (Nat.log2 A.size + 3)`. -/
theorem checkTableLoglinear_steps_le (P : Schema) (db : List Fact) (A : Array Fact)
    (status : Array WfsVal) (ranks : Array Nat) :
    let res := checkTableLoglinearCounted P db A status ranks
    res.steps ≤ 2 * (P.clauses.length + db.length + A.size + res.joinCandidates +
      res.activeRules + res.activeLits) * (Nat.log2 A.size + 3) := by
  unfold checkTableLoglinearCounted
  dsimp only
  have hsort := sortedArrayCounted_steps_le A
  split
  · dsimp only
    let built := buildSortedProgramCounted P db A
    have hjoin := buildClausesCounted_bound A P.clauses
    let allInsts := db.map (fun f => Instance.mk f [] []) ++ (buildClausesCounted A P.clauses).1
    obtain ⟨hlen, hlit, henc⟩ := encodeInstancesCounted_props A allInsts
    have hchk := checkSingleCounted_steps_le built.prog status ranks
    have hprogN : built.prog.numAtoms = A.size := rfl
    have hprogR : built.prog.rules.length = allInsts.length := hlen
    have hlitLe : literalCount built.prog.rules ≤ built.activeLits := hlit
    -- Combine all four deterministic bounds cleanly via arithmetic.
    let L := Nat.log2 A.size
    have h1 : (sortedArrayCounted A).2 + 2 * A.size ≤ 2 * A.size * (L + 3) := by
      have : 3 * A.size ≤ 2 * A.size * (L + 3) := by
        calc 3 * A.size ≤ 6 * A.size := by omega
          _ = 2 * A.size * 3 := by omega
          _ ≤ 2 * A.size * (L + 3) := Nat.mul_le_mul_left _ (by omega)
      omega
    have h2 : (buildClausesCounted A P.clauses).2.2 ≤
        2 * (P.clauses.length + built.joinCandidates) * (L + 3) := by
      have hm1 : P.clauses.length * (2 * (L + 1)) ≤ 2 * P.clauses.length * (L + 3) := by
        calc P.clauses.length * (2 * (L + 1))
            = 2 * P.clauses.length * (L + 1) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
          _ ≤ 2 * P.clauses.length * (L + 3) := Nat.mul_le_mul_left _ (by omega)
      have hm2 : built.joinCandidates * (2 * L + 3) ≤ 2 * built.joinCandidates * (L + 3) := by
        calc built.joinCandidates * (2 * L + 3)
            ≤ built.joinCandidates * (2 * (L + 3)) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * built.joinCandidates * (L + 3) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
      have hdist : 2 * (P.clauses.length + built.joinCandidates) * (L + 3) =
          2 * P.clauses.length * (L + 3) + 2 * built.joinCandidates * (L + 3) := by
        rw [Nat.mul_add 2, Nat.add_mul]
      have hcandEq : (buildClausesCounted A P.clauses).2.1 = built.joinCandidates := rfl
      have hjoin' : (buildClausesCounted A P.clauses).2.2 ≤
          P.clauses.length * (2 * (L + 1)) + built.joinCandidates * (2 * L + 3) := by
        simpa [L, hcandEq] using hjoin
      omega
    have h3 : (encodeInstancesCounted A allInsts).2.2 + built.activeRules + literalCount built.prog.rules ≤
        2 * (built.activeRules + built.activeLits) * (L + 3) := by
      have hsum : (built.activeRules + built.activeLits) * (L + 2) +
          (built.activeRules + built.activeLits) =
          (built.activeRules + built.activeLits) * (L + 3) :=
        (Nat.mul_succ _ (L + 2)).symm
      have hdoub : (built.activeRules + built.activeLits) * (L + 3) ≤
          2 * (built.activeRules + built.activeLits) * (L + 3) := by
        rw [Nat.mul_assoc]
        calc (built.activeRules + built.activeLits) * (L + 3)
            = 1 * ((built.activeRules + built.activeLits) * (L + 3)) := (Nat.one_mul _).symm
          _ ≤ 2 * ((built.activeRules + built.activeLits) * (L + 3)) := Nat.mul_le_mul_right _ (by omega)
      have hact : built.activeRules = allInsts.length := hlen
      have hlitsEq : built.activeLits = (encodeInstancesCounted A allInsts).2.1 := rfl
      have henc' : (encodeInstancesCounted A allInsts).2.2 ≤
          (built.activeRules + built.activeLits) * (L + 2) := by
        simpa [L, hact, hlitsEq] using henc
      omega
    have htotal : 2 * (P.clauses.length + db.length + A.size + built.joinCandidates +
        built.activeRules + built.activeLits) * (L + 3) =
        2 * (P.clauses.length + built.joinCandidates) * (L + 3) +
        2 * db.length * (L + 3) +
        2 * A.size * (L + 3) +
        2 * (built.activeRules + built.activeLits) * (L + 3) := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul,
          ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
      congr 2; omega
    have hstepsEq : built.steps =
        (buildClausesCounted A P.clauses).2.2 + (encodeInstancesCounted A allInsts).2.2 := rfl
    have hchk' : (checkSingleCounted built.prog status ranks).2 ≤
        2 * A.size + built.activeRules + literalCount built.prog.rules := by
      have hprogR' : built.prog.rules.length = built.activeRules := rfl
      rw [hprogN, hprogR'] at hchk
      exact hchk
    change (sortedArrayCounted A).2 + built.steps + (checkSingleCounted built.prog status ranks).2 ≤
      2 * (P.clauses.length + db.length + A.size + built.joinCandidates +
        built.activeRules + built.activeLits) * (L + 3)
    rw [htotal, hstepsEq]
    omega
  · dsimp only
    calc (sortedArrayCounted A).2
        ≤ A.size := hsort
      _ ≤ 2 * A.size * (Nat.log2 A.size + 3) := by
        calc A.size ≤ 6 * A.size := by omega
          _ = 2 * A.size * 3 := by omega
          _ ≤ 2 * A.size * (Nat.log2 A.size + 3) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2 * (P.clauses.length + db.length + A.size + 0 + 0 + 0) * (Nat.log2 A.size + 3) := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_left
        omega

/-- Data-complexity form of `checkTableLoglinear_steps_le`, separating the schema-dependent
constant `c₂ = 2 * P.clauses.length * (Nat.log2 A.size + 3)` from the data terms. -/
theorem checkTableLoglinear_steps_data_le (P : Schema) (db : List Fact) (A : Array Fact)
    (status : Array WfsVal) (ranks : Array Nat) :
    let res := checkTableLoglinearCounted P db A status ranks
    res.steps ≤ 2 * (db.length + A.size + res.joinCandidates + res.activeRules + res.activeLits) *
      (Nat.log2 A.size + 3) + 2 * P.clauses.length * (Nat.log2 A.size + 3) := by
  have h := checkTableLoglinear_steps_le P db A status ranks
  dsimp only at h ⊢
  have heq : 2 * (P.clauses.length + db.length + A.size +
      (checkTableLoglinearCounted P db A status ranks).joinCandidates +
      (checkTableLoglinearCounted P db A status ranks).activeRules +
      (checkTableLoglinearCounted P db A status ranks).activeLits) * (Nat.log2 A.size + 3) =
      2 * (db.length + A.size +
        (checkTableLoglinearCounted P db A status ranks).joinCandidates +
        (checkTableLoglinearCounted P db A status ranks).activeRules +
        (checkTableLoglinearCounted P db A status ranks).activeLits) * (Nat.log2 A.size + 3) +
      2 * P.clauses.length * (Nat.log2 A.size + 3) := by
    rw [← Nat.add_mul, ← Nat.mul_add]
    congr 2; omega
  omega

/-! ## 7. Headline Theorem 3: Guarded-Complement / Sparse-Negation Extension (`GuardedTableCert`) -/

/-- A rule instance `q` is **guarded below cut `g`** when at least one negative literal `c ∈ q.neg`
lies in `A`, is certified true (`t`), and has rank strictly below the stratum cut `g`. -/
def isGuarded (A : List Fact) (t : AtomSet) (k : Nat → Nat) (g : Nat) (q : Instance) : Prop :=
  ∃ c ∈ q.neg, c ∈ A ∧ t (number A c) = true ∧ k (number A c) < g

/-- **Guarded Closure**: every rule instance whose positive premises lie in `A` EITHER has its
head in `A` OR is already blocked by a certified true guard of rank `< g`. -/
def GuardedClosed (P : Schema) (db A : List Fact) (t : AtomSet) (k : Nat → Nat) (g : Nat) : Prop :=
  ∀ q ∈ instances P db A, q.head ∈ A ∨ isGuarded A t k g q

/-- **Below-Cut Positive Closure**: no clause can derive a false atom `h ∈ F_A` strictly below
the stratum cut `g` using a positive premise outside `A`. Holds trivially when `g = 0`,
when all atoms `< g` are true (e.g., EDB / positive-stratum guards), or when false atoms
below `g` belong to EDB relations. -/
def CutClosed (P : Schema) (A : List Fact) (f : AtomSet) (k : Nat → Nat) (g : Nat) : Prop :=
  ∀ c ∈ P.clauses, ∀ e : Nat → Nat,
    let h := ground c.head e
    h ∈ A → f (number A h) = true → k (number A h) < g →
    ∀ b ∈ c.pos, ground b e ∈ A

/-- Active program restricted to instances whose head lies in the guarded table `A`. -/
def guardedActiveProgram (P : Schema) (db A : List Fact) : GroundProgram :=
  ⟨A.length, ((instances P db A).filter fun q => decide (q.head ∈ A)).map (encode (number A) A.length)⟩

/-- **Guarded-Complement Table Certificate (`GuardedTableCert`)**:
Certifies a sparse active table `A` (which may omit large false complement sets such as
denied pairs in `allow(X,Y) :- user(X), item(Y), not locked(Y)`) at stratum cut `g`. -/
structure GuardedTableCert (P : Schema) (db : List Fact) (A : Array Fact)
    (t f : AtomSet) (k : Nat → Nat) (g : Nat) : Prop where
  wf : WF P db
  ordered : Ordered A.toList
  typed_A : ∀ x ∈ A.toList, typed P x
  cut_le : g ≤ A.size
  guarded_closed : GuardedClosed P db A.toList t k g
  cut_closed : CutClosed P A.toList f k g
  core : SingleRankCert (guardedActiveProgram P db A.toList) t f k
  t_rank_cut : ∀ x ∈ A.toList, t (number A.toList x) = true →
    ∃ q ∈ instances P db A.toList, q.head = x ∧
      (∀ b ∈ q.pos, t (number A.toList b) = true ∧ k (number A.toList b) < k (number A.toList x)) ∧
      (∀ c ∈ q.neg,
        (c ∈ A.toList → f (number A.toList c) = true ∧ k (number A.toList c) < k (number A.toList x)) ∧
        (c ∉ A.toList → g ≤ k (number A.toList x)))

/-- Rank lifting inserting all omitted facts `H \ A` at the stratum cut `g`:
- facts in `A` with rank `< g` retain their rank `< g` (guards stay strictly below `H \ A`);
- omitted facts `H \ A` receive rank `g`;
- facts in `A` with rank `≥ g` shift up by `+ 1` (atoms depending negatively on `H \ A` sit strictly above `H \ A`). -/
def liftRankAt (A H : List Fact) (g : Nat) (k : Nat → Nat) : Nat → Nat :=
  if A.length < H.length then
    view H g (extend A g (fun i => if k i < g then k i else k i + 1))
  else
    view H 0 (extend A 0 k)

private theorem liftRankAt_mono_lt {g : Nat} {k : Nat → Nat}
    {i j : Nat} (hlt : k i < k j) :
    (if k i < g then k i else k i + 1) < (if k j < g then k j else k j + 1) := by
  split <;> split <;> omega

private theorem liftRankAt_mono_le {g : Nat} {k : Nat → Nat}
    {i j : Nat} (hle : k i ≤ k j) :
    (if k i < g then k i else k i + 1) ≤ (if k j < g then k j else k j + 1) := by
  split <;> split <;> omega

private theorem grow_sub {A B : List Fact} (nd : A.Nodup) (sub : A ⊆ B)
    {f : Fact} (hf : f ∈ B) (ha : f ∉ A) : A.length < B.length :=
  (List.nodup_cons.mpr ⟨ha, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hf, sub⟩)

private theorem neg_mem_enc {A : List Fact} (nd : A.Nodup) {r : Instance} {f : Fact}
    (hf : f ∈ r.neg) (ha : f ∈ A) : number A f ∈ (encode (number A) A.length r).neg :=
  List.mem_filter.mpr ⟨List.mem_map_of_mem hf, decide_eq_true ((lt_iff nd f).mpr ha)⟩

private theorem neg_cases_enc {A : List Fact} (nd : A.Nodup) {r : Instance} {i : Nat}
    (hi : i ∈ (encode (number A) A.length r).neg) :
    ∃ f ∈ r.neg, f ∈ A ∧ number A f = i := by
  obtain ⟨hm, hlt⟩ := List.mem_filter.mp hi
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  exact ⟨f, hf, (lt_iff nd f).mp (of_decide_eq_true hlt), rfl⟩

/-- **Guarded Certificate Lifting Theorem (`lift_guarded_certificate`)**:
Any `GuardedTableCert` on a sparse guarded table `A ⊆ H` lifts directly to a full
`SingleRankCert` on `activeProgram P db H` where every fact in `H \ A` is FALSE. -/
theorem lift_guarded_certificate {P : Schema} {db : List Fact} {A : Array Fact}
    {H : List Fact} {t f : AtomSet} {k : Nat → Nat} {g : Nat}
    (cert : GuardedTableCert P db A t f k g)
    (nh : H.Nodup) (sub : A.toList ⊆ H) :
    SingleRankCert (activeProgram P db H)
      (liftSet A.toList H false t) (liftSet A.toList H true f)
      (liftRankAt A.toList H g k) := by
  let AL := A.toList
  have na : AL.Nodup := cert.ordered.nodup
  have wf := cert.wf
  have c := cert.core
  let T := liftSet AL H false t
  let F := liftSet AL H true f
  let K := liftRankAt AL H g k
  have hlen_le : AL.length ≤ H.length := na.length_le_of_subset sub
  have te (x : Fact) (hx : x ∈ AL) : T (number H x) = t (number AL x) := by
    simp only [T, liftSet, view_get nh _ _ (sub hx), extend, ite_eq_left hx]
  have fe (x : Fact) (hx : x ∈ AL) : F (number H x) = f (number AL x) := by
    simp only [F, liftSet, view_get nh _ _ (sub hx), extend, ite_eq_left hx]
  have ke_lt (x : Fact) (hx : x ∈ AL) (hstrict : AL.length < H.length) :
      K (number H x) = if k (number AL x) < g then k (number AL x) else k (number AL x) + 1 := by
    simp only [K, liftRankAt, hstrict, ↓reduceIte, view_get nh _ _ (sub hx), extend, ite_eq_left hx]
  have ke_eq (x : Fact) (hx : x ∈ AL) (hnot : ¬ AL.length < H.length) :
      K (number H x) = k (number AL x) := by
    simp only [K, liftRankAt, hnot, ↓reduceIte, view_get nh _ _ (sub hx), extend, ite_eq_left hx]
  have k_lt_pres (x y : Fact) (hx : x ∈ AL) (hy : y ∈ AL)
      (hlt : k (number AL x) < k (number AL y)) : K (number H x) < K (number H y) := by
    by_cases hs : AL.length < H.length
    · rw [ke_lt x hx hs, ke_lt y hy hs]; exact liftRankAt_mono_lt hlt
    · rw [ke_eq x hx hs, ke_eq y hy hs]; exact hlt
  have k_le_pres (x y : Fact) (hx : x ∈ AL) (hy : y ∈ AL)
      (hle : k (number AL x) ≤ k (number AL y)) : K (number H x) ≤ K (number H y) := by
    by_cases hs : AL.length < H.length
    · rw [ke_lt x hx hs, ke_lt y hy hs]; exact liftRankAt_mono_le hle
    · rw [ke_eq x hx hs, ke_eq y hy hs]; exact hle
  have outside (x : Fact) (hx : x ∈ H) (ha : x ∉ AL) :
      T (number H x) = false ∧ F (number H x) = true ∧ K (number H x) = g ∧ AL.length < H.length := by
    have hstrict := grow_sub na sub hx ha
    refine ⟨?_, ?_, ?_, hstrict⟩
    · simp only [T, liftSet, view_get nh _ _ hx, extend, ite_eq_right ha]
    · simp only [F, liftSet, view_get nh _ _ hx, extend, ite_eq_right ha]
    · simp only [K, liftRankAt, hstrict, ↓reduceIte, view_get nh _ _ hx, extend, ite_eq_right ha]
  have bt (i : Nat) (hi : T i = true) : i < H.length := by
    by_cases h : i < H.length
    · exact h
    · simp [T, liftSet, view, h] at hi
  have bf (i : Nat) (hi : F i = true) : i < H.length := by
    by_cases h : i < H.length
    · exact h
    · simp [F, liftSet, view, h] at hi
  have reprA (i : Nat) (hi : i < H.length) (hs : T i = true ∨ F i = false) :
      ∃ x ∈ AL, number H x = i := by
    have he := numbered nh hi
    refine ⟨H[i], ?_, he⟩
    apply Classical.byContradiction; intro ha
    have h := outside _ (List.getElem_mem hi) ha
    rw [he] at h; grind
  have encMem {q : Instance} (hq : q ∈ instances P db AL) (hh : q.head ∈ AL) :
      encode (number AL) AL.length q ∈ (guardedActiveProgram P db AL).rules :=
    List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true hh⟩, rfl⟩
  have hm {q : Instance} (hq : q ∈ instances P db AL) := instances_mono wf sub hq
  change SingleRankCert _ T F K
  refine ⟨⟨bt, bf, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- disjoint
    intro i hi h
    obtain ⟨x, hx, rfl⟩ := reprA i hi (.inl h.1)
    rw [te x hx, fe x hx] at h
    exact c.disjoint _ ((lt_iff na _).mpr hx) h
  · -- bounded_rank
    intro i hi
    change i < H.length at hi
    change K i < H.length
    unfold K liftRankAt
    by_cases hs : AL.length < H.length
    · simp only [hs, ↓reduceIte, view, hi, ↓reduceDIte, extend]
      split
      · rename_i hmem
        have hk := c.bounded_rank _ ((lt_iff na _).mpr hmem)
        change k (number AL H[i]) < AL.length at hk
        split <;> omega
      · have hg : g ≤ AL.length := by simpa [AL] using cert.cut_le
        omega
    · simp only [hs, ↓reduceIte, view, hi, ↓reduceDIte, extend]
      split
      · rename_i hmem
        have hk := c.bounded_rank _ ((lt_iff na _).mpr hmem)
        change k (number AL H[i]) < AL.length at hk
        omega
      · omega
  · -- closed_t
    intro r hr hp hn
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    have allPos (x : Fact) (hx : x ∈ q.pos) : x ∈ AL := by
      apply Classical.byContradiction; intro ha
      have h := hp _ (List.mem_map_of_mem hx)
      rw [(outside _ (pos_mem wf hq _ hx) ha).1] at h
      contradiction
    have haq := restrict_instances wf hq allPos
    rcases cert.guarded_closed q haq with hhead | ⟨cg, hcg_neg, hcg_A, hcg_t, _⟩
    · change T (number H q.head) = true
      rw [te _ hhead]
      apply c.closed_t _ (encMem haq hhead)
      · intro i hi
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
        rw [← te x (allPos x hx)]
        exact hp _ (List.mem_map_of_mem hx)
      · intro i hi
        obtain ⟨x, hx, ha, rfl⟩ := neg_cases_enc na hi
        rw [← fe x ha]; exact hn _ (neg_mem_enc nh hx (sub ha))
    · -- Contradiction: `cg ∈ q.neg` is both true (`T_A`) and false (`F_H`)!
      have hfg := hn _ (neg_mem_enc nh hcg_neg (sub hcg_A))
      rw [fe cg hcg_A] at hfg
      exact False.elim (c.disjoint _ ((lt_iff na cg).mpr hcg_A) ⟨hcg_t, hfg⟩)
  · -- t_rank
    intro i hi
    obtain ⟨x, hx, rfl⟩ := reprA i (bt i hi) (.inl hi)
    rw [te x hx] at hi
    obtain ⟨q, hq, hhead, hp, hn⟩ := cert.t_rank_cut x hx hi
    refine ⟨_, List.mem_map_of_mem (hm hq), congrArg (number H) hhead, ?_, ?_⟩
    · intro j hj
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hj
      have hba := pos_mem wf hq b hb
      rw [te b hba]
      exact ⟨(hp b hb).1, k_lt_pres b x hba hx (hp b hb).2⟩
    · intro j hj
      obtain ⟨b, hb, hbh, rfl⟩ := neg_cases_enc nh hj
      by_cases hba : b ∈ AL
      · rw [fe b hba]
        exact ⟨((hn b hb).1 hba).1, k_lt_pres b x hba hx ((hn b hb).1 hba).2⟩
      · obtain ⟨_, hfb, hkb, hstrict⟩ := outside b hbh hba
        have hge : g ≤ k (number AL x) := (hn b hb).2 hba
        have hkx : K (number H x) = k (number AL x) + 1 := by
          rw [ke_lt x hx hstrict]
          have hnot : ¬ (k (number AL x) < g) := by omega
          simp [hnot]
        exact ⟨hfb, by rw [hkb, hkx]; omega⟩
  · -- f_unfounded
    rintro i hi r hr rfl
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    change F (number H q.head) = true at hi
    by_cases allPos : ∀ b ∈ q.pos, b ∈ AL
    · have haq := restrict_instances wf hq allPos
      by_cases hhead : q.head ∈ AL
      · rw [fe _ hhead] at hi
        rcases c.f_unfounded _ hi _ (encMem haq hhead) rfl with ⟨j, hj, fj, hle⟩ | ⟨j, hj, tj, hlt⟩
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hj
          exact Or.inl ⟨number H b, List.mem_map_of_mem hb, by rwa [fe b (allPos b hb)],
            k_le_pres b q.head (allPos b hb) hhead hle⟩
        · obtain ⟨b, hb, hba, rfl⟩ := neg_cases_enc na hj
          exact Or.inr ⟨number H b, neg_mem_enc nh hb (sub hba), by rwa [te b hba],
            k_lt_pres b q.head hba hhead hlt⟩
      · -- Omitted head `q.head ∉ AL` with all positive premises in `AL`: MUST be guarded `< g`!
        rcases cert.guarded_closed q haq with hmem | ⟨cg, hcg_neg, hcg_A, hcg_t, hcg_lt⟩
        · exact absurd hmem hhead
        · have hhH : q.head ∈ H := by
            apply Classical.byContradiction; intro hnH
            have hltH : ¬ (number H q.head < H.length) := by rwa [lt_iff nh]
            exact hltH (bf _ hi)
          obtain ⟨_, _, hkq, hstrict⟩ := outside q.head hhH hhead
          refine Or.inr ⟨number H cg, neg_mem_enc nh hcg_neg (sub hcg_A),
            by rwa [te cg hcg_A], ?_⟩
          change K (number H cg) < K (number H q.head)
          rw [ke_lt cg hcg_A hstrict, hkq]
          split <;> omega
    · -- Some positive premise `b ∈ q.pos` is outside `AL`!
      obtain ⟨b, hb⟩ := Classical.not_forall.mp allPos
      obtain ⟨hb, hba⟩ := Classical.not_imp.mp hb
      obtain ⟨_, hfb, hkb, hstrict⟩ := outside b (pos_mem wf hq b hb) hba
      refine Or.inl ⟨number H b, List.mem_map_of_mem hb, hfb, ?_⟩
      change K (number H b) ≤ K (number H q.head)
      by_cases hhead : q.head ∈ AL
      · -- Head is in `AL` and false (`F_A`). By `cut_closed`, its rank must be `≥ g`!
        rw [fe _ hhead] at hi
        have hge : g ≤ k (number AL q.head) := by
          apply Classical.byContradiction; intro hltg
          have hltg' : k (number AL q.head) < g := by omega
          rcases (mem_instances_iff wf q).mp hq with ⟨_, _, rfl⟩ | ⟨cl, hcl, e, _, rfl⟩
          · cases hb
          · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
            exact hba (cert.cut_closed cl hcl e hhead hi hltg' a ha)
        rw [hkb, ke_lt q.head hhead hstrict]
        split <;> omega
      · -- Head is ALSO outside `AL`: both have rank `g`!
        have hhH : q.head ∈ H := by
          apply Classical.byContradiction; intro hnH
          have hltH : ¬ (number H q.head < H.length) := by rwa [lt_iff nh]
          exact hltH (bf _ hi)
        obtain ⟨_, _, hkq, _⟩ := outside q.head hhH hhead
        rw [hkb, hkq]; exact Nat.le_refl _
  · -- u_rank
    intro i hi ti fi
    obtain ⟨x, hx, rfl⟩ := reprA i hi (.inr fi)
    rw [te x hx] at ti
    rw [fe x hx] at fi
    obtain ⟨r, hr, heq, hn, hp⟩ := c.u_rank _ ((lt_iff na _).mpr hx) ti fi
    obtain ⟨q, hqf, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hq, hhead_dec⟩ := List.mem_filter.mp hqf
    have hhead : q.head ∈ AL := of_decide_eq_true hhead_dec
    have he := injective na hhead hx heq
    refine ⟨_, List.mem_map_of_mem (hm hq), congrArg (number H) he, ?_, ?_⟩
    · intro j hj
      obtain ⟨b, hb, hbh, rfl⟩ := neg_cases_enc nh hj
      by_cases hba : b ∈ AL
      · rw [te b hba]; exact hn _ (neg_mem_enc na hb hba)
      · exact (outside b hbh hba).1
    · intro j hj
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hj
      have hba := pos_mem wf hq b hb
      rw [fe b hba]
      exact ⟨(hp _ (List.mem_map_of_mem hb)).1, k_lt_pres b x hba hx (hp _ (List.mem_map_of_mem hb)).2⟩

/-- Three-valued interpretation reported by `(A, t, f)`. -/
def reportedSet (A : Array Fact) (t f : AtomSet) (x : Fact) : Bool × Bool :=
  (extend A.toList false t x, extend A.toList true f x)

/-- **Headline Theorem 3A — Guarded-Complement Exact Soundness (`guardedTableCert_sound`)**:
Any `GuardedTableCert` agrees with the exact well-founded model `model P db N` over EVERY
covering domain `N`, and every fact in `herbrand P N \ A` is FALSE in `model P db N`. -/
theorem guardedTableCert_sound {P : Schema} {db : List Fact} {A : Array Fact}
    {t f : AtomSet} {k : Nat → Nat} {g N : Nat}
    (cert : GuardedTableCert P db A t f k g) (hcov : Covers P db A.toList N) :
    A.toList ⊆ herbrand P N ∧
    reportedSet A t f = model P db N ∧
    ∀ x ∈ herbrand P N, x ∉ A.toList → model P db N x = (false, true) := by
  let H := herbrand P N
  have nh : H.Nodup := (ordered_canon _).nodup
  have sub : A.toList ⊆ H := fun x hx => mem_canon.mpr (mem_allFacts.mpr
    ⟨cert.typed_A x hx, fun y hy => List.mem_range.mpr (hcov.2 x hx y hy)⟩)
  have hfull := full_range cert.wf hcov.1
  have hlifted := lift_guarded_certificate cert nh sub
  obtain ⟨ht, hf⟩ := (wfsSingleRank_iff hfull _ _).mp ⟨_, hlifted⟩
  have hmod : reportedSet A t f = model P db N := by
    funext x
    by_cases hx : x ∈ H
    · have te := ht (number H x)
      have fe := hf (number H x)
      simp only [liftSet, view_get nh _ _ hx] at te fe
      exact Prod.ext
        (te.trans (by simp only [model, extend, show x ∈ herbrand P N from hx, ↓reduceIte]; rfl))
        (fe.trans (by simp only [model, extend, show x ∈ herbrand P N from hx, ↓reduceIte]; rfl))
    · have ha : x ∉ A.toList := fun h => hx (sub h)
      simp [reportedSet, model, extend, ha, show x ∉ herbrand P N from hx]
  refine ⟨sub, hmod, fun x _ hna => ?_⟩
  rw [← hmod]
  simp [reportedSet, extend, hna]

/-- **Headline Theorem 3B — Guarded-Complement Exact Characterization (`guardedTableCert_exact`)**:
Over any domain `N` covering `(P, db)`, a three-valued interpretation `s` equals `model P db N`
iff there exists a certified guarded table `(A, t, f, k, g)` covering `N` and reporting `s`
(generalizing standard closed envelopes at `g = 0` to sparse guarded tables at `g > 0`). -/
theorem guardedTableCert_exact {P : Schema} {db : List Fact} {N : Nat}
    (wf : WF P db) (hc : ∀ x ∈ constants P db, x < N) (s : Fact → Bool × Bool) :
    (∃ A t f k g, GuardedTableCert P db A t f k g ∧ Covers P db A.toList N ∧
      reportedSet A t f = s) ↔ s = model P db N := by
  constructor
  · rintro ⟨A, t, f, k, g, cert, hcov, rfl⟩
    exact (guardedTableCert_sound cert hcov).2.1
  · rintro rfl
    have hleast := envelope_least wf
    let AL := envelope P db
    let A := AL.toArray
    have hEq : A.toList = AL := by simp [A]
    have hrange : InRange (activeProgram P db AL) := (range_iff wf hleast.ordered.nodup).mpr hleast.closed
    have hspec := modelRank_spec hrange
    have hfilt : (instances P db AL).filter (fun q => decide (q.head ∈ AL)) = instances P db AL :=
      List.filter_eq_self.mpr fun q hq => decide_eq_true (hleast.closed q hq)
    have hprog : guardedActiveProgram P db A.toList = activeProgram P db AL := by
      simp [guardedActiveProgram, activeProgram, hEq, hfilt]
    have hcert : GuardedTableCert P db A (wfsT (activeProgram P db AL))
        (wfsF (activeProgram P db AL)) (modelRank (activeProgram P db AL)) 0 := by
      refine ⟨wf, by rw [hEq]; exact hleast.ordered,
        fun x hx => (hleast.within.2 x (by rwa [hEq] at hx)).1,
        Nat.zero_le _,
        fun q hq => Or.inl (by rw [hEq]; exact hleast.closed q (by rwa [hEq] at hq)),
        fun _ _ _ _ _ hlt => by omega,
        by rw [hprog]; exact hspec, ?_⟩
      intro x hx ht
      rw [hEq] at hx ht
      obtain ⟨r, hr, heq, hp, hn⟩ := hspec.t_rank _ ht
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      have hhead : q.head = x := injective hleast.ordered.nodup (hleast.closed q hq) hx heq
      refine ⟨q, by rw [hEq]; exact hq, hhead, ?_, ?_⟩
      · intro b hb
        rw [hEq]
        exact hp (number AL b) (List.mem_map_of_mem hb)
      · intro c hcn
        refine ⟨fun hcA => ?_, fun _ => Nat.zero_le _⟩
        rw [hEq] at hcA ⊢
        exact hn (number AL c) (neg_mem_enc hleast.ordered.nodup hcn hcA)
    have hcov : Covers P db A.toList N := by rw [hEq]; exact least_covers hleast hc
    exact ⟨A, _, _, _, 0, hcert, hcov, (guardedTableCert_sound hcert hcov).2.1⟩

/-! ## 8. Concrete `N`-User Sparse-Complement Separation (`O(N)` vs `Ω(N²)`) -/

/-- Access-control schema:
- `0 = user` (arity 1)
- `1 = item` (arity 1)
- `2 = locked` (arity 1)
- `3 = allow` (arity 2)
Rule: `allow(X, Y) :- user(X), item(Y), not locked(Y)`. -/
def accessSchema : Schema where
  arity := [1, 1, 1, 2]
  clauses := [⟨⟨3, [.var 0, .var 1]⟩,
               [⟨0, [.var 0]⟩, ⟨1, [.var 1]⟩],
               [⟨2, [.var 1]⟩]⟩]

/-- `N`-user, `N`-item database with `N - 1` locked items (`locked(1..N-1)`), size `3N - 1`. -/
def accessDb (N : Nat) : List Fact :=
  (List.range N).map (fun x => (0, [x])) ++
  (List.range N).map (fun y => (1, [y])) ++
  (List.range (N - 1)).map (fun y => (2, [y + 1]))

/-- Sparse guarded table of size `4N - 1`: stores `user(0..N-1)`, `item(0..N-1)`,
`locked(1..N-1)`, and ONLY the `N` permitted facts `allow(0..N-1, 0)`. -/
def sparseAccessList (N : Nat) : List Fact :=
  accessDb N ++ (List.range N).map (fun x => (3, [x, 0]))

def sparseAccessTable (N : Nat) : Array Fact := (sparseAccessList N).toArray

private theorem range_ordered (rel : Nat) (n offset : Nat) :
    Ordered ((List.range n).map fun i => (rel, [i + offset])) := by
  rw [Ordered, List.pairwise_map]
  refine List.Pairwise.imp (fun {a b} hab => ?_) List.pairwise_lt_range
  change (compare rel rel).then (compare [a + offset] [b + offset]) = .lt
  simp only [compare_self]
  simp only [compare, Ord.compare, List.compareLex, compareOfLessAndEq]
  have hlt : a + offset < b + offset := by omega
  simp [hlt]

private theorem range_allow0_ordered (n : Nat) :
    Ordered ((List.range n).map fun i => (3, [i, 0])) := by
  rw [Ordered, List.pairwise_map]
  refine List.Pairwise.imp (fun {a b} hab => ?_) List.pairwise_lt_range
  change (compare (3 : Nat) 3).then (compare [a, 0] [b, 0]) = .lt
  simp only [compare_self]
  simp only [compare, Ord.compare, List.compareLex, compareOfLessAndEq]
  simp [hab]

private theorem rel_lt_fact {r₁ r₂ : Nat} {xs ys : List Nat} (h : r₁ < r₂) :
    compare (r₁, xs) (r₂, ys) = .lt := by
  change (compare r₁ r₂).then (compare xs ys) = .lt
  have hc : compare r₁ r₂ = .lt := by simp [compare, Ord.compare, compareOfLessAndEq, h]
  simp [hc]

theorem sparseAccessTable_ordered (N : Nat) : Ordered (sparseAccessTable N).toList := by
  have h1 : Ordered ((List.range N).map fun x => (0, [x])) := by
    simpa using range_ordered 0 N 0
  have h2 : Ordered ((List.range N).map fun y => (1, [y])) := by
    simpa using range_ordered 1 N 0
  have h3 : Ordered ((List.range (N - 1)).map fun y => (2, [y + 1])) :=
    range_ordered 2 (N - 1) 1
  have h4 : Ordered ((List.range N).map fun x => (3, [x, 0])) := range_allow0_ordered N
  have ha : Ordered (((List.range N).map fun x => (0, [x])) ++
      ((List.range N).map fun y => (1, [y]))) := by
    rw [Ordered, List.pairwise_append]
    refine ⟨h1, h2, fun a ha b hb => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    exact rel_lt_fact (by decide)
  have hb : Ordered (accessDb N) := by
    rw [accessDb, Ordered, List.pairwise_append]
    refine ⟨ha, h3, fun a ha' b hb' => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb'
    rcases List.mem_append.mp ha' with h | h <;>
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
        exact rel_lt_fact (by decide)
  change Ordered (sparseAccessList N)
  rw [sparseAccessList, Ordered, List.pairwise_append]
  refine ⟨hb, h4, fun a ha' b hb' => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb'
  rcases List.mem_append.mp ha' with ha'' | h
  · rcases List.mem_append.mp ha'' with h | h <;>
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
        exact rel_lt_fact (by decide)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact rel_lt_fact (by decide)

/-- **Concrete `N`-User Sparse-Complement Separation Theorem (`sparse_complement_separation`)**:
For EVERY `N ≥ 1` on `allow(X,Y) :- user(X), item(Y), not locked(Y)`:
1. The database has linear size `|db| = 3N - 1`.
2. The sparse guarded table `sparseAccessTable N` has linear size **`4N - 1 = O(N)`**.
3. EVERY standard positive-envelope table `B` (`Closed accessSchema (accessDb N) B`, `B.Nodup`)
   MUST materialize all `N²` pairs `allow(x, y)`, forcing **`B.length ≥ N * N + 3 * N - 1 = Ω(N²)`**.
4. Yet `sparseAccessTable N` admits an exact `GuardedTableCert` at stratum cut `g = 1`
   agreeing with `model accessSchema (accessDb N) M` for EVERY domain `M ≥ N`. -/
theorem sparse_complement_separation (N : Nat) (hN : 1 ≤ N) :
    (accessDb N).length = 3 * N - 1 ∧
    (sparseAccessTable N).size = 4 * N - 1 ∧
    (∀ B : List Fact, B.Nodup → Closed accessSchema (accessDb N) B →
      N * N + 3 * N - 1 ≤ B.length) ∧
    (∃ t f k, GuardedTableCert accessSchema (accessDb N) (sparseAccessTable N) t f k 1 ∧
      ∀ M, N ≤ M → reportedSet (sparseAccessTable N) t f = model accessSchema (accessDb N) M) := by
  have hdbLen : (accessDb N).length = 3 * N - 1 := by
    simp [accessDb]; omega
  have hspLen : (sparseAccessTable N).size = 4 * N - 1 := by
    simp [sparseAccessTable, sparseAccessList, hdbLen]; omega
  have hwf : WF accessSchema (accessDb N) := by
    refine ⟨fun f hf => ?_, fun c hc => ?_⟩
    · simp only [accessDb, List.mem_append, List.mem_map, List.mem_range] at hf
      rcases hf with (⟨x, _, rfl⟩ | ⟨y, _, rfl⟩) | ⟨y, _, rfl⟩ <;> rfl
    · simp only [accessSchema, List.mem_singleton] at hc
      subst hc
      refine ⟨fun v hv => ?_, fun a ha => ?_⟩
      · simp only [used, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
        rcases hv with (h | h) | h <;> cases h <;> simp
      · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
        rcases ha with (rfl | rfl | rfl) | rfl <;> rfl
  -- Part 3: Quadratic lower bound `Ω(N²)` on EVERY standard positive envelope `B`.
  have hquad : ∀ B : List Fact, B.Nodup → Closed accessSchema (accessDb N) B →
      N * N + 3 * N - 1 ≤ B.length := by
    intro B hndB hclB
    let allAllow : List Fact := (List.range N).flatMap fun x =>
      (List.range N).map fun y => (3, [x, y])
    let required : List Fact := accessDb N ++ allAllow
    have hndDb : (accessDb N).Nodup := by
      have hord := sparseAccessTable_ordered N
      change Ordered (accessDb N ++ (List.range N).map fun x => (3, [x, 0])) at hord
      exact Ordered.nodup (List.pairwise_append.mp hord).1
    have hndAllow : allAllow.Nodup := by
      have haux : ∀ (xs : List Nat), xs.Nodup →
          (xs.flatMap fun x => (List.range N).map fun y => (3, [x, y])).Nodup := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons x xs ih =>
          rw [List.nodup_cons] at hxs
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨List.pairwise_map.mpr (List.Pairwise.imp (fun {a b} hne hEq => by
              injection hEq with _ h2; injection h2 with _ h3; injection h3 with hab _; exact hne hab)
              List.nodup_range),
            ih hxs.2, fun a ha b hb hEq => ?_⟩
          rw [hEq] at ha
          obtain ⟨y₁, _, h1⟩ := List.mem_map.mp ha
          obtain ⟨x', hx', hb'⟩ := List.mem_flatMap.mp hb
          obtain ⟨y₂, _, h2⟩ := List.mem_map.mp hb'
          rw [← h2] at h1
          injection h1 with _ h3; injection h3 with hxEq _
          exact hxs.1 (hxEq ▸ hx')
      exact haux (List.range N) List.nodup_range
    have hndReq : required.Nodup := by
      rw [List.nodup_append]
      refine ⟨hndDb, hndAllow, fun a ha b hb hEq => ?_⟩
      rw [hEq] at ha
      obtain ⟨_, _, h3⟩ := List.mem_flatMap.mp hb
      obtain ⟨_, _, h3'⟩ := List.mem_map.mp h3
      simp only [accessDb, List.mem_append, List.mem_map] at ha
      rcases ha with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> (rw [← h] at h3'; cases h3')
    have hsub : required ⊆ B := by
      intro f hf
      rcases List.mem_append.mp hf with hdb | hall
      · exact hclB ⟨f, [], []⟩ ((mem_instances_iff hwf _).mpr (Or.inl ⟨f, hdb, rfl⟩))
      · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hall
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
        have hxB : (0, [x]) ∈ B := hclB ⟨(0, [x]), [], []⟩
          ((mem_instances_iff hwf _).mpr (Or.inl ⟨_, List.mem_append_left _
            (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)), rfl⟩))
        have hyB : (1, [y]) ∈ B := hclB ⟨(1, [y]), [], []⟩
          ((mem_instances_iff hwf _).mpr (Or.inl ⟨_, List.mem_append_left _
            (List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, rfl⟩)), rfl⟩))
        let cl : Clause := ⟨⟨3, [.var 0, .var 1]⟩, [⟨0, [.var 0]⟩, ⟨1, [.var 1]⟩], [⟨2, [.var 1]⟩]⟩
        let e : Nat → Nat := fun v => if v = 0 then x else y
        have hinst : cl.instantiate e ∈ instances accessSchema (accessDb N) B := by
          refine (mem_instances_iff hwf _).mpr (Or.inr ⟨cl, by simp [accessSchema, cl], e, ?_, rfl⟩)
          intro b hb
          simp only [cl, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · simpa [ground, Term.eval, e] using hxB
          · simpa [ground, Term.eval, e] using hyB
        simpa [Clause.instantiate, cl, ground, Term.eval, e] using hclB _ hinst
    have hreqLen : required.length = N * N + 3 * N - 1 := by
      have haLen : allAllow.length = N * N := by
        simp [allAllow, List.length_flatMap, List.map_const', List.sum_replicate_nat]
      simp [required, haLen, hdbLen]; omega
    rw [← hreqLen]
    exact hndReq.length_le_of_subset hsub
  -- Part 4: Exact `GuardedTableCert` at cut `g = 1` on `sparseAccessTable N`!
  let AL := sparseAccessList N
  have hOrd := sparseAccessTable_ordered N
  have hndA : AL.Nodup := hOrd.nodup
  -- All facts in `sparseAccessTable N` are TRUE: EDB facts at rank `0`, `allow(x, 0)` at rank `1`!
  let t : AtomSet := fun i => decide (i < AL.length)
  let f : AtomSet := fun _ => false
  let k : Nat → Nat := fun i => if i < (accessDb N).length then 0 else 1
  have hdb_lt_len : ∀ x ∈ accessDb N, number AL x < (accessDb N).length := by
    have hidxApp : ∀ (xs ys : List Fact) (x : Fact), x ∈ xs → (xs ++ ys).idxOf x = xs.idxOf x := by
      intro xs ys x hx
      induction xs with
      | nil => cases hx
      | cons a xs ih =>
        simp only [List.cons_append, List.idxOf_cons]
        by_cases hax : a = x
        · simp [hax]
        · have hne : (a == x) = false := beq_false_of_ne hax
          have hmem' : x ∈ xs := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
          simp [hne, ih hmem']
    intro x hx
    rw [number_eq hndA]
    have heq : AL.idxOf x = (accessDb N).idxOf x := hidxApp (accessDb N) _ x hx
    rw [heq]
    exact List.idxOf_lt_length_iff.mpr hx
  have hallow_ge_len : ∀ x, x < N →
      (accessDb N).length ≤ number AL (3, [x, 0]) ∧ number AL (3, [x, 0]) < AL.length := by
    intro x hx
    have hmem : (3, [x, 0]) ∈ AL :=
      List.mem_append_right _ (List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩)
    have hlt := (lt_iff hndA _).mpr hmem
    refine ⟨?_, hlt⟩
    apply Classical.byContradiction; intro hltDb
    have hidxDb : number AL (3, [x, 0]) < (accessDb N).length := by omega
    have hget : AL[number AL (3, [x, 0])] = (3, [x, 0]) := by
      simp only [number_eq hndA]
      exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
    have hmemDb : (3, [x, 0]) ∈ accessDb N := by
      have happ : AL[number AL (3, [x, 0])] = (accessDb N)[number AL (3, [x, 0])] :=
        List.getElem_append_left hidxDb
      rw [hget] at happ
      exact happ ▸ List.getElem_mem hidxDb
    simp only [accessDb, List.mem_append, List.mem_map] at hmemDb
    rcases hmemDb with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h
  have hinst_class : ∀ q ∈ instances accessSchema (accessDb N) AL,
      (∃ x ∈ accessDb N, q = ⟨x, [], []⟩) ∨
      (∃ x y, x < N ∧ y < N ∧ q = ⟨(3, [x, y]), [(0, [x]), (1, [y])], [(2, [y])]⟩) := by
    intro q hq
    rcases (mem_instances_iff hwf q).mp hq with ⟨x, hx, rfl⟩ | ⟨cl, hcl, e, hp, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · simp only [accessSchema, List.mem_singleton] at hcl; subst hcl
      have h0 := hp ⟨0, [.var 0]⟩ (by simp)
      have h1 := hp ⟨1, [.var 1]⟩ (by simp)
      have hx : e 0 < N := by
        simp only [ground, List.map_cons, List.map_nil, Term.eval, AL, sparseAccessList,
          accessDb, List.mem_append, List.mem_map, List.mem_range] at h0
        rcases h0 with ((⟨a, ha, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩
        · injection h with _ h2; injection h2 with h3 _; omega
        · cases h
        · cases h
        · cases h
      have hy : e 1 < N := by
        simp only [ground, List.map_cons, List.map_nil, Term.eval, AL, sparseAccessList,
          accessDb, List.mem_append, List.mem_map, List.mem_range] at h1
        rcases h1 with ((⟨_, _, h⟩ | ⟨a, ha, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩
        · cases h
        · injection h with _ h2; injection h2 with h3 _; omega
        · cases h
        · cases h
      exact Or.inr ⟨e 0, e 1, hx, hy, rfl⟩
  have hcert : GuardedTableCert accessSchema (accessDb N) (sparseAccessTable N) t f k 1 := by
    have hAL_eq : (sparseAccessTable N).toList = AL := rfl
    have hAL_ge2 : 2 ≤ AL.length := by
      have : AL.length = 4 * N - 1 := by simpa [sparseAccessTable] using hspLen
      omega
    refine ⟨hwf, hOrd, ?_, by omega, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [hAL_eq, AL, sparseAccessList, accessDb, List.mem_append, List.mem_map] at hx
      rcases hx with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
    · -- guarded_closed at cut g = 1
      intro q hq
      rcases hinst_class q hq with ⟨x, hx, rfl⟩ | ⟨x, y, hx, hy, rfl⟩
      · exact Or.inl (List.mem_append_left _ hx)
      · by_cases hy0 : y = 0
        · subst hy0
          exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩))
        · right
          have hlockDb : (2, [y]) ∈ accessDb N :=
            List.mem_append_right _ (List.mem_map.mpr ⟨y - 1, List.mem_range.mpr (by omega),
              by congr 1; simp; omega⟩)
          have hlockA : (2, [y]) ∈ AL := List.mem_append_left _ hlockDb
          have hltDb := hdb_lt_len (2, [y]) hlockDb
          refine ⟨(2, [y]), by simp, hlockA, ?_, ?_⟩
          · change t (number AL (2, [y])) = true
            simp [t, (lt_iff hndA _).mpr hlockA]
          · change k (number AL (2, [y])) < 1
            simp [k, hltDb]
    · -- cut_closed (vacuous since `f = false`)
      dsimp only [CutClosed]
      intro _ _ _ _ hf _; simp [f] at hf
    · -- core : SingleRankCert on `guardedActiveProgram`
      have hAL_size : (sparseAccessTable N).toList.length = AL.length := rfl
      refine ⟨⟨(fun a ha => by
          change a < AL.length
          simpa [t] using ha),
        (fun _ hf => by simp [f] at hf),
        (fun _ _ h => by simp [f] at h),
        (fun a ha => by
          change a < AL.length at ha
          change k a < AL.length
          simp only [k]; split <;> omega),
        ?_, ?_, (fun _ hf => by simp [f] at hf)⟩,
        (fun a ha ht _ => by
          change a < AL.length at ha
          simp [t, ha] at ht)⟩
      · -- closed_t
        intro r hr _ _
        obtain ⟨q, hqf, rfl⟩ := List.mem_map.mp hr
        have hhead : q.head ∈ AL := of_decide_eq_true (List.mem_filter.mp hqf).2
        change t (number AL q.head) = true
        simp [t, (lt_iff hndA _).mpr hhead]
      · -- t_rank
        intro a ha
        have ha' : a < AL.length := by simpa [t] using ha
        have hmemA : AL[a] ∈ AL := List.getElem_mem ha'
        have hnumA : number AL AL[a] = a := numbered hndA ha'
        rcases List.mem_append.mp hmemA with hdb | hall
        · refine ⟨encode (number AL) AL.length ⟨AL[a], [], []⟩, ?_, by simp [encode, hnumA],
            by simp [encode], by simp [encode]⟩
          exact List.mem_map.mpr ⟨⟨AL[a], [], []⟩, List.mem_filter.mpr
            ⟨(mem_instances_iff hwf _).mpr (Or.inl ⟨AL[a], hdb, rfl⟩), decide_eq_true hmemA⟩, rfl⟩
        · obtain ⟨x, hx, hEq⟩ := List.mem_map.mp hall
          have hx' := List.mem_range.mp hx
          have hux : (0, [x]) ∈ accessDb N :=
            List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
          have hi0 : (1, [0]) ∈ accessDb N :=
            List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩))
          have hnotLock : (2, [0]) ∉ AL := by
            simp only [AL, sparseAccessList, accessDb, List.mem_append, List.mem_map, List.mem_range]
            rintro (((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨y, _, h⟩) | ⟨_, _, h⟩)
            · cases h
            · cases h
            · injection h with _ h2; injection h2 with h3 _; omega
            · cases h
          let q : Instance := ⟨(3, [x, 0]), [(0, [x]), (1, [0])], [(2, [0])]⟩
          have hq : q ∈ instances accessSchema (accessDb N) AL := by
            let cl : Clause := ⟨⟨3, [.var 0, .var 1]⟩, [⟨0, [.var 0]⟩, ⟨1, [.var 1]⟩], [⟨2, [.var 1]⟩]⟩
            refine (mem_instances_iff hwf q).mpr (Or.inr ⟨cl, by simp [accessSchema, cl],
              fun v => if v = 0 then x else 0, ?_, rfl⟩)
            intro b hb
            simp only [cl, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl
            · exact List.mem_append_left _ hux
            · exact List.mem_append_left _ hi0
          have hka : k a = 1 := by
            have hge := (hallow_ge_len x hx').1
            rw [hEq, hnumA] at hge
            have hnot : ¬ (a < (accessDb N).length) := by omega
            simp [k, hnot]
          have hqHeadMem : q.head ∈ AL := by change (3, [x, 0]) ∈ AL; rw [hEq]; exact hmemA
          refine ⟨encode (number AL) AL.length q,
            List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true hqHeadMem⟩, rfl⟩,
            by simp [encode, q, hEq, hnumA], ?_, ?_⟩
          · intro b hb
            simp only [encode, q, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl
            · have h1 := hdb_lt_len (0, [x]) hux
              have h2 := (lt_iff hndA _).mpr (List.mem_append_left _ hux)
              simp [t, k, h1, h2, hka]
            · have h1 := hdb_lt_len (1, [0]) hi0
              have h2 := (lt_iff hndA _).mpr (List.mem_append_left _ hi0)
              simp [t, k, h1, h2, hka]
          · intro c hc
            obtain ⟨b, hb, hba, _⟩ := neg_cases_enc hndA hc
            simp only [q, List.mem_singleton] at hb; subst hb
            exact absurd hba hnotLock
    · -- t_rank_cut
      intro x hx _
      rcases List.mem_append.mp hx with hdb | hall
      · exact ⟨⟨x, [], []⟩, (mem_instances_iff hwf _).mpr (Or.inl ⟨x, hdb, rfl⟩), rfl, by simp, by simp⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hall
        have hu' := List.mem_range.mp hu
        have hux : (0, [u]) ∈ accessDb N :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩))
        have hi0 : (1, [0]) ∈ accessDb N :=
          List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩))
        have hnotLock : (2, [0]) ∉ AL := by
          simp only [AL, sparseAccessList, accessDb, List.mem_append, List.mem_map, List.mem_range]
          rintro (((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨y, _, h⟩) | ⟨_, _, h⟩)
          · cases h
          · cases h
          · injection h with _ h2; injection h2 with h3 _; omega
          · cases h
        let q : Instance := ⟨(3, [u, 0]), [(0, [u]), (1, [0])], [(2, [0])]⟩
        have hq : q ∈ instances accessSchema (accessDb N) AL := by
          let cl : Clause := ⟨⟨3, [.var 0, .var 1]⟩, [⟨0, [.var 0]⟩, ⟨1, [.var 1]⟩], [⟨2, [.var 1]⟩]⟩
          refine (mem_instances_iff hwf q).mpr (Or.inr ⟨cl, by simp [accessSchema, cl],
            fun v => if v = 0 then u else 0, ?_, rfl⟩)
          intro b hb
          simp only [cl, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact List.mem_append_left _ hux
          · exact List.mem_append_left _ hi0
        have hkx : k (number AL (3, [u, 0])) = 1 := by
          have hge := (hallow_ge_len u hu').1
          have hnot : ¬ (number AL (3, [u, 0]) < (accessDb N).length) := by omega
          simp [k, hnot]
        refine ⟨q, hq, rfl, ?_, ?_⟩
        · intro b hb
          simp only [q, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · have h1 := hdb_lt_len (0, [u]) hux
            have h2 := (lt_iff hndA _).mpr (List.mem_append_left _ hux)
            change t (number AL (0, [u])) = true ∧ k (number AL (0, [u])) < k (number AL (3, [u, 0]))
            simp [t, k, h1, h2, hkx]
          · have h1 := hdb_lt_len (1, [0]) hi0
            have h2 := (lt_iff hndA _).mpr (List.mem_append_left _ hi0)
            change t (number AL (1, [0])) = true ∧ k (number AL (1, [0])) < k (number AL (3, [u, 0]))
            simp [t, k, h1, h2, hkx]
        · intro c hc
          simp only [q, List.mem_singleton] at hc; subst hc
          exact ⟨fun hmem => absurd hmem hnotLock, fun _ => by
            change 1 ≤ k (number AL (3, [u, 0])); rw [hkx]; exact Nat.le_refl _⟩
  refine ⟨hdbLen, hspLen, hquad, t, f, k, hcert, fun M hM => ?_⟩
  have hcov : Covers accessSchema (accessDb N) (sparseAccessTable N).toList M := by
    refine ⟨fun x hx => ?_, fun f hf x hx => ?_⟩
    · simp only [constants, accessSchema, Clause.terms, used, List.mem_append, List.mem_flatMap,
        List.mem_filterMap, List.mem_singleton] at hx
      rcases hx with ⟨f, hf, hxf⟩ | ⟨t, ⟨_, rfl, ⟨a, ha, ht⟩⟩, hsome⟩
      · simp only [accessDb, List.mem_append, List.mem_map, List.mem_range] at hf
        rcases hf with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
        · simp at hxf; omega
        · simp at hxf; omega
        · simp at hxf; omega
      · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
        rcases ha with (rfl | rfl | rfl) | rfl
        · simp at ht; rcases ht with h | h <;> (rw [h] at hsome; cases hsome)
        · simp at ht; rw [ht] at hsome; cases hsome
        · simp at ht; rw [ht] at hsome; cases hsome
        · simp at ht; rw [ht] at hsome; cases hsome
    · change f ∈ sparseAccessList N at hf
      simp only [sparseAccessList, accessDb, List.mem_append, List.mem_map, List.mem_range] at hf
      rcases hf with ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
      · simp at hx; omega
      · simp at hx; omega
      · simp at hx; omega
      · simp at hx; rcases hx with rfl | rfl <;> omega
  exact (guardedTableCert_sound hcert hcov).2.1

/-! ## 9. Concrete Multi-Way Cyclic Triangle Join Example & `#tooth` Necessity Refutation -/

/-- 3-literal cyclic triangle join schema (`tri(X,Y,Z) :- R(X,Y), S(Y,Z), T(Z,X)`),
exercising `joinSortedCounted` beyond 2-literal binary joins. -/
def triangleSchema : Schema where
  arity := [2, 2, 2, 3]
  clauses := [⟨⟨3, [.var 0, .var 1, .var 2]⟩,
               [⟨0, [.var 0, .var 1]⟩, ⟨1, [.var 1, .var 2]⟩, ⟨2, [.var 2, .var 0]⟩],
               []⟩]

def triangleDb : List Fact := [(0, [0, 1]), (1, [1, 2]), (2, [2, 0])]
def triangleTable : Array Fact := #[(0, [0, 1]), (1, [1, 2]), (2, [2, 0]), (3, [0, 1, 2])]

/-- End-to-end executable verification of the 3-way cyclic triangle join via
`checkTableLoglinear`. -/
theorem triangle_join_certified :
    checkTableLoglinear triangleSchema triangleDb triangleTable
      #[.trueVal, .trueVal, .trueVal, .trueVal] #[0, 0, 0, 1] = true := by
  decide

/-- Symmetric negative 2-cycle schema (`p :- not q; q :- not p`), whose exact well-founded
model leaves both `p` and `q` undefined (`(false, false)`). -/
def negCycleSchema : Schema where
  arity := [0, 0]
  clauses := [⟨⟨0, []⟩, [], [⟨1, []⟩]⟩, ⟨⟨1, []⟩, [], [⟨0, []⟩]⟩]

/-- **Necessity of the Guard Condition (`#tooth`)**:
On `p :- not q; q :- not p`, BOTH `p` and `q` are undefined in the well-founded model over
domain `N = 0`. If `q` is omitted from `A = [(0, [])]` WITHOUT a true guard (`GuardedClosed`
violated), `guardedActiveProgram` drops `not q` and accepts `p = true, q = false` — strictly
disagreeing with `model negCycleSchema [] 0`! -/
#tooth unguarded_omission_unsound :
    let A : Array Fact := #[(0, [])]
    let t : AtomSet := fun i => decide (i = 0)
    let f : AtomSet := fun _ => false
    SingleRankCert (guardedActiveProgram negCycleSchema [] A.toList) t f (fun _ => 0) ∧
    ¬ GuardedClosed negCycleSchema [] A.toList t (fun _ => 0) 0 ∧
    reportedSet A t f (0, []) ≠ model negCycleSchema [] 0 (0, []) := by
  let A : Array Fact := #[(0, [])]
  let t : AtomSet := fun i => decide (i = 0)
  let f : AtomSet := fun _ => false
  refine ⟨?_, ?_, ?_⟩
  · -- `guardedActiveProgram` contains only `0 :-` (since `not q` was dropped and `q :- not p` has head outside `A`).
    have hprog : guardedActiveProgram negCycleSchema [] A.toList = ⟨1, [⟨0, [], []⟩]⟩ := by
      decide
    rw [hprog]
    refine ⟨⟨(fun a h => by simpa [t] using h),
      (fun _ h => by simp at h),
      (fun _ _ h => by simp at h),
      (fun a ha => by simp),
      (fun r hr _ _ => by simp only [List.mem_singleton] at hr; subst hr; rfl),
      (fun a ht => by
        have ha : a = 0 := by simpa [t] using ht
        subst ha; exact ⟨⟨0, [], []⟩, by simp, rfl, by simp, by simp⟩),
      (fun _ h => by simp at h)⟩,
      (fun a ha ht _ => by
        change a < 1 at ha
        have ha' : a = 0 := by omega
        subst ha'; simp at ht)⟩
  · intro hgc
    have hq : Instance.mk (1, []) [] [(0, [])] ∈ instances negCycleSchema [] A.toList := by
      simp [instances, matchPos, join, negCycleSchema, Clause.instantiate, ground]
    rcases hgc _ hq with hmem | ⟨_, _, _, _, hlt⟩
    · simp at hmem
    · omega
  · -- In the true well-founded model of `p :- not q; q :- not p`, `p` is undefined (`(false, false)`),
    -- whereas `reportedSet A t f (0, []) = (true, false)`.
    have hrep : reportedSet A t f (0, []) = (true, false) := by decide
    have hwf : WF negCycleSchema [] := by
      refine ⟨(fun _ h => by cases h), fun c hc => ?_⟩
      simp only [negCycleSchema, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        exact ⟨(fun _ hv => by simp [used] at hv), fun a ha => by
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> rfl⟩
    have hG : groundProgram negCycleSchema [] 0 = ⟨2, [⟨0, [], [1]⟩, ⟨1, [], [0]⟩]⟩ := by
      decide
    have hcertFull : SingleRankCert (groundProgram negCycleSchema [] 0)
        (fun _ => false) (fun _ => false) (fun _ => 0) := by
      rw [hG]
      refine ⟨⟨(fun _ h => by cases h), (fun _ h => by cases h),
        (fun _ _ h => by cases h.1), (fun _ ha => by change _ < 2 at ha; change 0 < 2; omega),
        ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩, ?_⟩
      · intro r hr _ hn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · have := hn 1 (by simp); cases this
        · have := hn 0 (by simp); cases this
      · intro a ha _ _
        change a < 2 at ha
        rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
        · exact ⟨⟨0, [], [1]⟩, by simp, rfl, by simp, by simp⟩
        · exact ⟨⟨1, [], [0]⟩, by simp, rfl, by simp, by simp⟩
    have hfull := full_range hwf (N := 0) (fun x hx => by simp [constants, negCycleSchema, Clause.terms, used] at hx)
    obtain ⟨htM, hfM⟩ := (wfsSingleRank_iff hfull _ _).mp ⟨_, hcertFull⟩
    have hmemH : (0, []) ∈ herbrand negCycleSchema 0 := by decide
    have hmod0 : model negCycleSchema [] 0 (0, []) = (false, false) := by
      simp only [model, extend, hmemH, ↓reduceIte]
      exact Prod.ext
        (htM (number (herbrand negCycleSchema 0) (0, []))).symm
        (hfM (number (herbrand negCycleSchema 0) (0, []))).symm
    rw [hrep, hmod0]
    decide

#assert_std_axioms
  fact_take_ne_gt lt_two_pow_log2_succ lowerBoundCounted_steps_le lowerBoundCounted_spec
  bsearchFactCounted_steps_le bsearchFactCounted_spec
  bsearchRelPrefixCounted_steps_le bsearchRelPrefixCounted_spec
  boundPrefix_fits mem_joinSortedCounted_iff joinSortedCounted_comparisons_le
  encodeInstanceCounted_spec encodeInstanceCounted_steps_le
  buildSortedProgram_rules_iff checkSingleCounted_steps_le checkSingleCounted_iff
  sortedArrayCounted_steps_le sortedArrayCounted_iff
  checkTableLoglinear_iff checkTableLoglinear_steps_le checkTableLoglinear_steps_data_le
  lift_guarded_certificate guardedTableCert_sound guardedTableCert_exact
  sparseAccessTable_ordered sparse_complement_separation
  triangle_join_certified unguarded_omission_unsound

end Dsig.Logic.WfsLoglinearJoin
