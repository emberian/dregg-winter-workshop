-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSharedAlg
import Dsig.Tactics.FieldAlg
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Crypto.Hilbert90TracePacking` — packed bits read by the trace, and trace-zero claims under one square

Frigo and shelat, *Sumcheck bit packing* (ePrint 2026/2770): `m` bits are committed as one element of
`GF(2^m)`, a linear claim on the bits becomes the claim that a linear form in the packed elements has
trace zero, and `M` such claims are checked in zero knowledge with one committed square. This file is
that development over the workshop's ring classes (`Dsig.Piop.Core`), with sums `Twist.sumTo`, challenge
vectors `Twist.tuples` and the linear batching count `Twist.Shared.affine_zero_count`.
`Dsig.Crypto.Hilbert90TracePackingK192` is the instance on `GF(2^192)`.

* `DualBasis F m`: an additive map `tr : F → Bool` with elements `primal j`, `dual k` (`j, k < m`) such
  that `tr (primal j · dual k) = [j = k]` (Lemma 3.1(3)). `packBits` is the packing (2), `traceBits x k =
  tr (x · dual k)` the coordinates.
* `dualBasis_bit_pluck_exact` (Lemma 3.2): `tr (packBits bs · dual k) = bs k`.
  `dualBasis_linear_trace_exact`, `dualBasis_linear_bitClaim_iff_traceZero` (Lemma 3.3): a linear relation
  on the bits is one product with the mask `Σ c_k dual k` and one trace.
* `TraceField F`: a finite integral domain with a dual basis that spans it, a trace fixed by squaring
  and an element of trace one. `addSelf`: such a domain has characteristic two;
  `binary_field_card`: it has `2^dim` elements.
* `char2_trace_zero_iff_artin_schreier` (Lemma 4.1, additive Hilbert 90): `tr z = 0` iff `z = t² + t`
  for some `t`. The proof counts: `t ↦ t² + t` is two-to-one into the kernel of the trace, and both
  have half the elements.
* `linear_batch_count`, `squared_batch_count` (Lemma 2.3): a combination `Σ γ_k E_k` with some
  `E_k ≠ 0` takes a given value on at most `|S|^(n-1)` of the `|S|^n` challenge vectors, also with
  the weights `γ_k = δ_k²`.
* `packedClaims`, `packedClaims_trace`, `frigo_shelat_figure1_soundness`,
  `frigo_shelat_figure1_complete` (equation (5), Figure 1, Theorem 3.4).
* `blindedAccept`: the verifier of Figure 2 for `M` trace-zero claims `Z_k`: the messages `U_k` have
  trace zero, the response is `A = r + Σ δ_k t_k` (8), and `A² + b + Σ δ_k² (U_k + Z_k + t_k) = 0` (9).
  `frigo_shelat_batched_hilbert90_one_square`: when some `Z_k` has trace one, at most `|S|^(M-1)` of
  the `|S|^M` challenge vectors are accepted, whatever `U`, `t`, `r`, `b` are and whatever function of
  the challenge the response is. `frigo_shelat_batched_hilbert90_complete`: with every trace zero the
  prover of Figure 2 is accepted at every challenge; `frigo_shelat_batched_hilbert90_masks_onto`: every
  vector of trace-zero messages `U` is that prover's for some pads `t` (Lemma 4.1 once per claim).
  `frigo_shelat_figure2_soundness` is the count for the claims of one packed evaluation (Theorem 4.3).

Indices are natural numbers below the stated bound, as in `Twist.sumTo`; a challenge vector is a list
read by `List.getD`.
-/

namespace Dsig.Crypto.Hilbert90TracePacking

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

/-! ## Sums of bits and of ring elements -/

/-- `⊕_{i < n} f i`. -/
def xorTo (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => xorTo f n ^^ f n

theorem xorTo_congr {f g : Nat → Bool} : ∀ n, (∀ i, i < n → f i = g i) → xorTo f n = xorTo g n
  | 0, _ => rfl
  | n + 1, h => by
    show (xorTo f n ^^ f n) = (xorTo g n ^^ g n)
    rw [xorTo_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem xorTo_false : ∀ n, xorTo (fun _ => false) n = false
  | 0 => rfl
  | n + 1 => by
    show (xorTo (fun _ => false) n ^^ false) = false
    rw [xorTo_false n, Bool.xor_false]

/-- One term of a sum of bits survives an indicator. -/
theorem xorTo_single (g : Nat → Bool) (k : Nat) : ∀ n, k < n →
    xorTo (fun j => decide (j = k) && g j) n = g k
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    show (xorTo (fun j => decide (j = k) && g j) n ^^ (decide (n = k) && g n)) = g k
    by_cases hk : n = k
    · subst hk
      have hz : xorTo (fun j => decide (j = n) && g j) n = xorTo (fun _ => false) n :=
        xorTo_congr n (fun i hi => by
          show (decide (i = n) && g i) = false
          rw [decide_eq_false (Nat.ne_of_lt hi), Bool.false_and])
      rw [hz, xorTo_false, decide_eq_true (rfl : n = n), Bool.true_and, Bool.false_xor]
    · rw [xorTo_single g k n (by omega), decide_eq_false hk, Bool.false_and, Bool.xor_false]

section Sums

variable {R : Type} [LawfulCommRing R]

theorem sumTo_rmul (c : R) (f : Nat → R) : ∀ n, mul (sumTo f n) c = sumTo (fun i => mul (f i) c) n
  | 0 => LawfulCommRing.zero_mul c
  | n + 1 => by
    show mul (add (sumTo f n) (f n)) c = add (sumTo (fun i => mul (f i) c) n) (mul (f n) c)
    rw [right_distrib, sumTo_rmul c f n]

theorem sumTo_lmul (c : R) (f : Nat → R) : ∀ n, mul c (sumTo f n) = sumTo (fun i => mul c (f i)) n
  | 0 => LawfulCommRing.mul_zero c
  | n + 1 => by
    show mul c (add (sumTo f n) (f n)) = add (sumTo (fun i => mul c (f i)) n) (mul c (f n))
    rw [left_distrib, sumTo_lmul c f n]

theorem sumTo_addFn (f g : Nat → R) : ∀ n,
    sumTo (fun i => add (f i) (g i)) n = add (sumTo f n) (sumTo g n)
  | 0 => (add_zero (zero : R)).symm
  | n + 1 => by
    show add (sumTo (fun i => add (f i) (g i)) n) (add (f n) (g n))
      = add (add (sumTo f n) (f n)) (add (sumTo g n) (g n))
    rw [sumTo_addFn f g n, add_add_add_comm]

/-! ## Characteristic two -/

variable (h2 : ∀ x : R, add x x = zero)
include h2

theorem eq_of_add_eq_zero {x y : R} (h : add x y = zero) : x = y := by
  have h1 : add (add x y) y = add zero y := by rw [h]
  rwa [add_assoc, h2, add_zero, zero_add] at h1

/-- `(x + y)² = x² + y²`. -/
theorem sq_add (x y : R) : mul (add x y) (add x y) = add (mul x x) (mul y y) := by
  have e : mul (add x y) (add x y) = add (add (mul x x) (mul y y)) (add (mul x y) (mul x y)) := by
    field_alg
  rw [e, h2, add_zero]

/-- `(Σ f)² = Σ f²`. -/
theorem sumTo_sq (f : Nat → R) : ∀ n,
    mul (sumTo f n) (sumTo f n) = sumTo (fun i => mul (f i) (f i)) n
  | 0 => LawfulCommRing.zero_mul _
  | n + 1 => by
    show mul (add (sumTo f n) (f n)) (add (sumTo f n) (f n))
      = add (sumTo (fun i => mul (f i) (f i)) n) (mul (f n) (f n))
    rw [sq_add h2, sumTo_sq f n]

end Sums

/-! ## The dual basis and the bit plucker (Frigo–Shelat §3) -/

/-- An additive map to `GF(2)` with `m` elements `primal j` and `m` elements `dual k` that it pairs
to the identity matrix: Lemma 3.1(1) and (3) of ePrint 2026/2770, `primal` the basis `β` and `dual`
its dual `α`. -/
structure DualBasis (F : Type) [LawfulCommRing F] (m : Nat) where
  tr : F → Bool
  tr_zero : tr zero = false
  tr_add : ∀ x y : F, tr (add x y) = (tr x ^^ tr y)
  primal : Nat → F
  dual : Nat → F
  biorth : ∀ j k : Nat, j < m → k < m → tr (mul (primal j) (dual k)) = decide (j = k)

section Basis

variable {F : Type} [LawfulCommRing F] {m : Nat} (B : DualBasis F m)

/-- The packing (2): `Σ_{j < m} bs_j · primal j`. -/
def packBits (bs : Nat → Bool) : F := sumTo (fun j => if bs j then B.primal j else zero) m

/-- `Σ_{k < m} c_k · dual k`: the element whose product with a packed element has the trace
`Σ c_k bs_k` (the `Q_i` of Lemma 3.3). -/
def dualMask (c : Nat → Bool) : F := sumTo (fun k => if c k then B.dual k else zero) m

/-- `Σ_{k < m} c_k bs_k` over `GF(2)`. -/
def linearBitEval (m : Nat) (c bs : Nat → Bool) : Bool := xorTo (fun k => c k && bs k) m

/-- The coordinate `d_k(x) = tr (x · dual k)`. -/
def traceBits (x : F) (k : Nat) : Bool := B.tr (mul x (B.dual k))

theorem tr_sumTo (f : Nat → F) : ∀ n, B.tr (sumTo f n) = xorTo (fun i => B.tr (f i)) n
  | 0 => B.tr_zero
  | n + 1 => by
    show B.tr (add (sumTo f n) (f n)) = (xorTo (fun i => B.tr (f i)) n ^^ B.tr (f n))
    rw [B.tr_add, tr_sumTo f n]

/-- **The bit plucker** (Lemma 3.2): the product of a packed element with `dual k` has trace
`bs k`. No constraint says that a coordinate is a bit. -/
theorem dualBasis_bit_pluck_exact (bs : Nat → Bool) (k : Nat) (hk : k < m) :
    B.tr (mul (packBits B bs) (B.dual k)) = bs k := by
  have hterm : ∀ j, j < m →
      B.tr (mul (if bs j then B.primal j else zero) (B.dual k)) = (decide (j = k) && bs j) := by
    intro j hj
    cases hb : bs j with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, LawfulCommRing.zero_mul, B.tr_zero, Bool.and_false]
    | true =>
      simp only [↓reduceIte, B.biorth j k hj hk, Bool.and_true]
  unfold packBits
  rw [sumTo_rmul, tr_sumTo]
  exact (xorTo_congr (f := fun j => B.tr (mul (if bs j then B.primal j else zero) (B.dual k)))
    (g := fun j => decide (j = k) && bs j) m hterm).trans (xorTo_single bs k m hk)

/-- A linear relation on the packed bits is one product and one trace. -/
theorem dualBasis_linear_trace_exact (c bs : Nat → Bool) :
    B.tr (mul (packBits B bs) (dualMask B c)) = linearBitEval m c bs := by
  have hterm : ∀ k, k < m →
      B.tr (mul (packBits B bs) (if c k then B.dual k else zero)) = (c k && bs k) := by
    intro k hk
    cases hc : c k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, LawfulCommRing.mul_zero, B.tr_zero, Bool.false_and]
    | true =>
      simp only [↓reduceIte, Bool.true_and, dualBasis_bit_pluck_exact B bs k hk]
  unfold dualMask linearBitEval
  rw [sumTo_lmul, tr_sumTo]
  exact xorTo_congr (f := fun k => B.tr (mul (packBits B bs) (if c k then B.dual k else zero)))
    (g := fun k => c k && bs k) m hterm

/-- **A bit claim as a trace-zero claim** (Lemma 3.3): for `ρ` of trace one, `Σ c_k bs_k = rhs` over
`GF(2)` iff `packBits bs · dualMask c + ρ · rhs` has trace zero. -/
theorem dualBasis_linear_bitClaim_iff_traceZero (ρ : F) (hρ : B.tr ρ = true) (c bs : Nat → Bool)
    (rhs : Bool) :
    linearBitEval m c bs = rhs ↔
      B.tr (add (mul (packBits B bs) (dualMask B c)) (if rhs then ρ else zero)) = false := by
  rw [B.tr_add, dualBasis_linear_trace_exact]
  cases rhs <;> cases h : linearBitEval m c bs <;> simp [B.tr_zero, hρ]

/-- An element whose coordinates all vanish is zero, when the coordinates determine the element
(Lemma 2.2 with Lemma 3.2). -/
theorem dualBasis_trace_nondegenerate (spans : ∀ x, packBits B (traceBits B x) = x) (z : F)
    (hz : ∀ k, k < m → traceBits B z k = false) : z = zero :=
  (spans z).symm.trans (sumTo_eq_zero m (fun j hj => by
    show (if traceBits B z j then B.primal j else zero) = zero
    simp only [hz j hj, Bool.false_eq_true, ↓reduceIte]))

theorem dualBasis_nonzero_coordinate (spans : ∀ x, packBits B (traceBits B x) = x) (z : F)
    (hz : z ≠ zero) : ∃ k, k < m ∧ traceBits B z k = true := by
  apply Classical.byContradiction
  intro hn
  apply hz
  apply dualBasis_trace_nondegenerate B spans
  intro k hk
  cases h : traceBits B z k with
  | false => rfl
  | true => exact absurd ⟨k, hk, h⟩ hn

/-- A ring whose elements are determined by trace coordinates has characteristic two. -/
theorem dualBasis_add_self (spans : ∀ x, packBits B (traceBits B x) = x) (x : F) :
    add x x = zero := by
  apply dualBasis_trace_nondegenerate B spans
  intro k _
  show B.tr (mul (add x x) (B.dual k)) = false
  rw [right_distrib, B.tr_add, Bool.xor_self]

/-- A trace that squaring fixes on the basis is fixed by squaring everywhere: squaring is additive
in characteristic two (Lemma 3.1(2) from `m` checks). -/
theorem tr_sq_of_basis (spans : ∀ x, packBits B (traceBits B x) = x)
    (hb : ∀ j, j < m → B.tr (mul (B.primal j) (B.primal j)) = B.tr (B.primal j)) (t : F) :
    B.tr (mul t t) = B.tr t := by
  have h := spans t
  generalize traceBits B t = bs at h
  subst h
  have hterm : ∀ j, j < m →
      B.tr (mul (if bs j then B.primal j else zero) (if bs j then B.primal j else zero))
        = B.tr (if bs j then B.primal j else zero) := by
    intro j hj
    cases hbj : bs j with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, LawfulCommRing.mul_zero]
    | true => simp only [↓reduceIte, hb j hj]
  unfold packBits
  rw [sumTo_sq (dualBasis_add_self B spans), tr_sumTo, tr_sumTo]
  exact xorTo_congr m hterm

end Basis

/-! ## Finite fields of characteristic two with a full trace basis -/

/-- A finite integral domain with a trace: a dual basis whose coordinates determine every element,
the list of the elements, `tr (t²) = tr t` (Lemma 3.1(2)) and an element `c1` of trace one (the `ρ`
of Lemma 3.3). -/
structure TraceField (F : Type) [LawfulIntegralDomain F] where
  dim : Nat
  basis : DualBasis F dim
  spans : ∀ x, packBits basis (traceBits basis x) = x
  elems : List F
  nodup : elems.Nodup
  cover : ∀ x, x ∈ elems
  tr_sq : ∀ t, basis.tr (mul t t) = basis.tr t
  c1 : F
  tr_c1 : basis.tr c1 = true

/-- `℘(t) = t² + t`, the Artin–Schreier map. -/
def artinSchreier {F : Type} [CommRingOps F] (t : F) : F := add (mul t t) t

/-! ### Counting in lists without repetition -/

theorem nodup_map_on {α β : Type} {xs : List α} (nd : xs.Nodup) (f : α → β)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun ha hb ne h => ne (inj _ ha _ hb h)) nd)

/-- A list without repetition inside another is no longer. -/
theorem subset_length {α : Type} {xs ys : List α} (nd : xs.Nodup)
    (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (sub (List.mem_cons_self (a := x)))
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have incl : xs ⊆ l ++ r := by
      intro y hy
      have h := List.mem_append.mp (sub (.tail _ hy))
      apply List.mem_append.mpr
      rcases h with left | right
      · exact Or.inl left
      · rcases List.mem_cons.mp right with rfl | mem
        · exact False.elim (fresh hy)
        · exact Or.inr mem
    have bound := ih tail incl
    rw [List.length_append] at bound
    rw [List.length_cons, List.length_append, List.length_cons, ← Nat.add_assoc]
    exact Nat.succ_le_succ bound

/-- A list without repetition inside another of the same length holds every element of it. -/
theorem full_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : xs ⊆ ys) (len : xs.length = ys.length) : ys ⊆ xs := by
  intro x hx
  apply Decidable.byContradiction
  intro hn
  have big := List.nodup_cons.mpr (And.intro hn nd)
  have h := subset_length big (ys := ys) (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hm
    · exact hx
    · exact sub hm)
  rw [List.length_cons, len] at h
  exact Nat.not_succ_le_self _ h

/-- An involution of a list that flips a predicate splits the list in halves. -/
theorem half_of_flip {α : Type} (xs : List α) (nd : xs.Nodup)
    (p : α → Bool) (flip : α → α) (closed : ∀ x ∈ xs, flip x ∈ xs)
    (inv : ∀ x, flip (flip x) = x) (swap : ∀ x, p (flip x) = !p x) :
    2 * (xs.filter (fun x => !p x)).length = xs.length := by
  have le : ∀ q r : α → Bool, (∀ x, r (flip x) = q x) →
      (xs.filter q).length ≤ (xs.filter r).length := by
    intro q r eq
    have d := nodup_map_on (nd.sublist (List.filter_sublist (p := q))) flip (by
      intro x hx y hy h
      exact (inv x).symm.trans ((congrArg flip h).trans (inv y)))
    rw [← List.length_map (f := flip)]
    apply subset_length d
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hm, hq⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨closed x hm, (eq x).trans hq⟩
  have eq := Nat.le_antisymm (le (fun x => !p x) p swap)
    (le p (fun x => !p x) (fun x => by rw [swap, Bool.not_not]))
  have split := (List.filter_append_perm p xs).length_eq
  rw [List.length_append, ← eq, ← Nat.two_mul] at split
  exact split

section Field

variable {F : Type} [LawfulIntegralDomain F] (K : TraceField F)
include K

/-- A field with a full trace basis has characteristic two. -/
theorem addSelf (x : F) : add x x = zero := dualBasis_add_self K.basis K.spans x

theorem traceChar2 : Char2 F := addSelf K one

theorem artinSchreier_add (x y : F) :
    artinSchreier (add x y) = add (artinSchreier x) (artinSchreier y) := by
  unfold artinSchreier
  rw [sq_add (addSelf K), add_add_add_comm]

/-- `t² + t = 0` only at `0` and `1`. -/
theorem artinSchreier_kernel (t : F) : artinSchreier t = zero ↔ t = zero ∨ t = one := by
  have factor : artinSchreier t = mul t (add t one) := by
    unfold artinSchreier
    rw [left_distrib, mul_one]
  rw [factor]
  constructor
  · intro h
    exact (LawfulIntegralDomain.mul_eq_zero _ _ h).imp_right (eq_of_add_eq_zero (addSelf K))
  · intro h
    rcases h with h | h
    · rw [h, LawfulCommRing.zero_mul]
    · rw [h, addSelf K, LawfulCommRing.mul_zero]

/-- `t² + t` has trace zero for every `t`: the pads of Figure 2 cannot shift a trace. -/
theorem tr_artinSchreier (t : F) : K.basis.tr (artinSchreier t) = false := by
  unfold artinSchreier
  rw [K.basis.tr_add, K.tr_sq, Bool.xor_self]

/-- Squaring is injective. -/
theorem sq_inj {x y : F} (h : mul x x = mul y y) : x = y := by
  have hs := sq_add (addSelf K) x y
  rw [h, addSelf K] at hs
  exact eq_of_add_eq_zero (addSelf K) ((LawfulIntegralDomain.mul_eq_zero _ _ hs).elim id id)

theorem trace_half (p : F → Bool) (a : F) (swap : ∀ x, p (add x a) = !p x) :
    2 * (K.elems.filter (fun x => !p x)).length = K.elems.length :=
  half_of_flip K.elems K.nodup p (fun x => add x a) (fun _ _ => K.cover _)
    (fun x => by rw [add_assoc, addSelf K, add_zero]) swap

/-- The elements of trace zero. -/
def traceKernel : List F := K.elems.filter fun z => !K.basis.tr z

/-- One of `t`, `t + 1` for every `t`. -/
def artinSchreierReps : List F := K.elems.filter fun t => !K.basis.tr (mul t K.c1)

def artinSchreierImage : List F := (artinSchreierReps K).map artinSchreier

theorem trace_kernel_card : 2 * (traceKernel K).length = K.elems.length := by
  apply trace_half K K.basis.tr K.c1
  intro x
  rw [K.basis.tr_add, K.tr_c1, Bool.xor_true]

theorem artinSchreier_image_card :
    (artinSchreierImage K).Nodup ∧ 2 * (artinSchreierImage K).length = K.elems.length := by
  constructor
  · apply nodup_map_on (K.nodup.sublist List.filter_sublist)
    intro x hx y hy eq
    have h := artinSchreier_add K x y
    rw [eq, addSelf K] at h
    rcases (artinSchreier_kernel K _).mp h with hz | ho
    · exact eq_of_add_eq_zero (addSelf K) hz
    · have tx : K.basis.tr (mul x K.c1) = false :=
        Eq.mp (Bool.not_eq_true' _) (List.mem_filter.mp hx).2
      have ty : K.basis.tr (mul y K.c1) = false :=
        Eq.mp (Bool.not_eq_true' _) (List.mem_filter.mp hy).2
      have bad : K.basis.tr (mul (add x y) K.c1) = K.basis.tr (mul one K.c1) := by rw [ho]
      rw [right_distrib, K.basis.tr_add, tx, ty, LawfulCommRing.one_mul, K.tr_c1] at bad
      exact absurd bad (by decide)
  · rw [artinSchreierImage, List.length_map]
    apply trace_half K (fun t => K.basis.tr (mul t K.c1)) one
    intro t
    show K.basis.tr (mul (add t one) K.c1) = !K.basis.tr (mul t K.c1)
    rw [right_distrib, LawfulCommRing.one_mul, K.basis.tr_add, K.tr_c1, Bool.xor_true]

end Field

section Hilbert90

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] (K : TraceField F)
include K

/-- **Additive Hilbert 90** (Lemma 4.1 of ePrint 2026/2770): an element has trace zero iff it is
`t² + t` for some `t`. The image of `t ↦ t² + t` lies in the kernel of the trace, and each has half
the elements of the field. -/
theorem char2_trace_zero_iff_artin_schreier (z : F) :
    K.basis.tr z = false ↔ ∃ t : F, add (mul t t) t = z := by
  constructor
  · intro hz
    have sub : artinSchreierImage K ⊆ traceKernel K := by
      intro u hu
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
      exact List.mem_filter.mpr ⟨K.cover _, by rw [tr_artinSchreier]; rfl⟩
    obtain ⟨nd, card⟩ := artinSchreier_image_card K
    have len := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (card.trans (trace_kernel_card K).symm)
    have mem : z ∈ traceKernel K := List.mem_filter.mpr ⟨K.cover _, by rw [hz]; rfl⟩
    obtain ⟨t, _, eq⟩ := List.mem_map.mp (full_subset nd sub len mem)
    exact ⟨t, eq⟩
  · rintro ⟨t, rfl⟩
    exact tr_artinSchreier K t

end Hilbert90

/-! ## Challenge vectors and linear batching (Lemma 2.3) -/

theorem length_flatMap_map_cons {α : Type} (T : List (List α)) : ∀ S : List α,
    (S.flatMap fun r => T.map fun rs => r :: rs).length = S.length * T.length
  | [] => (Nat.zero_mul _).symm
  | a :: S => by
    rw [List.flatMap_cons, List.length_append, List.length_map, length_flatMap_map_cons T S,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- There are `|S|^n` challenge vectors. -/
theorem tuples_length_pow {α : Type} (S : List α) : ∀ n, (tuples S n).length = S.length ^ n
  | 0 => rfl
  | n + 1 => by
    show (S.flatMap fun r => (tuples S n).map fun rs => r :: rs).length = S.length ^ (n + 1)
    rw [length_flatMap_map_cons, tuples_length_pow S n, Nat.pow_succ, Nat.mul_comm]

theorem flatMap_map_cons {α β : Type} (f : α → β) (T : List (List α)) : ∀ S : List α,
    (S.map f).flatMap (fun r => (T.map (List.map f)).map (fun rs => r :: rs))
      = (S.flatMap (fun r => T.map (fun rs => r :: rs))).map (List.map f)
  | [] => rfl
  | a :: S => by
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append,
      flatMap_map_cons f T S, List.map_map, List.map_map] <;> rfl

/-- The challenge vectors over the image of a map are the images of the challenge vectors. -/
theorem tuples_map {α β : Type} (f : α → β) (S : List α) : ∀ n,
    tuples (S.map f) n = (tuples S n).map (List.map f)
  | 0 => rfl
  | n + 1 => by
    show (S.map f).flatMap (fun r => (tuples (S.map f) n).map (fun rs => r :: rs)) = _
    rw [tuples_map f S n]
    exact flatMap_map_cons f (tuples S n) S

theorem le_pow_pred_of_mul_le {c s M : Nat} (hM : 0 < M) (hc : c ≤ s ^ M) (h : c * s ≤ s ^ M) :
    c ≤ s ^ (M - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos s with hs | hs
  · rw [hs, Nat.pow_succ, Nat.mul_zero] at hc
    exact Nat.le_trans hc (Nat.zero_le _)
  · rw [Nat.pow_succ] at h
    exact Nat.le_of_mul_le_mul_right h hs

/-! ## A field with a full trace basis of `m` elements has `2^m` elements -/

theorem mem_tuples_iff_length {α : Type} (S : List α) : ∀ (n : Nat) (l : List α),
    l ∈ tuples S n ↔ l.length = n ∧ ∀ x ∈ l, x ∈ S
  | 0, l => by
    show l ∈ [[]] ↔ _
    simp only [List.mem_singleton]
    exact ⟨fun h => by subst h; simp, fun h => List.eq_nil_of_length_eq_zero h.1⟩
  | n + 1, l => by
    show l ∈ S.flatMap (fun r => (tuples S n).map (fun rs => r :: rs)) ↔ _
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨r, hr, rs, hrs, rfl⟩
      obtain ⟨h1, h2⟩ := (mem_tuples_iff_length S n rs).mp hrs
      refine ⟨by simp [h1], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hr
      · exact h2 x hx
    · rintro ⟨h1, h2⟩
      cases l with
      | nil => simp at h1
      | cons a l =>
        exact ⟨a, h2 a List.mem_cons_self, l, (mem_tuples_iff_length S n l).mpr
          ⟨by simpa using h1, fun x hx => h2 x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

theorem tuples_nodup {α : Type} (S : List α) (hS : S.Nodup) : ∀ n, (tuples S n).Nodup
  | 0 => by
    show ([[]] : List (List α)).Nodup
    simp
  | n + 1 => by
    have ih := tuples_nodup S hS n
    show (S.flatMap (fun r => (tuples S n).map (fun rs => r :: rs))).Nodup
    refine List.pairwise_flatMap.mpr ⟨fun r _ => ?_, ?_⟩
    · exact List.Pairwise.map _ (fun a b hab h => hab (List.cons.inj h).2) ih
    · refine List.Pairwise.imp (fun {a b} hab => ?_) hS
      intro x hx y hy hxy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact hab (List.cons.inj hxy).1

/-- A list of bits is the list of its entries. -/
theorem range_map_getD (bs : List Bool) :
    (List.range bs.length).map (fun i => bs.getD i false) = bs := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_range]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2] <;> rfl

section Card

variable {F : Type} [LawfulIntegralDomain F] (K : TraceField F)

/-- The coordinates of an element, as a list of `K.dim` bits. -/
def bitsOf (x : F) : List Bool := (List.range K.dim).map (traceBits K.basis x)

/-- The packing of a list of bits (Remark 2.1). -/
def ofBits (v : List Bool) : F := packBits K.basis (fun j => v.getD j false)

theorem bitsOf_mem (x : F) : bitsOf K x ∈ tuples [false, true] K.dim :=
  (mem_tuples_iff_length _ _ _).mpr
    ⟨by unfold bitsOf; rw [List.length_map, List.length_range], fun b _ => by cases b <;> decide⟩

theorem ofBits_bitsOf (x : F) : ofBits K (bitsOf K x) = x := by
  have h : ofBits K (bitsOf K x) = packBits K.basis (traceBits K.basis x) :=
    sumTo_congr K.dim (fun j hj => by
      have e : (bitsOf K x).getD j false = traceBits K.basis x j := by
        unfold bitsOf
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj] <;> rfl
      show (if (bitsOf K x).getD j false then K.basis.primal j else zero)
        = (if traceBits K.basis x j then K.basis.primal j else zero)
      rw [e])
  rw [h, K.spans]

theorem bitsOf_ofBits (v : List Bool) (hv : v.length = K.dim) : bitsOf K (ofBits K v) = v := by
  have h : (List.range K.dim).map (traceBits K.basis (ofBits K v))
      = (List.range K.dim).map (fun i => v.getD i false) :=
    List.map_congr_left (fun i hi =>
      dualBasis_bit_pluck_exact K.basis (fun j => v.getD j false) i (List.mem_range.mp hi))
  unfold bitsOf
  rw [h, ← hv]
  exact range_map_getD v

/-- **A `TraceField` of dimension `m` has `2^m` elements**: packing and coordinates are inverse
bijections between the bit vectors of length `m` and the elements (Remark 2.1 of ePrint 2026/2770). -/
theorem binary_field_card : K.elems.length = 2 ^ K.dim := by
  have enc := nodup_map_on (tuples_nodup [false, true] (by decide) K.dim) (ofBits K)
    (fun v hv w hw e =>
      (bitsOf_ofBits K v ((mem_tuples_iff_length _ _ v).mp hv).1).symm.trans
        ((congrArg (bitsOf K) e).trans
          (bitsOf_ofBits K w ((mem_tuples_iff_length _ _ w).mp hw).1)))
  have dec := nodup_map_on K.nodup (bitsOf K)
    (fun x _ y _ e =>
      (ofBits_bitsOf K x).symm.trans ((congrArg (ofBits K) e).trans (ofBits_bitsOf K y)))
  have lower := subset_length enc (ys := K.elems) (by
    intro x _
    exact K.cover x)
  have upper := subset_length dec (ys := tuples [false, true] K.dim) (by
    intro v hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
    exact bitsOf_mem K x)
  rw [List.length_map, tuples_length_pow] at lower upper
  exact Nat.le_antisymm upper lower

end Card

section Weights

variable {F : Type} [LawfulCommRing F]

/-- `Σ_{k < n} w_k v_k`, the weights a challenge vector. -/
def wsum (w : List F) (v : Nat → F) (n : Nat) : F := sumTo (fun k => mul (w.getD k zero) (v k)) n

/-- The squared challenges `γ_k = δ_k²` of Figure 2. -/
def sqs (δ : List F) : List F := δ.map fun x => mul x x

theorem getD_sqs : ∀ (δ : List F) (k : Nat),
    (sqs δ).getD k zero = mul (δ.getD k zero) (δ.getD k zero)
  | [], k => by
    show ([] : List F).getD k zero = mul (([] : List F).getD k zero) (([] : List F).getD k zero)
    rw [List.getD_nil, LawfulCommRing.zero_mul]
  | d :: δ, 0 => by
    show (mul d d :: sqs δ).getD 0 zero = mul ((d :: δ).getD 0 zero) ((d :: δ).getD 0 zero)
    rw [List.getD_cons_zero, List.getD_cons_zero]
  | d :: δ, k + 1 => by
    show (mul d d :: sqs δ).getD (k + 1) zero
      = mul ((d :: δ).getD (k + 1) zero) ((d :: δ).getD (k + 1) zero)
    rw [List.getD_cons_succ, List.getD_cons_succ]
    exact getD_sqs δ k

theorem wsum_add (w : List F) (f g : Nat → F) (n : Nat) :
    wsum w (fun k => add (f k) (g k)) n = add (wsum w f n) (wsum w g n) := by
  unfold wsum
  rw [← sumTo_addFn]
  exact sumTo_congr n (fun k _ => left_distrib _ _ _)

theorem wsum_congr (w : List F) {f g : Nat → F} (n : Nat) (h : ∀ k, k < n → f k = g k) :
    wsum w f n = wsum w g n := by
  unfold wsum
  exact sumTo_congr n (fun k hk => by
    show mul (w.getD k zero) (f k) = mul (w.getD k zero) (g k)
    rw [h k hk])

/-- The square of a combination is the combination of the squares, in characteristic two: the one
square of Figure 2 stands for all the `t_k²`. -/
theorem sq_wsum (h2 : ∀ x : F, add x x = zero) (δ : List F) (t : Nat → F) (n : Nat) :
    mul (wsum δ t n) (wsum δ t n) = wsum (sqs δ) (fun k => mul (t k) (t k)) n := by
  unfold wsum
  rw [sumTo_sq h2]
  apply sumTo_congr
  intro k _
  show mul (mul (δ.getD k zero) (t k)) (mul (δ.getD k zero) (t k))
    = mul ((sqs δ).getD k zero) (mul (t k) (t k))
  rw [getD_sqs]
  field_alg

end Weights

section Batching

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] (K : TraceField F)
include K

/-- **Linear batching** (Lemma 2.3 of ePrint 2026/2770): when some `E_k` is not zero, `Σ γ_k E_k`
takes the value `c` on at most `|S|^(n-1)` of the `|S|^n` challenge vectors over a list `S` without
repetition. -/
theorem linear_batch_count (S : List F) (hS : S.Nodup) (E : Nat → F) (n k : Nat) (hk : k < n)
    (hE : E k ≠ zero) (c : F) :
    ((tuples S n).filter fun γ => decide (wsum γ E n = c)).length ≤ S.length ^ (n - 1) := by
  have hne : ∃ a, a ∈ (List.range n).map E ∧ a ≠ zero :=
    ⟨E k, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, hE⟩
  have hcount := Shared.affine_zero_count S hS ((List.range n).map E) c hne
  rw [List.length_map, List.length_range] at hcount
  have hsame : ((tuples S n).filter fun γ => decide (wsum γ E n = c))
      = (tuples S n).filter fun gs => decide (linComb c ((List.range n).map E) gs = zero) := by
    apply List.filter_congr
    intro γ _
    show decide (wsum γ E n = c) = decide (linComb c ((List.range n).map E) γ = zero)
    rw [Wide.linComb_add c, Wide.linComb_range]
    exact decide_eq_decide.mpr
      ⟨fun e => (congrArg (add c) e).trans (addSelf K c),
       fun e => (eq_of_add_eq_zero (addSelf K) e).symm⟩
  rw [hsame]
  exact le_pow_pred_of_mul_le (Nat.lt_of_le_of_lt (Nat.zero_le k) hk) (filter_tuples_le S _ n) hcount

/-- **Linear batching with squared challenges** (Lemma 2.3, second part): squaring is a bijection
of the field, so the same count holds for the weights `δ_k²`. -/
theorem squared_batch_count (S : List F) (hS : S.Nodup) (E : Nat → F) (n k : Nat) (hk : k < n)
    (hE : E k ≠ zero) (c : F) :
    ((tuples S n).filter fun δ => decide (wsum (sqs δ) E n = c)).length ≤ S.length ^ (n - 1) := by
  have h := linear_batch_count K (S.map fun x => mul x x)
    (nodup_map_on hS _ (fun x _ y _ e => sq_inj K e)) E n k hk hE c
  rw [tuples_map, List.filter_map, List.length_map, List.length_map] at h
  exact h

end Batching

/-! ## The packing protocol (equation (5), Figure 1, Theorem 3.4) -/

section Packing

variable {F : Type} [LawfulIntegralDomain F] (K : TraceField F)
include K

/-- The right side of (3): `Σ_{i < M} Σ_{j < m} R_{i,j} d_j(X_i)`, the bits read off the committed
elements `X_i`. -/
def unpackedEvaluation (M : Nat) (R : Nat → Nat → F) (X : Nat → F) : F :=
  sumTo (fun i => sumTo (fun j => if traceBits K.basis (X i) j then R i j else zero) K.dim) M

/-- The elements `Z_k = Σ_i Q_{i,k} X_i + ρ c_k` of (5), `Q_{i,k} = Σ_j d_k(R_{i,j}) dual j` and
`c_k = d_k(Y)`: linear in the committed `X_i`. -/
def packedClaims (M : Nat) (R : Nat → Nat → F) (X : Nat → F) (Y : F) (k : Nat) : F :=
  add (sumTo (fun i => mul (X i) (dualMask K.basis (fun j => traceBits K.basis (R i j) k))) M)
    (if traceBits K.basis Y k then K.c1 else zero)

/-- Lemma 3.3 at every coordinate: the trace of `Z_k` is coordinate `k` of the difference of the two
sides of (3). -/
theorem packedClaims_trace (M : Nat) (R : Nat → Nat → F) (X : Nat → F) (Y : F) (k : Nat) :
    K.basis.tr (packedClaims K M R X Y k)
      = traceBits K.basis (add (unpackedEvaluation K M R X) Y) k := by
  have target : K.basis.tr (if traceBits K.basis Y k then K.c1 else zero)
      = traceBits K.basis Y k := by
    cases h : traceBits K.basis Y k with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, K.basis.tr_zero]
    | true => simp only [↓reduceIte, K.tr_c1]
  have left : ∀ i,
      K.basis.tr (mul (X i) (dualMask K.basis (fun j => traceBits K.basis (R i j) k)))
        = xorTo (fun j => traceBits K.basis (R i j) k && traceBits K.basis (X i) j) K.dim := by
    intro i
    have lin := dualBasis_linear_trace_exact K.basis (fun j => traceBits K.basis (R i j) k)
      (traceBits K.basis (X i))
    rw [K.spans] at lin
    exact lin
  have right : ∀ i,
      K.basis.tr (mul (sumTo (fun j => if traceBits K.basis (X i) j then R i j else zero) K.dim)
          (K.basis.dual k))
        = xorTo (fun j => traceBits K.basis (R i j) k && traceBits K.basis (X i) j) K.dim := by
    intro i
    rw [sumTo_rmul, tr_sumTo]
    apply xorTo_congr
    intro j _
    show K.basis.tr (mul (if traceBits K.basis (X i) j then R i j else zero) (K.basis.dual k))
      = (traceBits K.basis (R i j) k && traceBits K.basis (X i) j)
    cases h : traceBits K.basis (X i) j with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, LawfulCommRing.zero_mul, K.basis.tr_zero,
        Bool.and_false]
    | true => simp only [↓reduceIte, Bool.and_true, traceBits]
  have hsum :
      K.basis.tr (sumTo (fun i =>
          mul (X i) (dualMask K.basis (fun j => traceBits K.basis (R i j) k))) M)
        = K.basis.tr (mul (unpackedEvaluation K M R X) (K.basis.dual k)) := by
    unfold unpackedEvaluation
    rw [sumTo_rmul, tr_sumTo, tr_sumTo]
    apply xorTo_congr
    intro i _
    exact (left i).trans (right i).symm
  unfold packedClaims
  rw [K.basis.tr_add, target, hsum]
  show _ = K.basis.tr (mul (add (unpackedEvaluation K M R X) Y) (K.basis.dual k))
  rw [right_distrib, K.basis.tr_add] <;> rfl

/-- A false evaluation claim leaves some `Z_k` of trace one. -/
theorem false_packing_has_trace_one (M : Nat) (R : Nat → Nat → F) (X : Nat → F) (Y : F)
    (bad : Y ≠ unpackedEvaluation K M R X) :
    ∃ k, k < K.dim ∧ K.basis.tr (packedClaims K M R X Y k) = true := by
  have nz : add (unpackedEvaluation K M R X) Y ≠ zero :=
    fun h => bad (eq_of_add_eq_zero (addSelf K) h).symm
  obtain ⟨k, hk, hb⟩ := dualBasis_nonzero_coordinate K.basis K.spans _ nz
  exact ⟨k, hk, (packedClaims_trace K M R X Y k).trans hb⟩

/-- A true evaluation claim makes every `Z_k` of trace zero. -/
theorem true_packing_has_trace_zero (M : Nat) (R : Nat → Nat → F) (X : Nat → F) (k : Nat) :
    K.basis.tr (packedClaims K M R X (unpackedEvaluation K M R X) k) = false := by
  rw [packedClaims_trace, addSelf K]
  show K.basis.tr (mul zero (K.basis.dual k)) = false
  rw [LawfulCommRing.zero_mul, K.basis.tr_zero]

end Packing

section Figure1

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] (K : TraceField F)
include K

/-- The verifier of Figure 1 on `n` claims: every element sent has trace zero (step 2), and the
batched linear relation `Σ γ_i (sent_i + Z_i) = 0` holds of the committed elements (step 4), `Z_i`
the true value of the linear form. -/
def bitpackAccept (n : Nat) (Z sent : Nat → F) (γ : List F) : Bool :=
  decide ((∀ i, i < n → K.basis.tr (sent i) = false) ∧
    wsum γ (fun i => add (sent i) (Z i)) n = zero)

/-- **Figure 1 is sound** (Theorem 3.4): for any committed `X`, coefficients `R` and a claim `Y` that
is not the evaluation, whatever the prover sends before the challenge, at most `|S|^(m-1)` of the
`|S|^m` challenge vectors are accepted. -/
theorem frigo_shelat_figure1_soundness (M : Nat) (R : Nat → Nat → F) (X : Nat → F) (Y : F)
    (bad : Y ≠ unpackedEvaluation K M R X) (sent : Nat → F) (S : List F) (hS : S.Nodup) :
    ((tuples S K.dim).filter (bitpackAccept K K.dim (packedClaims K M R X Y) sent)).length
      ≤ S.length ^ (K.dim - 1) := by
  obtain ⟨k, hk, hb⟩ := false_packing_has_trace_one K M R X Y bad
  cases hs : K.basis.tr (sent k) with
  | true =>
    rw [List.filter_eq_nil_iff.mpr (fun γ _ hacc => by
      have h := (of_decide_eq_true hacc).1 k hk
      rw [hs] at h
      exact absurd h (by decide))]
    exact Nat.zero_le _
  | false =>
    have nz : add (sent k) (packedClaims K M R X Y k) ≠ zero := by
      intro e
      have h := congrArg K.basis.tr e
      rw [K.basis.tr_add, hs, hb, K.basis.tr_zero] at h
      exact absurd h (by decide)
    refine Nat.le_trans (length_filter_mono _ _ _ (fun γ _ hacc => ?_))
      (linear_batch_count K S hS (fun i => add (sent i) (packedClaims K M R X Y i)) K.dim k hk nz
        zero)
    exact decide_eq_true (of_decide_eq_true hacc).2

/-- **Figure 1 is complete**: for a true claim the elements `Z_k` themselves are accepted at every
challenge. -/
theorem frigo_shelat_figure1_complete (M : Nat) (R : Nat → Nat → F) (X : Nat → F) (γ : List F) :
    bitpackAccept K K.dim (packedClaims K M R X (unpackedEvaluation K M R X))
      (packedClaims K M R X (unpackedEvaluation K M R X)) γ = true := by
  unfold bitpackAccept
  apply decide_eq_true
  refine ⟨fun i _ => true_packing_has_trace_zero K M R X i, ?_⟩
  unfold wsum
  apply sumTo_eq_zero
  intro i _
  show mul (γ.getD i zero) (add _ _) = zero
  rw [addSelf K, LawfulCommRing.mul_zero]

end Figure1

/-! ## The blinded batch with one square (Figure 2, Theorem 4.3) -/

section Blinded

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] (K : TraceField F)
include K

/-- The verifier of Figure 2 for `M` trace-zero claims `Z_k` (the true values of the linear forms
in the committed elements). Committed: the pads `t_k`, the mask `r` and `b` (an honest `b` is `r²`,
and nothing checks it). Sent before the challenge: `U_k`. Sent after it: `A`. Accepted when every
`U_k` has trace zero (step 3), `A = r + Σ δ_k t_k` (8), and
`A² + b + Σ δ_k² (U_k + Z_k + t_k) = 0` (9): two linear relations in the committed elements, and one
square of the opened `A`. -/
def blindedAccept (M : Nat) (Z U t : Nat → F) (r b : F) (δ : List F) (A : F) : Bool :=
  decide ((∀ k, k < M → K.basis.tr (U k) = false) ∧ A = add r (wsum δ t M) ∧
    add (mul A A) (add b (wsum (sqs δ) (fun k => add (add (U k) (Z k)) (t k)) M)) = zero)

/-- `E_k = U_k + Z_k + t_k² + t_k`: zero for the prover of Figure 2. -/
def blindedErrors (Z U t : Nat → F) (k : Nat) : F :=
  add (add (U k) (Z k)) (artinSchreier (t k))

/-- Substituting (8) in (9): an accepted challenge satisfies `Σ δ_k² E_k = r² + b`, and neither
side of that depends on the response. -/
theorem blindedAccept_batch (M : Nat) (Z U t : Nat → F) (r b : F) (δ : List F) (A : F)
    (h : blindedAccept K M Z U t r b δ A = true) :
    wsum (sqs δ) (blindedErrors Z U t) M = add (mul r r) b := by
  obtain ⟨_, e8, e9⟩ := of_decide_eq_true h
  rw [e8, sq_add (addSelf K), sq_wsum (addSelf K)] at e9
  have split : wsum (sqs δ) (blindedErrors Z U t) M
      = add (wsum (sqs δ) (fun k => add (add (U k) (Z k)) (t k)) M)
          (wsum (sqs δ) (fun k => mul (t k) (t k)) M) := by
    rw [← wsum_add]
    apply wsum_congr
    intro k _
    show add (add (U k) (Z k)) (add (mul (t k) (t k)) (t k))
      = add (add (add (U k) (Z k)) (t k)) (mul (t k) (t k))
    field_alg
  have key : ∀ W Q s c : F, add (add W Q) (add s c) = add (add s Q) (add c W) := by
    intro W Q s c
    field_alg
  rw [split]
  apply eq_of_add_eq_zero (addSelf K)
  rw [key]
  exact e9

omit [DecidableEq F] in
/-- A claim of trace one leaves a nonzero error, whatever the pads are. -/
theorem blinded_nonzero (Z U t : Nat → F) (k : Nat) (bad : K.basis.tr (Z k) = true)
    (hU : K.basis.tr (U k) = false) : blindedErrors Z U t k ≠ zero := by
  intro h
  have h' := congrArg K.basis.tr h
  rw [blindedErrors, K.basis.tr_add, K.basis.tr_add, hU, bad, tr_artinSchreier K,
    K.basis.tr_zero] at h'
  exact absurd h' (by decide)

/-- **The blinded batch of trace-zero claims is sound** (Figure 2, Theorem 4.3 of ePrint 2026/2770).
Fix `M` claims of which claim `k` has trace one, the messages `U`, the committed pads `t`, the mask
`r` and any `b` (it need not be `r²`), and let the response be any function of the challenge. Then
at most `|S|^(M-1)` of the `|S|^M` challenge vectors over a list `S` without repetition are accepted.
The verifier squares one element, `A`. -/
theorem frigo_shelat_batched_hilbert90_one_square (M : Nat) (Z U t : Nat → F) (r b : F)
    (k : Nat) (hk : k < M) (bad : K.basis.tr (Z k) = true) (answer : List F → F)
    (S : List F) (hS : S.Nodup) :
    ((tuples S M).filter fun δ => blindedAccept K M Z U t r b δ (answer δ)).length
      ≤ S.length ^ (M - 1) := by
  cases hU : K.basis.tr (U k) with
  | true =>
    rw [List.filter_eq_nil_iff.mpr (fun δ _ hacc => by
      have h := (of_decide_eq_true hacc).1 k hk
      rw [hU] at h
      exact absurd h (by decide))]
    exact Nat.zero_le _
  | false =>
    refine Nat.le_trans (length_filter_mono _ _ _ (fun δ _ hacc => ?_))
      (squared_batch_count K S hS (blindedErrors Z U t) M k hk (blinded_nonzero K Z U t k bad hU)
        (add (mul r r) b))
    exact decide_eq_true (blindedAccept_batch K M Z U t r b δ (answer δ) hacc)

/-- The prover of Figure 2 is accepted: with every `Z_k` of trace zero, messages
`U_k = Z_k + t_k² + t_k` (7), `b = r²` and the response `A = r + Σ δ_k t_k`. -/
theorem blindedAccept_honest (M : Nat) (Z U t : Nat → F) (r : F) (δ : List F)
    (hZ : ∀ k, k < M → K.basis.tr (Z k) = false)
    (hU : ∀ k, k < M → U k = add (Z k) (artinSchreier (t k))) :
    blindedAccept K M Z U t r (mul r r) δ (add r (wsum δ t M)) = true := by
  have cancel : ∀ z a s : F, add (add (add z (add a s)) z) s = a := by
    intro z a s
    have e : add (add (add z (add a s)) z) s = add (add (add z z) (add s s)) a := by field_alg
    rw [e, addSelf K, addSelf K, add_zero, zero_add]
  have e : wsum (sqs δ) (fun k => add (add (U k) (Z k)) (t k)) M
      = wsum (sqs δ) (fun k => mul (t k) (t k)) M := by
    apply wsum_congr
    intro k hk
    show add (add (U k) (Z k)) (t k) = mul (t k) (t k)
    rw [hU k hk]
    show add (add (add (Z k) (add (mul (t k) (t k)) (t k))) (Z k)) (t k) = mul (t k) (t k)
    exact cancel _ _ _
  unfold blindedAccept
  apply decide_eq_true
  refine ⟨fun k hk => ?_, rfl, ?_⟩
  · rw [hU k hk, K.basis.tr_add, hZ k hk, tr_artinSchreier K, Bool.xor_false]
  · rw [sq_add (addSelf K), sq_wsum (addSelf K), e]
    exact addSelf K _

/-- **The blinded batch is complete**: with every claim of trace zero, the prover of Figure 2 with
any pads `t` and mask `r` is accepted at every challenge. -/
theorem frigo_shelat_batched_hilbert90_complete (M : Nat) (Z t : Nat → F) (r : F) (δ : List F)
    (hZ : ∀ k, k < M → K.basis.tr (Z k) = false) :
    blindedAccept K M Z (fun k => add (Z k) (artinSchreier (t k))) t r (mul r r) δ
      (add r (wsum δ t M)) = true :=
  blindedAccept_honest K M Z _ t r δ hZ (fun _ _ => rfl)

/-- **Every trace-zero message is the honest prover's** (Lemma 4.1 once per claim): with every
claim of trace zero, any messages `U_k` of trace zero are `Z_k + t_k² + t_k` for some pads `t`, and
the prover with those pads is accepted at every challenge and mask. So the messages of Figure 2
range over exactly the vectors of trace-zero elements. -/
theorem frigo_shelat_batched_hilbert90_masks_onto (M : Nat) (Z U : Nat → F)
    (hZ : ∀ k, k < M → K.basis.tr (Z k) = false) (hU : ∀ k, k < M → K.basis.tr (U k) = false) :
    ∃ t : Nat → F, (∀ k, k < M → U k = add (Z k) (artinSchreier (t k))) ∧
      ∀ (r : F) (δ : List F), blindedAccept K M Z U t r (mul r r) δ (add r (wsum δ t M)) = true := by
  have ex : ∀ k, ∃ s : F, k < M → U k = add (Z k) (artinSchreier s) := by
    intro k
    by_cases hk : k < M
    · have h0 : K.basis.tr (add (U k) (Z k)) = false := by
        rw [K.basis.tr_add, hU k hk, hZ k hk, Bool.xor_false]
      obtain ⟨s, hs⟩ := (char2_trace_zero_iff_artin_schreier K _).mp h0
      refine ⟨s, fun _ => ?_⟩
      have e : add (Z k) (add (U k) (Z k)) = U k := by
        have e' : add (Z k) (add (U k) (Z k)) = add (U k) (add (Z k) (Z k)) := by field_alg
        rw [e', addSelf K, add_zero]
      show U k = add (Z k) (add (mul s s) s)
      rw [hs, e]
    · exact ⟨zero, fun h => absurd h hk⟩
  refine ⟨fun k => Classical.choose (ex k), fun k hk => Classical.choose_spec (ex k) hk, ?_⟩
  intro r δ
  exact blindedAccept_honest K M Z U _ r δ hZ (fun k hk => Classical.choose_spec (ex k) hk)

/-- **Figure 2 is sound for a packed evaluation** (Theorem 4.3): for a claim `Y` that is not the
evaluation of the committed `X`, at most `|S|^(m-1)` of the `|S|^m` challenge vectors are accepted,
for any messages, pads, mask, `b` and response function. -/
theorem frigo_shelat_figure2_soundness (M : Nat) (R : Nat → Nat → F) (X : Nat → F) (Y : F)
    (bad : Y ≠ unpackedEvaluation K M R X) (U t : Nat → F) (r b : F) (answer : List F → F)
    (S : List F) (hS : S.Nodup) :
    ((tuples S K.dim).filter fun δ =>
        blindedAccept K K.dim (packedClaims K M R X Y) U t r b δ (answer δ)).length
      ≤ S.length ^ (K.dim - 1) := by
  obtain ⟨k, hk, hb⟩ := false_packing_has_trace_one K M R X Y bad
  exact frigo_shelat_batched_hilbert90_one_square K K.dim _ U t r b k hk hb answer S hS

/-- **Figure 2 is complete for a packed evaluation**: for the true claim, the prover with any pads
and mask is accepted at every challenge. -/
theorem frigo_shelat_figure2_complete (M : Nat) (R : Nat → Nat → F) (X : Nat → F) (t : Nat → F)
    (r : F) (δ : List F) :
    blindedAccept K K.dim (packedClaims K M R X (unpackedEvaluation K M R X))
      (fun k => add (packedClaims K M R X (unpackedEvaluation K M R X) k) (artinSchreier (t k)))
      t r (mul r r) δ (add r (wsum δ t K.dim)) = true :=
  frigo_shelat_batched_hilbert90_complete K K.dim _ t r δ
    (fun k _ => true_packing_has_trace_zero K M R X k)

end Blinded

#assert_std_axioms binary_field_card dualBasis_bit_pluck_exact dualBasis_linear_trace_exact
  dualBasis_linear_bitClaim_iff_traceZero dualBasis_nonzero_coordinate tr_sq_of_basis
  char2_trace_zero_iff_artin_schreier linear_batch_count squared_batch_count packedClaims_trace
  frigo_shelat_figure1_soundness frigo_shelat_figure1_complete blindedAccept_batch
  frigo_shelat_batched_hilbert90_one_square frigo_shelat_batched_hilbert90_complete
  frigo_shelat_batched_hilbert90_masks_onto frigo_shelat_figure2_soundness
  frigo_shelat_figure2_complete

end Dsig.Crypto.Hilbert90TracePacking
