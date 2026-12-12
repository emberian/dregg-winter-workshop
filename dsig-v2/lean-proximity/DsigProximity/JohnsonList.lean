module

public import CslibFrontier.Foundations.Data.Code.Johnson
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Lagrange

/-!
# The opening's level-`0` list bound (`[CWYZ26]` Lemma 3.2 for the committed word)

`Dsig.Spine.CWYZ26_AffineBaseFoldSound` bounds the list of the committed word by
`BinPcsShape.listBound`, which is `Dsig.ConcreteSecurity.BinPcsAffine.listBound?`: the polynomials
of degree at most `2^w` agreeing with the word on at least
`A_L = ceil(c n_0 / 2^20) - (2^(k+1) - 2)` of the `n_0 = 2^(w+r)` domain points number at most
`johnsonList n_0 A_L 2^w = floor(n_0 (A_L - 2^w) / (A_L^2 - n_0 2^w))`.

The set-family bound underneath (`[MS77]` Ch. 17 Theorem 3, the paper's Lemma 3.2) is
cslib-frontier's `Cslib.Code.card_mul_sub_le_of_le_card_of_card_inter_le`. This module supplies
the code-specific step (two distinct polynomials of degree at most `d` agree on at most `d` points of
an injective domain) and states the bound for the opening: any field, any injective domain (the
`GF(2)`-subspace of `GF(2^64)` is one), and, in `card_le_listBound_subfield`, a word with symbols in
a subfield `K` and polynomials with coefficients in an extension `E` (table symbols in `GF(2^64)`,
challenges and folds in `GF(2^320)`).

`johnsonList`, `ceilDiv`, `agreementBits` and `listBound?` are the definitions of
`Dsig.ConcreteSecurity.BinPcsAffine` (`dsig-v2/lean/Dsig/ConcreteSecurity/BinPcsAffine.lean`),
copied with their bodies unchanged: that tree is on another toolchain and cannot be imported here.
-/

@[expose] public section

open Polynomial Finset

namespace DsigProximity

/-- `Dsig.ConcreteSecurity.BinPcsAffine.johnsonList`, unchanged. -/
def johnsonList (n agree inter : Nat) : Option Nat :=
  if agree ≤ inter then none
  else if agree * agree ≤ n * inter then none
  else some (n * (agree - inter) / (agree * agree - n * inter))

/-- `Dsig.ConcreteSecurity.BinPcsAffine.agreementBits`, unchanged. -/
def agreementBits : Nat := 20

/-- `Dsig.ConcreteSecurity.BinPcsAffine.ceilDiv`, unchanged. -/
def ceilDiv (x y : Nat) : Nat := (x + y - 1) / y

/-- `Dsig.ConcreteSecurity.BinPcsAffine.listBound?`, unchanged. -/
def listBound? (w r f c : Nat) : Option Nat :=
  let n := 2 ^ (w + r)
  let loss := 2 ^ (w - f + 1) - 2
  let a0 := ceilDiv (c * n) (2 ^ agreementBits)
  if a0 < loss then none else johnsonList n (a0 - loss) (2 ^ w)

/-- The level-`0` agreement threshold `A_L` of `listBound?`. -/
def listAgree (w r f c : Nat) : Nat :=
  ceilDiv (c * 2 ^ (w + r)) (2 ^ agreementBits) - (2 ^ (w - f + 1) - 2)

theorem listBound?_eq (w r f c : Nat) (h : ¬ ceilDiv (c * 2 ^ (w + r)) (2 ^ agreementBits) <
    2 ^ (w - f + 1) - 2) :
    listBound? w r f c = johnsonList (2 ^ (w + r)) (listAgree w r f c) (2 ^ w) := by
  simp only [listBound?, listAgree, h, ↓reduceIte]

/-- What `johnsonList n a t = some l` says. -/
theorem johnsonList_spec {n a t l : Nat} (h : johnsonList n a t = some l) :
    t < a ∧ n * t < a * a ∧ l = n * (a - t) / (a * a - n * t) := by
  unfold johnsonList at h
  split_ifs at h with h1 h2
  exact ⟨by omega, by omega, (Option.some.inj h).symm⟩

section Agreement

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] [DecidableEq ι]

/-- The points where `P` agrees with the word `w` on the domain `dom`. -/
def agreeSet (dom : ι → F) (w : ι → F) (P : F[X]) : Finset ι :=
  univ.filter fun i => P.eval (dom i) = w i

/-- Two polynomials of degree at most `d` that agree with a word on more than `d` common points of
an injective domain are equal. -/
theorem eq_of_card_inter_agreeSet_gt {dom : ι → F} (hdom : Function.Injective dom) {w : ι → F}
    {d : Nat} {P Q : F[X]} (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hcard : d < #(agreeSet dom w P ∩ agreeSet dom w Q)) : P = Q := by
  refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (agreeSet dom w P ∩ agreeSet dom w Q)
    (fun _ _ _ _ h => hdom h) ?_ ?_
  · calc (P - Q).degree ≤ ((P - Q).natDegree : WithBot Nat) := degree_le_natDegree
      _ ≤ (d : WithBot Nat) := by
          exact_mod_cast (natDegree_sub_le P Q).trans (max_le hP hQ)
      _ < _ := by exact_mod_cast hcard
  · intro i hi
    simp only [agreeSet, mem_inter, mem_filter, mem_univ, true_and] at hi
    rw [hi.1, hi.2]

/-- **The Reed–Solomon list bound in `[MS77]` form.** Polynomials of degree at most `d`, each
agreeing with the word `w` on at least `a` points of an injective domain of `n` points, number
`L` with `L (a^2 - n d) ≤ n (a - d)`. -/
theorem card_mul_le_of_agree {dom : ι → F} (hdom : Function.Injective dom) (w : ι → F)
    {d a : Nat} (Ps : Finset F[X]) (hdeg : ∀ P ∈ Ps, P.natDegree ≤ d)
    (hagree : ∀ P ∈ Ps, a ≤ #(agreeSet dom w P)) :
    #Ps * (a ^ 2 - Fintype.card ι * d) ≤ Fintype.card ι * (a - d) := by
  refine Cslib.Code.card_mul_sub_le_of_le_card_of_card_inter_le Ps (agreeSet dom w) hagree ?_
  intro P hP Q hQ hne
  by_contra hlt
  exact hne (eq_of_card_inter_agreeSet_gt hdom (w := w) (hdeg P hP) (hdeg Q hQ) (by omega))

/-- **The list bound at `johnsonList`.** If `johnsonList n a d = some l`, at most `l` polynomials of
degree at most `d` agree with `w` on at least `a` of the `n` points. -/
theorem card_le_johnsonList {dom : ι → F} (hdom : Function.Injective dom) (w : ι → F)
    {d a l : Nat} (hl : johnsonList (Fintype.card ι) a d = some l) (Ps : Finset F[X])
    (hdeg : ∀ P ∈ Ps, P.natDegree ≤ d) (hagree : ∀ P ∈ Ps, a ≤ #(agreeSet dom w P)) :
    #Ps ≤ l := by
  obtain ⟨-, hgt, rfl⟩ := johnsonList_spec hl
  have h := card_mul_le_of_agree hdom w Ps hdeg hagree
  rw [sq] at h
  exact (Nat.le_div_iff_mul_le (by omega)).mpr h

end Agreement

/-- **The opening's list bound.** For a shape with `w` word variables, rate `2^-r`, `f` final
variables and query agreement `c / 2^20` whose `listBound?` is `some l`: over any field, on any
injective domain of `n_0 = 2^(w+r)` points, at most `l` polynomials of degree at most `2^w` agree
with a word on `A_L = listAgree w r f c` points. This is the first clause of
`CWYZ26_AffineBaseFoldSound` for the list of all such polynomials. -/
theorem card_le_listBound {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] [DecidableEq ι]
    {w r f c l : Nat} (hl : listBound? w r f c = some l) (hn : Fintype.card ι = 2 ^ (w + r))
    {dom : ι → F} (hdom : Function.Injective dom) (word : ι → F) (Ps : Finset F[X])
    (hdeg : ∀ P ∈ Ps, P.natDegree ≤ 2 ^ w)
    (hagree : ∀ P ∈ Ps, listAgree w r f c ≤ #(agreeSet dom word P)) :
    #Ps ≤ l := by
  have hlt : ¬ ceilDiv (c * 2 ^ (w + r)) (2 ^ agreementBits) < 2 ^ (w - f + 1) - 2 := by
    intro h
    simp only [listBound?, h, ↓reduceIte, reduceCtorEq] at hl
  rw [listBound?_eq w r f c hlt, ← hn] at hl
  exact card_le_johnsonList hdom word hl Ps hdeg hagree

/-- **The opening's list bound with subfield symbols.** The committed word has symbols in `K`
(`GF(2^64)`) on an injective domain in `K` (a `GF(2)`-subspace), and the list members are
polynomials over an extension `E` (`GF(2^320)`) evaluated at the embedded points; agreement means
`P(x) = w(x)` in `E`. -/
theorem card_le_listBound_subfield {K E ι : Type*} [Field K] [Field E] [Algebra K E] [Fintype ι]
    [DecidableEq E] [DecidableEq ι] {w r f c l : Nat} (hl : listBound? w r f c = some l)
    (hn : Fintype.card ι = 2 ^ (w + r)) {dom : ι → K} (hdom : Function.Injective dom)
    (word : ι → K) (Ps : Finset E[X]) (hdeg : ∀ P ∈ Ps, P.natDegree ≤ 2 ^ w)
    (hagree : ∀ P ∈ Ps, listAgree w r f c ≤
      #(univ.filter fun i => P.eval (algebraMap K E (dom i)) = algebraMap K E (word i))) :
    #Ps ≤ l :=
  card_le_listBound hl hn ((algebraMap K E).injective.comp hdom) (fun i => algebraMap K E (word i))
    Ps hdeg hagree

/-- The shipped plan row with `bitVars = 24` (`wordVars = 18`, rate `2^-3`, `9` final variables,
agreement `381697 / 2^20`; `dsig-v2/lean/Dsig/ConcreteSecurity/BinPcsShipped.lean`) has
`A_L = 762372` on `n_0 = 2^21` points and a list bound of `33`: its hypothesis is met, so
`card_le_listBound` applies to it. -/
theorem row24_listBound : listAgree 18 3 9 381697 = 762372 ∧ listBound? 18 3 9 381697 = some 33 := by
  decide

/-- The row with `bitVars = 13` (`wordVars = 7`, rate `2^-1`, `6` final variables, agreement
`786433 / 2^20`): `A_L = 191` of `2^8` points, list bound `4`. -/
theorem row13_listBound : listAgree 7 1 6 786433 = 191 ∧ listBound? 7 1 6 786433 = some 4 := by
  decide

end DsigProximity
