-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.Hilbert90TracePackingK192
import Dsig.Tactics.FieldAlg
import Dsig.Tactics.KernelDecide
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Crypto.Hilbert90TracePackingFrobenius` — the trace of a `TraceField` is the sum of the Frobenius powers

Frigo and shelat (ePrint 2026/2770, §3) recall that the trace of `GF(2^m)` is `Tr(z) = Σ_{s < m}
z^(2^s)` and then use only Lemma 3.1: it is additive, squaring fixes it, and some element has trace
one. `Dsig.Crypto.Hilbert90TracePacking.TraceField` asks for those three facts and a dual basis.
This file shows that they determine the map: it is the Frobenius sum.

* `frob_fixed`: `x^(2^m) = x` in a `TraceField` of dimension `m`: it has `2^m` elements
  (`binary_field_card`), and a finite domain satisfies Fermat's identity (`Dsig.BinField.fermat`).
* `trace_is_frobenius_sum`: in a `TraceField` of dimension `m` where the Frobenius sum of the
  element `c1` is one, `Σ_{s < m} x^(2^s)` is `1` when `tr x` holds and `0` otherwise. The sum is
  additive, fixed by squaring and has values in `{0, 1}`; by the dual basis such a map is
  `x ↦ tr (c x)` for one `c`, squaring fixes it only when `c² = c`, and it is not zero.
* `Trace192.trace_is_frobenius_sum`: for `GF(2^192)`, `Σ_{s < 192} x^(2^s)` is `1` or `0` as
  `Trace192.tr x` (two bits of the first word) says. The sum at `X^61` is 192 squarings in the
  kernel (`frobSumGo`, one pass).
-/

namespace Dsig.Crypto.Hilbert90TracePacking

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.BinField CommRingOps LawfulCommRing

namespace FrobeniusSum

section Powers

variable {F : Type} [LawfulCommRing F]

/-- `x^(2^s)`. -/
def frob (x : F) : Nat → F
  | 0 => x
  | s + 1 => mul (frob x s) (frob x s)

/-- `Σ_{s < n} x^(2^s)`. -/
def frobSum (x : F) (n : Nat) : F := sumTo (frob x) n

/-- The sum in one pass: `frobSumGo n p acc = acc + Σ_{s < n} p^(2^s)`. -/
def frobSumGo : Nat → F → F → F
  | 0, _, acc => acc
  | n + 1, p, acc => frobSumGo n (mul p p) (add acc p)

theorem frob_sq (x : F) : ∀ s, frob (mul x x) s = frob x (s + 1)
  | 0 => rfl
  | s + 1 => by
    show mul (frob (mul x x) s) (frob (mul x x) s) = mul (frob x (s + 1)) (frob x (s + 1))
    rw [frob_sq x s]

theorem sumTo_peel (f : Nat → F) : ∀ n, sumTo f (n + 1) = add (f 0) (sumTo (fun s => f (s + 1)) n)
  | 0 => by
    show add zero (f 0) = add (f 0) zero
    rw [zero_add, add_zero]
  | n + 1 => by
    show add (sumTo f (n + 1)) (f (n + 1))
      = add (f 0) (add (sumTo (fun s => f (s + 1)) n) (f (n + 1)))
    rw [sumTo_peel f n, add_assoc]

theorem frobSum_succ (x : F) (n : Nat) : frobSum x (n + 1) = add x (frobSum (mul x x) n) := by
  unfold frobSum
  rw [sumTo_peel]
  exact congrArg (add x) (sumTo_congr n (fun s _ => (frob_sq x s).symm))

theorem frobSumGo_eq : ∀ (n : Nat) (p acc : F), frobSumGo n p acc = add acc (frobSum p n)
  | 0, _, acc => (add_zero acc).symm
  | n + 1, p, acc => by
    show frobSumGo n (mul p p) (add acc p) = add acc (frobSum p (n + 1))
    rw [frobSumGo_eq n (mul p p) (add acc p), frobSum_succ, add_assoc]

theorem frob_eq_sqIter : ∀ (s : Nat) (x : F), frob x s = sqIter x s
  | 0, _ => rfl
  | s + 1, x => (frob_sq x s).symm.trans (frob_eq_sqIter s (mul x x))

variable (h2 : ∀ x : F, add x x = zero)
include h2

theorem frob_add (x y : F) : ∀ s, frob (add x y) s = add (frob x s) (frob y s)
  | 0 => rfl
  | s + 1 => by
    show mul (frob (add x y) s) (frob (add x y) s)
      = add (mul (frob x s) (frob x s)) (mul (frob y s) (frob y s))
    rw [frob_add x y s, sq_add h2]

theorem frobSum_add (x y : F) (n : Nat) :
    frobSum (add x y) n = add (frobSum x n) (frobSum y n) := by
  unfold frobSum
  rw [← sumTo_addFn]
  exact sumTo_congr n (fun s _ => frob_add h2 x y s)

/-- `(Σ x^(2^s))² = Σ (x²)^(2^s)`. -/
theorem frobSum_sq (x : F) (n : Nat) : mul (frobSum x n) (frobSum x n) = frobSum (mul x x) n := by
  unfold frobSum
  rw [sumTo_sq h2]
  exact sumTo_congr n (fun s _ => (frob_sq x s).symm)

/-- The sums at `x²` and at `x` differ by the two ends, `x^(2^n) + x`. -/
theorem frobSum_sq_shift (x : F) : ∀ n,
    add (frobSum (mul x x) n) (frobSum x n) = add (frob x n) x
  | 0 => by
    show add zero zero = add x x
    rw [h2 x, add_zero]
  | n + 1 => by
    have e : ∀ p q : F, add (add p x) (add q p) = add (add q x) (add p p) := by
      intro p q
      field_alg
    show add (add (frobSum (mul x x) n) (frob (mul x x) n)) (add (frobSum x n) (frob x n))
      = add (frob x (n + 1)) x
    rw [add_add_add_comm, frobSum_sq_shift x n, frob_sq, e, h2, add_zero]

end Powers

section Bit

variable {F : Type} [LawfulIntegralDomain F] (K : TraceField F)
include K

/-- Squaring fixes the Frobenius sum when `x^(2^m) = x`. -/
theorem frobSum_fixed (hfix : ∀ x : F, frob x K.dim = x) (x : F) :
    frobSum (mul x x) K.dim = frobSum x K.dim := by
  have h := frobSum_sq_shift (addSelf K) x K.dim
  rw [hfix, addSelf K] at h
  exact eq_of_add_eq_zero (addSelf K) h

/-- The Frobenius sum is `0` or `1`. -/
theorem frobSum_bit (hfix : ∀ x : F, frob x K.dim = x) (x : F) :
    frobSum x K.dim = zero ∨ frobSum x K.dim = one := by
  have h := frobSum_sq (addSelf K) x K.dim
  rw [frobSum_fixed K hfix] at h
  apply (artinSchreier_kernel K _).mp
  unfold artinSchreier
  rw [h, addSelf K]

end Bit

section Trace

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] (K : TraceField F)
include K

/-- Whether the Frobenius sum of `x` is one. -/
def frobBit (x : F) : Bool := decide (frobSum x K.dim = one)

theorem frobBit_add (hfix : ∀ x : F, frob x K.dim = x) (x y : F) :
    frobBit K (add x y) = (frobBit K x ^^ frobBit K y) := by
  have h01 : decide ((zero : F) = one) = false := decide_eq_false LawfulIntegralDomain.zero_ne_one
  have h11 : decide ((one : F) = one) = true := decide_eq_true rfl
  unfold frobBit
  rw [frobSum_add (addSelf K)]
  rcases frobSum_bit K hfix x with hx | hx <;> rcases frobSum_bit K hfix y with hy | hy <;>
    rw [hx, hy]
  · rw [add_zero, h01, Bool.xor_self]
  · rw [zero_add, h11, h01, Bool.false_xor]
  · rw [add_zero, h11, h01, Bool.xor_false]
  · rw [addSelf K, h01, h11, Bool.xor_self]

theorem frobBit_zero (hfix : ∀ x : F, frob x K.dim = x) : frobBit K zero = false := by
  have h := frobBit_add K hfix zero zero
  rw [add_zero, Bool.xor_self] at h
  exact h

theorem frobBit_sumTo (hfix : ∀ x : F, frob x K.dim = x) (f : Nat → F) : ∀ n,
    frobBit K (sumTo f n) = xorTo (fun i => frobBit K (f i)) n
  | 0 => frobBit_zero K hfix
  | n + 1 => by
    show frobBit K (add (sumTo f n) (f n)) = (xorTo (fun i => frobBit K (f i)) n ^^ frobBit K (f n))
    rw [frobBit_add K hfix, frobBit_sumTo hfix f n]

theorem frobBit_sq (hfix : ∀ x : F, frob x K.dim = x) (x : F) :
    frobBit K (mul x x) = frobBit K x := by
  unfold frobBit
  rw [frobSum_fixed K hfix]

/-- An additive map to `GF(2)` is the trace of a multiple: here the multiplier is
`Σ_j [the map at primal j] dual j`. -/
theorem frobBit_rep (hfix : ∀ x : F, frob x K.dim = x) (x : F) :
    frobBit K x
      = K.basis.tr (mul x (dualMask K.basis (fun j => frobBit K (K.basis.primal j)))) := by
  have hx := K.spans x
  have h1 : frobBit K (packBits K.basis (traceBits K.basis x))
      = xorTo (fun j => frobBit K (K.basis.primal j) && traceBits K.basis x j) K.dim := by
    unfold packBits
    rw [frobBit_sumTo K hfix]
    apply xorTo_congr
    intro j _
    show frobBit K (if traceBits K.basis x j then K.basis.primal j else zero)
      = (frobBit K (K.basis.primal j) && traceBits K.basis x j)
    cases h : traceBits K.basis x j with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, frobBit_zero K hfix, Bool.and_false]
    | true => simp only [↓reduceIte, Bool.and_true]
  have h2 := dualBasis_linear_trace_exact K.basis (fun j => frobBit K (K.basis.primal j))
    (traceBits K.basis x)
  rw [hx] at h1 h2
  exact h1.trans h2.symm

/-- Squaring is onto: it is injective on a finite field. -/
theorem sq_surj (w : F) : ∃ x : F, mul x x = w := by
  have d := nodup_map_on K.nodup (fun x : F => mul x x) (fun x _ y _ h => sq_inj K h)
  have sub : K.elems.map (fun x : F => mul x x) ⊆ K.elems := by
    intro x _
    exact K.cover x
  obtain ⟨x, _, e⟩ := List.mem_map.mp (full_subset d sub (List.length_map _) (K.cover w))
  exact ⟨x, e⟩

/-- `x^(2^m) = x`: Fermat's identity in a field of `2^m` elements. -/
theorem frob_fixed (x : F) : frob x K.dim = x := by
  rw [frob_eq_sqIter, sqIter_eq, ← binary_field_card K]
  exact fermat K.elems K.nodup K.cover x

/-- **The trace is the sum of the Frobenius powers.** In a `TraceField` of dimension `m` where the
Frobenius sum of `c1` is one, `Σ_{s < m} x^(2^s)` is one exactly when `tr x` holds, and zero
otherwise. Hypothesis: `hone`, one evaluation. -/
theorem trace_is_frobenius_sum (hone : frobSum K.c1 K.dim = one) (x : F) :
    frobSum x K.dim = if K.basis.tr x then one else zero := by
  have hfix : ∀ x : F, frob x K.dim = x := frob_fixed K
  obtain ⟨c, rep⟩ : ∃ c : F, ∀ y, frobBit K y = K.basis.tr (mul y c) := ⟨_, frobBit_rep K hfix⟩
  have key : ∀ y, K.basis.tr (mul (mul y y) (add c (mul c c))) = false := by
    intro y
    have e : mul (mul y y) (add c (mul c c)) = add (mul (mul y y) c) (mul (mul y c) (mul y c)) := by
      field_alg
    rw [e, K.basis.tr_add, K.tr_sq, ← rep, ← rep, frobBit_sq K hfix, Bool.xor_self]
  have all : ∀ w, K.basis.tr (mul w (add c (mul c c))) = false := by
    intro w
    obtain ⟨y, rfl⟩ := sq_surj K w
    exact key y
  have hc : add c (mul c c) = zero :=
    dualBasis_trace_nondegenerate K.basis K.spans _ (fun k _ => by
      show K.basis.tr (mul (add c (mul c c)) (K.basis.dual k)) = false
      rw [mul_comm (add c (mul c c))]
      exact all _)
  have hc01 : c = zero ∨ c = one := (artinSchreier_kernel K c).mp (by
    show add (mul c c) c = zero
    rw [add_comm (mul c c)]
    exact hc)
  have h1 : frobBit K K.c1 = true := decide_eq_true hone
  have hc1 : c = one := by
    rcases hc01 with h | h
    · rw [rep, h, LawfulCommRing.mul_zero, K.basis.tr_zero] at h1
      exact absurd h1 (by decide)
    · exact h
  have hφ : frobBit K x = K.basis.tr x := by rw [rep, hc1, mul_one]
  rcases frobSum_bit K hfix x with h0 | h0
  · have hf : frobBit K x = false := by
      unfold frobBit
      rw [h0]
      exact decide_eq_false LawfulIntegralDomain.zero_ne_one
    rw [hφ] at hf
    rw [h0, hf] <;> rfl
  · have ht : frobBit K x = true := by
      unfold frobBit
      rw [h0]
      exact decide_eq_true rfl
    rw [hφ] at ht
    rw [h0, ht] <;> rfl

end Trace

end FrobeniusSum

namespace Trace192

open FrobeniusSum

/-- The Frobenius sum of `X^61` is one. -/
theorem frobSum_c1 : frobSum (primal 61) 192 = one := by
  have h : frobSumGo 192 (primal 61) zero = (one : K192) := by kernel_decide
  rw [frobSumGo_eq, zero_add] at h
  exact h

/-- **`Trace192.tr` is the absolute trace of `GF(2^192)`**: `Σ_{s < 192} x^(2^s)` is one when
`tr x` holds and zero otherwise, for every `x`. -/
theorem trace_is_frobenius_sum (x : K192) : frobSum x 192 = if tr x then one else zero :=
  FrobeniusSum.trace_is_frobenius_sum field frobSum_c1 x

end Trace192

#assert_std_axioms FrobeniusSum.frob_fixed FrobeniusSum.trace_is_frobenius_sum Trace192.frobSum_c1
  Trace192.trace_is_frobenius_sum

end Dsig.Crypto.Hilbert90TracePacking
