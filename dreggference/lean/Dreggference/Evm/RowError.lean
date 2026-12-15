-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Std
import Dsig.BinField.BinExt

/-!
Finite challenge tapes for the extra public checks on the experimental JSP2
route. At every clean prefix, at most the stated number of next draws may
escape the induction. Both the exceptional set and the continuation are
allowed to depend on this prefix. No independence of *error events* is needed.
The local field identities and the reduction from Keccak to this
interactive experiment are separate obligations.
-/
namespace Dreggference.Evm.RowError
set_option autoImplicit false

-- A Boolean leaf records false acceptance. Each outgoing branch represents
-- one possible uniform draw. Early halts can pad the rest with ignored draws.
inductive Tree (q : Nat) : List Nat → Type where
  | stop (error : Bool) : Tree q []
  | draw {d : Nat} {ds : List Nat} (next : Fin q → Tree q ds) : Tree q (d :: ds)

variable {q : Nat} {ds : List Nat}

def count {ds : List Nat} : Tree q ds → Nat
  | .stop error => if error then 1 else 0
  | .draw next => ((List.finRange q).map fun i => count (next i)).sum

-- Hypotheses required of an application. Only clean children need a local
-- proof. On an exceptional challenge all remaining tapes may be bad.
def Covered {ds : List Nat} : Tree q ds → Prop
  | .stop error => error = false
  | @Tree.draw _ d _ next =>
      ∃ exceptional : Fin q → Bool,
        ((List.finRange q).filter exceptional).length ≤ d ∧
        ∀ i, exceptional i = false → Covered (next i)

open Dsig.BinField Dsig.Piop

-- Number the draws by the little-endian value of the first 32 bytes.
-- Zero padding contributes no additional entropy. Repeated division
-- makes the four limb equalities independent of EVM word ordering.
def packedDraw (i : Fin (2^256)) : BinExt320 :=
  let b := 2^64
  BinExt320.ofWords i.val (i.val/b) (i.val/b/b) (i.val/b/b/b) 0

theorem packedDraw_injective : Function.Injective packedDraw := by
  intro i j h
  have limbs := congrArg (fun x : BinExt320 => x.val) h
  simp only [packedDraw, BinExt320.ofWords, List.cons.injEq] at limbs
  have same (a b : Nat) (e : GF2_64.ofNat a = GF2_64.ofNat b) :
      a % 2^64 = b % 2^64 := congrArg GF2_64.val e
  have a := same _ _ limbs.1
  have b := same _ _ limbs.2.1
  have c := same _ _ limbs.2.2.1
  have d := same _ _ limbs.2.2.2.1
  apply Fin.ext
  omega

-- Algebraic interface for the actual tower. Supply a nonzero polynomial
-- at each clean prefix, before the draw. The polynomial can be 1 if this
-- prefix has no exceptional choices. Its values outside the image of the
-- challenge encoding are irrelevant.
def Defects (draw : Fin q → BinExt320) {ds : List Nat} : Tree q ds → Prop
  | .stop error => error = false
  | @Tree.draw _ d _ next =>
    ∃ p : UniPoly BinExt320,
      p.coeffs.length ≤ d+1 ∧ (∃ c ∈ p.coeffs, c ≠ CommRingOps.zero) ∧
      ∀ i, p.eval (draw i) ≠ CommRingOps.zero → Defects draw (next i)

theorem roots_cover (draw : Fin q → BinExt320) (inj : Function.Injective draw)
    (t : Tree q ds) (h : Defects draw t) : Covered t := by
  induction t with
  | stop => exact h
  | @draw d ds next ih =>
    obtain ⟨p, len, nonzero, clean⟩ := h
    have distinct : ((List.finRange q).map draw).Nodup :=
      List.Pairwise.map draw (fun _ _ ne eq => ne (inj eq)) (List.nodup_finRange q)
    have bound := schwartzZippel_roots_le_deg d p _ distinct len nonzero
    rw [List.filter_map, List.length_map] at bound
    refine ⟨fun i => decide (p.eval (draw i) = CommRingOps.zero), bound, ?_⟩
    intro i hi
    exact ih i (clean i (of_decide_eq_false hi))

private theorem sumBound {α : Type} (xs : List α) (f : α → Nat) (limit : Nat)
    (h : ∀ i, f i ≤ limit) :
    (xs.map f).sum ≤ xs.length * limit := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.length_cons, List.sum_cons, Nat.succ_mul]
    have := h a
    omega

theorem volume (t : Tree q ds) : count t ≤ q^ds.length := by
  induction t with
  | stop error => cases error <;> simp [count]
  | @draw d ds next ih =>
    simp only [count, List.length_cons, Nat.pow_succ]
    simpa only [List.length_finRange, Nat.mul_comm q] using
      sumBound (List.finRange q) (fun i => count (next i)) (q^ds.length) ih

private theorem splitBound {α : Type} (xs : List α) (f : α → Nat) (bad : α → Bool)
    (scale clean all : Nat)
    (hc : ∀ i, bad i = false → scale * f i ≤ clean) (ha : ∀ i, scale * f i ≤ all) :
    scale * (xs.map f).sum ≤ xs.length * clean + (xs.filter bad).length * all := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases e : bad a with
    | false =>
      have := hc a e
      simp only [List.map_cons, List.length_cons, List.sum_cons, Nat.succ_mul,
        Nat.mul_add, List.filter_cons, e, Bool.false_eq_true, ite_false]
      omega
    | true =>
      have := ha a
      simp only [List.map_cons, List.length_cons, List.sum_cons, Nat.succ_mul,
        Nat.mul_add, List.filter_cons, e, ite_true]
      omega

-- For q > 0 this is Pr[false accept] ≤ ds.sum / q. All products are
-- integers, so even a full 320-bit alphabet requires no floating arithmetic.
theorem adaptive_count (t : Tree q ds) (h : Covered t) :
    q * count t ≤ ds.sum * q^ds.length := by
  induction t with
  | stop error => simp [Covered] at h; simp [count, h]
  | @draw d ds next ih =>
    obtain ⟨exceptional, size, clean⟩ := h
    have step := splitBound (List.finRange q) (fun i => count (next i)) exceptional
      q (ds.sum * q^ds.length) (q * q^ds.length)
      (fun i good => ih i (clean i good)) (fun i => Nat.mul_le_mul_left q (volume (next i)))
    rw [List.length_finRange] at step
    refine Nat.le_trans step (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ size) _) ?_)
    rw [List.sum_cons, List.length_cons, Nat.pow_succ, Nat.add_mul]
    apply Nat.le_of_eq
    ac_rfl

-- Independent child suffixes may be checked in either order. A changed
-- order still needs its own coverage proof for the prefixes it exposes.
private theorem perm_sum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

theorem interleaved_count {order : List Nat} (t : Tree q order) (h : Covered t)
    (perm : order.Perm ds) : q * count t ≤ ds.sum * q^ds.length := by
  rw [← perm_sum perm, ← perm.length_eq]
  exact adaptive_count t h

-- A single curve for six layers, then nine column rounds and six
-- successive Frobenius lines. The H(x) claim adds no verifier draw.
def layers : List Nat := [1, 23 * (6 - 1)]
def phi : List Nat := List.replicate 9 2 ++ List.replicate 6 21
def solo := layers ++ phi

-- One first leaf, then extra leaves each with one merge. Only one final
-- curve decision, but every child needs a separate phi check.
def stream (extra : Nat) : List Nat :=
  [22] ++ (List.replicate extra [22,45]).flatten ++ layers ++
    (List.replicate (extra+1) phi).flatten

private theorem copies (xs : List Nat) (n : Nat) :
    (List.replicate n xs).flatten.sum = n * xs.sum ∧
    (List.replicate n xs).flatten.length = n * xs.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.sum_append,
      List.length_append, ih.1, ih.2, Nat.succ_mul]
    omega

theorem solo_budget : solo.sum = 260 ∧ solo.length = 17 := by decide

theorem stream_budget (extra : Nat) :
    (stream extra).sum = 282 + 211 * extra ∧ (stream extra).length = 18 + 17 * extra := by
  have hp : phi.sum = 144 ∧ phi.length = 15 := by decide
  simp only [stream, List.sum_append, List.length_append, (copies _ _).1,
    (copies _ _).2, hp.1, hp.2, layers, List.sum_cons, List.length_cons, List.length_nil,
    List.sum_nil]
  omega

theorem pair_count (t : Tree q (stream 1)) (h : Covered t) :
    q * count t ≤ 493 * q^35 := by
  simpa only [(stream_budget 1).1, (stream_budget 1).2] using adaptive_count t h

theorem pair_over_native_field (draw : Fin q → BinExt320) (inj : Function.Injective draw)
    (t : Tree q (stream 1)) (h : Defects draw t) :
    q * count t ≤ 493 * q^35 :=
  pair_count t (roots_cover draw inj t h)

theorem pair_packed (t : Tree (2^256) (stream 1)) (h : Defects packedDraw t) :
    2^256 * count t ≤ 493 * (2^256)^35 :=
  pair_over_native_field packedDraw packedDraw_injective t h

-- Convert the integer count to a power-of-two target, still before
-- Fiat-Shamir. No oracle budget or digest length enters this statement.
theorem tape_target (bits : Nat) (t : Tree q ds) (h : Covered t)
    (positive : 0 < q) (fits : 2^bits * ds.sum ≤ q) :
    2^bits * count t ≤ q^ds.length := by
  apply Nat.le_of_mul_le_mul_left _ positive
  rw [Nat.mul_left_comm]
  have mult := Nat.mul_le_mul_left (2^bits) (adaptive_count t h)
  rw [← Nat.mul_assoc (2^bits) ds.sum] at mult
  exact Nat.le_trans mult (Nat.mul_le_mul_right _ fits)

theorem stream_target (extra : Nat) (bounded : extra < 64)
    (t : Tree (2^256) (stream extra)) (h : Covered t) :
    2^242 * count t ≤ (2^256)^(stream extra).length := by
  apply tape_target _ _ h (by decide)
  rw [(stream_budget extra).1]
  have := Nat.mul_le_mul_left (2^242) (show 282 + 211 * extra ≤ 13575 by omega)
  exact Nat.le_trans this (by decide)

-- Integer comparisons only. Here we insert the aggregate interactive
-- numerator into the repository's accounting.rs formula, hypothetically
-- treating it as round-by-round error. No reduction establishes that move.
def qromScreen (target logT rounds numerator width digest : Nat) : Bool :=
  let t := 2^logT
  let left := 320 * (t+rounds+1) * (t+rounds) * numerator * 2^digest
  let right := 6380 * t^3 * 2^width
  decide (2^target * 1016071 * (left + right) ≤ 1000000 * 2^width * 2^digest)

def classicalScreen (target numerator width digest : Nat) : Bool :=
  let t := 2^64
  decide (2^target * (t * numerator * 2^digest + 4 * t^2 * 2^width) ≤
    2^width * 2^digest)

def pilot (costs : List Nat) (width digest : Nat) : Bool :=
  qromScreen 80 40 costs.length costs.sum width digest &&
  classicalScreen 104 costs.sum width digest

def stronger (costs : List Nat) (width digest : Nat) : Bool :=
  qromScreen 128 64 costs.length costs.sum width digest &&
  classicalScreen 200 costs.sum width digest

theorem pilot_arithmetic :
    pilot solo 256 256 = true ∧ pilot (stream 1) 256 256 = true ∧
    pilot (stream 63) 256 256 = true := by decide +kernel

-- Even a single unit of degree fails the stronger arithmetic screen,
-- granting the 384-bit digest parameter and charging only one round.
theorem short_challenge :
    qromScreen 128 64 1 1 256 384 = false ∧
    classicalScreen 200 1 256 384 = false ∧
    stronger solo 256 256 = false ∧ stronger (stream 1) 256 256 = false := by
  decide +kernel

-- Thresholds for this arithmetic with the stronger digest fixed.
theorem widths_at_384 :
    stronger solo 272 384 = false ∧ stronger solo 273 384 = true ∧
    stronger (stream 1) 273 384 = false ∧ stronger (stream 1) 274 384 = true ∧
    stronger (stream 63) 278 384 = false ∧ stronger (stream 63) 279 384 = true := by
  decide +kernel

theorem full_width_arithmetic :
    stronger solo 320 384 = true ∧ stronger (stream 1) 320 384 = true ∧
    stronger (stream 63) 320 384 = true ∧ stronger (stream 1) 320 256 = false := by
  decide +kernel

#print axioms pair_packed
#print axioms roots_cover
#print axioms pair_over_native_field
#print axioms adaptive_count
#print axioms interleaved_count
#print axioms stream_budget
#print axioms pair_count
#print axioms stream_target
#print axioms pilot_arithmetic
#print axioms short_challenge
#print axioms widths_at_384
#print axioms full_width_arithmetic
end Dreggference.Evm.RowError
