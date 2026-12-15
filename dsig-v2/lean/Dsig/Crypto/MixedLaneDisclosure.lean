import Dsig.BinField.BinExt
import Dsig.Tactics.StdAxioms

/-!
# Disclosure when the mixed message is followed by all lanes

In the bit-matrix proposal, H = aᵀMv + bᵀMt and S = M(t + cv).
Together with the claimed V = bᵀMv they disclose aᵀMv for every c.
This is a fixed-coins obstruction to hiding for this choice of messages.
The proof does not assume any commitment, hash or Fiat–Shamir model.
-/

namespace Dsig.Crypto.MixedLaneDisclosure

set_option autoImplicit false
open Dsig.Piop Dsig.BinField CommRingOps LawfulCommRing

abbrev Bits := Nat → Nat → Bool

section General

variable {F : Type} [LawfulCommRing F]

/-- Only the first n coordinates enter. -/
def dot (a u : Nat → F) : Nat → F
  | 0 => zero
  | n + 1 => add (dot a u n) (mul (a n) (u n))

/-- Matrix-vector product with the first m columns of a bit table. -/
def project (m : Nat) (M : Bits) (t : Nat → F) (i : Nat) : F :=
  dot (fun j => if M i j then one else zero) t m

def mix (t v : Nat → F) (c : F) (i : Nat) := add (t i) (mul c (v i))

theorem dot_mix (n : Nat) (a t v : Nat → F) (c : F) :
    dot a (mix t v c) n = add (dot a t n) (mul c (dot a v n)) := by
  induction n with
  | zero => rw [dot, dot, dot, mul_zero, add_zero]
  | succ n ih =>
    rw [dot, ih, dot, dot, mix, left_distrib, left_distrib, add_add_add_comm,
        ← mul_assoc (a n) c, mul_comm (a n) c, mul_assoc]

theorem project_mix (m : Nat) (M : Bits) (t v : Nat → F) (c : F) :
    project m M (mix t v c) = mix (project m M t) (project m M v) c := by
  funext i
  exact dot_mix m (fun j => if M i j then one else zero) t v c

/-- Either public weight vector can be applied to the sent lanes S. -/
theorem lanes (n m : Nat) (M : Bits) (w t v : Nat → F) (c : F) :
    dot w (project m M (mix t v c)) n =
      add (dot w (project m M t) n) (mul c (dot w (project m M v) n)) := by
  rw [project_mix, dot_mix]

def mixed (n m : Nat) (M : Bits) (a b t v : Nat → F) :=
  add (dot a (project m M v) n) (dot b (project m M t) n)

/-- Public computation on H, S and the bank claim V. -/
def recover (n : Nat) (b : Nat → F) (c H : F) (S : Nat → F) (V : F) :=
  add H (add (dot b S n) (mul c V))

/-- No division by the challenge, and no need for the bit claim P. -/
theorem disclosure (char2 : ∀ x : F, add x x = zero)
    (n m : Nat) (M : Bits) (a b t v : Nat → F) (c : F) :
    recover n b c (mixed n m M a b t v) (project m M (mix t v c))
        (dot b (project m M v) n) = dot a (project m M v) n := by
  rw [recover, lanes, add_assoc, char2, add_zero, mixed, add_assoc, char2, add_zero]

end General

#assert_std_axioms dot_mix project_mix lanes disclosure

section Bank

variable {F : Type} [LawfulCommRing F]

/-- Two nonzero positions allowed, followed by zeroes. -/
def pair (x y : F) : Nat → F
  | 0 => x
  | 1 => y
  | _ + 2 => zero

private theorem dot_pair (n : Nat) (w : Nat → F) (x y : F) :
    dot w (pair x y) (n + 2) = add (mul (w 0) x) (mul (w 1) y) := by
  induction n with
  | zero => simp only [dot, pair, zero_add]
  | succ n ih => rw [dot, ih, pair, mul_zero, add_zero]

/-- For d=false the first two words are zero. For d=true they are
1 and X. Every remaining bit is free, including any blinding data. -/
def withBank (d : Bool) (rest : Bits) (i : Nat) : Nat → Bool
  | 0 => if i = 0 then d else false
  | 1 => if i = 1 then d else false
  | j + 2 => rest i j

private theorem bank_projection (m : Nat) (β : F) (d : Bool) (rest : Bits) :
    project (m + 2) (withBank d rest) (pair β one) =
        pair (if d then β else zero) (if d then one else zero) := by
  funext i
  rw [project, dot_pair]
  match i with
  | 0 | 1 | _ + 2 => cases d <;>
      simp [withBank, pair, zero_mul, one_mul, zero_add, add_zero]

/-- A query v = (β, 1, 0, …) reads the two changed bits with a-weighted
difference βa₀ + a₁. This vanishes for b starting with (1, β). -/
theorem bank_read (n m : Nat) (β : F) (d : Bool) (rest : Bits) (w : Nat → F) :
    dot w (project (m + 2) (withBank d rest) (pair β one)) (n + 2) =
      if d then add (mul β (w 0)) (w 1) else zero := by
  rw [bank_projection, dot_pair]
  cases d <;> simp [mul_one, mul_zero, add_zero, mul_comm]

/-- Even independent choices of all other columns cannot align the two
views if the indicated minor is nonzero. Only the transmitted lanes
i < n+2 are used. -/
theorem views_separate (char2 : ∀ x : F, add x x = zero)
    (n m : Nat) (β c : F) (a b t : Nat → F) (r s : Bits)
    (b0 : b 0 = one) (b1 : b 1 = β) (hne : add (mul β (a 0)) (a 1) ≠ zero) :
    let v := pair β one
    let M := withBank false r
    let N := withBank true s
    dot b (project (m + 2) M v) (n + 2) = dot b (project (m + 2) N v) (n + 2) ∧
      (mixed (n + 2) (m + 2) M a b t v ≠ mixed (n + 2) (m + 2) N a b t v ∨
       dot b (project (m + 2) M (mix t v c)) (n + 2) ≠
       dot b (project (m + 2) N (mix t v c)) (n + 2)) := by
  intro v M N
  have hv : dot b (project (m + 2) M v) (n + 2) = dot b (project (m + 2) N v) (n + 2) := by
    simp only [M, N, v, bank_read, b0, b1, mul_one, char2, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hv, ?_⟩
  apply Classical.or_iff_not_imp_left.mpr
  intro h hS
  have hH := Classical.byContradiction h
  have hM := disclosure char2 (n + 2) (m + 2) M a b t v c
  have hN := disclosure char2 (n + 2) (m + 2) N a b t v c
  unfold recover at hM hN
  rw [hH, hS, hv, hN] at hM
  apply hne
  simpa only [M, N, v, bank_read, Bool.false_eq_true, ↓reduceIte] using hM

end Bank
#assert_std_axioms bank_read views_separate

section Concrete

private theorem char_two (x : BinExt320) : add x x = zero := by
  have two : add (one : BinExt320) one = zero := by decide +kernel
  rw [← mul_one x, ← left_distrib, two, mul_zero]

/-- The ordinary packed-word basis embedded in the extension. -/
def basis (i : Nat) : BinExt320 := BinExt320.ofWords (2 ^ i) 0 0 0 0

def beta : BinExt320 := ⟨[GF2_64.X, zero, zero, zero, zero], rfl⟩

private theorem basis0 : basis 0 = one := by decide +kernel
private theorem basis1 : basis 1 = beta := by decide +kernel
private theorem beta_ne_zero : beta ≠ zero := by decide +kernel

/-- A Boolean high point selecting column 2, outside the two bank words. -/
def third (j : Nat) : BinExt320 := if j = 2 then one else zero

/-- The zero matrix versus the packed words (1, X, X, 0, …). -/
def exampleRest (d : Bool) (i j : Nat) : Bool := if i = 1 ∧ j = 0 then d else false

private theorem dot_third (m : Nat) (w : Nat → BinExt320) :
    dot w third (m + 3) = w 2 := by
  induction m with
  | zero => simp [dot, third, mul_one, mul_zero, add_zero, zero_add]
  | succ m ih =>
    rw [dot, ih, third, ite_eq_right (by omega), mul_zero, add_zero]

private theorem example_project (m : Nat) (d : Bool) :
    project (m + 3) (withBank d (exampleRest d)) third =
        pair zero (if d then one else zero) := by
  funext i
  rw [project, dot_third]
  match i with
  | 0 | 1 | _ + 2 => simp [withBank, exampleRest, pair]

private theorem example_claims (n m : Nat) (d : Bool) :
    let M := withBank d (exampleRest d)
    let a : Nat → BinExt320 := pair one zero
    let v := pair beta one
    dot a (project (m + 3) M third) (n + 2) = zero ∧
    dot basis (project (m + 3) M v) (n + 2) = zero ∧
    mixed (n + 2) (m + 3) M a basis third v = zero := by
  intro M a v
  have read := bank_read n (m + 1) beta d (exampleRest d)
  unfold mixed
  rw [show m + 3 = m + 1 + 2 from rfl, read basis, read a,
      example_project m d, dot_pair, dot_pair]
  cases d <;> simp [a, pair, basis0, basis1, mul_zero, mul_one,
    zero_add, add_zero, char_two]

/-- Both diagonal claims and H agree exactly. The verifier still
distinguishes the tables by bᵀS, for every c including zero. Here a and
t are equality weights at Boolean points. The chosen sparse v witnesses
failure of a universal hiding claim, with no frequency claim about v. -/
theorem counterexample (c : BinExt320) :
    let M := withBank false (exampleRest false)
    let N := withBank true (exampleRest true)
    let a : Nat → BinExt320 := pair one zero
    let v := pair beta one
    dot a (project 16384 M third) 64 = dot a (project 16384 N third) 64 ∧
    dot basis (project 16384 M v) 64 = dot basis (project 16384 N v) 64 ∧
    mixed 64 16384 M a basis third v = mixed 64 16384 N a basis third v ∧
    dot basis (project 16384 M (mix third v c)) 64 ≠
      dot basis (project 16384 N (mix third v c)) 64 := by
  intro M N a v
  obtain ⟨p, u, h⟩ := example_claims 62 16381 false
  obtain ⟨p', u', h'⟩ := example_claims 62 16381 true
  have sep := views_separate char_two 62 16382 beta c a basis third
    (exampleRest false) (exampleRest true) basis0 basis1 (by
      simpa only [a, pair, mul_one, add_zero] using beta_ne_zero)
  exact ⟨p.trans p'.symm, u.trans u'.symm, h.trans h'.symm,
    sep.2.resolve_left (fun bad => bad (h.trans h'.symm))⟩

end Concrete

#assert_std_axioms counterexample

end Dsig.Crypto.MixedLaneDisclosure
