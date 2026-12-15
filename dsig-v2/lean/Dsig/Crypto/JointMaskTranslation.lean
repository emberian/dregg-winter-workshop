import Dsig.Prelude.ProbabilisticRelationalHoare

/-!
# Joint masking by a binary matrix factorization

At fixed public coins, stack every residual bit into one vector. For example, the
claim-batch test in `dsig-slab/src/zk.rs` packs 320 bits per active slot. Columns of
`A` describe admissible data changes and columns of `B` describe mask changes.
A certificate `B X = A` gives a simultaneous translation for every data change.
Repeated or dependent output bits need no independent masks.

This is an alternative sufficient condition to the single five-limb coupling
surjectivity hypothesis of `Dsig.Crypto.UniformZkWholeProofHvzk`. It uses only
binary linearity and the same finite permutation argument. Instantiating it requires
deriving the actual joint maps, proving that the whole observation factors through
them and checking the certificate. The result does not model Fiat–Shamir or the
hiding of unopened Merkle leaves.
-/

namespace Dsig.Crypto.JointMaskTranslation

set_option autoImplicit false

open Dsig.Prelude.ProbabilisticRelationalHoare

variable {d m k : Nat}

/-- Binary matrix with `n` columns and `k` rows. -/
abbrev Matrix (n k : Nat) := Fin n → BitVec k

private def combine : (n : Nat) → Matrix n k → (Fin n → Bool) → BitVec k
  | 0, _, _ => 0#k
  | n + 1, A, f =>
    combine n (fun i => A i.castSucc) (fun i => f i.castSucc) ^^^
      (if f (Fin.last n) then A (Fin.last n) else 0#k)

/-- Matrix-vector product with column zero selected by the low bit. -/
def applyBits (A : Matrix d k) (x : BitVec d) : BitVec k :=
  combine d A (fun i => x.getLsbD i.val)

private theorem xor_swap (a b c : BitVec k) :
    (a ^^^ b) ^^^ c = (a ^^^ c) ^^^ b := by
  rw [BitVec.xor_assoc, BitVec.xor_comm b c, ← BitVec.xor_assoc]

private theorem select_xor (c : BitVec k) (a b : Bool) :
    (if a ^^ b then c else 0#k) =
      (if a then c else 0#k) ^^^ (if b then c else 0#k) := by
  cases a <;> cases b <;> simp

private theorem combine_xor (n : Nat) (A : Matrix n k) (f g : Fin n → Bool) :
    combine n A (fun i => f i ^^ g i) = combine n A f ^^^ combine n A g := by
  induction n with
  | zero => simp [combine]
  | succ n ih =>
    simp only [combine, ih _ (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [select_xor, ← BitVec.xor_assoc, xor_swap _ _ (if f (Fin.last n) then _ else _),
      BitVec.xor_assoc (_ ^^^ _)]

theorem applyBits_xor (A : Matrix d k) (x y : BitVec d) :
    applyBits A (x ^^^ y) = applyBits A x ^^^ applyBits A y := by
  unfold applyBits
  simp only [BitVec.getLsbD_xor]
  exact combine_xor d A (fun i => x.getLsbD i.val) (fun i => y.getLsbD i.val)

theorem applyBits_zero (A : Matrix d k) : applyBits A (0#d) = 0#k := by
  simpa only [BitVec.xor_self] using applyBits_xor A (0#d) (0#d)

/-- Check `B X = A` on the columns. The number of checks is linear in the
number of data bits, independent of how many data vectors there are. -/
def check (A : Matrix d k) (B : Matrix m k) (X : Matrix d m) : Bool :=
  (List.finRange d).all fun i => applyBits B (X i) == A i

private theorem compose_combine (B : Matrix m k) (n : Nat)
    (X : Matrix n m) (f : Fin n → Bool) :
    applyBits B (combine n X f) = combine n (fun i => applyBits B (X i)) f := by
  induction n with
  | zero => exact applyBits_zero B
  | succ n ih =>
    rw [combine, applyBits_xor, ih, combine]
    cases f (Fin.last n) <;> simp [applyBits_zero]

theorem check_sound (A : Matrix d k) (B : Matrix m k) (X : Matrix d m)
    (hc : check A B X = true) (x : BitVec d) :
    applyBits B (applyBits X x) = applyBits A x := by
  have h : (fun i => applyBits B (X i)) = A := by
    funext i
    exact eq_of_beq (List.all_eq_true.mp hc i (List.mem_finRange i))
  exact (compose_combine B d X (fun i => x.getLsbD i.val)).trans
    (congrArg (fun C => combine d C (fun i => x.getLsbD i.val)) h)

/-- Translation on the actual finite uniform tape space, including the empty tape. -/
def translate (u : BitVec m) (r : Fin (2 ^ m)) : Fin (2 ^ m) :=
  (BitVec.ofFin r ^^^ u).toFin

theorem translate_involutive (u : BitVec m) (r : Fin (2 ^ m)) :
    translate u (translate u r) = r := by
  simp only [translate, BitVec.ofFin_toFin, BitVec.xor_assoc,
    BitVec.xor_self, BitVec.xor_zero, BitVec.toFin_ofFin]

/-- `post` may include the public offset, view-dependent rejection, or any
deterministic processing shared by both experiments. -/
def experiment {O : Type} (A : Matrix d k) (B : Matrix m k) (post : BitVec k → O)
    (x : BitVec d) : Dist (2 ^ m) O :=
  fun r => post (applyBits A x ^^^ applyBits B (BitVec.ofFin r))

theorem joint_translation {O : Type} (A : Matrix d k) (B : Matrix m k)
    (X : Matrix d m) (hc : check A B X = true) (post : BitVec k → O)
    (x y : BitVec d) (r : Fin (2 ^ m)) :
    experiment A B post x r =
      experiment A B post y (translate (applyBits X (x ^^^ y)) r) := by
  unfold experiment translate
  rw [BitVec.ofFin_toFin, applyBits_xor B, check_sound A B X hc, applyBits_xor A]
  rw [← BitVec.xor_assoc, xor_swap _ _ (applyBits A x ^^^ applyBits A y),
    BitVec.xor_comm (applyBits A x) (applyBits A y), ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem joint_uniform_eq_mass {O : Type} (A : Matrix d k) (B : Matrix m k)
    (X : Matrix d m) (hc : check A B X = true) (post : BitVec k → O)
    (x y : BitVec d) (D : O → Bool) :
    (experiment A B post x).mass D = (experiment A B post y).mass D := by
  refine prhl_bijection_eq_mass _ _ _ (translate (applyBits X (x ^^^ y))) ?_
    (joint_translation A B X hc post x y) D
  intro i j hij
  simpa only [translate_involutive] using congrArg (translate (applyBits X (x ^^^ y))) hij

/-- A single mask bit hides two identical output bits. Neither a right inverse
onto both bits nor a factorization that simply drops the data bit exists. -/
theorem duplicate_output_example :
    let A : Matrix 1 2 := fun _ => 3#2
    let X : Matrix 1 1 := fun _ => 1#1
    check A A X = true ∧
    check A A (fun _ => 0#1) = false ∧
    (∀ r : BitVec 1, applyBits A r ≠ 1#2) ∧
    ∀ (x y : BitVec 1) (D : BitVec 2 → Bool),
      (experiment A A id x).mass D = (experiment A A id y).mass D := by
  intro A X
  have hc : check A A X = true := by decide +revert
  refine ⟨hc, ?_, ?_, joint_uniform_eq_mass A A X hc id⟩
  · decide +revert
  · intro r
    unfold applyBits
    simp only [combine, BitVec.zero_xor]
    split <;> decide +revert

end Dsig.Crypto.JointMaskTranslation

#assert_std_axioms
  Dsig.Crypto.JointMaskTranslation.check_sound
  Dsig.Crypto.JointMaskTranslation.translate_involutive
  Dsig.Crypto.JointMaskTranslation.joint_translation
  Dsig.Crypto.JointMaskTranslation.joint_uniform_eq_mass
  Dsig.Crypto.JointMaskTranslation.duplicate_output_example
