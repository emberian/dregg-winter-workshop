-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenRows
import PanZk.Zkvm.WordSlab
import Dsig.Piop.TwistChar2

/-! Transpose the actual WordLin, with its shifts and constants. A missing
source contributes zero. Repeated sources add in the challenge field. -/

namespace PanZk.Zkvm.HiddenWordBits
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit
open WordCompile HiddenAligned HiddenPointer
set_option autoImplicit false

def laneSrc (src dst : Bool) (r : UInt8) (sh : Bool) (b : Nat) : Option Nat :=
  let i := if dst then b - 32 else b
  let k := if sh then i - 1 else i
  let a := r.toNat % 32
  if (if dst then 32 ≤ b else b < 32) ∧ (sh = true → 0 < i) then
    some ((if src then 32 else 0) + (if k < 32 - a then a + k else k - (32 - a)))
  else none

theorem lane_eval (s d : Bool) (r : UInt8) (sh : Bool) (x : BitVec 64) (b : Nat) (hb : b < 64) :
    ((ShiftOp.laneRot32 s d r sh).eval x).getLsbD b = (laneSrc s d r sh b).elim false x.getLsbD := by
  have get (k : Nat) (hk : k < 32) :
      ((getLane32 s x).rotateRight (r.toNat % 32)).getLsbD k =
        x.getLsbD ((if s then 32 else 0) + (if k < 32 - r.toNat % 32 then r.toNat % 32 + k
          else k - (32 - r.toNat % 32))) := by
    rw [BitVec.getLsbD_rotateRight_of_lt (Nat.mod_lt _ (by decide : 0 < 32))]
    cases s <;> simp only [getLane32, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, ite_true, Bool.false_eq_true, ite_false]
    all_goals split
    all_goals first | simp [show r.toNat % 32 + k < 32 by omega] | simp [show k - (32 - r.toNat % 32) < 32 by omega]
  have enabled (k : Nat) (hk : k < 32) :
      (if sh then ((getLane32 s x).rotateRight (r.toNat % 32)) <<< 1 else
        (getLane32 s x).rotateRight (r.toNat % 32)).getLsbD k =
      (if sh = true → 0 < k then
        some ((if s then 32 else 0) +
          (if (if sh then k - 1 else k) < 32 - r.toNat % 32 then r.toNat % 32 + (if sh then k - 1 else k)
           else (if sh then k - 1 else k) - (32 - r.toNat % 32))) else none).elim false x.getLsbD := by
    cases sh
    · simpa only [Bool.false_eq_true, false_implies, ite_false, ite_true, Option.elim] using get k hk
    · by_cases h : k = 0
      · subst k; simp
      · simp only [ite_true, true_implies, BitVec.getLsbD_shiftLeft, hk, decide_true, Bool.true_and,
          show ¬ k < 1 by omega, decide_false, Bool.not_false, show 0 < k by omega, Option.elim]
        exact get _ (by omega)
  cases d <;> by_cases lo : b < 32 <;>
    simp only [ShiftOp.eval,putLane32,BitVec.getLsbD_append,laneSrc, Bool.false_eq_true,
      ite_false,ite_true,lo,show 32 ≤ b ↔ ¬ b < 32 by omega, true_and, false_and, not_true, not_false_eq_true]
  all_goals first | exact enabled _ (by omega) | simp

def source (op : ShiftOp) (b : Nat) : Option Nat :=
  match op with
  | .laneRot32 s d r sh => laneSrc s d r sh b
  | other => (WordSlab.shiftToSlab? other).bind fun t => t.src b

theorem source_eval (op : ShiftOp) (x : BitVec 64) (b : Nat) (hb : b < 64) :
    (op.eval x).getLsbD b = (source op b).elim false x.getLsbD ∧
      ∀ i, source op b = some i → i < 64 := by
  cases e : WordSlab.shiftToSlab? op with
  | some a =>
    rw [← WordSlab.shiftToSlab?_inv e, slabShiftToWord_eval]
    have eq : source (slabShiftToWord a) b = a.src b := by cases a <;> rfl
    rw [eq]
    exact ⟨a.getLsbD_eval x b hb, a.src_lt b hb⟩
  | none =>
    cases op <;> simp only [WordSlab.shiftToSlab?, reduceCtorEq] at e
    case laneRot32 s d r sh =>
      refine ⟨lane_eval s d r sh x b hb, fun i hi => ?_⟩
      simp only [source, laneSrc] at hi
      cases d <;> cases sh <;> cases s <;> simp at hi <;> split at hi <;> omega

variable {R : Type} [LawfulField R]

theorem bit_xor (h2 : Char2 R) (x y : Bool) :
    (bitVal (x ^^ y) : R) = add (bitVal x) (bitVal y) := by
  cases x <;> cases y <;> simp [bitVal, h2, zero_add, add_zero]

def addr (h : AHost) (w b : Nat) := b + 2^6 * (w % 2^h.wv)

def coeff (h : AHost) (b : Nat) : List (Nat × ShiftOp) → Nat → R
  | [], _ => zero
  | (w,op)::ts, x => add (if (source op b).map (addr h w) = some x then one else zero) (coeff h b ts x)

def segment (n : Nat) (h : AHost) (W : Nat → Nat) (u x : Nat) : R :=
  PointerLink.One.bits W (x + 2^h.stride * (u + 2^h.m * (h.sel % 2^(n-(h.stride+h.m)))))

def words (n : Nat) (h : AHost) (W : Nat → Nat) (u w : Nat) := BitVec.ofNat 64 (W (hostWord n h w u))

theorem segment_addr (n : Nat) (h : AHost) (W : Nat → Nat) (u w b : Nat) (hb : b < 64) :
    (segment n h W u (addr h w b) : R) = bitVal ((words n h W u w).getLsbD b) := by
  have eq : addr h w b + 2^h.stride * (u + 2^h.m * (h.sel % 2^(n-(h.stride+h.m)))) =
      b + 2^6 * hostWord n h w u := by
    simp only [addr, AHost.stride, Nat.pow_add, hostWord, Nat.left_distrib, Nat.mul_assoc, Nat.add_assoc]
  rw [segment,eq,bits_at W b _ hb]
  simp only [words, BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]

theorem shifted (n : Nat) (h : AHost) (W : Nat → Nat) (u w : Nat) (op : ShiftOp) (b : Nat) (hb : b < 64) :
    sumTo (fun x => mul (if (source op b).map (addr h w) = some x then one else zero)
      (segment n h W u x : R)) (2^h.stride) =
      bitVal ((op.eval (words n h W u w)).getLsbD b) := by
  obtain ⟨e,lt⟩ := source_eval op (words n h W u w) b hb
  rw [e]
  cases hs : source op b with
  | none =>
    exact sumTo_eq_zero _ fun i _ => by simp [zero_mul]
  | some j =>
    have hj := lt j hs
    have hlt : addr h w j < 2^h.stride := by
      have := Nat.mod_lt w (Nat.two_pow_pos h.wv)
      unfold addr AHost.stride
      rw [Nat.pow_add]; omega
    rw [sumTo_single (k := addr h w j) _ hlt (fun i _ hi => by simp [Ne.symm hi,zero_mul])]
    simp [one_mul, segment_addr n h W u w j hj]

theorem affine (h2 : Char2 R) (n : Nat) (h : AHost) (W : Nat → Nat) (u b : Nat) (hb : b < 64) (l : WordLin) :
    bitVal ((l.eval (words n h W u)).getLsbD b) = add (bitVal (l.constWord.getLsbD b))
      (sumTo (fun x => mul (coeff h b l.terms x : R) (segment n h W u x)) (2^h.stride)) := by
  obtain ⟨c,ts⟩ := l
  induction ts generalizing c with
  | nil =>
    simp only [WordLin.eval,List.foldl_nil,coeff,zero_mul,sumTo_eq_zero _ (fun _ _ => rfl),add_zero]
  | cons t ts ih =>
    obtain ⟨w,op⟩ := t
    rw [show (WordLin.mk c ((w,op)::ts)).eval (words n h W u) =
        (WordLin.mk (c ^^^ op.eval (words n h W u w)) ts).eval (words n h W u) from rfl, ih]
    simp only [BitVec.getLsbD_xor,bit_xor h2, coeff, right_distrib, sumTo_add, shifted n h W u w op b hb, add_assoc]

#assert_std_axioms lane_eval source_eval bit_xor segment_addr shifted affine
end PanZk.Zkvm.HiddenWordBits
