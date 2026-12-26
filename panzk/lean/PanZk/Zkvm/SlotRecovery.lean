-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SlotEncryption
import Dsig.Piop.TwistNodes
import Dsig.Piop.TwistSharedField

/-! # Recombination of a packed polynomial tape

A tape consists of the values of a polynomial at t fixed points.
Member i gets its evaluation at the member's point. One interpolation
recovers the whole tape from any t of these values. The slot model
uses additive masks on the member evaluations and on the body. This
is a correctness result for the field layer, assuming the wraps have
decoded to their field symbols. -/

namespace PanZk.Zkvm.SlotEncryption.Packed

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open PanZk.Zkvm.BlindSequencing
open PanZk.Zkvm.FractalSolanaSquared (cnt)
set_option autoImplicit false

variable {F : Type} [LawfulField F] [DecidableEq F] {t n : Nat}

abbrev Tape (F : Type) (t : Nat) := Fin t → F

structure Layout (F : Type) (n t : Nat) where
  point : Nat → F
  member : Nat → F
  positive : 0 < t
  enough : t ≤ n
  points : NodesDistinct point t
  members : NodesDistinct member n

variable (L : Layout F n t)

def tapePoly (τ : Tape F t) : UniPoly F :=
  lagrangePoly L.point (fun i => if h : i < t then τ ⟨i, h⟩ else zero) t

def share (τ : Tape F t) (i : Nat) : F := (tapePoly L τ).eval (L.member i)

def recover (seats : List Nat) (values : Nat → F) : Tape F t :=
  fun j => interpAt (fun i => L.member (seats.getD i 0)) values t (L.point j.val)

theorem recover_eq (τ : Tape F t) (seats : List Nat) (values : Nat → F)
    (size : t ≤ seats.length) (nd : seats.Nodup) (bounds : ∀ i ∈ seats, i < n)
    (h : ∀ i, i < t → values i = share L τ (seats.getD i 0)) :
    recover L seats values = τ := by
  have hd : NodesDistinct (fun i => L.member (seats.getD i 0)) t := by
    intro i j hi hj he
    have il := Nat.lt_of_lt_of_le hi size
    have jl := Nat.lt_of_lt_of_le hj size
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem il,
      List.getElem?_eq_getElem jl, Option.getD_some] at he
    have eq := L.members _ _ (bounds _ (List.getElem_mem il)) (bounds _ (List.getElem_mem jl)) he
    exact (List.Nodup.idxOf_getElem nd i il).symm.trans
      ((congrArg (fun a => seats.idxOf a) eq).trans (List.Nodup.idxOf_getElem nd j jl))
  funext j
  unfold recover
  rw [← eval_eq_interpAt _ values t L.positive hd (tapePoly L τ)
    (lagrangePoly_length _ _ _ L.positive) (fun i hi => (h i hi).symm),
    tapePoly, lagrangePoly_eval_node _ _ _ L.points j.val j.isLt, dite_eq_left j.isLt]

def envelope (pad : Tape F t → F) : Envelope (Tape F t) F F F where
  wrap := share L
  recombine w :=
    let seats := (List.range n).filter fun i => (w i).isSome
    if t ≤ seats.length then some (recover L seats fun i => (w (seats.getD i 0)).getD zero)
    else none
  body τ b := some (add b (pad τ))

theorem envelope_recombines (pad : Tape F t → F) : Recombines (envelope L pad) n t := by
  intro τ A ha
  rw [cnt_eq_filter] at ha
  have eq : ((List.range n).filter fun i => (seen n (share L τ) A i).isSome) =
      (List.range n).filter A := by
    refine List.filter_congr fun i hi => ?_
    cases h : A i <;> simp [seen, List.mem_range.mp hi, h]
  let seats := (List.range n).filter A
  have bound : ∀ i ∈ seats, i < n := fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
  simp only [envelope, eq, ite_eq_left ha]
  refine congrArg some (recover_eq L τ seats _ ha (List.nodup_range.filter _) bound ?_)
  intro i hi
  have il : i < seats.length := Nat.lt_of_lt_of_le hi ha
  have hm : seats.getD i 0 ∈ seats := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem il, Option.getD_some]
    exact List.getElem_mem il
  rw [seen, ite_eq_left ⟨bound _ hm, (List.mem_filter.mp hm).2⟩]
  rfl

/-- A release gives its seat number and the field mask for that seat. -/
def cipher (key : Nat → F) (pad : Tape F t → F) :
    Cipher (Tape F t) F (List F × F) (Nat × F) where
  t := t
  valid ks := decide ((ks.map Prod.fst).Nodup ∧ ∀ k ∈ ks, k.1 < n ∧ k.2 = key k.1)
  encrypt τ m :=
    ((List.range n).map (fun i => sub (share L τ i) (key i)), sub m (pad τ))
  read τ c := some (add c.2 (pad τ))
  tapeOf ks c := some (recover L (ks.map Prod.fst) fun i =>
    let k := ks.getD i (0, zero)
    add (c.1.getD k.1 zero) k.2)

variable (key : Nat → F) (pad : Tape F t → F)

theorem cipher_reads : Reads (cipher L key pad) := by
  intro τ m
  exact congrArg some (sub_add_cancel m (pad τ))

theorem cipher_recovers : Recovers (cipher L key pad) := by
  intro ks τ m len good
  change ks.length = t at len
  obtain ⟨nd, ok⟩ := of_decide_eq_true good
  refine congrArg some (recover_eq L τ (ks.map Prod.fst) _ (by simp [len]) nd ?_ ?_)
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
    exact (ok k hk).1
  · intro i hi
    have il : i < ks.length := by omega
    have ⟨lt, he⟩ := ok _ (List.getElem_mem il)
    simp [cipher, List.getD_eq_getElem?_getD, il, lt, he, sub_add_cancel]

theorem open_recovered (ks : List (Nat × F)) (τ : Tape F t) (m : F)
    (len : ks.length = t) (valid : (cipher L key pad).valid ks = true) :
    (cipher L key pad).openK ks ((cipher L key pad).encrypt τ m) = some (τ, m) :=
  openK_seal (cipher_recovers L key pad) (cipher_reads L key pad) len valid

open Dsig.BinField Dsig.Piop.Twist.Shared


/-- A two-of-three layout over the workshop's 192-bit field. -/
def twoOfThree : Layout K192 3 2 where
  point := k192Node
  member i := k192Node (2 + i)
  positive := by decide
  enough := by decide
  points := k192Node_distinct _ (by decide)
  members := by
    intro i j hi hj e
    have eq := k192Node_inj (i := 2 + i) (j := 2 + j) (by omega) (by omega) e
    omega

/-- Nonconsecutive seats, supplied in reverse order. -/
theorem reversed_seats (layout : Layout F 3 2) (k : Nat → F) (mask : Tape F 2 → F) (τ : Tape F 2) (m : F) :
    (cipher layout k mask).openK [(2, k 2), (0, k 0)]
      ((cipher layout k mask).encrypt τ m) = some (τ, m) := by
  refine open_recovered layout k mask _ τ m rfl ?_
  simp [cipher]

#assert_std_axioms reversed_seats
#assert_std_axioms recover_eq envelope_recombines cipher_reads cipher_recovers open_recovered
end PanZk.Zkvm.SlotEncryption.Packed
