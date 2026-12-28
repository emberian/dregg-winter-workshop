-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleVerifiedStep
import Dsig.Emit.Duplex

/-! # The D12 Machine subcomputation installed at a verified Cycle leaf

The first of six folds is checked in 32 lanes of the Base. The following
five folds are the slot-zero polynomial. Its 111 coordinates are scalar
slots, *not* an embedding of the cubic field into the quintic field.
The reduction below recovers the equality to the packed value absorbed
by the transcript. It does not establish the rest of the hiding verifier.
-/
namespace PanZk.Zkvm.CycleRenewLeaf

open CycleVerifiedStep CycleBase CycleCounter CycleWork LineFold
open Dsig.Sheetpan (Seg)

set_option autoImplicit false

structure Triple where
  a : E
  b : E
  c : E

/-- The six products in machine_leaf::products, reduced modulo X³+X+1
by machine_leaf::result. -/
def fold (l h r : Triple) : Triple :=
  let x := l.a + h.a
  let y := l.b + h.b
  let z := l.c + h.c
  let xx := x * r.a
  let yy := y * r.b
  let zz := z * r.c
  let xy := (x+y) * (r.a+r.b)
  let xz := (x+z) * (r.a+r.c)
  let yz := (y+z) * (r.b+r.c)
  ⟨l.a + xx + yy + zz + yz, l.b + xx + xy + yz, l.c + xx + yy + xz⟩

def pack (v : Triple) : E :=
  let y := Dsig.BinField.BinExt320.ofWords 0 1 0 0 0
  v.a + y * (v.b + y * v.c)

/-- Adjacent pairs first, exactly one new challenge triple per round. -/
def reduce (lanes draws : Nat → Triple) : Nat → Nat → Triple
  | 0, i => lanes i
  | n+1, i => fold (reduce lanes draws n (2*i)) (reduce lanes draws n (2*i+1)) (draws n)

def triple (x : Nat → E) (i : Nat) : Triple := ⟨x i, x (i+1), x (i+2)⟩

def remaining (x : ι → E) : E :=
  let t := triple (CycleStep.coord x)
  pack (reduce (fun i => t (3*i)) (fun i => t (96 + 3*i)) 5 0)

private structure Degree (n : Nat) (v : (ι → E) → Triple) : Prop where
  a : Bounded n (fun x => (v x).a)
  b : Bounded n (fun x => (v x).b)
  c : Bounded n (fun x => (v x).c)

private theorem fold_degree {n : Nat} {l h r : (ι → E) → Triple}
    (a : Degree n l) (b : Degree n h) (c : Degree 1 r) :
    Degree (n+1) (fun x => fold (l x) (h x) (r x)) := by
  have x := a.a.add b.a
  have y := a.b.add b.b
  have z := a.c.add b.c
  have xx := x.times c.a
  have yy := y.times c.b
  have zz := z.times c.c
  have xy := (x.add y).times (c.a.add c.b)
  have xz := (x.add z).times (c.a.add c.c)
  have yz := (y.add z).times (c.b.add c.c)
  exact ⟨((((a.a.le (Nat.le_succ _)).add xx).add yy).add zz).add yz,
    (((a.b.le (Nat.le_succ _)).add xx).add xy).add yz,
    (((a.c.le (Nat.le_succ _)).add xx).add yy).add xz⟩

private theorem coord_degree (j : Nat) : Bounded 1 (fun x : ι → E => CycleStep.coord x j) := by
  by_cases h : j < 222
  · simp only [CycleStep.coord, dite_eq_left h]
    exact LineFold.coord _
  · simp only [CycleStep.coord, dite_eq_right h]
    exact KeyWeightDegree.zero_bounded _

private theorem triple_degree (j : Nat) : Degree 1 (fun x => triple (CycleStep.coord x) j) :=
  ⟨coord_degree _, coord_degree _, coord_degree _⟩

private theorem reduce_degree (n i : Nat) :
    Degree (n+1) (fun x =>
      reduce (fun j => triple (CycleStep.coord x) (3*j))
        (fun j => triple (CycleStep.coord x) (96 + 3*j)) n i) := by
  induction n generalizing i with
  | zero => exact triple_degree _
  | succ n ih => exact fold_degree (ih _) (ih _) (triple_degree _)

theorem degree : Bounded 6 remaining := by
  have h := reduce_degree 5 0
  have y := LineFold.const (ι := ι) (Dsig.BinField.BinExt320.ofWords 0 1 0 0 0)
  exact h.a.add (y.mul (h.b.add (y.mul h.c (by decide))) (by decide))

/-! ## The actual receiver segment -/

def slot (w : Seg) (i : Nat) : E := ext5 w (8*i)
def lane (w : Seg) (i : Nat) : Triple := triple (slot w) (16 * (i/2) + 3 * (i%2))
def challenge (w : Seg) (k : Nat) : Triple := triple (slot w) (16 * (32+k))
def first (w : Seg) (i : Nat) : Triple := triple (slot w) (16*i+12)

/-- The six multiplication and three linear row equations on lane i.
The three outputs are advice here. -/
def laneRows (p : Nat → E) (a b r : Triple) : Prop :=
  let x := a.a + b.a
  let y := a.b + b.b
  let z := a.c + b.c
  p 6 = x*r.a ∧ p 7 = y*r.b ∧ p 8 = z*r.c ∧ p 9 = (x+y)*(r.a+r.b) ∧
  p 10 = (x+z)*(r.a+r.c) ∧ p 11 = (y+z)*(r.b+r.c) ∧
  a.a + p 6 + p 7 + p 8 + p 11 + p 12 = 0 ∧
  a.b + p 6 + p 9 + p 11 + p 13 = 0 ∧ a.c + p 6 + p 7 + p 10 + p 14 = 0

private theorem solve {x y : E} (h : x + y = 0) : y = x := by grind

theorem lane_eq {p : Nat → E} {a b r : Triple} (h : laneRows p a b r) :
    triple p 12 = fold a b r := by
  obtain ⟨h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ := h
  simp only [h6,h7,h8,h9,h10,h11] at h12 h13 h14
  unfold triple fold
  congr 1
  · exact solve h12
  · exact solve h13
  · exact solve h14

def equations (w : Seg) (i : Nat) : Prop :=
  laneRows (fun j => slot w (16*i+j)) (lane w (2*i)) (lane w (2*i+1)) (challenge w 0)

theorem first_eq {w : Seg} {i : Nat} (h : equations w i) :
    first w i = reduce (lane w) (challenge w) 1 i := lane_eq h

instance (p : Nat → E) (a b r : Triple) : Decidable (laneRows p a b r) := by
  unfold laneRows
  dsimp only
  infer_instance

def laneCheck (w : Seg) (i : Nat) : Bool :=
  decide (laneRows (fun j => slot w (16*i+j)) (lane w (2*i)) (lane w (2*i+1)) (challenge w 0))

theorem readLane (w : Seg) (i : Nat) (ok : laneCheck w i = true) :
    laneRows (fun j => slot w (16*i+j)) (lane w (2*i)) (lane w (2*i+1)) (challenge w 0) :=
  of_decide_eq_true ok

theorem readLanes (w : Seg) (ok : (List.range 32).all (laneCheck w) = true) :
    ∀ i < 32, equations w i :=
  fun i hi => readLane w i (List.all_eq_true.mp ok i (List.mem_range.mpr hi))

def addr (j : Nat) : Nat :=
  if j < 96 then 16 * (j/3) + 12 + j%3 else 16 * (33 + (j-96)/3) + (j-96)%3

/-- Public words start at 55, followed by the context byte length and
the four words read from the last four state ports. The four root words
are proof input. The receiver owns the rest of the header. -/
def message (i : Nat) : Nat :=
  if 738 ≤ i ∧ i < 930 then 8 * (16 * ((i-738)/6) + (i-738)%6)
  else if 735 ≤ i ∧ i < 738 then 8 * 608 + (i-735)
  else 8 * (640 + i/5) + i%5

def absorb (header : List UInt64) (s : List Word) (w : Seg) (i : Nat) : UInt64 :=
  if 55 ≤ i ∧ i < 92 then UInt64.ofBitVec (s.getD (i-55) 0)
  else if 93 ≤ i ∧ i < 97 then UInt64.ofBitVec (s.getD (i-56) 0)
  else if i < 98 then header.getD i 0 else w (message i)

def draw (k j : Nat) : Nat :=
  if 72 ≤ k ∧ k < 78 ∧ j < 3 then 8 * (16 * (32 + (k-72)) + j)
  else 8192 + 17*k + j

def calls : List (Nat × Bool) :=
  [(16,false,6), (8,true,1), (0,true,3), (9,true,21),
   (0,true,2), (6,true,20), (9,true,1), (16,false,3),
   (6,true,1), (0,true,2), (9,true,1), (6,true,19),
   (10,true,1), (6,true,21), (3,true,1),
   (16,false,11), (16,true,1), (12,true,6), (16,true,1),
   (12,true,1), (16,false,24), (9,true,1), (6,true,6),
   (1,true,1), (0,true,2)].flatMap fun (n,d,k) => List.replicate k (n,d)

theorem tape_size : calls.length = 157 ∧ (calls.map Prod.fst).sum = 1460 ∧ (calls.filter Prod.snd).length = 113 := by
  decide +kernel

/-- The transcript constraint on the scheduled permutation calls. -/
def tape (input : Nat → UInt64) (w : Seg) :
    List (Nat × Bool) → Dsig.Emit.KeccakState → Nat → Nat → Prop
  | [], _, _, _ => True
  | (n,d) :: rest, st, i, k =>
    let out := Dsig.Emit.Duplex.call st ((List.range n).map fun j => input (i+j))
    (d = true → ∀ j < 17, w (draw k j) =
      Dsig.Emit.Duplex.wordAt (Dsig.Emit.Duplex.output out) j) ∧
    tape input w rest out (i+n) (if d then k+1 else k)

def cleanSlots (w : Seg) : Prop :=
  (∀ i < 32, ∀ j < 6, ∀ m, 1 ≤ m → m < 5 → w (8 * (16*i+j) + m) = 0) ∧
  (∀ i < 6, ∀ j < 3, ∀ m, 1 ≤ m → m < 5 → w (8 * (16*(32+i)+j) + m) = 0) ∧
  (∀ m, 3 ≤ m → m < 5 → w (8 * 608 + m) = 0)

def checks (header : List UInt64) (s : List Word) (w : Seg) : Prop :=
  tape (absorb header s w) w calls {} 0 0 ∧
  (w (draw 110 0) &&& 1048575) = 0 ∧ cleanSlots w ∧ (List.range 32).all (laneCheck w) = true

def recording (header : List UInt64) : Recording :=
  ⟨checks header, (List.range 111).map addr, 608, remaining⟩

theorem short (header : List UInt64) (g : CycleStep.Geo) (h : Geometry g) :
    (recording header).slots.length ≤ (z g).val := by
  have := h.lift
  simp only [recording, List.length_map, List.length_range, z]
  omega

private theorem coord_slot (header : List UInt64) (g : CycleStep.Geo) (h : Geometry g) (w : Seg)
    (j : Nat) (hj : j < 111) :
    CycleStep.coord ((recording header).point g w) j = slot w (addr j) := by
  have hz := short header g h
  simp only [recording, List.length_map, List.length_range] at hz
  simp only [CycleStep.coord, dite_eq_left (show j < 222 by omega), Recording.point, Recording.source,
    ite_eq_right (show j ≠ 223 by omega), ite_eq_right (show j ≠ (z g).val by omega)]
  simp [recording, hj, List.getD, CycleVerified.srcVal, slot]

theorem complete (header : List UInt64) (g : CycleStep.Geo) (h : Geometry g) (w : Seg)
    (eqs : ∀ i < 32, equations w i) :
    remaining ((recording header).point g w) = pack (reduce (lane w) (challenge w) 6 0) := by
  let p := CycleStep.coord ((recording header).point g w)
  have values (i : Nat) (hi : i < 32) : triple p (3*i) = first w i := by
    have a (j : Nat) (hj : j < 3) : p (3*i+j) = slot w (16*i+12+j) := by
      unfold p
      rw [coord_slot header g h w _ (by omega)]
      congr 1
      unfold addr
      rw [ite_eq_left (by omega)]
      omega
    simp only [triple, first]
    congr 1
    · exact a 0 (by decide)
    · exact a 1 (by decide)
    · exact a 2 (by decide)
  have draws (i : Nat) (hi : i < 5) : triple p (96+3*i) = challenge w (i+1) := by
    have a (j : Nat) (hj : j < 3) : p (96+3*i+j) = slot w (16*(32+(i+1))+j) := by
      unfold p
      rw [coord_slot header g h w _ (by omega)]
      congr 1
      unfold addr
      rw [ite_eq_right (by omega)]
      omega
    simp only [triple, challenge]
    congr 1
    · exact a 0 (by decide)
    · exact a 1 (by decide)
    · exact a 2 (by decide)
  have rounds (n i : Nat) (hn : n ≤ 5) (hi : (i+1) * 2^n ≤ 32) :
      reduce (fun j => triple p (3*j)) (fun j => triple p (96+3*j)) n i =
        reduce (lane w) (challenge w) (n+1) i := by
    induction n generalizing i with
    | zero =>
      simp only [Nat.pow_zero, Nat.mul_one] at hi
      rw [reduce, values i hi]
      exact first_eq (eqs i hi)
    | succ n ih =>
      have bound : (2*i+1+1) * 2^n ≤ 32 := by
        rw [show 2*i+1+1 = (i+1)*2 by omega, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ]
        exact hi
      rw [reduce, draws n (by omega),
        ih _ (by omega) (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) bound),
        ih _ (by omega) bound]
      rfl
  exact congrArg pack (rounds 5 0 (by decide) (by decide))

/-- The accepted leaf states the same words the transcript absorbed and
the published batch value is the six-round reduction of its 64 lanes. -/
theorem verified (header : List UInt64) (g : CycleStep.Geo) (h : Geometry g) {s : List Word}
    (ok : (recording header).approved g s) :
    ∃ w, tape (absorb header s w) w calls {} 0 0 ∧ (w (draw 110 0) &&& 1048575) = 0 ∧
      cleanSlots w ∧ slot w 608 = pack (reduce (lane w) (challenge w) 6 0) := by
  obtain ⟨w, ⟨ht, hp, hz, eqs⟩, held⟩ := ok
  exact ⟨w, ht, hp, hz, held.trans (complete header g h w (readLanes w eqs))⟩

#assert_std_axioms degree first_eq readLane readLanes tape_size short complete verified

/-! ## Expanded registration

The expanded key spends its only deferred map on the mask. The last 31
pairs are now fully reduced in the receiver's segment. Each occupies 15
slots from 26624. No deferred ring equation is assumed in this case. -/

namespace Expanded

def row (n i : Nat) := 26624 + 15 * (32 - 32 / 2^n + i)

def output (w : Seg) : Nat → Nat → Triple
  | 0, i => first w i
  | n+1, i => triple (slot w) (row n i + 12)

/-- Builder::add, Builder::mul, Builder::add in ring_rows. -/
def pair (p : Nat → E) (l h r : Triple) : Prop :=
  p 0 = l.a + h.a ∧ p 1 = l.b + h.b ∧ p 2 = l.c + h.c ∧
  p 3 = p 0*r.a ∧ p 4 = p 1*r.b ∧ p 5 = p 2*r.c ∧
  p 6 = (p 0+p 1)*(r.a+r.b) ∧ p 7 = (p 0+p 2)*(r.a+r.c) ∧ p 8 = (p 1+p 2)*(r.b+r.c) ∧
  p 9 = p 3+p 4+p 5+p 8 ∧ p 10 = p 3+p 6+p 8 ∧ p 11 = p 3+p 4+p 7 ∧
  p 12 = l.a+p 9 ∧ p 13 = l.b+p 10 ∧ p 14 = l.c+p 11

theorem pair_eq {p : Nat → E} {l h r : Triple} (rows : pair p l h r) :
    triple p 12 = fold l h r := by
  obtain ⟨a,b,c,d,e,f,g,i,j,k,m,n,o,q,s⟩ := rows
  change Triple.mk (p 12) (p 13) (p 14) = _
  rw [o,q,s,k,m,n,d,e,f,g,i,j,a,b,c]
  unfold fold
  congr 1 <;> grind

def scalar (w : Seg) (i : Nat) : E :=
  Dsig.BinField.BinExt320.ofWords (w (message i)).toNat 0 0 0 0

def rows (w : Seg) : Prop :=
  (∀ n < 5, ∀ i, (i+1) * 2^(n+1) ≤ 32 →
    pair (fun j => slot w (row n i + j)) (output w n (2*i)) (output w n (2*i+1)) (challenge w (n+1))) ∧
  ∃ dst : Nat → Nat, (∀ j < 3, slot w (27086+j) = slot w (dst j)) ∧
    (∀ j < 3, slot w (dst j) = scalar w (735+j))

instance (p : Nat → E) (l h r : Triple) : Decidable (pair p l h r) := by
  unfold pair
  infer_instance

def pairCheck (w : Seg) (n i : Nat) : Bool :=
  decide (pair (fun j => slot w (row n i+j)) (output w n (2*i)) (output w n (2*i+1)) (challenge w (n+1)))

theorem readPair (w : Seg) (n i : Nat) (h : pairCheck w n i = true) :
    pair (fun j => slot w (row n i+j)) (output w n (2*i)) (output w n (2*i+1)) (challenge w (n+1)) :=
  of_decide_eq_true h

/-- The builder supplies the addresses of its scalar copies of the last
three message words. Their locations may depend on preceding allocations. -/
def check (w : Seg) (dst : Nat → Nat) : Bool :=
  ((List.range 5).all fun n => (List.range (32 / 2^(n+1))).all (pairCheck w n)) &&
  ((List.range 3).all fun j =>
    decide (slot w (27086+j) = slot w (dst j)) && decide (slot w (dst j) = scalar w (735+j)))

theorem checked (w : Seg) (dst : Nat → Nat) (h : check w dst = true) : rows w := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  refine ⟨fun n hn i hi => readPair w n i (h.1 n hn i ?_), dst,
    fun j hj => (h.2 j hj).1, fun j hj => (h.2 j hj).2⟩
  exact (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide : 0 < 2))).mpr hi

theorem ring {w : Seg} (eqs : ∀ i < 32, equations w i) (h : rows w) :
    reduce (lane w) (challenge w) 6 0 = triple (scalar w) 735 := by
  obtain ⟨pairs,_,eq,copy⟩ := h
  have rounds (n i : Nat) (hn : n ≤ 5) (hi : (i+1) * 2^n ≤ 32) :
      output w n i = reduce (lane w) (challenge w) (n+1) i := by
    induction n generalizing i with
    | zero =>
      simp only [Nat.pow_zero, Nat.mul_one] at hi
      exact first_eq (eqs i hi)
    | succ n ih =>
      have bound : (2*i+1+1) * 2^n ≤ 32 := by
        rw [show 2*i+1+1 = (i+1)*2 by omega, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ]
        exact hi
      have res := pair_eq (pairs n hn i hi)
      rw [ih _ (by omega) (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) bound),
        ih _ (by omega) bound] at res
      exact res
  have last (j : Nat) (hj : j < 3) := (eq j hj).trans (copy j hj)
  rw [← rounds 5 0 (by decide) (by decide)]
  change Triple.mk (slot w 27086) (slot w 27087) (slot w 27088) = _
  unfold triple
  congr 1
  · exact last 0 (by decide)
  · exact last 1 (by decide)
  · exact last 2 (by decide)

#assert_std_axioms pair_eq readPair checked ring

end Expanded

end PanZk.Zkvm.CycleRenewLeaf
