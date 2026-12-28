-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleRenewScalar
import PanZk.Zkvm.CycleRenewPcs

/-! # The 93 ordered scalar calls of machine_leaf::ring_rows

Three calls allocate fifteen slots per pair. The middle call accounts
for its six scratch products and its three reduced outputs. After the
mask calls the builder ties the result to the last absorbed triple.
-/

namespace PanZk.Zkvm.CycleRenewCubic

open Lean.Grind Dsig.Sheetpan Dsig.Sheetpan.Gen
open Dsig.Sheetpan.MachineScalar (product linear)
open CyclePieces (E reading reading_lawful)
open CycleRenewLeaf (slot message triple challenge Triple)
open CycleRenewLeaf.Expanded (pair output row)
open CycleRenewScalar (atP order call rows form_eval linear_eq)

set_option autoImplicit false

def binary (ps : List Nat) (p a b d : Nat) : Prop :=
  atP ps p = a ∧ atP ps (p+1) = a+1 ∧ atP ps (p+2) = a+2 ∧
  atP ps (p+3) = b ∧ atP ps (p+4) = b+1 ∧ atP ps (p+5) = b+2 ∧ atP ps (p+6) = d

instance (ps : List Nat) (p a b d : Nat) : Decidable (binary ps p a b d) := by
  unfold binary
  infer_instance

def addAt (ps : List Nat) (i a b d : Nat) : Bool :=
  let p := atP ps (6+i)
  decide (i < atP ps 0 - 6 ∧ atP ps 2 ≤ p ∧ atP ps 3 ≤ p ∧ p < atP ps 4 ∧ binary ps p a b d)

def mulAt (ps : List Nat) (i a b d : Nat) : Bool :=
  let p := atP ps (6+i)
  decide (i < atP ps 0 - 6 ∧ atP ps 2 ≤ p ∧ atP ps 3 ≤ p ∧ atP ps 4 ≤ p ∧
    atP ps 5 ≤ p ∧ binary ps p a b d)

def source : Nat → Nat → Nat
  | 0, i => 16*i+12
  | n+1, i => row n i+12

def route (ps : List Nat) (n i : Nat) : Bool :=
  let k := 3*(32 - 32 / 2^n + i)
  let l := source n (2*i)
  let d := row n i
  addAt ps k l (source n (2*i+1)) d &&
  mulAt ps (k+1) d (16*(32+(n+1))) (d+3) &&
  addAt ps (k+2) l (d+9) (d+12)

def ports (ps : List Nat) : Bool :=
  ((List.range 5).all fun n => (List.range (32 / 2^(n+1))).all (route ps n)) &&
  (order ps).any fun p => CycleRenewScalar.eqCall ps p &&
    (List.range 3).all fun j =>
      decide (atP ps (p+j) = 27086+j) &&
      CycleRenewScalar.copied ps (message (735+j)) (atP ps (p+3+j))

variable {ps : List Nat} {w : Seg} {i a b d : Nat}

private theorem ptr (h : i < atP ps 0 - 6) : atP ps (6+i) ∈ order ps :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr h, rfl⟩

private theorem left (x y z : E) : x + (y+z) = x+y+z := (Semiring.add_assoc _ _ _).symm

private theorem three {x y z : Ex} {env : List Nat}
    (r : ((linear [x,y,z]).inst ps env).Holds reading 17 w) :
    slot w (z.eval ps env) = slot w (x.eval ps env) + slot w (y.eval ps env) := by
  have h := linear_eq r
  simp only [List.foldr_cons, List.foldr_nil, Semiring.add_zero, left] at h
  exact GatesSound.eq_of_add reading_lawful h

/-- Operands are three addresses, which need not be consecutive or
distinct. In particular a constant or a square may repeat slots. -/
def arg (ps : List Nat) (w : Seg) (p : Nat) : Triple :=
  ⟨slot w (atP ps p),slot w (atP ps (p+1)),slot w (atP ps (p+2))⟩

theorem sumCall (h : CycleRenewScalar.check ps w = true) {p : Nat}
    (hp : p ∈ order ps) (h2 : atP ps 2 ≤ p) (h3 : atP ps 3 ≤ p) (h4 : p < atP ps 4) :
    let u := arg ps w p
    let v := arg ps w (p+3)
    let dst := atP ps (p+6)
    slot w dst = u.a + v.a ∧ slot w (dst+1) = u.b + v.b ∧ slot w (dst+2) = u.c + v.c := by
  obtain ⟨k,r⟩ := call h hp
  simp only [rows, ite_eq_right (Nat.not_lt.mpr h2), ite_eq_right (Nat.not_lt.mpr h3), ite_eq_left h4,
    MachineScalar.add, List.map_cons, List.map_nil, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true] at r
  exact ⟨three r.1, three r.2.1, three r.2.2⟩

theorem add (h : CycleRenewScalar.check ps w = true) (e : addAt ps i a b d = true) :
    slot w d = slot w a + slot w b ∧
    slot w (d+1) = slot w (a+1) + slot w (b+1) ∧
    slot w (d+2) = slot w (a+2) + slot w (b+2) := by
  unfold addAt at e
  have e := _root_.of_decide_eq_true e
  unfold binary at e
  obtain ⟨hi,h2,h3,h4,x0,x1,x2,y0,y1,y2,out⟩ := e
  rw [← out, ← x1, ← x2, ← y1, ← y2, ← x0, ← y0]
  exact sumCall h (ptr hi) h2 h3 h4

private theorem mul_eq {xs ys : List Ex} {z : Ex} {env : List Nat}
    (h : ((product xs ys z).inst ps env).Holds reading 17 w) :
    slot w (z.eval ps env) =
      xs.foldr (fun e v => slot w (e.eval ps env) + v) 0 *
      ys.foldr (fun e v => slot w (e.eval ps env) + v) 0 := by
  have r := h 0 (Nat.le_refl _) Nat.zero_lt_one
  simp only [product, TRow.inst, form_eval, List.foldr_cons, List.foldr_nil, Semiring.add_zero] at r
  exact GatesSound.eq_of_add reading_lawful r

private theorem four {a b c d : Ex} {env : List Nat}
    (r : ((linear [a,b,c,d]).inst ps env).Holds reading 17 w) :
    slot w (d.eval ps env) =
      slot w (a.eval ps env) + slot w (b.eval ps env) + slot w (c.eval ps env) := by
  have h := linear_eq r
  simp only [List.foldr_cons, List.foldr_nil, Semiring.add_zero, left] at h
  exact GatesSound.eq_of_add reading_lawful h

private theorem five {a b c d e : Ex} {env : List Nat}
    (r : ((linear [a,b,c,d,e]).inst ps env).Holds reading 17 w) :
    slot w (e.eval ps env) =
      slot w (a.eval ps env) + slot w (b.eval ps env) + slot w (c.eval ps env) + slot w (d.eval ps env) := by
  have h := linear_eq r
  simp only [List.foldr_cons, List.foldr_nil, Semiring.add_zero, left] at h
  exact GatesSound.eq_of_add reading_lawful h

theorem productCall (h : CycleRenewScalar.check ps w = true) {p : Nat}
    (hp : p ∈ order ps) (h2 : atP ps 2 ≤ p) (h3 : atP ps 3 ≤ p) (h4 : atP ps 4 ≤ p)
    (h5 : atP ps 5 ≤ p) :
    let u := arg ps w p
    let v := arg ps w (p+3)
    let d := atP ps (p+6)
    let x := slot w
    x d = u.a*v.a ∧ x (d+1) = u.b*v.b ∧ x (d+2) = u.c*v.c ∧
    x (d+3) = (u.a+u.b)*(v.a+v.b) ∧ x (d+4) = (u.a+u.c)*(v.a+v.c) ∧
    x (d+5) = (u.b+u.c)*(v.b+v.c) ∧
    x (d+6) = x d+x (d+1)+x (d+2)+x (d+5) ∧
    x (d+7) = x d+x (d+3)+x (d+5) ∧ x (d+8) = x d+x (d+1)+x (d+4) := by
  obtain ⟨k,r⟩ := call h hp
  simp only [rows, ite_eq_right (Nat.not_lt.mpr h2), ite_eq_right (Nat.not_lt.mpr h3),
    ite_eq_right (Nat.not_lt.mpr h4), ite_eq_right (Nat.not_lt.mpr h5), MachineScalar.mul,
    List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at r
  obtain ⟨u,v,t,uv,ut,vt,lo,mid,hi'⟩ := r
  have p := And.intro (mul_eq u) (And.intro (mul_eq v) (And.intro (mul_eq t) (And.intro (mul_eq uv) (And.intro (mul_eq ut) (mul_eq vt)))))
  simp only [List.foldr_cons, List.foldr_nil, Semiring.add_zero] at p
  exact ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2,five lo,four mid,four hi'⟩

theorem mul (h : CycleRenewScalar.check ps w = true) (e : mulAt ps i a b d = true) :
    let x := slot w
    x d = x a*x b ∧ x (d+1) = x (a+1)*x (b+1) ∧ x (d+2) = x (a+2)*x (b+2) ∧
    x (d+3) = (x a+x (a+1))*(x b+x (b+1)) ∧
    x (d+4) = (x a+x (a+2))*(x b+x (b+2)) ∧
    x (d+5) = (x (a+1)+x (a+2))*(x (b+1)+x (b+2)) ∧
    x (d+6) = x d+x (d+1)+x (d+2)+x (d+5) ∧
    x (d+7) = x d+x (d+3)+x (d+5) ∧ x (d+8) = x d+x (d+1)+x (d+4) := by
  unfold mulAt at e
  have e := _root_.of_decide_eq_true e
  unfold binary at e
  obtain ⟨hi,h2,h3,h4,h5,x0,x1,x2,y0,y1,y2,out⟩ := e
  dsimp only
  rw [← out, ← x1, ← x2, ← y1, ← y2, ← x0, ← y0]
  exact productCall h (ptr hi) h2 h3 h4 h5

private theorem output_eq (w : Seg) (n j : Nat) :
    output w n j = triple (slot w) (source n j) := by cases n <;> rfl

theorem pair_of_calls (h : CycleRenewScalar.check ps w = true) {n : Nat} (e : route ps n i = true) :
    pair (fun j => slot w (row n i+j)) (output w n (2*i)) (output w n (2*i+1)) (challenge w (n+1)) := by
  simp only [route, Bool.and_eq_true] at e
  obtain ⟨⟨s,m⟩,t⟩ := e
  obtain ⟨a1,a2,a3⟩ := add h s
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := mul h m
  obtain ⟨c1,c2,c3⟩ := add h t
  rw [output_eq, output_eq]
  exact ⟨a1,a2,a3,b1,b2,b3,b4,b5,b6,b7,b8,b9,c1,c2,c3⟩

theorem sound (ps : List Nat) (w : Seg) (h : CycleRenewScalar.check ps w = true)
    (e : ports ps = true) : ∃ dst, CycleRenewLeaf.Expanded.check w dst = true := by
  simp only [ports, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq] at e
  obtain ⟨calls,p,hp,eqs,endpoints⟩ := e
  refine ⟨fun j => atP ps (p+3+j), ?_⟩
  simp only [CycleRenewLeaf.Expanded.check, CycleRenewLeaf.Expanded.pairCheck, Bool.and_eq_true,
    List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun n hn j hj => pair_of_calls h (calls n hn j hj), ?_⟩
  intro j hj
  have e := endpoints j hj
  refine ⟨CycleRenewScalar.link h ?_, CycleRenewScalar.copy h e.2⟩
  simp only [CycleRenewScalar.linked, List.any_eq_true, Bool.and_eq_true, List.mem_range,
    decide_eq_true_eq]
  exact ⟨p,hp,eqs,j,hj,e.1,rfl⟩

section Child
open Dsig.BinField
open CycleRenewPcs (separate separate_fold)

local instance : Add bin192.E := ChallengeField.instAddE bin192
local instance : Mul bin192.E := ChallengeField.instMulE bin192
local instance (n : Nat) : OfNat bin192.E n := ChallengeField.instOfNatE bin192 n

/-- A scalar call with the three limbs of each child input in the
registered slots computes the child field product. The factors can
share slots, as in the squarings in mask::rounds. -/
theorem product192 (h : CycleRenewScalar.check ps w = true) {p : Nat}
    (hp : p ∈ order ps) (h2 : atP ps 2 ≤ p) (h3 : atP ps 3 ≤ p) (h4 : atP ps 4 ≤ p)
    (h5 : atP ps 5 ≤ p) {x y : bin192.E}
    (a : arg ps w p = separate x) (b : arg ps w (p+3) = separate y) :
    triple (slot w) (atP ps (p+6)+6) = separate (x*y) := by
  obtain ⟨u,v,t,uv,ut,vt,lo,mid,hi⟩ := productCall h hp h2 h3 h4 h5
  let d := atP ps (p+6)
  change Triple.mk (slot w (d+6)) (slot w (d+7)) (slot w (d+8)) = _
  dsimp only [d]
  rw [lo,mid,hi,u,v,t,uv,ut,vt,a,b]
  have e := separate_fold 0 x y
  rw [show (0 : bin192.E) + y*(x+0) = x*y by grind,
    show separate 0 = ⟨0,0,0⟩ from rfl] at e
  simpa only [CycleRenewLeaf.fold, CycleRenewScalar.zero_left] using e

end Child

#assert_std_axioms product192 sumCall productCall add mul pair_of_calls sound

end PanZk.Zkvm.CycleRenewCubic
