-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleRenewLeaf
import PanZk.Zkvm.CyclePieces
import Dsig.Sheetpan.MachineScalar

/-! # The scalar operand tables of the D12 receiver

Read the actual parameter vector of Builder::finish. A field call is
identified by its entry in the call order, *not* just by six adjacent
words in a table. Word copies are separate and have no call index.
-/

namespace PanZk.Zkvm.CycleRenewScalar

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.BinField
open CyclePieces (E reading reading_lawful)
open CycleRenewLeaf (slot)
open CycleWork (ops ops_zero)
open Dsig.Sheetpan.MachineScalar

set_option autoImplicit false

def satisfied (p : Piece) (w : Seg) : Bool :=
  p.checkTrace reading (fun _ => w) &&
  CycleVerifiedStep.Recording.checked p (fun _ => w) (fun _ => 0)

theorem holds {p : Piece} {w : Seg} (h : satisfied p w = true) :
    p.Holds reading (fun _ => w) ∧ p.WordsHold ops (fun _ => w) :=
  ⟨Piece.holds_of_check (Bool.and_eq_true_iff.mp h).1,
    (CycleVerifiedStep.Recording.checked_sound (Bool.and_eq_true_iff.mp h).2).1⟩

def check (ps : List Nat) (w : Seg) := satisfied (template.piece ps) w

def atP (ps : List Nat) (i : Nat) := ps.getD i 0

def order (ps : List Nat) :=
  (List.range (atP ps 0 - 6)).map fun i => atP ps (6+i)

def pairs (ps : List Nat) :=
  (List.range ((atP ps 1 - atP ps 0) / 2)).map fun i =>
    let p := atP ps 0 + 2*i
    (atP ps p, atP ps (p+1))

def copied (ps : List Nat) (src dst : Nat) : Bool := decide ((src,dst) ∈ pairs ps)

def eqCall (ps : List Nat) (p : Nat) :=
  decide (atP ps 2 ≤ p ∧ atP ps 3 ≤ p ∧ atP ps 4 ≤ p ∧ p < atP ps 5)

def linked (ps : List Nat) (a b : Nat) : Bool :=
  (order ps).any fun p => eqCall ps p &&
    (List.range 3).any fun j => decide (atP ps (p+j) = a ∧ atP ps (p+3+j) = b)

def pinned (ps : List Nat) (dst : Nat) (c : UInt64) : Bool :=
  decide (c ∈ literals) && (order ps).any fun p =>
    decide (p < atP ps 2 ∧ atP ps p = dst ∧ atP ps (p+1) = c.toNat)

variable {ps : List Nat} {w : Seg}

private theorem limb {x y : UInt64} (h : GF2_64.ofNat x.toNat = GF2_64.ofNat y.toNat) :
    x = y := by
  have e : x.toNat % 2^64 = y.toNat % 2^64 := congrArg GF2_64.val h
  rw [Nat.mod_eq_of_lt x.toNat_lt, Nat.mod_eq_of_lt y.toNat_lt] at e
  exact UInt64.toNat_inj.mp e

theorem inject {x y : UInt64} (h : reading.gf x = reading.gf y) : x = y := by
  have e := congrArg (fun a : BinExt320 => a.1) h
  simp only [reading, BinExt320.ofWords, List.cons.injEq, and_true] at e
  exact limb e

theorem scalar {s : Nat} {x : UInt64} (h : slot w s = reading.gf x) :
    w (8*s) = x ∧ ∀ j, 1 ≤ j → j < 5 → w (8*s+j) = 0 := by
  have e := congrArg (fun a : BinExt320 => a.1) h
  simp only [slot, CycleBase.ext5, reading, BinExt320.ofWords, List.cons.injEq, and_true] at e
  refine ⟨limb e.1, ?_⟩
  intro j hj hj'
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl
  · exact limb e.2.1
  · exact limb e.2.2.1
  · exact limb e.2.2.2.1
  · exact limb e.2.2.2.2

theorem addressed (w : Seg) (l s : Nat) :
    cell reading 8 w l s = slot w (l*256+s) := by
  unfold cell slot CycleBase.ext5
  rw [Nat.mul_comm _ 8]
  rfl

theorem form_eval (ps env : List Nat) (xs : List Ex) (w : Seg) :
    ((form xs).inst ps env).eval reading 17 w 0 =
      xs.foldr (fun e acc => slot w (e.eval ps env) + acc) 0 := by
  simp only [form, TLin.inst, ite_true]
  rw [Lin.eval_canon reading reading_lawful]
  have term (e : Ex) :
      Term.eval reading 17 w 0 (TTerm.inst ps env {slot := e}) = slot w (e.eval ps env) := by
    change reading.frob 0 (cell reading 17 w 0 (e.eval ps env)) = _
    rw [reading_lawful.frob]
    simp only [Nat.pow_zero, Lean.Grind.Semiring.pow_one, cell, Nat.zero_mul, Nat.zero_add, slot, CycleBase.ext5]
    rw [Nat.mul_comm _ 8]
    rfl
  induction xs with
  | nil => exact reading_lawful.zero
  | cons x xs ih =>
    simp only [Lin.eval, List.map_cons, List.foldr_cons] at ih ⊢
    rw [term, ih]

theorem zero_left (x : E) : 0+x = x := by grind

theorem linear_eq {env : List Nat} {xs : List Ex}
    (h : ((linear xs).inst ps env).Holds reading 17 w) :
    xs.foldr (fun e acc => slot w (e.eval ps env) + acc) 0 = 0 := by
  have e := h 0 (by exact Nat.le_refl _) (by exact Nat.zero_lt_one)
  change reading.ext 0 0 0 0 0 * reading.ext 0 0 0 0 0 +
    ((form xs).inst ps env).eval reading 17 w 0 = 0 at e
  rw [reading_lawful.zero, form_eval] at e
  simpa only [Lean.Grind.Semiring.zero_mul, zero_left] using e

private theorem choose_rows (ps env : List Nat) (a b : Ex) (yes no : Many TRow) :
    (choose (.lt a b) yes no).eval TRow.inst ps env =
    if a.eval ps env < b.eval ps env then yes.eval TRow.inst ps env else no.eval TRow.inst ps env := by
  by_cases e : a.eval ps env < b.eval ps env <;> simp [choose, Many.eval, Ex.eval, e]

def rows (ps : List Nat) (p i : Nat) : List Row :=
  let a := triple (.var 0)
  let b := triple (.var 0 + 3)
  let dst := Ex.param (.var 0 + 6)
  let env := [p,i]
  if p < atP ps 2 then (pin a.x a.y).eval TRow.inst ps env
  else if p < atP ps 3 then [(linear [a.x,a.y,a.z]).inst ps env]
  else if p < atP ps 4 then (add a b dst).map (TRow.inst ps env)
  else if p < atP ps 5 then (equal a b).map (TRow.inst ps env)
  else (mul a b dst).map (TRow.inst ps env)

theorem dispatch (ps : List Nat) (p i : Nat) :
    (fieldCall (.var 0)).eval TRow.inst ps [p,i] = rows ps p i := by
  simp only [fieldCall, choose_rows, GatesSound.ofList_eval]
  rfl

theorem call {p : Nat} (h : check ps w = true) (hp : p ∈ order ps) :
    ∃ i, ∀ r ∈ rows ps p i, r.Holds reading 17 w := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  refine ⟨i, ?_⟩
  intro r hr
  rw [← dispatch] at hr
  have reg := (holds h).1.1 (fieldRegion.inst ps []) (by exact List.mem_cons_self ..)
  apply reg.1 r
  rw [TRegion.inst, fieldRegion]
  exact List.mem_flatMap.mpr ⟨i,hi,hr⟩

theorem link {a b : Nat} (h : check ps w = true) (e : linked ps a b = true) :
    slot w a = slot w b := by
  simp only [linked, eqCall, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at e
  obtain ⟨p, hp, ⟨h2,h3,h4,h5⟩, j, hj, rfl,rfl⟩ := e
  obtain ⟨i,hr⟩ := call h hp
  simp only [rows, ite_eq_right (Nat.not_lt.mpr h2), ite_eq_right (Nat.not_lt.mpr h3),
    ite_eq_right (Nat.not_lt.mpr h4), ite_eq_left h5, equal, List.map_cons, List.map_nil,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hr
  have each {x y : Ex} (v : ((linear [x,y]).inst ps [p,i]).Holds reading 17 w) :
      slot w (x.eval ps [p,i]) = slot w (y.eval ps [p,i]) := by
    have t := linear_eq v
    simp only [List.foldr_cons, List.foldr_nil, Lean.Grind.Semiring.add_zero] at t
    exact (GatesSound.eq_of_add reading_lawful t).symm
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · exact each hr.1
  · exact each hr.2.1
  · exact each hr.2.2

private theorem pin_row (ps env : List Nat) (a b : Ex) (c : UInt64)
    (hc : c ∈ literals) (hb : b.eval ps env = c.toNat) :
    (TRow.inst ps env {start := 0, count := 1, c := {terms := [{slot := a}], const := {c0 := c}}})
      ∈ (pin a b).eval TRow.inst ps env := by
  unfold pin
  generalize literals = cs at *
  induction cs with
  | nil => cases hc
  | cons d ds ih =>
    rw [List.foldr_cons, Many.eval, List.mem_append]
    rcases List.mem_cons.mp hc with rfl | tail
    · left
      simp [Many.eval, Gates.eqE, Ex.eval, hb]
    · exact .inr (ih tail)

theorem constant {dst : Nat} {c : UInt64} (h : check ps w = true)
    (e : pinned ps dst c = true) : slot w dst = reading.gf c := by
  simp only [pinned, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨hc,p,hp,h2,rfl,v⟩ := e
  obtain ⟨i,hr⟩ := call h hp
  simp only [rows, ite_eq_left h2] at hr
  have r := hr _ (pin_row _ _ _ _ c hc v) 0 (Nat.le_refl _) Nat.zero_lt_one
  change reading.ext 0 0 0 0 0 * reading.ext 0 0 0 0 0 +
    (reading.frob 0 (cell reading 17 w 0 (atP ps p)) + reading.gf c) = 0 at r
  rw [reading_lawful.zero, reading_lawful.frob] at r
  simp only [Nat.pow_zero, Lean.Grind.Semiring.pow_one, Lean.Grind.Semiring.zero_mul, zero_left, cell, Nat.zero_add] at r
  rw [Nat.mul_comm _ 8] at r
  exact (GatesSound.eq_of_add reading_lawful r).symm

private theorem xor0 {a b : UInt64} (h : a ^^^ b = 0) : a = b := by
  have e := congrArg (· ^^^ b) h
  simpa only [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero, UInt64.zero_xor] using e

private theorem read_copy (a b : Ex) (env : List Nat)
    (h : ∀ r ∈ (MachineScalar.copy a b).eval TWRow.inst ps env,
      r.Holds ops 20 (fun _ => w) 0) :
    slot w (b.eval ps env) = reading.gf (w (a.eval ps env)) := by
  simp only [MachineScalar.copy, high, Many.eval, GatesSound.ofList_eval, List.singleton_append,
    List.map_cons, List.map_nil, List.forall_mem_cons] at h
  have lo := h.1 0 (Nat.le_refl _) Nat.zero_lt_one
  have eq : w (8*b.eval ps env) = w (a.eval ps env) := by
    rcases Nat.lt_trichotomy (a.eval ps env) (8*b.eval ps env) with lt | eq | gt
    · simp [TWRow.inst, TWLin.inst, TWTerm.inst, TLane.inst, WLin.eval, WRow.crossVal,
        LaneRef.resolve, Many.eval, Ex.eval, lt, Nat.not_lt_of_ge (Nat.le_of_lt lt), ops_zero] at lo
      first | exact lo.symm | exact (xor0 lo).symm
    · rw [eq]
    · simp [TWRow.inst, TWLin.inst, TWTerm.inst, TLane.inst, WLin.eval, WRow.crossVal,
        LaneRef.resolve, Many.eval, Ex.eval, gt, Nat.not_lt_of_ge (Nat.le_of_lt gt), ops_zero] at lo
      first | exact lo | exact xor0 lo
  have zero {e : Ex} (r : ((MachineScalar.word e).inst ps env).Holds ops 20 (fun _ => w) 0) :
      w (e.eval ps env) = 0 := by
    have row := r 0 (Nat.le_refl _) Nat.zero_lt_one
    simpa [MachineScalar.word, TWRow.inst, TWLin.inst, TWTerm.inst, TLane.inst,
      WLin.eval, WRow.crossVal, LaneRef.resolve, Many.eval, ops_zero] using row
  unfold slot CycleBase.ext5
  have a1 : w (8*b.eval ps env+1) = 0 := zero h.2.1
  have a2 : w (8*b.eval ps env+2) = 0 := zero h.2.2.1
  have a3 : w (8*b.eval ps env+3) = 0 := zero h.2.2.2.1
  have a4 : w (8*b.eval ps env+4) = 0 := zero h.2.2.2.2.1
  rw [eq,a1,a2,a3,a4]
  rfl

theorem copy {src dst : Nat} (h : check ps w = true) (e : copied ps src dst = true) :
    slot w dst = reading.gf (w src) := by
  have mem : (src,dst) ∈ pairs ps := of_decide_eq_true e
  obtain ⟨i, hi, both⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj both
  have reg := (holds h).2 (wordRegion.inst ps []) (by exact List.mem_cons_self ..)
  let k := copies + 2 * Ex.var 0
  apply read_copy (ps := ps) (.param k) (.param (k+1)) [i]
  intro r hr
  apply reg r
  rw [TWRegion.inst, wordRegion]
  exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨i,hi,hr⟩))

/-- Scalar XOR is used for the middle limb of multiplication by the
cubic generator in the split bank weight. Canonicalization may even
erase both input terms. -/
theorem scalarSum {p : Nat} (h : check ps w = true) (hp : p ∈ order ps)
    (h2 : atP ps 2 ≤ p) (h3 : p < atP ps 3) :
    slot w (atP ps (p+2)) = slot w (atP ps p) + slot w (atP ps (p+1)) := by
  obtain ⟨i,r⟩ := call h hp
  simp only [rows, ite_eq_right (Nat.not_lt.mpr h2), ite_eq_left h3] at r
  have a := linear_eq (r _ (List.mem_cons_self ..))
  simp only [List.foldr_cons, List.foldr_nil, Lean.Grind.Semiring.add_zero] at a
  change slot w (atP ps p) + (slot w (atP ps (p+1)) + slot w (atP ps (p+2))) = 0 at a
  grind

/-- Nonzero scalar, repeated argument in XOR, and a final three-limb
equality. The call order is the reverse of the addresses. -/
private def exampleParams : List Nat :=
  [8,10,10,13,13,19,13,10, 5,20, 20,20,22, 20,20,20,21,21,21]

private def exampleWords (i : Nat) : UInt64 := if i = 5 ∨ i = 160 ∨ i = 168 then 42 else 0

#guard check exampleParams exampleWords
#guard linked exampleParams 20 21
#guard !linked (exampleParams.set 6 10) 20 21
#guard !check exampleParams (fun i => if i = 161 then 1 else exampleWords i)
#guard !check exampleParams (fun i => if i = 168 then 0 else exampleWords i)
#guard !check exampleParams (fun i => if i = 176 then 1 else exampleWords i)

theorem reject_link {a b : Nat} (e : linked ps a b = true) (ne : slot w a ≠ slot w b) :
    check ps w ≠ true := fun h => ne (link h e)

#assert_std_axioms scalarSum reject_link holds inject scalar addressed form_eval linear_eq dispatch call link constant copy

end PanZk.Zkvm.CycleRenewScalar
