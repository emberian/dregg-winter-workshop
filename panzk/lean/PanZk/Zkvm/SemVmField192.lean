-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmLinkChecks
import PanZk.Zkvm.TransparentMachineGatesSound
import PanZk.Zkvm.LastProofSteps
import Dsig.Tactics.StdAxioms

/-! # A book proved over `GF(2^192)`

`SimdBinExtMulCo` proves a region's field rows in the field of the proof. Over `GF(2^192)` a slot's five limbs are read as
`c0 + c1 Y + .. + c4 Y^4` with `Y^3 = Y + 1` (`low3`; `TransparentMults.yPows_bin192`), and a row says less than over
`GF(2^320)`, where the semantics of a book reads it: the limbs of a product are known only up to a multiple of `Y^3 + Y + 1`.

`over192` decides, of a compiled region, that this does not matter:

* every field row is a product of two slots whose limbs 3 and 4 a word row pins to zero, into a slot of its own;
* every word row reads the limbs of a product only in the sums that a multiple of `Y^3 + Y + 1` leaves alone;
* no record and no port has a limb of a product.

Then a lane that satisfies the rows over `GF(2^192)` becomes, with the products' limbs replaced by those of the products in
`GF(2^320)`, a lane that satisfies them there and shows the links the same words (`lift192`); so what an accepted trace over
`GF(2^192)` means is what one over `GF(2^320)` means (`book_sound192`). -/

namespace PanZk.Zkvm.SemVmField192

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.BinExtRecursion
open PanZk.Zkvm.SpTri (ofW)
open PanZk.Zkvm.LastProofSteps (eq_of_add)
open PanZk.Zkvm.TransparentMachine (red3 val3 reduce3_mul ofW3_zero ofW3_one)
open Dsig.BinField
open Dsig.BinField.K192 (ofW3 ofW3_inj)
open PanZk.Zkvm.TransparentOpeningFe (ofW_limbs)
open Dsig.Piop (CommRingOps LawfulCommRing)

set_option autoImplicit false

/-! ## The rows over `GF(2^192)` -/

/-- The value in `GF(2^192)` of the five limbs of an element of `GF(2^320)`. -/
def low3 (x : BinExt320) : bin192.E := val3 (red3 (limbs x))

/-- An affine form over the slots, read in `GF(2^192)`. A term with a Frobenius exponent has no such reading; the
coprocessor refuses it (`TransparentMults.Field.ok`), and `over192` has none. -/
def evalLin192 (S : Nat → Fin 512 → Bool) (l : BinExtLin) : bin192.E :=
  l.terms.foldr (fun t acc => low3 t.coef * low3 (evalSlot (S t.slot)) + acc) (low3 l.constVal)

/-- **A lane satisfies its region's field system over `GF(2^192)`**, as `CompiledSemRegion.FieldSat` says it over `GF(2^320)`. -/
def FieldSat192 (r : CompiledSemRegion) (w : Nat → BitVec 64) : Prop :=
  (∀ row ∈ r.bx, evalLin192 (laneSlots w r.src.slotBase) row.a * evalLin192 (laneSlots w r.src.slotBase) row.b +
      evalLin192 (laneSlots w r.src.slotBase) row.c = 0) ∧
  ∀ s < r.blockSlots, TailZero (laneSlots w r.src.slotBase s)

/-! ## What is asked of a region -/

/-- The slots of a row that is a product of two slots into a third. -/
def prodOf (row : BinExtRow) : Option (Nat × Nat × Nat) := do
  return (← ELin.bareSlot? row.a, ← ELin.bareSlot? row.b, ← ELin.bareSlot? row.c)

def prods (r : CompiledSemRegion) : List (Nat × Nat × Nat) := r.bx.filterMap prodOf
def outs (r : CompiledSemRegion) : List Nat := (prods r).map (·.2.2)

/-- Whether the word `j` is a limb of a slot of `os`, in slots that start at word `sb`. -/
def moved (sb : Nat) (os : List Nat) (j : Nat) : Bool :=
  decide (sb ≤ j) && decide ((j - sb) % 8 < 5) && os.contains ((j - sb) / 8)

/-- The limbs 3 and 4 whose change the limb `t.1` has when its slot changes by `(d0 + d1 Y) (Y^3 + Y + 1)`: `d0` is
limb 3's and `d1` limb 4's. -/
def shadow (sb : Nat) (os : List Nat) (t : Nat × ShiftOp) : List (Nat × ShiftOp) :=
  if moved sb os t.1 then
    let b := sb + 8 * ((t.1 - sb) / 8)
    match (t.1 - sb) % 8 with
    | 0 | 3 => [(b + 3, t.2)]
    | 1 => [(b + 3, t.2), (b + 4, t.2)]
    | _ => [(b + 4, t.2)]
  else []

/-- Such changes leave the form's value alone. -/
def still (sb : Nat) (os : List Nat) (l : WordLin) : Bool :=
  l.terms.all (fun t => !moved sb os t.1 || t.2.plain) &&
    ((l.terms.flatMap (shadow sb os)).foldl (fun acc t => toggleTerm t acc) []).isEmpty

/-- A word row that pins the word `j` to zero. -/
def pinned (j : Nat) : WordAndRow := ⟨⟨0#64, []⟩, ⟨0#64, []⟩, ⟨0#64, [(j, .id)]⟩⟩

/-- The words of a lane that its record and its ports show. -/
def shown (r : CompiledSemRegion) : List Nat :=
  r.record ++ (r.execPorts ++ r.arenaPorts ++ r.hashPorts).flatMap (fun p => p.en :: p.addr.toList ++ p.vals) ++
    r.effects.flatMap fun | .tread tp => tp.en :: tp.key :: tp.vals | _ => []

/-- **The region means over `GF(2^192)` what it means over `GF(2^320)`.** -/
def over192 (r : CompiledSemRegion) : Bool :=
  let sb := r.src.slotBase
  let os := outs r
  r.bx.all (fun row => (prodOf row).isSome) && decide os.Nodup &&
    (prods r).all (fun p => !os.contains p.1 && !os.contains p.2.1 && [p.1, p.2.1].all fun s =>
      r.circuit.andRows.contains (pinned (slotWord sb s 3)) && r.circuit.andRows.contains (pinned (slotWord sb s 4))) &&
    r.circuit.andRows.all (fun row => still sb os row.a && still sb os row.b && still sb os row.c) &&
    r.circuit.mulRows.all (fun row => still sb os row.lhs && still sb os row.rhs && still sb os row.lo && still sb os row.hi) &&
    (shown r).all fun j => !moved sb os j

/-! ## Forms under a change -/

/-- The sum of a list of shifted words. -/
def sumT (e : Nat → BitVec 64) : List (Nat × ShiftOp) → BitVec 64
  | [] => 0#64
  | t :: ts => t.2.eval (e t.1) ^^^ sumT e ts

theorem foldl_sumT (e : Nat → BitVec 64) : ∀ (ts : List (Nat × ShiftOp)) (c : BitVec 64),
    ts.foldl (fun acc t => acc ^^^ t.2.eval (e t.1)) c = c ^^^ sumT e ts
  | [], c => by simp [sumT]
  | t :: ts, c => by rw [List.foldl_cons, foldl_sumT e ts, sumT, BitVec.xor_assoc]

theorem sumT_append (e : Nat → BitVec 64) : ∀ xs ys : List (Nat × ShiftOp), sumT e (xs ++ ys) = sumT e xs ^^^ sumT e ys
  | [], ys => by simp [sumT]
  | x :: xs, ys => by rw [List.cons_append, sumT, sumT_append e xs ys, sumT, BitVec.xor_assoc]

theorem sumT_toggle (e : Nat → BitVec 64) (t : Nat × ShiftOp) : ∀ ts : List (Nat × ShiftOp),
    sumT e (toggleTerm t ts) = t.2.eval (e t.1) ^^^ sumT e ts
  | [] => rfl
  | u :: ts => by
    unfold toggleTerm
    split
    · rename_i h; subst h
      rw [sumT, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · rw [sumT, sumT_toggle e t ts, sumT, ← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_comm (u.2.eval _)]

theorem sumT_toggles (e : Nat → BitVec 64) : ∀ ts acc : List (Nat × ShiftOp),
    sumT e (ts.foldl (fun acc t => toggleTerm t acc) acc) = sumT e ts ^^^ sumT e acc
  | [], acc => by simp [sumT]
  | t :: ts, acc => by
    rw [List.foldl_cons, sumT_toggles e ts, sumT_toggle, sumT, ← BitVec.xor_assoc, BitVec.xor_comm (sumT e ts)]

theorem plain_zero {o : ShiftOp} (h : o.plain = true) : o.eval 0#64 = 0#64 := by
  have := ShiftOp.plain_xor h 0#64 0#64
  rwa [BitVec.xor_self, BitVec.xor_self] at this

/-- `w'` differs from `w` only in the slots of `os`, in each by a multiple of `Y^3 + Y + 1`. -/
structure Moves (sb : Nat) (os : List Nat) (w w' : Nat → BitVec 64) : Prop where
  same : ∀ j, moved sb os j = false → w' j = w j
  limbs : ∀ s ∈ os, ∀ e, e = (fun j => w' j ^^^ w j) →
    e (slotWord sb s 0) = e (slotWord sb s 3) ∧ e (slotWord sb s 1) = e (slotWord sb s 3) ^^^ e (slotWord sb s 4) ∧
      e (slotWord sb s 2) = e (slotWord sb s 4)

section Moves

variable {sb : Nat} {os : List Nat} {w w' : Nat → BitVec 64}

theorem Moves.shadow (h : Moves sb os w w') (t : Nat × ShiftOp) (hp : moved sb os t.1 = true → t.2.plain = true) :
    t.2.eval (w' t.1) = t.2.eval (w t.1) ^^^ sumT (fun j => w' j ^^^ w j) (shadow sb os t) := by
  unfold SemVmField192.shadow
  cases hm : moved sb os t.1 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, sumT, BitVec.xor_zero]; rw [h.same _ hm]
  | true =>
    have hpl := hp hm
    simp only [↓reduceIte]
    unfold moved at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hm
    obtain ⟨⟨h1, h2⟩, h3⟩ := hm
    obtain ⟨l0, l1, l2⟩ := h.limbs _ h3 _ rfl
    have key : ∀ d : BitVec 64, w' t.1 ^^^ w t.1 = d → t.2.eval (w' t.1) = t.2.eval (w t.1) ^^^ t.2.eval d := by
      intro d hd
      rw [← ShiftOp.plain_xor hpl, ← hd]
      congr 1
      rw [BitVec.xor_comm (w' t.1), ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have hj : ∀ m, (t.1 - sb) % 8 = m → t.1 = slotWord sb ((t.1 - sb) / 8) m := fun m hm => by unfold slotWord; omega
    have hc : (t.1 - sb) % 8 = 0 ∨ (t.1 - sb) % 8 = 1 ∨ (t.1 - sb) % 8 = 2 ∨ (t.1 - sb) % 8 = 3 ∨ (t.1 - sb) % 8 = 4 := by omega
    have b3 : sb + 8 * ((t.1 - sb) / 8) + 3 = slotWord sb ((t.1 - sb) / 8) 3 := rfl
    have b4 : sb + 8 * ((t.1 - sb) / 8) + 4 = slotWord sb ((t.1 - sb) / 8) 4 := rfl
    rcases hc with c | c | c | c | c <;> simp only [c, sumT, BitVec.xor_zero, b3, b4] <;> have e := hj _ c
    · exact key _ (by rw [← l0, ← e])
    · rw [← ShiftOp.plain_xor hpl]; exact key _ (by rw [← l1, ← e])
    · exact key _ (by rw [← l2, ← e])
    · exact key _ (by rw [← e])
    · exact key _ (by rw [← e])

theorem Moves.eval (h : Moves sb os w w') (l : WordLin) (hl : still sb os l = true) : l.eval w' = l.eval w := by
  unfold still at hl
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hl
  obtain ⟨hp, hs⟩ := hl
  have go : ∀ ts : List (Nat × ShiftOp), (∀ t ∈ ts, moved sb os t.1 = false ∨ t.2.plain = true) →
      sumT w' ts = sumT w ts ^^^ sumT (fun j => w' j ^^^ w j) (ts.flatMap (SemVmField192.shadow sb os)) := by
    intro ts
    induction ts with
    | nil => intro _; simp [sumT]
    | cons t ts ih =>
      intro ht
      rw [List.flatMap_cons, sumT_append, sumT, sumT, ih fun t h => ht t (List.mem_cons_of_mem _ h),
        h.shadow t fun hm => (ht t List.mem_cons_self).resolve_left (by simp [hm])]
      ac_rfl
  have hz := sumT_toggles (fun j => w' j ^^^ w j) (l.terms.flatMap (SemVmField192.shadow sb os)) []
  rw [hs] at hz
  simp only [sumT, BitVec.xor_zero] at hz
  unfold WordLin.eval
  rw [foldl_sumT, foldl_sumT, go _ hp, ← hz, BitVec.xor_zero]

end Moves

/-! ## The products in `GF(2^320)` -/

/-- The word `m` of the element `x`'s slot. -/
def limb (x : BinExt320) (m : Nat) : BitVec 64 := (limbs x).getD m 0#64

/-- The lane with the products' limbs those of the products in `GF(2^320)`. -/
def lift (r : CompiledSemRegion) (w : Nat → BitVec 64) : Nat → BitVec 64 := fun j =>
  let sb := r.src.slotBase
  if moved sb (outs r) j then
    match (prods r).find? (fun p => p.2.2 == (j - sb) / 8) with
    | some p => limb (evalSlot (laneSlots w sb p.1) * evalSlot (laneSlots w sb p.2.1)) ((j - sb) % 8)
    | none => w j
  else w j

theorem evalLin192_bare (S : Nat → Fin 512 → Bool) {l : BinExtLin} {s : Nat} (h : ELin.bareSlot? l = some s) :
    evalLin192 S l = low3 (evalSlot (S s)) := by
  obtain ⟨c, ts⟩ := l
  unfold ELin.bareSlot? at h
  split at h
  · rename_i t ht
    split at h
    · rename_i hc
      cases h
      obtain ⟨hc0, hf, hk⟩ := hc
      simp only at hc0 ht
      have z : low3 0 = (0 : bin192.E) := by decide +kernel
      have o : low3 1 = (1 : bin192.E) := by decide +kernel
      simp only [evalLin192, ht, List.foldr_cons, List.foldr_nil, hc0, hk, z, o]
      grind
    · cases h
  · cases h

theorem prodOf_some {row : BinExtRow} {p : Nat × Nat × Nat} (h : prodOf row = some p) :
    ELin.bareSlot? row.a = some p.1 ∧ ELin.bareSlot? row.b = some p.2.1 ∧ ELin.bareSlot? row.c = some p.2.2 := by
  simp only [prodOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
  exact ⟨ha, hb, hc⟩

theorem slot_val (w : Nat → BitVec 64) (sb s : Nat) :
    evalSlot (laneSlots w sb s) = ofW ((List.range 5).map fun k => w (slotWord sb s k)) := evalSlot_laneSlots w sb s

/-- Two elements with one value in `GF(2^192)` differ by a multiple of `Y^3 + Y + 1`. -/
theorem same_low3 {x y : BinExt320} (h : low3 x = low3 y) :
    limb x 0 ^^^ limb y 0 = limb x 3 ^^^ limb y 3 ∧
      limb x 1 ^^^ limb y 1 = (limb x 3 ^^^ limb y 3) ^^^ (limb x 4 ^^^ limb y 4) ∧
      limb x 2 ^^^ limb y 2 = limb x 4 ^^^ limb y 4 := by
  obtain ⟨h0, h1, h2⟩ := ofW3_inj h
  simp only [red3, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
  change limb x 0 ^^^ limb x 3 = limb y 0 ^^^ limb y 3 at h0
  change limb x 1 ^^^ limb x 3 ^^^ limb x 4 = limb y 1 ^^^ limb y 3 ^^^ limb y 4 at h1
  change limb x 2 ^^^ limb x 4 = limb y 2 ^^^ limb y 4 at h2
  have sw : ∀ a b c d : BitVec 64, a ^^^ c = b ^^^ d → a ^^^ b = c ^^^ d := by
    intro a b c d h
    have e : a = b ^^^ d ^^^ c := by rw [← h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [e, BitVec.xor_comm (b ^^^ d ^^^ c), ← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor,
      BitVec.xor_comm]
  refine ⟨sw _ _ _ _ h0, ?_, sw _ _ _ _ h2⟩
  rw [BitVec.xor_assoc, BitVec.xor_assoc (limb y 1)] at h1
  rw [sw _ _ _ _ h1]
  ac_rfl

theorem limb_slot (w : Nat → BitVec 64) (sb s m : Nat) (hm : m < 5) :
    limb (evalSlot (laneSlots w sb s)) m = w (slotWord sb s m) := by
  unfold limb
  rw [limbs_slot]
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;>
    simp [slotVals, List.range, List.range.loop, WordLin.eval_word]

theorem low3_mul (w : Nat → BitVec 64) (sb s t : Nat) (hs3 : w (slotWord sb s 3) = 0#64) (hs4 : w (slotWord sb s 4) = 0#64)
    (ht3 : w (slotWord sb t 3) = 0#64) (ht4 : w (slotWord sb t 4) = 0#64) :
    low3 (evalSlot (laneSlots w sb s) * evalSlot (laneSlots w sb t)) =
      low3 (evalSlot (laneSlots w sb s)) * low3 (evalSlot (laneSlots w sb t)) := by
  have v : ∀ u, w (slotWord sb u 3) = 0#64 → w (slotWord sb u 4) = 0#64 →
      evalSlot (laneSlots w sb u) = ofW [w (slotWord sb u 0), w (slotWord sb u 1), w (slotWord sb u 2), 0#64, 0#64] ∧
        low3 (evalSlot (laneSlots w sb u)) = ofW3 (w (slotWord sb u 0)) (w (slotWord sb u 1)) (w (slotWord sb u 2)) := by
    intro u h3 h4
    refine ⟨?_, ?_⟩
    · rw [slot_val]; simp only [List.range, List.range.loop, List.map_cons, List.map_nil, h3, h4]
    · have e : ∀ m < 5, (limbs (evalSlot (laneSlots w sb u))).getD m 0#64 = w (slotWord sb u m) := fun m hm => limb_slot w sb u m hm
      unfold low3 val3 red3
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), h3, h4]
      simp only [BitVec.xor_zero]
  obtain ⟨es, ls⟩ := v s hs3 hs4
  obtain ⟨et, lt⟩ := v t ht3 ht4
  rw [ls, lt, es, et]
  exact reduce3_mul ..

section Lift

variable {r : CompiledSemRegion} {w : Nat → BitVec 64}

theorem moved_slot (sb : Nat) (os : List Nat) (s m : Nat) (hm : m < 8) :
    moved sb os (slotWord sb s m) = (decide (m < 5) && os.contains s) := by
  unfold moved slotWord
  rw [show (sb + 8 * s + m - sb) % 8 = m by omega, show (sb + 8 * s + m - sb) / 8 = s by omega,
    decide_eq_true (show sb ≤ sb + 8 * s + m by omega), Bool.true_and]

theorem find_out {ps : List (Nat × Nat × Nat)} (hn : (ps.map (·.2.2)).Nodup) {p : Nat × Nat × Nat} (hp : p ∈ ps) :
    ps.find? (fun q => q.2.2 == p.2.2) = some p := by
  induction ps with
  | nil => cases hp
  | cons q ps ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.find?_cons]
    rcases List.mem_cons.mp hp with rfl | h
    · simp
    · have : (q.2.2 == p.2.2) = false := by
        rw [beq_eq_false_iff_ne]
        exact fun e => hn.1 (e ▸ List.mem_map_of_mem h)
      rw [this]
      exact ih hn.2 h

theorem lift_out (hn : (outs r).Nodup) {p : Nat × Nat × Nat} (hp : p ∈ prods r) (m : Nat) (hm : m < 5) :
    lift r w (slotWord r.src.slotBase p.2.2 m) =
      limb (evalSlot (laneSlots w r.src.slotBase p.1) * evalSlot (laneSlots w r.src.slotBase p.2.1)) m := by
  have hin : (outs r).contains p.2.2 = true := List.contains_iff_mem.mpr (List.mem_map_of_mem hp)
  unfold lift
  dsimp only
  rw [moved_slot _ _ _ _ (by omega), hin, decide_eq_true hm]
  have e8 : (slotWord r.src.slotBase p.2.2 m - r.src.slotBase) / 8 = p.2.2 := by unfold slotWord; omega
  have m8 : (slotWord r.src.slotBase p.2.2 m - r.src.slotBase) % 8 = m := by unfold slotWord; omega
  rw [e8, m8, find_out hn hp]
  rfl

theorem lift_same {j : Nat} (h : moved r.src.slotBase (outs r) j = false) : lift r w j = w j := by
  unfold lift; simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem pinned_zero {j : Nat} (h : (pinned j).Sat w) : w j = 0#64 := by
  simpa [pinned, WordAndRow.Sat, WordLin.eval, ShiftOp.eval] using h

/-- Replay the product triples emitted for a region on the actual words
of a lane. Padding is checked on every allocated slot, including slots
that appear in no product. -/
def checkProducts192 (r : CompiledSemRegion) (w : Nat → BitVec 64) : Bool :=
  let sb := r.src.slotBase
  let read := fun s => low3 (ofW ((List.range 5).map fun k => w (slotWord sb s k)))
  (prods r).all (fun p => decide (read p.1 * read p.2.1 = read p.2.2)) &&
    (List.range r.blockSlots).all fun s =>
      w (slotWord sb s 5) == 0#64 && w (slotWord sb s 6) == 0#64 && w (slotWord sb s 7) == 0#64

/-- The region check ensures that conversion to triples loses no row. -/
theorem fieldSat192_of_products (shape : over192 r = true) (ok : checkProducts192 r w = true) :
    FieldSat192 r w := by
  simp only [over192, Bool.and_eq_true] at shape
  have all := List.all_eq_true.mp shape.1.1.1.1.1
  simp only [checkProducts192, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  constructor
  · intro row hrow
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (all row hrow)
    obtain ⟨ha, hb, hc⟩ := prodOf_some hp
    have eq := ok.1 p (List.mem_filterMap.mpr ⟨row, hrow, hp⟩)
    rw [evalLin192_bare _ ha, evalLin192_bare _ hb, evalLin192_bare _ hc,
      slot_val, slot_val, slot_val, eq]
    exact bin192.add_self _
  · intro s hs
    obtain ⟨⟨a,b⟩,c⟩ := ok.2 s (List.mem_range.mpr hs)
    exact (tailZero_laneSlots _ _ _).mpr ⟨a,b,c⟩

/-- **A lane over `GF(2^192)` is one over `GF(2^320)`**, but for the limbs of its products, which nothing shows. -/
theorem lift192 (h : over192 r = true) (hsat : r.circuit.Sat w) (hf : FieldSat192 r w) :
    r.circuit.Sat (lift r w) ∧ r.FieldSat (lift r w) ∧ ∀ j ∈ shown r, lift r w j = w j := by
  unfold over192 at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_iff_mem,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨⟨⟨⟨⟨hall, hn⟩, hps⟩, hand⟩, hmul⟩, hshown⟩ := h
  have pz : ∀ s m, pinned (slotWord r.src.slotBase s m) ∈ r.circuit.andRows → w (slotWord r.src.slotBase s m) = 0#64 :=
    fun s m hm => pinned_zero (hsat.1 _ hm)
  -- A product's value over `GF(2^192)` is its slot's.
  have hval : ∀ p ∈ prods r, low3 (evalSlot (laneSlots w r.src.slotBase p.1) * evalSlot (laneSlots w r.src.slotBase p.2.1)) =
      low3 (evalSlot (laneSlots w r.src.slotBase p.2.2)) := by
    intro p hp
    obtain ⟨row, hrow, hr⟩ := List.mem_filterMap.mp hp
    obtain ⟨ea, eb, ec⟩ := prodOf_some hr
    have he := hf.1 row hrow
    rw [evalLin192_bare _ ea, evalLin192_bare _ eb, evalLin192_bare _ ec] at he
    obtain ⟨_, ⟨p3, p4⟩, q3, q4⟩ := hps p hp
    rw [low3_mul w _ _ _ (pz _ _ p3) (pz _ _ p4) (pz _ _ q3) (pz _ _ q4)]
    exact eq_of_add he
  have hm : Moves r.src.slotBase (outs r) w (lift r w) := by
    refine ⟨fun j hj => lift_same hj, ?_⟩
    rintro s hs e rfl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    have := same_low3 (hval p hp)
    simp only [limb_slot w _ _ _ (show 0 < 5 by decide), limb_slot w _ _ _ (show 1 < 5 by decide),
      limb_slot w _ _ _ (show 2 < 5 by decide), limb_slot w _ _ _ (show 3 < 5 by decide),
      limb_slot w _ _ _ (show 4 < 5 by decide)] at this
    simp only [lift_out hn hp 0 (by decide), lift_out hn hp 1 (by decide), lift_out hn hp 2 (by decide),
      lift_out hn hp 3 (by decide), lift_out hn hp 4 (by decide)]
    exact this
  have hsame : ∀ s, (outs r).contains s = false → evalSlot (laneSlots (lift r w) r.src.slotBase s) = evalSlot (laneSlots w r.src.slotBase s) := by
    intro s hs
    rw [slot_val, slot_val]
    congr 1
    refine List.map_congr_left fun k hk => lift_same ?_
    rw [moved_slot _ _ _ _ (by have := List.mem_range.mp hk; omega), hs, Bool.and_false]
  refine ⟨⟨fun row hrow => ?_, fun row hrow => ?_⟩, ⟨fun row hrow => ?_, fun s hs => ?_⟩, fun j hj => lift_same (hshown j hj)⟩
  · obtain ⟨⟨a, b⟩, c⟩ := hand row hrow
    have := hsat.1 row hrow
    unfold WordAndRow.Sat at this ⊢
    rwa [hm.eval _ a, hm.eval _ b, hm.eval _ c]
  · obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hmul row hrow
    have := hsat.2 row hrow
    unfold IntMul64Row.Sat at this ⊢
    rwa [hm.eval _ a, hm.eval _ b, hm.eval _ c, hm.eval _ d]
  · obtain ⟨p, hr⟩ := Option.isSome_iff_exists.mp (hall row hrow)
    have hp : p ∈ prods r := List.mem_filterMap.mpr ⟨row, hrow, hr⟩
    obtain ⟨ea, eb, ec⟩ := prodOf_some hr
    obtain ⟨⟨na, nb⟩, _⟩ := hps p hp
    have ha : (outs r).contains p.1 = false := by simpa using na
    have hb : (outs r).contains p.2.1 = false := by simpa using nb
    rw [eval_bareSlot _ ea, eval_bareSlot _ eb, eval_bareSlot _ ec, hsame _ ha, hsame _ hb]
    have : evalSlot (laneSlots (lift r w) r.src.slotBase p.2.2) =
        evalSlot (laneSlots w r.src.slotBase p.1) * evalSlot (laneSlots w r.src.slotBase p.2.1) := by
      generalize hx : evalSlot (laneSlots w r.src.slotBase p.1) * evalSlot (laneSlots w r.src.slotBase p.2.1) = x
      rw [slot_val]
      have e : ∀ m < 5, lift r w (slotWord r.src.slotBase p.2.2 m) = limb x m := fun m hm => hx ▸ lift_out hn hp m hm
      simp only [List.range, List.range.loop, List.map_cons, List.map_nil]
      rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide)]
      have := ofW_limbs x []
      rwa [List.append_nil] at this
    rw [this]
    exact PanZk.Zkvm.BinExtVole.binExt_add_self _
  · have := (tailZero_laneSlots _ _ _).mp (hf.2 s hs)
    refine (tailZero_laneSlots _ _ _).mpr ?_
    rw [lift_same (by rw [moved_slot _ _ _ _ (by decide)]; rfl), lift_same (by rw [moved_slot _ _ _ _ (by decide)]; rfl),
      lift_same (by rw [moved_slot _ _ _ _ (by decide)]; rfl)]
    exact this

end Lift

/-! ## Regions without products -/

theorem over192_of_nil {r : CompiledSemRegion} (h : r.bx = []) : over192 r = true := by
  have ho : prods r = [] := by simp [prods, h]
  have hm : ∀ sb j, moved sb [] j = false := fun sb j => by simp [moved]
  have hs : ∀ sb l, still sb [] l = true := by
    intro sb l
    have : l.terms.flatMap (shadow sb []) = [] := by simp [shadow, hm]
    simp [still, hm, this]
  simp [over192, outs, ho, h, hs, hm]

/-- Whether an operation puts no row in the field system. -/
def rowless : SOp → Bool
  | .extMul .. | .extToWords .. => false
  | _ => true

theorem bx_fold (sb : Nat) : ∀ (ops : List SOp) (p : RSt × XSt), ops.all rowless = true → p.2.bx = [] →
    (ops.foldl (stepX sb) p).2.bx = []
  | [], _, _, h => h
  | op :: ops, p, ha, h => by
    rw [List.all_cons, Bool.and_eq_true] at ha
    refine bx_fold sb ops _ ha.2 ?_
    cases op <;> first | exact h | simp [rowless] at ha

/-- **A region that multiplies no field values means the same over either field.** -/
theorem over192_of_rowless {src : SemSrc} (h : src.ops.all rowless = true) : over192 (compile src) = true := by
  refine over192_of_nil ?_
  show (run2 src).2.bx = []
  rw [run2_snd]
  exact bx_fold _ _ _ h rfl

/-! ## Books -/

/-- The lanes with their products lifted. -/
def liftLane (l : SemSrc × (Nat → BitVec 64)) : SemSrc × (Nat → BitVec 64) := (l.1, lift (compile l.1) l.2)

section Book

variable (b : SemBook) (h192 : ∀ src ∈ b.srcs, over192 (compile src) = true)

include h192

/-- **`book_sound` for lanes whose field rows hold over `GF(2^192)`.** Every enabled lane's record is in the semantics of the
book, in which a product is one of `GF(2^320)`. -/
theorem book_sound192 (hcost : ∀ src ∈ b.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ FieldSat192 (compile l.1) l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(heap (l.2 a)).1, (heap (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j []) :
    ∀ l ∈ lanes, l.2 wEn = BitVec.allOnes 64 →
      BookSem b heap sponge (recOfVals ((compile l.1).record.map l.2)) := by
  have L := fun l hl => lift192 (h192 _ (hSat l hl).1) (hSat l hl).2.1 (hSat l hl).2.2
  have rec_ : ∀ l ∈ lanes, (compile l.1).record.map (lift (compile l.1) l.2) = (compile l.1).record.map l.2 :=
    fun l hl => List.map_congr_left fun j hj => (L l hl).2.2 j (by unfold shown; simp [hj])
  have port : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts ++ (compile l.1).arenaPorts ++ (compile l.1).hashPorts,
      lift (compile l.1) l.2 p.en = l.2 p.en ∧ (∀ a, p.addr = some a → lift (compile l.1) l.2 a = l.2 a) ∧
        p.vals.map (lift (compile l.1) l.2) = p.vals.map l.2 := by
    intro l hl p hp
    have hin : ∀ j ∈ p.en :: p.addr.toList ++ p.vals, lift (compile l.1) l.2 j = l.2 j := fun j hj =>
      (L l hl).2.2 j (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, hj⟩)))
    exact ⟨hin _ (by simp), fun a ha => hin a (by simp [ha]), List.map_congr_left fun j hj => hin j (by simp [hj])⟩
  have key := book_sound b hcost heap sponge (lanes.map liftLane)
    (fun l' hl' => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
      exact ⟨(hSat l hl).1, (L l hl).1, (L l hl).2.1⟩)
    (fun l' hl' p hp hen => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
      obtain ⟨e1, _, e3⟩ := port l hl p (by simp only [List.mem_append]; exact Or.inl (Or.inl hp))
      obtain ⟨m, hm, hv⟩ := hExec l hl p hp (by rw [← e1]; exact hen)
      exact ⟨liftLane m, List.mem_map_of_mem hm, e3.trans (hv.trans (rec_ m hm).symm)⟩)
    (fun l' hl' p hp hen => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
      obtain ⟨e1, e2, e3⟩ := port l hl p (by simp only [List.mem_append]; exact Or.inl (Or.inr hp))
      obtain ⟨a, ha, hv⟩ := hArena l hl p hp (by rw [← e1]; exact hen)
      refine ⟨a, ha, e3.trans ?_⟩
      show _ = [(heap (lift (compile l.1) l.2 a)).1, (heap (lift (compile l.1) l.2 a)).2]
      rw [hv, e2 a ha])
    (fun l' hl' p hp hen => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
      obtain ⟨e1, _, e3⟩ := port l hl p (by simp only [List.mem_append]; exact Or.inr hp)
      show sponge (p.vals.map (lift (compile l.1) l.2))
      rw [e3]
      exact hHash l hl p hp (by rw [← e1]; exact hen))
    (fun l' hl' tp htp hen => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
      have hin : ∀ j ∈ tp.en :: tp.key :: tp.vals, lift (compile l.1) l.2 j = l.2 j := fun j hj =>
        (L l hl).2.2 j (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, htp, hj⟩))
      obtain ⟨j, hj, hk, hv⟩ := hTable l hl tp htp (by rw [← hin _ (by simp)]; exact hen)
      exact ⟨j, hj, (hin _ (by simp)).trans hk, (List.map_congr_left fun j hj => hin j (by simp [hj])).trans hv⟩)
  intro l hl hen
  have := key (liftLane l) (List.mem_map_of_mem hl)
    (((L l hl).2.2 wEn (by simp [shown, CompiledSemRegion.record])).trans hen)
  rwa [show (compile (liftLane l).1).record.map (liftLane l).2 = _ from rec_ l hl] at this

/-- `SemVmLinks.links_book_sound` and `links_entry_sound` for a trace whose field rows hold over `GF(2^192)`. -/
theorem links_sound192 (hcost : ∀ src ∈ b.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64) (T : SemVmLinks.Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ FieldSat192 (compile l.1) l.2)
    (hOk : T.LinksOk b) :
    (∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
      BookSem b (SemVmLinks.heapOf T.arena) T.spongeRel (recOfVals ((compile l.1).record.map l.2))) ∧
    (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
      BookSem b (SemVmLinks.heapOf T.arena) T.spongeRel (recOfVals (entryRecord.map T.entry))) := by
  have lanes := book_sound192 b h192 hcost (SemVmLinks.heapOf T.arena) T.spongeRel (tableLanes T.tabs) hSat
    (hExec_of_kinds _ (SemVmLinks.exec_gives_hLook T hOk.exec)
      (adjacent_gives_hExec T.tabs (SemVmLinks.adj_gives_AdjFact T.tabs hOk.adj))
      (static_gives_hExec T.tabs (SemVmLinks.static_gives_StaticFact b T.tabs hOk.static)))
    (SemVmLinks.arena_gives_hArena T hOk.arena)
    (hHash_of_kinds T.spongeRel _ (SemVmLinks.hash_gives_hLookHash T hOk.hash)
      (aligned_gives_hHash T.spongeRel T.tabs (SemVmLinks.compRec T) (SemVmLinks.aligned_gives_AlignedFact T hOk.aligned)))
    (table_gives_hTable T.tabs (SemVmLinks.table_gives_TableFact T.tabs hOk.table))
  refine ⟨lanes, fun hwe hcopy => ?_⟩
  obtain ⟨m, hm, hv⟩ := SemVmLinks.copy_gives_root T entryRecord hcopy
  have h0 := congrArg (fun l => l.head?) hv
  simp [entryRecord, CompiledSemRegion.record, hwe] at h0
  rw [hv]
  exact lanes m hm h0.symm

/-- Replay the finite field checks for each committed lane before
transporting its words to the ordinary book semantics. -/
theorem checked_links_sound192 (hcost : ∀ src ∈ b.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64) (T : SemVmLinks.Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ checkProducts192 (compile l.1) l.2 = true)
    (hOk : T.LinksOk b) :
    (∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
      BookSem b (SemVmLinks.heapOf T.arena) T.spongeRel (recOfVals ((compile l.1).record.map l.2))) ∧
    (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
      BookSem b (SemVmLinks.heapOf T.arena) T.spongeRel (recOfVals (entryRecord.map T.entry))) :=
  links_sound192 b h192 hcost T (fun l hl =>
    let ⟨src, sat, ok⟩ := hSat l hl
    ⟨src, sat, fieldSat192_of_products (h192 _ src) ok⟩) hOk

end Book

#assert_std_axioms lift192 book_sound192 links_sound192

#assert_std_axioms checked_links_sound192

end PanZk.Zkvm.SemVmField192
