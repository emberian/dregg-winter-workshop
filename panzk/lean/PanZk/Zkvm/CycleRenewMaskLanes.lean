-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleRenewMaskPorts

/-! # The 37 public evaluations from MachineMask.template

Every lane uses the bits of the public message constrained by the
scalar calls. The 192 fixed addresses are the registered bit basis.
Its construction from the six draws is a separate scalar computation.
-/
namespace PanZk.Zkvm.CycleRenewMaskLanes

open Lean.Grind Dsig.Sheetpan
open CyclePieces (E reading reading_lawful)
open CycleRenewLeaf (slot message)
open CycleRenewMaskPorts (check start public_slot)
open CycleRenewScalar (atP)
open CycleWork (ops ops_zero)
open WordCompile (ShiftOp)

set_option autoImplicit false

def basis (ms : List Nat) (i j : Nat) := atP ms (1+3*i+j)
def bitAddr (ms : List Nat) (k i : Nat) := (start ms k+i/5)*8+i%5
def pub (w : Seg) (k : Nat) := w (message (439+k))

private def extract (ms : List Nat) (i : Nat) : WRow :=
  { start := atP ms 0, count := 37,
    a := {terms := [{word := 8*13, op := 2+256*i}]}, b := {const := 1},
    c := {terms := [{word := 8*(i/5)+i%5}]} }

private def prod (ms : List Nat) (i j : Nat) : Row :=
  let s := basis ms i j
  { start := atP ms 0, count := 37,
    a := {terms := [{slot := i/5, gf := some (i%5)}]},
    b := {terms := [{slot := s%256, lane := .fixed (s/256)}]},
    c := {terms := [{slot := 14+3*i+j}]} }

private def total (ms : List Nat) (j : Nat) : Row :=
  { start := atP ms 0, count := 37,
    c := {terms := (List.range 65).map fun i => {slot := 14+3*i+j}} }

private def words (ms : List Nat) : WRegion :=
  { seg := 0, laneVars := 9, wordVars := 11,
    rows := (List.range 64).flatMap fun i => [extract ms i] }

private def fields (ms : List Nat) : Region :=
  { seg := 0, laneVars := 9, slotVars := 8,
    tailStart := atP ms 0, tailEnd := some (atP ms 0+37),
    rows := ((List.range 64).flatMap fun i => (List.range 3).flatMap fun j => [prod ms i j]) ++
      ((List.range 3).flatMap fun j => [total ms j]) }

private theorem word_table (ms : List Nat) :
    (MachineMask.template.piece ms).words = [words ms] := rfl

private theorem field_table (ms : List Nat) :
    (MachineMask.template.piece ms).regions = [fields ms] := rfl

variable {ps ms : List Nat} {w : Seg} {i j k : Nat}

private theorem installed (h : check ps ms w = true) :
    (words ms).Holds ops (fun _ => w) ∧ (fields ms).Holds reading w := by
  obtain ⟨hf,hw⟩ := CycleRenewScalar.holds (Bool.and_eq_true_iff.mp h).2
  exact ⟨hw _ (by rw [word_table]; exact List.mem_cons_self ..),
    hf.1 (fields ms) (by rw [field_table]; exact List.mem_cons_self ..)⟩

private theorem shift (v : UInt64) (hi : i < 64) :
    ops (2+256*i) v &&& 1 = if v.toNat.testBit i then 1 else 0 := by
  have all : (List.range 64).all (fun n =>
      decide ((ShiftOp.srl (UInt8.ofNat n)).pack.toNat = 2+256*n ∧
        (UInt8.ofNat n).toNat = n)) = true := by decide +kernel
  obtain ⟨code,count⟩ := _root_.of_decide_eq_true (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  rw [← code, CycleWork.ops_pack, ShiftOp.eval, count, ite_eq_right (by omega)]
  apply UInt64.eq_of_toBitVec_eq
  change ((v.toBitVec >>> i) &&& 1#64) = _
  change _ = (if v.toBitVec.getLsbD i then (1 : UInt64) else 0).toBitVec
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  cases e : v.toBitVec.getLsbD i <;> cases j <;>
    simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one, e]

theorem bit (h : check ps ms w = true) (hk : k < 37) (hi : i < 64) :
    w (bitAddr ms k i) = if (pub w k).toNat.testBit i then 1 else 0 := by
  have r := (installed h).1 (extract ms i)
    (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_cons_self ..⟩)
    (atP ms 0+k) (Nat.le_add_right ..) (Nat.add_lt_add_left hk _)
  simp only [extract, show (words ms).wordVars = 11 from rfl, WLin.eval, WRow.crossVal, LaneRef.resolve, List.foldl_cons, List.foldl_nil,
    ops_zero, show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl,
    UInt64.zero_xor, UInt64.xor_zero] at r
  have addr : (atP ms 0+k)*2^11 + 8*13 = 8*(start ms k+13) := by unfold start; omega
  have dest : (atP ms 0+k)*2^11 + (8*(i/5)+i%5) = bitAddr ms k i := by
    unfold bitAddr start
    omega
  have pair := public_slot h hk
  have input : w (8*(start ms k+13)) = pub w k :=
    (CycleRenewScalar.scalar (pair.1.trans pair.2)).1
  rw [addr,input,dest,shift _ hi] at r
  have t := congrArg (fun a => a ^^^ w (bitAddr ms k i)) r
  simpa only [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero, UInt64.zero_xor] using t.symm

def part (ms : List Nat) (w : Seg) (k j i : Nat) : E :=
  if (pub w k).toNat.testBit i then slot w (basis ms i j) else 0

private theorem localTerm (w : Seg) (l s : Nat) :
    Term.eval reading 8 w l {slot := s} = slot w (l*256+s) := by
  simp only [Term.eval, reading_lawful.frob, Nat.pow_zero, Semiring.pow_one, LaneRef.resolve]
  exact CycleRenewScalar.addressed w l s

theorem product (h : check ps ms w = true) (hk : k < 37) (hi : i < 64) (hj : j < 3) :
    slot w (start ms k+(14+3*i+j)) = part ms w k j i := by
  have r := (installed h).2.1 (prod ms i j)
    (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,
      List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,List.mem_cons_self ..⟩⟩)))
    (atP ms 0+k) (Nat.le_add_right ..) (Nat.add_lt_add_left hk _)
  have zero : Limbs.eval reading {} = 0 := reading_lawful.zero
  simp only [prod, show (fields ms).slotVars = 8 from rfl, Lin.eval, List.foldr_cons, List.foldr_nil, zero, Semiring.add_zero,
    Term.eval, LaneRef.resolve, reading_lawful.frob, Nat.pow_zero, Semiring.pow_one,
    CycleRenewScalar.addressed] at r
  have split : basis ms i j / 256 * 256 + basis ms i j % 256 = basis ms i j := by omega
  change reading.gf (w (bitAddr ms k i)) * slot w (basis ms i j / 256 * 256 + basis ms i j % 256) +
    slot w (start ms k+(14+3*i+j)) = 0 at r
  rw [bit h hk hi,split] at r
  rw [GatesSound.eq_of_add reading_lawful r]
  unfold part
  split
  · rw [show reading.gf 1 = 1 by decide +kernel, Semiring.one_mul]
  · rw [show reading.gf 0 = 0 from reading_lawful.zero, Semiring.zero_mul]

private theorem eval_terms (w : Seg) (l j : Nat) (is : List Nat) (z : E) :
    (is.map (fun i => ({slot := 14+3*i+j} : Term))).foldr
      (fun t v => t.eval reading 8 w l + v) z =
    is.foldr (fun i v => slot w (l*256+(14+3*i+j)) + v) 0 + z := by
  induction is with
  | nil => exact (CycleRenewScalar.zero_left _).symm
  | cons a is ih =>
    simp only [List.map_cons, List.foldr_cons, localTerm, ih]
    exact (Semiring.add_assoc _ _ _).symm

private theorem replace (h : check ps ms w = true) (hk : k < 37) (hj : j < 3)
    (is : List Nat) (hi : ∀ i ∈ is, i < 64) :
    is.foldr (fun i v => slot w (start ms k+(14+3*i+j)) + v) 0 =
    is.foldr (fun i v => part ms w k j i + v) 0 := by
  induction is with
  | nil => rfl
  | cons a is ih =>
    rw [List.foldr_cons,List.foldr_cons,product h hk (hi a (List.mem_cons_self ..)) hj,
      ih (fun i e => hi i (List.mem_cons_of_mem _ e))]

theorem evaluation (h : check ps ms w = true) (hk : k < 37) (hj : j < 3) :
    slot w (start ms k+(206+j)) = (List.range 64).foldr (fun i v => part ms w k j i + v) 0 := by
  have r := (installed h).2.1 (total ms j)
    (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,List.mem_cons_self ..⟩)))
    (atP ms 0+k) (Nat.le_add_right ..) (Nat.add_lt_add_left hk _)
  have zero : Limbs.eval reading {} = 0 := reading_lawful.zero
  simp only [total, show (fields ms).slotVars = 8 from rfl, Lin.eval, zero, List.foldr_nil, Semiring.zero_mul, CycleRenewScalar.zero_left] at r
  rw [show List.range 65 = List.range 64 ++ [64] from List.range_succ, List.map_append,
    List.foldr_append, eval_terms] at r
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    localTerm, Semiring.add_zero] at r
  rw [← replace h hk hj _ (fun _ hi => List.mem_range.mp hi)]
  exact GatesSound.eq_of_add reading_lawful r

structure result (ms : List Nat) (w : Seg) : Prop where
  bits : ∀ k < 37, ∀ i < 64,
    w (bitAddr ms k i) = if (pub w k).toNat.testBit i then 1 else 0
  values : ∀ k < 37, ∀ j < 3,
    slot w (start ms k+(206+j)) = (List.range 64).foldr (fun i v => part ms w k j i + v) 0

theorem sound (ps ms : List Nat) (w : Seg) (h : check ps ms w = true) : result ms w :=
  ⟨fun _ hk _ hi => bit h hk hi, fun _ hk _ hj => evaluation h hk hj⟩

theorem reject_bit (hk : k < 37) (hi : i < 64)
    (bad : w (bitAddr ms k i) ≠ if (pub w k).toNat.testBit i then 1 else 0) :
    check ps ms w ≠ true := fun h => bad (bit h hk hi)

#assert_std_axioms bit product evaluation sound reject_bit

end PanZk.Zkvm.CycleRenewMaskLanes
