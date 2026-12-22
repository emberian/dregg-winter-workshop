-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmTwistBooks
import Dsig.Tactics.KernelDecide

/-! # `PanZk.Zkvm.SemVmTwistCanaries` — concrete lanes of a memory port

`twToothSrc` is a region with one port of two words and two accesses: it writes `arg1` at `arg0`,
then reads `arg0` and returns the word. Three lanes on `(1, 7)`:

* `wGood` reads `7`. It satisfies the circuit, the Twist fact holds of it, its log is a run of the
  memory, and it returns `7` (`tooth_twist_satisfiable`).
* `wStale` reads `0`, the word that was there before the write. It satisfies the circuit too: no
  row of a lane relates a read word to an earlier write. The Twist fact fails of it and no memory
  explains its log (`tooth_twist_load_bearing`). The memory argument is what holds a read to the
  last write.
* `wNull` reads `0` with the null flag set on an access that is enabled. It satisfies every row
  but the gated-address row of that access, and the Twist fact holds of it (the argument sees a
  read of the null address); its log is not a run (`tooth_gate_load_bearing`). The gated-address
  row, which ties the null flag to the access's enable, is what makes an enabled access a cycle on
  the memory. -/

namespace PanZk.Zkvm.SemVmTwistCanaries

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmTwist
open PanZk.Zkvm.SemVmTwistBooks
open Dsig.Piop.MemTwist (TOp Reads val)

set_option autoImplicit false

/-- `Reads` is decidable: a conjunction of word equalities. -/
def readsDec (m0 : Nat → BitVec 64) : (rest pre : List (TOp Nat 64)) → Decidable (Reads m0 pre rest)
  | [], _ => isTrue trivial
  | o :: t, pre =>
    match (inferInstance : Decidable (o.rd = val m0 pre o.key)), readsDec m0 t (pre ++ [o]) with
    | isTrue h1, isTrue h2 => isTrue ⟨h1, h2⟩
    | isFalse h1, _ => isFalse fun h => h1 h.1
    | isTrue _, isFalse h2 => isFalse fun h => h2 h.2

instance (m0 : Nat → BitVec 64) (pre rest : List (TOp Nat 64)) : Decidable (Reads m0 pre rest) :=
  readsDec m0 rest pre

/-- Two words of memory. -/
def twToothPort : TwistPort := ⟨0, [2]⟩

def twToothLayout : TwistLayout := { ncarry := 0, ports := [(twToothPort, 2)] }

/-- Write `arg1` at `arg0`, then read `arg0`. -/
def twToothSrc : SemSrc := SP.region 0 "twist_tooth" 1 do
  twToothLayout.begin
  let one ← SP.const 1#64
  let a ← SP.arg0
  let v ← SP.arg1
  let _ ← twToothLayout.write 0 0 one a v
  twToothLayout.read 0 1 one a

def wOf (l : List (BitVec 64)) : Nat → BitVec 64 := fun i => l.getD i 0#64

/-- Words: `en, arg0, arg1, fuel_in, region, scan, ok0`, a gap, the cell at `8`
(`inc, oh, rv, T`), the cell at `12`, then `status, fuel_out, ret0`. -/
def wGood : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 1#64, 7#64, 3#64, 0#64, 0#64, BitVec.allOnes 64, 0#64,
    7#64, 0#64, 0#64, 1#64, 0#64, 0#64, 7#64, 1#64, 0#64, 2#64, 7#64]

/-- The second access reads `0`. -/
def wStale : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 1#64, 7#64, 3#64, 0#64, 0#64, BitVec.allOnes 64, 0#64,
    7#64, 0#64, 0#64, 1#64, 0#64, 0#64, 0#64, 1#64, 0#64, 2#64, 0#64]

/-- The second access carries the null flag, and reads `0`. -/
def wNull : Nat → BitVec 64 :=
  wOf [BitVec.allOnes 64, 1#64, 7#64, 3#64, 0#64, 0#64, BitVec.allOnes 64, 0#64,
    7#64, 0#64, 0#64, 1#64, 0#64, 0#64, 0#64, BitVec.allOnes 64 <<< 63, 0#64, 2#64, 0#64]

/-- A lane's log. -/
def logOf (w : Nat → BitVec 64) : List (Query × Reply) := (compile twToothSrc).effects.filterMap (portQR w)

theorem twTooth_shape : twistShapeOk (compile twToothSrc).effects = true := by kernel_decide

/-- **Satisfiable.** The lane that reads what it wrote satisfies its circuit, the Twist fact holds
of it, its log is a run of the memory from zero, and it returns the word it wrote. -/
theorem tooth_twist_satisfiable :
    (compile twToothSrc).circuit.Sat wGood ∧ wGood wEn = BitVec.allOnes 64 ∧
    TwistFact twToothPort twToothSrc [wGood] ∧
    (walk twToothPort ⟨zeroMem, none⟩ (logOf wGood)).isSome = true ∧
    wGood (compile twToothSrc).ret0Word = 7#64 := by
  refine ⟨?_, by kernel_decide, ?_, by kernel_decide, by kernel_decide⟩
  · simp only [WordCircuit.Sat, WordAndRow.Sat, IntMul64Row.Sat]
    kernel_decide
  · unfold TwistFact
    kernel_decide

/-- **The memory argument is load-bearing.** The lane whose read returns the word from before its
own write satisfies the region's circuit, enabled, and returns `0` where the memory holds `7`. The
Twist fact fails of it, and its log is no run of any memory from zero. -/
theorem tooth_twist_load_bearing :
    (compile twToothSrc).circuit.Sat wStale ∧ wStale wEn = BitVec.allOnes 64 ∧
    wStale (compile twToothSrc).ret0Word = 0#64 ∧
    ¬ TwistFact twToothPort twToothSrc [wStale] ∧
    (walk twToothPort ⟨zeroMem, none⟩ (logOf wStale)).isNone = true := by
  refine ⟨?_, by kernel_decide, by kernel_decide, ?_, by kernel_decide⟩
  · simp only [WordCircuit.Sat, WordAndRow.Sat, IntMul64Row.Sat]
    kernel_decide
  · unfold TwistFact
    kernel_decide

/-- The gated-address row of the access at cell `12`: the row whose `C` side names the word `T`. -/
def isGateRow12 (r : WordAndRow) : Bool := r.c.terms.any fun t => t.1 == twT 12 && t.2 == ShiftOp.id

/-- **The gated-address row is load-bearing.** A lane whose second access is enabled and carries
the null flag satisfies every row of the circuit but that access's gated-address row; the Twist
fact holds of it (its cycle is a read of the null address); and its log, an enabled read returning
`0` where the memory holds `7`, is no run. With the row, such a lane does not satisfy the circuit. -/
theorem tooth_gate_load_bearing :
    (∀ r ∈ (compile twToothSrc).circuit.andRows.filter (fun r => !isGateRow12 r), r.Sat wNull) ∧
    ((compile twToothSrc).circuit.andRows.filter isGateRow12).length = 1 ∧
    wNull wEn = BitVec.allOnes 64 ∧
    TwistFact twToothPort twToothSrc [wNull] ∧
    (walk twToothPort ⟨zeroMem, none⟩ (logOf wNull)).isNone = true ∧
    ¬ (compile twToothSrc).circuit.Sat wNull := by
  refine ⟨?_, by kernel_decide, by kernel_decide, ?_, by kernel_decide, ?_⟩
  · simp only [WordAndRow.Sat]
    kernel_decide
  · unfold TwistFact
    kernel_decide
  · simp only [WordCircuit.Sat, WordAndRow.Sat, IntMul64Row.Sat]
    kernel_decide

/-- The satisfying lane through the theorem: `twist_table_sound` gives its run. -/
theorem tooth_twist_sound_applies :
    ∃ M', LanesRun twToothPort (compile twToothSrc).effects zeroMem [wGood] M' ∧ M' 1 = 7#64 := by
  obtain ⟨hsat, _, hT, _, _⟩ := tooth_twist_satisfiable
  have hwf : twistWF (compile twToothSrc).effects = true := by
    have h := twTooth_shape
    simp only [twistShapeOk, Bool.and_eq_true] at h
    exact h.1.1.1
  obtain ⟨M', hrun, hM'⟩ := twist_table_sound twToothPort (by decide) twToothSrc (by decide) (by decide) [wGood]
    (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact hsat) hwf hT
  refine ⟨M', hrun, ?_⟩
  rw [hM' 1 (by decide)]
  kernel_decide

end PanZk.Zkvm.SemVmTwistCanaries

#assert_std_axioms PanZk.Zkvm.SemVmTwistCanaries.tooth_twist_satisfiable
#assert_std_axioms PanZk.Zkvm.SemVmTwistCanaries.tooth_twist_load_bearing
#assert_std_axioms PanZk.Zkvm.SemVmTwistCanaries.tooth_gate_load_bearing
#assert_std_axioms PanZk.Zkvm.SemVmTwistCanaries.tooth_twist_sound_applies
