-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralSerialize
import SolanaLift.SolanaSquaredSbpfGeneralCheck
import SolanaLift.SolanaSquaredSbpfGeneralLedger
import SolanaLift.SolanaSquaredSbpfGeneralExample

/-! Regression checks at the two boundaries. The heap only supplies the
instruction fields read by the serializer. No book run is assumed. -/

namespace SolanaLift.SolanaSquared.SbpfGeneral.Examples

open Svm SolanaLift.Refine PanZk.Zkvm PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Dg Comp)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence
open SolanaLift.SolanaSquared.SbpfEvidence.Witness

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

/-- Three keys, program at index two, zero instruction accounts, three data bytes. -/
private def packed (data : Word) : Heap := fun x =>
  if x = 2#64 then (64#64, 0#64)
  else if x = 64#64 then (0#64, 0x3000000#64)
  else if x = 72#64 then (0#64, 0x0300020000000000#64)
  else if x = 73#64 then (data, 0#64)
  else (0#64, 0#64)

theorem ping_bytes :
    v0.buffer txn ask = legacyBytes (packed 0x090807#64) 0#64 144#64 3#64 v0.key := by
  apply v0.buffer_eq rfl rfl (fun _ h => (Nat.not_lt_zero _ h).elim) rfl
  intro i hi
  change i < 3 at hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> rfl

/-- Only the last byte before the program address changes. -/
theorem ping_bad_tail :
    v0.buffer txn ask ≠ legacyBytes (packed 0x080807#64) 0#64 144#64 3#64 v0.key := by
  intro eq
  rw [ping_bytes] at eq
  have h := congrArg (fun b : ByteArray => b.get! 18) eq
  exact (by decide : (9 : UInt8) ≠ 8) h

theorem counter_bad_mark {elf : ByteArray} {rc : RuntimeCertificate env0.features elf}
    (h : SbpfFiles.IsCounter rc) (H : Comp) (mem : Heap) (r : AccountRow)
    (key : r.view.key = counterAddr0) (came : r.view.came = true)
    (bad : r.view.mark ≠ 7#64) :
    ¬ (counter_reading h).Columns H mem r := by
  intro col
  have m := col.crossing
  rw [key, came, if_pos rfl] at m
  exact bad (Option.some.inj m.symm)

#assert_std_axioms ping_bytes ping_bad_tail counter_bad_mark

end SolanaLift.SolanaSquared.SbpfGeneral.Examples
