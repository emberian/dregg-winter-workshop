-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.RecordsKept
import SolanaLift.Vault.Calls

/-!
# What is read of the ledger, and whose accounts cross, leave the vault as it is
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life Calls

set_option autoImplicit false

section
variable {S : Runtime} {Tx : Acc → Prop} {K : List UInt8 → Nat → UInt64} {Q : Asked} {H : Comp} {N : Native Unit} {vault : Dg}

/-- The opening of an account, and the two loops of `ran`. -/
def readJ : List Join := (accountF.loops ++ ran.loops).map fun s =>
  { stm := s, outs := [heapAt xAt 8, heapAt xLeft 8, heapAt lanes 448, heapAt xNode 32, heapAt xDigest 32, heapAt zOpening 8, heapAt zPlace 8, heapAt zLevel 8, heapAt zOne 8, heapAt zHome 32, heapAt zSibs 8, heapAt zTree 8, heapAt rLeft 16] }

theorem read_runs : sweepsOf [0] (fun _ => readJ) Calls.read 4000 (fun who o => tidy (who 0 + 1) [0] who (fun _ _ => false) o && sits (who 0 + 1) o && untouches o.at_ (who 0 + 1)) = true := by decide +kernel
theorem read_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 0 Calls.read :=
  still_ends (Ks := [0]) (by decide) (by decide) (fun B r => by rw [count_is (N := 1) (by decide +kernel) B r]; decide) (endsAs_of T Y (by decide) read_runs)

/-- Of what is found of the ledger and of the program no more than that it is written down in the heap.

A program's record is made under a name of its own, and nothing else is written. Who pays, the vault and the record are all that it touches. -/
def moverJ : List Join := (.unless (eq (at_ mNamed) 0) ledgerHas :: ledgerHas.branches).map fun s => { stm := s, outs := [heapAt slices 192, heapAt names 32, heapAt rentAt 32, heapAt mI (mDigest + 32 - mI)] }
theorem mover_runs : sweepsOf [0, 1, 6] (fun _ => moverJ) Calls.mover 6000 (fun who o => tidy (who 1 + 1) [0, 1, 6] who (fun _ _ => false) o && sits (who 1 + 1) o && untouches o.at_ (who 1 + 1)) = true := by decide +kernel
theorem mover_kept (T : Tidy' S) (Y : SystemDoes S) : Kept H N vault S Tx K Q 1 Calls.mover :=
  still_ends (Ks := [0, 1, 6]) (by decide) (by decide) (fun B r => by rw [count_is (N := 8) (by decide +kernel) B r]; decide) (endsAs_of T Y (by decide) mover_runs)
end

#assert_std_axioms read_kept mover_kept
end SolanaLift.Vault
