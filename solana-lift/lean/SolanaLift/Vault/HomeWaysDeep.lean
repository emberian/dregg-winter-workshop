-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.HomeWays

/-!
# The way home of two instances

The two runs of `HomeWays` that go through two instances, each made twice: for what is so of the accounts (`wayKeeps`) and of the records (`wayMarks`). One run for both takes more than 8 GB in the kernel.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false
set_option Elab.async false

theorem way_2_keeps : wayTo 2 id (wayKeeps 2 id) = true := by decide +kernel
theorem way_2_marks : wayTo 2 id (wayMarks 2) = true := by decide +kernel
theorem way_2'_keeps : wayTo 2 keyToo (wayKeeps 2 keyToo) = true := by decide +kernel
theorem way_2'_marks : wayTo 2 keyToo (wayMarks 2) = true := by decide +kernel
theorem way_2 : wayRuns 2 id = true := way_both way_2_keeps way_2_marks
theorem way_2' : wayRuns 2 keyToo = true := way_both way_2'_keeps way_2'_marks

#assert_std_axioms way_2 way_2'
end SolanaLift.Vault
