-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.HomeWays

/-!
# The way home of two instances

The two runs of `HomeWays` that go through two instances: some 7 GB each in the kernel, and so a module of their own.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false
set_option Elab.async false

theorem way_2 : wayRuns 2 id = true := by decide +kernel
theorem way_2' : wayRuns 2 keyToo = true := by decide +kernel

#assert_std_axioms way_2 way_2'
end SolanaLift.Vault
