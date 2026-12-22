-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Sound

/-!
# `solanaSquaredStepBook`: a batch of the SolanaSquared kernel as one proof

* `Commit`: the commitment of an `L2State` the book opens: hash chains and trees whose collisions can be written down.
* `Wires`, `Program`: the book's twelve regions, and the relation `Run` they compute.
* `Rules`, `Regions*`: every region meets its contract.
* `Accounts`, `Meaning`, `Refine`, `RefineExec`: a `Run` is `applyAll` of some actions of the kernel.
* `Sound`: what an accepted proof says, for one batch and for a recursion over batches.
-/
