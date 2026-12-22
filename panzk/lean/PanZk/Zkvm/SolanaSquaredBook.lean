-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Liveness
import PanZk.Zkvm.SolanaSquaredBook.Pays

/-!
# `solanaSquaredStepBook`: a batch of the SolanaSquared kernel as one proof

* `Commit`: the commitment of an `L2State` the book opens: hash chains and trees whose collisions can be written down.
* `Wires`, `Program`: the book's sixteen regions, and the relation `Run` they compute.
* `Rules`, `RulesAccount`, `Regions*`: every region meets its contract.
* `Accounts`, `Meaning`, `Refine`, `RefineExec`: a `Run` is `applyAll` of some actions of the kernel.
* `Sound`: what an accepted proof says, for one batch, with the claims it leaves discharged, and for a recursion over batches.
* `Liveness`: a deposit is an item of the book wherever it goes, so none holds up the queue.
* `Pays`: whom a batch pays is what its transactions' digests name.
-/
