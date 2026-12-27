-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.BatchSpan
import PanZk.Zkvm.SolanaSquaredBook.ClosedSound
import PanZk.Zkvm.SolanaSquaredBook.CrossRootPanelSound
import PanZk.Zkvm.SolanaSquaredBook.L1Vault
import PanZk.Zkvm.SolanaSquaredBook.WindOut
import PanZk.Zkvm.SolanaSquaredBook.LedgersOut
import PanZk.Zkvm.SolanaSquaredBook.EverybodyOut
import PanZk.Zkvm.SolanaSquaredBook.Follow
import PanZk.Zkvm.SolanaSquaredBook.OnSolana
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaExample
import PanZk.Zkvm.SolanaSquaredBook.Boundary
import PanZk.Zkvm.SolanaSquaredBook.MempoolBook
import PanZk.Zkvm.SolanaSquaredBook.MempoolLive
import PanZk.Zkvm.SolanaSquaredBook.SettlerPay
import PanZk.Zkvm.SolanaSquaredBook.OrderFill
import PanZk.Zkvm.SolanaSquaredBook.ReverseOrder
import PanZk.Zkvm.SolanaSquaredBook.Pays
import PanZk.Zkvm.SolanaSquaredBook.Signature
import PanZk.Zkvm.SolanaSquaredBook.Rotation
import PanZk.Zkvm.SolanaSquaredBook.Holder
import PanZk.Zkvm.SolanaSquaredBook.ChildIdentity
import PanZk.Zkvm.SolanaSquaredBook.OneLedger
import PanZk.Zkvm.SolanaSquaredBook.ChildSettles

/-!
# `solanaSquaredStepBook`: a batch of the SolanaSquared kernel as one proof

* `Commit`: the commitment of an `L2State` the book opens: hash chains and trees whose collisions can be written down.
* `Wires`, `Program`: the book's eighteen regions, and the relation `Run` they compute.
* `Signature`: a one-time key signs once. A second signature under it shows a value whose steps reach one the first showed.
* `Rotation`: a change of key goes on to a new generation of one-time keys. In the life of an account no one-time key signs twice, and a change of key is always left.
* `Holder`: what the holder of one-time keys signs, taken or not, in all its ledgers: one message a key, and never without a next.
* `Rules`, `RulesAccount`, `Regions*`: every region meets its contract.
* `Accounts`, `Meaning`, `Refine`, `RefineExec`: a `Run` is `applyAll` of some actions of the kernel.
* `Sound`: what an accepted proof says, for one batch, with the claims it leaves discharged, and for a recursion over batches.
* `Liveness`: a deposit is an item of the book wherever it goes, so none holds up the queue.
* `L1Claims`: the claims L1 establishes itself, on nobody's word, and the batches it settles by them.
* `Closed`, `ClosedRules`, `ClosedSent`, `ClosedPaid`, `ClosedKeys`, `ClosedStep`, `ClosedSound`: the step book with its claims checked in the same run, so that a
  proof leaves none: transfers that entries of the queue ordered, and what a key says, by a one-time signature or as a key of several: a leg, a change of key, and a
  key that a floor lists. L1 settles such a batch by one proof and carries nothing out.
* `BatchSpan`: many batches are one run of the book, which L1 settles by one proof; no batch of them is left out.
* `L1Vault`: a treasury replaces its verifier key in a vault where L1 checks the `.zolean` certificate itself.
* `Boundary`: what crosses between a ledger and the one above it, either way: taken or returned by a slot, at most once, and read by a path.
* `Mempool`, `MempoolBook`: a vault whose batches are entries of its queue on Solana alone. Its state is what those entries make, sealed ones among them, and a proof with
  as many actions as they come to is of them and nothing else.
* `MempoolLive`: key holders who say nothing stop no batch, every entry pays, runs or goes back, and whoever leaves such a vault needs Solana alone.
* `WindOut`: the end of a vault whose committee is gone: it pays everybody, once, and locks nothing. An account under any key leaves by a proof under it.
* `Follow`: what a holder keeps of the ledger, and that it pays them with nobody's help; and that whoever follows the batches from any server has the settled ledger or finds out that they do not.
* `OnSolana`: the vault keeps what opens its root. It is shown the records of each batch and puts them into the tree itself, so its table is the ledger under the root, and every holder leaves by it.
* `SettlerPay`: an exit for the work of settling a batch is paid to who did the work, whoever signs the settlement.
* `OrderFill`: an order from another chain, filled by a deposit: it has one record, filled and delivered or expired and never delivered.
* `ReverseOrder`: lamports of the ledger for a payment on another chain: a receipt there pays whoever made it, or its absence after the last time gives them back, and never both.
* `Pays`: whom a batch pays is what its transactions' digests name.
* `ChildIdentity`: a child ledger is the account it settles through, under its parent. Its key names its code alone, and a signature made in one child is good in no other.
* `OneLedger`: who begins on a network has the step book that the network began with, and what it signs is of the ledger that the vault holds.
* `ChildSettles`: a ledger inside a ledger, settled by its own proof, at any depth: each runs, its account above moves by its batches alone, and none pays out more than it took in.
-/
