-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapeBytes
import SolanaLift.Shown.EscapeMaker
import SolanaLift.Shown.EscapeRange
import SolanaLift.Shown.EscapeBasket
import SolanaLift.Shown.EscapeOwners
import SolanaLift.Shown.EscapeAgent
import SolanaLift.Shown.EscapeRights
import SolanaLift.Shown.EscapePartition
import SolanaLift.Shown.EscapeBelow
import SolanaLift.Shown.EscapeToken
import SolanaLift.Shown.EscapeBridged
import SolanaLift.Shown.EscapePort

/-!
# What leaves a frozen vault beside its verifier

`SolanaLift.Vault.Clean.escapeFrozen` pays an item of a frozen ledger once, on a receipt whose program and circuit the vault pinned when it was made (`escape_vk_hash`). This is that program. It says of a state
root that an account of private notes has the item, and the vault compares the root and its own address with the receipt's words.

An account of the ledger is one item, or it holds for others and is a pot of them, and its record says which (`PanZk.Zkvm.FrozenVaultItems`). Of an account of private notes
(`PanZk.Zkvm.ShieldedFlowFrozenExit`):

* **A note** that no settled leg spent, under its nullifier (`PanZk.Pool.FrozenEscape.noteCircuit`). Its root is one that the state keeps, and its nullifier lies in a live gap of the global dynamic-depth tree (`PanZk.Pool.GlobalNullifiers`).
* **The money of an escrow that waits**: a batch cleared an order of the flow curve and its owner has not settled it. The escrow and what it cleared at are a leaf of the tree of those that wait
  (`shielded_note::pending_growing`), and its owner's key opens the leg (`PanZk.Pool.FrozenEscape.legCircuit`). Its id is Keccak-256 of `SSQEPNDM` and the escrow. The other leg is the account's own token, which no vault
  holds: there is no receipt for it.

Any other account is one item, all of it, and the account of notes is none of these (`account_`):

* **A Solana account without data** leaves for where its key says, and its key signs the transaction: the address of a program may do that too, by a call.
* A live classic SPL account created in the ledger pays all its lamports to its signing owner. The token balance stays in the ledger.
* **An account of a key** leaves by what the ledger asks of a leg of it (`SolanaLift.Vault.Out`): the last of its one-time keys, the Ed25519 key, the owner of its program. **What waits at the address of such an account that nobody
  made** leaves as the account would have, under the same id.
* **A native three-device port** pays what is left of it to the payee in its bound key, on the last Step signature of each device over the frozen record (`PortOut.take`). One or two
  devices go on within their limits by the steps of its program (`ProgramOut`), and both ways are on one count.
* **A treasury, and an account under a book's key,** leave by steps (`step`). Each is an update of the circuit that the owner signs, or a finished last proof under the account's own key, and goes on from the one before. The vault has one id for
  the account and keeps no count, so the run is the count, and the holder says which step is the last: without that whoever copies the first step could use the id up for a part.
* **The account of a Solana program that came down** goes to its own address, whoever asks. Its id is the digest that the ledger has of it, which is the one that `crossing.so` asks for (`SolanaLift.Vault.CleanCrossing.escape`).

**An account of a ledger below** leaves too (`below`), by what its kind asks above, for the ledger that it is in. Its lamports are of one account of the vault's ledger, whose key is shown to be of a ledger inside it, so that account is no
item itself. The vault does not count what it pays out of one account. This program is the one that writes its receipts, so it counts them (`counted`): what there are receipts for of a holding account is never more than it has.

**An order book maker** leaves by slot, on the signature of the current key of the maker account in the ring.

**Bearer rights** (Rights.handler) leave by a signature for the whole cell or by the proof of a note. The program counts the holder’s and the issuer’s units beside the issuer’s lamports.

**A note in a partition market** leaves under its market-scoped nullifier. The public asset of the note circuit is the leg, and the key and outcome determine the lamports. Certification checks the vault pin and counts this share.

What else has a record is refused: a program's account that was made in the ledger, whose address says nothing of whose it is; a mint or a token account with extensions; and an account under any other key, which holds for others.

The proof of what is private is a slab proof that the verifier's program checks, as it does every spend. What is public is opened here: the state root to the account's record, its key, the notes' state, and then
the blocks or the path. That is more hashing than one transaction has units for, so it is a run, an account of its own, which `certify` makes into the receipt.

**What a vault pins** is the program and one name (`pins`): the ledger's instance, by which nullifiers are scoped, the verifier's program, the digests that it seals the circuits under (a note has one for each depth of its tree, 12 and 20: `PanZk.Zkvm.FrozenNoteDepths`), and the least tier. Whoever opens a run
shows them, and a receipt that has other ones has another name.
-/

namespace SolanaLift.Shown.EscapeItem
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Shown.Notes SolanaLift.Shown.Notes.Leaving
open SolanaLift.Vault.Crossing (xAt xLeft xFrom xBytes xLen xKey xVault xAmount brought zState zInbox)

set_option autoImplicit false

/-! ## The program -/

def handlers : List (Nat × Stm) := [(opClose, shut), (opOpen, open_), (opItems, items), (opCertify, certify), (opAccount, account_), (opStep, step), (opBelow, below),
  (opBytes, buffer), (opToken, tokenAccount),
  (opMaker, maker),
  (RangeOut.op, RangeOut.take),
  (BasketOut.op, BasketOut.take),
  (Owners.opHouse, Owners.house), (Owners.opBounty, Owners.bounty), (Owners.opChannel, Owners.channel),
  (AgentOut.op, AgentOut.take),
  (opBelowSteps, belowSteps), (opBelowHome, home), (opBelowStep, belowStep), (opBelowCertify, belowCertify),
  (opAccountToken, accountToken), (opBelowToken, belowToken), (opOpenTokenNote, openTokenNote),
  (opPartition, partition),
  (Rights.op, Rights.handler),
  (Consent.opOpen, consent), (Consent.opItems, Consent.items), (Consent.opClose, Consent.shut),
  (ProgramOut.opInit, ProgramOut.init_),
  (ProgramOut.opLeg, ProgramOut.leg_),
  (ProgramOut.opLock, ProgramOut.lock_),
  (ProgramOut.opReceipt, ProgramOut.receipt_),
  (PortOut.op, PortOut.take)]

/-- Those that are not the vault's: the entry and these. They call functions of the vault's by the numbers these have there. -/
def dispatch : Stm := .all <| [accounts, must 7 (ne ixl 0), put tagAt (w1 ixd)] ++
  (handlers.zipIdx.map fun ((op, _), i) => .unless (ne (at_ tagAt) (lit op)) (.call (fHandlers + i))) ++
  [need 8 (handlers.map fun (op, _) => eq (at_ tagAt) (lit op))]

/-- The calls that a statement makes. -/
def calls : Stm → List Nat
  | .call n => [n]
  | .seq a b | .ite _ a b => calls a ++ calls b
  | .unless _ s | .loop s _ => calls s
  | _ => []

/-- The vault's functions, but for those of `Out`, which have the numbers here that they have in the program they were written for. In this vault's table others are there, of an account of claims, and nothing of a note's calls them (`image`). -/
def shared : List Stm := statements.take Out.fSigned ++ Out.parts ++ (statements.take fHandlers).drop (Out.fTakes + 1)
/-- What they call, directly or through others. -/
def called : Nat → List Nat → List Nat
  | 0, l => l
  | n + 1, l => called n (l ++ l.flatMap fun i => calls (shared.getD i .skip)).eraseDups
def kept : List Nat := called 8 (handlers.flatMap fun (_, s) => calls s)

/-- The functions of the vault that these need are where the vault has them, and there is nothing in the place of the others. -/
def functions : List Stm := dispatch :: ((shared.zipIdx.drop 1).map fun (s, i) => if kept.contains i then s else .skip) ++ handlers.map (·.2)

def image : Except String Assembled :=
  if !(handlers.map (·.1)).Nodup then .error "two instructions with one opcode" else
  if shared.length != fHandlers then .error "the handlers are not where the entry calls them" else
  if (called 8 ([shut, open_, items, certify].flatMap calls)).any (fun i => Out.fSigned ≤ i && i ≤ Out.fTakes) then .error "a note's run calls a function that is another's here" else
  if !(functions.all fun s => (calls s).all fun i => i < functions.length && (i ≥ fHandlers || kept.contains i)) then .error "a call of a function that is not there" else
  buildOf functions

theorem loaded {out : Assembled} (h : image = .ok out) : Loaded out.prog functions := by
  unfold image at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  exact buildOf_loaded h

/-- **What the program in the file accepts**: whatever it is given, when it ends with success the entry has a meaning, which is the memory it ends with. -/
theorem accepted_means {out : Assembled} (b : image = .ok out) {h : SyscallHandler} {S : Runtime} (hS : Answers h S) {vm v : VmState} (V : Entry vm) {k : Nat}
    (e : Accepts out.prog h k vm v) : dispatch.eval S functions k 0 vm.mem = .ok v.mem :=
  accepted (loaded b) hS rfl V e

#assert_std_axioms loaded accepted_means

end SolanaLift.Shown.EscapeItem
