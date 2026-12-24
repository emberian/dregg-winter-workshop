-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Calls
import SolanaLift.Vault.OrderFill
import SolanaLift.Vault.Settle
import SolanaLift.Vault.Stakers
import SolanaLift.Shown.Program
import SolanaLift.Vault.Tokens

/-!
# The program

The functions in the order of their numbers, the first being the entry: it walks the accounts and goes by the first byte of the data.
-/

namespace SolanaLift.Vault
open SolanaLift.Asm Kit

set_option autoImplicit false

/-- The instructions, each a function of its own after those they share. Those of an account of claims come last (`Shown.handled`). -/
def handlers : List (Nat × Stm) :=
  (Life.opOpen, Life.open_) :: (Life.opDeposit, Life.deposit) :: (Settle.opSettle, Settle.settle) :: (Life.opClaim, Life.claim) :: (Life.opHandOff, Life.handOff) ::
  (Settle.opCheckClose, Settle.checkClose) :: (Settle.opFlows, Settle.flows) :: (Settle.opCheckSettle, Settle.checkSettle) ::
  (Life.opFreeze, Life.freeze) :: (Life.opReclaim, Life.reclaim) :: (Life.opEscape, Life.escape) :: (Life.opDepositClose, Life.depositClose) :: (Life.opPost, Life.post) ::
  (Settle.opTakeCheck, Settle.take) ::
  (OrderFill.opFill, OrderFill.fill) :: (OrderFill.opExpire, OrderFill.expire) :: (SealedQueue.opSeal, SealedQueue.post) :: (SealedQueue.opResolve, SealedQueue.resolve) ::
  (Crossing.opTake, Crossing.take) :: (Crossing.opSeal, Crossing.seal_) :: (Crossing.opLand, Crossing.land) :: (Crossing.opBack, Crossing.back) ::
  (Crossing.opEscape, Crossing.escape) :: (Crossing.opReclaim, Crossing.reclaim) ::
  (Calls.opRead, Calls.read) :: (Calls.opMover, Calls.mover) :: (Tokens.opFetch, Tokens.fetch) ::
  (Stakers.opBond, Stakers.bond) :: (Stakers.opUnbond, Stakers.unbond) :: (Stakers.opRelease, Stakers.release) :: (Stakers.opSlash, Stakers.slash) :: (Stakers.opCertify, Stakers.certify) ::
  (Stakers.opShare, Stakers.share) ::
  (Shown.opProgram, Shown.program) :: Shown.handled

/-- What more than one handler calls, or is long. -/
def parts : List Stm := [Crossing.sealedIn, Crossing.landedF, Crossing.accountF, Crossing.exitRootF, Settle.spanF, countF]

/-- How many functions there are before those of the claims, which call theirs by these numbers; and before the handlers, with those of the claims and of the stakers. -/
def fShared := 12
def fHandlers := 82
example : fShared = Shown.fBase ∧ Stakers.fQuot = fShared + Shown.functions.length ∧ fHandlers = Stakers.fQuot + Stakers.functions.length := by decide

def tagAt := heap + 1176

def main : Stm := .all <| [accounts, must 7 (ne ixl 0), put tagAt (w1 ixd)] ++
  (handlers.zipIdx.map fun ((op, _), i) => .unless (ne (at_ tagAt) (lit op)) (.call (fHandlers + i))) ++
  [need 8 (handlers.map fun (op, _) => eq (at_ tagAt) (lit op))]

/-- The functions, by their numbers. -/
def statements : List Stm := [main, roundF, permuteF fRound, absorbF fPermute, createF, enqueueF] ++ parts ++ Shown.functions ++ Stakers.functions ++ handlers.map (·.2)

end SolanaLift.Vault
