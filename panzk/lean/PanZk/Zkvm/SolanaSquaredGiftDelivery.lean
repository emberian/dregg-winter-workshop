-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredGiftLeg
import PanZk.Zkvm.SolanaSquaredNoteBox
import PanZk.Zkvm.SolanaSquaredClosing

/-! Opt-in gift payments. The directory still has a bound key. Between
its debit and the notes credit is a state-preserving paired leg. Its
descriptor is independent of the directory, so it can be recorded first.
Only the two new directory programs contain that descriptor's name.

The helper's count is its own. The salt uses the directory's count.
The caller must also compare the amounts across the two proofs and
check the discovery record against the leaf. -/

namespace PanZk.Zkvm.SolanaSquared.GiftDelivery

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open Book Fold
open DirectoryFrame (Wire)
open GiftLeg (Laid twoLegsM noteM shieldSaltM layM openM termsM ofValueM climbM tellM accountM)

set_option autoImplicit false

def positiveM (zero value : Wire) : SemM Unit := do
  requireLtW zero value
  requireLtW value (← constW NoteBox.limitWord)

/-- The exact transaction with no exits. -/
def txM (z salt directory helper notes : DW) : SemM DW := do
  hashD (← twoLegsM z salt directory helper) notes

/-- Ten cells. The first four hold the helper address and instance.
Then come (count, slot), (directory count, amount), owner and three salt
words with a zero pad. The terms are the directory address and the
immutable state is the notes address. -/
def readHelperM : SemM Laid := do
  let zero ← constW 0#64
  let words := (← cellsM zero 10).toArray
  return ⟨zero, fun i => words[i]?.getD zero⟩

def deliverM (x : Laid) : SemM Wire := do
  requireEqW (x.w 19) x.zero
  positiveM x.zero (x.w 11)
  let note ← noteM (x.w 11) (x.b 3) (x.w 16) (x.w 17) (x.w 18) x.zero
  let salt ← shieldSaltM note (x.w 10) x.zero
  let tx ← txM x.z salt (dwAt 6) (x.b 0) (dwAt 2)
  NoteBox.resultM (dwAt 2) x.zero tx (x.b 0) (x.b 1) (dwAt 2) (x.w 11) (x.w 8) x.slot x.zero

def helperM : SemM Wire := do
  deliverM (← readHelperM)

def single (name : String) (body : SemM Wire) : SemBook :=
  { name := "ssq_" ++ name, hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := [SemM.regionC 0 name 1 8 body] }

def helperBook : SemBook := single "gift_delivery" helperM

def literalM (d : Dg) : SemM DW := do
  return ⟨← constW d.a, ← constW d.b, ← constW d.c, ← constW d.d⟩

/-- The singleton paired key on the actual directory address, then the
ordinary unfloored home with initial state equal to the notes address.
No witness chooses the descriptor, the account number or the floor. -/
def homeM (pin : Dg) (x : Laid) : SemM DW := do
  let names ← hashD x.z (← literalM pin)
  let head ← literalM (Closing.pairedHead 0#64)
  let tail ← literalM Closing.provenTail
  let vk ← chainM head ([names, x.b 1] ++ List.replicate keyDepth tail)
  let tag ← literalM ⟨tagPlain, 0#64, 0#64, 0#64⟩
  chainM x.z [vk, x.z, x.b 24, tag]

inductive Payment where
  | graduate
  | refund

def Payment.name : Payment → String
  | .graduate => "gift_graduate_paired"
  | .refund => "gift_refund_paired"

/-- Check the original board, expiration rule and note opening. Only the
transaction check changes, and both sides check the amount bounds. -/
def payM (pin : Dg) (x : Laid) (config terms prior note : DW) : SemM Wire := do
  positiveM x.zero x.value
  requireLeW x.value x.held
  ofValueM x note
  let salt ← shieldSaltM note (x.w 8) x.zero
  let helper ← homeM pin x
  sameD (← txM x.z salt (x.b 1) helper (x.b 24)) (x.b 0)
  let root ← climbM x prior (← chainM x.z [terms, terms])
  let held ← subW x.held x.value
  let gain ← subW x.zero x.value
  tellM x (← accountM x config root held) gain

def paymentM (pin : Dg) (kind : Payment) : SemM Wire := do
  let x ← layM
  let config ← openM x
  let terms ← termsM x
  match kind with
  | .graduate =>
    let opens ← eqD (← hashD (x.b 31) (x.b 20)) (x.b 23)
    let late ← leW x.expires x.slot
    requireW (← orW opens late)
    payM pin x config terms (← chainM x.z [terms, x.b 28, x.b 29, x.b 30]) (x.b 28)
  | .refund =>
    requireLeW x.expires x.slot
    payM pin x config terms (← chainM x.z [terms]) (x.b 25)

def paymentBook (pin : Dg) (kind : Payment) : SemBook :=
  single kind.name (paymentM pin kind)

#assert_std_axioms helperBook paymentBook

end PanZk.Zkvm.SolanaSquared.GiftDelivery
