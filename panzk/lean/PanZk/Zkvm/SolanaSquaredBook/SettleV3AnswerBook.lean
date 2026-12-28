-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3DirectoryProgram
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanProgram

/-!
# Custody entries with an authenticated directory walk

These books have distinct names and no deployment or relay registration.
The counter counts answer transactions. A child may absorb several parts in
one answer. Only a verified child that increments once per transaction can
give the count its meaning. The settlement walk alone proves no disposition
of a payload.
-/
namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

/-- Read the tag, balances and answer counter in the opening authenticated
by `directoryAtM`. A native deposit may change an empty port into a zero
balance. Neither endpoint holds tokens. -/
def answerEndpointM (p zero : W .u64) : SemM (W .u64 × W .u64 × W .u64) := do
  let (tag, _) ← consReadW (← addKW p 12#64).toConsPtr
  let port ← readPair (← addKW p 16#64)
  requireLtW port.a (← constW 2#64)
  requireEqW port.c zero
  requireEqW port.d zero
  let (_, count) ← consReadW (← addKW p 36#64).toConsPtr
  pure (tag, port.b, count)

/-- Deduct only the increase of the authenticated count. Each answer
requires at least one inbox record and one action. Both subtractions
are checked before the force-window comparison. -/
def answerCountM (rO rA : Nat) (cell : Word) : EntryCount := fun names nrec rtape zero pre post acts => do
  directoryM rO rA cell names nrec rtape zero pre post
  let (p, q) ← consReadW (← addKW names cell).toConsPtr
  let (tag, balance, a) ← answerEndpointM p zero
  let (tag', balance', b) ← answerEndpointM q zero
  requireEqW tag tag'
  requireEqW balance balance'
  requireLeW a b
  let n ← b -w a
  requireLeW n nrec
  requireLeW n acts
  acts -w n

/-- The natural-number form of the entries-only count, including the
no-wrap side condition for the existing record and call count. -/
theorem entries_and_answers {a b acts nrec calls : Word}
    (up : a.toNat ≤ b.toNat) (room : (b - a).toNat ≤ acts.toNat)
    (small : nrec.toNat + calls.toNat < 2 ^ 64)
    (check : acts - (b - a) = nrec + calls) :
    acts.toNat = nrec.toNat + calls.toNat + (b.toNat - a.toNat) := by
  have t := congrArg BitVec.toNat check
  rw [BitVec.toNat_sub_of_le (show b - a ≤ acts from room), BitVec.toNat_add, Nat.mod_eq_of_lt small] at t
  rw [BitVec.toNat_sub_of_le (show a ≤ b from up)] at t room
  omega

def answeredCustodyBook : SemBook :=
  let entry := SemM.regionC 0 "ssq_settle_answered" 1 8 (settleProgWith (answerCountM 42 43 19#64))
  { custodyBook with
    name := "solana_squared_custody_answered"
    srcs := entry :: (custodyBook.srcs.tail ++ [openedSrcAt 42 1, answeredSrcAt 43 directoryKey]) }

def answeredSpanBook (fixed : Dg) : SemBook :=
  let entry := SemM.regionC rSpanSettle "ssq_span_settle_answered" 1 8
    (spanSettleProgWith (answerCountM 19 20 21#64) fixed)
  let book := custodySpanBook fixed
  { book with
    name := "solana_squared_custody_span_answered"
    srcs := book.srcs.set rSpanSettle entry ++ [openedSrcAt 19 rSpanClimb, answeredSrcAt 20 directoryKey] }

/-- Emit the test book. A span additionally needs the pinned registry digest. -/
def answeredEmit (args : List String) : IO Unit := do
  let bad {α : Type} : IO α := throw (IO.userError "usage: ssq-relay-emit --answered-book DIR [KEYS0 KEYS1 KEYS2 KEYS3]")
  let dir :: words := args | bad
  IO.FS.createDirAll dir
  match words.mapM String.toNat? with
  | some [] => Fold.writeBook dir "solana_squared_custody_answered" answeredCustodyBook custodyAbi
  | some [a,b,c,d] =>
    unless [a,b,c,d].all (· < 2^64) do throw (IO.userError "registry word overflow")
    let fixed : Dg := ⟨w64 a, w64 b, w64 c, w64 d⟩
    Fold.writeBook dir "solana_squared_custody_span_answered" (answeredSpanBook fixed) custodySpanAbi
  | _ => bad

#assert_std_axioms entries_and_answers answeredCustodyBook answeredSpanBook answeredEmit

end PanZk.Zkvm.SolanaSquared.Book
