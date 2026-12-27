-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredFold
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Program

/-!
# One settlement entry for two registered receipt shapes

The program holds two descriptor names. Region 9 calls the shared verifier
on the single child at arena cell zero. It binds the child's entry to its
name, requires the normal fuel, arguments and success, and returns the
child's exact 4/20 state ABI. A closing must first go through custody span
to bind the vault, crossings, committee or force window. A raw closing's
statement cannot be used here.

The pins are deployment inputs, computed from descriptors emitted for
the intended books and rooms. Never take them from a submitted proof.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.Relay

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Fold (wordM fourM nameWords preAt settledAt instAt outsAt)

set_option autoImplicit false

structure Pins where
  room : Dg
  span : Dg

def outputs (p zero : W .u64) (i : Nat) : Nat → SemM (W .u64)
  | 0 => pure zero
  | n + 1 => do
    let w ← wordM p (nameWords + outsAt + i)
    let tail ← outputs p zero (i + 1) n
    let cell ← consAllocW w tail
    pure cell.fromConsPtr

def checkHeader (pins : Pins) (p zero : W .u64) : SemM Unit := do
  let entry ← wordM p nameWords
  let direct ← eqW entry zero
  let nine ← constW 9#64
  let tag ← muxW direct zero nine
  requireEqW entry tag
  let room ← Fold.keysM (some pins.room)
  let span ← Fold.keysM (some pins.span)
  let expected ← muxD direct room span
  let actual ← fourM (fun i => wordM p (0 + i)) 0
  sameD actual expected
  let fuel ← constW 0x100000000#64
  requireEqW (← wordM p (nameWords + 1)) zero
  requireEqW (← wordM p (nameWords + 2)) zero
  requireEqW (← wordM p (nameWords + 3)) fuel
  requireEqW (← wordM p (nameWords + 10)) zero

def entry (pins : Pins) : SemM (W .u64) := do
  let zero ← constW 0#64
  let p ← Fold.childM zero
  checkHeader pins p zero
  let pre ← fourM (fun i => wordM p (nameWords + i)) preAt
  sameD pre (dwAt 2)
  let vault ← fourM (fun i => wordM p (nameWords + i)) instAt
  sameD vault (dwAt 6)
  let post ← fourM (fun i => wordM p (nameWords + i)) settledAt
  let root ← allocD post
  let tail ← outputs p zero 0 20
  let ret ← consAllocW root.fromHashPtr tail
  pure ret.fromConsPtr

def source (pins : Pins) := SemM.regionC 9 "ssq_relay" 1 8 (entry pins)

def book (pins : Pins) : SemBook where
  name := "solana_squared_relay"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := TransparentMachine.machineBook.srcs ++ [source pins]

def emit (dir : String) (args : List String) : IO Unit := do
  let some [a,b,c,d,e,f,g,h] := args.mapM String.toNat?
    | throw (IO.userError "expected the four decimal words of each descriptor name, room then span")
  unless [a,b,c,d,e,f,g,h].all (· < 2 ^ 64) do throw (IO.userError "descriptor name overflow")
  let pins : Pins := ⟨⟨w64 a, w64 b, w64 c, w64 d⟩, ⟨w64 e, w64 f, w64 g, w64 h⟩⟩
  if pins.room = pins.span then throw (IO.userError "the two descriptors must be distinct")
  Fold.writeBook dir "solana_squared_relay" (book pins) custodyAbi

#assert_std_axioms outputs checkHeader entry book emit

end PanZk.Zkvm.SolanaSquared.Book.Relay
