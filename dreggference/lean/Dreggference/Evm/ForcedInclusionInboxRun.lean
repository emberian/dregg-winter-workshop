-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.ForcedInclusionInbox
import Dreggference.Evm.SendRun

/-!
# The inbox run by Jaune

`forcedInbox_refines` is of calls that finish. This is that they do: whoever sends one, each entry goes in, with the chain and the times that `chainOf` and `Made` say, and calls that are none are refused. The checks
run when the file is elaborated, and one that fails is an error.
-/

namespace Dreggference.Evm.ForcedInclusionInbox.Run
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551.Run
set_option autoImplicit false

def inboxA : Nat := 0x1b0c000000000000000000000000000000000c

def selector (n : Nat) : List UInt8 := (abi [n]).drop 28

/-- `force(kind, recipient, payload)`, as an ABI encoder has it. -/
def call (kind recipient : Nat) (payload : List UInt8) : List UInt8 :=
  selector Sel.force ++ abi [kind, recipient, 96, payload.length] ++ payload ++ List.replicate (pad32 payload.length - payload.length) 0

def run : IO Unit := do
  let check (what : String) (ok : Bool) : IO Unit := unless ok do throw (.userError what)
  let code := codeOf (inbox ⟨12, by decide⟩)
  check "the inbox compiles" (code.size ≠ 0)
  let mut w : Jaune.State := default
  w := w.setCode (adr inboxA) code
  for a in [0xa1, 0xa2, 0xa3] do w := w.addBalance (adr a) (Nat.toU256 ether)
  -- Three people, two of them in one second and the third soon after, and an exit whose payload is as long as an order's terms.
  let sent : List (Nat × Nat × Kind × Nat × List UInt8 × Nat) := [
    (0xa1, 1000, .trade, 0xb1, "a trade".toUTF8.toList, 1000),
    (0xa2, 1000, .pocketExit, 0xb2, List.replicate 390 7, 1012),
    (0xa3, 1005, .trade, 0xb3, List.replicate 32 9, 1024),
    (0xa1, 5000, .trade, 0xb1, [1], 5000)]
  let mut es : List Entry := []
  let mut gas : List Nat := []
  for (src, now, kind, recipient, payload, time) in sent do
    let s := send w now src inboxA 0 (call kind.code recipient payload)
    let e : Entry := ⟨kind, recipient, keccakNat payload, time⟩
    check s!"entry {es.length} goes in" s.ok
    es := es ++ [e]
    check s!"what the call of entry {es.length - 1} answers" (s.output == abi [es.length - 1, chainOf es, time])
    w := s.world
    gas := gas ++ [s.gas]
    let word (k : Nat) : Nat := ((w.get (adr inboxA)).storage.get (Nat.toU256 k)).toNat
    check "the length" (word 4 == es.length)
    for (f, i) in es.zipIdx do
      check s!"the row of entry {i}" ([word (8 * (i + 1)), word (8 * (i + 1) + 1), word (8 * (i + 1) + 2), word (8 * (i + 1) + 3)] ==
        [chainOf (es.take (i + 1)), f.time, f.who, f.digest])
  let head := send w 6000 0xa2 inboxA 0 (selector Sel.head)
  check "head" (head.ok && head.output == abi [4, chainOf es])
  let good := call 1 0xb1 [1, 2, 3]
  let refused : List (String × Nat × List UInt8) := [
    ("with ether", 1, good), ("of no kind", 0, call 0 0xb1 [1]), ("of another kind", 0, call 3 0xb1 [1]), ("for nobody", 0, call 1 0 [1]),
    ("for no address", 0, call 1 (2 ^ 160) [1]), ("without a payload", 0, call 1 0xb1 []), ("with less payload than it says", 0, good.take 134),
    ("with a payload that is too long", 0, selector Sel.force ++ abi [1, 0xb1, 96, 2 ^ 16] ++ List.replicate (2 ^ 16) 1),
    ("with its payload elsewhere", 0, selector Sel.force ++ abi [1, 0xb1, 128, 3] ++ [1, 2, 3]), ("of no function", 0, abi [0]), ("of nothing", 0, [])]
  for (what, value, data) in refused do
    check s!"a call {what} was taken" (!(send w 6000 0xa1 inboxA value data).ok)
  check "the same call without its faults" (send w 6000 0xa1 inboxA 0 good).ok
  IO.println s!"the inbox: {code.size} bytes; gas of each entry {gas}"

#eval run

end Dreggference.Evm.ForcedInclusionInbox.Run
