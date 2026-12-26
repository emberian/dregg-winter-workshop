-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Sweep

/-!
# Branches that are run once

What a branch or a loop writes of the heap can be read off it, through the functions that it calls. What it writes of accounts is said beside it. So each can be run once and forgotten with what it writes (`Join`).
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

/-- Bytes of the heap at a fixed place. -/
def heapSpan (p : UInt64) (n : Nat) : List Span := if heap ≤ p.toNat ∧ p.toNat + n ≤ heap + 32768 then [⟨0, p.toNat - heap, some n⟩] else []

/-- Where a statement writes at fixed places of the heap, when `call` says that of the functions. What it writes elsewhere is not in this. -/
def Stm.heapOutsBy (call : Nat → List Span) : Stm → List Span
  | .st w (.lit p) o _ => heapSpan (p + .ofNat o) (size w)
  | .sys name args => ((outArgs name).getD []).flatMap fun (i, k) => match args[i]? with
    | some (.lit p) => heapSpan p k
    | _ => []
  | .seq a b => a.heapOutsBy call ++ b.heapOutsBy call
  | .unless _ s | .loop s _ => s.heapOutsBy call
  | .call f => call f
  | _ => []
/-- Through at most `n` calls one in another. -/
def Stm.heapOuts : Nat → Stm → List Span
  | 0 => Stm.heapOutsBy fun _ => []
  | n + 1 => Stm.heapOutsBy fun f => if f = fPermute then heapSpan (.ofNat lanes) 448 else ((statements[f]?).map (Stm.heapOuts n)).getD []

/-- Whether that is all it writes, when `call` says that of the functions. -/
def Stm.heapOnlyBy (call : Nat → Bool) : Stm → Bool
  | .skip | .refuse _ => true
  | .st _ (.lit _) _ _ => true
  | .sys name args => match outArgs name with
    | some l => l.all fun (i, _) => match args[i]? with
      | some (.lit _) => true
      | _ => false
    | none => false
  | .seq a b => a.heapOnlyBy call && b.heapOnlyBy call
  | .unless _ s | .loop s _ => s.heapOnlyBy call
  | .call f => call f
  | _ => false
def Stm.heapOnly : Nat → Stm → Bool
  | 0 => Stm.heapOnlyBy fun _ => false
  | n + 1 => Stm.heapOnlyBy fun f => f = fPermute || ((statements[f]?).map (Stm.heapOnly n)).getD false

/-- The branches and loops in a statement, those in others too. -/
def Stm.turns : Stm → List Stm
  | .seq a b => a.turns ++ b.turns
  | .unless t s => if (Stm.unless t s).asks.isSome then [] else .unless t s :: s.turns
  | .loop s t => .loop s t :: s.turns
  | _ => []

/-- Each is run once, and forgotten with what it writes: words of the heap, and those bytes of accounts. -/
def onceJ (accounts : List Span) (ss : List Stm) : List Join := (ss.flatMap (·.turns)).eraseDups.map fun s => { stm := s, outs := (s.heapOuts 3).eraseDups ++ accounts }
/-- Those of them that write the heap alone. -/
def heapJ (ss : List Stm) : List Join := ((ss.flatMap (·.turns)).eraseDups.filter (·.heapOnly 3)).map fun s => { stm := s, outs := (s.heapOuts 3).eraseDups }

end SolanaLift.Vault
