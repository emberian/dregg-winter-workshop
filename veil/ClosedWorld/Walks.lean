-- SPDX-License-Identifier: AGPL-3.0-or-later
import ClosedWorld.Ends
import SolanaLift.Vault.Emitted

/-!
# Whole lives of a vault, at random

The world of `ClosedWorld.Ends`, walked and not searched: from the vault's opening some move that goes through, and another, and after each the question whether everybody could still have what is due
(`World.refused`, `ends`). A walk goes deeper than the search does, and draws the amounts.

`Stm.without n` is the vault's program with a fault planted: the check of number `n` lets everything through. A walk that cannot find such a fault says nothing when it finds none in the program itself,
so whoever runs the walks runs them on some of these too.
-/

namespace SolanaLift.Vault

/-- The statement with the refusals of number `n` taken out. -/
def Stm.without (n : Nat) : Stm → Stm
  | .refuse m => if m = n then .skip else .refuse m
  | .seq a b => .seq (a.without n) (b.without n)
  | .unless t s => .unless t (s.without n)
  | .loop s t => .loop (s.without n) t
  | .ite t a b => .ite t (a.without n) (b.without n)
  | s => s

/-- The file of the program without that check. -/
def buildWithout (n : Nat) : Except String ByteArray := do
  let fs := statements.map (Stm.without n)
  if fs == statements then throw s!"no check has the number {n}"
  return (← buildOf fs).elf

end SolanaLift.Vault

namespace ClosedWorld.Ends
open Svm hiding Account
open ClosedWorld.Vault

set_option autoImplicit false

/-- What an entry, a payment or an exit may be of: a little, as much as an empty account has to have and one less, and a lot. -/
def amounts : List Nat := [1, 2, 890879, 890880, 10 ^ 9, 10 ^ 12]

/-- The move with another amount, where it has one. -/
def Move.of (n : Nat) : Move → Move
  | .sends a b _ => .sends a b n
  | .pays a b _ => .pays a b n
  | .exits a _ => .exits a n
  | m => m

def Move.isDue : Move → Bool | .due _ => true | _ => false
def Move.isFreeze : Move → Bool | .freeze => true | _ => false

/-- How a walk ended. -/
structure Walked where
  steps : Nat
  /-- What is wrong, and what led there. -/
  broken : Option (String × List String)
  gen : StdGen

/-- What is wrong in a state, if anything is. -/
def wrongIn (w : World) : Option String := w.refused <|> ends w

/-- A walk of `n` tries. Half of the tries draw one of what is due with an account that is another, if `wrongs`. The end does not come in the first moves, and seldom after them. -/
def walk (t : Terms) (wrongs : Bool) : Nat → World → List String → Nat → StdGen → Walked
  | 0, _, _, k, g => ⟨k, none, g⟩
  | n + 1, w, path, k, g =>
    let (r, g) := randNat g 0 9
    let all := moves false w
    let live := all.filter (!·.isDue)
    let ds := dues w
    let from_ := if wrongs && r < 5 && !ds.isEmpty then
        ds.zipIdx.flatMap fun (x, i) => (List.range x.accounts.length).flatMap fun j => (List.range others.length).map (Move.wrong i j ·)
      else if r < 8 && !live.isEmpty then live ++ [.round, .round, .round] else all
    let (i, g) := randNat g 0 (from_.length - 1)
    let (a, g) := randNat g 0 (amounts.length - 1)
    let (late, g) := randNat g 0 5
    match from_[i]? with
    | none => ⟨k, none, g⟩
    | some m =>
      let m := m.of (amounts.getD a 1)
      if m.isFreeze && (late != 0 || path.length < 5) then walk t wrongs n w path k g else
      match step t w m with
      | none => walk t wrongs n w path k g
      | some v =>
        let path := tell w m :: path
        match wrongIn v with
        | some e => ⟨k + 1, some (e, path.reverse), g⟩
        | none => walk t wrongs n v path (k + 1) g

end ClosedWorld.Ends
