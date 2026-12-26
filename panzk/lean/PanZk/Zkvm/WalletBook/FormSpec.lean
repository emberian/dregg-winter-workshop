-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Wires

/-!
# Recovery formula region contracts

Each visit extends the digest by the blocks it read, in preorder. A list starts
at its caller's count and returns the sum in a machine word. The contracts
allow arbitrary unused words in a block. Matching the policy's digest will
identify the blocks with the policy's own encoding.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-- The cell returned by a node or a list records its result, the next
unconsumed address and the new digest. -/
def toldAt (mem : Heap) (ret v next : Word) (acc : Dg) : Prop :=
  (mem ret).1 = v ∧ (mem (mem ret).2).1 = next ∧ recAt mem (mem (mem ret).2).2 = acc

mutual
inductive FormRun (mem : Heap) (H : Comp) (Q : Asked) (el r g : Word) :
    Dg → Dg → Word → Prop where
  | guardian {acc b : Dg} (hq : Q acc b) (ha : b.a = 0#64) :
      FormRun mem H Q el r g acc (H acc b) (if b.b < g then (mem (r + b.b)).1 else 0#64)
  | after {acc b : Dg} (hq : Q acc b) (ha : b.a = 1#64) :
      FormRun mem H Q el r g acc (H acc b) (if b.b ≤ el then 1#64 else 0#64)
  | empty {acc b : Dg} (hq : Q acc b) (ha : b.a = 2#64) (hc : b.c = 0#64) :
      FormRun mem H Q el r g acc (H acc b) (if b.b ≤ 0#64 then 1#64 else 0#64)
  | thr {acc b acc' : Dg} {count : Word} (hq : Q acc b) (ha : b.a = 2#64)
      (hk : KidsRun mem H Q el r g (H acc b) acc' b.c 0#64 count) :
      FormRun mem H Q el r g acc acc' (if b.b ≤ count then 1#64 else 0#64)

inductive KidsRun (mem : Heap) (H : Comp) (Q : Asked) (el r g : Word) :
    Dg → Dg → Word → Word → Word → Prop where
  | last {acc mid : Dg} {v c : Word} (hform : FormRun mem H Q el r g acc mid v) :
      KidsRun mem H Q el r g acc mid 1#64 c (c + v)
  | more {acc mid acc' : Dg} {n v c out : Word} (hn : n ≠ 0#64)
      (hform : FormRun mem H Q el r g acc mid v)
      (tail : KidsRun mem H Q el r g mid acc' (n - 1#64) (c + v) out) :
      KidsRun mem H Q el r g acc acc' n c out
end

def formC (H : Comp) (Q : Asked) : RegionContract := fun mem _ el cs ret =>
  ∀ (acc : Dg) (r g : Word), cs = acc.words ++ [r, g] →
    ∃ v next acc', toldAt mem ret v next acc' ∧ FormRun mem H Q el r g acc acc' v

def kidsC (H : Comp) (Q : Asked) : RegionContract := fun mem _ n cs ret =>
  ∀ (acc : Dg) (el r g c : Word), cs = acc.words ++ [el, r, g, c] → n ≠ 0#64 →
    ∃ v next acc', toldAt mem ret v next acc' ∧ KidsRun mem H Q el r g acc acc' n c v

end PanZk.Zkvm.WalletBook
