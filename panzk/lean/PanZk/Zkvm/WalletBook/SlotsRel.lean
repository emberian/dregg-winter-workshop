-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Commit

/-! # The two hash chains checked by the wallet's slots region -/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-- The values of the wires in `CW`. -/
structure SlotArgs where
  clear : Bool
  post : Bool
  want : Bool
  far : Word
  lane : Word
  at_ : Word
  keys : Dg
  count : Word
  sum : Word

def SlotArgs.advance (c : SlotArgs) : SlotArgs :=
  { c with far := c.far - 1#64, sum := c.sum + c.count }

def SlotArgs.put (c : SlotArgs) : Bool := decide (c.far = 0#64) && c.post

def SlotArgs.old (c : SlotArgs) (b : Dg) : Bool := decide (b.a = 1#64) && !c.clear

def SlotArgs.now (c : SlotArgs) (b : Dg) : Bool := c.put || c.old b

def SlotArgs.header (c : SlotArgs) (b : Dg) : Dg :=
  ⟨if c.now b then 1#64 else 0#64,
   if c.put then b.b + 1#64 else b.b,
   if c.put then c.lane else if c.old b then b.c else 0#64,
   if c.put then c.at_ else if c.old b then b.d else 0#64⟩

def SlotArgs.key (c : SlotArgs) (k : Dg) : Dg := if c.put then c.keys else k

/-- The recurrence of `slotsProg`, including every input to the hash port.
The post's lane is checked at the last iteration. An empty loop makes no such check. -/
inductive SlotsRel (H : Comp) (Q : Asked) : Nat → Dg → Dg → Dg → Dg → SlotArgs → Prop where
  | nil {acc new goal goal' : Dg} {c : SlotArgs}
      (ha : acc = goal) (hn : new = goal') : SlotsRel H Q 0 acc new goal goal' c
  | cons {n : Nat} {acc new goal goal' : Dg} {c : SlotArgs} (b k : Dg)
      (kind : b.a = 1#64 ∨ b.a = 0#64)
      (qa : Q acc b)
      (qk : b.a = 1#64 → Q (H acc b) k)
      (fin : c.far = 0#64 → c.want = true → b.a = 1#64 ∧ b.c = c.lane ∧ b.d = c.at_ ∧ k = c.keys)
      (put : c.put = true → b.b + 1#64 ≠ 0#64 ∧ b.b = c.count)
      (inc : c.post = true → c.sum ≤ c.sum + c.count)
      (qn : Q new (c.header b))
      (qk' : c.now b = true → Q (H new (c.header b)) (c.key k))
      (last : n = 0 → c.post = true → c.sum + c.count = c.lane)
      (tail : SlotsRel H Q n
        (if b.a = 1#64 then H (H acc b) k else H acc b)
        (if c.now b then H (H new (c.header b)) (c.key k) else H new (c.header b))
        goal goal' c.advance) :
      SlotsRel H Q (n + 1) acc new goal goal' c

end PanZk.Zkvm.WalletBook
