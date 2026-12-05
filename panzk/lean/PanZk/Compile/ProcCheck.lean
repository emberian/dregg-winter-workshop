import PanZk.Compile.Proc

/-! # Deciding the well-formedness of procedure bodies

`Stmt.wfB` decides `Stmt.WF` (`Stmt.wfB_iff`), so an emitter can check the hypothesis of the
theorems on the body it compiles. `Stmt.slots` is one more than the largest variable slot a body
names, the smallest `nvars` a layout for it can have. -/

namespace PanZk.Compile.Proc

open PanZk.Pancake

set_option autoImplicit false

def expWFB (L : Layout) (sc : List Nat) : FExp → Bool
  | .const _ => true
  | .var i => decide (i < L.nvars) && sc.contains i
  | .load a => expWFB L sc a
  | .op _ a b | .mul a b | .cmp _ a b => expWFB L sc a && expWFB L sc b
  | .shift _ a n => decide (n < 64) && expWFB L sc a

def Stmt.wfB (L : Layout) : List Nat → Stmt → Bool
  | _, .skip | _, .brk | _, .cont | _, .tick => true
  | sc, .assign i e => decide (i < L.nvars) && sc.contains i && expWFB L sc e
  | sc, .store a v => expWFB L sc a && expWFB L sc v
  | sc, .seq a b => a.wfB L sc && b.wfB L sc
  | sc, .ite c t e => expWFB L sc c && t.wfB L sc && e.wfB L sc
  | sc, .while _ c b => expWFB L sc c && b.wfB L sc
  | sc, .dec v e b => decide (v < L.nvars) && expWFB L sc e && b.wfB L (v :: sc)
  | sc, .ret e => expWFB L sc e

theorem expWFB_iff (L : Layout) (sc : List Nat) : ∀ e : FExp, expWFB L sc e = true ↔ expWF L sc e
  | .const _ => by simp [expWFB, expWF]
  | .var i => by simp [expWFB, expWF]
  | .load a => by simp [expWFB, expWF, expWFB_iff L sc a]
  | .op _ a b | .mul a b | .cmp _ a b => by
    simp [expWFB, expWF, expWFB_iff L sc a, expWFB_iff L sc b]
  | .shift _ a n => by simp [expWFB, expWF, expWFB_iff L sc a]

theorem Stmt.wfB_iff (L : Layout) : ∀ (sc : List Nat) (p : Stmt), p.wfB L sc = true ↔ p.WF L sc
  | _, .skip | _, .brk | _, .cont | _, .tick => by simp [Stmt.wfB, Stmt.WF]
  | sc, .assign i e => by simp [Stmt.wfB, Stmt.WF, expWFB_iff, and_assoc]
  | sc, .store a v => by simp [Stmt.wfB, Stmt.WF, expWFB_iff]
  | sc, .seq a b => by simp [Stmt.wfB, Stmt.WF, Stmt.wfB_iff L sc a, Stmt.wfB_iff L sc b]
  | sc, .ite c t e => by
    simp [Stmt.wfB, Stmt.WF, expWFB_iff, Stmt.wfB_iff L sc t, Stmt.wfB_iff L sc e, and_assoc]
  | sc, .while _ c b => by simp [Stmt.wfB, Stmt.WF, expWFB_iff, Stmt.wfB_iff L sc b]
  | sc, .dec v e b => by
    simp [Stmt.wfB, Stmt.WF, expWFB_iff, Stmt.wfB_iff L (v :: sc) b, and_assoc]
  | sc, .ret e => by simp [Stmt.wfB, Stmt.WF, expWFB_iff]

def expSlots : FExp → Nat
  | .const _ => 0
  | .var i => i + 1
  | .load a | .shift _ a _ => expSlots a
  | .op _ a b | .mul a b | .cmp _ a b => max (expSlots a) (expSlots b)

def Stmt.slots : Stmt → Nat
  | .skip | .brk | .cont | .tick => 0
  | .assign i e => max (i + 1) (expSlots e)
  | .store a v => max (expSlots a) (expSlots v)
  | .seq a b => max a.slots b.slots
  | .ite c t e => max (expSlots c) (max t.slots e.slots)
  | .while _ c b => max (expSlots c) b.slots
  | .dec v e b => max (v + 1) (max (expSlots e) b.slots)
  | .ret e => expSlots e

end PanZk.Compile.Proc
