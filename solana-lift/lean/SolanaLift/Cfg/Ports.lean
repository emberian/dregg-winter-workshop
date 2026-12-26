-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Producer

/-! Read the active rows using the registered wire indices. This is the
decoded group boundary, before serialization into SBPCFGW1. -/
namespace SolanaLift.Cfg.Branch
open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

def cells (g : Codec.Group) : Array W := g.lanes[0]!.map UInt64.toBitVec

def readLane (g : Codec.Group) : Lane := fun i => (cells g).getD i 0

def wires (g : Codec.Group) (ports : Array Nat) := ports.toList.map (readLane g)

def lookups (r : Codec.Region) (g : Codec.Group) := r.text.toList.map (wires g)

def singleton (r : Codec.Region) (g : Codec.Group) : Prop :=
  g.id = r.id ∧ g.nWires = 30 ∧ g.lanes.size = 1 ∧ g.lanes[0]!.size = 30

def noEffects (r : Codec.Region) : Prop :=
  r.ro = #[] ∧ r.stack = #[] ∧ r.heap = #[] ∧ r.input = #[] ∧
  r.span = #[] ∧ r.call = #[] ∧ r.access = #[]

/-- The checker takes two groups in registration order. A send from
the terminal row is prohibited, and its exit is the public return word. -/
structure Wired (a b c : W) (x : UInt64) (budget : Nat) (g h : Codec.Group) : Prop where
  shaped : singleton (regions a b c)[0]! g ∧ singleton (regions a b c)[1]! h
  first : valid (diamond a b) (cells g) = true
  last : valid (ret c) (cells h) = true
  balance : List.Perm
    [root x budget, wires g (regions a b c)[0]!.next]
    [wires g (regions a b c)[0]!.entry, wires h (regions a b c)[1]!.entry]
  text : lookups (regions a b c)[0]! g = [[1,0,a],[1,1,b]] ∧
    lookups (regions a b c)[1]! h = [[1,2,c]]
  stop : readLane g (regions a b c)[0]!.haltWire = 0 ∧
    readLane h (regions a b c)[1]!.haltWire = 1 ∧
    (wires h (regions a b c)[1]!.next).head? = some 0

theorem ports_sound {a b c : W} {x : UInt64} {budget : Nat} {g h : Codec.Group}
    (hw : Wired a b c x budget g h) :
    Satisfied a b c x budget (readLane g) (readLane h) ∧
    noEffects (regions a b c)[0]! ∧ noEffects (regions a b c)[1]! ∧
    readLane h (regions a b c)[1]!.exitWire = readLane h 8 := by
  have ht := hw.text
  change [[readLane g 0, readLane g 5, readLane g 26],
         [readLane g 0, readLane g 0, readLane g 27]] = [[1,0,a],[1,1,b]] ∧
         [[readLane h 0, readLane h 5, readLane h 26]] = [[1,2,c]] at ht
  simp only [List.cons.injEq, and_true] at ht
  refine ⟨⟨valid_sound hw.first, valid_sound hw.last, ?_, hw.balance, ?_⟩,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl⟩ <;> exact by
       rcases ht with ⟨⟨⟨h0,h5,h26⟩,_,_,h27⟩,e0,e5,e26⟩ <;> repeat' first | assumption | constructor

namespace Example

def groups (x : UInt64) : Codec.Group × Codec.Group :=
  (⟨0,30,#[(lanes x).1.map UInt64.ofBitVec]⟩, ⟨1,30,#[(lanes x).2.map UInt64.ofBitVec]⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mapped_ports :
    Wired 0x10255 0x1000000b7 0x95 offset 3 (groups offset).1 (groups offset).2 := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩, ?_, ?_,
    List.Perm.of_eq ?_, ⟨?_,?_⟩, ⟨?_,?_,?_⟩⟩ <;> decide +kernel

end Example
#assert_std_axioms ports_sound Example.mapped_ports
end SolanaLift.Cfg.Branch
