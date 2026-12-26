-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Book
import SolanaLift.Cfg.Pointer
import Dsig.Compiler.SlabCircuitCodec
import SolanaLift.Layout.Same

/-! Decoded SBPCFGK1 and the *active* groups of SBPCFGW1. There are no
padding lanes in W1. A proof system that pads a group must first remove its
all-zero disabled lanes. In particular the witness cannot supply a second
description of a port or a second circuit for the same region. -/
namespace SolanaLift.Cfg
open Trjitt.Sbpf Dsig.Compiler.SlabCircuit
set_option autoImplicit false

deriving instance DecidableEq for Codec.Region
deriving instance DecidableEq for Codec.Key

/-- Rebuild the structured key, retaining the actual wire indices. This
avoids reasoning backwards through the narrowing u32 encoder. -/
def emitted? (elf : ByteArray) : Option Codec.Key := do
  let .ok im := parseElf elf | none
  let .ok p := verifyProgramWithConfig im.version im.text im.entryPc
    (AgaveConfig.forElf im true) | none
  let .ok (k, _) := registration elf im p | none
  return k

def checkCfgKey (k : Codec.Key) (elf : ByteArray) : Bool :=
  decide (emitted? elf = some k) && decide (k.elf = elf) && !k.encode.isEmpty

theorem checkCfgKey_emitted {k : Codec.Key} {elf : ByteArray}
    (h : checkCfgKey k elf = true) :
    buildKey elf = .ok k.encode ∧ k.elf = elf ∧ k.encode.isEmpty = false := by
  simp only [checkCfgKey, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine ⟨?_, h.1.2, h.2⟩
  have ok := h.1.1
  unfold emitted? at ok
  unfold buildKey
  cases e : parseElf elf with
  | error _ => rw [e] at ok; cases ok
  | ok im =>
    rw [e] at ok
    cases v : verifyProgramWithConfig im.version im.text im.entryPc (AgaveConfig.forElf im true) with
    | error _ => simp [v] at ok
    | ok p =>
      cases r : registration elf im p with
      | error _ => simp [v, r] at ok
      | ok pair =>
        obtain ⟨q, gen⟩ := pair
        simp [v, r] at ok
        subst k
        simp [v, r]
        rfl

namespace Receiver

abbrev Port := List UInt64
def field (v : Port) (j : Nat) := v[j]?.getD 0
def stamp (v : Port) := (field v 1).toNat
def ramPos (v : Port) := (field v 2).toNat
def callPos (v : Port) := (field v 3).toNat
def mode (v : Port) := field v 4

def root (k : Codec.Key) (w : Codec.Witness) : Port :=
  let start := if k.regions.any (fun r => r.kind == 2 && r.pc == k.entryPc) then 0 else 1
  let fp := if k.version == 1 || k.version == 2 then 0x200040000 else 0x200001000
  [1,0,0,0,start,k.entryPc,0,w.budget,0,0x400000000,w.initialR2,0,0,0,0,0,0,0,fp]

structure Visit where
  region : Codec.Region
  words : Array UInt64

def visits (k : Codec.Key) (w : Codec.Witness) : List Visit :=
  w.groups.toList.flatMap fun g =>
    g.lanes.toList.map fun ws => ⟨k.regions.getD g.id default, ws⟩

def Groups (k : Codec.Key) (w : Codec.Witness) : Prop :=
  w.key = k.encode ∧ (w.groups.toList.map (·.id)).Nodup ∧
  ∀ g ∈ w.groups.toList, ∃ r, k.regions[g.id]? = some r ∧ r.id = g.id ∧
    ∀ ws ∈ g.lanes.toList, ws.size = g.nWires

namespace Visit
def wire (a : Visit) (j : Nat) := a.words.getD j 0
def read (a : Visit) (js : Array Nat) := js.toList.map a.wire
def src (a : Visit) := a.read a.region.entry
def out (a : Visit) := a.read a.region.next
def halt (a : Visit) := a.wire a.region.haltWire == 1
def dst (a : Visit) : Option Port := if a.halt then none else some a.out

def enabled (a : Visit) (ps : Array (Array Nat)) : List Port :=
  (ps.toList.map a.read).filter fun p => field p 0 == 1

def text (a : Visit) := (a.enabled a.region.text).map fun p => (field p 1, field p 2)
def memory (a : Visit) :=
  let r := a.region
  a.enabled (r.stack ++ r.heap ++ r.input ++ r.span)

def calls (a : Visit) (w : Codec.Witness) :=
  (w.calls.toList.drop (callPos a.src)).take (callPos a.out - callPos a.src)

def widthOK (a : Visit) (n : Nat) (js : Array Nat) : Prop :=
  js.size = n ∧ ∀ i ∈ js.toList, i < a.words.size

def tableOK (a : Visit) (n : Nat) (ps : Array (Array Nat)) : Prop :=
  ∀ js ∈ ps.toList, a.widthOK n js ∧ field (a.read js) 0 ≤ 1

/-- The circuit is parsed from this region of the rebuilt key. In
particular this includes the multiplication rows of the accrual loop. -/
def Equations (a : Visit) : Prop :=
  ∃ c, decodeSlabCircuitSlbc a.region.slbc = some c ∧ c.numWords = a.words.size ∧
    c.Sat [] (fun i => (a.wire i).toBitVec)

theorem of_encoded {a : Visit} {c : SlabCircuit}
    (bytes : a.region.slbc = encodeSlabCircuitSlbc c) (fits : c.FitsU32)
    (size : c.numWords = a.words.size) (sat : c.Sat [] (fun i => (a.wire i).toBitVec)) :
    a.Equations := ⟨c, bytes ▸ decodeSlabCircuitSlbc_encode c fits, size, sat⟩

def Positioned (a : Visit) : Prop :=
  let r := a.region
  a.widthOK 19 r.entry ∧ a.widthOK 19 r.next ∧
    r.haltWire < a.words.size ∧ r.exitWire < a.words.size ∧
    a.tableOK 3 (r.text ++ r.ro) ∧ a.tableOK 5 (r.stack ++ r.heap ++ r.input ++ r.span) ∧
    a.tableOK 10 r.call ∧ a.tableOK 4 r.access

def callRow (i : Nat) (c : Codec.Call) : Port :=
  [1,i.toUInt64,c.key] ++ c.args.toList ++ [c.result,c.cost]

def ramRow (i : Nat) (op : UInt64 × UInt64 × UInt64) : Port :=
  [1,i.toUInt64,op.1,op.2.1,op.2.2]

/-- Cursors index disjoint slices. In particular span operations are on
the very same chronological tape as the scalar loads and stores. -/
structure Ports (a : Visit) (k : Codec.Key) (w : Codec.Witness) : Prop where
  bounds : a.Positioned
  live : field a.src 0 = 1
  kind : a.region.kind ≤ 2
  start : a.region.kind ≠ 1 → field a.src 5 = a.region.pc
  tier : mode a.src = if a.region.kind = 2 then 0 else 1
  stop : a.wire a.region.haltWire ≤ 1
  forward : field a.out 0 = if a.halt then 0 else 1
  step : stamp a.out = stamp a.src + 1
  once : a.halt = false → mode a.src ≤ mode a.out ∧ mode a.out ≤ 1
  code : ∀ t ∈ a.text, k.text[t.1.toNat]? = some t.2
  ro : ∀ r ∈ a.enabled a.region.ro, ∃ j, (field r 1).toNat = k.rodataVaddr.toNat + 8*j ∧
    8*j < k.rodata.size ∧ field r 2 = readU64LE k.rodata (8*j)
  ram : ramPos a.src ≤ ramPos a.out ∧ ramPos a.out ≤ w.memory.size ∧
    a.memory.Perm (((w.memory.toList.drop (ramPos a.src)).take (ramPos a.out - ramPos a.src)).zipIdx
      (ramPos a.src) |>.map fun z => ramRow z.2 z.1)
  sys : callPos a.src ≤ callPos a.out ∧ callPos a.out ≤ w.calls.size ∧
    (a.enabled a.region.call).Perm (((a.calls w).zipIdx (callPos a.src)).map fun z => callRow z.2 z.1)
  endRow : a.halt = true → ramPos a.out = w.memory.size ∧ callPos a.out = w.calls.size ∧
    field a.out 6 = 0 ∧ a.wire a.region.exitWire = w.exitCode ∧
    (field a.out 7).toNat + w.used.toNat = w.budget.toNat

theorem successor {k : Codec.Key} {w : Codec.Witness} {a : Visit}
    (h : a.Ports k w) (q : Port) (d : a.dst = some q) :
    stamp q = stamp a.src + 1 := by
  unfold dst at d
  split at d
  · contradiction
  cases d
  exact h.step

theorem no_reentry {k : Codec.Key} {w : Codec.Witness} {a : Visit}
    (h : a.Ports k w) (q : Port) (d : a.dst = some q) (base : mode a.src = 1) :
    mode q = 1 := by
  unfold dst at d
  split at d
  · contradiction
  rename_i cont
  cases d
  obtain ⟨lo,hi⟩ := h.once (Bool.eq_false_iff.mpr cont)
  rw [base] at lo
  exact UInt64.toNat_inj.mp (Nat.le_antisymm (UInt64.le_iff_toNat_le.mp hi) (UInt64.le_iff_toNat_le.mp lo))

end Visit

/-- A lookup receiver can supply the weaker one-way relation used by the
order table. Equal steps then imply equal physical slots. -/
theorem balance {k : Codec.Key} {w : Codec.Witness}
    (checked : ∀ a ∈ visits k w, a.Ports k w)
    {slot : Visit → Nat} {order : Nat → Nat} {last : Nat}
    (distinct : ((visits k w).map slot).Nodup)
    (placed : ∀ a ∈ visits k w, order (stamp a.src) = slot a)
    (endStamp : ∀ a ∈ visits k w, a.dst = none → stamp a.src = last)
    (lookup : (root k w :: (visits k w).filterMap Visit.dst) ⊆ (visits k w).map Visit.src) :
    (root k w :: (visits k w).filterMap Visit.dst).Perm ((visits k w).map Visit.src) :=
  Links.of_lookups stamp rfl distinct placed
    (fun a ha => Visit.successor (checked a ha)) endStamp lookup

#assert_std_axioms checkCfgKey_emitted Visit.of_encoded Visit.successor Visit.no_reentry balance
end Receiver
end SolanaLift.Cfg
