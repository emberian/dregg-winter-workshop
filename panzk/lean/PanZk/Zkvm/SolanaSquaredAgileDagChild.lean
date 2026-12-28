-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileDagWalk
import PanZk.Zkvm.AgileWrapTrace
import PanZk.Zkvm.SolanaSquaredAgilePorts
import PanZk.ZkLean.ShardedReceiver

/-!
# The transparent child statement read by the Agile shard checker

The theorem book uses a 15-word statement. Its header is pinned to the bytes
of the ordinary kernel book, region zero at header cell two, theorem mode
and the fuel used by ZoleanWitness::execute_on. A descriptor match alone
gives no successful proof. The proof comes from the region zero subrun.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile.Dag

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.BoundStateTrace (Source pinned)
open PanZk.Zkvm.SolanaSquared.RvCfgWrap (childStatement)
open PanZk.Zkvm.SolanaSquared.Contract (comp asked)
open PanZk.Zkvm.TransparentMachine (Child Seg lower describes nameOf readBy IsProof IsMachine)
open PanZk.Zkvm.TransparentRun (Streams heapStream)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.ZkLean.SemVmBook (Sponge64 Block64 zkLeanSemBook)
open PanZk.ZkLean.SemVmBookSound (bookSem_mono_sponge)
open Dsig.BinField (bin192)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def identityWords : List Word :=
  let bs := SemVmBookDigest.bookDigest zkLeanSemBook
  ((List.range 6).map fun i => leWord ((bs.drop (8*i)).take 8)) ++ [0x1f#64, 12#64]

def fixed : List (Nat × Word) :=
  [(0,0#64), (1,2#64), (2,0#64), (3,1073741824#64), (10,0#64)]

def headerPins (header : Nat) : List (Nat × Word) :=
  (identityWords.zipIdx.map fun (w,i) => (header - 8 + i, w)) ++
    fixed.map fun (i,w) => (header + i, w)

structure Registration where
  D : List Word
  src : Source
  segs : List (Seg bin192)
  lowered : src.programs.mapM (lower 2) = some segs
  desc : describes D (src.child segs) = true
  len : src.shape.words = 15
  room : 8 ≤ src.shape.places.header
  covers : src.shape.places.wiring.map Prod.fst = varying 15
  constants : (headerPins src.shape.places.header).all (pinned segs) = true

def register (D : List Word) (s : Source) : Option Registration :=
  match h : s.programs.mapM (lower 2) with
  | none => none
  | some segs =>
    if hd : describes D (s.child segs) = true then
      if n : s.shape.words = 15 then
        if r : 8 ≤ s.shape.places.header then
          if c : s.shape.places.wiring.map Prod.fst = varying 15 then
            if k : (headerPins s.shape.places.header).all (pinned segs) = true then
              some ⟨D, s, segs, h, hd, n, r, c, k⟩
            else none
          else none
        else none
      else none
    else none

def Registration.child (d : Registration) := d.src.child d.segs
def Registration.name (d : Registration) := dgAt (nameOf 12 d.D) 0

theorem register_sound {D : List Word} {s : Source} {d : Registration}
    (ok : register D s = some d) :
    d.D = D ∧ d.src = s ∧ d.name = dgAt (nameOf 12 D) 0 ∧
    describes D d.child = true ∧ s.programs.mapM (lower 2) = some d.segs := by
  unfold register at ok
  iterate 6 (split at ok <;> try contradiction)
  cases ok
  exact ⟨rfl, rfl, rfl, by assumption, by assumption⟩

variable {S : Streams} {mem : Heap} {sp : SpongeRel} {base : Word} {shape settled : Dg}

theorem Registration.select (d : Registration) (i : Nat) (hi : i < 15) :
    d.child.stated[i]? = some (d.src.shape.places.header + i) := by
  change ((List.range d.src.shape.words).map (d.src.shape.places.header + ·))[i]? = _
  simp [d.len, hi]

theorem Registration.constants_read (d : Registration) (proof : IsProof d.child S) :
    ∀ p ∈ headerPins d.src.shape.places.header, S 0 p.1 = p.2 := by
  intro p hp
  obtain ⟨seg, hm, hw⟩ := List.any_eq_true.mp (List.all_eq_true.mp d.constants p hp)
  obtain ⟨_, hs⟩ := proof.segs seg hm
  exact hs.2.2 _ (List.contains_iff_mem.mp hw)

def statement (mem : Heap) (base : Word) (i : Nat) :=
  heapStream mem (outPtr mem base) (nameWords + i)

def NameCollision (mem : Heap) (base : Word) (d : Registration) : Prop :=
  readBy mem base.toNat ≠ d.D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 d.D

structure Linked (mem : Heap) (base : Word) (d : Registration) (settled : Dg) (S : Streams) : Prop where
  proof : IsProof d.child S
  identity : ∀ p ∈ headerPins d.src.shape.places.header, S 0 p.1 = p.2
  header : ∀ p ∈ fixed, statement mem base p.1 = p.2
  selected : ∀ i < 15, childStatement d.child S i = statement mem base i
  wired : ∀ p ∈ d.src.shape.places.wiring, S 0 p.2 = statement mem base p.1
  result : dgS (childStatement d.child S) settledAt = settled

theorem installed : IsMachine agileBook := by
  have key := TransparentMachine.has_of agileBook _ (by rw [agileBook_region_count]; decide) agileBook_ids
  exact ⟨key 0 _ rfl, key 1 _ rfl, key 2 _ rfl,
   key 3 _ rfl, key 4 _ rfl, key 5 _ rfl,
   key 6 _ rfl, key 7 _ rfl, key 8 _ rfl⟩

/-- Use the actual mixed relation of an Agile trace. The 50-word
permutations and all compression records are checked by the same trace. -/
theorem ChildRun.registered (h : ChildRun mem sp base shape settled)
    (real : ∀ io, sp io → realSponge 12 0x1f io) (d : Registration) (pin : shape = d.name) :
    NameCollision mem base d ∨ ∃ S, Linked mem base d settled S := by
  obtain ⟨f, f', call⟩ := h.call
  rcases called_proof installed h.even h.low
    ⟨f, f', bookSem_mono_sponge real call⟩ (D := d.D) (h.name.trans pin) d.child d.desc with
    bad | ⟨S, proof, reads⟩
  · exact .inl bad
  have word (i : Nat) (hi : i < 15) :
      statement mem base i = S 0 (d.src.shape.places.header + i) := reads i _ (d.select i hi)
  have selected (i : Nat) (hi : i < 15) : childStatement d.child S i = statement mem base i := by
    rw [word i hi, childStatement, List.getD_eq_getElem?_getD, d.select i hi]; rfl
  refine .inr ⟨S, proof, d.constants_read proof, ?_, selected, ?_, ?_⟩
  · intro p hp
    have lt : p.1 < 15 := by
      simp only [fixed, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [word p.1 lt]
    exact d.constants_read proof (d.src.shape.places.header + p.1, p.2)
      (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  · rintro ⟨i, w⟩ hw
    have hi : i ∈ d.src.shape.places.wiring.map Prod.fst := List.mem_map.mpr ⟨_, hw, rfl⟩
    rw [d.covers] at hi
    have lt := List.mem_range.mp (List.mem_filter.mp hi).1
    exact (proof.wiring (d.src.shape.places.header + i) w
      (List.mem_map.mpr ⟨(i,w), hw, rfl⟩)).symm.trans (word i lt).symm
  · have eq : dgS (childStatement d.child S) settledAt = dgS (statement mem base) settledAt :=
      Dg.ext (selected _ (by decide)) (selected _ (by decide)) (selected _ (by decide)) (selected _ (by decide))
    exact eq.trans h.result

open PanZk.ZkLean.SemVmBook (Digest48)
open PanZk.ZkLean.SemVmBookSound (goalHashHi zeroAcc BusAcc)

variable {H : Sponge64} {Q : Block64 → Prop} {gp exports prior arr num next : Word} {acc : BusAcc}

theorem Ports.checked (p : Ports mem sp gp exports prior arr num acc next)
    (hs : IsComp (comp H) (asked Q) sp) :
    PortsChecked H Q mem gp exports prior arr num (Contract.dg acc.1) acc.2.1 acc.2.2 next := by
  rcases p with ⟨rfl, rfl, rfl⟩ | ⟨_, z, md, st, out, f, f', hz, hm, hst, call, rfl, rfl⟩
  · exact portsChecked_zero H Q mem gp exports _ arr
  · exact busPort_run hs hz hm hst call

def envDigest (c : Config) : Digest48 := ⟨words c.er, c.info.a, c.info.b⟩
def goalDigest (H : Sponge64) (goal : Dg) : Digest48 :=
  let hi := goalHashHi H (words goal)
  ⟨words goal, hi.1, hi.2⟩

def expected (H : Sponge64) (mem : Heap) (c : Config) (arr i : Word) : Dg :=
  let h := recAt mem (shardPtr arr i)
  Contract.dg (PanZk.ZkLean.HolographicEnv.Shards.root H (envDigest c) c.info.c.toNat
    (agilePorts H mem h.b h.c) (goalDigest H (goalAt mem arr i)))

/-- Both independent replay requirements are explicit. The local traversal
checks rolling table matches. No closed derivation of the goal is inferred. -/
def Evidence (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (c : Config)
    (arr i prior next : Word) (d : Registration) : Prop :=
  let p := shardPtr arr i
  let h := recAt mem p
  let ps := agilePorts H mem h.b h.c
  let a := PanZk.ZkLean.HolographicEnv.Ports.fold H ps 0 zeroAcc
  PortsChecked H Q mem (p + 2#64) c.info.d prior h.b h.c (Contract.dg a.1) a.2.1 a.2.2 next ∧
  (∀ x ∈ PanZk.ZkLean.HolographicEnv.Ports.blocks H ps 0 zeroAcc, Q x) ∧
  (∀ x ∈ blocks H c.er c.info (goalAt mem arr i) a, Q x) ∧
  (NameCollision mem h.a d ∨ ∃ S, Linked mem h.a d (expected H mem c arr i) S)

theorem Shard.evidence {c : Config} {i : Word} (s : Shard H Q mem sp c arr i prior next acc)
    (hs : IsComp (comp H) (asked Q) sp) (real : ∀ io, sp io → realSponge 12 0x1f io)
    (d : Registration) (pin : c.shape = d.name) :
    Evidence H Q mem c arr i prior next d := by
  obtain ⟨ports, child, qr⟩ := s
  have matchPorts := ports.checked hs
  let h := recAt mem (shardPtr arr i)
  have fold : acc = PanZk.ZkLean.HolographicEnv.Ports.fold H (agilePorts H mem h.b h.c) 0 zeroAcc :=
    PortsChecked.fold matchPorts
  have qry := PortsChecked.blocks matchPorts
  subst acc
  refine ⟨matchPorts, qry, qr, ?_⟩
  have eq : expected H mem c arr i = root H c.er c.info (goalAt mem arr i)
      (PanZk.ZkLean.HolographicEnv.Ports.fold H (agilePorts H mem h.b h.c) 0 zeroAcc) := by
    simp only [expected, PanZk.ZkLean.HolographicEnv.Shards.root, BitVec.ofNat_toNat, BitVec.setWidth_eq, h]; rfl
  rw [eq]
  exact child.registered real d pin

/-- The header, the final goal and all selected child statements come from
one invocation. The walk retains the export count between adjacent shards. -/
theorem Invocation.registered {head e4 e5 depth : Word} {er goal : Dg}
    (inv : Invocation mem sp head er shape goal e4 e5 depth)
    (hs : IsComp (comp H) (asked Q) sp) (real : ∀ io, sp io → realSponge 12 0x1f io)
    (d : Registration) (pin : shape = d.name) :
    let c := pins mem head er shape goal e4 e5 depth
    let a := (recAt mem head).a
    let n := sizeOfHead mem head
    0 < n ∧ Walk H Q mem sp c a n 0 0#64 ∧ goalAt mem a (w64 (n - 1)) = goal ∧
      ∀ j < n, ∃ e e', Evidence H Q mem c a (w64 j) e e' d := by
  have ⟨pos, walk⟩ := inv.walk hs
  refine ⟨pos, walk, walk.terminal, fun j hj => ?_⟩
  obtain ⟨e, e', acc, s⟩ := walk.atIndex (Nat.zero_le j) hj
  exact ⟨e, e', s.evidence hs real d pin⟩

#assert_std_axioms register_sound Registration.select Registration.constants_read installed ChildRun.registered
  Ports.checked Shard.evidence Invocation.registered

end PanZk.Zkvm.SolanaSquared.Agile.Dag
