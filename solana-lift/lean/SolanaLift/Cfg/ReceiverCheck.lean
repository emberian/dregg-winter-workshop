-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.ReceiverSound
import SolanaLift.Cfg.MemoryCheck
import SolanaLift.Cfg.PortCheck

/-!
# Constructing the auxiliary table

This producer needs only the invocation and decoded W1 groups. It supplies
clean cuts, by checking each active row at its actual dynamic instruction
count. An optimized producer can instead prove the same local obligations
at dirty cuts. The ordering proof is independent of the producer.
-/
namespace SolanaLift.Cfg.Receiver
open Svm
set_option autoImplicit false

def imageCheck (w : Codec.Witness) (n : Nat) (m : Memory) : Bool :=
  m.input.size == w.accounts.size && (List.finRange w.accounts.size).all fun i =>
    let a := w.accounts[i]
    match m.input[i.val]? with
    | none => false
    | some r =>
      a.va.toNat == inputRegionStart.toNat + r.vaddrOffset && r.writable == a.writable &&
      r.data.size == a.before.size && (List.range a.before.size).all fun b =>
        r.data.get! b == ramByte (cellsAt w n) (a.va.toNat+b)

theorem imageCheck_sound {w : Codec.Witness} {n : Nat} {m : Memory}
    (h : imageCheck w n m = true) : ImageAt w n m := by
  simp only [imageCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1,fun i hi => ?_⟩
  have ok := h.2 ⟨i,hi⟩ (by simp)
  dsimp only at ok
  split at ok
  · contradiction
  rename_i r eq
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at ok
  exact ⟨r,eq,ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

/-- The image check at either endpoint validates the corresponding
published bytes, including those that were never addressed. -/
theorem imageCheck_endpoint {w : Codec.Witness} {post : Bool} {m : Memory}
    (ram : checkMemory w.accounts w.memory.toList = true)
    (bound : imageCheck w (if post then w.memory.size else 0) m = true) :
    Image w post m :=
  image_of_ram (checkMemory_sound ram) post (imageCheck_sound bound)

instance (p : Program) (m : Memory) (r : Port) : Decidable (permitted p m r) := by
  unfold permitted
  dsimp only
  infer_instance

instance (v : VmState) (q : Port) : Decidable (matchesPort v q) := by
  unfold matchesPort
  infer_instance

def checkOne (j : Job) (w : Codec.Witness) (a : Visit) (v : VmState) (x : InvokeCtx) :
    Option (VmState × InvokeCtx) :=
  if matchesPort v a.src ∧
      (∀ r ∈ a.enabled a.region.access, permitted j.program v.mem r) ∧
      imageCheck w (ramPos a.src) v.mem = true then
    (validate j w a (Cut.clean v x)).bind fun (stop,b,y) =>
      if stop = a.halt ∧ b.cu = (field a.out 7).toNat ∧
          (stop = true → b.getReg 0 = a.wire a.region.exitWire ∧ b.frames.length = (field a.out 6).toNat) ∧
          imageCheck w (ramPos a.out) b.mem = true then some (b,y) else none
  else none

theorem checkOne_sound {j : Job} {w : Codec.Witness} {a : Visit}
    {v b : VmState} {x y : InvokeCtx}
    (h : checkOne j w a v x = some (b,y)) : RowCheck j w a (Cut.clean v x) (Cut.clean b y) := by
  unfold checkOne at h
  split at h
  · rename_i start
    obtain ⟨⟨stop,u,z⟩,ok,rest⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at rest
    split at rest
    · rename_i end_
      cases rest
      obtain ⟨stopEq,bill,code,last⟩ := end_
      subst stop
      exact ⟨Cut.clean_valid _ _,start.1,start.2.1,imageCheck_sound start.2.2,ok,
        Cut.clean_valid _ _,imageCheck_sound last,bill,code⟩
    · contradiction
  · contradiction

/-- Build from low to high stamp without requiring a decidable equality
on host functions. Each step uses the exact context computed by the
previous one. The default value is never consulted by an enabled row. -/
def materialize (j : Job) (w : Codec.Witness) :
    List Visit → Nat → VmState → InvokeCtx → Option Table
  | [], _, v, x => some (fun _ => Cut.clean v x)
  | a :: xs, n, v, x =>
    if stamp a.src = n ∧ stamp a.out = n+1 then
      (checkOne j w a v x).bind fun by_ =>
        (materialize j w xs (n+1) by_.1 by_.2).map fun tail =>
          fun i => if i = n then Cut.clean v x else tail i
    else none

theorem materialize_sound {j : Job} {w : Codec.Witness} {xs : List Visit}
    {n : Nat} {v : VmState} {x : InvokeCtx} {t : Table}
    (h : materialize j w xs n v x = some t) :
    t n = Cut.clean v x ∧ ∀ a ∈ xs, n ≤ stamp a.src ∧ n < stamp a.out ∧ Local j w t a := by
  induction xs generalizing n v x t with
  | nil =>
    rw [materialize] at h
    cases h
    exact ⟨rfl,by simp⟩
  | cons a xs ih =>
    rw [materialize] at h
    split at h
    · rename_i stamps
      obtain ⟨⟨b,y⟩,step,more⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tail,ok,rfl⟩ := Option.map_eq_some_iff.mp more
      obtain ⟨first,rows⟩ := ih ok
      refine ⟨by simp,fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · refine ⟨by omega,by omega,?_⟩
        simp only [Local,stamps.1,stamps.2,↓reduceIte,Nat.succ_ne_self,first]
        exact checkOne_sound step
      · obtain ⟨low,high,row⟩ := rows u hu
        refine ⟨by omega,by omega,?_⟩
        simp only [Local,ite_eq_right (show stamp u.src ≠ n by omega),
          ite_eq_right (show stamp u.out ≠ n by omega)]
        exact row
    · contradiction

#assert_std_axioms imageCheck_sound imageCheck_endpoint checkOne_sound materialize_sound
end SolanaLift.Cfg.Receiver

namespace SolanaLift.Cfg.Receiver
open Svm
set_option autoImplicit false

def publicInputs (j : Job) (k : Codec.Key) (w : Codec.Witness) : Bool :=
  decide (j.env.heapSize ≤ heapMax ∧ w.heapSize.toNat = j.env.heapSize ∧
    heapCost j.env.heapSize + w.budget.toNat = j.cu ∧ w.budget.toNat < 2^63 ∧
    k.entryPc.toNat = j.program.entryPc ∧ w.initialR2 = j.start.getReg 2 ∧
    (w.ix = j.ix.data ∨ (k.entryPc = 0 ∧ w.ix = .empty)))

/-- No cuts, hint path, replay answers or fuel supplied by the prover.
ELF loading and serialization are identified with the runtime below. -/
def prepare (j : Job) (k : Codec.Key) (w : Codec.Witness) : Option Table :=
  let rows := visits k w
  if publicInputs j k w && checkGroups k w && checkMemory w.accounts w.memory.toList &&
      rows.all (fun a => checkPorts a k w) then
    materialize j w (orderRows k w) 0 j.start j.context
  else none

def receive (j : Job) (k : Codec.Key) (w : Codec.Witness) : Option Table :=
  let rows := visits k w
  if (root k w :: rows.filterMap Visit.dst).isPerm (rows.map Visit.src) then prepare j k w
  else none

theorem prepare_sound {j : Job} {k : Codec.Key} {w : Codec.Witness} {t : Table}
    (mapped : Path.Mapped j.env.features)
    (load : Elf.load (Elf.configFor j.env.features false) k.elf = .ok j.loaded)
    (valid : j.loaded.valid j.env.features false = true)
    (ser : serializeParameters (.ofFeatures j.env.features) j.txn j.ix false = .ok j.sr)
    (ok : prepare j k w = some t) : Prepared j k w t := by
  unfold prepare at ok
  dsimp only at ok
  split at ok
  · rename_i guard_
    simp only [Bool.and_eq_true,List.all_eq_true] at guard_
    obtain ⟨⟨⟨pub,groups⟩,memory⟩,ports⟩ := guard_
    unfold publicInputs at pub
    obtain ⟨heap,size,units,small,entry,arg,ix⟩ := of_decide_eq_true pub
    obtain ⟨first,opened⟩ := materialize_sound ok
    refine ⟨⟨mapped,load,valid,ser,heap,size,units,small,entry,arg,ix⟩,checkGroups_sound groups,
      checkMemory_sound memory,first,?_⟩
    intro a ha
    have mem : a ∈ orderRows k w := (List.mergeSort_perm _ _).mem_iff.mpr ha
    exact ⟨checkPorts_sound (ports a ha),(opened a mem).2.2⟩
  · contradiction

theorem receive_accepted {j : Job} {k : Codec.Key} {w : Codec.Witness} {t : Table}
    (mapped : Path.Mapped j.env.features)
    (load : Elf.load (Elf.configFor j.env.features false) k.elf = .ok j.loaded)
    (valid : j.loaded.valid j.env.features false = true)
    (ser : serializeParameters (.ofFeatures j.env.features) j.txn j.ix false = .ok j.sr)
    (ok : receive j k w = some t) : AcceptedBookProof j k w t := by
  unfold receive at ok
  dsimp only at ok
  split at ok
  · rename_i links
    exact ⟨prepare_sound mapped load valid ser ok, List.isPerm_iff.mp links⟩
  · contradiction

#assert_std_axioms prepare_sound receive_accepted
end SolanaLift.Cfg.Receiver
