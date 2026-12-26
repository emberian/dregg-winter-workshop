-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.ReceiverPorts
import SolanaLift.Cfg.Checked
import SolanaLift.Cfg.Boundary
import SolanaLift.Cfg.ReceiverMemory
import SolanaLift.Path.Bridge
import SolanaLift.Layout.Inside

/-!
# A mapped execution from an unordered book

SBPCFGK1 is a circuit and port description. It carries no proof that a
handwritten SLBC implements the instructions it queries. We validate that
local obligation explicitly with the decoded opcodes and the installed
handler. This additional check is at the decoded witness boundary. No
cryptographic verifier, complete-program trace or fuel equation is assumed.

The auxiliary table is indexed by the logical step, never by PC. It supplies
the saved frames, RAM and invocation context omitted from the 19-word
continuation. Both sides of every edge check against the same observation.
A fast producer need only expose that point. It need not handle the suffix.
-/
namespace SolanaLift.Cfg
namespace Receiver
open Svm Dsig.Piop.MemTwist
set_option autoImplicit false

structure Job where
  invoke : Invoker
  env : ExecEnv
  txn : TxnCtx
  ix : InstrInfo
  cu : Nat
  loaded : Elf.Loaded
  sr : Serialized

namespace Job
def program (j : Job) := j.loaded.toProgram j.env.features
def ready (j : Job) : ReadyProgram := ⟨j.loaded, j.program⟩
def handler (j : Job) := syscallHandler j.env.features j.program.memCfg j.invoke
def start (j : Job) :=
  Layout.startVm j.env j.txn j.ix (j.cu - heapCost j.env.heapSize) j.ready j.sr
def context (j : Job) := Layout.startCtx j.env j.txn j.ix j.sr
def execute (j : Job) := bpfExecute j.invoke j.env j.txn j.ix j.cu j.ready false
def returned (j : Job) (z : Cut) :=
  bpfReturn (.ofFeatures j.env.features) j.sr z.ctx.txn j.ix false z.observe

/-- Bind to the runtime loader, with no restriction on the stack convention
of a trjitt simulation and no copied-buffer premise. -/
structure Ready (j : Job) (k : Codec.Key) (w : Codec.Witness) : Prop where
  mapped : Path.Mapped j.env.features
  load : Elf.load (Elf.configFor j.env.features false) k.elf = .ok j.loaded
  valid : j.loaded.valid j.env.features false = true
  serialize : serializeParameters (.ofFeatures j.env.features) j.txn j.ix false = .ok j.sr
  heap : j.env.heapSize ≤ heapMax
  size : w.heapSize.toNat = j.env.heapSize
  units : heapCost j.env.heapSize + w.budget.toNat = j.cu
  small : w.budget.toNat < 2^63
  entry : k.entryPc.toNat = j.program.entryPc
  arg : w.initialR2 = j.start.getReg 2
  instruction : w.ix = j.ix.data ∨ (k.entryPc = 0 ∧ w.ix = .empty)

theorem conclude {j : Job} {k : Codec.Key} {w : Codec.Witness} (h : j.Ready k w) {z : Cut}
    (run : Svm.run j.program j.handler j.start j.context = .exit z.observe z.ctx) :
    j.execute = j.returned z := by
  have hcu := h.units
  rw [execute, Layout.execute_eq _ _ _ _ _ _ h.serialize,
    ite_eq_right (show ¬ heapCost j.env.heapSize > j.cu by omega),
    ite_eq_right (Nat.not_lt.mpr h.heap)]
  change Layout.concluded _ _ _ _ (Svm.run j.program j.handler j.start j.context) = _
  rw [run]
  rfl

end Job

/-- A slot checked against the registered image is read at the same
index of the runtime image loaded from that ELF. In v0 internal calls can
be relative in trjitt and hashed in Svm. Never substitute the trjitt word
for the runtime's decode. -/
def relocated (p : Program) (a : Visit) : List (UInt64 × UInt64) :=
  a.text.filterMap fun t => p.text[t.1.toNat]?.map fun word => (t.1,word)

def regsAt (v : VmState) : List UInt64 :=
  [v.getReg 0,v.getReg 1,v.getReg 2,v.getReg 3,v.getReg 4,v.getReg 5,
    v.getReg 6,v.getReg 7,v.getReg 8,v.getReg 9,v.getReg 10]

def matchesPort (v : VmState) (q : Port) : Prop :=
  v.pc = (field q 5).toNat ∧ v.frames.length = (field q 6).toNat ∧
  v.cu = (field q 7).toNat ∧ regsAt v = q.drop 8

def cellsAt (w : Codec.Witness) (n : Nat) :=
  val (initial w.accounts) (twist (w.memory.toList.take n))

/-- At a cut compare *bytes*, not independently zero-padded subregions.
The domain is the fixed physical windows of W1. Logical sizes, including
a zero size on close, are decoded from the updated headers on return. -/
def ImageAt (w : Codec.Witness) (n : Nat) (m : Memory) : Prop :=
  m.input.size = w.accounts.size ∧
  ∀ i (hi : i < w.accounts.size),
    let a := w.accounts[i]
    ∃ r, m.input[i]? = some r ∧ a.va.toNat = inputRegionStart.toNat + r.vaddrOffset ∧
      r.writable = a.writable ∧ r.data.size = a.before.size ∧
      ∀ b, b < a.before.size → r.data.get! b = ramByte (cellsAt w n) (a.va.toNat+b)

def Image (w : Codec.Witness) (post : Bool) (m : Memory) : Prop :=
  m.input.size = w.accounts.size ∧
  ∀ i (hi : i < w.accounts.size),
    let a := w.accounts[i]
    ∃ r, m.input[i]? = some r ∧ a.va.toNat = inputRegionStart.toNat + r.vaddrOffset ∧
      r.writable = a.writable ∧ r.data = (if post then a.after else a.before)

theorem image_of_ram {w : Codec.Witness} {m : Memory}
    (h : MemoryOK w.accounts w.memory.toList) (post : Bool)
    (bound : ImageAt w (if post then w.memory.size else 0) m) : Image w post m := by
  refine ⟨bound.1, fun i hi => ?_⟩
  obtain ⟨r, at_i, addr, perm, size, bytes⟩ := bound.2 i hi
  have mem : w.accounts[i] ∈ w.accounts.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
  refine ⟨r, at_i, addr, perm, Cpi.ba_ext ?_ ?_⟩
  · cases post
    · exact size
    · exact size.trans (h.windows _ mem).2.2.2.1.symm
  · intro b hb
    rw [size] at hb
    rw [bytes b hb]
    have words := h.bytes _ mem b hb
    cases post
    · exact words.1
    · simp only [cellsAt, ite_true, ← Array.length_toList, List.take_length]
      exact words.2

/-- Check the whole unaligned range before cell splitting. A host call
performs its own translation on the current memory. -/
def permitted (p : Program) (m : Memory) (r : Port) : Prop :=
  let n := (field r 2).toNat
  n ∈ [1,2,4,8] ∧ field r 3 ≤ 1 ∧
    (m.translate p.memCfg (field r 1) n (field r 3 == 1)).isSome = true

def hostCost (cs : List Codec.Call) := (cs.map fun c => c.cost.toNat).sum

/-- LDDW consumes one instruction. The debit determines the dynamic
instruction count even for a skipped arm of a static superblock. -/
def count (w : Codec.Witness) (a : Visit) :=
  (field a.src 7).toNat - (field a.out 7).toNat - hostCost (a.calls w)

abbrev Table := Nat → Cut

/-- Load the emitted SLBC first. The checker refuses a malformed
descriptor, a false gate, or a mismatched width before decoding opcodes. -/
def gates (a : Visit) : Bool :=
  match Dsig.Compiler.SlabCircuit.decodeSlabCircuitSlbc a.region.slbc with
  | none => false
  | some c =>
    let wire := fun i => (a.wire i).toBitVec
    c.numWords == a.words.size && c.pubIoWords.isEmpty && c.allShoutReads.isEmpty &&
    (c.allAndRows.all fun r => decide ((r.a.eval wire &&& r.b.eval wire) ^^^ r.c.eval wire = 0)) &&
    c.mulRows.all fun r => decide ((r.lhs.eval wire).toNat * (r.rhs.eval wire).toNat =
      (r.lo.eval wire).toNat + 2^64 * (r.hi.eval wire).toNat)

theorem gates_sound {a : Visit} (h : gates a = true) : a.Equations := by
  unfold gates at h
  split at h
  · contradiction
  rename_i c dec
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨size,pub⟩,shout⟩,rows⟩,mul⟩ := h
  exact ⟨c,dec,size,by simp [pub],(fun _ hk => by cases hk),rows,mul,by simp [shout]⟩

/-- Additional local translation validation. No run of a different
region is called, and no guessed return value is passed to the handler. -/
def validate (j : Job) (w : Codec.Witness) (a : Visit) (c : Cut) :
    Option (Bool × VmState × InvokeCtx) := do
  guard (gates a)
  let s ← Cut.flush j.program c
  checkBlock j.program j.handler (relocated j.program a) (count w a) s.raw s.ctx (a.calls w)

/-- A table entry is an observation point, including the frames and
host world. On halt, only the published outputs of the terminal row are
read. Its next PC need not denote an instruction. -/
structure RowCheck (j : Job) (w : Codec.Witness) (a : Visit) (u z : Cut) : Prop where
  valid : u.Valid
  input : matchesPort u.observe a.src
  ranges : ∀ r ∈ a.enabled a.region.access, permitted j.program u.observe.mem r
  ram : ImageAt w (ramPos a.src) u.observe.mem
  checked : validate j w a u =
    some (a.halt, z.observe, z.ctx)
  flushed : z.Valid
  written : ImageAt w (ramPos a.out) z.observe.mem
  meter : z.observe.cu = (field a.out 7).toNat
  exit : a.halt = true → z.observe.getReg 0 = a.wire a.region.exitWire ∧
    z.observe.frames.length = (field a.out 6).toNat

abbrev Local (j : Job) (w : Codec.Witness) (t : Table) (a : Visit) :=
  RowCheck j w a (t (stamp a.src)) (t (stamp a.out))

/-- A typed, effect-silent handover. The concrete synchronization is
forced, so the base leg has no choice of machine or invocation context. -/
structure Crossing (p : Program) (c : Cut) : Prop where
  flush : Cut.flush p c = some c.sync
  bounded : c.k_flush ≤ 3
  meter : c.meter.settle = c.sync.meter
  quiet : c.sync.ctx = c.ctx
  exactPc : c.sync.raw.pc = c.raw.pc

theorem crossing {p : Program} {c : Cut} (m : p.vasAdjust = true) (v : c.Valid)
    (small : c.observe.cu < 2^63) : Crossing p c :=
  ⟨Cut.flush_eq p m v, c.flush_bound, (c.meter_sync small).2.1, rfl, rfl⟩

def Leg (j : Job) (w : Codec.Witness) (t : Table) (a : Visit) : Prop :=
  let s := t (stamp a.src)
  let z := t (stamp a.out)
  a.Equations ∧ Crossing j.program s ∧
    Segment j.program j.handler (relocated j.program a) s.observe s.ctx (a.calls w) a.halt z.observe z.ctx ∧
    z.observe.cu + count w a + hostCost (a.calls w) = s.observe.cu

theorem Local.leg {j : Job} {w : Codec.Witness} {t : Table} {a : Visit}
    (h : Local j w t a) (m : j.program.vasAdjust = true)
    (small : (t (stamp a.src)).observe.cu < 2^63) : Leg j w t a := by
  have cross := crossing m h.valid small
  have ok := h.checked
  unfold validate at ok
  cases g : gates a with
  | false => rw [g] at ok; cases ok
  | true =>
    rw [g,cross.flush] at ok
    exact ⟨gates_sound g, cross, checkBlock_sound ok⟩

end Receiver
end SolanaLift.Cfg

namespace SolanaLift.Cfg.Receiver
open Svm
set_option autoImplicit false

/-- All records from this cursor to halt, without skipped, duplicated or
trailing records. This also accounts for calls that update the TxnCtx. -/
def callsFrom (w : Codec.Witness) (q : Port) := w.calls.toList.drop (callPos q)

def ramFrom (w : Codec.Witness) (q : Port) := w.memory.toList.drop (ramPos q)

def ramSlice (w : Codec.Witness) (a : Visit) :=
  (ramFrom w a.src).take (ramPos a.out - ramPos a.src)

theorem ram_split {a : Visit} {k : Codec.Key} {w : Codec.Witness} (h : a.Ports k w) :
    ramSlice w a ++ ramFrom w a.out = ramFrom w a.src := by
  have le := h.ram.1
  have eq := List.take_append_drop (ramPos a.out - ramPos a.src) (ramFrom w a.src)
  rwa [ramFrom, List.drop_drop, Nat.add_sub_of_le le] at eq

theorem calls_split {a : Visit} {k : Codec.Key} {w : Codec.Witness} (h : a.Ports k w) :
    a.calls w ++ callsFrom w a.out = callsFrom w a.src := by
  have le := h.sys.1
  have eq := List.take_append_drop (callPos a.out - callPos a.src) (callsFrom w a.src)
  rwa [callsFrom, List.drop_drop, Nat.add_sub_of_le le] at eq

/-- What is observable after the unique halt, before loader writeback. -/
structure Terminal (w : Codec.Witness) (z : Cut) : Prop where
  code : z.observe.getReg 0 = w.exitCode
  depth : z.observe.frames.length = 0
  units : z.observe.cu + w.used.toNat = w.budget.toNat
  accounts : Image w true z.observe.mem

/-- The concrete instance of the partial-skew handover argument. A fast
leg ends at an observation point. Its base continuation can start with
*any* residual fuel, including zero, and inherits the very same context.
The single deterministic flush spends no instruction and makes no call.
There is no assumption about eventual success of the base continuation. -/
theorem stitchPartialSkewImpl {j : Job} {w : Codec.Witness} {t : Table} {a : Visit}
    (l : Local j w t a) (mapped : j.program.vasAdjust = true)
    (small : (t (stamp a.src)).observe.cu < 2^63) (cont : a.halt = false) :
    let u := t (stamp a.src)
    let v := t (stamp a.out)
    Crossing j.program v ∧
    (∀ fuel, Svm.runFuel j.program j.handler (fuel + count w a) u.observe u.ctx =
      Svm.runFuel j.program j.handler fuel v.sync.raw v.sync.ctx) ∧
    Svm.run j.program j.handler u.observe u.ctx = Svm.run j.program j.handler v.sync.raw v.sync.ctx := by
  have h := l.leg mapped small
  have seg := h.2.2.1
  have bill := h.2.2.2
  obtain ⟨n,_,charged,resume⟩ := seg.residual
  change _ + n + hostCost (a.calls w) = _ at charged
  have num : n = count w a := by omega
  have r := seg.run _ (Nat.le_refl _)
  simp only [cont, Bool.false_eq_true, ↓reduceIte,num] at r resume
  exact ⟨crossing mapped l.flushed (by omega),resume,r⟩

def cost (w : Codec.Witness) (xs : List Visit) := (xs.map (count w)).sum

structure Suffix (j : Job) (w : Codec.Witness) (t : Table) (q : Port) (xs : List Visit)
    (z : Cut) : Prop where
  legs : ∀ a ∈ xs, Leg j w t a
  run : Svm.run j.program j.handler (t (stamp q)).observe (t (stamp q)).ctx = .exit z.observe z.ctx
  atEnd : z = t (stamp q + xs.length)
  last : ∃ a ∈ xs, a.halt = true ∧ z = t (stamp a.out)
  memory : xs.flatMap (ramSlice w) = ramFrom w q
  calls : xs.flatMap (fun a => a.calls w) = callsFrom w q
  meter : z.observe.cu + cost w xs + hostCost (callsFrom w q) = (t (stamp q)).observe.cu

theorem stitch {j : Job} {w : Codec.Witness} {k : Codec.Key} {t : Table} {q : Port}
    {xs : List Visit} (mapped : j.program.vasAdjust = true)
    (chain : Links.Chain Visit.src Visit.dst q xs)
    (rows : ∀ a ∈ xs, a.Ports k w ∧ Local j w t a)
    (small : (t (stamp q)).observe.cu < 2^63) :
    ∃ z, Suffix j w t q xs z := by
  induction chain with
  | @last q a entry halt =>
    subst q
    obtain ⟨p,l⟩ := rows a List.mem_cons_self
    have stop : a.halt = true := by simpa [Visit.dst] using halt
    have leg := Local.leg l mapped small
    have empty : callsFrom w a.out = [] := by simp [callsFrom, (p.endRow stop).2.1]
    have calls := calls_split p
    rw [empty,List.append_nil] at calls
    refine ⟨_, fun b hb => (List.mem_singleton.mp hb).symm ▸ leg, ?_, ?_,
      ⟨a,List.mem_cons_self,stop,rfl⟩, ?_, ?_, ?_⟩
    · have eq := leg.2.2.1.run _ (Nat.le_refl _)
      rw [stop] at eq
      exact eq
    · rw [p.step, List.length_singleton]
    · have last := (p.endRow stop).1
      have eq := ram_split p
      have empty : ramFrom w a.out = [] := by rw [ramFrom, last, ← Array.length_toList, List.drop_length]
      simpa [empty] using eq
    · simpa using calls
    · simpa [cost,calls] using leg.2.2.2
  | @more q a next xs entry send _ ih =>
    subst q
    obtain ⟨p,l⟩ := rows a List.mem_cons_self
    have cont : a.halt = false := by
      cases hc : a.halt with
      | false => rfl
      | true => simp [Visit.dst,hc] at send
    have edge : a.out = next := by simpa [Visit.dst,cont] using send
    subst next
    have leg := Local.leg l mapped small
    have bill := leg.2.2.2
    obtain ⟨z,tail⟩ := ih (fun b hb => rows b (List.mem_cons_of_mem a hb)) (by omega)
    obtain ⟨last,hlast,stops,ends⟩ := tail.last
    refine ⟨z, ?_, (stitchPartialSkewImpl l mapped small cont).2.2.trans tail.run, ?_,
      ⟨last,List.mem_cons_of_mem a hlast,stops,ends⟩, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact leg
      · exact tail.legs b hb
    · rw [tail.atEnd,p.step,List.length_cons]
      congr 1
      omega
    · rw [List.flatMap_cons,tail.memory,ram_split p]
    · rw [List.flatMap_cons,tail.calls,calls_split p]
    · have rest := tail.meter
      rw [← calls_split p, show cost w (a::xs) = count w a + cost w xs by simp [cost],
        show hostCost (a.calls w ++ callsFrom w a.out) =
          hostCost (a.calls w) + hostCost (callsFrom w a.out) by simp [hostCost]]
      omega

def Correspond (j : Job) (w : Codec.Witness) : Prop :=
  ∀ c ∈ w.calls.toList, ∃ k a b u z, j.handler k a u = .exit b z ∧ CallMatches j.program k a b c

end SolanaLift.Cfg.Receiver

namespace SolanaLift.Cfg
open Receiver
set_option autoImplicit false

/-- Receiver obligations on *unordered* active lanes. The table is an
auxiliary opening, not a list of visits. Its entries have no authority to
choose registers, RAM after a step, or a syscall result. -/
structure Prepared (j : Job) (k : Codec.Key) (w : Codec.Witness) (t : Table) : Prop where
  runtime : j.Ready k w
  groups : Groups k w
  ram : MemoryOK w.accounts w.memory.toList
  first : t 0 = Cut.clean j.start j.context
  rows : ∀ a ∈ visits k w, a.Ports k w ∧ Local j w t a

/-- Link balance can be checked directly, or derived from the physical slot lookups. -/
structure AcceptedBookProof (j : Job) (k : Codec.Key) (w : Codec.Witness) (t : Table) : Prop
    extends Prepared j k w t where
  links : (root k w :: (visits k w).filterMap Visit.dst).Perm ((visits k w).map Visit.src)

theorem accept_lookups {j : Job} {k : Codec.Key} {w : Codec.Witness} {t : Table}
    (prepared : Prepared j k w t)
    {slot : Visit → Nat} {order : Nat → Nat} {last : Nat}
    (distinct : ((visits k w).map slot).Nodup)
    (placed : ∀ a ∈ visits k w, order (stamp a.src) = slot a)
    (endStamp : ∀ a ∈ visits k w, a.dst = none → stamp a.src = last)
    (lookup : (root k w :: (visits k w).filterMap Visit.dst) ⊆ (visits k w).map Visit.src) :
    AcceptedBookProof j k w t :=
  ⟨prepared,balance (fun a ha => (prepared.rows a ha).1) distinct placed endStamp lookup⟩

theorem Prepared.terminal {j : Job} {w : Codec.Witness} {k : Codec.Key} {t : Table} {a : Visit}
    (h : Prepared j k w t) (ha : a ∈ visits k w) (stop : a.halt = true) :
    Terminal w (t (stamp a.out)) := by
  obtain ⟨p,l⟩ := h.rows a ha
  obtain ⟨mem,_,depth,code,bill⟩ := p.endRow stop
  obtain ⟨r0,frames⟩ := l.exit stop
  have written := l.written
  rw [mem] at written
  exact ⟨r0.trans code,frames.trans (congrArg UInt64.toNat depth),by rw [l.meter,bill],
    image_of_ram h.ram true written⟩

def Receiver.orderRows (k : Codec.Key) (w : Codec.Witness) :=
  (visits k w).mergeSort fun a b => decide (stamp a.src ≤ stamp b.src)

/-- Uniqueness concerns the ordered active lanes and the architectural
result. A private representation of pending stack writes need not be unique. -/
structure Execution (j : Job) (k : Codec.Key) (w : Codec.Witness) (t : Table)
    (xs : List Visit) (z : Cut) : Prop where
  ordered : (visits k w).Perm xs
  chain : Links.Chain Visit.src Visit.dst (root k w) xs
  unique : ∀ ys, (visits k w).Perm ys → Links.Chain Visit.src Visit.dst (root k w) ys → ys = xs
  opened : ∀ a ∈ xs, a.Ports k w ∧ Local j w t a
  issued : ∀ a ∈ xs, Leg j w t a
  atEnd : z = t (visits k w).length
  ram : MemoryOK w.accounts w.memory.toList
  exactRAM : xs.flatMap (ramSlice w) = w.memory.toList
  before : Image w false j.start.mem
  ended : Terminal w z
  exactTape : xs.flatMap (fun a => a.calls w) = w.calls.toList
  records : Correspond j w
  used : cost w xs + hostCost w.calls.toList = w.used.toNat
  run : Svm.run j.program j.handler j.start j.context = .exit z.observe z.ctx
  result : j.execute = j.returned z

/-- Semantic adequacy is independent of which programs the emitter
currently recognizes. The runtime checks in Ready and the local instruction
checks refer to the loaded ELF even for a newly added region family. -/
theorem AcceptedBookProof.trace {j : Job} {k : Codec.Key} {w : Codec.Witness} {t : Table}
    (h : AcceptedBookProof j k w t) : ∃ xs z, Execution j k w t xs z := by
  have progress : ∀ a ∈ visits k w, ∀ b, a.dst = some b → stamp a.src < stamp b :=
    fun a ha b hb => Nat.lt_of_succ_le (Nat.le_of_eq (Visit.successor (h.rows a ha).1 b hb).symm)
  obtain ⟨xs,perm,chain,unique⟩ := Links.extract stamp h.links progress
  have first : t (stamp (root k w)) = Cut.clean j.start j.context := h.first
  have units := h.runtime.units
  have budget : j.start.cu = w.budget.toNat := by
    change j.cu - Svm.heapCost j.env.heapSize = _
    omega
  obtain ⟨z,s⟩ := stitch (j := j) (t := t) (k := k) h.runtime.mapped.vas chain
    (fun a ha => h.rows a (perm.symm.subset ha)) (by rw [first,Cut.clean_observe,budget]; exact h.runtime.small)
  obtain ⟨last,mem,stop,atLast⟩ := s.last
  have ending : Terminal w z := atLast.symm ▸ h.toPrepared.terminal (perm.symm.subset mem) stop
  have run := s.run
  rw [first,Cut.clean_observe,Cut.clean_ctx] at run
  have tape : xs.flatMap (fun a => a.calls w) = w.calls.toList := s.calls
  refine ⟨xs,z,perm,chain,unique,
    fun a ha => h.rows a (perm.symm.subset ha),s.legs,?_,h.ram,s.memory,?_,ending,tape,?_,?_,
    run,Job.conclude h.runtime run⟩
  · rw [s.atEnd, ← perm.length_eq, show stamp (root k w) = 0 from rfl, Nat.zero_add]
  · obtain ⟨a,ha,eq⟩ := List.mem_map.mp (h.links.subset List.mem_cons_self)
    have start := (h.rows a ha).2.ram
    rw [eq,first,Cut.clean_observe] at start
    exact image_of_ram h.ram false start
  · intro c hc
    rw [← tape] at hc
    obtain ⟨a,ha,here⟩ := List.mem_flatMap.mp hc
    exact (s.legs a ha).2.2.1.calls c here
  · have bill := s.meter
    rw [first,Cut.clean_observe,budget] at bill
    have done_ := ending.units
    change z.observe.cu + cost w xs + hostCost w.calls.toList = _ at bill
    omega

/-- The actual sort and table index used by the executable receiver are
the unique permutation and the exit state of the proof. -/
theorem AcceptedBookProof.execution {j : Job} {k : Codec.Key} {w : Codec.Witness} {t : Table}
    (h : AcceptedBookProof j k w t) :
    Execution j k w t (orderRows k w) (t (visits k w).length) := by
  obtain ⟨xs,z,e⟩ := h.trace
  have strict := (e.chain.sorted stamp fun a ha b hb =>
    Nat.lt_of_succ_le (Nat.le_of_eq (Visit.successor (e.opened a ha).1 b hb).symm)).2
  have weak : (orderRows k w).Pairwise (fun a b => stamp a.src ≤ stamp b.src) := by
    refine (List.pairwise_mergeSort (le := fun a b : Visit => decide (stamp a.src ≤ stamp b.src))
      ?_ ?_ (visits k w)).imp (fun eq => of_decide_eq_true eq)
    · intro a b c hab hbc
      simp only [decide_eq_true_eq] at *
      omega
    · intro a b
      simp
      omega
  have perm : (orderRows k w).Perm (visits k w) := List.mergeSort_perm _ _
  have sorted {ys : List Visit}
      (le : ys.Pairwise (fun a b => stamp a.src ≤ stamp b.src))
      (ne : ys.Pairwise (fun a b => stamp a.src ≠ stamp b.src)) :
      ys.Pairwise (fun a b => stamp a.src < stamp b.src) := by
    induction le with
    | nil => exact .nil
    | cons first _ ih =>
      obtain ⟨diff,rest⟩ := List.pairwise_cons.mp ne
      exact .cons (fun a ha => Nat.lt_of_le_of_ne (first a ha) (diff a ha)) (ih rest)
  have perm' := e.ordered.symm.trans perm.symm
  have distinct : (orderRows k w).Pairwise (fun a b => stamp a.src ≠ stamp b.src) :=
    (perm'.pairwise_iff (fun h => Ne.symm h)).mp (strict.imp (fun lt => Nat.ne_of_lt lt))
  have eq : xs = orderRows k w := List.Perm.eq_of_pairwise
    (fun _ _ _ _ lt gt => absurd (Nat.lt_trans lt gt) (Nat.lt_irrefl _))
    strict (sorted weak distinct) perm'
  rw [← eq, ← e.atEnd]
  exact e

/-- For a registered program, bind the semantic theorem to the actual
bytes emitted by buildKey, including every SLBC and its port indices. -/
theorem receiver_sound {j : Job} {k : Codec.Key} {w : Codec.Witness} {t : Table}
    {elf : ByteArray} (key : checkCfgKey k elf = true) (h : AcceptedBookProof j k w t) :
    buildKey elf = .ok w.key ∧ k.elf = elf ∧ ∃ xs z, Execution j k w t xs z := by
  obtain ⟨emitted,same,_⟩ := checkCfgKey_emitted key
  exact ⟨h.groups.1.symm ▸ emitted,same,h.trace⟩

#assert_std_axioms Job.conclude image_of_ram gates_sound crossing Local.leg ram_split calls_split Prepared.terminal
  stitchPartialSkewImpl stitch accept_lookups AcceptedBookProof.trace AcceptedBookProof.execution receiver_sound

end SolanaLift.Cfg
