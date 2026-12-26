-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Codec
import SolanaLift.Cpi.Join
import Svm.Proof.Basic

/-! Local instruction checks for a CFG region. Each fetch must be among its
active text queries, including the second slot of LDDW. A call consumes one
record and uses the installed handler on the post-debit state. -/
namespace SolanaLift.Cfg.Receiver
open Svm
set_option autoImplicit false

def callChunks (xs : Array (UInt64 × ByteArray)) : List Cpi.Chunk :=
  xs.toList.map fun z => (z.1.toBitVec, SbpfZkExec.byteList z.2)

/-- Post-call chunks are translated in the refreshed layout. Each live byte
outside them must still be the same byte at the same region and offset.
A shrunk-away byte is no longer accessible. -/
def coversChanges (cfg : MemCfg) (a b : Memory) (writes : List Cpi.Chunk) : Bool :=
  match Cpi.readSlices cfg b writes with
  | none => false
  | some slices =>
    let footprint : Cpi.Footprint := ⟨slices, true⟩
    let same (r : RegionId) :=
      let pre := a.bytes r
      let post := b.bytes r
      pre == post || (List.range post.size).all fun i =>
        footprint.covers r i 1 || (i < pre.size && pre.get! i == post.get! i)
    same .stack && same .heap && same .rodata &&
      (List.range b.input.size).all fun j => same (.input j)

/-- Reads are optional observations, all of which must hold before the call.
The handler itself computes the result and all changes to memory and context. -/
def CallMatches (p : Program) (k : UInt32) (a b : VmState) (c : Codec.Call) : Prop :=
  c.key = k.toUInt64 ∧
  c.args = #[a.getReg 1, a.getReg 2, a.getReg 3, a.getReg 4, a.getReg 5] ∧
  c.result = b.getReg 0 ∧ b.cu + c.cost.toNat = a.cu ∧
  (Cpi.readSlices p.memCfg a.mem (callChunks c.reads)).isSome = true ∧
  coversChanges p.memCfg a.mem b.mem (callChunks c.writes) = true

instance (p : Program) (k : UInt32) (a b : VmState) (c : Codec.Call) :
    Decidable (CallMatches p k a b c) := by
  unfold CallMatches
  infer_instance

def hasSlot (text : List (UInt64 × UInt64)) (pc : Nat) (word : UInt64) : Bool :=
  decide (pc.toUInt64.toNat = pc ∧ (pc.toUInt64, word) ∈ text)

def extraSlot (p : Program) (text : List (UInt64 × UInt64)) (pc : Nat) : Instr → Bool
  | .lddw .. =>
    match p.text[pc+1]? with
    | none => false
    | some w => hasSlot text (pc+1) w
  | _ => true

/-- Check the registered word, decode it with the loaded version and charge
one CU for the instruction. This works at the PC of the current continuation. -/
def decodeOp (p : Program) (text : List (UInt64 × UInt64)) (v : VmState) :
    Option StepResult :=
  match v.cu with
  | 0 => none
  | n+1 =>
    match p.text[v.pc]? with
    | none => none
    | some w =>
      match decode p.version (RawInstr.ofWord w) with
      | none => none
      | some i =>
        if hasSlot text v.pc w && extraSlot p text v.pc i then
          some ((exec p v.toMachine i).withCu v.toMachine n)
        else none

variable {p : Program} {h : SyscallHandler InvokeCtx} {text : List (UInt64 × UInt64)}
  {v w : VmState} {x y : InvokeCtx} {cs : List Codec.Call} {halt : Bool}

theorem decodeOp_sound {r : StepResult} (ok : decodeOp p text v = some r) :
    step p v = r := by
  unfold decodeOp at ok
  split at ok
  · cases ok
  rename_i n hc
  split at ok
  · cases ok
  rename_i u hu
  split at ok
  · cases ok
  rename_i i hi
  split at ok
  · cases ok
    exact step_exec hc (i := i) (by unfold Program.instrAt; rw [hu]; exact hi)
  · cases ok

/-- Each external effect has precisely one corresponding call record. -/
inductive Tick (p : Program) (h : SyscallHandler InvokeCtx) (text : List (UInt64 × UInt64)) :
    VmState → InvokeCtx → List Codec.Call → Bool → VmState → InvokeCtx → Prop where
  | next {s t e} (op : decodeOp p text s = some (.next t)) :
      Tick p h text s e [] false t e
  | exit {s t e} (op : decodeOp p text s = some (.exit t)) :
      Tick p h text s e [] true t e
  | host {s a b e f k c} (op : decodeOp p text s = some (.syscall k a))
      (answer : h k a e = .exit b f) (record : CallMatches p k a b c) :
      Tick p h text s e [c] false b f

private theorem resumeAtCall {a : VmState} {k : UInt32} {c : Codec.Call}
    (op : decodeOp p text v = some (.syscall k a))
    (answer : h k a x = .exit w y) (record : CallMatches p k a w c) :
    Svm.run p h v x = Svm.run p h w y := by
  have bound := record.2.2.2.1
  have debit := step_syscall_cu (decodeOp_sound op)
  have clamp : ({ w with cu := min w.cu a.cu } : VmState) = w := by
    rw [Nat.min_eq_left (by omega)]
  change runFuel p h (v.cu + 1) v x = Svm.run p h w y
  rw [runFuel]
  simp only [decodeOp_sound op, answer, clamp]
  exact runFuel_eq_run p h _ _ _ (by omega)

theorem Tick.run (s : Tick p h text v x cs halt w y) :
    Svm.run p h v x = if halt then .exit w y else Svm.run p h w y := by
  cases s with
  | next op => exact run_next (decodeOp_sound op)
  | exit op => exact run_exit (decodeOp_sound op)
  | host op answer record => exact resumeAtCall op answer record

theorem Tick.debit (s : Tick p h text v x cs halt w y) :
    w.cu + 1 + (cs.map (fun c => c.cost.toNat)).sum = v.cu := by
  cases s with
  | next op => exact step_next_cu (decodeOp_sound op)
  | exit op =>
    have e := decodeOp_sound op
    unfold step at e
    split at e
    · cases e
    rename_i n hc
    split at e
    · cases e
    split at e
    · cases e
    rename_i i hi
    cases he : exec p v.toMachine i <;> rw [he] at e <;> cases e
    exact hc.symm
  | host op _ record =>
    have hcu := step_syscall_cu (decodeOp_sound op)
    have units := record.2.2.2.1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

theorem Tick.calls (s : Tick p h text v x cs halt w y) :
    ∀ c ∈ cs, ∃ k a b u z, h k a u = .exit b z ∧ CallMatches p k a b c := by
  cases s with
  | next _ | exit _ => intro c hc; cases hc
  | host _ answer record =>
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨_, _, _, _, _, answer, record⟩

/-- A segment contains at least one instruction. Only its final instruction
may terminate. The ordered call list is split at each actual handler use. -/
inductive Segment (p : Program) (h : SyscallHandler InvokeCtx) (text : List (UInt64 × UInt64)) :
    VmState → InvokeCtx → List Codec.Call → Bool → VmState → InvokeCtx → Prop where
  | one {s e cs halt t f} (op : Tick p h text s e cs halt t f) :
      Segment p h text s e cs halt t f
  | cons {s e cs t f ds halt u g} (op : Tick p h text s e cs false t f)
      (tail : Segment p h text t f ds halt u g) :
      Segment p h text s e (cs ++ ds) halt u g

theorem Segment.run (s : Segment p h text v x cs halt w y) (F : Nat) (enough : v.cu + 1 ≤ F) :
    Svm.runFuel p h F v x =
      if halt then .exit w y else Svm.runFuel p h (w.cu + 1) w y := by
  rw [runFuel_eq_run p h F v x enough]
  change Svm.run p h v x = if halt then .exit w y else Svm.run p h w y
  clear enough
  induction s with
  | one op => exact op.run
  | cons op _ ih =>
    rw [op.run]
    exact ih

/-- Handler costs consume CU but only the triggering instruction advances
the fuel clock. A zero residual fuel is allowed. -/
theorem Tick.residual (s : Tick p h text v x cs halt w y) (fuel : Nat) :
    Svm.runFuel p h (fuel+1) v x =
      if halt then .exit w y else Svm.runFuel p h fuel w y := by
  cases s with
  | next op => simp only [runFuel, decodeOp_sound op, Bool.false_eq_true, ↓reduceIte]
  | exit op => simp only [runFuel, decodeOp_sound op, ↓reduceIte]
  | host op answer record =>
    have bound := record.2.2.2.1
    simp only [runFuel,decodeOp_sound op,answer,Bool.false_eq_true,↓reduceIte]
    rw [Nat.min_eq_left (by omega)]

theorem Segment.residual (s : Segment p h text v x cs halt w y) :
    ∃ n : Nat, 0 < n ∧ w.cu + n + (cs.map (fun c => c.cost.toNat)).sum = v.cu ∧
      ∀ fuel, Svm.runFuel p h (fuel+n) v x =
        if halt then .exit w y else Svm.runFuel p h fuel w y := by
  induction s with
  | one op => exact ⟨1, Nat.zero_lt_succ _, op.debit, op.residual⟩
  | cons op _ ih =>
    obtain ⟨n, _, eq, resume⟩ := ih
    have first := op.debit
    refine ⟨n+1, Nat.zero_lt_succ _, ?_, ?_⟩
    · rw [List.map_append, List.sum_append]
      omega
    · intro fuel
      rw [← Nat.add_assoc, op.residual]
      exact resume fuel

theorem Segment.debit (s : Segment p h text v x cs halt w y) :
    ∃ n : Nat, 0 < n ∧ w.cu + n + (cs.map (fun c => c.cost.toNat)).sum = v.cu := by
  obtain ⟨n,pos,eq,_⟩ := s.residual
  exact ⟨n,pos,eq⟩

theorem Segment.calls (s : Segment p h text v x cs halt w y) :
    ∀ c ∈ cs, ∃ k a b u z, h k a u = .exit b z ∧ CallMatches p k a b c := by
  induction s with
  | one op => exact op.calls
  | cons op _ ih =>
    intro c hc
    exact (List.mem_append.mp hc).elim (op.calls c) (ih c)

#assert_std_axioms decodeOp_sound Tick.run Tick.debit Tick.calls Segment.run Tick.residual Segment.residual Segment.debit Segment.calls
end SolanaLift.Cfg.Receiver
