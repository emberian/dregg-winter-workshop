-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SegMem
import Dreggference.Evm.SegStack
import Dsig.Tooth

/-!
# A frame of basic-block instances, its memory from the read/write table

A frame supplied as basic-block instances (`SegChain`) publishes every memory access of each
instance as a record of the block's read/write table (`SegMem`). This module puts the two together
into the frame statement `CallTree` reads (`segStmt`):

* `MemTable`: the frame's part of the table: its index (the first half of every key, `(frame,
  aligned address)`), the table's entries before and after, the time before the frame's first
  access, and the other frames' accesses; `MemTable.Holds`: the table is valid over the instances'
  accesses as the receiver derives them from the published words and route maps (`instSteps`,
  the table's own words read before each write aside), the other accesses use other frames' keys,
  and every key of the frame starts at zero or absent.
* `chain_run`: for a frame entered at pc 0 with no words, an empty memory and no return data
  (the first instance's entry return data the empty one), accepted instances
  whose receiver checks hold (`SegChain`, with each instance's published words but its memory
  records, `KeyRest`) and a table that holds: Jaune's `Frame.run` agrees with the composed tree.
  The memory records of every instance (`MemsOk`) come from the table through `chain_mems`.
* `segStmt`, `segStmt_sound`, `segStmt_env`: that as a frame statement.
-/

namespace Dreggference.Evm.Seg

open Jaune Sym
open FrameMem (Step accs frameOps)
open Dsig.Piop.MemCheck (Access Valid lookup)

set_option autoImplicit false

/-- The stages with their templates' plans; `none` where a stage has no template. -/
def planned (feats : List Feature) (code : ByteArray) : List Stage → Option (List (Stage × SegPlan))
  | [] => some []
  | s :: rest =>
    match segPlan feats code s.start s.ext s.shape, planned feats code rest with
    | some p, some ps => some ((s, p) :: ps)
    | _, _ => none

theorem planned_mem {feats : List Feature} {code : ByteArray} :
    ∀ {ss : List Stage} {ps : List (Stage × SegPlan)}, planned feats code ss = some ps →
      ∀ x ∈ ps, x.1 ∈ ss ∧ segPlan feats code x.1.start x.1.ext x.1.shape = some x.2
  | [], ps, h, x, hx => by
    simp only [planned, Option.some.injEq] at h; subst h; cases hx
  | s :: rest, ps, h, x, hx => by
    unfold planned at h
    split at h
    · rename_i p ps' hp hps
      simp only [Option.some.injEq] at h; subst h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨List.mem_cons_self, hp⟩
      · obtain ⟨h1, h2⟩ := planned_mem hps x hx
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    · cases h

theorem planned_of_mem {feats : List Feature} {code : ByteArray} :
    ∀ {ss : List Stage} {ps : List (Stage × SegPlan)}, planned feats code ss = some ps →
      ∀ s ∈ ss, ∃ p, (s, p) ∈ ps
  | [], _, _, s, hs => by cases hs
  | s :: rest, ps, h, x, hx => by
    unfold planned at h
    split at h
    · rename_i p ps' hp hps
      simp only [Option.some.injEq] at h; subst h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨p, List.mem_cons_self⟩
      · obtain ⟨q, hq⟩ := planned_of_mem hps x hx
        exact ⟨q, List.mem_cons_of_mem _ hq⟩
    · cases h

/-- **What a chain gives the table theorem**: its stages are planned, the first is the chain's
first stage, every instance passes the receiver's checks but for its memory records, and every
next snapshot is the memory at the cut (`Link.mem`). -/
theorem chain_planned {feats : List Feature} {code : ByteArray} {env : Env} :
    ∀ (rest : List Stage) (s : Stage), SegChain feats code env (s :: rest) →
      ∃ ps, planned feats code (s :: rest) = some ps ∧ (∀ h : 0 < ps.length, ps[0].1 = s) ∧
        (∀ x ∈ ps, KeyRest x.2.spec x.1.pubIo (env.comap (x.1.base + ·))) ∧
        ∀ i (h : i + 1 < ps.length), ∃ st, ps[i].2.cut = some st ∧
          env.mem ps[i + 1].1.base = st.state.mem.byte (env.comap (ps[i].1.base + ·))
  | [], s, h => by
    obtain ⟨p, hp, hi, -⟩ := h
    refine ⟨[(s, p)], by simp [planned, hp], fun _ => rfl, ?_, fun i h => ?_⟩
    · intro x hx
      rw [List.mem_singleton] at hx; subst hx; exact hi.rest
    · simp at h
  | s' :: rest, s, h => by
    obtain ⟨p, hp, hi, st, hcut, hl, hrest⟩ := h
    obtain ⟨ps, hps, hfirst, hrs, hlink⟩ := chain_planned rest s' hrest
    refine ⟨(s, p) :: ps, ?_, fun _ => rfl, ?_, ?_⟩
    · show planned feats code (s :: s' :: rest) = _
      unfold planned; rw [hp, hps]
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hi.rest
      · exact hrs x hx
    · intro i hi'
      cases i with
      | zero =>
        have h0 : 0 < ps.length := by simp at hi'; omega
        refine ⟨st, hcut, ?_⟩
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rw [hfirst h0]; exact hl.mem
      | succ i =>
        simp only [List.getElem_cons_succ]
        exact hlink i (by simp at hi'; omega)

/-- A frame's part of the block's read/write table of memory (`Dsig.Piop.MemCheck`): its index
among the block's frames (the first half of its keys `(frame, aligned address)`), the table's
entries before and after, the time before its first access, and the other frames' accesses. -/
structure MemTable where
  frame : Nat := 0
  init : List ((Nat × Nat) × Nat) := []
  fin : List ((Nat × Nat) × Nat) := []
  t0 : Nat := 0
  other : List (Access (Nat × Nat) Nat) := []
  /-- The table's own words at the aligned words of each instance's range requests
  (`Seg.instSteps`), by instance, request and address. -/
  rv : Stage × SegPlan → Nat → Nat → Nat := fun _ _ _ => 0

/-- **The table holds of a frame's instances** `ps` in `env`: the table is valid over the instances'
accesses in program order (`instSteps`: the records the receiver derives from each instance's
published words and route map, `FrameMem.frameOps`), with its own words read before each write, and
the other frames' accesses; those use other frames' keys; every key of the frame starts at zero
or absent (the table's zero cells); and each range request's published answer is Keccak-256 of the
bytes its step reads (`KeccakReqs`, the Keccak coprocessor's statement). -/
def MemTable.Holds (tb : MemTable) (env : Env) (ps : List (Stage × SegPlan)) : Prop :=
  (∃ steps : List (Step Nat),
    steps.map stripStep = (ps.flatMap fun x => instSteps env x.1.base x.2 x.1.pubIo (tb.rv x)).map stripStep ∧
    Valid tb.init (accs tb.t0 (frameOps (fun A => (tb.frame, A)) steps) ++ tb.other) tb.fin) ∧
  (∀ a ∈ tb.other, a.key.1 ≠ tb.frame) ∧
  (∀ A, lookup tb.init (tb.frame, A) = none ∨ lookup tb.init (tb.frame, A) = some 0) ∧
  (∀ x ∈ ps, KeccakReqs x.2 x.1.pubIo (tb.rv x))

/-- **The table gives every instance's memory records** of a chain entered with an empty memory. -/
theorem chain_memsOk {feats : List Feature} {code : ByteArray} {env : Env} {s : Stage}
    {rest : List Stage} (hacc : Accepted feats code (s :: rest)) (h : SegChain feats code env (s :: rest))
    (hmem : env.mem s.base = fun _ => 0) {tb : MemTable} {ps : List (Stage × SegPlan)}
    (hps : planned feats code (s :: rest) = some ps) (htb : tb.Holds env ps) :
    MemsOk feats code env (s :: rest) := by
  obtain ⟨ps', hps', hfirst, hrs, hlink⟩ := chain_planned rest s h
  rw [hps] at hps'
  cases hps'
  obtain ⟨⟨steps, hsteps, hv⟩, hother, hinit, hk⟩ := htb
  have hkh := chain_mems (feats := feats) (code := code) ps
    (fun x hx => hacc x.1 (planned_mem hps x hx).1) (fun x hx => (planned_mem hps x hx).2)
    hlink (fun h0 => by rw [hfirst h0]; exact hmem) hrs tb.rv hk (fun A => (tb.frame, A))
    (fun A B h => (Prod.mk.inj h).2) steps hsteps hv
    (fun a ha A he => hother a ha (by rw [he])) hinit
  intro x hx p hp
  obtain ⟨q, hq⟩ := planned_of_mem hps x hx
  have hq' := (planned_mem hps _ hq).2
  rw [hp, Option.some.injEq] at hq'
  subst hq'
  exact ⟨(hkh _ hq).mems, (hkh _ hq).reqs⟩

/-- **Jaune's run of a frame of instances.** On every frame state at pc 0 with an empty stack,
empty memory and no return data, Jaune's `Frame.run` agrees with the composed tree, whatever the
environment's storage: every instance enters with the recipient's storage read as observations
(`called`), so no word of it is read from `env.store`. Who discharges `hacc`: each instance's
proof; `h`: the receiver's checks (`SegChain`); `h0`, `hd0`: the receiver's stage list; `hmem`,
`hsize`, `hps`, `htb`: the block's read/write table over the records the receiver derives
(`MemTable.Holds`), whose first snapshot of the frame is the empty memory; `hrd0`: the receiver's
environment (the first instance's entry return data is empty); `hs`, `hm`, `hr`: the frame Jaune
starts (`segStmt` decides them). -/
theorem chain_run {feats : List Feature} {code : ByteArray} {env : Env} (hcode : env.ctx.code = code)
    (hf : ∀ f ∈ feats, f.get env.ctx.block.rules.opcodes = true) {s : Stage} {rest : List Stage}
    {t : Tree} (hacc : Accepted feats code (s :: rest)) (h : SegChain feats code env (s :: rest))
    (ht : chainTree feats code (s :: rest) = some t)
    (h0 : s.start = 0) (hd0 : s.depth = 0) (hmem : env.mem s.base = fun _ => 0)
    (hsize : env.msize s.base = 0) (hrd0 : env.rd s.base = []) {tb : MemTable}
    {ps : List (Stage × SegPlan)}
    (hps : planned feats code (s :: rest) = some ps) (htb : tb.Holds env ps)
    (s0 : Frame.State) (hs : s0.machine.stack = []) (hm : s0.machine.memory = .empty)
    (hr : s0.machine.returnData = []) :
    (Res.of (Frame.run ⟨0, env.ctx, s0⟩)).Agrees (t.run env (strip s0)) := by
  have hc := chain_cont hcode hf rest s t hacc h (chain_memsOk hacc h hmem hps htb) ht
  rw [h0, hd0] at hc
  exact hc s0 (entry_match (by rw [hs]; rfl) (fun j hj => absurd hj (Nat.not_lt_zero _))
    (by rw [hmem, hm]; rfl) (by rw [hsize, hm]; rfl) (by rw [hm]; exact ⟨0, rfl⟩) (by decide)
    (by rw [hrd0, hr]) (by rw [hr]; decide))

/-- **A stack of a template's instances accepts each of them.** A witness of `SegStack.stack` of the
template's path circuit gives every instance a witness of the path circuit on its own slice of the
stack's public words: `Accepted` for every stage whose public words are such a slice, which is how a
block's instances proved as one batch member per template (`emit-evm-tx --segs .. --out`) enter
`chain_run`. Who discharges `hplain`: the receiver, deciding `SegStack.Plain` of the circuit it
computes from the code. -/
theorem stack_accepted {feats : List Feature} {code : ByteArray} {start n : Nat} {ex : Extent} {sp : MemShape} {pub : List (BitVec 64)}
    {w : Nat → BitVec 64} (hplain : SegStack.Plain (segPath feats code start ex sp))
    (h : (SegStack.stack (segPath feats code start ex sp) n).Sat pub w) :
    pub = (List.range n).flatMap (fun r => (segPath feats code start ex sp).pubIoWords.map
      (SegStack.inst w (segPath feats code start ex sp).numWords r)) ∧
    ∀ r, r < n → ∃ w', (segPath feats code start ex sp).Sat ((segPath feats code start ex sp).pubIoWords.map
      (SegStack.inst w (segPath feats code start ex sp).numWords r)) w' :=
  let h' := SegStack.stack_sat hplain h
  ⟨h'.1, fun r hr => ⟨_, h'.2 r hr⟩⟩

/-! ## From the emitted member table to an accepted frame

The verifier pins each original template from the code, verifies the trimmed
stack on the member's public words and checks `checkStageMap`. Each list is
for a single (transaction, frame), in stage order. A missing proof can only
stand for the empty template. In particular an unsolved nonempty stage makes
the entire frame ineligible for `mapped_run`.
-/

open Dsig.Compiler.SlabCircuit

structure StackMember where
  template : SlabCircuit
  count : Nat
  pubIo : List (BitVec 64)

/-- Exactly the lane range in `m<id>.pub`, in 64-bit words. -/
def laneWords (m : StackMember) (lane : Nat) : List (BitVec 64) :=
  let width := m.template.pubIoWords.length
  (m.pubIo.drop (lane * width)).take width

private theorem slice_flat {α : Type} (f : Nat → List α) (k : Nat)
    (len : ∀ i, (f i).length = k) {r n : Nat} (bound : r < n) :
    (((List.range n).flatMap f).drop (r * k)).take k = f r := by
  have size : ((List.range r).flatMap f).length = r * k := by
    clear bound
    induction r with
    | zero => simp
    | succ i ih => simp [List.range_succ, ih, len, Nat.succ_mul]
  rw [show n = (r + 1) + (n - (r + 1)) by omega, List.range_add, List.range_succ,
    List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc, List.drop_left' size, List.take_left' (len _)]

/-- Extract a witness of the original circuit on a specified public slice,
even if trimming removed definitions from the emitted stack. -/
theorem lane_sat {m : StackMember} (plain : SegStack.Plain m.template)
    {w : Nat → BitVec 64} (sat : (SegStack.stack (SegStack.trimTemplate m.template) m.count).Sat m.pubIo w)
    {r : Nat} (bound : r < m.count) : ∃ v, m.template.Sat (laneWords m r) v := by
  obtain ⟨hp, hsat⟩ := SegStack.stack_trim_sat plain sat
  unfold laneWords
  rw [hp, slice_flat _ _ (by intro i; simp) bound]
  exact hsat r bound

/-- A frame's stage map uses template ids, independent of the order in which
Rust packs those templates into proof batches. -/
def checkLane (members : Nat → Option StackMember) (c : SlabCircuit) (pub : List (BitVec 64)) :
    Option (Nat × Nat) → Bool
  | none => decide (c.numWords = 0 ∧ c.pubIoWords = [] ∧ pub = [] ∧ c.blocks = [] ∧
      c.andRows = [] ∧ c.mulRows = [] ∧ c.shoutReads = [])
  | some (id, r) =>
    match members id with
    | none => false
    | some m => decide (m.template = c ∧ SegStack.Plain c ∧ r < m.count ∧ pub = laneWords m r)

def checkStageMap (members : Nat → Option StackMember) (feats : List Feature) (code : ByteArray) :
    List Stage → List (Option (Nat × Nat)) → Bool
  | [], [] => true
  | s :: ss, row :: rows =>
      checkLane members (segPath feats code s.start s.ext s.shape) s.pubIo row &&
      checkStageMap members feats code ss rows
  | _, _ => false

variable {members : Nat → Option StackMember} {feats : List Feature} {code : ByteArray}

/-- The backend premise is on the emitted, trimmed stack, never a stage witness. -/
theorem checkLane_sound
    (proved : ∀ id m, members id = some m →
      ∃ w, (SegStack.stack (SegStack.trimTemplate m.template) m.count).Sat m.pubIo w)
    {c : SlabCircuit} {pub : List (BitVec 64)} {row : Option (Nat × Nat)}
    (ok : checkLane members c pub row = true) : ∃ v, c.Sat pub v := by
  cases row with
  | none =>
    simp only [checkLane, decide_eq_true_eq] at ok
    obtain ⟨_, hp, rfl, hb, ha, hm, hr⟩ := ok
    exact ⟨fun _ => 0, (Dsig.Compiler.SlabGadgets.sat_iff_blocks _ _ _).mpr
      (by simp [hp, hb, ha, hm, hr])⟩
  | some x =>
    obtain ⟨id, r⟩ := x
    simp only [checkLane] at ok
    split at ok
    · cases ok
    · rename_i m mem
      obtain ⟨rfl, plain, bound, rfl⟩ := of_decide_eq_true ok
      obtain ⟨w, sat⟩ := proved id m mem
      exact lane_sat plain sat bound

theorem mapped_accepted
    (proved : ∀ id m, members id = some m →
      ∃ w, (SegStack.stack (SegStack.trimTemplate m.template) m.count).Sat m.pubIo w)
    {ss : List Stage} {rows : List (Option (Nat × Nat))}
    (ok : checkStageMap members feats code ss rows = true) : Accepted feats code ss := by
  induction ss generalizing rows with
  | nil => intro s hs; cases hs
  | cons s ss ih =>
    cases rows with
    | nil => cases ok
    | cons row rows =>
      simp only [checkStageMap, Bool.and_eq_true] at ok
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact checkLane_sound proved ok.1
      · exact ih ok.2 x hx

/-- Reject a failed path guard and a host fault. A revert and an exceptional
halt are actual EVM outcomes. -/
def frameOutcome : Res → Bool
  | .off | .fault => false
  | .finished .. | .reverted .. | .halted .. => true

/-- Every memory record holds, and Jaune returns the composed tree's outcome.
The table, hand-offs and entry checks are still required. A whole block
additionally needs the operation and state premises of `BlockFlat.block_flat`. -/
theorem mapped_run
    (proved : ∀ id m, members id = some m →
      ∃ w, (SegStack.stack (SegStack.trimTemplate m.template) m.count).Sat m.pubIo w)
    {s : Stage} {rest : List Stage} {rows : List (Option (Nat × Nat))}
    (ok : checkStageMap members feats code (s :: rest) rows = true)
    {env : Env} (hcode : env.ctx.code = code)
    (hf : ∀ f ∈ feats, f.get env.ctx.block.rules.opcodes = true)
    {t : Tree} (h : SegChain feats code env (s :: rest))
    (ht : chainTree feats code (s :: rest) = some t)
    (h0 : s.start = 0) (hd0 : s.depth = 0) (hmem : env.mem s.base = fun _ => 0)
    (hsize : env.msize s.base = 0) (hrd0 : env.rd s.base = []) {tb : MemTable}
    {ps : List (Stage × SegPlan)}
    (hps : planned feats code (s :: rest) = some ps) (htb : tb.Holds env ps)
    (s0 : Frame.State) (hs : s0.machine.stack = []) (hm : s0.machine.memory = .empty)
    (hr : s0.machine.returnData = []) (outcome : frameOutcome (t.run env (strip s0)) = true) :
    MemsOk feats code env (s :: rest) ∧
    Res.of (Frame.run ⟨0, env.ctx, s0⟩) = t.run env (strip s0) := by
  have acc := mapped_accepted proved ok
  exact ⟨chain_memsOk acc h hmem hps htb,
    (chain_run hcode hf acc h ht h0 hd0 hmem hsize hrd0 hps htb s0 hs hm hr).eq
      (by intro off; rw [off] at outcome; cases outcome)⟩

#tooth wrong_lane_refused :
    let c : SlabCircuit := { numWords := 1, pubIoWords := [0], andRows := [] }
    let ms := fun id : Nat => if id = 5 then some (StackMember.mk c 2 [7, 9]) else none
    checkLane ms c [9] (some (5, 1)) = true ∧
    checkLane ms c [9] (some (5, 0)) = false ∧
    checkLane ms c [] (some (5, 2)) = false ∧
    checkLane ms c [9] none = false := by decide

#assert_std_axioms lane_sat checkLane_sound mapped_accepted mapped_run wrong_lane_refused

/-! ## The frame statement -/

open Classical in
/-- **The statement of a frame of instances** (the counterpart of `keyStmt` for a frame supplied
as basic-block instances): for a running frame at its first instruction, with empty stack, memory
and return data, that runs `code` at a fork with `feats`, in the environment of its context, the
observations `obs`, return data `rd` and memory snapshots `mem` / `msize`, where the receiver's
checks hold (`SegChain`; the first stage the block at pc 0 with no words, its snapshot the empty
memory and its return data empty) and the block's read/write table holds of the instances' accesses (`MemTable.Holds` of
`tb`), the composed tree in that environment. The environment holds no storage: instances read
the recipient's storage as observed words (their entry is `called`), which the call tree's
observations and the read/write table tie to the state, so the statement is a function of the
context, the published words and the table. -/
noncomputable def segStmt (feats : List Feature) (code : ByteArray) (stages : List Stage)
    (obs : Nat → U256) (rd : Nat → Bytes) (mem : Nat → Nat → UInt8) (msize : Nat → Nat)
    (tb : MemTable) : Frame.Running → Option (Tree × Env) := fun cr =>
  let env : Env := { ctx := cr.context, store := fun _ => 0, obs, rd, mem, msize }
  match stages, chainTree feats code stages with
  | s :: rest, some t =>
    if cr.pc = 0 ∧ cr.state.machine.stack = [] ∧ cr.state.machine.memory = .empty ∧
        cr.state.machine.returnData = [] ∧
        cr.context.code = code ∧ (∀ f ∈ feats, f.get cr.context.block.rules.opcodes = true) ∧
        s.start = 0 ∧ s.depth = 0 ∧ mem s.base = (fun _ => 0) ∧ msize s.base = 0 ∧ rd s.base = [] ∧
        SegChain feats code env (s :: rest) ∧
        ∃ ps, planned feats code (s :: rest) = some ps ∧ tb.Holds env ps then
      some (t, env)
    else none
  | _, _ => none

/-- **Accepted instances give a sound frame statement.** Who discharges `hacc`: the verification
of every instance's proof against its template's key, which the receiver computes from the code
it knows by hash and the stage's start pc. -/
theorem segStmt_sound {feats : List Feature} {code : ByteArray} {stages : List Stage}
    (hacc : Accepted feats code stages) (obs : Nat → U256) (rd : Nat → Bytes)
    (mem : Nat → Nat → UInt8) (msize : Nat → Nat) (tb : MemTable) :
    ∀ cr t env, segStmt feats code stages obs rd mem msize tb cr = some (t, env) →
      (Res.of (Frame.run cr)).Agrees (t.run env (strip cr.state)) := by
  intro cr t env h
  unfold segStmt at h
  split at h
  · rename_i s rest t' ht
    dsimp only at h
    split at h
    · rename_i hc
      obtain ⟨hpc, hs, hm, hr, hcode, hf, h0, hd0, hmem, hsize, hrd0, hch, ps, hps, htb⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hrun : Frame.run cr = Frame.run ⟨0, cr.context, cr.state⟩ := by
        obtain ⟨pc, c, st⟩ := cr
        simp only at hpc
        subst hpc
        rfl
      rw [hrun]
      exact chain_run hcode hf hacc hch ht h0 hd0 hmem hsize hrd0 hps htb cr.state hs hm hr
    · cases h
  · cases h

/-- A statement of instances is read in its frame's context. -/
theorem segStmt_env {feats : List Feature} {code : ByteArray} {stages : List Stage}
    {obs : Nat → U256} {rd : Nat → Bytes} {mem : Nat → Nat → UInt8} {msize : Nat → Nat}
    {tb : MemTable} {cr : Frame.Running} {t : Tree} {env : Env}
    (h : segStmt feats code stages obs rd mem msize tb cr = some (t, env)) : env.ctx = cr.context := by
  unfold segStmt at h
  split at h
  · dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
    · cases h
  · cases h

#assert_std_axioms planned_mem planned_of_mem chain_planned chain_memsOk chain_run
  stack_accepted segStmt_sound segStmt_env

end Dreggference.Evm.Seg
