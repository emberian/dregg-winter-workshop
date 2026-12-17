-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SegLift
import Dreggference.Evm.SymSound

/-!
# Segment templates agree with Jaune's frame run, one at a time and chained

**One segment** (`seg_cut`, `seg_ends`): for every code (through `Reads`, so a code table of any
bytes), every block start, entry depth and entry memory size, the template `segLiftAt` lifts
describes Jaune's run of the frame from every state that matches the segment entry: where the
lift reaches its cut, the template's tree before the cut followed by any tree that describes the
run from the cut state describes the run from the start (`Cont`); where the block ends the frame,
the template describes the run outright.

**The hand-off** (`link_match`): a frame state at a cut matches the next segment's entry when the
next entry's stack words evaluate to the cut's (the stack links), its memory bytes are the cut's
(the read/write table), its memory size is the cut's and its stack has the cut's length. For an
instance entry `segEntryAt b` the stack condition is one equation per handed-in word
(`entry_link`): `env.obs (b + j)` is the cut's word at depth `j`.

**The chain** (`Chain`, `Chain.cont`, `Chain.entry`): stages, each a lift from its entry that
stops at a cut, linked to the next stage's entry, the last ending the frame, compose into one tree
that describes the frame's run from its first instruction: the frame statement `CallTree` reads
(`Cont env .entry t`). A stage is a segment instance (`seg_cut`) or any other lift that stops (the
jump between two blocks, lifted along the run by `trace` with fuel one: `lift_stuck` covers every
mode).

What remains between a chain of instances and a library of templates: an instance is lifted at its
own atom base `b` (`segLiftAt b`); that this is the template (`b = 0`) with its atoms renamed is a
property of `lift` (it reads atoms only through the symbolic state and numbers its own
observations from `SymState.obs`), checked by `evm-seg-cost --lift` on the recorded blocks, not
proved here.
-/

namespace Dreggference.Evm.Seg

open Jaune Sym

/-- **One segment that reaches its cut.** Who discharges the hypotheses: `Reads` by
`Code.getOp_eq`/`Code.jumpable` for the code's table (`PathKey.codeTable_reads`), `Cfg.Holds` by
the fork's instruction set; the continuation `k` by the next stage's statement. -/
theorem seg_cut {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx)
    {getOp : Nat → Option Op} {jumpOk : Nat → Bool} (hc : Reads env.ctx.code getOp jumpOk)
    {b start depth msize : Nat} {st : Stuck}
    (h : segLiftAt cfg getOp jumpOk b start depth msize = .error st) (k : Tree)
    (hk : Cont env st.state k) : Cont env (segEntryAt b start depth msize) (st.pre k) :=
  lift_stuck hcfg hc none _ _ st h k hk

/-- **One segment that ends the frame.** Hypotheses as for `seg_cut`. -/
theorem seg_ends {env : Env} {cfg : Cfg} (hcfg : cfg.Holds env.ctx)
    {getOp : Nat → Option Op} {jumpOk : Nat → Bool} (hc : Reads env.ctx.code getOp jumpOk)
    {b start depth msize : Nat} {t : Tree}
    (h : segLiftAt cfg getOp jumpOk b start depth msize = .ok t) :
    Cont env (segEntryAt b start depth msize) t :=
  lift_cont hcfg hc none _ _ t h

/-- A tree that describes the run from `σ'` describes it from `σ` when `σ` is at `σ'`'s program
counter and every state that is `σ` is `σ'`. -/
theorem Cont.of_match {env : Env} {σ σ' : SymState} {k : Tree} (hpc : σ'.pc = σ.pc)
    (hm : ∀ s, Match env σ s → Match env σ' s) (hk : Cont env σ' k) : Cont env σ k := by
  intro s hs
  have := hk s (hm s hs)
  rwa [hpc] at this

/-- **The hand-off.** A state at a cut `σ` is the next entry `σ'` when the entry's stack words
evaluate to the cut's, its memory bytes are the cut's and its size is the cut's; the entry reads
storage and return data as observations (`called`, no `rd`). Who discharges: the stack equation
by the links (one per handed word, `entry_link`), the memory equation by the read/write table
(each word read is the last word written, `BlockTable.memValid_of_valid`), the size by the
segment's shape. -/
theorem link_match {env : Env} {σ σ' : SymState} {s : Frame.State}
    (hstack : σ'.stack.map (Expr.eval env) = σ.stack.map (Expr.eval env))
    (hmem : memByte env σ'.mem = memByte env σ.mem) (hsize : σ'.msize = σ.msize)
    (hcalled : σ'.called = true) (hrd : σ'.rd = none) (hm : Match env σ s) : Match env σ' s where
  stack := by rw [hm.stack, hstack]
  len := by
    have h1 := congrArg List.length hstack
    simp only [List.length_map] at h1
    rw [h1]; exact hm.len
  mem := by rw [hm.mem, hmem]
  size := by rw [hm.size, hsize]
  aligned := by rw [hsize]; exact hm.aligned
  store := by intro h; rw [hcalled] at h; cases h
  rd := by intro j h; rw [hrd] at h; cases h

theorem stackAtoms_eval (env : Env) (b depth : Nat) :
    (stackAtoms b depth).map (Expr.eval env) = (List.range depth).map fun j => env.obs (b + j) := by
  simp [stackAtoms, Expr.eval]

/-- **The links of an instance entry.** The cut's stack has `depth` words, the instance's
handed-in word `j` is the cut's word at depth `j`, the table's memory is the cut's, and the sizes
agree: then the cut's states are the instance's entry states. -/
theorem entry_link {env : Env} {σ : SymState} {b pc depth msize : Nat} {s : Frame.State}
    (hlen : σ.stack.length = depth)
    (hwords : ∀ j (hj : j < depth), env.obs (b + j) = (σ.stack[j]'(hlen ▸ hj)).eval env)
    (hmem : memByte env (segEntryAt b pc depth msize).mem = memByte env σ.mem)
    (hsize : msize = σ.msize) (hm : Match env σ s) :
    Match env (segEntryAt b pc depth msize) s := by
  refine link_match ?_ hmem hsize rfl rfl hm
  show (stackAtoms b depth).map (Expr.eval env) = _
  rw [stackAtoms_eval]
  apply List.ext_getElem
  · simp [hlen]
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact hwords j (by simpa using h1)

/-- **A chain of stages.** `Chain env σ t`: from `σ`, stages each lift to a cut that the next
stage's entry links to, and the last describes the run to the frame's end; `t` is the composed
tree. -/
inductive Chain (env : Env) : SymState → Tree → Prop
  /-- The last stage: its tree describes the run from its entry. -/
  | ends {σ : SymState} {t : Tree} (h : Cont env σ t) : Chain env σ t
  /-- A stage that stops at a cut (`st`), the cut linked to the next entry `σ'`. -/
  | cut {σ σ' : SymState} {st : Stuck} {k : Tree}
      (hpre : ∀ k, Cont env st.state k → Cont env σ (st.pre k))
      (hpc : σ'.pc = st.state.pc) (hlink : ∀ s, Match env st.state s → Match env σ' s)
      (rest : Chain env σ' k) : Chain env σ (st.pre k)

/-- **The chain describes the run from its first entry.** -/
theorem Chain.cont {env : Env} {σ : SymState} {t : Tree} (h : Chain env σ t) : Cont env σ t := by
  induction h with
  | ends h => exact h
  | cut hpre hpc hlink _ ih => exact hpre _ (Cont.of_match hpc hlink ih)

/-- **A frame as a chain of segment instances.** A chain whose first entry is the instance entry
of the block at pc 0 with an empty stack and memory describes the frame's run from its first
instruction (the frame statement of `CallTree`, `Cont env .entry t`). -/
theorem Chain.entry {env : Env} {b : Nat} {t : Tree} (h : Chain env (segEntryAt b 0 0 0) t) :
    Cont env .entry t := by
  refine Cont.of_match (σ' := segEntryAt b 0 0 0) rfl (fun s hm => ?_) h.cont
  exact link_match (σ := .entry) (σ' := segEntryAt b 0 0 0) (by simp [segEntryAt, stackAtoms, SymState.entry])
    (by simp [segEntryAt, SymState.entry]) rfl rfl rfl hm

/-- **A frame from its first instruction**, read off a chain: on every frame state at pc 0 with an
empty stack and empty memory, Jaune's run agrees with the composed tree read against the
recipient's storage at entry and any observations. -/
theorem Chain.run {ctx : CallContext} {obs : Nat → U256} {rd : Nat → Bytes} {b : Nat} {t : Tree}
    (s : Frame.State)
    (h : Chain { ctx, store := storeOf ctx s, obs, rd } (segEntryAt b 0 0 0) t)
    (hs : s.machine.stack = []) (hm : s.machine.memory = .empty) :
    (Res.of (Frame.run ⟨0, ctx, s⟩)).Agrees (t.run { ctx, store := storeOf ctx s, obs, rd } (strip s)) :=
  h.entry s (match_entry _ s hs hm rfl)

end Dreggference.Evm.Seg
