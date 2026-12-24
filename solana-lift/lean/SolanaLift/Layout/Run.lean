-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Keys
import Svm.Proof.ProgramSyscalls

/-!
# A run over the one buffer and over regions

`run_same`: from related states, with handlers that agree on what the program calls, the run over the regions ends at an address that is in none of them, or the run over the buffer ends the same way, in a related
state. The program has no gaps between the frames of its stack (sBPF v1 and later): in v0 `virtual_address_space_adjustments` moves those too, and a program can see its frame pointer.
-/

namespace SolanaLift.Layout
open Svm

set_option autoImplicit false

/-- The program as the older runtime has it. -/
def older (p : Program) : Program := { p with vasAdjust := false }

/-- The states of the machine, but for the input's layout. -/
structure VmSame (P : Plan) (s t : VmState) : Prop where
  reg : s.reg = t.reg
  pc : s.pc = t.pc
  frames : s.frames = t.frames
  cu : s.cu = t.cu
  mem : Cut P s.mem t.mem

/-- What a step of the machine keeps of the memories. -/
structure VmStep (s t s' t' : VmState) : Prop where
  delta : s'.mem.resizeDelta = s.mem.resizeDelta
  grown : Grown t.mem t'.mem

def FaultStrays : Fault → Prop
  | .accessViolation .. => True
  | .syscallError (.accessViolation ..) => True
  | _ => False

/-- The two machines after an instruction. -/
def After (P : Plan) (a : Memory) (m : Machine) (x y : ExecResult) : Prop :=
  match y with
  | .next m' => ∃ a', x = .next (m'.setMem a') ∧ Cut P a' m'.mem ∧ a'.resizeDelta = a.resizeDelta ∧ Grown m.mem m'.mem
  | .syscall k m' => x = .syscall k (m'.setMem a) ∧ m'.mem = m.mem
  | .exit m' => x = .exit (m'.setMem a) ∧ m'.mem = m.mem
  | .fault f => FaultStrays f ∨ x = .fault f

section
variable {P : Plan} {a : Memory} {m : Machine} {q : Program}

theorem push_same (g : q.version.stackFrameGaps = false) : pushFrame (older q) (m.setMem a) = (pushFrame q m).map (·.setMem a) := by
  have b : (older q).stackBump = q.stackBump := by simp only [older, Program.stackBump, Program.stackGaps, g, Bool.false_and]; rfl
  unfold pushFrame
  rw [b]
  by_cases h : m.frames.length + 1 ≥ maxCallDepth
  · rw [ite_eq_left (show (m.setMem a).frames.length + 1 ≥ maxCallDepth from h), ite_eq_left h]; rfl
  · rw [ite_eq_right (show ¬ (m.setMem a).frames.length + 1 ≥ maxCallDepth from h), ite_eq_right h]; rfl

theorem push_mem {p : Program} {m m' : Machine} (h : pushFrame p m = .ok m') : m'.mem = m.mem := by
  unfold pushFrame at h
  split at h
  · cases h
  · cases h; rfl

/-- An instruction that leaves the memory alone. -/
theorem After.plain (C : Cut P a m.mem) {x : ExecResult} {m' : Machine} (e : x = .next (m'.setMem a)) (h : m'.mem = m.mem) : After P a m x (.next m') := ⟨a, e, h ▸ C, rfl, h ▸ .refl _⟩

theorem After.stop (f : Fault) : After P a m (.fault f) (.fault f) := Or.inr rfl

theorem exec_same (g : q.version.stackFrameGaps = false) (C : Cut P a m.mem) (i : Svm.Instr) : After P a m (exec (older q) (m.setMem a) i) (exec q m i) := by
  have sx : ∀ (o : Operand), o.sx (m.setMem a) = o.sx m := fun o => by cases o <;> rfl
  have zx : ∀ (o : Operand), o.zx (m.setMem a) = o.zx m := fun o => by cases o <;> rfl
  have gr : ∀ r, (m.setMem a).getReg r = m.getReg r := fun _ => rfl
  have pc : (m.setMem a).pc = m.pc := rfl
  have fr : (m.setMem a).frames = m.frames := rfl
  have me : (m.setMem a).mem = a := rfl
  have ov : (older q).version = q.version := rfl
  have os : (older q).isSyscall = q.isSyscall := rfl
  have ot : (older q).text = q.text := rfl
  have oe : (older q).entryPc = q.entryPc := rfl
  have oc : (older q).isCalldest = q.isCalldest := rfl
  have oo : (older q).textOff = q.textOff := rfl
  have gp : (older q).memCfg.stackGaps = q.memCfg.stackGaps := by simp [older, Program.memCfg, Program.stackGaps, g]
  cases i with
  | alu w op d src =>
    simp only [exec, sx, gr, ov]
    cases aluEval q.version w op src.isImm (m.getReg d) (src.sx m) with
    | ok x => exact .plain C rfl rfl
    | error f => exact .stop f
  | neg w d => simp only [exec]; exact .plain C rfl rfl
  | pqr w op d src =>
    simp only [exec, sx, zx, gr]
    cases pqrEval w op (m.getReg d) (src.sx m) (src.zx m) with
    | ok x => exact .plain C rfl rfl
    | error f => exact .stop f
  | hor64 d imm => simp only [exec]; exact .plain C rfl rfl
  | lddw d lo =>
    simp only [exec, ot, pc]
    cases q.text[m.pc + 1]? with
    | none => exact .stop _
    | some x => exact .plain C rfl rfl
  | endian big d bits =>
    simp only [exec, gr]
    cases endianEval big bits (m.getReg d) with
    | ok x => exact .plain C rfl rfl
    | error f => exact .stop f
  | load sz d src off =>
    simp only [exec, gr, me]
    cases h : m.mem.translate q.memCfg (m.getReg src + sx16 off) sz.bytes false with
    | none => exact Or.inl trivial
    | some l =>
      obtain ⟨h1, h2⟩ := C.translate (c := (older q).memCfg) (c' := q.memCfg) rfl gp h
      rw [h1]
      dsimp only
      rw [C.load h2]
      exact .plain C rfl rfl
  | store sz d off src =>
    simp only [exec, gr, sx, me]
    rw [Cpi.growForWrite_flat (older q).memCfg rfl a]
    have C' := C.grow q.memCfg (m.getReg d + sx16 off) sz.bytes
    cases h : (m.mem.growForWrite q.memCfg (m.getReg d + sx16 off) sz.bytes).translate q.memCfg (m.getReg d + sx16 off) sz.bytes true with
    | none => exact Or.inl trivial
    | some l =>
      obtain ⟨h1, h2⟩ := C'.translate (c := (older q).memCfg) (c' := q.memCfg) rfl gp h
      rw [h1]
      have n0 : 0 < sz.bytes := by cases sz <;> decide
      refine ⟨_, rfl, C'.store n0 h2 _, ?_, (grown_grow _ _ _ _).trans (grown_set _ _ _ (by simp [storeLE64]) fun i x hi hx => ?_)⟩
      · show (Memory.setBytes _ _ _).resizeDelta = _
        cases (P.flat l).region <;> rfl
      · obtain ⟨r, hr, hw⟩ := Sim.translate_region h hi
        rw [hx] at hr; cases hr; exact hw rfl
  | ja off => simp only [exec]; exact .plain C rfl rfl
  | jmp w c d src off =>
    simp only [exec, sx, gr, pc]
    split <;> (split <;> exact .plain C rfl rfl)
  | call src imm =>
    have pushed : ∀ n, After P a m (match pushFrame (older q) (m.setMem a) with | .ok m' => .next (m'.setPc n) | .error f => .fault f) (match pushFrame q m with | .ok m' => .next (m'.setPc n) | .error f => .fault f) := fun n => by
      rw [push_same g]
      cases h : pushFrame q m with
      | error e => exact .stop e
      | ok m' => exact .plain C rfl (show m'.mem = m.mem from push_mem h)
    simp only [exec, ov, os, ot, oe, oc, pc]
    split
    · split
      · split
        · exact ⟨rfl, rfl⟩
        · exact .stop _
      · split
        · split
          · exact .stop _
          · exact pushed _
        · exact .stop _
    · split
      · exact ⟨rfl, rfl⟩
      · split
        · exact pushed _
        · split
          · exact .stop _
          · exact pushed _
  | callx d src imm =>
    simp only [exec, ov, ot, oo]
    rw [push_same g]
    cases h : pushFrame q m with
    | error e => exact .stop e
    | ok m' =>
      simp only [Except.map, gr, show ∀ r, (m'.setMem a).getReg r = m'.getReg r from fun _ => rfl]
      split
      · split
        · exact .stop _
        · exact .plain C rfl (show m'.mem = m.mem from push_mem h)
      · split
        · split
          · exact .stop _
          · exact .plain C rfl (show m'.mem = m.mem from push_mem h)
        · split
          · exact .stop _
          · exact .plain C rfl (show m'.mem = m.mem from push_mem h)
  | exit =>
    simp only [exec, fr]
    cases m.frames with
    | nil => exact ⟨rfl, rfl⟩
    | cons f rest => exact .plain C rfl rfl

/-- The two machines after a step. -/
def StepSame (P : Plan) (s t : VmState) (x y : StepResult) : Prop :=
  match y with
  | .next t' => ∃ s', x = .next s' ∧ VmSame P s' t' ∧ VmStep s t s' t'
  | .syscall k t' => ∃ s', x = .syscall k s' ∧ VmSame P s' t' ∧ VmStep s t s' t'
  | .exit t' => ∃ s', x = .exit s' ∧ VmSame P s' t' ∧ VmStep s t s' t'
  | .fault f t' => FaultStrays f ∨ ∃ s', x = .fault f s' ∧ VmSame P s' t'

theorem VmSame.machine {s t : VmState} (h : VmSame P s t) : s.toMachine = t.toMachine.setMem s.mem := by
  obtain ⟨⟨r, p, f, m⟩, c⟩ := s
  obtain ⟨⟨r', p', f', m'⟩, c'⟩ := t
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases h1; cases h2; cases h3; rfl

theorem step_same (g : q.version.stackFrameGaps = false) {s t : VmState} (h : VmSame P s t) : StepSame P s t (step (older q) s) (step q t) := by
  unfold step
  rw [h.cu]
  cases ht : t.cu with
  | zero => exact Or.inr ⟨s, rfl, h⟩
  | succ c =>
    dsimp only
    have same : VmSame P { s with cu := c } { t with cu := c } := { h with cu := rfl }
    rw [show (older q).text = q.text from rfl, h.pc]
    cases q.text[t.pc]? with
    | none => exact Or.inr ⟨_, rfl, same⟩
    | some w =>
      dsimp only
      rw [show (older q).version = q.version from rfl]
      cases decode q.version (RawInstr.ofWord w) with
      | none => exact Or.inr ⟨_, rfl, same⟩
      | some i =>
        dsimp only
        have k := exec_same g h.mem i
        rw [← h.machine] at k
        cases hy : exec q t.toMachine i with
        | next m' =>
          rw [hy] at k
          obtain ⟨a', e, C, d, G⟩ := k
          rw [e]
          exact ⟨{ m'.setMem a' with cu := c }, rfl, ⟨rfl, rfl, rfl, rfl, C⟩, d, G⟩
        | syscall key m' =>
          rw [hy] at k
          obtain ⟨e, C⟩ := k
          rw [e]
          exact ⟨{ m'.setMem s.mem with cu := c }, rfl, ⟨rfl, rfl, rfl, rfl, by show Cut P s.mem m'.mem; rw [C]; exact h.mem⟩, rfl, by show Grown t.mem m'.mem; rw [C]; exact .refl _⟩
        | exit m' =>
          rw [hy] at k
          obtain ⟨e, C⟩ := k
          rw [e]
          exact ⟨{ m'.setMem s.mem with cu := c }, rfl, ⟨rfl, rfl, rfl, rfl, by show Cut P s.mem m'.mem; rw [C]; exact h.mem⟩, rfl, by show Grown t.mem m'.mem; rw [C]; exact .refl _⟩
        | fault f =>
          rw [hy] at k
          rcases k with k | e
          · exact Or.inl k
          · rw [e]; exact Or.inr ⟨_, rfl, same⟩

/-! ## Runs -/

/-- A stop at an address that is in no region. -/
def StopStrays : Halt Fault → Prop
  | .failed f => FaultStrays f
  | .gap _ => False

/-- `y` over the regions strays, or `x` over the buffer is the same: it goes on, with `I` of the two worlds beside the machines, or it stops, for the same reason. -/
def Same {σ τ : Type} (P : Plan) (I : σ → τ → VmState → VmState → Prop) (x : Outcome σ) (y : Outcome τ) : Prop :=
  match y with
  | ⟨.ok (), t, e'⟩ => ∃ s e, x = ⟨.ok (), s, e⟩ ∧ VmSame P s t ∧ I e e' s t
  | ⟨.error h, t, _⟩ => StopStrays h ∨ ∃ s e, x = ⟨.error h, s, e⟩ ∧ VmSame P s t

/-- The run comes to a call of which `E` holds. -/
def Meets {τ : Type} (p : Program) (h : SyscallHandler τ) (E : U32 → VmState → τ → Prop) : Nat → VmState → τ → Prop
  | 0, _, _ => False
  | n + 1, t, e => match step p t with
    | .next t' => Meets p h E n t' e
    | .syscall k t' => E k t' e ∨ match h k t' e with
      | ⟨.ok (), t'', e'⟩ => Meets p h E n { t'' with cu := min t''.cu t'.cu } e'
      | _ => False
    | _ => False

/-- **A run over the regions is the run over the buffer**, or it strays, or it comes to a call that is left out (`E`). `I` is what is known beside the machines, which their steps keep. -/
theorem run_same {σ τ : Type} (g : q.version.stackFrameGaps = false) {I : σ → τ → VmState → VmState → Prop} {hs : SyscallHandler σ} {ht : SyscallHandler τ} {allow : U32 → Bool} {E : U32 → VmState → τ → Prop}
    (calls : q.callsOnly allow = true)
    (keep : ∀ {e e' s t s' t'}, I e e' s t → VmSame P s' t' → VmStep s t s' t' → I e e' s' t')
    (meter : ∀ {e e' s t} (n : Nat), I e e' s t → I e e' { s with cu := n } { t with cu := n })
    (H : ∀ k s t e e', allow k = true → VmSame P s t → I e e' s t → E k t e' ∨ Same P I (hs k s e) (ht k t e')) :
    ∀ (n : Nat) (s t : VmState) (e : σ) (e' : τ), VmSame P s t → I e e' s t → Meets q ht E n t e' ∨ Same P I (runFuel (older q) hs n s e) (runFuel q ht n t e')
  | 0, s, t, e, e', h, i => .inr (Or.inr ⟨_, _, rfl, { h with cu := rfl }⟩)
  | n + 1, s, t, e, e', h, i => by
    have k := step_same g h
    unfold runFuel Meets
    cases hy : step q t with
    | next t' =>
      rw [hy] at k
      obtain ⟨s', e1, v, st⟩ := k
      rw [e1]
      exact run_same (I := I) (E := E) g calls keep meter H n s' t' e e' v (keep i v st)
    | exit t' =>
      rw [hy] at k
      obtain ⟨s', e1, v, st⟩ := k
      rw [e1]
      exact .inr ⟨s', e, rfl, v, keep i v st⟩
    | fault f t' =>
      rw [hy] at k
      rcases k with k | ⟨s', e1, v⟩
      · exact .inr (Or.inl k)
      · rw [e1]; exact .inr (Or.inr ⟨s', e, rfl, v⟩)
    | syscall key t' =>
      have ok := Program.callsOnly_step calls hy
      rw [hy] at k
      obtain ⟨s', e1, v, st⟩ := k
      rw [e1]
      dsimp only
      rcases H key s' t' e e' ok v (keep i v st) with j | j
      · exact .inl (.inl j)
      · rcases hh : ht key t' e' with ⟨r, t'', e''⟩
        rw [hh] at j
        cases r with
        | error x =>
          rcases j with j | ⟨s'', e2, e3, v'⟩
          · exact .inr (Or.inl j)
          · rw [e3]; exact .inr (Or.inr ⟨_, _, rfl, { v' with cu := by show min _ _ = min _ _; rw [v'.cu, v.cu] }⟩)
        | ok u =>
          obtain ⟨s'', e2, e3, v', i'⟩ := j
          rw [e3]
          dsimp only
          rw [v'.cu, v.cu]
          exact (run_same (I := I) (E := E) (hs := hs) (ht := ht) g calls keep meter H n { s'' with cu := min t''.cu t'.cu } { t'' with cu := min t''.cu t'.cu } e2 e'' ⟨v'.reg, v'.pc, v'.frames, rfl, v'.mem⟩ (meter _ i')).imp .inr id

end
#assert_std_axioms run_same
end SolanaLift.Layout
