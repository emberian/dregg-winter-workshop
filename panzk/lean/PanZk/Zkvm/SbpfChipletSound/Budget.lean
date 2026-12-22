-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.CallBook

/-!
# `PanZk.Zkvm.SbpfChipletSound.Budget`: a run under one budget is the run under any that covers its units

The execution book reads its compute budget from the arena, and no digest covers that word. `runRec_budget`:
a run of the word machine that ends having consumed `u` units ends in the same state under every budget of at
least `u`, so the budget a verifier has in mind is as good as the prover's.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfWordSem

set_option autoImplicit false

/-- `cfg` under the budget `b`. -/
abbrev withBudget (cfg : Cfg) (b : Word) : Cfg := { cfg with budget := b }

/-- `f` took `s` to `s'` within the budget of `cfg`, never giving units back, and does so under every budget
that covers `s'`. -/
def Charged (f : Cfg → SbpfWordSem.St → Option SbpfWordSem.St) (cfg : Cfg) (s s' : SbpfWordSem.St) : Prop :=
  s.cu.toNat ≤ s'.cu.toNat ∧ s'.cu.toNat ≤ cfg.budget.toNat ∧
    ∀ b : Word, s'.cu.toNat ≤ b.toNat → f (withBudget cfg b) s = some s'

/-- A charge, then a continuation that leaves the units alone. -/
theorem charged_bind {cfg : Cfg} {s s' : SbpfWordSem.St} {cost : Word} {g : SbpfWordSem.St → Option SbpfWordSem.St}
    (hg : ∀ s1 s2, g s1 = some s2 → s2.cu = s1.cu) (h : (consume cfg s cost).bind g = some s') :
    Charged (fun c t => (consume c t cost).bind g) cfg s s' := by
  obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  unfold consume at h1
  split at h1
  · rename_i hle
    obtain rfl := Option.some.inj h1
    have hcu := hg _ _ h2
    have hb := cfg.budget.isLt
    have hn : s'.cu.toNat = s.cu.toNat + cost.toNat := by
      rw [hcu]
      show (s.cu + cost).toNat = _
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, by omega, fun b hb => ?_⟩
    dsimp only
    unfold consume
    simp only [show s.cu.toNat + cost.toNat ≤ b.toNat by omega, ↓reduceIte, Option.bind_some]
    exact h2
  · cases h1

theorem ret0_cu {s s' : SbpfWordSem.St} {r : Word} (h : ret0 s r = some s') : s'.cu = s.cu := by
  obtain rfl := Option.some.inj h; rfl

theorem ret0_mem_cu {s s' : SbpfWordSem.St} {r : Word} {m : Bytes} (h : ret0 { s with mem := m } r = some s') :
    s'.cu = s.cu := by
  obtain rfl := Option.some.inj h; rfl

theorem writeAll_budget (cfg : Cfg) (b : Word) : ∀ (cs : List Chunk) (m : Bytes),
    writeAll (withBudget cfg b) m cs = writeAll cfg m cs
  | [], _ => rfl
  | c :: cs, m => by
    show (writeSlice cfg m c.1 c.2).bind (fun m => writeAll (withBudget cfg b) m cs) = _
    simp only [writeAll_budget cfg b cs]
    rfl

/-- The syscalls the regions serve. -/
theorem served_charged {cfg : Cfg} {sc : SysCfg} {ro : Bytes} {h : BitVec 32} {s s' : SbpfWordSem.St}
    (hs : servedSys cfg sc ro h s = some s') : Charged (fun c => servedSys c sc ro h) cfg s s' := by
  by_cases hv : Served h
  case neg => simp [servedSys, hv] at hs
  have e : ∀ c : Cfg, servedSys c sc ro h = builtinSys c sc ro h := fun c => by
    funext t; simp only [servedSys, hv, ↓reduceIte]
  rw [e] at hs
  simp only [e]
  have copy : ∀ o : Bool, sysCopy cfg ro o s = some s' → Charged (fun c => sysCopy c ro o) cfg s s' := fun o hs => by
    refine charged_bind (fun s1 s2 h => ?_) hs
    rw [Option.ite_none_left_eq_some] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, h⟩ := h
    exact ret0_mem_cu h
  unfold Served at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [builtin_log64] at hs ⊢
    exact charged_bind (fun s1 s2 h => ret0_cu h) hs
  · simp only [builtin_logUnits] at hs ⊢
    exact charged_bind (fun s1 s2 h => ret0_cu h) hs
  · simp only [builtin_height] at hs ⊢
    exact charged_bind (fun s1 s2 h => ret0_cu h) hs
  · simp only [builtin_memcpy] at hs ⊢; exact copy _ hs
  · simp only [builtin_memmove] at hs ⊢; exact copy _ hs
  · simp only [builtin_memset] at hs ⊢
    refine charged_bind (fun s1 s2 h => ?_) hs
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    exact ret0_mem_cu h
  · simp only [builtin_memcmp] at hs ⊢
    refine charged_bind (fun s1 s2 h => ?_) hs
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    rw [Option.ite_none_right_eq_some] at h
    exact ret0_mem_cu h.2

/-- A recorded call. -/
theorem record_charged {cfg : Cfg} {ro : Bytes} {r : CallRecord} {s s' : SbpfWordSem.St}
    (hs : recordSys cfg ro r s = some s') : Charged (fun c => recordSys c ro r) cfg s s' := by
  unfold recordSys at hs
  split at hs
  case isFalse => cases hs
  rename_i hc
  obtain ⟨h1, h2, h3⟩ := charged_bind (fun s1 s2 h => by
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    exact ret0_mem_cu h) hs
  refine ⟨h1, h2, fun b hb => ?_⟩
  have hc' : argsOf s = r.args ∧ s.cu = r.spent ∧ r.reads.all (holds (withBudget cfg b) s.mem ro) = true := hc
  dsimp only
  unfold recordSys
  rw [ite_eq_left hc']
  simp only [writeAll_budget]
  exact h3 b hb

/-- The syscalls of one step. -/
theorem tape_charged {cfg : Cfg} {sc : SysCfg} {ro : Bytes} {o : Option CallRecord} {h : BitVec 32} {s s' : SbpfWordSem.St}
    (hs : tapeSys cfg ro isInvocation (servedSys cfg sc ro) o h s = some s') :
    Charged (fun c => tapeSys c ro isInvocation (servedSys c sc ro) o h) cfg s s' := by
  cases hi : isInvocation h with
  | false =>
    have e : ∀ c : Cfg, tapeSys c ro isInvocation (servedSys c sc ro) o h = servedSys c sc ro h := fun c => by
      funext t; unfold tapeSys; rw [hi]; rfl
    rw [e] at hs
    simp only [e]
    exact served_charged hs
  | true =>
    cases o with
    | none => unfold tapeSys at hs; rw [hi] at hs; exact absurd hs (by simp)
    | some r =>
      have e : ∀ c : Cfg, tapeSys c ro isInvocation (servedSys c sc ro) (some r) h =
          fun t => if r.hash = h then recordSys c ro r t else none := fun c => by
        funext t; unfold tapeSys; rw [hi]; rfl
      rw [e] at hs
      simp only [e]
      by_cases hr : r.hash = h
      · simp only [hr, ↓reduceIte] at hs ⊢; exact record_charged hs
      · simp only [hr, ↓reduceIte] at hs; exact absurd hs (by simp)

/-- **A syscall consumes units, and ends within the budget.** -/
theorem served_cu {cfg : Cfg} {sc : SysCfg} {ro : Bytes} {o : Option CallRecord} {h : BitVec 32} {s s' : SbpfWordSem.St}
    (hcu : s.cu.toNat + 1 < 2 ^ 32)
    (hs : SbpfWordSem.exec cfg ro (tapeSys cfg ro isInvocation (servedSys cfg sc ro) o) (.callSyscall h) s = some (.cont s')) :
    s.cu.toNat < s'.cu.toNat ∧ s'.cu.toNat ≤ cfg.budget.toNat := by
  obtain ⟨t, h1, h2⟩ := Option.map_eq_some_iff.1 (show (tapeSys cfg ro isInvocation (servedSys cfg sc ro) o h
    { s with cu := s.cu + 1#64, pc := s.pc + 1#64 }).map SbpfWordSem.Out.cont = _ from hs)
  obtain rfl : t = s' := by injection h2
  obtain ⟨g1, g2, _⟩ := tape_charged h1
  have h3 : (s.cu + 1#64).toNat = s.cu.toNat + 1 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp only [BitVec.toNat_ofNat]; omega)]; rfl
  have g1 : (s.cu + 1#64).toNat ≤ t.cu.toNat := g1
  exact ⟨by omega, g2⟩

/-- The state an instruction leaves. -/
def outSt : Out → SbpfWordSem.St
  | .cont s => s
  | .exit s => s

/-- An instruction that is not a syscall consumes one unit. -/
theorem exec_cu {cfg : Cfg} {ro : Bytes} {sys : Sys} {i : Insn} {s : SbpfWordSem.St} {out : Out}
    (hi : ∀ h, i ≠ .callSyscall h) (h : SbpfWordSem.exec cfg ro sys i s = some out) : (outSt out).cu = s.cu + 1#64 := by
  cases i with
  | callSyscall k => exact absurd rfl (hi k)
  | exit =>
    unfold SbpfWordSem.exec at h
    dsimp only at h
    split at h <;> (obtain rfl := Option.some.inj h; rfl)
  | callImm t =>
    unfold SbpfWordSem.exec at h
    dsimp only at h
    split at h
    · obtain rfl := Option.some.inj h; rfl
    · cases h
  | callReg r =>
    unfold SbpfWordSem.exec at h
    dsimp only at h
    split at h
    · obtain rfl := Option.some.inj h; rfl
    · cases h
  | endian | lddw | ja | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg =>
    obtain rfl := Option.some.inj h; rfl
  | _ =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl

/-- Nothing else in an instruction reads the budget. -/
theorem exec_budget (cfg : Cfg) (b : Word) (ro : Bytes) (sys sys' : Sys) {i : Insn} (s : SbpfWordSem.St)
    (hi : ∀ h, i ≠ .callSyscall h) :
    SbpfWordSem.exec (withBudget cfg b) ro sys i s = SbpfWordSem.exec cfg ro sys' i s := by
  cases i with
  | callSyscall k => exact absurd rfl (hi k)
  | _ => unfold SbpfWordSem.exec; rfl

/-- One step: units grow, and any budget that covers its end gives the same step. -/
theorem step_budget {cfg : Cfg} {sc : SysCfg} {ro : Bytes} {code : Word → Word} {o : Option CallRecord}
    {s : SbpfWordSem.St} {out : Out}
    (h : SbpfWordSem.step cfg code ro (tapeSys cfg ro isInvocation (servedSys cfg sc ro) o) s = some out) :
    s.cu.toNat < (outSt out).cu.toNat ∧ ∀ b : Word, (outSt out).cu.toNat ≤ b.toNat →
      SbpfWordSem.step (withBudget cfg b) code ro
        (tapeSys (withBudget cfg b) ro isInvocation (servedSys (withBudget cfg b) sc ro) o) s = some out := by
  unfold SbpfWordSem.step at h
  split at h
  case isFalse => cases h
  rename_i hc
  obtain ⟨i, hd, hx⟩ := Option.bind_eq_some_iff.1 h
  have h0 : s.cu.toNat < cfg.budget.toNat := hc.1
  have hb := cfg.budget.isLt
  have h1 : (s.cu + 1#64).toNat = s.cu.toNat + 1 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp only [BitVec.toNat_ofNat]; omega)]; rfl
  have key : s.cu.toNat < (outSt out).cu.toNat ∧ ∀ b : Word, (outSt out).cu.toNat ≤ b.toNat →
      SbpfWordSem.exec (withBudget cfg b) ro
        (tapeSys (withBudget cfg b) ro isInvocation (servedSys (withBudget cfg b) sc ro) o) i s = some out := by
    by_cases hi : ∃ k, i = .callSyscall k
    · obtain ⟨k, rfl⟩ := hi
      obtain ⟨t, h2, rfl⟩ := Option.map_eq_some_iff.1 (show (tapeSys cfg ro isInvocation (servedSys cfg sc ro) o k
        { s with cu := s.cu + 1#64, pc := s.pc + 1#64 }).map SbpfWordSem.Out.cont = _ from hx)
      obtain ⟨g1, _, g3⟩ := tape_charged h2
      dsimp only at g1 g3
      refine ⟨by show _ < t.cu.toNat; omega, fun b hb => ?_⟩
      show (tapeSys (withBudget cfg b) ro isInvocation (servedSys (withBudget cfg b) sc ro) o k
        { s with cu := s.cu + 1#64, pc := s.pc + 1#64 }).map SbpfWordSem.Out.cont = _
      rw [g3 b hb]; rfl
    · have hi : ∀ k, i ≠ .callSyscall k := fun k e => hi ⟨k, e⟩
      refine ⟨by rw [exec_cu hi hx, h1]; omega, fun b _ => ?_⟩
      rw [← hx]
      exact exec_budget cfg b ro _ _ s hi
  refine ⟨key.1, fun b hb => ?_⟩
  have hc' : s.cu < (withBudget cfg b).budget ∧ s.pc < (withBudget cfg b).numSlots :=
    ⟨show s.cu.toNat < b.toNat by have := key.1; omega, hc.2⟩
  unfold SbpfWordSem.step
  rw [ite_eq_left hc']
  show (decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64))).bind _ = _
  rw [hd]
  exact key.2 b hb

/-- **The budget only has to cover the units used.** -/
theorem runRec_budget {cfg : Cfg} {sc : SysCfg} {ro : Bytes} {code : Word → Word} {b : Word} :
    ∀ {fuel : Nat} {s s' : SbpfWordSem.St} {tape : List CallRecord},
      runRec cfg code ro isInvocation (servedSys cfg sc ro) fuel s tape = some s' → s'.cu.toNat ≤ b.toNat →
      runRec { cfg with budget := b } code ro isInvocation (servedSys { cfg with budget := b } sc ro) fuel s tape = some s' := by
  -- The units along the way are at most those at the end.
  have key : ∀ (fuel : Nat) (s s' : SbpfWordSem.St) (tape : List CallRecord),
      runRec cfg code ro isInvocation (servedSys cfg sc ro) fuel s tape = some s' → s'.cu.toNat ≤ b.toNat →
      s.cu.toNat < s'.cu.toNat ∧ runRec (withBudget cfg b) code ro isInvocation (servedSys (withBudget cfg b) sc ro) fuel s tape =
        some s' := by
    intro fuel
    induction fuel with
    | zero => intro s s' tape h; cases h
    | succ n ih =>
      intro s s' tape h hb
      unfold runRec at h ⊢
      cases hst : SbpfWordSem.step cfg code ro (tapeSys cfg ro isInvocation (servedSys cfg sc ro) tape.head?) s with
      | none => rw [hst] at h; cases h
      | some out =>
        rw [hst] at h
        obtain ⟨g1, g2⟩ := step_budget hst
        cases out with
        | cont t =>
          dsimp only at h
          obtain ⟨i1, i2⟩ := ih t s' _ h hb
          have g1 : s.cu.toNat < t.cu.toNat := g1
          rw [g2 b (show t.cu.toNat ≤ b.toNat by omega)]
          exact ⟨by omega, i2⟩
        | exit t =>
          dsimp only at h
          split at h
          case isFalse => cases h
          rename_i he
          obtain rfl := Option.some.inj h
          rw [g2 b hb]
          exact ⟨g1, by dsimp only; rw [ite_eq_left he]⟩
  intro fuel s s' tape h hb
  exact (key _ _ _ _ h hb).2

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.served_cu
  PanZk.Zkvm.SbpfChipletSound.runRec_budget
