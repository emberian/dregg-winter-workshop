-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Same

/-!
# A program that goes through touched nothing outside what it was given

In Solana's present layout an account's data is a region of memory of its own, as long as the data (`Svm.Serialized.inputRegions`), and an address outside every region ends the run. So of an instruction that succeeded, each byte that one of the
program's own instructions read or wrote was in a region: one of an account, with the length that the account's data had then, or the program's stack, heap or constants, or the runtime's own part of the input (`accepted_inside`). That is so
of whatever program, and so of every handler of the vault, those that are written as machine code among them. What the runtime's functions read for a program goes by the same `Memory.translate`, and is not said here.

In the older layout, on whose runs the vault's theorems are (`SolanaLift.Vault.ProgramWorld`), it is not so of whatever program (`the_layouts_differ`): there a handler has to ask how long an account is. A handler that did not would still
do no more than those theorems say, for they are about every run that goes through there, and what goes through today goes through there too (`instructions_today_are_the_older_ones`).
-/

namespace SolanaLift.Layout
open Svm

set_option autoImplicit false

/-- `n` bytes from `l` on are in its region. -/
def Holds_ (m : Memory) (l : Loc) (n : Nat) : Prop := l.off + n ≤ (m.bytes l.region).size

theorem translate_holds {c : MemCfg} {m : Memory} {va : U64} {n : Nat} {w : Bool} {l : Loc} (n0 : 0 < n) (h : m.translate c va n w = some l) : Holds_ m l n := by
  have flat_ : ∀ {rid : RegionId} {size off : Nat}, size ≤ (m.bytes rid).size → (if n ≤ size - min off size then some (⟨rid, off⟩ : Loc) else none) = some l → Holds_ m l n := by
    intro rid size off sz e
    split at e
    · cases e; unfold Holds_; dsimp only; omega
    · cases e
  have ro : ∀ {off : Nat}, (if n ≤ (if w = true then 0 else m.rodata.size) - min off (if w = true then 0 else m.rodata.size) then some (⟨.rodata, off⟩ : Loc) else none) = some l → Holds_ m l n :=
    fun e => flat_ (by split <;> simp [Memory.bytes]) e
  have un : ∀ {off : Nat}, (if n ≤ 0 - min off 0 then some (⟨.unmapped, off⟩ : Loc) else none) = some l → Holds_ m l n := fun e => flat_ (Nat.zero_le _) e
  unfold Memory.translate at h
  dsimp only at h
  split at h
  · split at h
    · exact ro h
    · exact un h
  · split at h
    · exact un h
    · exact ro h
  · split at h
    · split at h
      · cases h
      · exact flat_ (by simp [Memory.bytes]) h
    · exact flat_ (by simp [Memory.bytes]) h
  · exact flat_ (by simp [Memory.bytes]) h
  · split at h
    · cases h
    · rename_i r hr
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          unfold Holds_
          rw [bytes_input hr]; dsimp only; omega
  · exact un h

/-- The instruction that comes next in this state, if it is a load or a store, is one of bytes of a region. A store may make its account longer first, by what the runtime allows. -/
def Inside (p : Program) (t : VmState) : Prop := ∀ w i, p.text[t.pc]? = some w → decode p.version (RawInstr.ofWord w) = some i →
  match i with
  | .load sz _ src off => ∃ l, t.mem.translate p.memCfg (t.getReg src + sx16 off) sz.bytes false = some l ∧ Holds_ t.mem l sz.bytes
  | .store sz d off _ => ∃ l, (t.mem.growForWrite p.memCfg (t.getReg d + sx16 off) sz.bytes).translate p.memCfg (t.getReg d + sx16 off) sz.bytes true = some l ∧
      Holds_ (t.mem.growForWrite p.memCfg (t.getReg d + sx16 off) sz.bytes) l sz.bytes
  | _ => True

/-- `I` holds of each state that the run comes to. -/
def Along {τ : Type} (p : Program) (h : SyscallHandler τ) (I : VmState → Prop) : Nat → VmState → τ → Prop
  | 0, _, _ => True
  | n + 1, t, e => I t ∧ match step p t with
    | .next t' => Along p h I n t' e
    | .syscall k t' => match h k t' e with
      | ⟨.ok (), t'', e'⟩ => Along p h I n { t'' with cu := min t''.cu t'.cu } e'
      | _ => True
    | _ => True

theorem sz_pos (s : MemSz) : 0 < s.bytes := by cases s <;> decide

/-- A step that does not fault was one of bytes of a region. -/
theorem step_inside {p : Program} {t : VmState} (go : ∀ f s, step p t ≠ .fault f s) : Inside p t := by
  intro w i hw hi
  have e : ∃ cu, step p t = (exec p t.toMachine i).withCu t.toMachine cu := by
    unfold step at go ⊢
    cases hc : t.cu with
    | zero => rw [hc] at go; exact absurd rfl (go _ _)
    | succ cu => exact ⟨cu, by simp only [hw, hi]⟩
  obtain ⟨cu, e⟩ := e
  rw [e] at go
  cases i with
  | load sz d src off =>
    simp only [exec] at go
    cases h : t.mem.translate p.memCfg (t.getReg src + sx16 off) sz.bytes false with
    | none => rw [show t.toMachine.mem.translate p.memCfg (t.toMachine.getReg src + sx16 off) sz.bytes false = none from h] at go; exact absurd rfl (go _ _)
    | some l => exact ⟨l, h, translate_holds (sz_pos sz) h⟩
  | store sz d off src =>
    simp only [exec] at go
    cases h : (t.mem.growForWrite p.memCfg (t.getReg d + sx16 off) sz.bytes).translate p.memCfg (t.getReg d + sx16 off) sz.bytes true with
    | none =>
      rw [show (t.toMachine.mem.growForWrite p.memCfg (t.toMachine.getReg d + sx16 off) sz.bytes).translate p.memCfg (t.toMachine.getReg d + sx16 off) sz.bytes true = none from h] at go
      exact absurd rfl (go _ _)
    | some l => exact ⟨l, h, translate_holds (sz_pos sz) h⟩
  | _ => trivial

theorem run_inside {τ : Type} {p : Program} {h : SyscallHandler τ} : ∀ {n : Nat} {t : VmState} {e : τ}, (runFuel p h n t e).status = .ok () → Along p h (Inside p) n t e
  | 0, _, _, _ => trivial
  | n + 1, t, e, ok => by
    unfold runFuel at ok
    unfold Along
    cases hs : step p t with
    | next t' => rw [hs] at ok; exact ⟨step_inside (fun f s x => by rw [hs] at x; cases x), run_inside ok⟩
    | exit t' => exact ⟨step_inside (fun f s x => by rw [hs] at x; cases x), trivial⟩
    | fault f t' => rw [hs] at ok; cases ok
    | syscall k t' =>
      refine ⟨step_inside (fun f s x => by rw [hs] at x; cases x), ?_⟩
      rw [hs] at ok
      dsimp only at ok ⊢
      rcases hh : h k t' e with ⟨r, t'', e'⟩
      rw [hh] at ok
      cases r with
      | error x => trivial
      | ok u => exact run_inside ok

/-- **An instruction that a program carried out with success touched bytes of its regions alone**, from the state that it began in to its end. Where the runtime maps an account's data itself (`d.direct`), the region is that account's data and
as long. -/
theorem accepted_inside {invoke : Invoker} {env : ExecEnv} {t : TxnCtx} {instr : InstrInfo} {cu : Nat} {rp : ReadyProgram} (went : (bpfExecute invoke env t instr cu rp false).result = .ok ()) :
    ∃ sr, serializeParameters (.ofFeatures env.features) t instr false = .ok sr ∧
      Along rp.program (syscallHandler env.features rp.program.memCfg invoke) (Inside rp.program) (cu - heapCost env.heapSize + 1) (startVm env t instr (cu - heapCost env.heapSize) rp sr) (startCtx env t instr sr) ∧
      ∀ (k : Nat) (d : RegionDesc), sr.regions[k]? = some d → d.direct = true → ∀ j a, d.account = some j → t.instrAccount? instr j = some a → (startVm env t instr (cu - heapCost env.heapSize) rp sr).mem.bytes (.input k) = a.data := by
  unfold bpfExecute at went
  cases hs : serializeParameters (.ofFeatures env.features) t instr false with
  | error e => simp only [hs, Id.run] at went; cases went
  | ok sr =>
    refine ⟨sr, rfl, ?_, fun k d hd direct j a ha hj => ?_⟩
    · simp only [hs, Id.run, pure_bind] at went
      by_cases h1 : heapCost env.heapSize > cu
      · simp only [h1, ↓reduceIte] at went; cases went
      by_cases h2 : env.heapSize > heapMax
      · simp only [h1, h2, ↓reduceIte] at went; cases went
      simp only [h1, h2, ↓reduceIte] at went
      apply run_inside
      cases ho : (runFuel rp.program (syscallHandler env.features rp.program.memCfg invoke) (cu - heapCost env.heapSize + 1) (startVm env t instr (cu - heapCost env.heapSize) rp sr) (startCtx env t instr sr)).status with
      | ok u => rfl
      | error x =>
        exfalso
        have run_ : (run rp.program (syscallHandler env.features rp.program.memCfg invoke) (startVm env t instr (cu - heapCost env.heapSize) rp sr) (startCtx env t instr sr)).status = .error x := ho
        unfold startVm startCtx at run_
        rw [run_] at went
        cases x with
        | gap g => cases went
        | failed f =>
          dsimp only at went
          repeat' split at went
          all_goals cases went
    · have : (sr.inputRegions t instr)[k]? = some { vaddrOffset := d.vaddrOffset, data := a.data, addressSpaceReserved := d.addressSpaceReserved, writable := d.writable, hostBase := 0 } := by
        unfold Serialized.inputRegions
        rw [Array.getElem?_map, hd]
        simp [direct, ha, hj]
      exact bytes_input (m := (startVm env t instr (cu - heapCost env.heapSize) rp sr).mem) (i := k) this

#assert_std_axioms translate_holds run_inside accepted_inside
end SolanaLift.Layout
