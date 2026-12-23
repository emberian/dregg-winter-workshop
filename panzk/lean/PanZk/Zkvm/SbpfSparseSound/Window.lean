-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Budget

/-!
# `PanZk.Zkvm.SbpfSparseSound.Window`: a run that sees part of the read-only data is a run that sees all of it

The execution books read the read-only data's place and length from the run's configuration. `runRec_window`: a run of
the word machine to its `exit` under a configuration whose read-only region is a window of `cfg`'s ends in the
same state under `cfg`. Outside the window the smaller machine halts, so it never takes a step the larger one does not.
-/

namespace PanZk.Zkvm.SbpfSparseSound

open PanZk.Zkvm.SbpfWordSem
open PanZk.Zkvm.SbpfChipletSound

set_option autoImplicit false

/-- `cfg` with its read-only region at `va`, `len` bytes long. -/
abbrev withRo (cfg : Cfg) (va len : Word) : Cfg := { cfg with roVaddr := va, roLen := len }

/-- What lies in the region `(va, len)` lies in `cfg`'s read-only region. -/
def Inside (cfg : Cfg) (va len : Word) : Prop := ∀ a n, roOk (withRo cfg va len) a n = true → roOk cfg a n = true

/-- A window at byte `off` of a region below `2 ^ 33`. -/
theorem inside_of {cfg : Cfg} {va len : Word} {off : Nat} (hva : va = cfg.roVaddr + BitVec.ofNat 64 off)
    (hoff : off + len.toNat ≤ cfg.roLen.toNat) (hfit : cfg.roVaddr.toNat + cfg.roLen.toNat ≤ 2 ^ 33) : Inside cfg va len := by
  intro a n h
  have hv : va.toNat = cfg.roVaddr.toNat + off := by rw [hva, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha := a.isLt
  simp only [roOk, inRegion, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_sub] at h ⊢
  rw [hv] at h
  omega

theorem writeAll_withRo (cfg : Cfg) (va len : Word) : ∀ (cs : List Chunk) (m : Bytes), writeAll (withRo cfg va len) m cs = writeAll cfg m cs
  | [], _ => rfl
  | c :: cs, m => by
    unfold writeAll
    rw [show writeSlice (withRo cfg va len) m c.1 c.2 = writeSlice cfg m c.1 c.2 from rfl]
    exact congrArg _ (funext fun m => writeAll_withRo cfg va len cs m)

section
variable {cfg : Cfg} {va len : Word} (hin : Inside cfg va len) {ro : Bytes}
include hin

theorem readSlice_window {mem : Bytes} {a : Word} {n : Nat} {bs : ByteList}
    (h : readSlice (withRo cfg va len) mem ro a n = some bs) : readSlice cfg mem ro a n = some bs := by
  have hr : ramOk (withRo cfg va len) a n = ramOk cfg a n := rfl
  unfold readSlice at h ⊢
  rw [hr] at h
  split at h
  · rename_i h0; rw [ite_eq_left h0]; exact h
  · rename_i h0
    rw [ite_eq_right h0]
    split at h
    · rename_i h1; rw [ite_eq_left h1]; exact h
    · rename_i h1
      rw [ite_eq_right h1]
      split at h
      · rename_i h2; rw [ite_eq_left (hin _ _ h2)]; exact h
      · cases h

theorem load_window {mem : Bytes} {w : MemWidth} {a v : Word} (h : load (withRo cfg va len) mem ro w a = some v) :
    load cfg mem ro w a = some v := by
  have hr : ramOk (withRo cfg va len) a w.bytes = ramOk cfg a w.bytes := rfl
  unfold load at h ⊢
  rw [hr] at h
  split at h
  · rename_i h1; rw [ite_eq_left h1]; exact h
  · rename_i h1
    rw [ite_eq_right h1]
    split at h
    · rename_i h2; rw [ite_eq_left (hin _ _ h2)]; exact h
    · cases h

omit hin in
/-- A slice in writable memory has the same place in the host under both. -/
theorem hostAligned_window {sc : SysCfg} {a : Word} {n k : Nat} (hw : ramOk cfg a n = true) :
    hostAligned (withRo cfg va len) sc a n k = hostAligned cfg sc a n k := by
  have h1 : inStack (withRo cfg va len) a n = inStack cfg a n := rfl
  have h2 : stackOffset (withRo cfg va len) a = stackOffset cfg a := rfl
  have key : hostOffset (withRo cfg va len) sc a n = hostOffset cfg sc a n := by
    unfold ramOk at hw
    unfold hostOffset
    rw [h1, h2]
    cases e1 : inStack cfg a n
    · rw [e1] at hw
      cases e2 : inRegion inputBase cfg.inputLen.toNat a n
      · rw [e2] at hw
        have e3 : inRegion heapBase cfg.heapLen.toNat a n = true := by simpa using hw
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_left (show inRegion heapBase (withRo cfg va len).heapLen.toNat a n = true from e3), ite_eq_left e3]
      · rfl
    · rfl
  unfold hostAligned
  rw [key]

theorem served_window {sc : SysCfg} {h : BitVec 32} {s t : St} (hs : servedSys (withRo cfg va len) sc ro h s = some t) :
    servedSys cfg sc ro h s = some t := by
  unfold servedSys at hs ⊢
  split at hs
  · rename_i hk
    rw [ite_eq_left hk]
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs
    · exact hs
    · exact hs
    · rw [builtin_memcpy] at hs ⊢
      exact copy hs
    · rw [builtin_memmove] at hs ⊢
      exact copy hs
    · exact hs
    · rw [builtin_memcmp] at hs ⊢
      unfold sysCmp at hs ⊢
      dsimp only at hs ⊢
      obtain ⟨s1, h1, hs⟩ := Option.bind_eq_some_iff.1 hs
      obtain ⟨a, h2, hs⟩ := Option.bind_eq_some_iff.1 hs
      obtain ⟨b, h3, hs⟩ := Option.bind_eq_some_iff.1 hs
      obtain ⟨m, h4, hs⟩ := Option.bind_eq_some_iff.1 hs
      have hw : ramOk cfg (s.regs 4) 4 = true := by
        unfold writeSlice at h4
        have hl : (leBytes ((cmpDiff a b).setWidth 64) 4).length = 4 := by simp [leBytes]
        rw [hl, ite_eq_right (by decide)] at h4
        split at h4
        · assumption
        · cases h4
      rw [hostAligned_window hw] at hs
      refine Option.bind_eq_some_iff.2 ⟨s1, h1, Option.bind_eq_some_iff.2 ⟨a, readSlice_window hin h2,
        Option.bind_eq_some_iff.2 ⟨b, readSlice_window hin h3, Option.bind_eq_some_iff.2 ⟨m, h4, hs⟩⟩⟩⟩
  · cases hs
where
  copy {no : Bool} {s t : St} (hs : sysCopy (withRo cfg va len) ro no s = some t) : sysCopy cfg ro no s = some t := by
    unfold sysCopy at hs ⊢
    dsimp only at hs ⊢
    obtain ⟨s1, h1, hs⟩ := Option.bind_eq_some_iff.1 hs
    refine Option.bind_eq_some_iff.2 ⟨s1, h1, ?_⟩
    by_cases hno : no = true ∧ s.regs 3 ≠ 0#64 ∧
        (if s.regs 2 ≤ s.regs 1 then s.regs 1 - s.regs 2 else s.regs 2 - s.regs 1) < s.regs 3
    · rw [ite_eq_left hno] at hs; cases hs
    · rw [ite_eq_right hno] at hs ⊢
      obtain ⟨b, h2, hs⟩ := Option.bind_eq_some_iff.1 hs
      exact Option.bind_eq_some_iff.2 ⟨b, readSlice_window hin h2, hs⟩

theorem tapeSys_window {recorded : BitVec 32 → Bool} {sc : SysCfg} {next : Option CallRecord} {h : BitVec 32} {s t : St}
    (hs : tapeSys (withRo cfg va len) ro recorded (servedSys (withRo cfg va len) sc ro) next h s = some t) :
    tapeSys cfg ro recorded (servedSys cfg sc ro) next h s = some t := by
  unfold tapeSys at hs ⊢
  split at hs
  · rename_i hr
    rw [ite_eq_left hr]
    cases next with
    | none => cases hs
    | some r =>
      dsimp only at hs ⊢
      split at hs
      · rename_i he
        rw [ite_eq_left he]
        unfold recordSys at hs ⊢
        split at hs
        · rename_i hg
          obtain ⟨g1, g2, g3⟩ := hg
          have g3' : r.reads.all (holds cfg s.mem ro) = true := by
            rw [List.all_eq_true] at g3 ⊢
            intro c hc
            have := g3 c hc
            unfold holds at this ⊢
            rw [beq_iff_eq] at this ⊢
            exact readSlice_window hin this
          rw [ite_eq_left ⟨g1, g2, g3'⟩]
          simp only [writeAll_withRo] at hs
          exact hs
        · cases hs
      · cases hs
  · rename_i hr
    rw [ite_eq_right hr]
    exact served_window hin hs

theorem exec_window {sysW sys : Sys} (hsys : ∀ h s t, sysW h s = some t → sys h s = some t) {i : Insn} {s : St} {o : Out}
    (h : exec (withRo cfg va len) ro sysW i s = some o) : exec cfg ro sys i s = some o := by
  cases i with
  | ldx w dst src off =>
    obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.1 h
    exact Option.map_eq_some_iff.2 ⟨v, load_window hin h1, h2⟩
  | callSyscall k =>
    obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.1 h
    exact Option.map_eq_some_iff.2 ⟨v, hsys _ _ _ h1, h2⟩
  | _ => exact h

/-- **A run over a window is a run over the whole.** -/
theorem runRec_window {code : Word → Word} {recorded : BitVec 32 → Bool} {sc : SysCfg} : ∀ (fuel : Nat) (s t : St)
    (tape : List CallRecord),
    runRec (withRo cfg va len) code ro recorded (servedSys (withRo cfg va len) sc ro) fuel s tape = some t →
      runRec cfg code ro recorded (servedSys cfg sc ro) fuel s tape = some t
  | 0, _, _, _, h => by cases h
  | fuel + 1, s, t, tape, h => by
    unfold runRec at h ⊢
    have hstep : ∀ o, step (withRo cfg va len) code ro (tapeSys (withRo cfg va len) ro recorded (servedSys (withRo cfg va len) sc ro)
        tape.head?) s = some o → step cfg code ro (tapeSys cfg ro recorded (servedSys cfg sc ro) tape.head?) s = some o := by
      intro o ho
      unfold step at ho ⊢
      split at ho
      · rename_i hg
        rw [ite_eq_left (show s.cu < cfg.budget ∧ s.pc < cfg.numSlots from hg)]
        obtain ⟨i, h1, h2⟩ := Option.bind_eq_some_iff.1 ho
        exact Option.bind_eq_some_iff.2 ⟨i, h1, exec_window hin (fun _ _ _ => tapeSys_window hin) h2⟩
      · cases ho
    cases ho : step (withRo cfg va len) code ro (tapeSys (withRo cfg va len) ro recorded (servedSys (withRo cfg va len) sc ro)
        tape.head?) s with
    | none => rw [ho] at h; cases h
    | some o =>
      rw [ho] at h
      rw [hstep o ho]
      cases o with
      | exit s' => exact h
      | cont s' => exact runRec_window fuel s' t _ h

end

/-- A load, a copy or a comparison outside the window halts the machine that has only the window. -/
theorem tooth_unopened_rodata {cfg : Cfg} {va len a : Word} {mem ro : Bytes} {w : MemWidth}
    (hram : ramOk cfg a w.bytes = false) (hout : roOk (withRo cfg va len) a w.bytes = false) :
    load (withRo cfg va len) mem ro w a = none := by
  have hr : ramOk (withRo cfg va len) a w.bytes = false := hram
  unfold load
  rw [hr, hout]
  rfl

end PanZk.Zkvm.SbpfSparseSound

#assert_std_axioms
  PanZk.Zkvm.SbpfSparseSound.runRec_window
  PanZk.Zkvm.SbpfSparseSound.tooth_unopened_rodata
