-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Sound
import SolanaLift.Surface.Build
import Trjitt.Lcnf.LowerToSbpf.Encode
import Trjitt.ElfWrite

/-!
# From a program to its ELF

`Program.compile` searches the hints, compiles and writes the file, and reads it back with trjitt's loader and verifier
under the runtime's configuration. `Program.compile_sound` and `Program.compile_only` are about the program that was read
back from these bytes.
-/

namespace SolanaLift.Surface
open Trjitt Trjitt.Sbpf

set_option autoImplicit false

structure Compiled where
  hints : Hints
  tree : A
  slots : List (Option Insn)
  elf : ByteArray
  image : LoadedElf
  prog : VerifiedProgram
  /-- What the search did, to read. -/
  note : String

/-- The file with these hints, when everything about it holds that the theorems need. -/
def Program.link (p : Program) (h : Hints) (note : String) (ro : ByteArray) : Except String Compiled :=
  if p.body.under p.vars then
    match ha : p.body.tree h p.vars with
    | none => .error "the hints do not fit the program"
    | some a => match a.text with
      | none => .error "a jump is too long"
      | some l =>
        let bare : VerifiedProgram :=
          { version := .v3, entryPc := 0, numSlots := l.length, insns := l.toArray, isLeader := #[], blocks := #[], pcToBlock := #[] }
        let elf := writeElf .v3 (Trjitt.Lcnf.encodeProgramText bare) ro 0
        match parseElf elf with
        | .error e => .error s!"load: {repr e}"
        | .ok image =>
          match verifyProgramWithConfig image.version image.text image.entryPc (AgaveConfig.forElf image) with
          | .error e => .error s!"verify: {repr e}"
          | .ok prog =>
            if prog.insns = l.toArray ∧ prog.numSlots = l.length ∧ prog.version = .v3 ∧ prog.entryPc = 0 ∧ prog.cfg.enableStackFrameGaps = false ∧
                image.rodata.data = ro.data then .ok ⟨h, a, l, elf, image, prog, note⟩
            else .error "the loaded program is not the one written"
  else .error "a variable is not below the program's bound"

/-- The compiler. `ro` is the program's read-only data, which it finds from address 0 on. -/
def Program.compile (p : Program) (ro : ByteArray := ⟨#[]⟩) : Except String Compiled :=
  match p.body.search p.vars with
  | .error e => .error s!"search: {e}"
  | .ok (h, note) => p.link h note ro

/-- What a program does with a memory. -/
def Program.meaning (p : Program) (R : Runtime) (N : Nat) (m : GuestMem) : Res := p.body.meaning R N m

theorem Program.link_ok {p : Program} {h : Hints} {note : String} {ro : ByteArray} {c : Compiled} (e : p.link h note ro = .ok c) :
    p.body.under p.vars = true ∧ p.body.tree c.hints p.vars = some c.tree ∧ c.tree.text = some c.slots ∧ Loaded c.prog c.slots ∧
      parseElf c.elf = .ok c.image ∧ verifyProgramWithConfig c.image.version c.image.text c.image.entryPc (AgaveConfig.forElf c.image) = .ok c.prog ∧
      c.image.rodata.data = ro.data := by
  unfold Program.link at e
  split at e
  · rename_i u
    split at e
    · cases e
    · rename_i a ha
      split at e
      · cases e
      · rename_i l hl
        simp only at e
        split at e
        · cases e
        · rename_i image hi
          split at e
          · cases e
          · rename_i prog hp
            split at e
            · rename_i q
              simp only [Except.ok.injEq] at e; subst e
              exact ⟨u, ha, hl, ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.2.1⟩, hi, hp, q.2.2.2.2.2⟩
            · cases e
  · cases e

theorem Program.compile_ok {p : Program} {ro : ByteArray} {c : Compiled} (e : p.compile ro = .ok c) : ∃ h note, p.link h note ro = .ok c := by
  unfold Program.compile at e
  split at e
  · cases e
  · exact ⟨_, _, e⟩

/-- **Soundness.** For every program that the compiler accepts, and every memory: the machine on the file that was written
ends as the program's meaning says, whatever units it has. -/
theorem Program.compile_sound {p : Program} {ro : ByteArray} {c : Compiled} (e : p.compile ro = .ok c) {h : SyscallHandler} {R : Runtime}
    (hS : Keeps R) (hA : Answers h R) {vm : VmState} {m : GuestMem} (b : Boot vm m) (n : Nat) :
    Outcome c.prog h vm c.hints.stack (c.tree.free = true) n (c.tree.cost n []) (p.meaning R n m) := by
  obtain ⟨_, _, e⟩ := Program.compile_ok e
  obtain ⟨u, ha, hl, L, _⟩ := Program.link_ok e
  exact S.compile_sound hS hA u ha hl L b n

/-- **What the file accepts, the program accepts**, with the same accounts. -/
theorem Program.compile_only {p : Program} {ro : ByteArray} {c : Compiled} (e : p.compile ro = .ok c) {h : SyscallHandler} {R : Runtime}
    (hS : Keeps R) (hA : Answers h R) {vm : VmState} {m : GuestMem} (b : Boot vm m) {k : Nat} {v : VmState}
    (r : runFuel c.prog h k vm = .halt .ok v) (z : v.getReg 0 = 0) :
    ∃ m', p.meaning R k m = .ok m' ∧ Alike v.mem m' ∧ (c.hints.stack = false → v.mem = m') := by
  obtain ⟨_, _, e⟩ := Program.compile_ok e
  obtain ⟨u, ha, hl, L, _⟩ := Program.link_ok e
  exact S.compile_only hS hA u ha hl L b r z

/-- **The file is the program**: trjitt's loader and verifier read it back from the bytes, with the read-only data. -/
theorem Program.compile_elf {p : Program} {ro : ByteArray} {c : Compiled} (e : p.compile ro = .ok c) :
    parseElf c.elf = .ok c.image ∧ verifyProgramWithConfig c.image.version c.image.text c.image.entryPc (AgaveConfig.forElf c.image) = .ok c.prog ∧
      c.image.rodata.data = ro.data := by
  obtain ⟨_, _, e⟩ := Program.compile_ok e
  obtain ⟨_, _, _, _, r⟩ := Program.link_ok e
  exact r

/-- A runtime that knows no function, which trjitt's default handler is: programs without calls need no other. -/
theorem no_calls : Keeps (fun _ _ _ => none) ∧ Answers defaultSyscallHandler fun _ _ _ => none :=
  ⟨fun _ _ _ _ _ _ h => (nomatch h), fun _ _ _ _ _ _ _ => ⟨.syscallAbort, _, rfl, by simp⟩⟩

#assert_std_axioms Program.compile_sound
#assert_std_axioms Program.compile_only
#assert_std_axioms Program.compile_elf

end SolanaLift.Surface
