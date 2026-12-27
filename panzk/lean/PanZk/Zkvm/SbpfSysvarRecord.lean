-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.CallBook

/-!
# A question about the rent, answered by a record

A program that makes an account asks the runtime what rent is. The execution book computes no sysvar: `sol_get_rent_sysvar` and
`sol_get_sysvar` are answered by a record, as an invocation is (`isRecorded`), and what the record says is checked beside the proof. Here is
what is checked, and that it is enough. An instance has one sysvar, the rent, whose bytes are a constant of its configuration.

* `AnswersRent`: the record is what the runtime does for that question, with `rent` the rent sysvar's data. A question about another sysvar
  has no such record, so a program that asks for the clock has no run.
* `runRec_asks`: a run whose records are invocations and what the runtime does is a run of the machine that does it itself, and is given records of its
  invocations alone. `PanZk.Zkvm.SbpfAddressRecord.runRec_answers` has it for the rent and for addresses of programs.
-/

namespace PanZk.Zkvm.SbpfSysvarRecord

open PanZk.Zkvm.SbpfWordSem
open PanZk.Zkvm.SbpfChipletSound

set_option autoImplicit false

/-- The invocations among the recorded calls. -/
def isInvocation (h : BitVec 32) : Bool := decide (h = 0xa22b9c85#32) || decide (h = 0xd7449092#32)

/-- The questions about a sysvar. -/
def asksSysvar (h : BitVec 32) : Bool := decide (h = sysGetRent) || decide (h = sysGetSysvar)

/-- The questions for an address of a program (`PanZk.Zkvm.SbpfAddressRecord`). -/
def asksAddress (h : BitVec 32) : Bool := decide (h = sysCreateProgramAddress) || decide (h = sysTryFindProgramAddress)

/-- The recorded calls that are no invocations: the runtime answers them, and no program. -/
def asksRuntime (h : BitVec 32) : Bool := asksSysvar h || asksAddress h

theorem isRecorded_eq (h : BitVec 32) : isRecorded h = (isInvocation h || asksRuntime h) := rfl

/-- What `sol_get_rent_sysvar` does: 124 units, and the 17 bytes with seven zeros where `r1` says. -/
structure Whole (cfg : Cfg) (sc : SysCfg) (rent : ByteList) (r : CallRecord) : Prop where
  hash : r.hash = sysGetRent
  units : r.units = 124#64
  reads : r.reads = []
  writes : r.writes = [(r.args.getD 0 0#64, rent ++ List.replicate 7 0#8)]
  r0 : r.r0 = 0#64
  aligned : hostAligned cfg sc (r.args.getD 0 0#64) 24 8 = true
  out : sysvarOutOk sc (r.args.getD 0 0#64) = true

/-- What `sol_get_sysvar` does when `r1` is where the rent's id is: `100 + max(10, n / 250)` units, and `n` of its bytes from the
`offset` on, in `r4` and `r3`, where `r2` says. -/
structure Part (sc : SysCfg) (rent : ByteList) (r : CallRecord) : Prop where
  hash : r.hash = sysGetSysvar
  units : r.units = 100#64 + memOpCost (r.args.getD 3 0#64)
  reads : r.reads = [(r.args.getD 0 0#64, sysvarRentId)]
  inside : (r.args.getD 2 0#64).toNat + (r.args.getD 3 0#64).toNat ≤ rent.length
  some_ : 0 < (r.args.getD 3 0#64).toNat
  writes : r.writes = [(r.args.getD 1 0#64, (rent.drop (r.args.getD 2 0#64).toNat).take (r.args.getD 3 0#64).toNat)]
  r0 : r.r0 = 0#64
  out : sysvarOutOk sc (r.args.getD 1 0#64) = true

def AnswersRent (cfg : Cfg) (sc : SysCfg) (rent : ByteList) (r : CallRecord) : Prop := Whole cfg sc rent r ∨ Part sc rent r

/-- Replay the two rent ABIs against the recorded argument registers.
The memory checks themselves still run in `recordSys`. -/
def checkRent (cfg : Cfg) (sc : SysCfg) (rent : ByteList) (r : CallRecord) : Bool :=
  let addr := r.args.getD 0 0#64
  let dest := r.args.getD 1 0#64
  let off := (r.args.getD 2 0#64).toNat
  let n := r.args.getD 3 0#64
  if r.hash = sysGetRent then
    hostAligned cfg sc addr 24 8 && sysvarOutOk sc addr &&
      decide (r.units = 124#64 ∧ r.reads = [] ∧ r.writes = [(addr, rent ++ List.replicate 7 0#8)] ∧ r.r0 = 0#64)
  else
    sysvarOutOk sc dest &&
      decide (r.hash = sysGetSysvar ∧ 0 < n.toNat ∧ off + n.toNat ≤ rent.length ∧
        r.units = 100#64 + memOpCost n ∧ r.reads = [(addr, sysvarRentId)] ∧
        r.writes = [(dest, (rent.drop off).take n.toNat)] ∧ r.r0 = 0#64)

theorem checkRent_sound {cfg : Cfg} {sc : SysCfg} {rent : ByteList} {r : CallRecord}
    (ok : checkRent cfg sc rent r = true) : AnswersRent cfg sc rent r := by
  unfold checkRent at ok
  dsimp only at ok
  split at ok <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  · rename_i hash
    obtain ⟨⟨align, out⟩, cost, reads, writes, result⟩ := ok
    exact .inl ⟨hash, cost, reads, writes, result, align, out⟩
  · obtain ⟨out, hash, pos, inside, cost, reads, writes, result⟩ := ok
    exact .inr ⟨hash, cost, reads, inside, pos, writes, result, out⟩

/-- `base`, and the questions to the runtime as `ask` computes them. -/
def withRuntime (ask base : Sys) : Sys := fun h s => if asksRuntime h then ask h s else base h s

variable {cfg : Cfg} {sc : SysCfg} {ro : Bytes} {rent : ByteList}

theorem consume_parts {s s1 : St} {c : Word} (h : consume cfg s c = some s1) : s1 = { s with cu := s.cu + c } := by
  unfold consume at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- **An answer is what the runtime computes.** -/
theorem answer_is_builtin {r : CallRecord} {s s' : St} (a : AnswersRent cfg sc rent r) (table : sysvarFind sc.sysvars sysvarRentId = some rent)
    (size : rent.length = 17) (h : recordSys cfg ro r s = some s') : builtinSys cfg sc ro r.hash s = some s' := by
  unfold recordSys at h
  split at h
  case isFalse => cases h
  rename_i c
  obtain ⟨args, _, reads⟩ := c
  obtain ⟨s1, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨m, h2, h⟩ := Option.bind_eq_some_iff.1 h
  have mem1 : s1.mem = s.mem := by rw [consume_parts h1]
  rcases a with a | a
  · have a0 : r.args.getD 0 0#64 = s.regs 1 := by rw [← args]; rfl
    have e : builtinSys cfg sc ro r.hash s = sysTyped cfg sc sysvarRentId 17 24 124#64 s := by rw [a.hash]; rfl
    rw [e]
    unfold sysTyped
    rw [a.units] at h1
    rw [h1, Option.bind_some, ← a0, a.out, a.aligned]
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, table, Option.bind_some, size, ne_eq, not_true_eq_false]
    rw [a.writes, a.r0] at *
    simp only [writeAll, Option.bind_some] at h2
    rw [show 24 - 17 = 7 from rfl]
    obtain ⟨m', w, e'⟩ := Option.bind_eq_some_iff.1 h2
    cases e'
    rw [w]; exact h
  · have a0 : r.args.getD 0 0#64 = s.regs 1 := by rw [← args]; rfl
    have a1 : r.args.getD 1 0#64 = s.regs 2 := by rw [← args]; rfl
    have a2 : r.args.getD 2 0#64 = s.regs 3 := by rw [← args]; rfl
    have a3 : r.args.getD 3 0#64 = s.regs 4 := by rw [← args]; rfl
    have e : builtinSys cfg sc ro r.hash s = sysGetVar cfg sc ro s := by rw [a.hash]; rfl
    have u := a.units; have w := a.writes; have rd := a.reads; have i := a.inside; have o := a.out; have pos := a.some_
    rw [a0] at rd; rw [a1] at w o; rw [a2] at w i; rw [a3] at u w i pos
    rw [e]
    unfold sysGetVar
    rw [u] at h1
    rw [rd] at reads
    simp only [List.all_cons, List.all_nil, Bool.and_true] at reads
    have rd' : readSlice cfg s1.mem ro (s.regs 1) 32 = some sysvarRentId := by
      rw [mem1]; exact eq_of_beq reads
    have len : ((rent.drop (s.regs 3).toNat).take (s.regs 4).toNat).length = (s.regs 4).toNat := by
      rw [List.length_take, List.length_drop]; omega
    rw [w] at h2
    simp only [writeAll] at h2
    obtain ⟨m', w', e'⟩ := Option.bind_eq_some_iff.1 h2
    cases e'
    have can : canWrite cfg (s.regs 2) (s.regs 4).toNat = true := by
      unfold writeSlice at w'
      rw [len] at w'
      unfold canWrite
      split at w'
      · omega
      · split at w'
        · rename_i ok; rw [ok]; simp
        · cases w'
    rw [a.r0] at h
    simp only [h1, Option.bind_some, o, can, rd', table, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), w']
    exact h

/-- Whether the instruction is a syscall of a number that `rec` has. -/
def calls (rec : BitVec 32 → Bool) : Insn → Bool
  | .callSyscall h => rec h
  | _ => false

/-- A run whose records are invocations and what `ask` does is a run of the machine with `ask`, given records of its invocations alone. -/
theorem runRec_asks {code : Word → Word} {ask base : Sys} :
    ∀ (fuel : Nat) (s s' : St) (tape : List CallRecord),
      (∀ r ∈ tape, isInvocation r.hash = true ∨ ∀ t t', recordSys cfg ro r t = some t' → ask r.hash t = some t') →
      runRec cfg code ro isRecorded base fuel s tape = some s' →
      runRec cfg code ro isInvocation (withRuntime ask base) fuel s (tape.filter fun r => isInvocation r.hash) = some s'
  | 0, _, _, _, _, h => by cases h
  | n + 1, s, s', tape, good, h => by
    unfold runRec at h ⊢
    cases hst : step cfg code ro (tapeSys cfg ro isRecorded base tape.head?) s with
    | none => rw [hst] at h; cases h
    | some out =>
      rw [hst] at h
      -- The instruction, and what is left of the tape.
      have key : step cfg code ro (tapeSys cfg ro isInvocation (withRuntime ask base) (tape.filter fun r => isInvocation r.hash).head?) s = some out ∧
          (if atRecorded cfg code isInvocation s then (tape.filter fun r => isInvocation r.hash).tail else tape.filter fun r => isInvocation r.hash) =
            (if atRecorded cfg code isRecorded s then tape.tail else tape).filter fun r => isInvocation r.hash := by
        unfold step at hst ⊢
        split at hst
        case isFalse => cases hst
        rename_i hc
        rw [ite_eq_left hc]
        obtain ⟨i, hd, hx⟩ := Option.bind_eq_some_iff.1 hst
        rw [hd]
        have at_ : ∀ rec : BitVec 32 → Bool, atRecorded cfg code rec s = calls rec i := by
          intro rec; unfold atRecorded; rw [hd]
          cases i <;> rfl
        rw [at_, at_]
        cases i with
        | callSyscall k =>
          obtain ⟨t, h1, h2⟩ := Option.map_eq_some_iff.1 (show (tapeSys cfg ro isRecorded base tape.head? k _).map _ = _ from hx)
          suffices q : tapeSys cfg ro isInvocation (withRuntime ask base) (tape.filter fun r => isInvocation r.hash).head? k
                { s with cu := s.cu + 1#64, pc := s.pc + 1#64 } = some t ∧
              (if isInvocation k then (tape.filter fun r => isInvocation r.hash).tail else tape.filter fun r => isInvocation r.hash) =
                (if isRecorded k then tape.tail else tape).filter fun r => isInvocation r.hash from
            ⟨Option.map_eq_some_iff.2 ⟨t, q.1, h2⟩, q.2⟩
          unfold tapeSys at h1 ⊢
          by_cases rec : isRecorded k = true
          · rw [ite_eq_left rec] at h1 ⊢
            cases tape with
            | nil => cases h1
            | cons r rest =>
              simp only [List.head?_cons] at h1
              split at h1
              case isFalse => cases h1
              rename_i same
              subst same
              cases inv : isInvocation r.hash with
              | true =>
                simp only [List.filter_cons, inv, ↓reduceIte, List.head?_cons, List.tail_cons]
                exact ⟨h1, trivial⟩
              | false =>
                have asks : asksRuntime r.hash = true := by
                  rw [isRecorded_eq, inv, Bool.false_or] at rec; exact rec
                have ans := (good r List.mem_cons_self).resolve_left (by rw [inv]; decide)
                simp only [List.filter_cons, inv, Bool.false_eq_true, ↓reduceIte, List.tail_cons, and_true]
                unfold withRuntime
                rw [ite_eq_left asks]
                exact ans _ _ h1
          · have no : isInvocation k = false ∧ asksRuntime k = false := by
              rw [isRecorded_eq, Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true] at rec; exact rec
            rw [ite_eq_right rec] at h1 ⊢
            rw [no.1]
            simp only [Bool.false_eq_true, ↓reduceIte, and_true]
            unfold withRuntime
            rw [no.2]
            exact h1
        | _ => exact ⟨hx, rfl⟩
      rw [key.1]
      cases out with
      | cont t =>
        dsimp only at h ⊢
        rw [key.2]
        refine runRec_asks n t s' _ (fun r m => good r ?_) h
        split at m
        · exact List.mem_of_mem_tail m
        · exact m
      | exit t =>
        dsimp only at h ⊢
        cases tape with
        | nil => exact h
        | cons _ _ => cases h

end PanZk.Zkvm.SbpfSysvarRecord

#assert_std_axioms
  PanZk.Zkvm.SbpfSysvarRecord.answer_is_builtin
  PanZk.Zkvm.SbpfSysvarRecord.runRec_asks
