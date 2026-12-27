-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.CleanSite

/-!
# The invocations of the custody program are careful

`clean_careful`: a run of `vault_node.so` that went through names no account by two addresses in an invocation, gives every instruction data, and asks for nothing to be written that is executable (`Course.Careful`). Of the run it takes
what `CleanClosedWorld.VaultCourse` has, that the file is the emitted one among it, and of the token programs `Course.Tokens`.

The runtime that answers careful questions alone (`Course.guarded`) does what the proofs of the program ask of one. Under it the program comes to the same end (`Clean.main_same`), for the scan of its text found each invocation laid out, and
such a one is careful (`site_careful`). If the run had come to an invocation that is not, the machine would have stopped there under that runtime (`abort_prefix`), and it does not.
-/

namespace SolanaLift.Ran
open Trjitt Trjitt.Sbpf SolanaLift.Asm
open SolanaLift.Vault hiding bytesAt
open SolanaLift.Vault.CleanClosedWorld
open SolanaLift.Layout

set_option autoImplicit false

variable {c : Course} {out : Assembled}

theorem guarded_agrees (c : Course) (key : UInt32) (j : VmState) : replay c.guarded key j = .halt .syscallAbort j ∨ replay c.guarded key j = replay (flatAnswers c.runtime) key j := by
  have only (vs : List UInt64) : c.guarded key vs j.mem = none ∨ c.guarded key vs j.mem = flatAnswers c.runtime key vs j.mem := by
    unfold Course.guarded Runtime.where_
    split
    · exact .inl rfl
    · exact .inr rfl
  unfold replay handlerOf
  rcases only ((List.range ((arity key).getD 0)).map fun i => j.getReg (.ofNat (1 + i))) with a | a
  · rw [a]; exact .inl rfl
  · rw [a]; exact .inr rfl

theorem guarded_refuses {s : Svm.VmState} (no : ¬ c.CarefulAt (argsOf s 5) (guest s.mem)) (j : VmState) (same : SameVm j s) : replay c.guarded sysInvoke j = .halt .syscallAbort j := by
  unfold replay handlerOf
  rw [show arity sysInvoke = some 5 from rfl, Option.getD_some, args_same same (by decide), same.mem]
  have : c.guarded sysInvoke (argsOf s 5) (guest s.mem) = none := by
    unfold Course.guarded Runtime.where_
    rw [ite_eq_left ⟨rfl, no⟩]
  rw [this]

/-- Under the runtime that answers careful questions alone, the program comes to the end that it came to. -/
theorem guarded_run (fc : VaultCourse c out) (tk : c.Tokens) (ok : c.done.result = .ok ()) {k : Nat} {g : GuestMem} (e : Vault.Clean.main.eval (flatAnswers c.runtime) Vault.Clean.statements k 0 (guest c.start.mem) = .ok g) :
    ∃ k', Vault.Clean.main.eval c.guarded Vault.Clean.statements k' 0 (guest c.start.mem) = .ok g := by
  have o := fc.older
  obtain ⟨P, -, first, -, -⟩ := alike_reads fc.alike fc.file
  rw [← o.program] at P
  obtain ⟨one, buf, -⟩ := start_same c o P first fc.clean.units
  refine Vault.Clean.main_same (guarded_calls o fc.clean tk fc.hashed) (guarded_owners o fc.clean fc.hashed) (guarded_frames o fc.clean fc.hashed) (fun name ne => Runtime.where_other ne) (guest_flat one) (fun B wk few vs m m' site back => ?_) e
  have F := found c o fc.clean (flat_tidy c) one buf wk B
  have back' := flatAnswers_some back
  rw [c.runtime_other (by decide), runtime_invoke] at back'
  exact (Runtime.where_same (site_careful fc tk ok B F (by omega) site back')).trans back

/-- **The invocations of a run of `vault_node.so` that went through are careful.** -/
theorem clean_careful (fc : VaultCourse c out) (tk : c.Tokens) (ok : c.done.result = .ok ()) : c.Careful := by
  have one_ : ∀ s e, c.Comes sysInvoke s e → c.CarefulAt (argsOf s 5) (guest s.mem) := fun s e comes => by
    refine Classical.byContradiction fun no => ?_
    obtain ⟨last, end_, ran, zero, -⟩ := bpf_back fc.older.laid (show (Svm.bpfExecute (Svm.executeInstrN c.n c.env) c.env c.table c.instr c.cu c.rp false).result = .ok () from ok)
    obtain ⟨P, Wh, first, -, -⟩ := alike_reads fc.alike fc.file
    rw [← fc.older.program] at P Wh
    obtain ⟨one, -, vm, same, entry⟩ := start_same c fc.older P first fc.clean.units
    have sees : c.Sees c.ctx := ⟨_, _, rfl⟩
    obtain ⟨-, -, -, k, v, h, fin⟩ := run_back P Wh fc.older.lower (H := c.handler) (h := replay (flatAnswers c.runtime)) (J := c.Sees) one same sees fc.replays ran
    have run : Accepts out.prog (replay (flatAnswers c.runtime)) k vm v := ⟨h, (fin.reg 0 (by decide)).trans (UInt64.toNat_inj.mp zero)⟩
    have ev := Vault.Clean.clean_accepted fc.image (answers_handlerOf _ _) entry run
    rw [same.mem] at ev
    obtain ⟨k', e'⟩ := guarded_run fc tk ok ev
    obtain ⟨m, w, refused⟩ := abort_prefix (ctx := e) P Wh fc.older.lower fc.replays (guarded_agrees c) (guarded_refuses no) _ _ _ _ one same sees (fun _ _ _ a => a) comes
    rcases Vault.Clean.clean_taken fc.image (answers_handlerOf _ (fun _ _ => 0)) entry (by rw [same.mem]; exact e') m with ⟨_, h⟩ | ⟨_, ⟨h, -⟩, -⟩ <;> cases refused.symm.trans h
  exact ⟨fun s e _ _ cm _ => (one_ s e cm).distinct, fun s e _ _ cm _ => (one_ s e cm).spoken, fun s e s' e' callee U u cm went => (one_ s e cm).programs s e s' e' callee U u cm rfl rfl went, fc.hashed⟩

#assert_std_axioms clean_careful
end SolanaLift.Ran
