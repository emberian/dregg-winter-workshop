-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.Clean
import SolanaLift.Ran.CleanCareful

/-!
# The memory contract of a recorded custody run

The runtime in `Event.past` answers invocations and return-data queries
from this course's SVM calls. The scan proves that the emitted image's
invocations are careful under replay. Here the resulting memory guarantees
hold for the original runtime, including the two extra token tags.
-/

namespace SolanaLift.Ran
open SolanaLift.Asm SolanaLift.Vault SolanaLift.Vault.CleanClosedWorld
open PanZk.Zkvm.SolanaSquared.Book (Dg Asked)

set_option autoImplicit false

theorem Course.invoke_recorded (c : Course) (vs g) :
    c.runtime sysInvoke vs g = c.recorded vs g := by
  rw [c.runtime_other (by decide), runtime_invoke]

/-- The program supplies the call-site conditions. The external token
programs supply account header preservation. The SVM supplies the write
bounds in guest memory, including both destinations of get_return_data. -/
theorem custody_calls {c : Course} {out : Assembled} (fc : VaultCourse c out)
    (tk : c.Tokens) (ok : c.done.result = .ok ()) : AccountScan.Calls c.runtime := by
  have careful := clean_careful fc tk ok
  refine ⟨c.tidy, system_does c fc.older fc.clean tk careful c.invoke_recorded, ?_, ?_⟩
  · intro g g' ix infos metas data n signers k t key a L w _ hi hk pr h1 h2 h3 ht tt each ran
    rw [c.invoke_recorded] at ran
    exact does_token fc.older fc.clean tk fc.hashed (careful.one ran) hi hk pr h1 h2 h3 ht
      (List.mem_append_right _ tt) each ran
  · intro g g' r _ ran
    exact (returned_keeps fc.older fc.clean fc.hashed ran).2

/-- Recover the successful course from the transaction that contributed
this event. Only the epoch rewards hash length is used from Fair.careful. -/
theorem History.custody_course {out : Assembled} {Q : Asked} {I : Svm.Pubkey} {Vs : Dg → Prop}
    {xs : List Event} {now : Nat} {B : Svm.Pubkey → Svm.Account}
    (h : History out Q I Vs xs now B) (built : Clean.build = .ok out)
    (own : I ≠ Svm.Pubkey.systemProgram) (apart : ¬ Ours Q I Vs Svm.Pubkey.sysvarInstructions) :
    ∀ x ∈ xs, VaultCourse x.course out ∧ x.course.Tokens ∧ x.course.done.result = .ok () := by
  induction h with
  | deployed => simp
  | between _ _ _ _ _ ih => exact ih
  | @transaction xs clock B _ env tx writable t cu fuel now l _ _ _ native loader ok log fair _ _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      have mem := List.mem_reverse.mp hc
      have story := (told_all loader own apart tx writable fuel 0 t cu l ⟨rfl, native⟩ log ok).1
      obtain ⟨_, set, done⟩ := story_mem story c mem
      have fc := fair c mem
      obtain ⟨_, _, _, _, _, big, _⟩ := bpf_back set.laid done
      have layout := older fc set big (Clean.clean_loaded built).version
      exact ⟨⟨built, layout, fc.clean, fc.file, fc.alike, fc.careful.hashed, fc.tokenSteady,
        fc.preflight, fc.returns, fc.clock.1, fc.rent.1⟩, fc.tokens, done⟩
    · exact ih x hx

#assert_std_axioms Course.invoke_recorded custody_calls History.custody_course
end SolanaLift.Ran

namespace SolanaLift.SolanaSquared.Whole
open SolanaLift.Vault SolanaLift.Vault.CleanClosedWorld Dsig.Piop

set_option autoImplicit false

variable {E ι M : Type} [LawfulIntegralDomain E] {d : Deployment E ι M} {r : Past_}

theorem CleanAssumes.course (a : CleanAssumes d) (hr : r ∈ d.setup.runs) :
    ∃ c : Ran.Course, r.runtime = c.runtime ∧ VaultCourse c d.setup.file ∧
      c.Tokens ∧ c.done.result = .ok () := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (show r ∈ d.history.map Ran.Event.past from hr)
  exact ⟨x.course, rfl, a.happened.custody_course a.emitted
    (fun e => a.program_ ((congrArg Ran.dgK e).trans Ran.dgK_zero))
    (fun h => h a.instructions) x hx⟩

/-- Every member of the history satisfies the full account scan contract. -/
theorem CleanAssumes.calls (a : CleanAssumes d) (hr : r ∈ d.setup.runs) :
    AccountScan.Calls r.runtime := by
  obtain ⟨c, eq, fc, tk, ok⟩ := a.course hr
  rw [eq]
  exact Ran.custody_calls fc tk ok

#assert_std_axioms CleanAssumes.course CleanAssumes.calls
end SolanaLift.SolanaSquared.Whole
