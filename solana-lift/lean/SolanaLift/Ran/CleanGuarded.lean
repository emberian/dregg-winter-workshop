-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.CleanFrames
import SolanaLift.Ran.CleanReturn
import SolanaLift.Ran.ExecutableKept
import SolanaLift.Vault.CleanAsks
import SolanaLift.Vault.CleanClosedWorld

/-!
# The runtime of a run, for careful questions alone

`Course.guarded` answers an invocation as the run did, when the question is a careful one (`CarefulAt`), and refuses any other. What the proofs of the custody program ask of a runtime holds of it (`guarded_calls`, `guarded_owners`,
`guarded_frames`), whatever the run asked besides.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm
open SolanaLift.Vault hiding bytesAt
open SolanaLift.Vault.CleanClosedWorld (flatAnswers flatAnswers_some)
open Svm Svm.Sys SolanaLift.Layout SolanaLift.Refine SolanaLift.Path

set_option autoImplicit false
attribute [local irreducible] near

variable {c : Course}

noncomputable def Course.guarded (c : Course) : Vault.Runtime := (flatAnswers c.runtime).where_ c.CarefulAt

theorem guarded_invoke {vs : List UInt64} {g : Sbpf.GuestMem} {x : UInt64 × Sbpf.GuestMem} (h : c.guarded sysInvoke vs g = some x) : c.recorded vs g = some x ∧ c.CarefulAt vs g := by
  obtain ⟨a, b⟩ := Runtime.where_some h
  refine ⟨?_, b rfl⟩
  have a := flatAnswers_some a
  rw [c.runtime_other (by decide)] at a
  rwa [runtime_invoke] at a

theorem flat_tidy (c : Course) : Tidy' (flatAnswers c.runtime) where
  tidy _ _ _ _ _ _ F out h := c.tidy.tidy _ _ _ _ _ _ F out (flatAnswers_some h)
  moves _ _ _ _ _ _ _ nm F h := c.tidy.moves _ _ _ _ _ _ _ nm F (flatAnswers_some h)
  slides _ _ _ _ _ _ F h := c.tidy.slides _ _ _ _ _ _ F (flatAnswers_some h)
  compares _ _ _ _ _ _ _ F h := c.tidy.compares _ _ _ _ _ _ _ F (flatAnswers_some h)
  points _ _ _ _ _ _ F h := c.tidy.points _ _ _ _ _ _ F (flatAnswers_some h)

theorem guarded_tidy (c : Course) : Tidy' c.guarded where
  tidy _ _ _ _ _ _ F out h := c.tidy.tidy _ _ _ _ _ _ F out (flatAnswers_some (Runtime.where_some h).1)
  moves _ _ _ _ _ _ _ nm F h := c.tidy.moves _ _ _ _ _ _ _ nm F (flatAnswers_some (Runtime.where_some h).1)
  slides _ _ _ _ _ _ F h := c.tidy.slides _ _ _ _ _ _ F (flatAnswers_some (Runtime.where_some h).1)
  compares _ _ _ _ _ _ _ F h := c.tidy.compares _ _ _ _ _ _ _ F (flatAnswers_some (Runtime.where_some h).1)
  points _ _ _ _ _ _ F h := c.tidy.points _ _ _ _ _ _ F (flatAnswers_some (Runtime.where_some h).1)

theorem guarded_returned {vs : List UInt64} {g : Sbpf.GuestMem} {x : UInt64 × Sbpf.GuestMem} (h : c.guarded returnDataKey vs g = some x) : c.returned vs g = some x := by
  have h := (flatAnswers_some (Runtime.where_some h).1)
  unfold Course.runtime at h
  rwa [ite_eq_left rfl] at h

theorem guarded_calls (o : c.Older) (l : c.Clean) (t : c.Tokens) (z : c.Hashed) : AccountScan.Calls c.guarded where
  tidy := guarded_tidy c
  system := careful_does c o l t z fun h => guarded_invoke h
  token := fun _ hi hk pr h1 h2 h3 ht tt each ran => does_token o l t z (guarded_invoke ran).2 hi hk pr h1 h2 h3 ht (List.mem_append_right _ tt) each (guarded_invoke ran).1
  result := fun _ h => (returned_keeps o l z (guarded_returned h)).2

theorem guarded_frames (o : c.Older) (l : c.Clean) (z : c.Hashed) : Vault.Clean.Frames c.guarded where
  tidy := guarded_tidy c
  invoke := fun F few h => recorded_frame o l z F few (guarded_invoke h).1
  result := fun _ h => returned_frame o l z (guarded_returned h)

/-- The owner in the caller's memory of an account that the callee found to be the System program's. -/
theorem system_owned {m : Memory} (one : One m) {p n : Nat} {y : Account} (A : Agrees m p n y) (own : y.owner = Pubkey.systemProgram) : ∀ j, j < 4 → wd (guest m) (p + (aOwner + 8 * j)) = some 0 := fun j hj => by
  have h := A.own.word one (k := 8 * j) (by rw [Pubkey.size_eq]; omega)
  rw [own, Nat.add_assoc] at h
  refine h.trans (congrArg some ?_)
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide +kernel

theorem guarded_owners (o : c.Older) (l : c.Clean) (z : c.Hashed) : AccountScan.OwnersPay c.guarded where
  transfer {g g' ix infos metas data a b signers k n} F hi T A B ap tg hn h n0 := by
    obtain ⟨rec, f⟩ := guarded_invoke h
    have iR : input = 0x400000000 := rfl
    obtain ⟨ci, callee, U, V, I, m, m', R⟩ := ready o l z (n := 2) f rec (points_two T A B) (by omega)
    obtain ⟨p, sz, hd⟩ := to_system R T
    have sz : ci.data.size = 12 := sz
    obtain ⟨u, -, ok, -⟩ := R.out
    obtain ⟨senv, T₁, s', ran, -, -, keys, same⟩ := system_ran (by rw [← p]; exact R.prog) R.native ok
    have go := run_transfer (by rw [R.data]; exact sz) (data_tag R hd tg (by omega)) ran
    rw [data_word R hd hn (by omega)] at go
    obtain ⟨x, hx, own⟩ := transfer_owner (by unfold TxnCtx.programKey?; rw [keys, ← p]; exact R.prog) (fun e => n0 (UInt64.toNat_inj.mp e)) go
    obtain ⟨-, no, -, y, hy, Ay, -⟩ := R.given_ 0 (by decide) ⟨0, by decide, rfl, rfl⟩
    rw [R.is.2.idx 0 (by decide), same _ no, hy] at hx
    cases hx
    rw [R.before]
    exact system_owned R.one (p := a) Ay own
  create {g g' ix infos metas data t p signers k n} F hi T A B ap tg hn h n0 := by
    obtain ⟨rec, f⟩ := guarded_invoke h
    have iR : input = 0x400000000 := rfl
    obtain ⟨ci, callee, U, V, I, m, m', R⟩ := ready o l z (n := 2) f rec (points_two T A B) (by omega)
    obtain ⟨pr, sz, hd⟩ := to_system R T
    have sz : ci.data.size = 52 := sz
    obtain ⟨u, -, ok, -⟩ := R.out
    obtain ⟨senv, T₁, s', ran, -, -, keys, same⟩ := system_ran (by rw [← pr]; exact R.prog) R.native ok
    obtain ⟨U₁, x, kk, -, -, -, bt, -, next⟩ := run_create (by rw [R.data]; exact sz) (data_tag R hd tg (by omega)) ran
    have nz : n.toNat ≠ 0 := fun e => n0 (UInt64.toNat_inj.mp e)
    rw [data_word R hd hn (by omega)] at next
    obtain ⟨-, -, go⟩ := next.resolve_left fun e => nz e.1
    obtain ⟨x, hx, own⟩ := transfer_owner (by unfold TxnCtx.programKey?; rw [bt.keys, keys, ← pr]; exact R.prog) nz go
    obtain ⟨-, no, -, y, hy, Ay, -⟩ := R.given_ 1 (by decide) ⟨1, by decide, rfl, rfl⟩
    have ne : I 1 ≠ I 0 := fun e => by
      have : t = p := ((R.is.2.same 1 0 (by decide) (by decide)).1 e).symm
      unfold Apart at ap; have : aData = 88 := rfl; omega
    rw [bt.rest _ (by rw [R.is.2.idx 0 (by decide), R.is.2.idx 1 (by decide)]; exact ne), R.is.2.idx 1 (by decide), same _ no, hy] at hx
    cases hx
    rw [R.before]
    exact system_owned R.one (p := p) Ay own

#assert_std_axioms guarded_calls guarded_frames guarded_owners
end SolanaLift.Ran
