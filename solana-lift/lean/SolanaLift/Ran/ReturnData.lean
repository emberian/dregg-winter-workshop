-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import SolanaLift.Ran.PlainCalls
import SolanaLift.Ran.InvokeStay

/-!
# Reading return data after a token invocation

The Token-2022 account-size query leaves its answer in the transaction's
return data. As for invocations, record what the specification answered in
this course. The result includes both the length in r0 and the guest memory.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Vault

set_option autoImplicit false

def returnDataKey : UInt32 := 0x5d2245e4

namespace Course
variable (c : Course)

def Returned (vs : List UInt64) (g : Sbpf.GuestMem) (a : UInt64 × Sbpf.GuestMem) : Prop :=
  ∃ s e s' e', c.Comes returnDataKey s e ∧ vs = argsOf s 3 ∧ g = guest s.mem ∧
    c.handler returnDataKey s e = ⟨.ok (), s', e'⟩ ∧ a = (s'.getReg 0, guest s'.mem)

/-- Like invocation stability, this is local to one course. It holds in
particular if the course asks for return data at most once. -/
def ReturnsStable : Prop := ∀ vs g a b, c.Returned vs g a → c.Returned vs g b → a = b

/-- When this course reaches at most one return-data call state, the handler
is applied to identical inputs. Both r0 and the guest memory are then fixed. -/
theorem returnsStable_of_one_call
    (once : ∀ s e t f, c.Comes returnDataKey s e → c.Comes returnDataKey t f → s = t ∧ e = f) :
    c.ReturnsStable := by
  rintro vs g a b ⟨s, e, u, i, hs, _, _, x, rfl⟩ ⟨t, f, v, j, ht, _, _, y, rfl⟩
  obtain ⟨rfl, rfl⟩ := once s e t f hs ht
  cases x.symm.trans y
  rfl

noncomputable def returned (vs : List UInt64) (g : Sbpf.GuestMem) : Option (UInt64 × Sbpf.GuestMem) :=
  open Classical in if h : ∃ a, c.Returned vs g a then some h.choose else none

/-- Recover the actual VM call, its arguments, memory and returned r0 from
the course lookup. This direction needs no uniqueness premise. -/
theorem returned_some {vs g a} (hit : c.returned vs g = some a) : c.Returned vs g a := by
  unfold returned at hit
  split at hit
  · rename_i h
    cases hit
    exact h.choose_spec
  · contradiction

theorem returned_is (h : c.ReturnsStable) {vs g a} (r : c.Returned vs g a) :
    c.returned vs g = some a := by
  unfold returned
  rw [dite_eq_left ⟨a, r⟩]
  exact congrArg some (h _ _ _ _ (Exists.choose_spec (⟨a, r⟩ : ∃ b, c.Returned vs g b)) r)

/-- A changed response length cannot be replayed as this call's answer. -/
#tooth wrong_return_length : ∀ {vs g a n m}, c.ReturnsStable → c.Returned vs g a →
    n ≠ a.1 → c.returned vs g ≠ some (n, m) := by
  intro vs g a n m stable read different wrong
  exact different (congrArg Prod.fst (Option.some.inj (wrong.symm.trans (c.returned_is stable read))))

end Course

open Svm

private def OtherRegs (s : Svm.VmState) (t : SysState) : Prop :=
  t.vm.pc = s.pc ∧ t.vm.frames = s.frames ∧ ∀ q : Svm.Reg, q.val ≠ 0 → t.vm.getReg q = s.getReg q

private theorem keep_others {α : Type} {s : Svm.VmState} {m : SysM α}
    (h : ∀ rg, Inv (Sys.Regs s.pc s.frames rg) m) : Inv (OtherRegs s) m := by
  refine ⟨fun t ht => ?_⟩
  have k := (h t.vm.reg).keep t ⟨ht.1, ht.2.1, rfl⟩
  refine ⟨k.1, k.2.1, fun q hq => ?_⟩
  simp only [Machine.getReg, k.2.2]
  exact ht.2.2 q hq

private theorem r0_others (s : Svm.VmState) (n : Nat) : Inv (OtherRegs s) (Sys.setR0 n) := by
  unfold Sys.setR0
  refine Inv.modify fun t h => ⟨h.1, h.2.1, fun q hq => ?_⟩
  change (t.vm.reg.set 0 (UInt64.ofNat n))[q.val]'q.isLt = _
  rw [Vector.getElem_set_ne _ _ (Ne.symm hq)]
  exact h.2.2 q hq

theorem key_getReturnData (f : Svm.FeatureSet) :
    Svm.syscallByKey f false returnDataKey = some "sol_get_return_data" := by
  unfold Svm.syscallByKey Svm.registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;>
    cases f.active .enable_get_epoch_stake_syscall <;> cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

/-- Even a zero-length destination returns the full data length. The copy
bound affects the two memory writes, never the value in r0. -/
theorem getReturnData_length {a n b i j : Nat} {σ τ : SysState}
    (ran : Cpi.exec (Sys.getReturnData a n b i j) σ = (.ok (), τ)) :
    τ.vm.getReg 0 = UInt64.ofNat σ.ctx.txn.returnData.data.size := by
  unfold Sys.getReturnData at ran
  step ran with u t₁ cost
  obtain ⟨_, rfl⟩ := charge_ok cost
  step ran with ctx t₂ read
  cases read
  dsimp only at ran
  split at ran
  · step ran with v t₃ more
    step ran with locs t₄ places
    split at ran
    · step ran with w t₅ copy
      step ran with x t₆ id
      cases ran
      simp [Machine.getReg, Machine.setReg]
    · cases ran
  · cases ran
    simp [Machine.getReg, Machine.setReg]

/-- The concrete course call determines both the recorded answer and the
transaction's full return length, irrespective of the requested slice. -/
theorem Course.returned_of_call {c : Course} {s s' : Svm.VmState} {e e' : Svm.InvokeCtx}
    (reached : c.Comes returnDataKey s e)
    (ok : c.handler returnDataKey s e = ⟨.ok (), s', e'⟩) :
    c.Returned (argsOf s 3) (guest s.mem) (UInt64.ofNat e.txn.returnData.data.size, guest s'.mem) ∧
      s'.getReg 0 = UInt64.ofNat e.txn.returnData.data.size := by
  have length : s'.getReg 0 = UInt64.ofNat e.txn.returnData.data.size := by
    unfold Course.handler at ok
    obtain ⟨_, ran⟩ := handler_ok (key_getReturnData _) rfl ok
    exact getReturnData_length (i := (s.getReg 4).toNat) (j := (s.getReg 5).toNat) ran
  exact ⟨⟨s, e, s', e', reached, rfl, rfl, ok, by rw [length]⟩, length⟩

/-- A changed length cannot be attributed to the successful runtime call. -/
#tooth wrong_runtime_length : ∀ {c : Course} {s s' : Svm.VmState} {e e' : Svm.InvokeCtx},
    c.Comes returnDataKey s e → s'.getReg 0 ≠ UInt64.ofNat e.txn.returnData.data.size →
    c.handler returnDataKey s e ≠ ⟨.ok (), s', e'⟩ := by
  intro c s s' e e' reached changed ok
  exact changed (Course.returned_of_call reached ok).2

theorem return_registers {c : Course} {s s' : Svm.VmState} {e e' : Svm.InvokeCtx}
    (ok : c.handler returnDataKey s e = ⟨.ok (), s', e'⟩) :
    s'.pc = s.pc ∧ s'.frames = s.frames ∧ ∀ q : Svm.Reg, q.val ≠ 0 → s'.getReg q = s.getReg q := by
  unfold Course.handler at ok
  obtain ⟨m, ran⟩ := handler_ok (key_getReturnData _) rfl ok
  have keeps : ∀ a b d i j, Inv (OtherRegs s) (Sys.getReturnData a b d i j) := by
    intros
    unfold Sys.getReturnData
    inv_auto [r0_others]
    all_goals apply keep_others; intro rg; inv_auto
  exact (keeps _ _ _ (s.getReg 4).toNat (s.getReg 5).toNat).keep_of_eq ran ⟨rfl, rfl, fun _ _ => rfl⟩

#assert_std_axioms getReturnData_length Course.returned_of_call wrong_runtime_length
  Course.returned_some Course.returnsStable_of_one_call Course.returned_is Course.wrong_return_length return_registers

end SolanaLift.Ran
