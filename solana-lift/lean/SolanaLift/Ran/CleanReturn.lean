-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.ReturnData
import SolanaLift.Ran.InvokeAt
import SolanaLift.Vault.CleanTag

/-! # What the account-size query can write

Follow both translated destinations of the SVM's return-data syscall.
The length of the answer need not equal the requested eight bytes. -/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm Refine Cpi
open SolanaLift.Vault hiding bytesAt
open SolanaLift.Vault.Clean (cRetBuf cRetProg)
open Svm (SysState)
open Cpi.Kept (ok_bind)

set_option autoImplicit false

variable {σ σ' : SysState}

private theorem return_places (l : Lower σ.memCfg) {a b : UInt64} {n : Nat} (nz : n ≠ 0)
    {ls : List (Option Svm.Loc)}
    (h : exec (Svm.Sys.translateMut [{ vaddr := a.toNat, align := 1, sz := n, isSlice := true },
      { vaddr := b.toNat, align := 1, sz := 32, isSlice := false }]) σ = (.ok ls, σ')) :
    σ' = σ ∧ ∃ j k, ls = [some j, some k] ∧ σ.vm.mem.translate σ.memCfg a n true = some j ∧
      σ.vm.mem.translate σ.memCfg b 32 true = some k := by
  unfold Svm.Sys.translateMut at h
  simp [nz] at h
  step h with u s₁ e1
  obtain rfl := Kept.touchSt_ok l.vas e1
  step h with u s₁ e1
  obtain rfl := Kept.touchSt_ok l.vas e1
  step h with q s₂ e2
  unfold Svm.Sys.sliceSt at e2
  past e2 with big
  rw [ite_eq_right nz] at e2
  step e2 with j s₃ e3
  cases e2
  obtain ⟨rfl, hj⟩ := Kept.st_ok l.vas e3
  step h with k s₂ e2
  obtain ⟨rfl, hk⟩ := Kept.st_ok l.vas e2
  dsimp only at h
  rw [UInt64.ofNat_toNat] at hj hk
  split at h
  · cases h
  · cases h
    exact ⟨rfl, j, k, rfl, hj, hk⟩

private theorem writes_same {a : Nat} {xs : List UInt8} {g m : Sbpf.GuestMem}
    (F : Flat g) (w : write xs (.ofNat a) g = some m)
    (bounds : a = cRetBuf ∧ xs.length ≤ 8 ∨ a = cRetProg ∧ xs.length = 32) :
    Vault.Clean.Tag.Same g m := by
  apply Vault.Clean.Tag.kept F (write_ok F w).1
  intro p hp x hx
  obtain rfl := List.mem_singleton.mp hx
  rcases bounds with ⟨rfl, le⟩ | ⟨rfl, eq⟩
  · have := (by decide +kernel : ∀ q ∈ Vault.Clean.Tag.words,
      q + 8 ≤ cRetBuf ∨ cRetBuf + 8 ≤ q) p hp
    change p + 8 ≤ cRetBuf ∨ cRetBuf + xs.length ≤ p
    omega
  · rw [eq]
    exact (by decide +kernel : ∀ q ∈ Vault.Clean.Tag.words,
      q + 8 ≤ cRetProg ∨ cRetProg + 32 ≤ q) p hp

private theorem returns_at (o : One σ.vm.mem) (l : Lower σ.memCfg) {v w : Nat}
    (h : exec (Svm.Sys.getReturnData (UInt64.ofNat cRetBuf).toNat 8 (UInt64.ofNat cRetProg).toNat v w) σ =
      (.ok (), σ')) : Vault.Clean.Tag.Same (guest σ.vm.mem) (guest σ'.vm.mem) := by
  unfold Svm.Sys.getReturnData at h
  step h with u s₁ e1
  obtain ⟨c, rfl⟩ := charge_ok e1
  step h with ctx s₂ e2
  cases e2
  dsimp only at h
  split at h
  · rename_i nz
    step h with u s₃ e3
    obtain ⟨c', rfl⟩ := charge_ok e3
    step h with ls s₄ e4
    obtain ⟨rfl, j, k, rfl, tj, tk⟩ :=
      return_places (σ := { σ with vm := { σ.vm with cu := c' } }) l nz e4
    let rd := σ.ctx.txn.returnData
    have sz : (rd.data.extract 0 (min rd.data.size 8)).size = min rd.data.size 8 := by
      simp [ByteArray.size_extract]
    obtain ⟨u, o', same⟩ := write_at o l tj sz (by omega)
    rw [← same] at tk
    obtain ⟨u', -, -⟩ := write_at o' l tk (Svm.Pubkey.size_eq rd.programId) (by decide)
    have f := writes_same (guest_flat o) u (.inl ⟨rfl, by rw [Array.length_toList]; exact Nat.le_trans (Nat.le_of_eq sz) (Nat.min_le_right _ _)⟩)
    have f' := writes_same f.1 u' (.inr ⟨rfl, by rw [Array.length_toList]; exact Svm.Pubkey.size_eq _⟩)
    cases h
    exact ⟨f'.1, fun p hp => (f'.2 p hp).trans (f.2 p hp)⟩
  · cases h
    exact ⟨guest_flat o, fun _ _ => rfl⟩

theorem returned_frame {c : Course} (o : c.Older) (l : c.Clean) (h : c.Hashed)
    {g m : Sbpf.GuestMem} {r : UInt64}
    (e : c.returned [.ofNat cRetBuf, 8, .ofNat cRetProg] g = some (r, m)) :
    Vault.Clean.Tag.Same g m := by
  unfold Course.returned at e
  split at e
  · rename_i came
    have ret := came.choose_spec
    rw [Option.some.inj e] at ret
    obtain ⟨s, ctx, s', ctx', cm, hv, rfl, went, eq⟩ := ret
    cases eq
    have at_ := at_call o l h cm
    unfold Course.handler at went
    obtain ⟨k, ran⟩ := handler_ok (key_getReturnData _) rfl went
    rw [args_take s (by decide)] at hv
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at hv
    rw [← hv.1, ← hv.2.1, ← hv.2.2.1] at ran
    exact returns_at (v := (s.getReg 4).toNat) (w := (s.getReg 5).toNat) (σ := {vm := s, ctx := ctx, memCfg := _}) at_.one o.lower ran
  · cases e

#assert_std_axioms returned_frame
end SolanaLift.Ran
