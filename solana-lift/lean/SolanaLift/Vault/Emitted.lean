-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Machine
import SolanaLift.Vault.StmRun
import SolanaLift.Vault.Program

/-!
# The file that is deployed

`build` is what `solana-lift-vault-handlers` writes. It is written when every expression has its registers and every jump its field, and the
bytes, read back by trjitt's loader and verifier, are the text of the functions (`assemble`). So `vault_accepted` is about the program in the file: whatever it is given, when it ends
with success, `main` has a meaning, which is the memory it ends with.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-- The file of the program of `fs`. -/
def buildOf (fs : List Stm) : Except String Assembled :=
  if fs.all Stm.ok && (codes fs).all fun c => c.len < 32767 then assemble (codes fs) ⟨#[]⟩
  else .error "an expression or a jump does not fit"

def build : Except String Assembled := buildOf statements

theorem assembled_loaded {fs : List Stm} {out : Assembled} (ok : fs.all Stm.ok = true) (short : (codes fs).all (fun c => c.len < 32767) = true)
    (h : assemble (codes fs) ⟨#[]⟩ = .ok out) : Loaded out.prog fs := by
  unfold assemble at h
  dsimp only at h
  split at h
  · cases h
  · rename_i image hi
    split at h
    · cases h
    · rename_i prog hp
      split at h
      · rename_i hc
        injection h with h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩ := hc
        obtain ⟨hcfg, hver⟩ := verify_cfg _ _ _ _ _ hp
        have iv : image.version = .v3 := hver.symm.trans h3
        refine ⟨h1, by rw [h2]; simp, h3, ?_, ?_, ok, short⟩
        · show prog.cfg.enableStackFrameGaps = false
          rw [hcfg]; simp [AgaveConfig.forElf, iv, Version.stackFrameGaps]
        · show prog.cfg.maxCallDepth = 64
          rw [hcfg]; rfl
      · cases h

theorem buildOf_loaded {fs : List Stm} {out : Assembled} (h : buildOf fs = .ok out) : Loaded out.prog fs := by
  unfold buildOf at h
  split at h
  · rename_i fit
    simp only [Bool.and_eq_true] at fit
    exact assembled_loaded fit.1 fit.2 h
  · cases h

theorem build_loaded {out : Assembled} (h : build = .ok out) : Loaded out.prog statements := buildOf_loaded h

/-- **What the deployed program accepts.** -/
theorem vault_accepted {out : Assembled} (b : build = .ok out) {h : SyscallHandler} {S : Runtime} (hS : Answers h S) {vm v : VmState} (V : Entry vm) {k : Nat}
    (e : runFuel out.prog h k vm = .halt .ok v) : main.eval S statements k 0 vm.mem = .ok v.mem :=
  accepted (build_loaded b) hS rfl V e

theorem vault_taken {out : Assembled} (b : build = .ok out) {h : SyscallHandler} {S : Runtime} (hS : Answers h S) {vm : VmState} (V : Entry vm) {n : Nat} {g : GuestMem}
    (e : main.eval S statements n 0 vm.mem = .ok g) (k : Nat) :
    (∃ v, runFuel out.prog h k vm = .halt .outOfCompute v) ∨ ∃ v, runFuel out.prog h k vm = .halt .ok v ∧ v.mem = g :=
  taken (build_loaded b) hS rfl V e k

#assert_std_axioms vault_accepted vault_taken

end SolanaLift.Vault
