-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Home
import SolanaLift.Vault.Posted
import SolanaLift.Vault.Settles

/-!
# The program's instructions, and which account the vault is

The instructions of the deployed program are its table, `handlers`: `vault_ran` says that a success of the file is one of them, so there is no other thing that a transaction can have the program do.
`vaultAt` says for each which of its accounts is the vault, and `the_table_is_whole` that none is left out: with a handler added to the program and not here, this file does not check.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Life Crossing

set_option autoImplicit false

/-! ## The table -/

/-- Which account the vault is, for each instruction; none where it takes none. -/
def vaultAt : List (Nat × Option Nat) := [
  (Life.opOpen, some 1), (Life.opDeposit, some 1), (Settle.opSettle, some 1), (Life.opClaim, some 0), (Life.opHandOff, some 0),
  (Settle.opCheckClose, none), (Settle.opFlows, some 1), (Settle.opCheckSettle, some 1),
  (Life.opFreeze, some 0), (Life.opReclaim, some 0), (Life.opEscape, some 1), (Life.opDepositClose, some 0), (Life.opPost, some 1), (Settle.opTakeCheck, none),
  (OrderFill.opFill, some 1), (OrderFill.opExpire, some 1), (SealedQueue.opSeal, some 1), (SealedQueue.opResolve, some 0),
  (Crossing.opTake, some 4), (Crossing.opSeal, some 3), (Crossing.opLand, some 1), (Crossing.opBack, none), (Crossing.opEscape, some 1), (Crossing.opReclaim, some 0),
  (Calls.opRead, some 0), (Calls.opMover, some 1), (Tokens.opFetch, some 3),
  (Stakers.opBond, some 1), (Stakers.opUnbond, some 1), (Stakers.opRelease, some 1), (Stakers.opSlash, some 0), (Stakers.opCertify, some 0), (Stakers.opShare, some 0), (Shown.opProgram, none)] ++
  Shown.handled.map fun x => (x.1, none)

/-- **Every instruction of the program is there, and no other.** -/
theorem the_table_is_whole : vaultAt.map (·.1) = handlers.map (·.1) := by decide

/-- The instructions that have a vault which was open before: all with a vault but `OPEN`. -/
def onVault : List (Nat × Nat) := vaultAt.filterMap fun (op, i) => if op = Life.opOpen then none else i.map (op, ·)

theorem onVault_there : ∀ x ∈ onVault, ∃ s, (x.1, s) ∈ handlers := by
  have : onVault.all (fun x => (handlers.map (·.1)).contains x.1) = true := by decide
  intro x hx
  have := List.all_eq_true.mp this x hx
  obtain ⟨y, hy, e⟩ := List.mem_map.1 (List.contains_iff_mem.1 this)
  exact ⟨y.2, by rw [← e]; exact hy⟩

/-- One instruction has its vault in one place. -/
theorem one_vault : ∀ x ∈ onVault, ∀ y ∈ onVault, x.1 = y.1 → x.2 = y.2 := by decide

/-- The runtime tells no other slot than this one. -/
def Tells (S : Runtime) (now : Nat) : Prop := ∀ t, Clock S t → t = now

/-- What is so of every port that this program's instructions lead to: its entries are of something, and what was shown of an account that holds for others is of accounts that came home. -/
abbrev Mine (P : Port) : Prop := Some_ P ∧ Crossing.Shown P

/-! ## How many accounts each asks for -/

theorem below {c m : Nat} {K : List Nat} (e : K.all (· < m) = true) (h : m ≤ c) : ∀ i ∈ K, i < c := fun i hi => Nat.lt_of_lt_of_le (of_decide_eq_true (List.all_eq_true.mp e i hi)) h

/-- Its notes come before the count. -/
theorem count_five {S : Runtime} (T : Tidy' S) {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (r : Crossing.reclaim.eval S statements (n + 1) 1 g = .ok g') : c = 5 := by
  obtain ⟨m, h1, r⟩ := Res.bind_ok r
  obtain ⟨u, h2, -⟩ := Res.bind_ok r
  have h : (Crossing.note Crossing.reclaimNotes ++ Crossing.reclaimTests).eval S statements (n + 1) 1 g = .ok u := by
    show Res.bind (Stm.evalWith S statements (Stm.eval S statements n) 1 (Crossing.note Crossing.reclaimNotes) g) _ = _
    rw [h1]; exact h2
  exact counted (r := 320) (N := 5) T.tidy (by decide +kernel) B h (by decide) (by decide +kernel)

/-- A landing asks for eight accounts, after its notes. -/
theorem land_count {S : Runtime} (T : Tidy' S) {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (r : Crossing.land.eval S statements (n + 1) 1 g = .ok g') : 6 ≤ c := by
  obtain ⟨m, h1, r⟩ := Res.bind_ok r
  obtain ⟨u, h2, -⟩ := Res.bind_ok r
  obtain ⟨v, h3, -⟩ := Res.bind_ok h2
  obtain ⟨x, y, e1, e2, ge⟩ := Test.held (must_ok (n := n) (d := 1) h3).1
  have K := foot_keeps T.tidy (n + 1) 1 (Crossing.note Crossing.landNotes) (Crossing.landNotes.map fun x => (x.1, 8)) (by decide +kernel) g m B.flat h1
  have few := B.walked.few
  rw [show (Test.mk .ge (at_ countAt) 8).a = at_ countAt from rfl, at_val, K.wd B.flat (by decide) (by decide), B.walked.count] at e1
  cases e1; cases e2
  have ge : (8 : UInt64) ≤ .ofNat c := by simpa [evalJcc64] using ge
  rw [UInt64.le_iff_toNat_le, lit_toNat (by omega)] at ge
  have : (8 : UInt64).toNat = 8 := rfl
  omega

/-- An account's way home asks for seven accounts before anything else. -/
theorem home_count {S : Runtime} {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (r : Crossing.escape.eval S statements (n + 1) 1 g = .ok g') : 7 ≤ c := by
  obtain ⟨m, h, -⟩ := Res.bind_ok r
  obtain ⟨x, y, e1, e2, ge⟩ := Test.held (must_ok h).1
  have few := B.walked.few
  have e1 : (at_ countAt).val g = some x := e1
  rw [at_val, B.walked.count] at e1
  cases e1; cases e2
  have ge : (7 : UInt64) ≤ .ofNat c := by simpa [evalJcc64] using ge
  rw [UInt64.le_iff_toNat_le, lit_toNat (by omega)] at ge
  exact ge

/-! ## Pieces of the text that are run by themselves -/

/-- Which of the two costs a byte has is not followed. -/
def rentJ : List Join := rent.branches.map fun s => { stm := s, outs := [heapAt perByteAt 8] }

/-- Of the hash of an account that is away, no more than that its digest is at `lanes`. -/
def markedJ (mark owner bytes len : E) : Join := { stm := marked mark owner bytes len, outs := [heapAt lanes 520], names := (List.range 4).map fun j => (0, lanes - heap + 8 * j) }
def sealedJ : List Join := markedJ (at_ xMark) (shell + lit (sf sOwner)) (shell + lit (sf sData)) (w8 shell aLen - lit sData) :: enqueueJ ++ rentJ


#assert_std_axioms the_table_is_whole count_five land_count home_count
end SolanaLift.Vault
