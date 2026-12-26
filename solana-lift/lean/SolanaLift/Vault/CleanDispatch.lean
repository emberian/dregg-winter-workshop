-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Clean
import SolanaLift.Vault.ProgramWorld

/-! # Which handler ran in the seven-instruction custody image

The account walk and dispatch are the ones in `Clean.main`. The result of a
handler is the result of the whole program once the handler's writes are
known to preserve the opcode word. -/

namespace SolanaLift.Vault.Clean
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

variable {S : Runtime} {g0 g g' m : GuestMem} {k op : Nat}

/-- A plain statement consults no function table. In particular, the same
account walk supplies `Vault.Walks` for both images. -/
theorem plain_table (fs fs' : List Stm) (n d : Nat) (s : Stm) (hp : s.plain = true) :
    s.eval S fs n d = s.eval S fs' n d := by
  induction n generalizing d s with
  | zero => rfl
  | succ n again =>
    change s.evalWith S fs (Stm.eval S fs n) d = s.evalWith S fs' (Stm.eval S fs' n) d
    induction s with
    | skip | refuse | st => funext g; rfl
    | call | sys | ask | raw => cases hp
    | seq a b ia ib | ite _ a b ia ib =>
      simp only [Stm.plain, Bool.and_eq_true] at hp
      funext g
      simp only [Stm.evalWith, ia hp.1, ib hp.2]
    | «unless» t s ih =>
      funext g
      simp only [Stm.evalWith, ih hp]
    | loop s t ih =>
      funext g
      simp only [Stm.evalWith, ih hp, again d (.loop s t) hp]

/-- The functions after the six fixed statements are exactly the dispatch table. -/
theorem handler_location (j : Nat) (x : Nat × Stm) (hx : handlers[j]? = some x) :
    statements[fCleanHandlers + (0 + j)]? = some x.2 := by
  unfold statements
  rw [List.getElem?_append_right (by change 6 ≤ 6 + (0 + j); omega),
    List.getElem?_map, show fCleanHandlers + (0 + j) -
      [main, roundF, permuteF fRound, absorbF fPermute, createF, exitMerkleRootF].length = j
      from by change 6 + (0 + j) - 6 = j; omega, hx]
  rfl

theorem main_began (F : Flat g0) (e : main.eval S statements k 0 g0 = .ok g') :
    ∃ n g c A L D l, Began g0 g c A L D l ∧ Walks S g0 g ∧ ∃ x ∈ handlers,
      wd g tagAt = some (.ofNat x.1) ∧ ∃ m, x.2.eval S statements (n + 1) 1 g = .ok m ∧
        (wd m tagAt = some (.ofNat x.1) → g' = m) := by
  cases k with
  | zero => cases e
  | succ n =>
    have r : (mainOf handlers fCleanHandlers).eval S statements (n + 1) 0 g0 = .ok g' := e
    have small : ∀ x ∈ handlers, x.1 < 256 := fun x hx =>
      of_decide_eq_true (List.all_eq_true.mp
        (show handlers.all (fun x => decide (x.1 < 256)) = true by decide +kernel) x hx)
    obtain ⟨m0, m1, tag, F1, h0, byte, K1, t, x, hx, rfl, m, r, fin⟩ :=
      table_runs handler_location clean_opcodes_nodup small F r
    cases n with
    | zero => cases r
    | succ n =>
      obtain ⟨c, A, L, D, l, K0, w⟩ := walked F h0
      have t0 : tagAt = heap + 1176 := rfl
      have wk : Walks S g0 m1 := by
        rw [plain_table statements Vault.statements _ _ accounts (by decide +kernel)] at h0
        exact ⟨n + 1, m0, _, h0, byte, K1, t⟩
      refine ⟨n, m1, c, A, L, D, l, ⟨F1, w.keeps K0.flat K1 ?_, K0.trans (K1.widen ?_)⟩,
        wk, x, hx, by rw [← at_val]; exact t, m, r, fun e => fin (by rw [at_val]; exact e)⟩
      · intro x hx; cases List.mem_singleton.1 hx; simp only [t0, heap, input]; omega
      · intro x hx; cases List.mem_singleton.1 hx
        exact ⟨_, List.mem_singleton_self _, by simp only [t0]; omega⟩

/-- A case split names the actual body and gives its successful evaluation
at depth one, with positive fuel. -/
inductive Dispatched (S : Runtime) (g m : GuestMem) : Nat → Prop where
  | initVault {n : Nat} (r : Clean.initVault.eval S statements (n + 1) 1 g = .ok m) :
      Dispatched S g m opInitVault
  | enqueue {n : Nat} (r : Clean.enqueue.eval S statements (n + 1) 1 g = .ok m) :
      Dispatched S g m opEnqueue
  | settle {n : Nat} (r : Clean.settle.eval S statements (n + 1) 1 g = .ok m) :
      Dispatched S g m opSettle
  | claimExit {n : Nat} (r : Clean.claimExit.eval S statements (n + 1) 1 g = .ok m) :
      Dispatched S g m opClaimExit
  | closeConsumedInbox {n : Nat} (r : Clean.closeConsumedInbox.eval S statements (n + 1) 1 g = .ok m) :
      Dispatched S g m opCloseConsumedInbox
  | reclaimUnconsumedInbox {n : Nat} (r : Clean.reclaimUnconsumedInbox.eval S statements (n + 1) 1 g = .ok m) :
      Dispatched S g m opReclaimUnconsumedInbox
  | escapeFrozen {n : Nat} (r : Clean.escapeFrozen.eval S statements (n + 1) 1 g = .ok m) :
      Dispatched S g m opEscapeFrozen

theorem main_dispatched (F : Flat g0) (e : main.eval S statements k 0 g0 = .ok g') :
    ∃ g c A L D l op m, Began g0 g c A L D l ∧ Walks S g0 g ∧ wd g tagAt = some (.ofNat op) ∧
      Dispatched S g m op ∧ (wd m tagAt = some (.ofNat op) → g' = m) := by
  obtain ⟨n, g, c, A, L, D, l, B, wk, x, hx, t, m, r, fin⟩ := main_began F e
  refine ⟨g, c, A, L, D, l, x.1, m, B, wk, t, ?_, fin⟩
  simp only [handlers, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .initVault r
  · exact .enqueue r
  · exact .settle r
  · exact .claimExit r
  · exact .closeConsumedInbox r
  · exact .reclaimUnconsumedInbox r
  · exact .escapeFrozen r

#assert_std_axioms plain_table handler_location main_began main_dispatched

end SolanaLift.Vault.Clean
