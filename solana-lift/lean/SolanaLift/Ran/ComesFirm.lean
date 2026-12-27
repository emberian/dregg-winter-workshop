-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.ExecutableKept
import SolanaLift.Vault.CleanClosedWorld

/-!
# No account becomes executable while the custody program runs

`comes_firm`: at every call of a run of `vault_node.so` that went through, the accounts are executable where those are that the run began with, and have the same owners there. The run invokes the System program, which sets no flag
(`system_left`), and the token programs, which are taken to set none (`Course.Tokens`); its other calls change no account.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm
open SolanaLift.Vault hiding bytesAt
open SolanaLift.Vault.CleanClosedWorld
open Svm Svm.Sys SolanaLift.Layout SolanaLift.Refine SolanaLift.Path

set_option autoImplicit false
attribute [local irreducible] near

/-- What is so at each call that a run comes to, when a call that it comes to and that comes back keeps it. -/
theorem comes_inv {σ : Type} {p : Svm.Program} {H : Svm.SyscallHandler σ} {J : σ → Prop} {atSite : UInt32 → Svm.VmState → σ → Prop} (L : Lower p.memCfg)
    (keep : ∀ key s e s' e', atSite key s e → One s.mem → J e → H key s e = ⟨.ok (), s', e'⟩ → One s'.mem ∧ J e') :
    ∀ (n : Nat) (s : Svm.VmState) (e : σ), One s.mem → J e → (∀ k t x, Meets p H (fun a b d => a = k ∧ b = t ∧ d = x) n s e → atSite k t x) →
      ∀ {key : UInt32} {t : Svm.VmState} {x : σ}, Meets p H (fun a b d => a = key ∧ b = t ∧ d = x) n s e → J x
  | 0, _, _, _, _, _, _, _, _, m => m.elim
  | n + 1, s, e, one, j, pre, key, t, x, m => by
    have lay := Cpi.step_layout p L.vas (S := s) rfl
    unfold Meets at m pre
    cases k : Svm.step p s with
    | fault f t => rw [k] at m; exact m.elim
    | exit t => rw [k] at m; exact m.elim
    | next t' =>
      rw [k] at m lay
      exact comes_inv L keep n t' e (one.of_shape lay) j (fun a b d mm => pre a b d (by rw [k]; exact mm)) m
    | syscall key' t' =>
      rw [k] at m lay
      have o := one.of_shape lay
      rcases m with ⟨-, -, rfl⟩ | m
      · exact j
      · rcases hh : H key' t' e with ⟨r, u, e'⟩
        rw [hh] at m
        cases r with
        | error r => exact m.elim
        | ok r =>
          have cm := pre key' t' e (by rw [k]; exact .inl ⟨rfl, rfl, rfl⟩)
          obtain ⟨o', j'⟩ := keep key' t' e u e' cm o j hh
          exact comes_inv L keep n { u with cu := min u.cu t'.cu } e' o' j' (fun a b d mm => pre a b d (by rw [k]; dsimp only; rw [hh]; exact .inr mm)) m

variable {c : Course} {out : Assembled}

theorem keeper_not_system : ¬ Keeper Pubkey.systemProgram := by unfold Keeper; decide

/-- What an invocation of the run left. -/
theorem invoked_firm (fc : VaultCourse c out) (tk : c.Tokens) (ok : c.done.result = .ok ()) {s s' : Svm.VmState} {e e' : InvokeCtx} (cm : c.Comes sysInvoke s e) (F : Firm c.table e.txn) (back : c.handler sysInvoke s e = ⟨.ok (), s', e'⟩) :
    Firm c.table e'.txn := by
  obtain ⟨ci, M, keys, callee, cas, U, u, m', B, left⟩ := came_left fc.older fc.clean (at_call fc.older fc.clean fc.hashed cm) back
  have FU := F.trans B.firm
  refine (FU.trans (?_ : Firm U (after c U callee u))).frame left
  have who := (fc.invocation ok cm (invoke_form rfl back) back (show CallsAt c.rp.program.memCfg .c s e callee U u from B.asks)).outside
  have prog := index_found B.asked.prepared.prog
  rw [show (seen c s e).ctx.txn.keys = c.table.keys from (at_call fc.older fc.clean fc.hashed cm).kept.1.keys] at prog
  have key : U.programKey? callee = some ci.programId := by unfold TxnCtx.programKey?; rw [B.keys]; exact prog
  unfold programAt at who
  rw [prog] at who
  dsimp only at who
  unfold Vault.Clean.outside at who
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at who
  rcases who with who | who
  · have sys : ci.programId = Pubkey.systemProgram := keyWords_injective (Eq.trans who (by decide +kernel))
    refine system_left (by rw [key, sys]) B.native (fun k x hx ex h => ?_) B.ok
    have b : k < c.table.accounts.size := by rw [← FU.size]; exact (Array.getElem?_eq_some_iff.1 hx).1
    have ht := Array.getElem?_eq_getElem b
    obtain ⟨a1, a2⟩ := FU.each k _ x ht hx
    have kp := fc.clean.sane.flagged k _ ht (a1.symm.trans ex)
    rw [← a2 (a1.symm.trans ex), h] at kp
    exact keeper_not_system kp
  · exact ⟨as_many, fun k x y h1 h2 => ⟨(tk s e callee U u _ cm B.asks key who B.ok k x y h1 h2).1, (tk s e callee U u _ cm B.asks key who B.ok k x y h1 h2).2.1⟩⟩

/-- **What is executable stays so, and nothing else becomes so**, up to every call that a run of the custody program comes to. -/
theorem comes_firm (fc : VaultCourse c out) (tk : c.Tokens) (ok : c.done.result = .ok ()) {key : UInt32} {s : Svm.VmState} {e : InvokeCtx} (cm : c.Comes key s e) : Firm c.table e.txn := by
  have o := fc.older
  have flat := (places o fc.clean).2.2
  refine (comes_inv (J := fun e => c.Sees e ∧ Firm c.table e.txn) (atSite := c.Comes) o.lower (fun key s e s' e' cm one j back => ?_) _ _ _ (start_one o) ⟨⟨_, _, rfl⟩, .refl _⟩ (fun _ _ _ m => m) cm).2
  obtain ⟨o1, s1, -⟩ := handler_one c o fc.hashed flat one j.1 back
  refine ⟨o1, s1, ?_⟩
  rcases fc.known cm with (rfl | rfl) | hu
  · exact invoked_firm fc tk ok cm j.2 back
  · unfold Course.handler at back
    obtain ⟨m, ran⟩ := handler_ok (key_getReturnData _) rfl back
    exact j.2.frame ((told_accounts e.txn.accounts _ _ _ (s.getReg 4).toNat (s.getReg 5).toNat).keep_of_eq ran (show _ = _ from rfl))
  · obtain ⟨n, ar⟩ : ∃ n, arity key = some n := by
      simp only [plainKeys, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨⟨h, t, rfl⟩, F⟩ := j
    obtain ⟨-, -, -, -, -, -, rd, he⟩ := plain_answers o ar hu c.recorded one (clock := c.clock) (rent := c.rent) fc.clock fc.rent back
    rw [he]
    exact F.frame rfl

#assert_std_axioms comes_inv invoked_firm comes_firm
end SolanaLift.Ran
