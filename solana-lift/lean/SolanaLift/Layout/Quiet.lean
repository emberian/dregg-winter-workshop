-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Same
import SolanaLift.Cpi.Kept

/-!
# What an invocation reads before it does anything

`sol_invoke_signed_c` reads the instruction, the seeds and what the caller says of the accounts. That spends units and changes nothing else (`Quiet`), and over regions it reads what it reads over the one buffer (`Both`).
-/

namespace SolanaLift.Layout
open Svm Svm.Sys
open Cpi (exec)

set_option autoImplicit false

/-- The state with `c` units, the accounts `T` and the memory `M`: nothing else moves while a program is invoked. -/
def at_ (s : SysState) (c : Nat) (T : TxnCtx) (M : Memory) : SysState := { s with vm := { s.vm with cu := c, toMachine := s.vm.toMachine.setMem M }, ctx := { s.ctx with txn := T } }

theorem at_self (s : SysState) : at_ s s.vm.cu s.ctx.txn s.vm.mem = s := rfl

/-- A success spends units, and that is all. -/
def Quiet {α : Type} (x : SysM α) : Prop := ∀ s a s', exec x s = (.ok a, s') → s' = at_ s s'.vm.cu s.ctx.txn s.vm.mem

namespace Quiet
variable {α β γ : Type}

theorem refl {x : SysM α} (h : ∀ s a s', exec x s = (.ok a, s') → s' = s) : Quiet x := fun s a s' e => by rw [h s a s' e]; rfl
theorem pure (a : α) : Quiet (Pure.pure a : SysM α) := refl fun _ _ _ e => by cases e; rfl
theorem fail (e : SyscallErr) : Quiet (Sys.fail e : SysM α) := fun _ _ _ h => by cases h
theorem fail_bind (e : SyscallErr) (f : α → SysM β) : Quiet ((Sys.fail e : SysM α) >>= f) := fun _ _ _ h => by cases h
theorem throw_bind (e : Halt SyscallErr) (f : α → SysM β) : Quiet ((MonadExcept.throw e : SysM α) >>= f) := fun _ _ _ h => by cases h
theorem throw (e : Halt SyscallErr) : Quiet (MonadExcept.throw e : SysM α) := fun _ _ _ h => by cases h
theorem bind {x : SysM α} {f : α → SysM β} (h : Quiet x) (hf : ∀ a, Quiet (f a)) : Quiet (x >>= f) := fun s b s' e => by
  obtain ⟨a, s₁, e1, e2⟩ := Cpi.Kept.ok_bind e
  have h1 := h s a s₁ e1
  have h2 := hf a s₁ b s' e2
  rw [h1] at h2; exact h2
theorem ite {c : Prop} [Decidable c] {x y : SysM α} (h : Quiet x) (h' : Quiet y) : Quiet (if c then x else y) := by split <;> assumption
theorem get : Quiet (MonadStateOf.get : SysM SysState) := refl fun _ _ _ e => by cases e; rfl
theorem getCtx : Quiet Sys.getCtx := refl fun _ _ _ e => by cases e; rfl
theorem getMem : Quiet Sys.getMem := refl fun _ _ _ e => by cases e; rfl
theorem checkAlign : Quiet Sys.checkAlign := refl fun _ _ _ e => by cases e; rfl

theorem charge (n : Nat) : Quiet (Sys.charge n) := fun s a s' e => by
  unfold Sys.charge at e
  obtain ⟨s₀, s₁, e1, e2⟩ := Cpi.Kept.ok_bind e
  cases e1
  split at e2
  · obtain ⟨_, _, _, e4⟩ := Cpi.Kept.ok_bind e2; cases e4
  · cases e2; rfl

theorem ld (va al n : Nat) : Quiet (Sys.ld va al n) := refl fun s a s' e => Cpi.Kept.ld_ok e
theorem sliceLd (va al n : Nat) : Quiet (Sys.sliceLd va al n) := by
  unfold Sys.sliceLd
  exact ite (fail_bind _ _) (ite (pure _) (bind (ld _ _ _) fun _ => pure _))
theorem readBytes (l : Loc) (n : Nat) : Quiet (Sys.readBytes l n) := refl fun _ _ _ e => by cases e; rfl
theorem readSlice (l : Option Loc) (n : Nat) : Quiet (Sys.readSlice l n) := by cases l <;> first | exact pure _ | exact readBytes _ _

theorem forIn_list (xs : List γ) (init : β) (f : γ → β → SysM (ForInStep β)) (h : ∀ x b, Quiet (f x b)) : Quiet (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact pure init
  | cons x rest ih =>
    rw [List.forIn_cons]
    refine bind (h x init) fun r => ?_
    cases r with
    | done b => exact pure b
    | yield b => exact ih b

theorem forIn_range (r : Std.Legacy.Range) (init : β) (f : Nat → β → SysM (ForInStep β)) (h : ∀ x b, Quiet (f x b)) : Quiet (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact forIn_list _ _ _ h
theorem forIn_array (xs : Array γ) (init : β) (f : γ → β → SysM (ForInStep β)) (h : ∀ x b, Quiet (f x b)) : Quiet (forIn xs init f) := by
  rw [← Array.forIn_toList]; exact forIn_list _ _ _ h

theorem readSliceDescs (va cnt : Nat) (mx : Option (Nat × SyscallErr)) : Quiet (Sys.readSliceDescs va cnt mx) := by
  unfold Sys.readSliceDescs
  refine bind (sliceLd _ _ _) fun l => ?_
  have go := bind (readSlice l (cnt * SliceDesc.size)) fun raw => pure ((Array.range cnt).map fun i => SliceDesc.codec.readAt SliceDesc.size raw (i * SliceDesc.size))
  cases mx with
  | none => exact go
  | some p => exact ite (fail_bind _ _) go

theorem readDescBytes (d : SliceDesc) : Quiet (Sys.readDescBytes d) := bind (sliceLd _ _ _) fun _ => readSlice _ _
theorem pubkeyOf (b : ByteArray) : Quiet (Sys.pubkeyOf b) := by unfold Sys.pubkeyOf; split <;> first | exact pure _ | exact fail _
theorem readPubkey (l : Loc) : Quiet (Sys.readPubkey l) := bind (readBytes _ _) fun _ => pubkeyOf _

theorem translateInstruction (va : Nat) : Quiet (Sys.translateInstruction .c va) := by
  unfold Sys.translateInstruction
  refine bind (ld _ _ _) fun _ => bind (readBytes _ _) fun raw => ?_
  dsimp only
  have rest : ∀ (programId : Pubkey) (metasLoc dataLoc : Option Loc) (metas : Array CpiMeta) (n : Nat), Quiet (Sys.readSlice dataLoc n >>= fun d => Pure.pure ({ programId, metas, data := d } : CpiInstr)) := fun _ _ _ _ _ => bind (readSlice _ _) fun _ => pure _
  split
  · refine bind (ld _ _ _) fun _ => bind (readPubkey _) fun _ => ?_
    refine bind (sliceLd _ _ _) fun _ => bind (sliceLd _ _ _) fun _ => ite (fail_bind _ _) (ite (fail_bind _ _) ?_)
    refine bind (charge _) fun _ => bind (readSlice _ _) fun _ => bind (forIn_range _ _ _ fun _ _ => ?_) fun _ => bind (readSlice _ _) fun _ => pure _
    refine ite (fail_bind _ _) ?_
    split
    · exact bind (ld _ _ _) fun _ => bind (readPubkey _) fun _ => pure _
    · exact pure _
  · refine bind (pure _) fun _ => ?_
    refine bind (sliceLd _ _ _) fun _ => bind (sliceLd _ _ _) fun _ => ite (fail_bind _ _) (ite (fail_bind _ _) ?_)
    refine bind (charge _) fun _ => bind (readSlice _ _) fun _ => bind (forIn_range _ _ _ fun _ _ => ?_) fun _ => bind (readSlice _ _) fun _ => pure _
    refine ite (fail_bind _ _) ?_
    split
    · exact bind (ld _ _ _) fun _ => bind (readPubkey _) fun _ => pure _
    · exact pure _

theorem translateSigners (va n : Nat) (p : Pubkey) : Quiet (Sys.translateSigners va n p) := by
  unfold Sys.translateSigners
  refine ite (pure _) (bind (readSliceDescs _ _ _) fun _ => bind (forIn_array _ _ _ fun _ _ => ?_) fun _ => pure _)
  refine bind (readSliceDescs _ _ _) fun _ => bind (forIn_array _ _ _ fun _ _ => bind (readDescBytes _) fun _ => pure _) fun _ => ite (fail_bind _ _) ?_
  split
  · exact pure _
  · exact fail_bind _ _

end Quiet

namespace Alike
open Sim

theorem pubkeyOf {P : Plan} {s t : SysState} (b : ByteArray) : Sim P s t (Sys.pubkeyOf b) (Sys.pubkeyOf b) Eqv := by unfold Sys.pubkeyOf; split <;> first | exact same _ | exact fail _
theorem readPubkey {P : Plan} {s t : SysState} {l : Loc} {w : Bool} (g : Good P w 32 l t.vm.mem) : Sim P s t (Sys.readPubkey (P.flat l)) (Sys.readPubkey l) Eqv := then_ (readBytes g) fun _ _ _ _ => pubkeyOf _

/-- A product of which a slice can have the size did not overflow. -/
theorem unsat {a b : Nat} (h : satMul a b ≤ longMax) : satMul a b = a * b := by
  change min (a * b) (2 ^ 64 - 1) ≤ 2 ^ 63 - 1 at h
  show min (a * b) (2 ^ 64 - 1) = _
  omega

/-- **The instruction that the caller asks for is the same.** -/
theorem instruction {P : Plan} {s t : SysState} (va : Nat) : Sim P s t (Sys.translateInstruction .c va) (Sys.translateInstruction .c va) Eqv := by
  unfold Sys.translateInstruction
  refine bind (ld _ _ _ ⟨1, rfl⟩) fun _ _ _ _ _ g => ?_
  obtain ⟨rfl, g, -⟩ := g
  refine then_ (readBytes g) fun raw _ _ _ => ?_
  dsimp only
  split
  · refine bind (ld _ _ _ ⟨8, rfl⟩) fun _ _ _ _ _ g => ?_
    obtain ⟨rfl, g, -⟩ := g
    refine then_ (readPubkey g) fun _ _ _ _ => ?_
    refine bind (sliceLd _ _ _ ⟨1, rfl⟩) fun a b _ _ _ g1 => bind (sliceLd _ _ _ ⟨8, rfl⟩) fun a' b' _ _ st2 g2 => Sim.ite (fun _ => fail_bind _ _ _) fun _ => Sim.ite (fun _ => fail_bind _ _ _) fun _ => ?_
    rw [unsat g1.2.2.1] at g1
    refine then_ (charge _) fun _ _ _ st3 => then_ (readSlice (st3.ato (st2.ato g1))) fun _ _ _ st4 => then_ (forIn_range _ _ _ _ fun _ _ _ _ _ => ?_) fun _ _ _ st5 => then_ (readSlice (st5.ato (st4.ato (st3.ato g2)))) fun _ _ _ _ => same _
    refine Sim.ite (fun _ => fail_bind _ _ _) fun _ => ?_
    split
    · refine bind (ld _ _ _ ⟨8, rfl⟩) fun _ _ _ _ _ g => ?_
      obtain ⟨rfl, g, -⟩ := g
      exact then_ (readPubkey g) fun _ _ _ _ => same _
    · exact same _
  · refine then_ (same _) fun _ _ _ _ => ?_
    refine bind (sliceLd _ _ _ ⟨1, rfl⟩) fun a b _ _ _ g1 => bind (sliceLd _ _ _ ⟨8, rfl⟩) fun a' b' _ _ st2 g2 => Sim.ite (fun _ => fail_bind _ _ _) fun _ => Sim.ite (fun _ => fail_bind _ _ _) fun _ => ?_
    rw [unsat g1.2.2.1] at g1
    refine then_ (charge _) fun _ _ _ st3 => then_ (readSlice (st3.ato (st2.ato g1))) fun _ _ _ st4 => then_ (forIn_range _ _ _ _ fun _ _ _ _ _ => ?_) fun _ _ _ st5 => then_ (readSlice (st5.ato (st4.ato (st3.ato g2)))) fun _ _ _ _ => same _
    refine Sim.ite (fun _ => fail_bind _ _ _) fun _ => ?_
    split
    · refine bind (ld _ _ _ ⟨8, rfl⟩) fun _ _ _ _ _ g => ?_
      obtain ⟨rfl, g, -⟩ := g
      exact then_ (readPubkey g) fun _ _ _ _ => same _
    · exact same _

/-- And who signs for it. -/
theorem signers {P : Plan} {s t : SysState} (va n : Nat) (p : Pubkey) : Sim P s t (Sys.translateSigners va n p) (Sys.translateSigners va n p) Eqv := by
  unfold Sys.translateSigners
  refine Sim.ite (fun _ => same _) fun _ => then_ (readSliceDescs _ _ _) fun _ _ _ _ => then_ (forIn_array _ _ _ _ fun _ _ _ _ _ => ?_) fun _ _ _ _ => same _
  refine then_ (readSliceDescs _ _ _) fun _ _ _ _ => then_ (forIn_array _ _ _ _ fun _ _ _ _ _ => then_ (readDescBytes _) fun _ _ _ _ => same _) fun _ _ _ _ => Sim.ite (fun _ => fail_bind _ _ _) fun _ => ?_
  split
  · exact same _
  · exact fail_bind _ _ _

end Alike
end SolanaLift.Layout
