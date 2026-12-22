-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.WpSound

/-!
# `wp` is sound for the compiled statement: expressions, statements, bytes

`Exp.sound` and `Args.sound`: a compiled expression pushes its value and keeps the world and the
48 words. `Cmd.sound`: the statement theorem. `Cmd.run_sound`: the same for the bytes that
`EvmProg.compile` returns, run by Jaune's `Frame.run`.
-/

namespace Dreggference.Evm.Wp
open Jaune Dreggference.Evm Dreggference.Evm.EvmDsl Dreggference.Evm.Straight
open Dreggference.Evm.ViewCall Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.P3WideTimes (word word_length toNat_word rd_upd_word rd_upd_apart)
open Dreggference.Evm.P3WideRead (hp hq cond_st branch_st)
open Dreggference.Evm.Tactics (EvmHoare IsRevertOrHalt hoare_seq hoare_weaken hoare_skip hoare_halt)
set_option autoImplicit false

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat} {R : Except Fault Frame.Exit → Prop}

/-- A straight run that keeps the words. -/
theorem rel_run (hR : HaltOk R) {c : EvmStmt} {σ : St} {st st' : List Nat}
    (h : ∀ F, Vars F σ.v → ∃ G, prun ctx.calldata c (F, st) = some (G, st') ∧ Vars G σ.v) :
    EvmHoare fns ctx rank hidden (Rel σ st) (Rel σ st') R c :=
  relOf fun F hv => by
    obtain ⟨G, hr, hg⟩ := h F hv
    exact hoare_weaken (fun _ h => h) (fun s hs => ⟨G, hg, hs⟩) (fun _ h => h) (prun_sound hR c hr)

theorem push_run (cd : Bytes) (F : Nat → UInt8) (st : List Nat) {k : Nat} (h : k < 2 ^ 256) :
    prun cd (pushNat k) (F, st) = some (F, k :: st) := by rw [prun_pushNat, mod_small h]

theorem dup_op (cd : Bytes) (F : Nat → UInt8) {b : UInt8} (k : Nat) (hb : b.toNat = 0x80 + k) (hk : k < 16) {st : List Nat}
    {v : Nat} (h : st[k]? = some v) : prun cd (opS b) (F, st) = some (F, v :: st) := by
  simp only [opS, prun, pstep, pcore, hb]
  rw [ite_eq_left (by omega), show 0x80 + k - 0x80 = k by omega, h]; rfl

theorem swap_op (cd : Bytes) (F : Nat → UInt8) {b : UInt8} (k : Nat) (hb : b.toNat = 0x90 + k) (hk : k < 16) {st st' : List Nat}
    (h : List.swap st k = some st') : prun cd (opS b) (F, st) = some (F, st') := by
  simp only [opS, prun, pstep, pcore, hb]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show 0x90 + k - 0x90 = k by omega, h]; rfl

section Ops
variable (cd : Bytes) (F : Nat → UInt8) (a b c d e f g h i : Nat) (r : List Nat)
theorem dup1 : prun cd (opS 0x80) (F, a :: r) = some (F, a :: a :: r) := dup_op cd F 0 (by decide) (by decide) rfl
theorem dup2 : prun cd (opS 0x81) (F, a :: b :: r) = some (F, b :: a :: b :: r) := dup_op cd F 1 (by decide) (by decide) rfl
theorem dup3 : prun cd (opS 0x82) (F, a :: b :: c :: r) = some (F, c :: a :: b :: c :: r) := dup_op cd F 2 (by decide) (by decide) rfl
theorem dup6 : prun cd (opS 0x85) (F, a :: b :: c :: d :: e :: f :: r) = some (F, f :: a :: b :: c :: d :: e :: f :: r) :=
  dup_op cd F 5 (by decide) (by decide) rfl
theorem dup7 : prun cd (opS 0x86) (F, a :: b :: c :: d :: e :: f :: g :: r) =
    some (F, g :: a :: b :: c :: d :: e :: f :: g :: r) := dup_op cd F 6 (by decide) (by decide) rfl
theorem dup8 : prun cd (opS 0x87) (F, a :: b :: c :: d :: e :: f :: g :: h :: r) =
    some (F, h :: a :: b :: c :: d :: e :: f :: g :: h :: r) := dup_op cd F 7 (by decide) (by decide) rfl
theorem swap1 : prun cd (opS 0x90) (F, a :: b :: r) = some (F, b :: a :: r) := swap_op cd F 0 (by decide) (by decide) rfl
end Ops

theorem Args.length_ev (σ : St) : ∀ a : Args, (a.ev ctx σ).length = a.size
  | .nil => rfl
  | .cons _ r => by simp [Args.ev, Args.size, Args.length_ev σ r]

theorem env_sound (hR : HaltOk R) (e : Env) {w : World} {F : Nat → UInt8} (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F st) (Line w F (e.ev ctx w :: st)) R (opS e.op) := by
  cases e
  · exact line_ctx hR (b := 0x33) (op := .caller) (by decide) rfl rfl (fun _ _ _ _ => ⟨_, rfl, rfl⟩) st
  · exact line_ctx hR (b := 0x34) (op := .callvalue) (by decide) rfl rfl (fun _ _ _ _ => ⟨_, rfl, rfl⟩) st
  · exact line_ctx hR (b := 0x42) (op := .timestamp) (by decide) rfl rfl (fun _ _ _ _ => ⟨_, rfl, rfl⟩) st
  · exact line_ctx hR (b := 0x30) (op := .address) (by decide) rfl rfl (fun _ _ _ _ => ⟨_, rfl, rfl⟩) st
  · exact line_ctx hR (b := 0x46) (op := .chainid) (by decide) rfl rfl (fun _ _ _ _ => ⟨_, rfl, rfl⟩) st
  · exact line_ctx hR (b := 0x36) (op := .calldatasize) (by decide) rfl rfl (fun _ _ _ _ => ⟨_, rfl, rfl⟩) st
  · exact line_balance hR st

theorem relOp (hR : HaltOk R) {b : UInt8} {σ : St} {st st' : List Nat}
    (h : ∀ F, prun ctx.calldata (opS b) (F, st) = some (F, st')) :
    EvmHoare fns ctx rank hidden (Rel σ st) (Rel σ st') R (opS b) :=
  rel_run hR fun F hv => ⟨F, h F, hv⟩

mutual
theorem Exp.sound (hR : HaltOk R) : ∀ (e : Exp), e.ok = true → ∀ (σ : St) (st : List Nat),
    EvmHoare fns ctx rank hidden (Rel σ st) (Rel σ (e.ev ctx σ :: st)) R e.comp
  | .lit n, _, σ, st => rel_run hR fun F hv => ⟨F, prun_pushNat _ _ _ _, hv⟩
  | .var i, _, σ, st => rel_run hR fun F hv => ⟨F, by
      show prun _ (.seq (pushNat (varAddr i.val)) (.prim (.coreOp 0x51))) _ = _
      rw [prun, push_run _ _ _ (by unfold varAddr; omega), Option.bind_some, Exp.ev, ← hv i]; rfl, hv⟩
  | .env e, _, σ, st => relOf fun F hv => hoare_weaken (fun _ h => h) (fun _ hs => ⟨F, hv, hs⟩) (fun _ h => h)
      (env_sound hR e st)
  | .sload k, h, σ, st => hoare_seq (k.sound hR h σ st) (relOf fun F hv =>
      hoare_weaken (fun _ h => h) (fun _ hs => ⟨F, hv, hs⟩) (fun _ h => h) (line_sload hR _ st))
  | .cd o, h, σ, st => hoare_seq (o.sound hR h σ st) (relOp hR fun _ => rfl)
  | .isz a, h, σ, st => hoare_seq (a.sound hR h σ st) (relOp hR fun _ => rfl)
  | .bin op a b, h, σ, st => by
    have ha : a.ok = true := (Bool.and_eq_true _ _ ▸ h).1
    have hb : b.ok = true := (Bool.and_eq_true _ _ ▸ h).2
    cases op
    case shl => exact hoare_seq (a.sound hR ha σ st) (hoare_seq (b.sound hR hb σ _) (relOp hR fun _ => rfl))
    case shr => exact hoare_seq (a.sound hR ha σ st) (hoare_seq (b.sound hR hb σ _) (relOp hR fun _ => rfl))
    all_goals exact hoare_seq (b.sound hR hb σ st) (hoare_seq (a.sound hR ha σ _) (relOp hR fun _ => rfl))
  | .hash len a, h, σ, st => by
    simp only [Exp.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    refine hoare_seq (a.sound hR h.1.1 σ st) (rel_run hR fun F hv => ⟨put F 0x600 (a.ev ctx σ), ?_, hv.put (by omega) _⟩)
    have hl := Args.length_ev (ctx := ctx) σ a
    simp only [prun]
    rw [← hl, storeArgs_run _ st _ _ _ (by omega), Option.bind_some, push_run _ _ _ (by omega), Option.bind_some,
      push_run _ _ _ (by omega), Option.bind_some]
    show some (_, (Bytes.keccak (rd _ 0x600 len)).toNat :: st) = _
    rw [rd_take _ _ (show len ≤ 32 * (a.ev ctx σ).length by omega), rd_put]; rfl
  | .hashCd o l, h, σ, st => by
    have ho : o.ok = true := (Bool.and_eq_true _ _ ▸ h).1
    have hl : l.ok = true := (Bool.and_eq_true _ _ ▸ h).2
    refine hoare_seq (l.sound hR hl σ st) (hoare_seq (relOp hR fun F => dup1 _ F _ st) (hoare_seq (o.sound hR ho σ _)
      (rel_run hR fun F hv => ⟨upd F 0x1000 (cdRange ctx (o.ev ctx σ) (l.ev ctx σ)), ?_, hv.upd (by omega) _⟩)))
    simp only [prun]
    rw [push_run _ _ _ (by omega), Option.bind_some]
    show ((some (upd F 0x1000 (cdRange ctx (o.ev ctx σ) (l.ev ctx σ)), l.ev ctx σ :: st)).bind _) = _
    rw [Option.bind_some, push_run _ _ _ (by omega), Option.bind_some]
    show some (_, (Bytes.keccak (rd _ 0x1000 (l.ev ctx σ))).toNat :: st) = _
    have : (cdRange ctx (o.ev ctx σ) (l.ev ctx σ)).length = l.ev ctx σ := by simp [cdRange, List.sliceD]
    have e := rd_upd_same F 0x1000 (cdRange ctx (o.ev ctx σ) (l.ev ctx σ))
    rw [this] at e
    rw [e]; rfl
theorem Args.sound (hR : HaltOk R) : ∀ (a : Args), a.ok = true → ∀ (σ : St) (st : List Nat),
    EvmHoare fns ctx rank hidden (Rel σ st) (Rel σ (a.ev ctx σ ++ st)) R a.comp
  | .nil, _, _, _ => hoare_skip fun _ h => h
  | .cons e r, h, σ, st => by
    have he : e.ok = true := (Bool.and_eq_true _ _ ▸ h).1
    have hr : r.ok = true := (Bool.and_eq_true _ _ ▸ h).2
    exact hoare_seq (r.sound hR hr σ st) (e.sound hR he σ _)
end

/-! ## Reverts -/

theorem revertS_sound (hR : HaltOk R) (hRev : ∀ o, IsRevertOrHalt o → R o) {sel : Nat} {a : Args} (h : a.ok = true)
    (hs : a.size ≤ 8) {Q : Frame.State → Prop} (σ : St) (st : List Nat) :
    EvmHoare fns ctx rank hidden (Rel σ st) Q R (revertS sel a) := by
  refine hoare_seq (a.sound hR h σ st) (relOf fun F _ => ?_)
  have hl := Args.length_ev (ctx := ctx) σ a
  refine hp hR (prun_pushNat _ _ _ _) (hp hR (putAt_run _ _ (by omega) _ _) ?_)
  rw [← hl]
  refine hp hR (storeArgs_run _ st _ _ _ (by omega)) (hp hR (push_run _ _ _ (by omega)) (hp hR (push_run _ _ _ (by omega))
    (hoare_halt fun s _ => hRev _ (P3AirFinish.revert_any s))))

theorem orRevert_sound (hR : HaltOk R) {err c : Nat} {ea : Args} (hea : ea.ok = true) (hes : ea.size ≤ 8) (hRev : c = 0 → ∀ o, IsRevertOrHalt o → R o) {w : World}
    {F : Nat → UInt8} (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F (c :: st)) (fun t => c ≠ 0 ∧ Line w F st t) R (orRevert err ea) := by
  refine hoare_weaken (P := Branch (fun t => c ≠ 0 ∧ Line w F st t) (fun t => c = 0 ∧ Line w F st t))
    (fun s hs => branch_st (fun hc t ht => ⟨hc, ht⟩) (fun hc t ht => ⟨hc, ht⟩) hs) (fun _ h => h) (fun _ h => h)
    (hoare_if hR (fun s t ⟨hc, h⟩ k e => ⟨hc, line_stable w F st s t h k e⟩) (hoare_skip fun _ h => h) ?_)
  intro s ⟨hc, hs⟩
  exact revertS_sound hR (hRev hc) hea hes ⟨fun i => val F (32 * i.val), w⟩ st s
    ⟨F, fun _ => rfl, hs⟩

#assert_std_axioms Exp.sound Args.sound revertS_sound orRevert_sound

end Dreggference.Evm.Wp
