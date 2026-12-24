-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvokeWords
import SolanaLift.Layout.Asked
import Svm.Proof.Codec

/-!
# What an invocation reads

The first half of `sol_invoke_signed_c` only looks: it reads the instruction, the keys of the accounts that the caller describes, and for each account that is passed on where the caller has its lamports, its owner, its length and its data.
`Gives s x R`: from the state `s`, with any units, `x` changes nothing but the units, and `R` holds of its result. Here for the instruction (`AskedFor`) and for one account (`Copy_`).
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm
open SolanaLift.Vault hiding bytesAt
open Svm Svm.Sys SolanaLift.Layout
open Cpi (exec Shape)

set_option autoImplicit false

def Gives (s : SysState) {α : Type} (x : SysM α) (R : α → Prop) : Prop := ∀ c a s', exec x (with_ s c) = (.ok a, s') → (∃ c', s' = with_ s c') ∧ R a

namespace Gives
variable {s : SysState} {α β γ : Type} {R : α → Prop} {Q : β → Prop}

theorem pure {a : α} (h : R a) : Gives s (Pure.pure a : SysM α) R := fun c b s' e => by cases e; exact ⟨⟨c, rfl⟩, h⟩
theorem fail (e : SyscallErr) : Gives s (Sys.fail e : SysM α) R := fun _ _ _ e => by cases e
theorem fail_bind (e : SyscallErr) (f : α → SysM β) : Gives s ((Sys.fail e : SysM α) >>= f) Q := fun _ _ _ e => by cases e
theorem bind {x : SysM α} {f : α → SysM β} (h : Gives s x R) (hf : ∀ a, R a → Gives s (f a) Q) : Gives s (x >>= f) Q := fun c b s' e => by
  obtain ⟨a, s₁, e1, e2⟩ := Cpi.Kept.ok_bind e
  obtain ⟨⟨c', rfl⟩, r⟩ := h c a s₁ e1
  exact hf a r c' b s' e2
theorem ite {c : Prop} [Decidable c] {x y : SysM α} (h : c → Gives s x R) (h' : ¬ c → Gives s y R) : Gives s (if c then x else y) R := by
  split
  · exact h ‹_›
  · exact h' ‹_›
theorem quiet {x : SysM α} (h : Quiet x) : Gives s x fun _ => True := fun c a s' e => ⟨⟨s'.vm.cu, h (with_ s c) a s' e⟩, trivial⟩
theorem getCtx : Gives s Sys.getCtx fun c => c = s.ctx := fun c a s' e => by cases e; exact ⟨⟨c, rfl⟩, rfl⟩
theorem charge (n : Nat) : Gives s (Sys.charge n) fun _ => True := quiet (.charge n)
theorem mono {x : SysM α} {R' : α → Prop} (h : Gives s x R) (w : ∀ a, R a → R' a) : Gives s x R' := fun c a s' e => ⟨(h c a s' e).1, w a (h c a s' e).2⟩

theorem forIn_range {n : Nat} (I : Nat → β → Prop) {f : Nat → β → SysM (ForInStep β)} (step : ∀ i b, i < n → I i b → Gives s (f i b) fun r => ∃ b', r = .yield b' ∧ I (i + 1) b') {b : β} (h : I 0 b) : Gives s (forIn [0:n] b f) (I n) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have go : ∀ (k i : Nat) (b : β), i + k = n → I i b → Gives s (forIn (List.range' i k) b f) (I n) := by
    intro k
    induction k with
    | zero => intro i b e h; simp only [Nat.add_zero] at e; subst e; exact pure h
    | succ k ih =>
      intro i b e h
      rw [List.range'_succ, List.forIn_cons]
      refine bind (step i b (by omega) h) fun r q => ?_
      obtain ⟨b', rfl, h'⟩ := q
      exact ih (i + 1) b' (by omega) h'
  have := go n 0 b (by omega) h
  simpa [Std.Legacy.Range.size] using this

theorem forIn'_range {n : Nat} (I : Nat → β → Prop) {f : (i : Nat) → i ∈ ([0:n] : Std.Legacy.Range) → β → SysM (ForInStep β)} (step : ∀ i (m : i ∈ ([0:n] : Std.Legacy.Range)) b, i < n → I i b → Gives s (f i m b) fun r => ∃ b', r = .yield b' ∧ I (i + 1) b') {b : β} (h : I 0 b) :
    Gives s (forIn' [0:n] b f) (I n) := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  have go : ∀ (k i : Nat) (b : β) (f : (j : Nat) → j ∈ List.range' i k → β → SysM (ForInStep β)), i + k = n → (∀ j (m : j ∈ List.range' i k) b, j < n → I j b → Gives s (f j m b) fun r => ∃ b', r = .yield b' ∧ I (j + 1) b') → I i b → Gives s (forIn' (List.range' i k) b f) (I n) := by
    intro k
    induction k with
    | zero => intro i b f e _ h; simp only [Nat.add_zero] at e; subst e; exact pure h
    | succ k ih =>
      intro i b f e st h
      simp only [List.range'_succ, List.forIn'_cons]
      refine bind (st i (by simp [List.range'_succ]) b (by omega) h) fun r q => ?_
      obtain ⟨b', rfl, h'⟩ := q
      exact ih (i + 1) b' _ (by omega) (fun j m b hj hi => st j _ b hj hi) h'
  have := go n 0 b (fun j m => f j (by have := List.mem_range'_1.1 m; exact ⟨Nat.zero_le _, by simp; omega, by simp [Nat.mod_one]⟩)) (by omega) (fun j m b hj hi => step j _ b hj hi) h
  simpa [Std.Legacy.Range.size] using this

theorem ld (va al n : Nat) : Gives s (Sys.ld va al n) fun l => s.vm.mem.translate s.memCfg (UInt64.ofNat va) n false = some l := fun c l s' e => by
  refine ⟨(quiet (Quiet.ld va al n) c l s' e).1, ?_⟩
  unfold Sys.ld at e
  split at e
  · obtain ⟨_, _, e, _⟩ := Cpi.Kept.ok_bind e; cases e
  · obtain ⟨s₀, s₁, e1, e⟩ := Cpi.Kept.ok_bind e
    cases e1
    exact (Cpi.Kept.finish_ok e).2

theorem sliceLd (va al n : Nat) : Gives s (Sys.sliceLd va al n) fun o => n ≤ longMax ∧ ((n = 0 ∧ o = none) ∨ (0 < n ∧ ∃ l, o = some l ∧ s.vm.mem.translate s.memCfg (UInt64.ofNat va) n false = some l)) := by
  unfold Sys.sliceLd
  exact ite (fun _ => fail_bind _ _) fun big => ite (fun h => pure ⟨by omega, .inl ⟨h, rfl⟩⟩) fun h => bind (ld _ _ _) fun l t => pure ⟨by omega, .inr ⟨by omega, l, rfl, t⟩⟩

theorem st (flat : s.memCfg.vasAdjust = false) (va al n : Nat) : Gives s (Sys.st va al n) fun l => s.vm.mem.translate s.memCfg (UInt64.ofNat va) n true = some l := fun c l s' e => by
  obtain ⟨rfl, t⟩ := Cpi.Kept.st_ok (s := with_ s c) flat e
  exact ⟨⟨c, rfl⟩, t⟩

theorem sliceSt (flat : s.memCfg.vasAdjust = false) (va al n : Nat) : Gives s (Sys.sliceSt va al n) fun o => (n = 0 ∧ o = none) ∨ (0 < n ∧ ∃ l, o = some l ∧ s.vm.mem.translate s.memCfg (UInt64.ofNat va) n true = some l) := by
  unfold Sys.sliceSt
  exact ite (fun _ => fail_bind _ _) fun big => ite (fun h => pure (.inl ⟨h, rfl⟩)) fun h => bind (st flat _ _ _) fun l t => pure (.inr ⟨by omega, l, rfl, t⟩)

theorem readBytes (l : Loc) (n : Nat) : Gives s (Sys.readBytes l n) fun b => b = (s.vm.mem.bytes l.region).extract l.off (l.off + n) := fun c a s' e => by cases e; exact ⟨⟨c, rfl⟩, rfl⟩

theorem loadU64 (l : Loc) : Gives s (Sys.loadU64 l) fun n => n = (s.vm.mem.load l 8).toNat := fun c a s' e => by
  have e : (Except.ok (s.vm.mem.load l 8).toNat, with_ s c) = ((Except.ok a : Except (Halt SyscallErr) Nat), s') := e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  exact ⟨⟨c, e2.symm⟩, (Except.ok.inj e1).symm⟩

variable (o : One s.vm.mem) (L : Lower s.memCfg)
include o L

/-- Bytes that are read at an address. -/
theorem read (va al n : Nat) (hv : va < 2 ^ 64) (pos : 0 < n) : Gives s (Sys.ld va al n >>= fun l => Sys.readBytes l n) fun b => Has s.vm.mem va b ∧ b.size = n :=
  bind (ld _ _ _) fun l t => (readBytes _ _).mono fun b e => by subst e; exact has_read o L hv t pos

theorem read_key (va : Nat) (hv : va < 2 ^ 64) : Gives s (Sys.ld va 1 32 >>= fun l => Sys.readPubkey l) fun k => Has s.vm.mem va k.bytes := by
  refine bind (ld _ _ _) fun l t => bind (readBytes _ _) fun b e => ?_
  subst e
  have h := (has_read o L hv t (by decide)).1
  unfold Sys.pubkeyOf Pubkey.ofBytes?
  split
  · rename_i k hk
    split at hk
    · cases hk; exact pure h
    · cases hk
  · exact fail _

/-- A slice that was found is read. -/
theorem read_slice {va n : Nat} (hv : va < 2 ^ 64) {l : Option Loc} (h : (n = 0 ∧ l = none) ∨ (0 < n ∧ ∃ q, l = some q ∧ s.vm.mem.translate s.memCfg (UInt64.ofNat va) n false = some q)) : Gives s (Sys.readSlice l n) fun b => Has s.vm.mem va b ∧ b.size = n := by
  rcases h with ⟨rfl, rfl⟩ | ⟨pos, q, rfl, t⟩
  · exact pure ⟨fun i h => absurd h (Nat.not_lt_zero i), rfl⟩
  · exact (readBytes _ _).mono fun b e => by subst e; exact has_read o L hv t pos

end Gives

/-! ## The layouts of what is read -/

section
open Bincode Codec

theorem byte_fixed : byte.Fixed 1 fun b pos => b.get! pos := fun _ _ _ => rfl

theorem instr_read {raw : ByteArray} (h : raw.size = 40) : (CpiAbi.instrCodec .c).readAt 40 raw 0 =
    { program := .inl (loadLE raw 0 8), metas := { vaddr := loadLE raw 8 8, len := loadLE raw 16 8 }, data := { vaddr := loadLE raw 24 8, len := loadLE raw 32 8 } } := by
  rw [readAt_fixed (c := CpiAbi.instrCodec .c) (by unfold CpiAbi.instrCodec SliceDesc.codec; codec_fixed) (by decide), ite_eq_left (by omega)]

theorem meta_read {raw : ByteArray} {p : Nat} (h : p + 16 ≤ raw.size) : (CpiAbi.metaCodec .c).readAt 16 raw p = { key := .inl (loadLE raw p 8), isWritable := raw.get! (p + 8), isSigner := raw.get! (p + 9) } := by
  rw [readAt_fixed (c := CpiAbi.metaCodec .c) (by
    unfold CpiAbi.metaCodec
    with_reducible repeat' first
      | exact Fields.pure_fixed _
      | exact u64_fixed
      | exact byte_fixed
      | exact skip_fixed _
      | apply record_fixed
      | apply Fields.field_fixed
      | apply Fields.bind_fixed
      | intro _) (by decide), ite_eq_left (by omega)]

theorem info_read {raw : ByteArray} {p : Nat} (h : p + 56 ≤ raw.size) : CpiAbi.cInfoCodec.readAt 56 raw p = { keyAddr := loadLE raw p 8, lamportsAddr := loadLE raw (p + 8) 8, dataAddr := loadLE raw (p + 24) 8, ownerAddr := loadLE raw (p + 32) 8 } := by
  rw [readAt_fixed (c := CpiAbi.cInfoCodec) (by unfold CpiAbi.cInfoCodec; codec_fixed) (by decide), ite_eq_left (by omega)]

theorem u64_read {raw : ByteArray} {p : Nat} (h : p + 8 ≤ raw.size) : u64.readAt 8 raw p = loadLE raw p 8 := by
  rw [readAt_fixed u64_fixed rfl, ite_eq_left (by omega)]
end

/-! ## The instruction -/

/-- **What the words at `va` ask for** is the instruction `ci`: its program, its accounts and its data are where the pointers go. -/
structure AskedFor (m : Memory) (va : Nat) (ci : CpiInstr) (M : Nat) : Prop where
  program : ∃ p, p < 2 ^ 64 ∧ wd (guest m) va = some (.ofNat p) ∧ Has m p ci.programId.bytes
  metas : M < 2 ^ 64 ∧ wd (guest m) (va + 8) = some (.ofNat M)
  count : wd (guest m) (va + 16) = some (.ofNat ci.metas.size) ∧ ci.metas.size ≤ 255
  data : ∃ D, D < 2 ^ 64 ∧ wd (guest m) (va + 24) = some (.ofNat D) ∧ Has m D ci.data
  len : wd (guest m) (va + 32) = some (.ofNat ci.data.size) ∧ ci.data.size < 2 ^ 64
  each : ∀ (i : Nat) (x : CpiMeta), ci.metas[i]? = some x → ∃ P, P < 2 ^ 64 ∧ wd (guest m) (M + 16 * i) = some (.ofNat P) ∧ Has m P x.key.bytes ∧ ∃ w, (guest m).load .b1 (.ofNat (M + 16 * i + 8)) = some w ∧ (x.isWritable = true ↔ w = 1)

theorem loadLE8_lt (b : ByteArray) (o : Nat) : loadLE b o 8 < 2 ^ 64 := loadLE_lt b o 8

theorem Has.word' {m : Memory} {a : Nat} {b : ByteArray} (o : One m) (h : Has m a b) (fit : 8 ≤ b.size) : wd (guest m) a = some (.ofNat (loadLE b 0 8)) := h.word o (k := 0) (by omega)

theorem instruction_gives {s : SysState} (o : One s.vm.mem) (L : Lower s.memCfg) {va : Nat} (hv : va < 2 ^ 64) : Gives s (Sys.translateInstruction .c va) fun ci => ∃ M, AskedFor s.vm.mem va ci M := by
  unfold Sys.translateInstruction
  show Gives s (Sys.ld va 8 40 >>= fun l => Sys.readBytes l 40 >>= _) _
  rw [← bind_assoc]
  refine .bind (.read o L va 8 40 hv (by decide)) fun raw ⟨hr, sz⟩ => ?_
  dsimp only
  rw [show CpiAbi.instrSize .c = 40 from rfl, instr_read sz]
  dsimp only
  rw [← bind_assoc]
  refine .bind (.read_key o L _ (loadLE8_lt _ _)) fun k hk => ?_
  refine .bind (.sliceLd _ _ _) fun ml ⟨b1, h1⟩ => .bind (.sliceLd _ _ _) fun dl ⟨b2, h2⟩ => .ite (fun _ => .fail_bind _ _) fun c1 => .ite (fun _ => .fail_bind _ _) fun c2 => .bind (.charge _) fun _ _ => ?_
  rw [Alike.unsat b1] at h1
  refine .bind (.read_slice o L (loadLE8_lt _ _) h1) fun rm ⟨hm, sm⟩ => ?_
  have sm : rm.size = loadLE raw 16 8 * 16 := sm
  generalize hn : loadLE raw 16 8 = n at *
  have n255 : n ≤ 255 := Nat.le_of_not_gt c1
  refine .bind (R := fun ms : Array CpiMeta => ms.size = n ∧ ∀ (i : Nat) (x : CpiMeta), ms[i]? = some x → ∃ P, P < 2 ^ 64 ∧ wd (guest s.vm.mem) (loadLE raw 8 8 + 16 * i) = some (.ofNat P) ∧ Has s.vm.mem P x.key.bytes ∧
      ∃ w, (guest s.vm.mem).load .b1 (.ofNat (loadLE raw 8 8 + 16 * i + 8)) = some w ∧ (x.isWritable = true ↔ w = 1))
    (.forIn_range (fun j (ms : Array CpiMeta) => ms.size = j ∧ ∀ (i : Nat) (x : CpiMeta), ms[i]? = some x → ∃ P, P < 2 ^ 64 ∧ wd (guest s.vm.mem) (loadLE raw 8 8 + 16 * i) = some (.ofNat P) ∧ Has s.vm.mem P x.key.bytes ∧
      ∃ w, (guest s.vm.mem).load .b1 (.ofNat (loadLE raw 8 8 + 16 * i + 8)) = some w ∧ (x.isWritable = true ↔ w = 1)) (fun i ms hi ⟨hs, each⟩ => ?_) ⟨rfl, fun i x h => by simp at h⟩) fun ms ⟨hs, each⟩ => ?_
  · have fit : i * 16 + 16 ≤ rm.size := by omega
    rw [show CpiAbi.metaSize .c = 16 from rfl, meta_read fit]
    dsimp only
    refine .ite (fun _ => .fail_bind _ _) fun _ => ?_
    rw [← bind_assoc]
    refine .bind (.read_key o L _ (loadLE8_lt _ _)) fun k hk => .pure ⟨_, rfl, by simp [hs], fun j x h => ?_⟩
    rw [Array.getElem?_push] at h
    split at h
    · rename_i e
      obtain rfl := Option.some.inj h
      rw [hs] at e; subst e
      refine ⟨_, loadLE8_lt _ _, ?_, hk, (rm.get! (j * 16 + 8)).toUInt64, ?_, ?_⟩
      · rw [Nat.mul_comm]; exact hm.word o (by omega)
      · rw [Nat.mul_comm, Nat.add_assoc]; exact hm.one o (by omega)
      · dsimp only
        rw [beq_iff_eq]
        constructor
        · intro h; rw [h]; rfl
        · intro h; apply UInt8.toNat_inj.mp; have := congrArg UInt64.toNat h; simpa using this
    · exact each j x h
  · refine .bind (.read_slice o L (loadLE8_lt _ _) h2) fun d ⟨hd, sd⟩ => .pure ⟨loadLE raw 8 8, ⟨_, loadLE8_lt _ _, hr.word' o (by omega), hk⟩, ⟨loadLE8_lt _ _, hr.word o (by omega)⟩, ⟨?_, by dsimp only; omega⟩, ⟨_, loadLE8_lt _ _, hr.word o (by omega), hd⟩, ⟨?_, ?_⟩, each⟩
    · dsimp only; rw [hs, ← hn]; exact hr.word o (by omega)
    · dsimp only; rw [sd]; exact hr.word o (by omega)
    · dsimp only; rw [sd]; exact loadLE8_lt _ _

#assert_std_axioms instruction_gives
end SolanaLift.Ran
