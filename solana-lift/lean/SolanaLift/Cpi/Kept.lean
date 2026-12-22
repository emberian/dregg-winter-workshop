-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.Layout

/-!
# The memory and log syscalls keep the layout of memory

`Kept x`: without `virtual_address_space_adjustments`, a successful run of `x` leaves every region its
size, place and writability. Proved of each syscall a caller computes for itself.
-/

namespace SolanaLift.Cpi
open Svm Svm.Sys

set_option autoImplicit false

/-! ## Layout -/

/-- A successful run of `x` without region growth keeps the layout. -/
def Kept {α : Type} (x : SysM α) : Prop :=
  ∀ s a s', s.memCfg.vasAdjust = false → exec x s = (.ok a, s') →
    Shape s'.vm.mem s.vm.mem ∧ s'.memCfg = s.memCfg

namespace Kept
variable {α β : Type}

theorem ok_bind {x : SysM α} {f : α → SysM β} {s s' : SysState} {b : β} (h : exec (x >>= f) s = (.ok b, s')) :
    ∃ a s₁, exec x s = (.ok a, s₁) ∧ exec (f a) s₁ = (.ok b, s') := by
  rw [Sim.run_bind] at h
  split at h
  · exact ⟨_, _, ‹_›, h⟩
  · cases h

theorem bind {x : SysM α} {f : α → SysM β} (h : Kept x) (hf : ∀ a, Kept (f a)) : Kept (x >>= f) := by
  intro s b s' hv e
  obtain ⟨a, s₁, e1, e2⟩ := ok_bind e
  obtain ⟨h1, h2⟩ := h s a s₁ hv e1
  obtain ⟨h3, h4⟩ := hf a s₁ b s' (by rw [h2]; exact hv) e2
  exact ⟨h3.trans h1, h4.trans h2⟩

theorem same {x : SysM α} (h : ∀ s a s', exec x s = (.ok a, s') → s'.vm.mem = s.vm.mem ∧ s'.memCfg = s.memCfg) :
    Kept x := by
  intro s a s' _ e
  obtain ⟨h1, h2⟩ := h s a s' e
  exact ⟨by rw [h1]; exact .refl _, h2⟩

theorem pure (a : α) : Kept (Pure.pure a : SysM α) := same fun s b s' e => by cases e; exact ⟨rfl, rfl⟩
theorem fail (e : SyscallErr) : Kept (Sys.fail e : SysM α) := fun s b s' _ h => by cases h
theorem ite {c : Prop} [Decidable c] {x y : SysM α} (h : Kept x) (h' : Kept y) : Kept (if c then x else y) := by
  split <;> assumption

theorem charge (n : Nat) : Kept (Sys.charge n) := same fun s a s' e => by
  unfold Sys.charge at e
  obtain ⟨s₀, s₁, e1, e2⟩ := ok_bind e
  cases e1
  split at e2
  · obtain ⟨_, _, _, e4⟩ := ok_bind e2; cases e4
  · cases e2; exact ⟨rfl, rfl⟩

theorem setR0 (n : Nat) : Kept (Sys.setR0 n) := same fun s a s' e => by cases e; exact ⟨rfl, rfl⟩

theorem finish_ok {l? : Option Loc} {va sz al : Nat} {w : Bool} {s s' : SysState} {l : Loc}
    (h : exec (Sys.finishTranslate l? va sz al w) s = (.ok l, s')) : s' = s ∧ l? = some l := by
  unfold Sys.finishTranslate at h
  cases l? with
  | none => cases h
  | some k =>
    dsimp only at h
    split at h
    · obtain ⟨_, _, e, _⟩ := ok_bind h; cases e
    · obtain ⟨a, s₁, e1, h⟩ := ok_bind h
      cases e1
      obtain ⟨m, s₂, e2, h⟩ := ok_bind h
      cases e2
      split at h
      · obtain ⟨_, _, e, _⟩ := ok_bind h; cases e
      · cases h; exact ⟨rfl, rfl⟩

theorem ld_ok {va al sz : Nat} {s s' : SysState} {l : Loc} (h : exec (Sys.ld va al sz) s = (.ok l, s')) :
    s' = s := by
  unfold Sys.ld at h
  split at h
  · obtain ⟨_, _, e, _⟩ := ok_bind h; cases e
  · obtain ⟨s₀, s₁, e1, h⟩ := ok_bind h
    cases e1
    exact (finish_ok h).1

theorem ld (va al sz : Nat) : Kept (Sys.ld va al sz) := same fun s a s' e => by
  rw [ld_ok e]; exact ⟨rfl, rfl⟩

theorem sliceLd (va al sz : Nat) : Kept (Sys.sliceLd va al sz) := by
  unfold Sys.sliceLd
  exact ite (bind (fail _) fun _ => ite (pure _) (bind (ld _ _ _) fun _ => pure _))
    (ite (pure _) (bind (ld _ _ _) fun _ => pure _))

theorem readBytes (l : Loc) (n : Nat) : Kept (Sys.readBytes l n) := same fun s a s' e => by
  cases e; exact ⟨rfl, rfl⟩

theorem readSlice (l : Option Loc) (n : Nat) : Kept (Sys.readSlice l n) := by
  cases l with
  | none => exact pure _
  | some l => exact readBytes l n

theorem translateString (va sz : Nat) : Kept (Sys.translateString va sz) := by
  unfold Sys.translateString
  refine bind (sliceLd _ _ _) fun _ => bind (readSlice _ _) fun _ => ite (bind (fail _) fun _ => pure _) (pure _)

/-! ### Writes -/

theorem setMem_self (s : SysState) : withMemory s s.vm.mem = s := rfl

/-- A store that translates, without growth: nothing moves, and the place holds the whole range. -/
theorem st_ok {va al sz : Nat} {s s' : SysState} {l : Loc} (hv : s.memCfg.vasAdjust = false)
    (h : exec (Sys.st va al sz) s = (.ok l, s')) :
    s' = s ∧ s.vm.mem.translate s.memCfg (UInt64.ofNat va) sz true = some l := by
  unfold Sys.st at h
  split at h
  · obtain ⟨_, _, e, _⟩ := ok_bind h; cases e
  · obtain ⟨s₀, s₁, e1, h⟩ := ok_bind h
    cases e1
    simp only [growForWrite_flat _ hv] at h
    obtain ⟨u, s₁, e2, h⟩ := ok_bind h
    have : s₁ = s := by cases e2; rfl
    subst this
    exact finish_ok h

theorem touchSt_ok {va sz : Nat} {s s' : SysState} {u : Unit} (hv : s.memCfg.vasAdjust = false)
    (h : exec (Sys.touchSt va sz) s = (.ok u, s')) : s' = s := by
  unfold Sys.touchSt at h
  obtain ⟨s₀, s₁, e1, h⟩ := ok_bind h
  cases e1
  simp only [growForWrite_flat _ hv] at h
  obtain ⟨u, s₁, e2, h⟩ := ok_bind h
  have : s₁ = s := by cases e2; rfl
  subst this
  split at h
  · split at h
    · cases h
    · cases h; rfl
  · cases h

theorem translate_fits {c : MemCfg} {m : Memory} {va : U64} {sz : Nat} {l : Loc} (hz : 0 < sz)
    (h : m.translate c va sz true = some l) : l.off + sz ≤ (m.bytes l.region).size := by
  unfold Memory.translate at h
  simp only [ite_true] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq] at h; subst h; simp only [Memory.bytes]; first | omega | (exfalso; omega) | skip)
  all_goals simp_all
  all_goals omega

theorem write_kept {l : Loc} {b : ByteArray} {s s' : SysState} {u : Unit}
    (h : exec (Sys.writeBytes l b) s = (.ok u, s')) (fits : l.off + b.size ≤ (s.vm.mem.bytes l.region).size) :
    Shape s'.vm.mem s.vm.mem ∧ s'.memCfg = s.memCfg := by
  rw [Sim.writeBytes_run] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj h
  exact ⟨Shape.put fits, rfl⟩

/-- `translateMut` of one nonempty slice. -/
theorem mutSlice_ok {va sz : Nat} (hz : sz ≠ 0) {s s' : SysState} {ls : List (Option Loc)}
    (hv : s.memCfg.vasAdjust = false)
    (h : exec (Sys.translateMut [{ vaddr := va, align := 1, sz, isSlice := true }]) s = (.ok ls, s')) :
    s' = s ∧ ∃ k, ls = [some k] ∧ k.off + sz ≤ (s.vm.mem.bytes k.region).size := by
  have e : Sys.translateMut [{ vaddr := va, align := 1, sz, isSlice := true }] = (do
      Sys.touchSt va sz
      let l ← Sys.sliceSt va 1 sz
      Pure.pure [l]) := by
    unfold Sys.translateMut
    simp [hz]
  rw [e] at h
  have hh := ok_bind h
  clear h
  obtain ⟨_, s₁, e1, h⟩ := hh
  obtain rfl := touchSt_ok hv e1
  have hh := ok_bind h
  clear h
  obtain ⟨l, s₂, e2, h⟩ := hh
  cases h
  unfold Sys.sliceSt at e2
  simp only [hz, ite_false] at e2
  split at e2
  · obtain ⟨_, _, e, _⟩ := ok_bind e2; cases e
  obtain ⟨k, s₃, e3, e4⟩ := ok_bind e2
  cases e4
  obtain ⟨rfl, ht⟩ := st_ok hv e3
  exact ⟨rfl, k, rfl, translate_fits (by omega) ht⟩

/-- `translateMut` of one value. -/
theorem mutOne_ok {va al sz : Nat} (hz : sz ≠ 0) {s s' : SysState} {ls : List (Option Loc)}
    (hv : s.memCfg.vasAdjust = false)
    (h : exec (Sys.translateMut [{ vaddr := va, align := al, sz, isSlice := false }]) s = (.ok ls, s')) :
    s' = s ∧ ∃ k, ls = [some k] ∧ k.off + sz ≤ (s.vm.mem.bytes k.region).size := by
  have e : Sys.translateMut [{ vaddr := va, align := al, sz, isSlice := false }] = (do
      Sys.touchSt va sz
      let l ← Sys.st va al sz
      Pure.pure [some l]) := by
    unfold Sys.translateMut
    simp
  rw [e] at h
  have hh := ok_bind h
  clear h
  obtain ⟨_, s₁, e1, h⟩ := hh
  obtain rfl := touchSt_ok hv e1
  have hh := ok_bind h
  clear h
  obtain ⟨k, s₂, e2, h⟩ := hh
  cases h
  obtain ⟨rfl, ht⟩ := st_ok hv e2
  exact ⟨rfl, k, rfl, translate_fits (by omega) ht⟩

theorem readBytes_size {l : Loc} {n : Nat} {s s' : SysState} {b : ByteArray}
    (h : exec (Sys.readBytes l n) s = (.ok b, s')) : s' = s ∧ b.size ≤ n := by
  cases h
  refine ⟨rfl, ?_⟩
  simp; omega

theorem readSlice_ok {l : Option Loc} {n : Nat} {s s' : SysState} {b : ByteArray}
    (h : exec (Sys.readSlice l n) s = (.ok b, s')) : s' = s := by
  cases l <;> cases h <;> rfl

theorem chargeMemOp (n : Nat) : Kept (Sys.chargeMemOp n) := charge _

theorem memmoveCore (dst src sz : Nat) : Kept (Sys.memmoveCore dst src sz) := by
  unfold Sys.memmoveCore
  by_cases hz : sz = 0
  · simp only [hz, ite_true]; exact pure _
  simp only [hz, ite_false]
  intro s u s' hv h
  have hh := ok_bind h
  clear h
  obtain ⟨ls, s₁, e1, h⟩ := hh
  obtain ⟨rfl, k, rfl, fit⟩ := mutSlice_ok hz hv e1
  dsimp only at h
  have hh := ok_bind h
  clear h
  obtain ⟨l, s₂, e2, h⟩ := hh
  obtain rfl := ld_ok e2
  have hh := ok_bind h
  clear h
  obtain ⟨b, s₃, e3, h⟩ := hh
  obtain ⟨rfl, hb⟩ := readBytes_size e3
  exact write_kept h (by omega)

theorem memmove (a b c d e : Nat) : Kept (Sys.memmove a b c d e) := by
  unfold Sys.memmove
  exact bind (chargeMemOp _) fun _ => bind (setR0 _) fun _ => memmoveCore _ _ _

theorem memcpy (a b c d e : Nat) : Kept (Sys.memcpy a b c d e) := by
  unfold Sys.memcpy
  exact bind (chargeMemOp _) fun _ => bind (setR0 _) fun _ =>
    ite (bind (fail _) fun _ => memmoveCore _ _ _) (memmoveCore _ _ _)

theorem memset (a b c d e : Nat) : Kept (Sys.memset a b c d e) := by
  unfold Sys.memset
  refine bind (setR0 _) fun _ => bind (chargeMemOp _) fun _ => ?_
  by_cases hz : c = 0
  · simp only [hz, ite_true]; exact pure _
  simp only [hz, ite_false]
  intro s u s' hv h
  have hh := ok_bind h
  clear h
  obtain ⟨ls, s₁, e1, h⟩ := hh
  obtain ⟨rfl, k, rfl, fit⟩ := mutSlice_ok hz hv e1
  dsimp only at h
  refine write_kept h ?_
  have sz : (ByteArray.mk (Array.replicate c (UInt8.ofNat (b % 256)))).size = c := by
    show (Array.replicate _ _).size = _; simp
  rw [sz]; exact fit

theorem memcmp (a b c d e : Nat) : Kept (Sys.memcmp a b c d e) := by
  unfold Sys.memcmp
  refine bind (setR0 _) fun _ => bind (chargeMemOp _) fun _ => bind (sliceLd _ _ _) fun _ =>
    bind (sliceLd _ _ _) fun _ => ?_
  intro s u s' hv h
  have hh := ok_bind h
  clear h
  obtain ⟨ls, s₁, e1, h⟩ := hh
  obtain ⟨rfl, k, rfl, fit⟩ := mutOne_ok (by decide) hv e1
  dsimp only at h
  have hh := ok_bind h
  clear h
  obtain ⟨x, s₂, e2, h⟩ := hh
  obtain rfl := readSlice_ok e2
  have hh := ok_bind h
  clear h
  obtain ⟨y, s₃, e3, h⟩ := hh
  obtain rfl := readSlice_ok e3
  refine write_kept h ?_
  have sz : ∀ v, (Bytes.le 4 v).size = 4 := fun v => by simp [Bytes.le, Bytes.zeros, Bytes.size_mk]
  rw [sz]; exact fit

theorem log (a b c d e : Nat) : Kept (Sys.log a b c d e) := by
  unfold Sys.log
  exact bind (charge _) fun _ => bind (translateString _ _) fun _ => setR0 _

theorem log64 (a b c d e : Nat) : Kept (Sys.log64 a b c d e) := by
  unfold Sys.log64; exact bind (charge _) fun _ => setR0 _

theorem logComputeUnits (a b c d e : Nat) : Kept (Sys.logComputeUnits a b c d e) := by
  unfold Sys.logComputeUnits; exact bind (charge _) fun _ => setR0 _

theorem logPubkey (a b c d e : Nat) : Kept (Sys.logPubkey a b c d e) := by
  unfold Sys.logPubkey
  exact bind (charge _) fun _ => bind (ld _ _ _) fun _ => setR0 _

theorem getStackHeight (a b c d e : Nat) : Kept (Sys.getStackHeight a b c d e) := by
  unfold Sys.getStackHeight
  exact bind (charge _) fun _ => bind (same fun s a s' e => by cases e; exact ⟨rfl, rfl⟩) fun _ => setR0 _

end Kept

end SolanaLift.Cpi
