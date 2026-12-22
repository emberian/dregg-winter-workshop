import SailBridge.Region
import LeanRV64D.Step

/-!
# Runs of the model, composed

`Wp m σ P`: Sail's action `m`, run from `σ` by the sequential interpreter, ends in a value and a state of
`P`. One rule per constructor of the model's do-blocks (`wp_bind`, `wp_read`, `wp_write`, ...) and per
constructor of its early-return blocks (`wpe_*`) walks a function in its own order, one call at a time, each
call by the theorem about it (`wp_ok`). `Reads m σ`: `m` returns and leaves `σ` as it was; the
tactic `reads` proves it for code that only reads registers of a complete state.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

/-- `σ` with the register `r` holding `v`. -/
def setR (σ : SState) (r : Register) (v : RegisterType r) : SState := { σ with regs := σ.regs.insert r v }

theorem setR_same (σ : SState) (r : Register) (v : RegisterType r) : (setR σ r v).regs.get? r = some v := by simp [setR]
theorem setR_other {σ : SState} {r r' : Register} (v : RegisterType r) (h : r ≠ r') :
    (setR σ r v).regs.get? r' = σ.regs.get? r' := by
  have : (r == r') = false := by simpa using h
  simp [setR, Std.ExtDHashMap.get?_insert, this]
theorem write_setR (σ : SState) (r : Register) (v : RegisterType r) : seq (writeReg r v) σ = .ok () (setR σ r v) :=
  writeReg_eq σ r v

def Wp {α : Type} (m : SailM α) (σ : SState) (P : α → SState → Prop) : Prop :=
  ∃ a σ', seq m σ = .ok a σ' ∧ P a σ'

section
variable {α β : Type} {σ : SState}

theorem wp_ok {m : SailM α} {a : α} {σ' : SState} {P : α → SState → Prop} (h : seq m σ = .ok a σ') (hp : P a σ') :
    Wp m σ P := ⟨a, σ', h, hp⟩

theorem wp_pure {a : α} {P : α → SState → Prop} (h : P a σ) : Wp (pure a) σ P := ⟨a, σ, rfl, h⟩

theorem wp_bind {x : SailM α} {f : α → SailM β} {P : β → SState → Prop}
    (h : Wp x σ fun a σ' => Wp (f a) σ' P) : Wp (x >>= f) σ P := by
  obtain ⟨a, σ1, h1, b, σ2, h2, hp⟩ := h
  refine ⟨b, σ2, ?_, hp⟩
  rw [seq_bind]; simp only [bind, EStateM.bind, h1]; exact h2

theorem wp_read {r : Register} {v : RegisterType r} {P : RegisterType r → SState → Prop}
    (h : σ.regs.get? r = some v) (hp : P v σ) : Wp (readReg r) σ P := ⟨v, σ, readReg_eq h, hp⟩

theorem wp_write {r : Register} {v : RegisterType r} {P : Unit → SState → Prop}
    (hp : P () (setR σ r v)) : Wp (writeReg r v) σ P := ⟨(), _, write_setR σ r v, hp⟩

theorem wp_ifTrue {c : Bool} {x y : SailM α} {P : α → SState → Prop} (hc : c = true) (h : Wp x σ P) :
    Wp (if c = true then x else y) σ P := by rw [if_pos hc]; exact h
theorem wp_ifFalse {c : Bool} {x y : SailM α} {P : α → SState → Prop} (hc : c = false) (h : Wp y σ P) :
    Wp (if c = true then x else y) σ P := by rw [if_neg (by rw [hc]; exact Bool.false_ne_true)]; exact h

theorem Wp.mono {m : SailM α} {P Q : α → SState → Prop} (h : Wp m σ P) (hq : ∀ a σ', P a σ' → Q a σ') : Wp m σ Q := by
  obtain ⟨a, σ', h1, h2⟩ := h; exact ⟨a, σ', h1, hq _ _ h2⟩

/-! ## Early-return blocks -/

theorem wpe_lift {x : SailM α} {k : α → SailME β β} {P : β → SState → Prop}
    (h : Wp x σ fun a σ' => Wp (SailME.run (k a)) σ' P) :
    Wp (SailME.run (Sail.ArchSem.FreeM.bind (Free.lift x) k)) σ P := by
  have e : SailME.run (Sail.ArchSem.FreeM.bind (Free.lift x) k) = x >>= fun a => SailME.run (k a) := Free.run_bind_lift x k
  rw [e]; exact wp_bind h

theorem wpe_assoc {γ : Type} {x : SailME β α} {g : α → SailME β γ} {k : γ → SailME β β} {P : β → SState → Prop}
    (h : Wp (SailME.run (Sail.ArchSem.FreeM.bind x fun a => Sail.ArchSem.FreeM.bind (g a) k)) σ P) :
    Wp (SailME.run (Sail.ArchSem.FreeM.bind (Sail.ArchSem.FreeM.bind x g) k)) σ P := by
  rw [Free.bind_assoc]; exact h

theorem wpe_pure_bind {a : α} {k : α → SailME β β} {P : β → SState → Prop} (h : Wp (SailME.run (k a)) σ P) :
    Wp (SailME.run (Sail.ArchSem.FreeM.bind (Sail.ArchSem.FreeM.pure a) k)) σ P := h

theorem wpe_pure {b : β} {P : β → SState → Prop} (h : P b σ) : Wp (SailME.run (Sail.ArchSem.FreeM.pure b)) σ P :=
  ⟨b, σ, rfl, h⟩

theorem wpe_ifTrue {c : Bool} {x y : SailME β β} {P : β → SState → Prop} (hc : c = true) (h : Wp (SailME.run x) σ P) :
    Wp (SailME.run (if c = true then x else y)) σ P := by rw [if_pos hc]; exact h
theorem wpe_ifFalse {c : Bool} {x y : SailME β β} {P : β → SState → Prop} (hc : c = false) (h : Wp (SailME.run y) σ P) :
    Wp (SailME.run (if c = true then x else y)) σ P := by rw [if_neg (by rw [hc]; exact Bool.false_ne_true)]; exact h

/-! ## Code that only reads -/

/-- `m` returns, and leaves the state as it was. -/
def Reads (m : SailM α) (σ : SState) : Prop := ∃ a, seq m σ = .ok a σ

theorem reads_pure {a : α} : Reads (pure a) σ := ⟨a, rfl⟩
theorem reads_bind {x : SailM α} {f : α → SailM β} (h : Reads x σ) (hf : ∀ a, Reads (f a) σ) : Reads (x >>= f) σ := by
  obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := hf a
  refine ⟨b, ?_⟩; rw [seq_bind]; simp only [bind, EStateM.bind, ha]; exact hb
theorem reads_reg (hC : Complete σ) (r : Register) : Reads (readReg r) σ := ⟨_, readReg_complete hC r⟩
theorem reads_ite {c : Bool} {x y : SailM α} (hx : Reads x σ) (hy : Reads y σ) :
    Reads (if c = true then x else y) σ := by split <;> assumption
theorem reads_and {x y : SailM Bool} (hx : Reads x σ) (hy : Reads y σ) : Reads (andM x y) σ :=
  reads_bind hx fun a => by cases a <;> first | exact reads_pure | exact hy
theorem reads_or {x y : SailM Bool} (hx : Reads x σ) (hy : Reads y σ) : Reads (orM x y) σ :=
  reads_bind hx fun a => by cases a <;> first | exact hy | exact reads_pure

theorem wp_reads {m : SailM α} {P : α → SState → Prop} (h : Reads m σ) (hp : ∀ a, P a σ) : Wp m σ P := by
  obtain ⟨a, ha⟩ := h; exact ⟨a, σ, ha, hp a⟩

end

/-- `Reads` for code that only reads registers: `hC` the completeness of the state, `ts` theorems for calls. -/
syntax "reads" ident ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| reads $hC:ident) => `(tactic| reads $hC [])
  | `(tactic| reads $hC:ident [$ts,*]) => `(tactic| (repeat' (first
      | exact reads_pure
      | exact reads_reg $hC _
      $[| exact $ts]*
      | refine reads_and ?_ ?_
      | refine reads_or ?_ ?_
      | refine reads_ite ?_ ?_
      | refine reads_bind ?_ fun _ => ?_)))

theorem reads_zicsr {σ : SState} : Reads (currentlyEnabled .Ext_Zicsr) σ := by
  unfold currentlyEnabled; exact reads_pure
theorem reads_S {σ : SState} (hC : Complete σ) : Reads (currentlyEnabled .Ext_S) σ := by
  unfold currentlyEnabled; reads hC [reads_zicsr]
theorem reads_Sstc {σ : SState} (hC : Complete σ) : Reads (currentlyEnabled .Ext_Sstc) σ := by
  unfold currentlyEnabled; reads hC [reads_S hC]
theorem reads_Sv39 {σ : SState} (hC : Complete σ) : Reads (currentlyEnabled .Ext_Sv39) σ := by
  unfold currentlyEnabled; reads hC [reads_S hC]
theorem reads_Sv32 {σ : SState} (hC : Complete σ) : Reads (currentlyEnabled .Ext_Sv32) σ := by
  unfold currentlyEnabled; reads hC [reads_S hC]
theorem reads_H {σ : SState} (hC : Complete σ) : Reads (currentlyEnabled .Ext_H) σ := by
  unfold currentlyEnabled; reads hC [reads_S hC, reads_Sv39 hC, reads_Sv32 hC]
theorem reads_Sscofpmf {σ : SState} : Reads (currentlyEnabled .Ext_Sscofpmf) σ := by
  unfold currentlyEnabled hartSupports; exact ⟨false, rfl⟩
theorem sdtrig_off {σ : SState} : seq (currentlyEnabled .Ext_Sdtrig) σ = .ok false σ := by
  unfold currentlyEnabled hartSupports; rfl

theorem reads_mask {σ : SState} (hC : Complete σ) (i) : Reads (supported_interrupts_mask i) σ := by
  unfold supported_interrupts_mask; reads hC [reads_Sscofpmf]

theorem reads_mipRead {σ : SState} (hC : Complete σ) : Reads (read_mip .IncludePlatformInterrupts) σ := by
  unfold read_mip external_interrupts_pending sig_external_interrupts_pending supervisor_software_interrupt_pending
    sig_supervisor_software_interrupt_pending selected_vgein_in_hgeip
  reads hC [reads_S hC, reads_H hC, reads_mask hC _]

end RvLift.SailBridge
