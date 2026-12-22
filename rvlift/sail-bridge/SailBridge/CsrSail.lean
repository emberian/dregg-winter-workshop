import SailBridge.DecodeM

/-!
# A CSR instruction is Sail's

`csr_sail`: from a bare-metal state, Sail's `execute` of a CSR form of the table reads the old value, writes the
legalised new one, puts the old one in `rd` and retires; `csr_sail_illegal`: a write to a read-only number is an illegal instruction.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa
namespace RvLift.SailBridge
set_option linter.unusedSimpArgs false

/-- The access a CSR form makes, in Sail's terms. -/
def accessOf (op : CsrOp) (rd : Reg) (src : Reg ⊕ BitVec 5) : CSRAccessType :=
  csr_access_type (sailCsr op) (rix rd == zreg) (match src with | .inl r => rix r == zreg | .inr i => i == zeros (n := 5))

theorem rix_zero (r : Reg) : (rix r == zreg) = (r == 0) := by
  fin32_cases r <;> rfl

theorem writing_accessOf (op : CsrOp) (rd : Reg) (src : Reg ⊕ BitVec 5) : Writing (accessOf op rd src) = csrWrites op src := by
  unfold accessOf
  rw [rix_zero]
  cases src with
  | inl r =>
    simp only [rix_zero]
    cases op <;> cases h1 : (rd == 0) <;> cases h2 : (r == 0) <;> simp [csrWrites, sailCsr, csr_access_type, Writing, h2, bne] <;> rfl
  | inr i =>
    have : (i == zeros (n := 5)) = (i == 0) := rfl
    simp only [this]
    cases op <;> cases h1 : (rd == 0) <;> cases h2 : (i == 0) <;> simp [csrWrites, sailCsr, csr_access_type, Writing, h2, bne] <;> first | rfl | simpa using h2

/-- The three accesses: a write reads only when `rd` is there to take the old value. -/
theorem access_cases (op : CsrOp) (rd : Reg) (src : Reg ⊕ BitVec 5) :
    (accessOf op rd src = .CSRRead ∧ csrWrites op src = false) ∨ (accessOf op rd src = .CSRWrite ∧ csrWrites op src = true ∧ op = .rw ∧ rd = 0) ∨
      (accessOf op rd src = .CSRReadWrite ∧ csrWrites op src = true) := by
  have hW := writing_accessOf op rd src
  cases h : accessOf op rd src <;> rw [h] at hW
  · exact .inl ⟨rfl, hW.symm⟩
  · refine .inr (.inl ⟨rfl, hW.symm, ?_⟩)
    unfold accessOf at h
    rw [rix_zero] at h
    generalize (match src with | .inl r => rix r == zreg | .inr i => i == zeros (n := 5)) = z at h
    cases op <;> cases h1 : (rd == 0) <;> rw [h1] at h <;> simp only [sailCsr, csr_access_type] at h
    · cases h
    · exact ⟨rfl, by simpa using h1⟩
    all_goals (cases z <;> cases h)
  · exact .inr (.inr ⟨rfl, hW.symm⟩)

/-- The operand of a CSR form. -/
def srcVal (s : State) : Reg ⊕ BitVec 5 → Word
  | .inl r => s.reg r
  | .inr i => i.setWidth 64

/-- Both forms run `doCSR` on the operand's value. -/
theorem csr_exec {σ : SState} {s : State} (hA : Agrees σ s) (op : CsrOp) (rd : Reg) (src : Reg ⊕ BitVec 5) (num : BitVec 12) :
    seq (execute (csrOf op rd src num)) σ = seq (doCSR num (srcVal s src) (rix rd) (sailCsr op) (accessOf op rd src)) σ := by
  cases src with
  | inl r =>
    show seq (execute_CSRReg num (rix r) (rix rd) (sailCsr op)) σ = _
    unfold execute_CSRReg
    simp only [bind, seq_freeBind, EStateM.bind, rX_bits_eq σ s hA r]; rfl
  | inr i => rfl

theorem csr_sail_illegal {σ : SState} {m : MState} (hc : MCorr σ m) (hp : m.priv = .M) {op rd src num}
    (hw : (csrWrites op src && csrReadOnly num) = true) :
    seq (execute (csrOf op rd src num)) σ = .ok (.Illegal_Instruction ()) σ := by
  have hpriv : σ.regs.get? Register.cur_privilege = some .Machine := by rw [hc.priv, hp]; rfl
  rw [csr_exec hc.user.regs]
  have hi := csr_illegal (σ := σ) num (accessOf op rd src) (by rw [writing_accessOf]; exact hw)
  refine eq_of_wp ?_
  unfold doCSR
  walk [hi]
  exact ⟨rfl, rfl⟩

/-- Sail's state after a CSR write. -/
def csrState (num : BitVec 12) (ws : Writes) (m : MState) (v : Word) (σ : SState) : SState :=
  if num = 0xb02 then setR (Writes.sail ws m v σ) .minstret_increment false else Writes.sail ws m v σ

/-- What a CSR instruction reads into `rd`. -/
def csrDest (num : BitVec 12) (r : PTerm) (m : MState) : Word := if num = 0x344 then mipRead.eval m 0 else r.eval m 0

def csrNew (op : CsrOp) (old v : Word) : Word := match op with | .rw => v | .rs => old ||| v | .rc => old &&& ~~~v

/-- Sail's state after a CSR form's write, if it makes one. -/
def csrAfter (writes : Bool) (w : Option Writes) (num : BitVec 12) (m : MState) (v : Word) (σ : SState) : SState :=
  match writes, w with
  | true, some ws => csrState num ws m v σ
  | _, _ => σ

theorem csr_sail {rs} {σ : SState} {m : MState} (h : MRegion rs σ) (hc : MCorr σ m) (hp : m.priv = .M) {op rd src num} {r : PTerm}
    {w : Option Writes} (ht : machineCsr num = some (r, w)) (hw : (csrWrites op src && csrReadOnly num) = false)
    (hs : csrWrites op src = true → w.isSome) :
    seq (execute (csrOf op rd src num)) σ = .ok RETIRE_SUCCESS (setX
      (csrAfter (csrWrites op src) w num m (csrNew op (r.eval m 0) (srcVal m.u src)) σ) rd (csrDest num r m)) := by
  have hm := machineCsr_mem ht
  have hchk := csr_checks h hm (accessOf op rd src) (by rw [writing_accessOf]; exact hw)
  have hread := machineCsr_reads ht rs σ m 0 h hc hp
  have hmip := mipRead.eq rs σ m 0 h hc hp
  have hpriv : σ.regs.get? Register.cur_privilege = some .Machine := by rw [hc.priv, hp]; rfl
  rw [csr_exec hc.user.regs]
  have hext : ∀ a, ext_check_CSR num .Machine a = true := fun _ => rfl
  have hx := fun τ => wX_bits_eq τ rd
  generalize srcVal m.u src = v
  have hwr : ∀ ws, w = some ws → ∀ v, ∃ f, seq (write_CSR num v) σ = .ok (.Ok f) (csrState num ws m v σ) := by
    rintro ws rfl v
    obtain ⟨_, _, h1, ⟨f, rfl⟩, rfl⟩ := machineCsr_writes ht rs σ m v h hc hp
    exact ⟨f, h1⟩
  -- the value for `rd`, whatever the old value `o` in hand
  have hdest : ∀ o : BitVec 64, (o = r.eval m 0 ∨ rd = 0) → ∀ (σ' : SState), setX σ' rd (if num = 0x344 then mipRead.eval m 0 else o) =
      setX σ' rd (csrDest num r m) := by
    rintro o (rfl | rfl) σ'
    · rfl
    · simp [setX]
  refine eq_of_wp ?_
  unfold doCSR
  rcases access_cases op rd src with ⟨ha, hw1⟩ | ⟨ha, hw1, rfl, h0⟩ | ⟨ha, hw1⟩
  all_goals (rw [ha] at hchk ⊢; rw [hw1])
  · walk [hchk, hext, hread]
    simp only [csrNums, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      walk [hmip, hx]
      exact ⟨rfl, hdest _ (.inl rfl) _⟩)
  all_goals
    obtain ⟨ws, rfl⟩ := Option.isSome_iff_exists.1 (hs hw1)
    have hwr := hwr ws rfl
    walk [hchk, hext, hread]
    simp only [csrNums, List.mem_cons, List.not_mem_nil, or_false] at hm
  · obtain ⟨f, hf⟩ := hwr v
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      walk [hmip, hx, hf] unfolding [sailCsr]
      exact ⟨rfl, hdest (zeros (n := 64)) (.inr h0) _⟩)
  · obtain ⟨f, hf⟩ := hwr (csrNew op (r.eval m 0) v)
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases op <;> (
      walk [hmip, hx, hf] unfolding [sailCsr]
      exact ⟨rfl, hdest _ (.inl rfl) _⟩)

end RvLift.SailBridge
