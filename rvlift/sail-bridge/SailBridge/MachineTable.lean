import SailBridge.TableCsr
import Dsig.Tactics.StdAxioms

/-!
# The machine's table

`machineTable`: the interrupt lines, the pending set and its order, the traps, `mret` and the CSRs, every entry derived from the
official Sail model (`derive_term`, whose theorem beside each entry says what it is of the model). `csr_checks` and `csr_illegal`:
which CSR instructions Sail lets machine mode execute.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa
namespace RvLift.SailBridge
set_option linter.unusedSimpArgs false

/-- The CSRs a bare-metal program reads, and those it writes. -/
def machineCsr (num : BitVec 12) : Option (PTerm × Option Writes) :=
  match num.toNat with
  | 0x300 => some (mstatusRead, some mstatusWrite)
  | 0x301 => some (misaRead, none)
  | 0x304 => some (mieRead, some mieWrite)
  | 0x305 => some (mtvecRead, some mtvecWrite)
  | 0x340 => some (mscratchRead, some mscratchWrite)
  | 0x341 => some (mepcRead, some mepcWrite)
  | 0x342 => some (mcauseRead, none)
  | 0x343 => some (mtvalRead, some mtvalWrite)
  | 0x344 => some (mipKept, some mipWrite)
  | 0x34a => some (mtinstRead, some mtinstWrite)
  | 0x34b => some (mtval2Read, some mtval2Write)
  | 0xb00 => some (mcycleRead, some mcycleWrite)
  | 0xb02 => some (minstretRead, some minstretWrite)
  | 0xf14 => some (mhartidRead, none)
  | _ => none

/-- **The machine's table**, derived from Sail. -/
def machineTable : PrivTable where
  lines := linesTable
  pending := pendingTerm
  order := irqOrder
  trap
    | .illegal => illegalEntry
    | .ebreak => ebreakEntry
    | .ecallM => ecallEntry
    | .irq code => irqEntry code
  mret := mretEntry
  csr := machineCsr

/-- The numbers of the table. -/
def csrNums : List (BitVec 12) := [0x300#12, 0x301#12, 0x304#12, 0x305#12, 0x340#12, 0x341#12, 0x342#12, 0x343#12,
  0x344#12, 0x34a#12, 0x34b#12, 0xb00#12, 0xb02#12, 0xf14#12]

theorem machineCsr_mem {num : BitVec 12} {e} (h : machineCsr num = some e) : num ∈ csrNums := by
  have key : ∀ n : Nat, n < 4096 → ∀ e, machineCsr (BitVec.ofNat 12 n) = some e → BitVec.ofNat 12 n ∈ csrNums := by
    intro n hn e h
    unfold machineCsr at h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h
    split at h
    all_goals first | (cases h; done) | decide
  have := key num.toNat num.isLt e (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact h)
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- What the table's entry for a number is of the model. -/
theorem machineCsr_reads {num : BitVec 12} {r w} (h : machineCsr num = some (r, w)) : ReadIs num r := by
  have hm := machineCsr_mem h
  simp only [csrNums, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases h
  · exact mstatusRead.eq
  · exact misaRead.eq
  · exact mieRead.eq
  · exact mtvecRead.eq
  · exact mscratchRead.eq
  · exact mepcRead.eq
  · exact mcauseRead.eq
  · exact mtvalRead.eq
  · exact mipKept.eq
  · exact mtinstRead.eq
  · exact mtval2Read.eq
  · exact mcycleRead.eq
  · exact minstretRead.eq
  · exact mhartidRead.eq

theorem machineCsr_writes {num : BitVec 12} {r w} (h : machineCsr num = some (r, some w)) : WriteIs num w := by
  have hm := machineCsr_mem h
  simp only [csrNums, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases h
  · exact mstatusWrite.eq
  · exact mieWrite.eq
  · exact mtvecWrite.eq
  · exact mscratchWrite.eq
  · exact mepcWrite.eq
  · exact mtvalWrite.eq
  · exact mipWrite.eq
  · exact mtinstWrite.eq
  · exact mtval2Write.eq
  · exact mcycleWrite.eq
  · exact minstretWrite.eq

/-! ## Access -/

/-- Whether an access writes, in the model's terms. -/
def Writing (a : CSRAccessType) : Bool := a == .CSRWrite || a == .CSRReadWrite

theorem csrReadOnly_eq (num : BitVec 12) : (csrAccess num == 0b11#2) = csrReadOnly num := rfl

theorem stateen_ok {num : BitVec 12} (hm : num ∈ csrNums) (a : CSRAccessType) (σ : SState) :
    seq (stateen_allows_CSR_access num .Machine a) σ = .ok true σ := by
  simp only [csrNums, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Machine mode may access every CSR of the table, unless it writes a read-only number. -/
theorem csr_checks {rs} {σ : SState} (h : MRegion rs σ) {num : BitVec 12} (hm : num ∈ csrNums) (a : CSRAccessType)
    (hw : (Writing a && csrReadOnly num) = false) : seq (check_CSR_result num .Machine a) σ = .ok (.CSR_Check_OK ()) σ := by
  obtain ⟨xmisa, hmisa, isa_c, isa_h, isa_i, isa_m, isa_s, isa_u⟩ := h.misa
  have hacc : check_CSR_access num a = true := by
    unfold check_CSR_access; rw [csrReadOnly_eq]; unfold Writing at hw; rw [hw]; rfl
  have hst := stateen_ok hm a σ
  refine eq_of_wp ?_
  unfold check_CSR_result
  simp only [csrNums, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
    walk [hacc, hst, @on_H] unfolding [check_CSR, check_CSR_priv, privLevel_to_CSR_privbits, is_CSR_accessible]
    exact ⟨rfl, rfl⟩)

/-- Writing a read-only number is illegal, whatever the number. -/
theorem csr_illegal {σ : SState} (num : BitVec 12) (a : CSRAccessType) (hw : (Writing a && csrReadOnly num) = true) :
    seq (check_CSR_result num .Machine a) σ = .ok (.CSR_Illegal ()) σ := by
  have hacc : check_CSR_access num a = false := by
    unfold check_CSR_access; rw [csrReadOnly_eq]; unfold Writing at hw; rw [hw]; rfl
  have hp : zopz0zKzJ_u 0b11#2 (csrPriv num) = true := by
    generalize csrPriv num = p; revert p; decide
  refine eq_of_wp ?_
  unfold check_CSR_result
  walk [hacc, hp] unfolding [check_CSR, check_CSR_priv, privLevel_to_CSR_privbits]
  exact ⟨rfl, rfl⟩

end RvLift.SailBridge

#assert_std_axioms RvLift.SailBridge.linesTable.eq RvLift.SailBridge.pendingTerm.eq RvLift.SailBridge.irqOrder.eq RvLift.SailBridge.irqEntry.eq
  RvLift.SailBridge.illegalEntry.eq RvLift.SailBridge.ebreakEntry.eq RvLift.SailBridge.ecallEntry.eq RvLift.SailBridge.mretEntry.eq
  RvLift.SailBridge.machineCsr_reads RvLift.SailBridge.machineCsr_writes RvLift.SailBridge.csr_checks RvLift.SailBridge.csr_illegal
