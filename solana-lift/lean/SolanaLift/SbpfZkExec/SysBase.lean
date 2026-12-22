-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SbpfZkExec.Step

/-!
# Syscalls: units, results and byte lists

What every syscall proof uses: charging units (`StRel.consume`), ending with `r0` set
(`StRel.ret0`), changing memory (`StRel.withMem`), and the byte lists of byte arrays.
-/

namespace SolanaLift.SbpfZkExec

open PanZk.Zkvm
open Trjitt

set_option autoImplicit false

section

variable {cfg : SbpfWordSem.Cfg} {ro : SbpfWordSem.Bytes} {s : SbpfWordSem.St} {st : Sbpf.VmState}

theorem consume_eq_some {w : Word} {s1 : SbpfWordSem.St}
    (h : SbpfWordSem.consume cfg s w = some s1) :
    s.cu.toNat + w.toNat ≤ cfg.budget.toNat ∧ s1 = { s with cu := s.cu + w } := by
  simp only [SbpfWordSem.consume, Option.ite_none_right_eq_some, Option.some.injEq] at h
  exact ⟨h.1, h.2.symm⟩

/-- A charge the word machine makes, the reference machine makes. -/
theorem StRel.consume (hok : CfgOk cfg) (h : StRel cfg ro s st) {cost : UInt64} {w : Word}
    {s1 : SbpfWordSem.St} (hw : cost.toBitVec = w)
    (hc : SbpfWordSem.consume cfg s w = some s1) :
    ∃ st1, SvmSyscalls.consumeCu st cost = some st1 ∧ StRel cfg ro s1 st1 ∧ st1.mem = st.mem ∧
      st1.regs = st.regs := by
  obtain ⟨hle, rfl⟩ := consume_eq_some hc
  have hb := hok.budget
  have hcu := h.cu
  have hcost : cost.toNat = w.toNat := congrArg BitVec.toNat hw
  have hnn : ¬ st.cu < 0 := by
    rw [Int64.lt_iff_toInt_lt, hcu]
    have h0 : (0 : Int64).toInt = 0 := by decide
    omega
  have hu : st.cu.toUInt64.toNat = cfg.budget.toNat - s.cu.toNat := by
    have e : st.cu.toInt = st.cu.toUInt64.toBitVec.toInt := rfl
    rw [e, BitVec.toInt_eq_toNat_cond] at hcu
    have hl := st.cu.toUInt64.toBitVec.isLt
    show st.cu.toUInt64.toBitVec.toNat = _
    split at hcu <;> omega
  have hg : ¬ cost > st.cu.toUInt64 := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hu]
    omega
  have hs : (s.cu + w).toNat = s.cu.toNat + w.toNat := by
    rw [BitVec.toNat_add]; omega
  refine ⟨{ st with cu := Int64.ofUInt64 (st.cu.toUInt64 - cost) }, ?_,
    { h with cu_le := ?_, cu := ?_ }, rfl, rfl⟩
  · simp only [SvmSyscalls.consumeCu, hnn, hg, decide_false, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte]
  · show (s.cu + w).toNat ≤ _
    omega
  · show (st.cu.toUInt64 - cost).toBitVec.toInt = _ - ((s.cu + w).toNat : Int)
    have hsub : (st.cu.toUInt64 - cost).toNat = st.cu.toUInt64.toNat - cost.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.not_lt.mp hg)
    rw [BitVec.toInt_eq_toNat_of_lt (by
      show 2 * (st.cu.toUInt64 - cost).toNat < _
      omega)]
    show ((st.cu.toUInt64 - cost).toNat : Int) = _
    omega

/-- `r0` set. -/
theorem StRel.ret0 (h : StRel cfg ro s st) {v : UInt64} {w : Word} {s' : SbpfWordSem.St}
    (hv : v.toBitVec = w) (hr : SbpfWordSem.ret0 s w = some s') :
    StRel cfg ro s' (st.setReg 0 v) := by
  cases hr
  subst hv
  exact h.setReg (r := 0) (by decide) v.toBitVec

theorem StRel.withMem (h : StRel cfg ro s st) {mem : SbpfWordSem.Bytes} {m : Sbpf.GuestMem}
    (hm : MemRel cfg mem ro m) : StRel cfg ro { s with mem := mem } { st with mem := m } :=
  { h with mem := hm }

/-- Register `r`, for the literals the handler reads. -/
theorem StRel.reg_bv (h : StRel cfg ro s st) {r : Nat} (hr : r ≤ 10) :
    (st.getReg (reg r)).toBitVec = s.regs r := by
  rw [h.getReg hr]

end

theorem memOpCost_refines (n : UInt64) :
    (SvmSyscalls.memOpCuCost n).toBitVec = SbpfWordSem.memOpCost n.toBitVec := by
  simp only [SvmSyscalls.memOpCuCost, SbpfWordSem.memOpCost, ge_iff_le, UInt64.le_iff_toBitVec_le]
  split
  · next h => exact (ite_eq_left h).symm
  · next h => exact (ite_eq_right h).symm

/-! ## Byte lists -/

theorem byteArray_toList_loop (b : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  fun_induction ByteArray.toList.loop b i r with
  | case1 i r h ih =>
    have hi : i < b.data.toList.length := by simpa using h
    have hg : b.get! i = b.data.toList[i] := by
      show b.data[i]! = _
      rw [getElem!_pos b.data i (by simpa using hi)]
      simp
    rw [ih, List.drop_eq_getElem_cons hi, hg]
    simp
  | case2 i r h =>
    have hi : b.data.toList.length ≤ i := by simpa using h
    rw [List.drop_eq_nil_of_le hi, List.append_nil]

theorem byteArray_toList (b : ByteArray) : b.toList = b.data.toList := by
  rw [ByteArray.toList, byteArray_toList_loop]
  simp

theorem byteList_length (b : ByteArray) : (byteList b).length = b.size := by
  simp [byteList, byteArray_toList]

theorem byteList_append (a b : ByteArray) : byteList (a ++ b) = byteList a ++ byteList b := by
  simp [byteList, byteArray_toList]

theorem byteList_inj {a b : ByteArray} : byteList a = byteList b ↔ a = b := by
  constructor
  · intro h
    simp only [byteList, byteArray_toList] at h
    have := (List.map_inj_right (fun x y (e : UInt8.toBitVec x = UInt8.toBitVec y) =>
      UInt8.toBitVec_inj.mp e)).mp h
    exact ByteArray.ext (Array.toList_inj.mp this)
  · rintro rfl; rfl

theorem byteList_extract (b : ByteArray) (i j : Nat) :
    byteList (b.extract i j) = ((byteList b).drop i).take (j - i) := by
  simp [byteList, byteArray_toList, List.map_take, List.map_drop]

/-! ## The handler at one syscall number -/

open SvmSyscalls in
/-- Rewrite `solanaBuiltinSyscallHandler c h st`, `h` one of the syscall numbers, to the branch the
handler takes, and simplify that with the given facts. -/
macro "syscall_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [solanaBuiltinSyscallHandler, handleMainnetSyscall, handleSysvarSyscall,
    handlePdaSyscall, SYS_ABORT, SYS_SOL_PANIC, SYS_SOL_LOG,
    SYS_SOL_LOG_64, SYS_SOL_LOG_COMPUTE_UNITS, SYS_SOL_MEMCPY,
    SYS_SOL_MEMMOVE, SYS_SOL_MEMSET, SYS_SOL_MEMCMP,
    SYS_SOL_GET_CLOCK_SYSVAR, SYS_SOL_GET_RENT_SYSVAR, SYS_SOL_GET_SYSVAR,
    SYS_SOL_SHA256, SYS_SOL_SET_RETURN_DATA, SYS_SOL_GET_RETURN_DATA,
    SYS_SOL_LOG_PUBKEY, SYS_SOL_LOG_DATA, SYS_SOL_GET_STACK_HEIGHT,
    SYS_SOL_CREATE_PROGRAM_ADDRESS, SYS_SOL_TRY_FIND_PROGRAM_ADDRESS, $ls,*])

end SolanaLift.SbpfZkExec
