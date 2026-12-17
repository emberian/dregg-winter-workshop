import SolanaLift.Refine.NoSyscalls
import Trjitt.Decompile.SymStep
import Svm.Spec.Runtime.Executor
import SolanaLift.Refine.Utf8

/-!
# trjitt's memory and log syscalls are the runtime's

`HandlerRel` asks, for each syscall trjitt's handler continues on, that the
runtime's handler `Svm.syscallHandler` completes from the related state and
leaves a related state. This file proves it one key at a time for trjitt's
`solanaBuiltinSyscallHandler`, restricted (`restrict`) to the keys whose
bodies `Svm` models without the host environment.

What the two sides agree on, key by key: the units charged (`consumeCu` and
`Svm.Sys.charge` of the same cost), the place each slice is translated to
(trjitt's regions are windows of `Svm`'s buffers, `MemRel`), the bytes read
and written, and register 0. The context `Svm.InvokeCtx` is left as it was.

What the two sides need to agree:

* `p.vasAdjust = false` (`ProgRel.vas`): a write never grows an account
  region, so `Svm.Memory.growForWrite` changes nothing.
* The same stack layout (`CfgRel`, from `ProgRel.gaps` and `ProgRel.frame`):
  trjitt's slice helpers translate a stack slice as the runtime does
  (`MemRegion.sliceOffset`, the 4 KiB gap frames of a v0 stack squeezed out),
  so every slice they resolve is the one `Svm.Memory.translate` resolves
  (`translate_stack_slice`), on a stack of any length.

The run corollary is `run_keyRel`; `keepGrowth` is how it carries the
account-growth total, which `StateRel` does not relate, through the run.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls

set_option autoImplicit false

/-! ## The restricted handler -/

/-- trjitt's handler `sys` on the keys in `keys`; any other key stops the
    program with `syscallAbort`. -/
def restrict (keys : List UInt32) (sys : SyscallHandler) : SyscallHandler := fun key t =>
  if key ∈ keys then sys key t else .halt .syscallAbort t

/-- A restriction that keeps the copy and log keys keeps the symbolic
    executor's assumption on its handler. -/
theorem sysOk_restrict {cfg : AgaveConfig} {keys : List UInt32} {sys : SyscallHandler}
    (h : Decompile.Sym.SysOk cfg sys) (hc : SYS_SOL_MEMCPY ∈ keys) (hl : SYS_SOL_LOG ∈ keys) :
    Decompile.Sym.SysOk cfg (restrict keys sys) := by
  refine ⟨fun t hc' hcost hpre => ?_, fun t hc' hcost hpre => ?_⟩
  · simpa [restrict, hc] using h.memcpy t hc' hcost hpre
  · simpa [restrict, hl] using h.log t hc' hcost hpre

/-- trjitt's machine configuration translates syscall slices as the runtime does for `p`: the same
    stack frame gaps and 4 KiB frames. `ProgRel` gives it for the verified program's
    configuration (`ProgRel.cfgRel`). -/
structure CfgRel (c : AgaveConfig) (p : Svm.Program) : Prop where
  gaps : c.enableStackFrameGaps = p.stackGaps
  frame : c.stackFrameSize = 4096

theorem ProgRel.cfgRel {prog : VerifiedProgram} {p : Svm.Program} (hp : ProgRel prog p) :
    CfgRel prog.cfg p :=
  ⟨hp.gaps, hp.frame⟩

/-! ## Running a syscall body of `Svm` -/

namespace Sys
open Svm Svm.Sys

/-- `x`, run from `s`, succeeds with `a` and leaves `s'`. -/
def Ret {α : Type} (x : SysM α) (s : SysState) (a : α) (s' : SysState) : Prop :=
  x.run.run s = (.ok a, s')

theorem Ret.bind {α β : Type} {x : SysM α} {f : α → SysM β} {s s₁ s₂ : SysState} {a : α} {b : β}
    (hx : Ret x s a s₁) (hf : Ret (f a) s₁ b s₂) : Ret (x >>= f) s b s₂ := by
  unfold Ret at *
  rw [ExceptT.run_bind, StateT.run_bind, hx]
  exact hf

theorem Ret.pure {α : Type} (a : α) (s : SysState) : Ret (Pure.pure a : SysM α) s a s := rfl
theorem Ret.get (s : SysState) : Ret (get : SysM SysState) s s s := rfl
theorem Ret.set (s s' : SysState) : Ret (set s' : SysM Unit) s () s' := rfl
theorem Ret.getMem (s : SysState) : Ret Sys.getMem s s.vm.mem s := rfl
theorem Ret.getCtx (s : SysState) : Ret Sys.getCtx s s.ctx s := rfl
theorem Ret.checkAlign (s : SysState) : Ret Sys.checkAlign s (!s.ctx.isDeprecated) s := rfl

/-- The state with another memory. -/
def withMem (s : SysState) (m : Memory) : SysState :=
  { s with vm := { s.vm with toMachine := s.vm.toMachine.setMem m } }

theorem withMem_self (s : SysState) : withMem s s.vm.mem = s := rfl

theorem Ret.setMem (m : Memory) (s : SysState) : Ret (Sys.setMem m) s () (withMem s m) := rfl

theorem Ret.ite_neg {α : Type} {c : Prop} [Decidable c] {x y : SysM α} {s s' : SysState} {a : α}
    (hc : ¬ c) (hy : Ret y s a s') : Ret (if c then x else y) s a s' := by
  rw [ite_eq_right hc]; exact hy

theorem Ret.ite_pos {α : Type} {c : Prop} [Decidable c] {x y : SysM α} {s s' : SysState} {a : α}
    (hc : c) (hx : Ret x s a s') : Ret (if c then x else y) s a s' := by
  rw [ite_eq_left hc]; exact hx

/-- The state after charging `c` units. -/
def withCu (s : SysState) (c : Nat) : SysState := { s with vm := { s.vm with cu := s.vm.cu - c } }

theorem Ret.charge {c : Nat} {s : SysState} (h : c ≤ s.vm.cu) :
    Ret (Sys.charge c) s () (withCu s c) := by
  unfold Sys.charge
  exact Ret.bind (Ret.get _) (Ret.ite_neg (by omega) (Ret.set _ _))

/-- The state with register 0 set. -/
def withR0 (s : SysState) (x : Nat) : SysState :=
  { s with vm := { s.vm with toMachine := s.vm.toMachine.setReg 0 (UInt64.ofNat x) } }

theorem Ret.setR0 (x : Nat) (s : SysState) : Ret (Sys.setR0 x) s () (withR0 s x) := rfl

theorem Ret.finishTranslate {l : Loc} {vaddr sz align : Nat} {store : Bool} {s : SysState}
    (hu : l.region ≠ .unmapped) (ha : s.ctx.isDeprecated = false → s.vm.mem.hostAddr l % align = 0) :
    Ret (Sys.finishTranslate (some l) vaddr sz align store) s l s := by
  unfold Sys.finishTranslate
  refine Ret.ite_neg (fun h => hu h.1) ?_
  refine Ret.bind (Ret.checkAlign _) (Ret.bind (Ret.getMem _) (Ret.ite_neg ?_ (Ret.pure _ _)))
  cases hd : s.ctx.isDeprecated
  · simp [ha hd]
  · simp

theorem Ret.ld {vaddr align sz : Nat} {s : SysState} {l : Loc} (hsz : sz ≤ longMax)
    (ht : s.vm.mem.translate s.memCfg (UInt64.ofNat vaddr) sz false = some l)
    (hu : l.region ≠ .unmapped) (ha : s.ctx.isDeprecated = false → s.vm.mem.hostAddr l % align = 0) :
    Ret (Sys.ld vaddr align sz) s l s := by
  unfold Sys.ld
  refine Ret.ite_neg (by omega) (Ret.bind (Ret.get _) ?_)
  rw [ht]
  exact Ret.finishTranslate hu ha

theorem Ret.sliceLd_zero {vaddr align : Nat} (s : SysState) : Ret (Sys.sliceLd vaddr align 0) s none s := by
  unfold Sys.sliceLd
  exact Ret.ite_neg (by unfold longMax; omega) (Ret.ite_pos rfl (Ret.pure _ _))

theorem Ret.sliceLd {vaddr align sz : Nat} {s : SysState} {l : Loc} (hsz : sz ≤ longMax)
    (hz : sz ≠ 0) (ht : s.vm.mem.translate s.memCfg (UInt64.ofNat vaddr) sz false = some l)
    (hu : l.region ≠ .unmapped) (ha : s.ctx.isDeprecated = false → s.vm.mem.hostAddr l % align = 0) :
    Ret (Sys.sliceLd vaddr align sz) s (some l) s := by
  unfold Sys.sliceLd
  exact Ret.ite_neg (by omega) (Ret.ite_neg hz (Ret.bind (Ret.ld hsz ht hu ha) (Ret.pure _ _)))

/-- With `virtual_address_space_adjustments` off a write grows nothing. -/
theorem growForWrite_off {cfg : MemCfg} (hv : cfg.vasAdjust = false) (m : Memory) (vaddr : U64)
    (n : Nat) : m.growForWrite cfg vaddr n = m := by
  unfold Memory.growForWrite
  simp [hv]

theorem Ret.touchSt {vaddr sz : Nat} {s : SysState} {l : Loc} (hv : s.memCfg.vasAdjust = false)
    (ht : s.vm.mem.translate s.memCfg (UInt64.ofNat vaddr) sz true = some l)
    (hu : l.region ≠ .unmapped) : Ret (Sys.touchSt vaddr sz) s () s := by
  unfold Sys.touchSt
  refine Ret.bind (Ret.get _) ?_
  simp only [growForWrite_off hv]
  refine Ret.bind (Ret.setMem _ _) ?_
  rw [withMem_self, ht]
  exact Ret.ite_neg (fun h => hu h.1) (Ret.pure _ _)

theorem Ret.st {vaddr align sz : Nat} {s : SysState} {l : Loc} (hv : s.memCfg.vasAdjust = false)
    (hsz : sz ≤ longMax) (ht : s.vm.mem.translate s.memCfg (UInt64.ofNat vaddr) sz true = some l)
    (hu : l.region ≠ .unmapped) (ha : s.ctx.isDeprecated = false → s.vm.mem.hostAddr l % align = 0) :
    Ret (Sys.st vaddr align sz) s l s := by
  unfold Sys.st
  refine Ret.ite_neg (by omega) (Ret.bind (Ret.get _) ?_)
  simp only [growForWrite_off hv]
  refine Ret.bind (Ret.setMem _ _) ?_
  rw [withMem_self, ht]
  exact Ret.finishTranslate hu ha

theorem Ret.sliceSt {vaddr align sz : Nat} {s : SysState} {l : Loc} (hv : s.memCfg.vasAdjust = false)
    (hsz : sz ≤ longMax) (hz : sz ≠ 0)
    (ht : s.vm.mem.translate s.memCfg (UInt64.ofNat vaddr) sz true = some l)
    (hu : l.region ≠ .unmapped) (ha : s.ctx.isDeprecated = false → s.vm.mem.hostAddr l % align = 0) :
    Ret (Sys.sliceSt vaddr align sz) s (some l) s := by
  unfold Sys.sliceSt
  exact Ret.ite_neg (by omega) (Ret.ite_neg hz (Ret.bind (Ret.st hv hsz ht hu ha) (Ret.pure _ _)))

/-- `translateMut` of one nonempty slice with alignment 1. -/
theorem Ret.translateMut_slice {vaddr sz : Nat} {s : SysState} {l : Loc}
    (hv : s.memCfg.vasAdjust = false) (hsz : sz ≤ longMax) (hz : sz ≠ 0)
    (ht : s.vm.mem.translate s.memCfg (UInt64.ofNat vaddr) sz true = some l)
    (hu : l.region ≠ .unmapped) :
    Ret (Sys.translateMut [{ vaddr, align := 1, sz, isSlice := true }]) s [some l] s := by
  have e : Sys.translateMut [{ vaddr, align := 1, sz, isSlice := true }] = (do
      Sys.touchSt vaddr sz
      let l ← Sys.sliceSt vaddr 1 sz
      Pure.pure [l]) := by
    unfold Sys.translateMut
    simp [hz]
  rw [e]
  exact Ret.bind (Ret.touchSt hv ht hu)
    (Ret.bind (Ret.sliceSt hv hsz hz ht hu (fun _ => Nat.mod_one _)) (Ret.pure _ _))

theorem Ret.readBytes (l : Loc) (n : Nat) (s : SysState) :
    Ret (Sys.readBytes l n) s ((s.vm.mem.bytes l.region).extract l.off (l.off + n)) s := rfl

theorem Ret.writeBytes (l : Loc) (b : ByteArray) (s : SysState) :
    Ret (Sys.writeBytes l b) s ()
      (withMem s (s.vm.mem.setBytes l.region (b.copySlice 0 (s.vm.mem.bytes l.region) l.off b.size))) :=
  rfl

theorem Ret.chargeMemOp {sz : Nat} {s : SysState} (h : max memOpBaseCost (sz / cpiBytesPerUnit) ≤ s.vm.cu) :
    Ret (Sys.chargeMemOp sz) s () (withCu s (max memOpBaseCost (sz / cpiBytesPerUnit))) :=
  Ret.charge h

/-- The bytes `memmoveCore` copies: what the source slice holds before the write. -/
def moved (s : SysState) (ls : Loc) (sz : Nat) : ByteArray :=
  (s.vm.mem.bytes ls.region).extract ls.off (ls.off + sz)

theorem Ret.readSlice_none (n : Nat) (s : SysState) : Ret (Sys.readSlice none n) s ByteArray.empty s := rfl

theorem Ret.readSlice_some (l : Loc) (n : Nat) (s : SysState) :
    Ret (Sys.readSlice (some l) n) s ((s.vm.mem.bytes l.region).extract l.off (l.off + n)) s := rfl

/-- `translateString` of bytes Lean's UTF-8 check accepts leaves the state as it was. -/
theorem Ret.translateString {vaddr sz : Nat} {s : SysState} {l? : Option Loc} {b : ByteArray}
    (hl : Ret (Sys.sliceLd vaddr 1 sz) s l? s) (hb : Ret (Sys.readSlice l? sz) s b s)
    (hv : b.validateUTF8 = true) : Ret (Sys.translateString vaddr sz) s b s := by
  unfold Sys.translateString
  refine Ret.bind hl (Ret.bind hb (Ret.ite_neg (c := (!b.validateUTF8) = true) ?_ (Ret.pure _ _)))
  simp [hv]

theorem Ret.memmoveCore_zero (dst src : Nat) (s : SysState) : Ret (Sys.memmoveCore dst src 0) s () s := by
  unfold Sys.memmoveCore
  exact Ret.ite_pos rfl (Ret.pure _ _)

theorem Ret.memmoveCore {dst src sz : Nat} {s : SysState} {ld ls : Loc}
    (hv : s.memCfg.vasAdjust = false) (hsz : sz ≤ longMax) (hz : sz ≠ 0)
    (htd : s.vm.mem.translate s.memCfg (UInt64.ofNat dst) sz true = some ld) (hud : ld.region ≠ .unmapped)
    (hts : s.vm.mem.translate s.memCfg (UInt64.ofNat src) sz false = some ls)
    (hus : ls.region ≠ .unmapped) :
    Ret (Sys.memmoveCore dst src sz) s ()
      (withMem s (s.vm.mem.setBytes ld.region
        ((moved s ls sz).copySlice 0 (s.vm.mem.bytes ld.region) ld.off (moved s ls sz).size))) := by
  unfold Sys.memmoveCore
  refine Ret.ite_neg hz (Ret.bind (Ret.translateMut_slice hv hsz hz htd hud) ?_)
  refine Ret.bind (Ret.ld hsz hts hus (fun _ => Nat.mod_one _)) ?_
  exact Ret.bind (Ret.readBytes _ _ _) (Ret.writeBytes _ _ _)

end Sys

/-! ## Bytes -/

theorem ba_ext {a b : ByteArray} (hs : a.size = b.size) (h : ∀ i, i < a.size → a.get! i = b.get! i) :
    a = b := by
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro i
  have h1 : a.data.size = a.size := rfl
  have h2 : b.data.size = b.size := rfl
  by_cases hi : i < a.size
  · have e := h i hi
    rw [Decompile.Contract.get!_eq, Decompile.Contract.get!_eq, Array.getElem?_eq_getElem (by omega),
      Array.getElem?_eq_getElem (by omega)] at e
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)]
    exact congrArg some e
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

theorem extract_size {b : ByteArray} {a n : Nat} (h : a + n ≤ b.size) : (b.extract a (a + n)).size = n := by
  rw [ByteArray.size_extract]; omega

theorem extract_get! {b : ByteArray} {a n i : Nat} (h : a + n ≤ b.size) (hi : i < n) :
    (b.extract a (a + n)).get! i = b.get! (a + i) := by
  have bs : b.data.size = b.size := rfl
  rw [Decompile.Contract.get!_eq, Decompile.Contract.get!_eq, ByteArray.data_extract,
    Array.getElem?_extract, ite_eq_left (by omega)]

/-- `Svm`'s slice write is trjitt's. -/
theorem copy_blit {B dst : ByteArray} {off : Nat} (h : off + B.size ≤ dst.size) :
    B.copySlice 0 dst off B.size = blitBytesSlice dst off B 0 B.size := by
  unfold blitBytesSlice
  rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
  rfl

/-! ## Memory -/

section memory
variable {cfg : Svm.MemCfg} {j : GuestMem} {s : Svm.Memory}

theorem bytes_input {r : Svm.InputRegion} (hin : s.input = #[r]) : s.bytes (.input 0) = r.data := by
  simp [Svm.Memory.bytes, hin]

theorem toNat_pos {len : UInt64} (hz : len ≠ 0) : 0 < len.toNat := by
  rcases Nat.eq_zero_or_pos len.toNat with h | h
  · exact absurd (UInt64.toNat_inj.mp (by simpa using h)) hz
  · exact h

/-- **The stack slices agree.** A stack slice trjitt's handler translates
    (`MemRegion.sliceOffset`: on a gapped stack the gap frames below it squeezed out) is
    the slice `Svm` translates, at the same offset, when the two configurations agree on
    the gaps and the frame is 4 KiB (`ProgRel.gaps`, `ProgRel.frame`). -/
theorem translate_stack_slice {cfgT : AgaveConfig} (hgap : cfgT.enableStackFrameGaps = cfg.stackGaps)
    (hfs : cfgT.stackFrameSize = 4096) (hm : MemRel cfg j s) {vaddr len : UInt64} {o : Nat}
    (wr : Bool) (hlen : 0 < len.toNat) (ho : j.stack.sliceOffset cfgT vaddr len = some o) :
    s.translate cfg vaddr len.toNat wr = some ⟨.stack, o⟩ ∧ o + len.toNat ≤ j.stack.data.size := by
  have hfit' := MemRegion.sliceOffset_fit ho
  have hwin := hm.stack
  have hsmall := hm.stackSmall
  have hfits := hwin.fits
  cases hgs : cfg.stackGaps
  · have ho' : j.stack.offsetOf vaddr len = some o := by
      unfold MemRegion.sliceOffset at ho; simpa [hgap, hgs] using ho
    obtain ⟨hreg, hoff, hfit⟩ := window_addr hwin (R := 2) rfl (by decide) ho' hlen
    exact ⟨translate_stack cfg s wr hgs hreg (by simpa using hoff) (by omega), hfit'⟩
  · unfold MemRegion.sliceOffset at ho
    rw [ite_eq_left (by simp [hgap, hgs, hfs])] at ho
    have hv0 : j.stack.vaddr.toNat = 8589934592 := by
      rw [hwin.vaddr]; simp [Svm.stackRegionStart]
    split at ho
    · rename_i hge
      have hsub : (vaddr - j.stack.vaddr).toNat = vaddr.toNat - 8589934592 := by
        rw [UInt64.toNat_sub_of_le _ _ hge, hv0]
      have hge' : 8589934592 ≤ vaddr.toNat := hv0 ▸ UInt64.le_iff_toNat_le.mp hge
      simp only [hfs, hsub] at ho
      split at ho
      · cases ho
      · rename_i hev
        split at ho
        · rename_i hph
          rw [← Option.some.inj ho]
          simp only [beq_iff_eq] at hev
          generalize hD : vaddr.toNat - 8589934592 = D at hph hev ⊢
          have hd : 0 + D + len.toNat ≤ 2 ^ 32 := by omega
          obtain ⟨hreg, hoff⟩ := split_addr (vaddr := vaddr) (R := 2) (k := 0) (size := 2 ^ 32) (by decide)
            (by omega) hlen hd (Nat.le_refl _)
          exact ⟨translate_stack_gapped cfg s wr hgs hreg (by simpa using hoff) (by omega) (by omega),
            by omega⟩
        · cases ho
    · cases ho

/-- **Reads.** A slice trjitt's handler reads is a slice `Svm` translates for
    reading, holding the same bytes. -/
theorem read_slice {cfgT : AgaveConfig} (hgap : cfgT.enableStackFrameGaps = cfg.stackGaps)
    (hfs : cfgT.stackFrameSize = 4096) (hm : MemRel cfg j s) {vaddr len : UInt64}
    {buf : ByteArray} {off : Nat} (hz : len ≠ 0) (h : resolveReadSlice cfgT j vaddr len = some (buf, off)) :
    ∃ l : Svm.Loc, s.translate cfg vaddr len.toNat false = some l ∧ l.region ≠ .unmapped ∧
      l.off + len.toNat ≤ (s.bytes l.region).size ∧ len.toNat ≤ 2 ^ 32 ∧
      ∀ i, i < len.toNat → (s.bytes l.region).get! (l.off + i) = buf.get! (off + i) := by
  have hlen := toNat_pos hz
  unfold resolveReadSlice at h
  simp only [show (len == 0) = false by simpa using hz, Bool.false_eq_true, ite_false] at h
  split at h
  · rename_i o ho
    cases h
    obtain ⟨ht, hfit'⟩ := translate_stack_slice hgap hfs hm false hlen ho
    have hfits := hm.stack.fits
    refine ⟨_, ht, nofun, by simp only [Svm.Memory.bytes]; omega,
      by have := hm.stack.small; omega, fun i hi => ?_⟩
    show s.stack.get! (off + i) = _
    rw [hm.stack.bytes (off + i) (by omega), Nat.zero_add]
  split at h
  · rename_i o ho
    cases h
    obtain ⟨r, hin, hv0, -, hw⟩ := input_window hm
    obtain ⟨hreg, hoff, hfit⟩ := window_addr hw (R := 4) rfl (by decide) ho hlen
    have hfit' := Decompile.Contract.offsetOf_fit ho
    refine ⟨_, translate_input cfg s false hin hv0 hreg hoff hfit nofun, nofun, ?_,
      by have := hw.small; omega, fun i hi => ?_⟩
    · rw [bytes_input hin]; exact hfit
    · rw [bytes_input hin, hw.bytes (off + i) (by omega)]
      show r.data.get! (0 + off + i) = r.data.get! (0 + (off + i))
      rw [Nat.add_assoc]
  split at h
  · rename_i o ho
    cases h
    obtain ⟨hreg, hoff, hfit⟩ := window_addr hm.heap (R := 3) rfl (by decide) ho hlen
    have hfit' := Decompile.Contract.offsetOf_fit ho
    refine ⟨_, translate_heap cfg s false hreg hoff hfit, nofun, hfit,
      by have := hm.heap.small; omega, fun i hi => ?_⟩
    show s.heap.get! (0 + off + i) = _
    rw [hm.heap.bytes (off + i) (by omega), Nat.zero_add, Nat.zero_add]
  split at h
  · rename_i o ho
    cases h
    obtain ⟨k, hw⟩ := hm.rodata
    obtain ⟨hreg, hoff, hfit⟩ := window_addr hw (R := if cfg.lowerRodata then 0 else 1)
      (by cases cfg.lowerRodata <;> rfl) (by split <;> decide) ho hlen
    have hfit' := Decompile.Contract.offsetOf_fit ho
    refine ⟨_, translate_rodata cfg s hreg hoff hfit, nofun, hfit,
      by have := hw.small; omega, fun i hi => ?_⟩
    show s.rodata.get! (k + off + i) = _
    rw [hw.bytes (off + i) (by omega), Nat.add_assoc]
  · cases h

/-- **Writes.** A slice trjitt's handler writes is a slice `Svm` translates
    for writing, at the same offset of a buffer whose bytes trjitt's region
    shows; two rewrites of the two buffers that agree on trjitt's bytes keep
    the memories related. -/
theorem write_slice {cfgT : AgaveConfig} (hgap : cfgT.enableStackFrameGaps = cfg.stackGaps)
    (hfs : cfgT.stackFrameSize = 4096) (hm : MemRel cfg j s) {vaddr len : UInt64}
    (hz : len ≠ 0) {rid : MemRegionId} {off : Nat}
    (hl : Decompile.Contract.locate cfgT j vaddr len = some (rid, off))
    (hw : Decompile.Contract.writable j rid = true) :
    ∃ l : Svm.Loc, s.translate cfg vaddr len.toNat true = some l ∧ l.region ≠ .unmapped ∧
      l.off = off ∧ off + len.toNat ≤ (getRegion j rid).data.size ∧
      (getRegion j rid).data.size ≤ (s.bytes l.region).size ∧ (s.bytes l.region).size ≤ 2 ^ 32 ∧
      (∀ i, i < (getRegion j rid).data.size → (getRegion j rid).data.get! i = (s.bytes l.region).get! i) ∧
      ∀ d d' : ByteArray, d.size = (getRegion j rid).data.size → d'.size = (s.bytes l.region).size →
        (∀ i, i < d.size → d.get! i = d'.get! i) →
        MemRel cfg (Decompile.Contract.setData j rid d) (s.setBytes l.region d') := by
  have hlen := toNat_pos hz
  obtain ⟨-, hfit', hst, hoth⟩ := Decompile.Contract.locate_some hl
  cases rid with
  | stack =>
    obtain ⟨ht, -⟩ := translate_stack_slice hgap hfs hm true hlen (hst rfl)
    refine ⟨_, ht, nofun, rfl, hfit',
      by have := hm.stack.fits; simp only [getRegion, Svm.Memory.bytes]; omega,
      by have := hm.stack.small; simp only [Svm.Memory.bytes]; omega,
      fun i hi => by
        simp only [getRegion, Svm.Memory.bytes] at hi ⊢
        rw [hm.stack.bytes i hi, Nat.zero_add], fun d d' hd hd' hb => ?_⟩
    refine { hm with stack := ⟨hm.stack.vaddr, ?_, ?_, ?_⟩, stackSmall := ?_ }
    · show 0 + d.size ≤ d'.size
      have := hm.stack.fits
      simp only [Svm.Memory.bytes] at hd'
      simp only [getRegion] at hd
      omega
    · show d'.size ≤ 2 ^ 32
      have := hm.stack.small
      simp only [Svm.Memory.bytes] at hd'
      omega
    · intro i hi
      show d.get! i = d'.get! (0 + i)
      rw [Nat.zero_add]
      exact hb i hi
    · show d'.size ≤ 2 ^ 31
      have := hm.stackSmall
      simp only [Svm.Memory.bytes] at hd'
      omega
  | heap =>
    have ho := hoth (by decide)
    obtain ⟨hreg, hoff, hfit⟩ := window_addr hm.heap (R := 3) rfl (by decide) ho hlen
    rw [Nat.zero_add] at hoff
    refine ⟨_, translate_heap cfg s true hreg hoff (by omega), nofun, rfl, hfit',
      by have := hm.heap.fits; simp only [getRegion, Svm.Memory.bytes]; omega,
      by have := hm.heap.small; simp only [Svm.Memory.bytes]; omega,
      fun i hi => by
        simp only [getRegion, Svm.Memory.bytes] at hi ⊢
        rw [hm.heap.bytes i hi, Nat.zero_add], fun d d' hd hd' hb => ?_⟩
    refine { hm with heap := ⟨hm.heap.vaddr, ?_, ?_, ?_⟩ }
    · show 0 + d.size ≤ d'.size
      have := hm.heap.fits
      simp only [Svm.Memory.bytes] at hd'
      simp only [getRegion] at hd
      omega
    · show d'.size ≤ 2 ^ 32
      have := hm.heap.small
      simp only [Svm.Memory.bytes] at hd'
      omega
    · intro i hi
      show d.get! i = d'.get! (0 + i)
      rw [Nat.zero_add]
      exact hb i hi
  | input =>
    have ho := hoth (by decide)
    obtain ⟨r, hin, hv0, hrw, hwin⟩ := input_window hm
    obtain ⟨hreg, hoff, hfit⟩ := window_addr hwin (R := 4) rfl (by decide) ho hlen
    rw [Nat.zero_add] at hoff
    obtain ⟨r', hin', -, hdata, -, hres⟩ := hm.input
    rw [hin] at hin'
    have hr : r' = r := by simpa using hin'.symm
    subst hr
    refine ⟨_, translate_input cfg s true (n := len.toNat) hin hv0 hreg hoff (by omega)
      (fun _ => by rw [hrw]; exact hw), nofun, rfl, hfit', ?_, ?_, ?_, fun d d' hd hd' hb => ?_⟩
    · rw [bytes_input hin, hdata]; exact Nat.le_refl _
    · rw [bytes_input hin, hdata]; have := hm.inputSmall; omega
    · intro i _; rw [bytes_input hin, hdata]; rfl
    · rw [bytes_input hin] at hd'
      simp only [getRegion] at hd
      have hs : d'.size = d.size := by rw [hd', hdata, hd]
      have e : d' = d := ba_ext hs (fun i hi => (hb i (by omega)).symm)
      subst e
      refine { hm with input := ⟨{ r' with data := d' }, ?_, hv0, rfl, hrw, ?_⟩, inputSmall := ?_ }
      · simp [Svm.Memory.setBytes, hin]
      · show d'.size ≤ r'.addressSpaceReserved
        rw [hd]; exact hres
      · show d'.size < 2 ^ 32
        rw [hd]; exact hm.inputSmall
  | rodata => cases hw

end memory

/-! ## From a key to its body -/

/-- What the runtime's handler does on a key that names the syscall `sc`,
    when `sc` succeeds on the argument registers. -/
theorem handler_exit {f : Svm.FeatureSet} {memCfg : Svm.MemCfg} {invoke : Svm.Invoker} {key : UInt32}
    {name : String} {sc : Svm.Syscall} (hn : Svm.syscallByKey f false key = some name)
    (ht : Svm.Sys.byName? invoke name = some sc) {s : Svm.VmState} {env : Svm.InvokeCtx}
    {st : Svm.SysState}
    (hr : Sys.Ret (sc (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat (s.getReg 4).toNat
      (s.getReg 5).toNat) { vm := s, ctx := env, memCfg } () st) :
    Svm.syscallHandler f memCfg invoke key s env = .exit st.vm st.ctx := by
  unfold Svm.syscallHandler
  simp only [UInt32.ofNat_toNat, hn, ht]
  unfold Svm.Sys.invoke
  rw [hr]
  rfl

/-! ## One key -/

/-- One key of the two handlers, on trjitt states and contexts satisfying `P`. Whenever
    trjitt's handler continues from a related state, `Svm`'s completes from
    it, its context moves as `E` allows, the states are related once `Svm`
    has clamped the meter, and the account-growth total is kept; trjitt's
    handler never ends the program successfully. -/
def KeyRelOn (P : VmState → Svm.InvokeCtx → Prop) (p : Svm.Program) (E : Svm.InvokeCtx → Svm.InvokeCtx → Prop)
    (key : UInt32) (sysJ : SyscallHandler) (h : Svm.SyscallHandler Svm.InvokeCtx) : Prop :=
  ∀ (j : VmState) (s : Svm.VmState) (env : Svm.InvokeCtx), StateRel p j s → P j env →
    match sysJ key j with
    | .cont j' => ∃ s' env', h key s env = .exit s' env' ∧ E env env' ∧
        StateRel p j' { s' with cu := min s'.cu s.cu } ∧ s'.mem.resizeDelta = s.mem.resizeDelta
    | .halt .ok _ => False
    | .halt _ _ => True

/-- `KeyRelOn` on every state. -/
abbrev KeyRel (p : Svm.Program) (E : Svm.InvokeCtx → Svm.InvokeCtx → Prop) (key : UInt32)
    (sysJ : SyscallHandler) (h : Svm.SyscallHandler Svm.InvokeCtx) : Prop :=
  KeyRelOn (fun _ _ => True) p E key sysJ h

theorem StateRel.cu_toInt {p : Svm.Program} {j : VmState} {s : Svm.VmState} (h : StateRel p j s) :
    j.cu.toInt = s.cu := by
  have := h.cuSmall
  rw [h.cu, Int64.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by simp [Int64.size]; omega)]

/-- The state a continuing syscall leaves: `r0 = 0`, `c` units charged, and
    related memories. -/
theorem rel_result {p : Svm.Program} {j : VmState} {s : Svm.VmState} (h : StateRel p j s)
    {c1 : Int64} {c : Nat} (hcu : c1.toInt = j.cu.toInt - c) (hc : c ≤ s.cu) {mem : GuestMem}
    {M : Svm.Memory} (hm : MemRel p.memCfg mem M) :
    StateRel p ({ j with cu := c1, mem := mem }.setReg 0 0)
      ⟨(s.toMachine.setReg 0 (UInt64.ofNat 0)).setMem M, s.cu - c⟩ := by
  have h0 := h.cu_toInt
  have hs := h.cuSmall
  have h1 : StateRel p { j with cu := c1, mem := mem } ⟨s.toMachine.setMem M, s.cu - c⟩ :=
    { h with
      cuSmall := by simp; omega
      cu := by
        apply Int64.toInt_inj.mp
        show c1.toInt = (Int64.ofInt ((s.cu - c : Nat) : Int)).toInt
        rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by simp [Int64.size]; omega)]
        omega
      mem := hm }
  have := StateRel.setReg h1 (r := 0) (r' := 0) rfl 0
  exact this

theorem memOpCuCost_toNat (x : UInt64) : (memOpCuCost x).toNat = max 10 (x.toNat / 250) := by
  unfold memOpCuCost
  simp only
  split
  · rename_i h
    simp only [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_div] at h
    rw [UInt64.toNat_div]
    simp at h ⊢
    omega
  · rename_i h
    simp only [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_div] at h
    simp at h ⊢
    omega

/-- The syscall argument registers agree. -/
theorem StateRel.arg {p : Svm.Program} {j : VmState} {s : Svm.VmState} (h : StateRel p j s)
    (i : Nat) (hi : i < 11) : s.getReg ⟨i, by omega⟩ = j.regs[i]! :=
  (h.reg ⟨i, by omega⟩ hi).symm


/-! ## Restricted handlers and runs -/

/-- trjitt's default handler continues on no key. -/
theorem keyRel_default (p : Svm.Program) (E : Svm.InvokeCtx → Svm.InvokeCtx → Prop) (key : UInt32)
    (h : Svm.SyscallHandler Svm.InvokeCtx) : KeyRel p E key defaultSyscallHandler h :=
  fun _ _ _ _ _ => trivial

/-- `h`, except that a call which changes the account-growth total faults. -/
def keepGrowth {σ : Type} (h : Svm.SyscallHandler σ) : Svm.SyscallHandler σ := fun key s env =>
  match h key s env with
  | ⟨st, s', env'⟩ =>
    if s'.mem.resizeDelta = s.mem.resizeDelta then ⟨st, s', env'⟩
    else ⟨.error (.failed (.syscallError .syscall)), s', env'⟩

theorem keyRel_keep {p : Svm.Program} {E : Svm.InvokeCtx → Svm.InvokeCtx → Prop} {key : UInt32}
    {sysJ : SyscallHandler} {h : Svm.SyscallHandler Svm.InvokeCtx} (hk : KeyRel p E key sysJ h) :
    KeyRel p E key sysJ (keepGrowth h) := by
  intro j s env hs _
  have := hk j s env hs trivial
  revert this
  cases sysJ key j with
  | cont j' =>
    rintro ⟨s', env', hx, hE, hrel, hres⟩
    refine ⟨s', env', ?_, hE, hrel, hres⟩
    simp only [keepGrowth, hx, hres, ↓reduceIte]
  | halt c t => cases c <;> exact id

/-- A restriction to keys that each meet `KeyRel` meets it on every key. -/
theorem keyRel_restrict {p : Svm.Program} {E : Svm.InvokeCtx → Svm.InvokeCtx → Prop}
    {keys : List UInt32} {sysJ : SyscallHandler} {h : Svm.SyscallHandler Svm.InvokeCtx}
    (hk : ∀ key ∈ keys, KeyRel p E key sysJ h) (key : UInt32) :
    KeyRel p E key (restrict keys sysJ) h := by
  intro j s env hs _
  unfold restrict
  by_cases hkey : key ∈ keys
  · rw [ite_eq_left hkey]; exact hk key hkey j s env hs trivial
  · rw [ite_eq_right hkey]; trivial

/-- **`HandlerRel` from `KeyRel`**, when the context moves only within `I`. -/
theorem handlerRel_of_keyRel {p : Svm.Program} {E : Svm.InvokeCtx → Svm.InvokeCtx → Prop}
    {I : Svm.InvokeCtx → Prop} {sysJ : SyscallHandler} {h : Svm.SyscallHandler Svm.InvokeCtx}
    (hk : ∀ key, KeyRel p E key sysJ h) (hE : ∀ a b, I a → E a b → I b) : HandlerRel p I sysJ h := by
  intro key j s env hs hI
  have := hk key j s env hs trivial
  revert this
  cases sysJ key j with
  | cont j' =>
    rintro ⟨s', env', hx, hE', hrel, -⟩
    exact ⟨s', env', hx, hE _ _ hI hE', hrel⟩
  | halt c t => cases c <;> exact id

theorem exec_syscall_mem {p : Svm.Program} {m m' : Svm.Machine} {i : Svm.Instr} {key : UInt32}
    (h : Svm.exec p m i = .syscall key m') : m'.mem = m.mem := by
  cases i <;> simp only [Svm.exec] at h <;> (repeat' split at h) <;> first
    | (cases h; done)
    | (cases h; rfl)

/-- The step that reports a syscall leaves the memory alone. -/
theorem step_syscall_mem {p : Svm.Program} {s s' : Svm.VmState} {key : UInt32}
    (h : Svm.step p s = .syscall key s') : s'.mem = s.mem := by
  unfold Svm.step at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i i _
  have key' := fun m' => exec_syscall_mem (p := p) (m := s.toMachine) (i := i) (key := key) (m' := m')
  revert h key'
  generalize Svm.exec p s.toMachine i = e
  intro h key'
  cases e with
  | syscall k m =>
    simp only [Svm.ExecResult.withCu] at h
    cases h
    exact key' m rfl
  | next m => simp only [Svm.ExecResult.withCu] at h; cases h
  | exit m => simp only [Svm.ExecResult.withCu] at h; cases h
  | fault f => simp only [Svm.ExecResult.withCu] at h; cases h

/-- **A run under `keepGrowth h` is a run under `h`** that leaves the
    account-growth total as it found it, when stores cannot grow account
    regions. -/
theorem runFuel_keepGrowth {σ : Type} (p : Svm.Program) (hv : p.vasAdjust = false)
    (h : Svm.SyscallHandler σ) :
    ∀ (F : Nat) (s : Svm.VmState) (env : σ) (s' : Svm.VmState) (env' : σ),
      Svm.runFuel p (keepGrowth h) F s env = .exit s' env' →
      Svm.runFuel p h F s env = .exit s' env' ∧ s'.mem.resizeDelta = s.mem.resizeDelta := by
  intro F
  induction F with
  | zero => intro s env s' env' hr; cases hr
  | succ F ih =>
    intro s env s' env' hr
    rw [runFuel_succ] at hr ⊢
    cases hs : Svm.step p s with
    | next s₁ =>
      rw [hs] at hr
      obtain ⟨run, resize⟩ := ih s₁ env s' env' hr
      exact ⟨run, resize.trans (step_resize hv s s₁ (.inl hs))⟩
    | exit s₁ =>
      rw [hs] at hr
      cases hr
      exact ⟨rfl, step_resize hv s _ (.inr hs)⟩
    | fault f s₁ => rw [hs] at hr; cases hr
    | syscall key s₁ =>
      rw [hs] at hr
      simp only at hr ⊢
      have hm := step_syscall_mem hs
      revert hr
      unfold keepGrowth
      cases hh : h key s₁ env with
      | mk st s₂ env₂ =>
        simp only
        by_cases hd : s₂.mem.resizeDelta = s₁.mem.resizeDelta
        · rw [ite_eq_left hd]
          cases st with
          | ok u =>
            intro hr
            obtain ⟨run, resize⟩ := ih _ env₂ s' env' hr
            refine ⟨run, ?_⟩
            rw [resize]
            show s₂.mem.resizeDelta = s.mem.resizeDelta
            rw [hd, hm]
          | error e => intro hr; cases hr
        · rw [ite_eq_right hd]
          intro hr
          cases hr

/-- **A run of trjitt's machine is a run of `Svm`'s interpreter under `h`**
    when every key meets `KeyRel` with context moves `E` inside `I`. The run completes from any
    related state, ends related, keeps `I`, and leaves the account-growth
    total as it found it.

    Who discharges the hypotheses: `hp` is the program certificate's
    (`RuntimeCertificate.progRel`), `hk` the per-key lemmas, `hE` and `hI`
    the choice of `I`, `hs` the start state (`start_rel`), `hr` the lifted
    run (`SolanaLift.Path.path_run`). -/
theorem run_keyRel {prog : VerifiedProgram} {p : Svm.Program} (hp : ProgRel prog p)
    {E : Svm.InvokeCtx → Svm.InvokeCtx → Prop} {I : Svm.InvokeCtx → Prop}
    {sysJ : SyscallHandler} {h : Svm.SyscallHandler Svm.InvokeCtx}
    (hk : ∀ key, KeyRel p E key sysJ h) (hE : ∀ a b, I a → E a b → I b)
    {fuel : Nat} {j out : VmState} {s : Svm.VmState} {c : Svm.InvokeCtx} (hs : StateRel p j s)
    (hI : I c) (hr : runFuel prog sysJ fuel j = .halt .ok out) :
    ∃ s' c', Svm.run p h s c = .exit s' c' ∧ I c' ∧ StateRel p out s' ∧
      s'.mem.resizeDelta = s.mem.resizeDelta := by
  obtain ⟨s', c', hrun, hI', hrel⟩ := runRefines prog p I _ _ fuel j out s c hp
    (handlerRel_of_keyRel (fun k => keyRel_keep (hk k)) hE) hs hI hr
  obtain ⟨hrun', hres⟩ := runFuel_keepGrowth p hp.vas h _ s c s' c' hrun
  exact ⟨s', c', hrun', hI', hrel, hres⟩

end SolanaLift.Refine
