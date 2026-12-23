-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.SysDispatch
import PanZk.Zkvm.SbpfChipletSound.SysCmpLoop

/-!
# `PanZk.Zkvm.SbpfChipletSound.Sys`: the syscall regions run the word machine's syscalls

`sys_exec`: in a book that has the four syscall regions, a run that does not trap and enters
`sbpf_sys` at a `callSyscall`, from inputs that stand for a state `s`, goes on at the next slot from
inputs that stand for the state `SbpfWordSem.exec` gives with `servedSys`.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfSyscalls
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfChiplets (tick rSys)
open PanZk.Zkvm.SbpfZkExec (sbpfCfgCell)
open PanZk.Zkvm.SbpfWordSem

set_option autoImplicit false

/-- What the heap holds for a whole run: the constants of `cfg` and `sc` at their cells and the
read-only data `ro`, for a configuration the entry admits. `c` is the configuration cell. -/
structure SysEnv (mem : Heap) (cfg : Cfg) (sc : SysCfg) (ro : Bytes) (c : Word) : Prop where
  fits : Fits cfg
  ro : RoAt mem cfg ro c
  budget : (mem budgetCell).1 = cfg.budget
  small : cfg.budget.toNat < 2 ^ 31
  input : (mem (sbpfCfgCell + 2#64)).2 = cfg.inputLen
  height : (mem sysCfgCell).1 = sc.stackHeight
  host : sc.inputHostBase % 4 = 0

/-- The run is at the slot of `x`, whose region goes on from the inputs `x`. -/
def RunsAt (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (x : In) (ret : Word) : Prop :=
  mem x.cell = (x.d, x.imm) ∧ RunsTo b mem sponge K (x.d >>> 1 &&& 31#64) x.cell x.units x.carry ret

variable {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {cfg : Cfg} {m₀ : Bytes} {sc : SysCfg} {ro : Bytes} {c recBase : Word}

/-! ## Units -/

theorem zext32_nat (v : Word) : (zext32 v).toNat = v.toNat % 2 ^ 32 := by
  unfold zext32
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod v.toNat 32

/-- The hinted quotient is the charge. -/
theorem cost_eq {n q : Word} (h1 : q >>> 56 = 0#64) (h2 : (n - (q <<< 8 - q <<< 2 - q <<< 1)).toNat < 250) :
    (if q.toNat < 10 then 10#64 else q) = memOpCost n ∧ (memOpCost n).toNat < 2 ^ 57 := by
  have h1 := congrArg BitVec.toNat h1
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1
  have hq : q.toNat < 2 ^ 56 := by simp only [BitVec.toNat_ofNat] at h1; omega
  have hn := n.isLt
  have e : (q <<< 8 - q <<< 2 - q <<< 1).toNat = 250 * q.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_sub, e] at h2
  have hle : 250 * q.toNat ≤ n.toNat := Decidable.byContradiction fun hgt => by
    rw [Nat.mod_eq_of_lt (by omega)] at h2
    omega
  rw [show 2 ^ 64 - 250 * q.toNat + n.toNat = (n.toNat - 250 * q.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)] at h2
  have hd : n / 250#64 = q := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, show (250#64 : Word).toNat = 250 from rfl]
    omega
  unfold memOpCost
  rw [hd]
  by_cases h : q.toNat < 10
  · have h' : ¬ (10#64 ≤ q) := fun hc => by rw [BitVec.le_def] at hc; simp only [BitVec.toNat_ofNat] at hc; omega
    simp only [h, h', ↓reduceIte]
    exact ⟨trivial, by decide⟩
  · have h' : 10#64 ≤ q := by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
    simp only [h, h', ↓reduceIte]
    exact ⟨trivial, by omega⟩

/-- The state after the instruction's unit, at the next slot. -/
def called (s : SbpfWordSem.St) : SbpfWordSem.St := { s with cu := s.cu + 1#64, pc := s.pc + 1#64 }

theorem consume_eq {x : In} {s : SbpfWordSem.St} {cost : Word} (hu : zext32 x.units = s.cu) (hb : cfg.budget.toNat < 2 ^ 31)
    (hc : cost.toNat < 2 ^ 57) (h : ((x.units &&& 0xFFFFFFFF#64) + 1#64 + cost).toNat ≤ cfg.budget.toNat) :
    consume cfg (called s) cost = some { called s with cu := s.cu + 1#64 + cost } ∧
      zext32 (x.units + tick + cost) = s.cu + 1#64 + cost := by
  have hz := zext32_nat x.units
  change (zext32 x.units + 1#64 + cost).toNat ≤ _ at h
  have hlt := x.units.isLt
  have e : (zext32 x.units + 1#64 + cost).toNat = x.units.toNat % 2 ^ 32 + 1 + cost.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hz]; simp only [BitVec.toNat_ofNat]; omega
  rw [e] at h
  constructor
  · unfold consume called
    dsimp only
    rw [← hu]
    have e' : (zext32 x.units + 1#64).toNat = x.units.toNat % 2 ^ 32 + 1 := by
      rw [BitVec.toNat_add, hz]; simp only [BitVec.toNat_ofNat]; omega
    rw [ite_eq_left (by rw [e']; exact h)]
  · rw [← hu]
    apply BitVec.eq_of_toNat_eq
    rw [e, zext32_nat, BitVec.toNat_add, BitVec.toNat_add]
    simp only [tick, BitVec.toNat_ofNat]
    omega

/-- The high half counts one instruction when the units stay within the budget. -/
theorem high_tick {u cost budget : Word} (hb : ((u &&& 0xFFFFFFFF#64) + 1#64 + cost).toNat ≤ budget.toNat)
    (hs : budget.toNat < 2 ^ 31) (hc : cost.toNat < 2 ^ 57) (hw : (u >>> 32).toNat + 1 < 2 ^ 32) :
    (u + tick + cost) >>> 32 = u >>> 32 + 1#64 := by
  have hz : (u &&& 0xFFFFFFFF#64).toNat = u.toNat % 2 ^ 32 := zext32_nat u
  have hsh : ∀ v : Word, (v >>> 32).toNat = v.toNat / 2 ^ 32 := fun v => by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have low : u.toNat % 2 ^ 32 + 1 + cost.toNat < 2 ^ 31 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hz, show (1#64 : Word).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (show u.toNat % 2 ^ 32 + 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)] at hb
    omega
  rw [hsh] at hw
  apply BitVec.eq_of_toNat_eq
  rw [hsh, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hsh, show tick.toNat = 2 ^ 32 + 1 from rfl,
    show (1#64 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (show u.toNat + (2 ^ 32 + 1) < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show u.toNat + (2 ^ 32 + 1) + cost.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show u.toNat / 2 ^ 32 + 1 < 2 ^ 64 by omega)]
  omega

/-! ## Operands -/

theorem isRam_iff (va : Word) : isRam va = true ↔ 2 ^ 33 ≤ va.toNat := by
  unfold isRam
  rw [decide_eq_true_eq]
  have e : (va >>> 33).toNat = va.toNat / 2 ^ 33 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  constructor
  · intro h
    have : (va >>> 33).toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq h')
    omega
  · intro h h'
    rw [h'] at e
    simp only [BitVec.toNat_ofNat] at e
    omega

/-- A slice of `len1 + 1` bytes outside RAM that the dispatcher placed. -/
theorem place_ro (hr : RoAt mem cfg ro c) {va len1 : Word} {n : Nat} (hn : len1.toNat + 1 = n) (hram : isRam va = false)
    (h : PlaceOk (mem (c + 4#64)).1 (mem (c + 3#64)).2 va len1) (m : Bytes) :
    readSlice cfg m ro va n = some (readBytes (arenaBytes mem (mem (c + 3#64)).1) (va - cfg.roVaddr) n) ∧
      (va - cfg.roVaddr).toNat + n ≤ cfg.roLen.toNat := by
  rw [hr.vaddr, hr.len] at h
  obtain ⟨h1, h2⟩ := h
  have hfit := hr.fit
  have hlow : va.toNat < 2 ^ 33 := by
    have : ¬ 2 ^ 33 ≤ va.toNat := fun h => by rw [(isRam_iff va).2 h] at hram; exact absurd hram (by decide)
    omega
  have hva := va.isLt
  have ho : (va - cfg.roVaddr + len1).toNat = (va - cfg.roVaddr).toNat + len1.toNat := by
    have := (va - cfg.roVaddr).isLt; have := len1.isLt
    rw [BitVec.toNat_add] at h1 ⊢; omega
  rw [ho] at h2
  have hsub := BitVec.toNat_sub va cfg.roVaddr
  have hro : roOk cfg va n = true := by
    simp only [roOk, inRegion, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def]
    omega
  refine ⟨?_, by omega⟩
  rw [readSlice_ro (.inr ⟨ramOk_low cfg n hlow, hro⟩)]
  congr 1
  simp only [readBytes]
  apply List.map_congr_left
  intro k hk
  have hk := List.mem_range.1 hk
  have he : va - cfg.roVaddr + BitVec.ofNat 64 k = BitVec.ofNat 64 ((va - cfg.roVaddr).toNat + k) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [he, hr.data _ (by omega)]
  unfold roBytes
  rw [BitVec.add_comm cfg.roVaddr, BitVec.add_sub_cancel]

theorem canWrite_of {va : Word} {n : Nat} (hf : Fits cfg) (h : Mapped cfg va n) : canWrite cfg va n = true := by
  unfold canWrite
  by_cases h0 : n = 0
  · simp [h0]
  · rw [mapped_range hf (by omega) h, Bool.or_true]

/-! ## Back to the program -/

/-- The three saved records of the state `x`. -/
def Saved (mem : Heap) (x : In) (save : Word) : Prop :=
  rec4 mem save = (x.regs 1, x.regs 2, x.regs 3, x.regs 4) ∧
    rec4 mem (save + 2#64) = (x.regs 5, x.regs 6, x.regs 7, x.regs 8) ∧
    rec4 mem (save + 4#64) = (x.regs 9, x.regs 10, x.frame, x.d >>> 32)

/-- The state a served syscall leaves. -/
def served (s : SbpfWordSem.St) (cost : Word) (m : Bytes) (r0 : Word) : SbpfWordSem.St :=
  { { called s with cu := s.cu + 1#64 + cost } with mem := m }.setReg 0 r0

/-- **The way back.** -/
theorem sys_back (hbr : IsRegion b sysRetSrc) {x : In} {s : SbpfWordSem.St} {loc : Loc} {save cost r0 ret op' : Word} {m : Bytes}
    {x0 x1 x2 x3 x4 x8 x9 : Word} (hs : StAt mem cfg loc x s) (hsave : Saved mem x save)
    (hd : loc.At (x.d >>> 32) (s.pc + 1#64)) (hpc : s.pc + 1#64 < cfg.numSlots)
    (hu : zext32 (x.units + tick + cost) = s.cu + 1#64 + cost)
    (hr : RamAt mem cfg m₀ recBase op' m)
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rSysRet) save (x.units + tick + cost) [x0, x1, x2, x3, x4, op', x.cfg, r0, x8, x9] ret) :
    ∃ x' : In, StAt mem cfg loc x' (served s cost m r0) ∧ x'.cfg = x.cfg ∧ x'.units = x.units + tick + cost ∧
      RamAt mem cfg m₀ recBase x'.opPtr (served s cost m r0).mem ∧ RunsAt b mem sponge K x' ret := by
  have hl := ret_lane hbr h
  obtain ⟨h1, h2, h3⟩ := hsave
  dsimp only at hl
  rw [h1, h2, h3] at hl
  dsimp only at hl
  refine ⟨{ cell := x.d >>> 32, units := x.units + tick + cost, regs := (fun i => if i = 0 then r0 else x.regs i), frame := x.frame, opPtr := op', cfg := x.cfg, d := (mem (x.d >>> 32)).1, imm := (mem (x.d >>> 32)).2 },
    ⟨?_, hu, hd, hpc, hs.frames, hs.slots, hs.text, hs.bound⟩, rfl, rfl, hr, rfl, hl⟩
  intro i hi
  show (if i = 0 then r0 else x.regs i) = (if i = 0 then r0 else s.regs i)
  rw [hs.regs i hi]

/-! ## The loops as the slices of the reference -/

/-- A copy or a fill by `R_16` of `n = len1 + 1` bytes, and the way back. -/
theorem copy_bytes (hbc : IsRegion b sysCopySrc) (hf : Fits cfg) {fin : Word} (hfin : IsEnd cfg fin)
    {save units dst src len1 mode aux op cp r0 ret : Word} {n : Nat} {m rd : Bytes} (hn : len1.toNat + 1 = n) (hn2 : n < 2 ^ 64)
    (hram : mode.getLsbD 1 = false) (hrd : ∀ m, srcBytes mem (mode.getLsbD 1) (mode.getLsbD 2) aux (dst - src) m = rd)
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rSysCopy) save units [dst, src, len1, mode, aux, op, cp, r0, recBase, fin] ret)
    (hr : RamAt mem cfg m₀ recBase op m) :
    canWrite cfg dst n = true ∧ ∃ x0 x1 x2 op' : Word,
      RamAt mem cfg m₀ recBase op' (writeBytes m dst (readBytes rd src n)) ∧
      RunsTo b mem sponge K (BitVec.ofNat 64 rSysRet) save units [x0, x1, x2, mode, aux, op', cp, r0, recBase, fin] ret := by
  have hmap := (copy_mapped hbc hf hfin len1.toNat (Nat.le_refl _) h hr).1
  rw [hn] at hmap
  have hw := canWrite_of hf hmap
  have hfit := (ramOk_lt hf (by omega) (mapped_range hf (by omega) hmap)).2
  obtain ⟨x0, x1, x2, op', h1, h2⟩ := copy_from hbc hf hfin hram rd (dst - src) hrd len1.toNat (Nat.le_refl _)
    (by omega) rfl (by omega) h hr
  rw [hn, ← writeBytes_readBytes] at h1
  exact ⟨hw, x0, x1, x2, op', h1, h2⟩

/-- The bytes of a word repeated, `gap` away. -/
theorem readBytes_shift (aux dst src : Word) (n : Nat) :
    readBytes (fun a => patBytes aux (a + (dst - src))) src n = readBytes (patBytes aux) dst n := by
  simp only [readBytes]
  apply List.map_congr_left
  intro k _
  rw [show src + BitVec.ofNat 64 k + (dst - src) = dst + BitVec.ofNat 64 k by
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k), ← BitVec.add_assoc, BitVec.add_comm src, BitVec.sub_add_cancel]]

/-- **The result of a compare**: `d` written at `out` by one copy lane, and the way back. -/
theorem result_bytes (hbc : IsRegion b sysCopySrc) (hf : Fits cfg) {fin : Word} (hfin : IsEnd cfg fin)
    {save units out src op cp ret : Word} {d : BitVec 32} {m : Bytes} (hal : out <<< 62 = 0#64)
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rSysCopy) save units
      [out, src, 3#64, 0#64, d.setWidth 64 ^^^ d.setWidth 64 <<< 32, op, cp, 0#64, recBase, fin] ret)
    (hr : RamAt mem cfg m₀ recBase op m) :
    out.toNat % 4 = 0 ∧ canWrite cfg out 4 = true ∧ ∃ x0 x1 x2 x4 op' : Word,
      RamAt mem cfg m₀ recBase op' (writeBytes m out (leBytes (d.setWidth 64) 4)) ∧
      RunsTo b mem sponge K (BitVec.ofNat 64 rSysRet) save units [x0, x1, x2, 0#64, x4, op', cp, 0#64, recBase, fin] ret := by
  have ha : out.toNat % 4 = 0 := by
    have := congrArg BitVec.toNat hal
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at this
    simp only [BitVec.toNat_ofNat] at this
    omega
  obtain ⟨hw, x0, x1, x2, op', h1, h2⟩ := copy_bytes (rd := fun a => patBytes (d.setWidth 64 ^^^ d.setWidth 64 <<< 32) (a + (out - src)))
    hbc hf hfin (n := 4) rfl (by decide) rfl (fun _ => rfl) h hr
  rw [readBytes_shift, readBytes_pat_result d out ha] at h1
  exact ⟨ha, hw, x0, x1, x2, _, op', h1, h2⟩

/-! ## The syscalls -/

theorem len1_nat {n : Word} (h : n ≠ 0#64) : (n - 1#64).toNat + 1 = n.toNat := by
  have : n.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq h')
  have := n.isLt
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

section
variable {x : In} {s : SbpfWordSem.St} {save cost ret : Word}

/-- What the dispatcher leaves to a served syscall: the state after the charge. -/
def charged (s : SbpfWordSem.St) (cost : Word) : SbpfWordSem.St := { called s with cu := s.cu + 1#64 + cost }

/-- The mode of a copy. -/
theorem moveMode_bits (below ram : Bool) :
    let m := bitN (below && ram) 0 ^^^ bitN ram 1 ^^^ bitN (!ram) 2
    m.getLsbD 0 = (below && ram) ∧ m.getLsbD 1 = ram ∧ m.getLsbD 2 = !ram := by
  cases below <;> cases ram <;> decide

theorem cmpMode_bits (ramA ramB : Bool) :
    let m := bitN ramA 1 ^^^ bitN ramB 3
    m.getLsbD 1 = ramA ∧ m.getLsbD 3 = ramB ∧ latch m = 0#32 := by
  cases ramA <;> cases ramB <;> decide

/-- **`sol_memcpy_`, `sol_memmove_`.** -/
theorem copy_served (hbc : IsRegion b sysCopySrc) {fin units : Word} (he : SysEnv mem cfg sc ro x.cfg) (hfin : IsEnd cfg fin)
    (noOverlap : Bool) (h1 : x.regs 1 = s.regs 1) (h2 : x.regs 2 = s.regs 2) (h3 : x.regs 3 = s.regs 3)
    (hr : RamAt mem cfg m₀ recBase x.opPtr s.mem) (hn : x.regs 3 ≠ 0#64)
    (hc : consume cfg (called s) (memOpCost (s.regs 3)) = some (charged s (memOpCost (s.regs 3))))
    (hov : noOverlap = true → (x.regs 3).toNat ≤
      (if decide ((x.regs 2).toNat < (x.regs 1).toNat) then x.regs 1 - x.regs 2 else x.regs 2 - x.regs 1).toNat)
    (hpl : isRam (x.regs 2) = false → PlaceOk (mem (x.cfg + 4#64)).1 (mem (x.cfg + 3#64)).2 (x.regs 2) (x.regs 3 - 1#64))
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rSysCopy) save units
      [x.regs 1, placeAt (mem (x.cfg + 4#64)).1 (x.regs 2), x.regs 3 - 1#64,
        bitN (decide ((x.regs 2).toNat < (x.regs 1).toNat) && isRam (x.regs 2)) 0 ^^^ bitN (isRam (x.regs 2)) 1 ^^^
          bitN (!isRam (x.regs 2)) 2, (mem (x.cfg + 3#64)).1, x.opPtr, x.cfg, 0#64, recBase, fin] ret) :
    ∃ (m : Bytes) (x0 x1 x2 x3 x4 op' : Word), sysCopy cfg ro noOverlap (called s) =
        some (served s (memOpCost (s.regs 3)) m 0#64) ∧ RamAt mem cfg m₀ recBase op' m ∧
      RunsTo b mem sponge K (BitVec.ofNat 64 rSysRet) save units [x0, x1, x2, x3, x4, op', x.cfg, 0#64, recBase, fin] ret := by
  have hf := he.fits
  have hl1 := len1_nat hn
  have hnl := (x.regs 3).isLt
  obtain ⟨b0, b1, b2⟩ := moveMode_bits (decide ((x.regs 2).toNat < (x.regs 1).toNat)) (isRam (x.regs 2))
  -- The reference's side, once the slices are served.
  have fin_ : ∀ bs : ByteList, readSlice cfg s.mem ro (s.regs 2) (s.regs 3).toNat = some bs → bs.length = (s.regs 3).toNat →
      canWrite cfg (s.regs 1) (s.regs 3).toNat = true →
      sysCopy cfg ro noOverlap (called s) = some (served s (memOpCost (s.regs 3)) (writeBytes s.mem (s.regs 1) bs) 0#64) := by
    intro bs hbs hlen hw
    have hov' : ¬ (noOverlap = true ∧ s.regs 3 ≠ 0#64 ∧
        (if s.regs 2 ≤ s.regs 1 then s.regs 1 - s.regs 2 else s.regs 2 - s.regs 1) < s.regs 3) := by
      intro ⟨p1, p2, p3⟩
      have := hov p1
      rw [h1, h2, h3] at this
      by_cases hle : s.regs 2 ≤ s.regs 1
      · rw [ite_eq_left hle, BitVec.lt_def] at p3
        by_cases hlt : (s.regs 2).toNat < (s.regs 1).toNat
        · simp only [hlt, decide_true, ↓reduceIte] at this; omega
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at this
          rw [BitVec.le_def] at hle
          have e : s.regs 1 = s.regs 2 := BitVec.eq_of_toNat_eq (by omega)
          rw [e] at p3 this; omega
      · rw [ite_eq_right hle, BitVec.lt_def] at p3
        have hlt : ¬ (s.regs 2).toNat < (s.regs 1).toNat := by rw [BitVec.le_def] at hle; omega
        simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at this; omega
    unfold sysCopy
    dsimp only
    rw [show (called s).regs = s.regs from rfl, hc]
    simp only [Option.bind_some, hov', ↓reduceIte]
    rw [show (charged s (memOpCost (s.regs 3))).mem = s.mem from rfl, hbs]
    simp only [Option.bind_some]
    rw [writeSlice_ram hlen hw]
    rfl
  cases hram : isRam (x.regs 2)
  · rw [hram] at h b0 b1 b2
    obtain ⟨hrs, _⟩ := place_ro he.ro hl1 hram (hpl hram) s.mem
    unfold placeAt at h
    rw [hram, he.ro.vaddr] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hw, x0, x1, x2, op', r1, r2⟩ := copy_bytes (rd := arenaBytes mem (mem (x.cfg + 3#64)).1) hbc hf hfin hl1 hnl b1
      (fun _ => by unfold srcBytes; rw [b1, b2]; rfl) h hr
    rw [h1, h2, h3] at r1
    rw [h2, h3] at hrs
    rw [h1, h3] at hw
    exact ⟨_, _, _, _, _, _, _, fin_ _ hrs (readBytes_length ..) hw, r1, r2⟩
  · rw [hram] at h b0 b1 b2
    unfold placeAt at h
    rw [hram] at h
    simp only [↓reduceIte] at h
    obtain ⟨m1, m2⟩ := copy_mapped hbc hf hfin _ (Nat.le_refl _) h hr
    have m2 := m2 b1
    rw [hl1] at m1 m2
    have hpos : 0 < (x.regs 3).toNat := by omega
    have l1 := (ramOk_lt hf hpos (mapped_range hf hpos m1)).2
    have l2 := (ramOk_lt hf hpos (mapped_range hf hpos m2)).2
    have e3 : x.regs 3 - 1#64 + 1#64 = x.regs 3 := BitVec.sub_add_cancel ..
    have hok : CopyOk ((bitN (decide ((x.regs 2).toNat < (x.regs 1).toNat) && true) 0 ^^^ bitN true 1 ^^^ bitN (!true) 2).getLsbD 0)
        ⟨x.regs 1, x.regs 2, x.regs 3 - 1#64 + 1#64⟩ := by
      rw [b0, Bool.and_true, e3]
      have := copyOk_dir (c := ⟨x.regs 1, x.regs 2, x.regs 3⟩) (by dsimp only; omega) (by dsimp only; omega)
      simpa only [BitVec.lt_def] using this
    obtain ⟨x0, x1, x2, op', r1, r2⟩ := copy_ram hbc hf hfin b1 _ (Nat.le_refl _) (by omega) hok h hr
    rw [hl1, ← writeBytes_readBytes, h1, h2, h3] at r1
    have w1 := canWrite_of hf m1
    have w2 := canWrite_of hf m2
    rw [h1, h3] at w1
    rw [h2, h3] at w2
    exact ⟨_, _, _, _, _, _, _, fin_ _ (readSlice_ram w2) (readBytes_length ..) w1, r1, r2⟩

/-- **`sol_memset_`.** -/
theorem set_served (hbc : IsRegion b sysCopySrc) {fin units src : Word} (he : SysEnv mem cfg sc ro x.cfg) (hfin : IsEnd cfg fin)
    (h1 : x.regs 1 = s.regs 1) (h2 : x.regs 2 = s.regs 2) (h3 : x.regs 3 = s.regs 3)
    (hr : RamAt mem cfg m₀ recBase x.opPtr s.mem) (hn : x.regs 3 ≠ 0#64)
    (hc : consume cfg (called s) (memOpCost (s.regs 3)) = some (charged s (memOpCost (s.regs 3))))
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rSysCopy) save units
      [x.regs 1, src, x.regs 3 - 1#64, 0#64, fillWord (x.regs 2), x.opPtr, x.cfg, 0#64, recBase, fin] ret) :
    ∃ (m : Bytes) (x0 x1 x2 x3 x4 op' : Word), sysSet cfg (called s) =
        some (served s (memOpCost (s.regs 3)) m 0#64) ∧ RamAt mem cfg m₀ recBase op' m ∧
      RunsTo b mem sponge K (BitVec.ofNat 64 rSysRet) save units [x0, x1, x2, x3, x4, op', x.cfg, 0#64, recBase, fin] ret := by
  obtain ⟨hw, x0, x1, x2, op', r1, r2⟩ := copy_bytes (rd := fun a => patBytes (fillWord (x.regs 2)) (a + (x.regs 1 - src)))
    hbc he.fits hfin (len1_nat hn) (x.regs 3).isLt rfl (fun _ => rfl) h hr
  rw [readBytes_shift, patBytes_fillWord, readBytes_const, h1, h2, h3] at r1
  rw [h1, h3] at hw
  refine ⟨_, _, _, _, _, _, _, ?_, r1, r2⟩
  unfold sysSet
  dsimp only
  rw [show (called s).regs = s.regs from rfl, hc]
  simp only [Option.bind_some]
  rw [writeSlice_ram List.length_replicate hw]
  rfl

/-- **The end of `sol_memcmp_`**, whose operands' slices are `sa` and `sb`. -/
theorem cmp_served (hbc : IsRegion b sysCopySrc) {fin units src op : Word} {sa sb : ByteList} (he : SysEnv mem cfg sc ro x.cfg)
    (hfin : IsEnd cfg fin) (h4 : x.regs 4 = s.regs 4) (hr : RamAt mem cfg m₀ recBase op s.mem)
    (hc : consume cfg (called s) (memOpCost (s.regs 3)) = some (charged s (memOpCost (s.regs 3))))
    (hal : x.regs 4 <<< 62 = 0#64) (ha : readSlice cfg s.mem ro (s.regs 1) (s.regs 3).toNat = some sa)
    (hb : readSlice cfg s.mem ro (s.regs 2) (s.regs 3).toNat = some sb)
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rSysCopy) save units
      [x.regs 4, src, 3#64, 0#64, (cmpDiff sa sb).setWidth 64 ^^^ (cmpDiff sa sb).setWidth 64 <<< 32, op, x.cfg, 0#64,
        recBase, fin] ret) :
    ∃ (m : Bytes) (x0 x1 x2 x3 x4 op' : Word), sysCmp cfg sc ro (called s) =
        some (served s (memOpCost (s.regs 3)) m 0#64) ∧ RamAt mem cfg m₀ recBase op' m ∧
      RunsTo b mem sponge K (BitVec.ofNat 64 rSysRet) save units [x0, x1, x2, x3, x4, op', x.cfg, 0#64, recBase, fin] ret := by
  obtain ⟨hal4, hw, x0, x1, x2, x4, op', r1, r2⟩ := result_bytes hbc he.fits hfin hal h hr
  rw [h4] at r1 hw hal4
  refine ⟨_, _, _, _, _, _, _, ?_, r1, r2⟩
  unfold sysCmp
  dsimp only
  rw [show (called s).regs = s.regs from rfl, hc]
  simp only [Option.bind_some]
  rw [show (charged s (memOpCost (s.regs 3))).mem = s.mem from rfl, ha]
  simp only [Option.bind_some]
  rw [hb]
  simp only [Option.bind_some]
  rw [writeSlice_ram (show (leBytes _ 4).length = 4 from rfl) hw]
  simp only [Option.bind_some]
  rw [hostAligned_four hw he.host hal4]
  rfl

/-- An operand of a compare: what the reference reads. -/
theorem operand_slice (he : SysEnv mem cfg sc ro x.cfg) {va len1 : Word} {n : Nat} (m : Bytes) (hn : len1.toNat + 1 = n)
    (hpl : isRam va = false → PlaceOk (mem (x.cfg + 4#64)).1 (mem (x.cfg + 3#64)).2 va len1)
    (hmap : isRam va = true → Mapped cfg (placeAt (mem (x.cfg + 4#64)).1 va) n) :
    readSlice cfg m ro va n = some (readBytes (opndBytes mem (isRam va) (mem (x.cfg + 3#64)).1 m)
        (placeAt (mem (x.cfg + 4#64)).1 va) n) ∧ (placeAt (mem (x.cfg + 4#64)).1 va).toNat + n ≤ 2 ^ 64 := by
  unfold opndBytes placeAt at *
  cases hram : isRam va
  · obtain ⟨h1, h2⟩ := place_ro he.ro hn hram (hpl hram) m
    have := cfg.roLen.isLt
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [he.ro.vaddr]
    exact ⟨h1, by omega⟩
  · rw [hram] at hmap
    simp only [↓reduceIte] at hmap ⊢
    have hm := hmap trivial
    have := (ramOk_lt he.fits (by omega) (mapped_range he.fits (by omega) hm)).2
    exact ⟨readSlice_ram (canWrite_of he.fits hm), by omega⟩

end

/-- The syscalls the regions serve. -/
def Served (hash : BitVec 32) : Prop :=
  hash = sysLog64 ∨ hash = sysLogComputeUnits ∨ hash = sysGetStackHeight ∨ hash = sysMemcpy ∨ hash = sysMemmove ∨
    hash = sysMemset ∨ hash = sysMemcmp

instance (hash : BitVec 32) : Decidable (Served hash) := by unfold Served; infer_instance

/-- The word machine's syscalls, those the regions serve. -/
def servedSys (cfg : Cfg) (sc : SysCfg) (ro : Bytes) : Sys := fun hash s =>
  if Served hash then builtinSys cfg sc ro hash s else none

theorem served_of {hash : BitVec 32}
    (h : (isMemN (hash.setWidth 64) || isLogN (hash.setWidth 64) || isHeightN (hash.setWidth 64)) = true) : Served hash := by
  have key : ∀ lit : BitVec 32, hash.setWidth 64 = lit.setWidth 64 → hash = lit := fun lit h => by
    have := congrArg (fun v : Word => v.setWidth 32) h
    simpa using this
  simp only [isMemN, isMoveN, isCpyN, isSetN, isCmpN, isLogN, isHeightN, Bool.or_eq_true, decide_eq_true_eq] at h
  unfold Served
  rcases h with ((((h | h) | h) | h) | (h | h)) | h
  · exact .inr (.inr (.inr (.inl (key sysMemcpy h))))
  · exact .inr (.inr (.inr (.inr (.inl (key sysMemmove h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (key sysMemset h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (key sysMemcmp h))))))
  · exact .inl (key sysLog64 h)
  · exact .inr (.inl (key sysLogComputeUnits h))
  · exact .inr (.inr (.inl (key sysGetStackHeight h)))

section
variable (cfg sc ro)

theorem builtin_memcpy : builtinSys cfg sc ro sysMemcpy = sysCopy cfg ro true := by
  funext s
  simp [builtinSys, sysAbort, sysPanic, sysLog, sysLog64, sysLogComputeUnits, sysMemcpy]
theorem builtin_memmove : builtinSys cfg sc ro sysMemmove = sysCopy cfg ro false := by
  funext s
  simp [builtinSys, sysAbort, sysPanic, sysLog, sysLog64, sysLogComputeUnits, sysMemcpy, sysMemmove]
theorem builtin_memset : builtinSys cfg sc ro sysMemset = sysSet cfg := by
  funext s
  simp [builtinSys, sysAbort, sysPanic, sysLog, sysLog64, sysLogComputeUnits, sysMemcpy, sysMemmove, sysMemset]
theorem builtin_memcmp : builtinSys cfg sc ro sysMemcmp = sysCmp cfg sc ro := by
  funext s
  simp [builtinSys, sysAbort, sysPanic, sysLog, sysLog64, sysLogComputeUnits, sysMemcpy, sysMemmove, sysMemset, sysMemcmp]
theorem builtin_log64 : builtinSys cfg sc ro sysLog64 = sysLogUnits cfg := by
  funext s
  simp [builtinSys, sysAbort, sysPanic, sysLog, sysLog64]
theorem builtin_logUnits : builtinSys cfg sc ro sysLogComputeUnits = sysLogUnits cfg := by
  funext s
  simp [builtinSys, sysAbort, sysPanic, sysLog, sysLog64, sysLogComputeUnits]
theorem builtin_height : builtinSys cfg sc ro sysGetStackHeight = sysStackHeight cfg sc := by
  funext s
  simp [builtinSys, sysAbort, sysPanic, sysLog, sysLog64, sysLogComputeUnits, sysMemcpy, sysMemmove, sysMemset, sysMemcmp,
    sysLogPubkey, sysLogData, sysGetStackHeight]

end

/-- The kinds of a syscall number: memory, log, stack height, copy without overlap, copy, fill, compare. -/
def kinds (h : Word) : List Bool := [isMemN h, isLogN h, isHeightN h, isCpyN h, isMoveN h, isSetN h, isCmpN h]

theorem kinds_eq {h : Word} {a b c d e f g : Bool} (hk : kinds h = [a, b, c, d, e, f, g]) :
    isMemN h = a ∧ isLogN h = b ∧ isHeightN h = c ∧ isCpyN h = d ∧ isMoveN h = e ∧ isSetN h = f ∧ isCmpN h = g := by
  simpa [kinds] using hk

theorem copy_nil {s : SbpfWordSem.St} {o : Bool} {cost : Word} (hn : s.regs 3 = 0#64)
    (hc : consume cfg (called s) (memOpCost (s.regs 3)) = some (charged s cost)) :
    sysCopy cfg ro o (called s) = some (served s cost s.mem 0#64) := by
  unfold sysCopy
  dsimp only
  rw [show (called s).regs = s.regs from rfl, hc]
  simp only [Option.bind_some, hn, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte]
  rfl

theorem set_nil {s : SbpfWordSem.St} {cost : Word} (hn : s.regs 3 = 0#64)
    (hc : consume cfg (called s) (memOpCost (s.regs 3)) = some (charged s cost)) :
    sysSet cfg (called s) = some (served s cost s.mem 0#64) := by
  unfold sysSet
  dsimp only
  rw [show (called s).regs = s.regs from rfl, hc]
  simp only [Option.bind_some, hn]
  rfl

/-- **The syscall regions run the word machine's syscalls.** -/
theorem sys_exec (hb15 : IsRegion b sysSrc) (hb16 : IsRegion b sysCopySrc) (hb17 : IsRegion b sysCmpSrc)
    (hb18 : IsRegion b sysRetSrc) {x : In} {s : SbpfWordSem.St} {loc : Loc} {ret : Word} {hash : BitVec 32}
    (he : SysEnv mem cfg sc ro x.cfg) (hs : StAt mem cfg loc x s) (hr : RamAt mem cfg m₀ (mem (x.cfg + 2#64)).2 x.opPtr s.mem)
    (himm : x.imm = hash.setWidth 64) (hinv : isRecordedN (hash.setWidth 64) = false) (hd : loc.At (x.d >>> 32) (s.pc + 1#64))
    (hpc : s.pc + 1#64 < cfg.numSlots)
    (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 rSys) x.cell x.units x.carry ret) :
    ∃ (s' : SbpfWordSem.St) (x' : In),
      SbpfWordSem.exec cfg ro (servedSys cfg sc ro) (.callSyscall hash) s = some (.cont s') ∧
      StAt mem cfg loc x' s' ∧ x'.cfg = x.cfg ∧
      ((x.units >>> 32).toNat + 1 < 2 ^ 32 → x'.units >>> 32 = x.units >>> 32 + 1#64) ∧
      RamAt mem cfg m₀ (mem (x.cfg + 2#64)).2 x'.opPtr s'.mem ∧ RunsAt b mem sponge K x' ret := by
  have hl := sys_lane hb15 h
  rw [ite_eq_right (show ¬ isRecordedN x.imm = true by rw [himm, hinv]; decide)] at hl
  unfold SysLane at hl
  dsimp only at hl
  obtain ⟨q, save, hq, hserv, hbud, hov, hplB, hplA, hout, sv1, sv2, sv3, hrun⟩ := hl
  rw [himm] at hq hserv hbud hov hplB hplA hout hrun
  rw [he.budget] at hbud
  have hsv : Saved mem x save := ⟨sv1, sv2, sv3⟩
  have h1 := hs.regs 1 (by decide)
  have h2 := hs.regs 2 (by decide)
  have h3 := hs.regs 3 (by decide)
  have h4 := hs.regs 4 (by decide)
  have hfin : IsEnd cfg ((mem (sbpfCfgCell + 2#64)).2 + 0x400000000#64) := by
    unfold IsEnd
    rw [he.input, BitVec.toNat_add]
    have := he.fits.input
    simp only [BitVec.toNat_ofNat]; omega
  have hsrv := served_of hserv
  -- From the reference's result to the next slot.
  have close : ∀ (cost : Word) (m : Bytes) (r0 x0 x1 x2 x3 x4 op' x8 x9 : Word), cost.toNat < 2 ^ 57 →
      ((x.units &&& 0xFFFFFFFF#64) + 1#64 + cost).toNat ≤ cfg.budget.toNat →
      builtinSys cfg sc ro hash (called s) = some (served s cost m r0) → RamAt mem cfg m₀ (mem (x.cfg + 2#64)).2 op' m →
      RunsTo b mem sponge K (BitVec.ofNat 64 rSysRet) save (x.units + tick + cost) [x0, x1, x2, x3, x4, op', x.cfg, r0, x8, x9] ret →
      ∃ (s' : SbpfWordSem.St) (x' : In),
        SbpfWordSem.exec cfg ro (servedSys cfg sc ro) (.callSyscall hash) s = some (.cont s') ∧
        StAt mem cfg loc x' s' ∧ x'.cfg = x.cfg ∧
        ((x.units >>> 32).toNat + 1 < 2 ^ 32 → x'.units >>> 32 = x.units >>> 32 + 1#64) ∧
        RamAt mem cfg m₀ (mem (x.cfg + 2#64)).2 x'.opPtr s'.mem ∧ RunsAt b mem sponge K x' ret := by
    intro cost m r0 x0 x1 x2 x3 x4 op' x8 x9 hc57 hb hsys hr' hrun'
    obtain ⟨_, hu⟩ := consume_eq hs.units he.small hc57 hb
    obtain ⟨x', g1, g2, g3, g4, g5⟩ := sys_back hb18 hs hsv hd hpc hu hr' hrun'
    refine ⟨_, x', ?_, g1, g2, fun hw => ?_, g4, g5⟩
    · show (servedSys cfg sc ro hash (called s)).map _ = _
      unfold servedSys
      rw [ite_eq_left hsrv, hsys]; rfl
    · rw [g3]; exact high_tick hb he.small hc57 hw
  unfold Served at hsrv
  -- The two kinds of charge.
  have fixed : isMemN (hash.setWidth 64) = false → ((x.units &&& 0xFFFFFFFF#64) + 1#64 + 100#64).toNat ≤ cfg.budget.toNat ∧
      consume cfg (called s) 100#64 = some (charged s 100#64) := by
    intro hm
    rw [hm] at hbud
    simp only [Bool.false_eq_true, ↓reduceIte] at hbud
    exact ⟨hbud, (consume_eq hs.units he.small (by decide) hbud).1⟩
  have byLen : isMemN (hash.setWidth 64) = true →
      (if isMemN (hash.setWidth 64) = true then (if q.toNat < 10 then 10#64 else q) else 100#64) = memOpCost (s.regs 3) ∧
      (memOpCost (s.regs 3)).toNat < 2 ^ 57 ∧
      ((x.units &&& 0xFFFFFFFF#64) + 1#64 + memOpCost (s.regs 3)).toNat ≤ cfg.budget.toNat ∧
      consume cfg (called s) (memOpCost (s.regs 3)) = some (charged s (memOpCost (s.regs 3))) := by
    intro hm
    obtain ⟨q1, q2⟩ := hq hm
    obtain ⟨c1, c2⟩ := cost_eq q1 q2
    rw [h3] at c1 c2
    rw [hm] at hbud ⊢
    simp only [↓reduceIte] at hbud ⊢
    rw [c1] at hbud
    exact ⟨c1, c2, hbud, (consume_eq hs.units he.small c2 hbud).1⟩
  rcases hsrv with e | e | e | e | e | e | e
  -- `sol_log_64_`, `sol_log_compute_units_`, `sol_get_stack_height`
  · subst e
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := kinds_eq (h := sysLog64.setWidth 64) (show kinds _ = [false, true, false, false, false, false, false] by decide)
    obtain ⟨b1, b2⟩ := fixed k1
    simp only [k1, k3, k5, k6, k7, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hrun
    refine close 100#64 s.mem 0#64 _ _ _ _ _ _ _ _ (by decide) b1 ?_ hr hrun
    rw [builtin_log64]; unfold sysLogUnits; rw [b2]; rfl
  · subst e
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := kinds_eq (h := sysLogComputeUnits.setWidth 64) (show kinds _ = [false, true, false, false, false, false, false] by decide)
    obtain ⟨b1, b2⟩ := fixed k1
    simp only [k1, k3, k5, k6, k7, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hrun
    refine close 100#64 s.mem 0#64 _ _ _ _ _ _ _ _ (by decide) b1 ?_ hr hrun
    rw [builtin_logUnits]; unfold sysLogUnits; rw [b2]; rfl
  · subst e
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := kinds_eq (h := sysGetStackHeight.setWidth 64) (show kinds _ = [false, false, true, false, false, false, false] by decide)
    obtain ⟨b1, b2⟩ := fixed k1
    simp only [k1, k3, k5, k6, k7, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hrun
    rw [he.height] at hrun
    refine close 100#64 s.mem sc.stackHeight _ _ _ _ _ _ _ _ (by decide) b1 ?_ hr hrun
    rw [builtin_height]; unfold sysStackHeight; rw [b2]; rfl
  -- `sol_memcpy_`
  · subst e
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := kinds_eq (h := sysMemcpy.setWidth 64) (show kinds _ = [true, false, false, true, true, false, false] by decide)
    obtain ⟨c0, c1, c2, c3⟩ := byLen k1
    rw [c0] at hrun
    by_cases hn : x.regs 3 = 0#64
    · simp only [k1, k3, k5, k6, k7, hn, ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_and, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte] at hrun
      exact close _ s.mem 0#64 _ _ _ _ _ _ _ _ c1 c2 (by rw [builtin_memcpy]; exact copy_nil (h3 ▸ hn) c3) hr hrun
    · simp only [k1, k3, k5, k6, k7, hn, ne_eq, not_false_eq_true, decide_true, Bool.not_true, Bool.not_false, Bool.and_true,
        Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨m, y0, y1, y2, y3, y4, op', g1, g2, g3⟩ := copy_served hb16 he hfin true h1 h2 h3 hr hn c3
        (fun _ => hov k4) (fun hf => hplB (by rw [k5]; rfl) (by simp [hn]) hf) hrun
      exact close _ m 0#64 _ _ _ _ _ _ _ _ c1 c2 (by rw [builtin_memcpy]; exact g1) g2 g3
  -- `sol_memmove_`
  · subst e
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := kinds_eq (h := sysMemmove.setWidth 64) (show kinds _ = [true, false, false, false, true, false, false] by decide)
    obtain ⟨c0, c1, c2, c3⟩ := byLen k1
    rw [c0] at hrun
    by_cases hn : x.regs 3 = 0#64
    · simp only [k1, k3, k5, k6, k7, hn, ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_and, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte] at hrun
      exact close _ s.mem 0#64 _ _ _ _ _ _ _ _ c1 c2 (by rw [builtin_memmove]; exact copy_nil (h3 ▸ hn) c3) hr hrun
    · simp only [k1, k3, k5, k6, k7, hn, ne_eq, not_false_eq_true, decide_true, Bool.not_true, Bool.not_false, Bool.and_true,
        Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨m, y0, y1, y2, y3, y4, op', g1, g2, g3⟩ := copy_served hb16 he hfin false h1 h2 h3 hr hn c3
        (fun h => absurd h (by decide)) (fun hf => hplB (by rw [k5]; rfl) (by simp [hn]) hf) hrun
      exact close _ m 0#64 _ _ _ _ _ _ _ _ c1 c2 (by rw [builtin_memmove]; exact g1) g2 g3
  -- `sol_memset_`
  · subst e
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := kinds_eq (h := sysMemset.setWidth 64) (show kinds _ = [true, false, false, false, false, true, false] by decide)
    obtain ⟨c0, c1, c2, c3⟩ := byLen k1
    rw [c0] at hrun
    by_cases hn : x.regs 3 = 0#64
    · simp only [k1, k3, k5, k6, k7, hn, ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_and, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte] at hrun
      exact close _ s.mem 0#64 _ _ _ _ _ _ _ _ c1 c2 (by rw [builtin_memset]; exact set_nil (h3 ▸ hn) c3) hr hrun
    · simp only [k1, k3, k5, k6, k7, hn, ne_eq, not_false_eq_true, decide_true, Bool.not_true, Bool.not_false, Bool.and_true,
        Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨m, y0, y1, y2, y3, y4, op', g1, g2, g3⟩ := set_served hb16 he hfin h1 h2 h3 hr hn c3 hrun
      exact close _ m 0#64 _ _ _ _ _ _ _ _ c1 c2 (by rw [builtin_memset]; exact g1) g2 g3
  -- `sol_memcmp_`
  · subst e
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := kinds_eq (h := sysMemcmp.setWidth 64) (show kinds _ = [true, false, false, false, false, false, true] by decide)
    obtain ⟨c0, c1, c2, c3⟩ := byLen k1
    have hal := hout k7
    rw [c0] at hrun
    by_cases hn : x.regs 3 = 0#64
    · simp only [k1, k3, k5, k6, k7, hn, ne_eq, not_true_eq_false, decide_false, Bool.not_false, Bool.and_false, Bool.false_and,
        Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hrun
      have hz : (s.regs 3).toNat = 0 := by rw [← h3, hn]; rfl
      obtain ⟨m, y0, y1, y2, y3, y4, op', g1, g2, g3⟩ := cmp_served (sa := []) (sb := []) hb16 he hfin h4 hr c3 hal
        (by rw [hz]; rfl) (by rw [hz]; rfl) hrun
      exact close _ m 0#64 _ _ _ _ _ _ _ _ c1 c2 (by rw [builtin_memcmp]; exact g1) g2 g3
    · simp only [k1, k3, k5, k6, k7, hn, ne_eq, not_false_eq_true, decide_true, Bool.not_true, Bool.not_false, Bool.and_true,
        Bool.true_and, Bool.false_and, Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨m1, m3, ml⟩ := cmpMode_bits (isRam (x.regs 1)) (isRam (x.regs 2))
      have hl1 := len1_nat hn
      obtain ⟨p1, p2⟩ := cmp_mapped hb17 he.fits hfin _ (Nat.le_refl _) hrun hr
      rw [m1, hl1] at p1
      rw [m3, hl1] at p2
      obtain ⟨sa, fa⟩ := operand_slice he s.mem hl1 (fun hf => hplA k7 (by simp [hn]) hf) p1
      obtain ⟨sb, _⟩ := operand_slice he s.mem hl1 (fun hf => hplB (by rw [k7, Bool.or_true]) (by simp [hn]) hf) p2
      obtain ⟨op1, d, r1, r2, r3⟩ := cmp_loop (m := s.mem) (ma := opndBytes mem (isRam (x.regs 1)) (mem (x.cfg + 3#64)).1 s.mem)
        (mb := opndBytes mem (isRam (x.regs 2)) (mem (x.cfg + 3#64)).1 s.mem) hb17 he.fits hfin _ (Nat.le_refl _) (by rw [hl1]; exact fa)
        (by rw [hl1]; exact (x.regs 3).isLt) (by rw [m1]) (by rw [m3]) hrun hr
      rw [ml, hl1] at r2
      simp only [ne_eq, not_true_eq_false, ↓reduceIte] at r2
      rw [h1, h3] at sa
      rw [h2, h3] at sb
      rw [r2, h1, h2, h3] at r3
      obtain ⟨m, y0, y1, y2, y3, y4, op', g1, g2, g3⟩ := cmp_served hb16 he hfin h4 r1 c3 hal sa sb r3
      exact close _ m 0#64 _ _ _ _ _ _ _ _ c1 c2 (by rw [builtin_memcmp]; exact g1) g2 g3

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms PanZk.Zkvm.SbpfChipletSound.sys_exec
