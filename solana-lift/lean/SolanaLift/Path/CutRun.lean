import SolanaLift.Path.RunDump
import SolanaLift.Refine.Mem
import Trjitt.Decompile.Generate

/-!
# Decompiled paths on an input cut into regions

trjitt's `#decompile` proves a path of a program on one flat input buffer (`Edge`,
`StackReturns`). Current mainnet maps each account's data as its own region, with unmapped growth
space after it, so a path runs there only if each of its input accesses lies inside one region,
and each store inside a writable one. This file states that and proves the run.

* `cutVm`: the machine of a snapshot whose input is the regions of a shape, each a window of the
  snapshot's buffer. `spaceVm` is one (`spaceVm_cut`).
* `Acc`: an access lies inside one region of the shape; `Cuts`: the regions lie in order inside
  the buffer.
* `CutStep`, `CutReturns`: steps and paths of `cutVm`, from the same facts the flat path uses.
* `#cut_path name`: for a path `name` made by `#decompile`, reads its code back from `nameCode`
  and proves `name_cut`: on every input satisfying the flat path's guard, for every shape whose
  regions hold the path's accesses (`nameAccess`, which the command writes out), the machine on
  the cut input ends in the flat path's final snapshot, cut the same way.
-/

namespace SolanaLift.CutRun
open Trjitt Trjitt.Sbpf Trjitt.Decompile SolanaLift.Path SolanaLift.Refine

set_option autoImplicit false

/-! ## The machine -/

/-- Memory `m` with its input the regions of `sh`, windows of `d`. -/
def cutMem (sh : RunShape) (d : ByteArray) (m : GuestMem) : GuestMem :=
  { m with input := regionOf d sh.first, extRegions := sh.rest.map (regionOf d) }

/-- The machine of snapshot `s` in frame `f`, its input cut into the regions of `sh`. -/
def cutVm (sh : RunShape) (s : Snap) (f : VmState) (cu : Int64) : VmState :=
  { s.vm f cu with mem := cutMem sh s.data f.mem }

/-- The regions of `sh` lie inside a buffer of `n < 2^32` bytes, in order. -/
structure Cuts (sh : RunShape) (n : Nat) : Prop where
  nonempty : 0 < sh.regions.size
  small : n < 2 ^ 32
  fits : ∀ k (h : k < sh.regions.size), sh.regions[k].off + sh.regions[k].size ≤ n
  ordered : ∀ i k (hik : i < k) (hk : k < sh.regions.size),
    (sh.regions[i]'(Nat.lt_trans hik hk)).off + (sh.regions[i]'(Nat.lt_trans hik hk)).size ≤
      sh.regions[k].off

/-- The `len` bytes at `i` lie inside one region of `sh`, a writable one if `wr`. -/
def Acc (sh : RunShape) (i len : Nat) (wr : Bool) : Prop :=
  ∃ k, ∃ h : k < sh.regions.size, sh.regions[k].off ≤ i ∧ i + len ≤ sh.regions[k].off + sh.regions[k].size ∧
    (wr = true → sh.regions[k].writable = true)

/-- Every region but the input lies below the input's addresses. -/
structure Below (m : GuestMem) : Prop where
  stack : m.stack.vaddr.toNat + 2 * m.stack.data.size ≤ base.toNat
  heap : m.heap.vaddr.toNat + m.heap.data.size ≤ base.toNat
  rodata : m.rodata.vaddr.toNat + m.rodata.data.size ≤ base.toNat

/-! ## Addresses and windows -/

theorem base_nat : base.toNat = 17179869184 := rfl

theorem addr_nat {i : Nat} (h : i < 2 ^ 32) : (base + UInt64.ofNat i).toNat = 17179869184 + i := by
  rw [UInt64.toNat_add, base_nat, UInt64.toNat_ofNat']
  omega

theorem offsetOf_eq (r : MemRegion) (a len : UInt64) : r.offsetOf a len =
    if r.vaddr.toNat ≤ a.toNat ∧ a.toNat - r.vaddr.toNat + len.toNat ≤ r.data.size then
      some (a.toNat - r.vaddr.toNat) else none := by
  unfold MemRegion.offsetOf
  by_cases h : r.vaddr ≤ a
  · have h' := UInt64.le_iff_toNat_le.mp h
    simp only [ge_iff_le, h, ite_true, UInt64.toNat_sub_of_le _ _ h, h', true_and]
  · have h' : ¬ r.vaddr.toNat ≤ a.toNat := fun c => h (UInt64.le_iff_toNat_le.mpr c)
    simp only [ge_iff_le, h, ite_false, h', false_and]

theorem width_pos (w : MemWidth) : 0 < w.bytes.toNat ∧ w.bytes.toNat ≤ 8 := by cases w <;> decide

theorem offsetOf_below {r : MemRegion} (h : r.vaddr.toNat + r.data.size ≤ base.toNat) {i : Nat}
    (hi : i < 2 ^ 32) (w : MemWidth) : r.offsetOf (base + UInt64.ofNat i) w.bytes = none := by
  rw [offsetOf_eq, addr_nat hi]
  rw [base_nat] at h
  have := (width_pos w).1
  exact if_neg (by omega)

theorem regionOf_vaddr (d : ByteArray) {r : RegionShape} (h : r.off < 2 ^ 32) :
    (regionOf d r).vaddr.toNat = 17179869184 + r.off := by
  show (inputBase + r.off.toUInt64).toNat = _
  exact addr_nat h

theorem regionOf_size (d : ByteArray) {r : RegionShape} (h : r.off + r.size ≤ d.size) :
    (regionOf d r).data.size = r.size := by
  show (d.extract _ _).size = _
  rw [ByteArray.size_extract]; omega

theorem extract_get! (d : ByteArray) (a b j : Nat) (h : a + j < min b d.size) :
    (d.extract a b).get! j = d.get! (a + j) := by
  simp only [ByteArray.get!, ByteArray.data_extract, Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  rw [if_pos (show j < min b d.data.size - a by
    have : d.data.size = d.size := rfl
    omega)]

theorem offsetOf_region {d : ByteArray} {r : RegionShape} (fit : r.off + r.size ≤ d.size)
    (small : d.size < 2 ^ 32) {i : Nat} (hi : i < 2 ^ 32) (w : MemWidth) :
    (regionOf d r).offsetOf (base + UInt64.ofNat i) w.bytes =
      if r.off ≤ i ∧ i + w.bytes.toNat ≤ r.off + r.size then some (i - r.off) else none := by
  rw [offsetOf_eq, addr_nat hi, regionOf_vaddr d (by omega), regionOf_size d fit]
  by_cases h : r.off ≤ i ∧ i + w.bytes.toNat ≤ r.off + r.size
  · rw [if_pos h, if_pos (by omega)]; congr 1; omega
  · rw [if_neg h, if_neg (by omega)]

theorem region_read {d : ByteArray} {r : RegionShape} (fit : r.off + r.size ≤ d.size) {i : Nat}
    {w : MemWidth} (h : r.off ≤ i ∧ i + w.bytes.toNat ≤ r.off + r.size) :
    readRegionBytes (regionOf d r) w (i - r.off) = readInput d w i := by
  have hw := memSz_bytes w
  rw [read_window (regionOf d r) w (i - r.off) d i (fun j hj => by
    show (d.extract _ _).get! _ = _
    rw [extract_get! _ _ _ _ (by omega)]
    congr 1; omega)]
  have e : readRegionBytes ⟨0, d, true⟩ w i = readInput d w i := by cases w <;> rfl
  rw [← e]
  exact (read_window ⟨0, d, true⟩ w i d i (fun _ _ => rfl)).symm

theorem write_get! (b : ByteArray) (o : Nat) (w : MemWidth) (v : UInt64) (j : Nat) :
    (writeBytesLE b o w v).get! j = if o ≤ j ∧ j < o + w.bytes.toNat ∧ j < b.size then
      UInt8.ofNat (v.toNat / 256 ^ (j - o) % 256) else b.get! j := by
  rw [writeBytesLE_eq, Svm.storeLE64, storeLE_get!, memSz_bytes]

theorem ext_get! {a b : ByteArray} (hs : a.size = b.size) (h : ∀ j, j < a.size → a.get! j = b.get! j) :
    a = b := by
  ext1
  refine Array.ext hs fun j h1 h2 => ?_
  have := h j h1
  simpa only [ByteArray.get!, getElem!_pos a.data j h1, getElem!_pos b.data j h2] using this

/-- A store inside a window is the store of the window. -/
theorem region_write {d : ByteArray} {r : RegionShape} (fit : r.off + r.size ≤ d.size) {i : Nat}
    {w : MemWidth} (h : r.off ≤ i ∧ i + w.bytes.toNat ≤ r.off + r.size) (v : UInt64) :
    regionOf (writeBytesLE d i w v) r =
      { regionOf d r with data := writeBytesLE (regionOf d r).data (i - r.off) w v } := by
  have hsz := regionOf_size d fit
  show MemRegion.mk _ _ _ = MemRegion.mk _ _ _
  congr 1
  refine ext_get! ?_ fun j hj => ?_
  · rw [writeBytesLE_size, ByteArray.size_extract, writeBytesLE_size, hsz]; omega
  · rw [ByteArray.size_extract, writeBytesLE_size] at hj
    rw [extract_get! _ _ _ _ (by rw [writeBytesLE_size]; omega), write_get!, write_get!, hsz]
    show _ = if _ then _ else (d.extract _ _).get! j
    rw [extract_get! _ _ _ _ (by omega)]
    by_cases c : i ≤ r.off + j ∧ r.off + j < i + w.bytes.toNat
    · rw [if_pos (by omega), if_pos (by omega)]; congr 4; omega
    · rw [if_neg (by omega), if_neg (by omega)]

/-- A store outside a window leaves it. -/
theorem region_write_apart {d : ByteArray} {r : RegionShape} (fit : r.off + r.size ≤ d.size) {i : Nat}
    {w : MemWidth} (h : r.off + r.size ≤ i ∨ i + w.bytes.toNat ≤ r.off) (v : UInt64) :
    regionOf (writeBytesLE d i w v) r = regionOf d r := by
  show MemRegion.mk _ _ _ = MemRegion.mk _ _ _
  congr 1
  refine ext_get! ?_ fun j hj => ?_
  · rw [ByteArray.size_extract, ByteArray.size_extract, writeBytesLE_size]
  · rw [ByteArray.size_extract, writeBytesLE_size] at hj
    rw [extract_get! _ _ _ _ (by rw [writeBytesLE_size]; omega), extract_get! _ _ _ _ (by omega),
      write_get!, if_neg (by omega)]

/-! ## Region lookup -/

theorem find_go (exts : Array MemRegion) (a len : UInt64) : ∀ (m idx : Nat), exts.size - idx = m →
    (∃ k, ∃ h : k < exts.size, idx ≤ k ∧ exts[k].offsetOf a len ≠ none) →
    ∃ k off, ∃ h : k < exts.size, findExtRegionIdxGo exts a len idx = some (k, off) ∧
      exts[k].offsetOf a len = some off := by
  intro m
  induction m with
  | zero => rintro idx hm ⟨k, h, hle, -⟩; omega
  | succ m ih =>
    rintro idx hm ⟨k, h, hle, hk⟩
    have hidx : idx < exts.size := by omega
    unfold findExtRegionIdxGo
    rw [dif_pos hidx]
    cases e : exts[idx].offsetOf a len with
    | some off => exact ⟨idx, off, hidx, rfl, e⟩
    | none =>
      refine ih (idx + 1) (by omega) ⟨k, h, ?_, hk⟩
      rcases Nat.eq_or_lt_of_le hle with rfl | lt
      · exact absurd e hk
      · exact lt

theorem rest_get {sh : RunShape} {k : Nat} (h : k < sh.rest.size) :
    ∃ h' : k + 1 < sh.regions.size, sh.rest[k] = sh.regions[k + 1] := by
  have hs : sh.rest.size = sh.regions.size - 1 := by simp [RunShape.rest]
  refine ⟨by omega, ?_⟩
  simp only [RunShape.rest, Array.getElem_extract]
  congr 1; omega

theorem first_get {sh : RunShape} (h : 0 < sh.regions.size) : sh.first = sh.regions[0] := by
  unfold RunShape.first
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]

variable {sh : RunShape} {d : ByteArray} {m : GuestMem} {w : MemWidth} {i : Nat} {cfg : AgaveConfig}

private theorem acc_lt (cut : Cuts sh d.size) {wr : Bool} (acc : Acc sh i w.bytes.toNat wr) :
    i < 2 ^ 32 := by
  obtain ⟨k, h, h1, h2, -⟩ := acc
  have := cut.fits k h; have := cut.small; have := (width_pos w).1
  omega

/-- What an access inside a region finds: the first region, or, when that misses it, the lookup
    among the others. -/
private theorem locate (cut : Cuts sh d.size) {wr : Bool} (acc : Acc sh i w.bytes.toNat wr) :
    ((regionOf d sh.first).offsetOf (base + UInt64.ofNat i) w.bytes = some (i - sh.first.off) ∧
      sh.first.off ≤ i ∧ i + w.bytes.toNat ≤ sh.first.off + sh.first.size ∧
      (wr = true → sh.first.writable = true)) ∨
    ((regionOf d sh.first).offsetOf (base + UInt64.ofNat i) w.bytes = none ∧
      ∃ k, ∃ h : k < sh.rest.size, findExtRegionIdx (sh.rest.map (regionOf d)) (base + UInt64.ofNat i) w.bytes =
          some (k, i - sh.rest[k].off) ∧
        sh.rest[k].off ≤ i ∧ i + w.bytes.toNat ≤ sh.rest[k].off + sh.rest[k].size ∧
        (wr = true → sh.rest[k].writable = true)) := by
  have hi := acc_lt cut acc
  have pos := (width_pos w).1
  have f0 := first_get cut.nonempty
  have fit0 : sh.first.off + sh.first.size ≤ d.size := by rw [f0]; exact cut.fits 0 cut.nonempty
  have off0 := offsetOf_region fit0 cut.small hi w
  obtain ⟨k, hk, h1, h2, h3⟩ := acc
  -- Two regions that hold the access are one.
  have uniq : ∀ q (hq : q < sh.regions.size), sh.regions[q].off ≤ i →
      i + w.bytes.toNat ≤ sh.regions[q].off + sh.regions[q].size → q = k := by
    intro q hq l r
    rcases Nat.lt_trichotomy q k with lt | e | gt
    · have := cut.ordered q k lt hk; omega
    · exact e
    · have := cut.ordered k q gt hq; omega
  by_cases c : sh.first.off ≤ i ∧ i + w.bytes.toNat ≤ sh.first.off + sh.first.size
  · left
    rw [off0, if_pos c]
    refine ⟨rfl, c.1, c.2, ?_⟩
    have c' := c
    rw [f0] at c'
    have := uniq 0 cut.nonempty c'.1 c'.2
    subst this
    rw [f0]; exact h3
  · right
    refine ⟨by rw [off0, if_neg c], ?_⟩
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [f0] at c; exact c ⟨h1, h2⟩
    have hrs : sh.rest.size = sh.regions.size - 1 := by simp [RunShape.rest]
    have hkr : k - 1 < sh.rest.size := by omega
    have ek : sh.rest[k - 1] = sh.regions[k] := by
      obtain ⟨h', e⟩ := rest_get hkr
      rw [e]; congr 1; omega
    have offs : ∀ q (hq : q < sh.rest.size), (regionOf d sh.rest[q]).offsetOf (base + UInt64.ofNat i) w.bytes =
        if sh.rest[q].off ≤ i ∧ i + w.bytes.toNat ≤ sh.rest[q].off + sh.rest[q].size then
          some (i - sh.rest[q].off) else none := by
      intro q hq
      obtain ⟨hq', e⟩ := rest_get hq
      exact offsetOf_region (by rw [e]; exact cut.fits _ hq') cut.small hi w
    obtain ⟨q, off, hq, found, at_⟩ := find_go (sh.rest.map (regionOf d)) (base + UInt64.ofNat i) w.bytes
      _ 0 rfl ⟨k - 1, by simpa using hkr, Nat.zero_le _, by
        rw [Array.getElem_map, offs _ hkr, if_pos (by rw [ek]; exact ⟨h1, h2⟩)]; simp⟩
    have hq' : q < sh.rest.size := by simpa using hq
    rw [Array.getElem_map, offs q hq'] at at_
    split at at_
    · rename_i cq
      cases at_
      obtain ⟨hq1, e⟩ := rest_get hq'
      have cq' := cq
      rw [e] at cq'
      have := uniq _ hq1 cq'.1 cq'.2
      refine ⟨q, hq', found, cq.1, cq.2, fun hw => ?_⟩
      subst this
      rw [e]; exact h3 hw
    · cases at_

/-- A load inside a region reads the buffer. -/
theorem cut_load (cut : Cuts sh d.size) (low : Below m) (acc : Acc sh i w.bytes.toNat false) :
    (cutMem sh d m).load w (base + UInt64.ofNat i) = some (readInput d w i) := by
  have hi := acc_lt cut acc
  have hs := offsetOf_below (r := m.stack) (by have := low.stack; omega) hi w
  have hh := offsetOf_below low.heap hi w
  have hr := offsetOf_below low.rodata hi w
  have f0 := first_get cut.nonempty
  rcases locate cut acc with ⟨e, l, r, -⟩ | ⟨e, k, hk, found, l, r, -⟩
  · have rd := region_read (d := d) (r := sh.first) (w := w)
      (by rw [f0]; exact cut.fits 0 cut.nonempty) ⟨l, r⟩
    rw [← rd]
    simp only [GuestMem.load, cutMem, hs, e]
    cases w <;> rfl
  · obtain ⟨hk1, ek⟩ := rest_get hk
    have rd := region_read (d := d) (r := sh.rest[k]) (w := w) (by rw [ek]; exact cut.fits _ hk1) ⟨l, r⟩
    have ne : (sh.rest.map (regionOf d)).isEmpty = false := by
      simp only [Array.isEmpty_eq_false_iff, ne_eq, Array.map_eq_empty_iff]
      intro h; rw [h] at hk; simp at hk
    rw [← rd]
    have g : (sh.rest.map (regionOf d))[k]! = regionOf d sh.rest[k] := by
      rw [getElem!_pos _ _ (by simpa using hk), Array.getElem_map]
    simp only [GuestMem.load, cutMem, hs, e, hh, hr, ne, Bool.false_eq_true, ite_false, loadExtRegions,
      found, g]
    cases w <;> rfl

/-- A store inside a writable region writes the buffer. -/
theorem cut_store (cut : Cuts sh d.size) (low : Below m) (acc : Acc sh i w.bytes.toNat true) (v : UInt64) :
    (cutMem sh d m).store w (base + UInt64.ofNat i) v = some (cutMem sh (writeBytesLE d i w v) m) := by
  have hi := acc_lt cut acc
  have pos := (width_pos w).1
  have hs := offsetOf_below (r := m.stack) (by have := low.stack; omega) hi w
  have hh := offsetOf_below low.heap hi w
  have hr := offsetOf_below low.rodata hi w
  have f0 := first_get cut.nonempty
  have fit0 : sh.first.off + sh.first.size ≤ d.size := by rw [f0]; exact cut.fits 0 cut.nonempty
  rcases locate cut acc with ⟨e, l, r, hw⟩ | ⟨e, k, hk, found, l, r, hw⟩
  · have hwr : (regionOf d sh.first).writable = true := hw rfl
    simp only [GuestMem.store, cutMem, hs, e, hwr, ite_true]
    congr 2
    · rw [region_write fit0 ⟨l, r⟩ v]
      show MemRegion.mk _ _ _ = MemRegion.mk _ _ _
      rw [hwr]
    · refine Array.map_congr_left fun x hx => (region_write_apart ?_ ?_ v).symm
      · obtain ⟨q, hq, rfl⟩ := Array.mem_iff_getElem.mp hx
        obtain ⟨hq1, eq⟩ := rest_get hq
        rw [eq]; exact cut.fits _ hq1
      · obtain ⟨q, hq, rfl⟩ := Array.mem_iff_getElem.mp hx
        obtain ⟨hq1, eq⟩ := rest_get hq
        have := cut.ordered 0 (q + 1) (by omega) hq1
        rw [← f0, ← eq] at this
        right; omega
  · obtain ⟨hk1, ek⟩ := rest_get hk
    have ne : (sh.rest.map (regionOf d)).isEmpty = false := by
      simp only [Array.isEmpty_eq_false_iff, ne_eq, Array.map_eq_empty_iff]
      intro h; rw [h] at hk; simp at hk
    have g : (sh.rest.map (regionOf d))[k]! = regionOf d sh.rest[k] := by
      rw [getElem!_pos _ _ (by simpa using hk), Array.getElem_map]
    have hwr : (regionOf d sh.rest[k]).writable = true := hw rfl
    have first : regionOf (writeBytesLE d i w v) sh.first = regionOf d sh.first := by
      refine region_write_apart fit0 ?_ v
      have := cut.ordered 0 (k + 1) (by omega) hk1
      rw [← f0, ← ek] at this
      left; omega
    have exts : (sh.rest.map (regionOf d)).set! k { regionOf d sh.rest[k] with
        data := writeBytesLE (regionOf d sh.rest[k]).data (i - sh.rest[k].off) w v } =
        sh.rest.map (regionOf (writeBytesLE d i w v)) := by
      refine Array.ext_getElem? fun q => ?_
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.getElem?_map, Array.getElem?_map,
        Array.size_map]
      by_cases hq : q < sh.rest.size
      · obtain ⟨hq1, eq⟩ := rest_get hq
        have fq : sh.rest[q].off + sh.rest[q].size ≤ d.size := by rw [eq]; exact cut.fits _ hq1
        rw [Array.getElem?_eq_getElem hq]
        by_cases c : k = q
        · subst c
          rw [if_pos rfl, if_pos hq]
          exact congrArg some (region_write fq ⟨l, r⟩ v).symm
        · rw [if_neg c]
          refine congrArg some (region_write_apart fq ?_ v).symm
          rcases Nat.lt_or_gt_of_ne c with lt | gt
          · have := cut.ordered (k + 1) (q + 1) (by omega) hq1
            rw [← ek, ← eq] at this; right; omega
          · have := cut.ordered (q + 1) (k + 1) (by omega) hk1
            rw [← ek, ← eq] at this; left; omega
      · rw [if_neg (by omega), Array.getElem?_eq_none (by omega)]; rfl
    simp only [GuestMem.store, cutMem, hs, e, hh, hr, ne, Bool.false_eq_true, ite_false, storeExtRegions,
      found, g, hwr, ite_true, first]
    dsimp only at exts
    rw [hwr] at exts
    rw [exts]

/-! ## Steps -/

/-- Instructions that touch neither memory nor the call stack. -/
def plain : Insn → Bool
  | .alu64Imm .. | .alu64Reg .. | .jcc64Imm .. | .jcc64Reg .. => true
  | _ => false

theorem step_plain {p : VerifiedProgram} {st st' : VmState} {j : Insn} (h : Fetch p st.pc j)
    (hj : plain j = true) (sys : SyscallHandler) (e : stepInsn p sys st = .cont st') (m : GuestMem) :
    stepInsn p sys { st with mem := m } = .cont { st' with mem := m } ∧ st'.mem = st.mem := by
  unfold stepInsn at e ⊢
  dsimp only at e ⊢
  by_cases hc : st.cu ≤ 0
  · rw [if_pos hc] at e; cases e
  rw [if_neg hc] at e ⊢
  rw [if_neg (Nat.not_le.mpr h.1), h.2] at e ⊢
  cases j <;> simp only [plain, Bool.false_eq_true] at hj <;> dsimp only [VmState.getReg, VmState.setReg] at e ⊢
  · split at e
    · cases e
    · cases e; exact ⟨rfl, rfl⟩
  · split at e
    · cases e
    · cases e; exact ⟨rfl, rfl⟩
  · cases e; exact ⟨rfl, rfl⟩
  · cases e; exact ⟨rfl, rfl⟩

/-- What a frame provides: no stack frame gaps in the program's configuration, every region
    below the input, and the spill slots. -/
structure Frame (p : VerifiedProgram) (sp : UInt64) (ks : List UInt64) (f : VmState) : Prop where
  flat : p.cfg.enableStackFrameGaps = false
  low : Below f.mem
  slots : ∀ k ∈ ks, Slot p.cfg f (sp + k)

theorem Frame.below {p : VerifiedProgram} {sp : UInt64} {ks : List UInt64} {f : VmState}
    (h : Frame p sp ks f) : StackBelow f := h.low.stack

theorem Below.pokes {f : VmState} (h : Below f.mem) (sp : UInt64) : ∀ (ws : List (UInt64 × UInt64)),
    Below (pokes f sp ws).mem
  | [] => h
  | (k, v) :: ws => by
    have ih := Below.pokes h sp ws
    refine ⟨?_, ih.heap, ih.rodata⟩
    have := ih.stack
    rw [pokes_cons, poke_vaddr, poke_size]
    exact this

/-- One step on the cut input: `s` with the spills `ws` to `t` with `ws'`. -/
def CutStep (p : VerifiedProgram) (sh : RunShape) (sp : UInt64) (ks : List UInt64)
    (s : Snap) (ws : List (UInt64 × UInt64)) (t : Snap) (ws' : List (UInt64 × UInt64)) : Prop :=
  t.data.size = s.data.size ∧ (Cuts sh s.data.size →
    ∀ (sys : SyscallHandler) (f : VmState) (cu : Int64), Frame p sp ks f → 0 < cu →
      stepInsn p sys (cutVm sh s (pokes f sp ws) cu) = .cont (cutVm sh t (pokes f sp ws') (cu - 1)))

/-- `n` steps on the cut input. -/
def CutPath (p : VerifiedProgram) (sh : RunShape) (sp : UInt64) (ks : List UInt64)
    (s : Snap) (ws : List (UInt64 × UInt64)) (n : Nat) (t : Snap) (ws' : List (UInt64 × UInt64)) : Prop :=
  t.data.size = s.data.size ∧ (Cuts sh s.data.size →
    ∀ (sys : SyscallHandler) (f : VmState) (cu : Int64) (fuel : Nat), Frame p sp ks f →
      (n : Int) ≤ cu.toInt →
      runFuel p sys (fuel + n) (cutVm sh s (pokes f sp ws) cu) =
        runFuel p sys fuel (cutVm sh t (pokes f sp ws') (cu - Int64.ofInt n)))

/-- A successful exit after `n` instructions on the cut input. -/
def CutReturns (p : VerifiedProgram) (sh : RunShape) (sp : UInt64) (ks : List UInt64)
    (s : Snap) (n : Nat) (t : Snap) (ws : List (UInt64 × UInt64)) : Prop :=
  t.data.size = s.data.size ∧ (Cuts sh s.data.size →
    ∀ (sys : SyscallHandler) (f : VmState) (cu : Int64) (fuel : Nat), Frame p sp ks f →
      (n : Int) ≤ cu.toInt →
      runFuel p sys (fuel + n) (cutVm sh s f cu) =
        .halt .ok (cutVm sh t (pokes f sp ws) (cu - Int64.ofInt n)))

variable {p : VerifiedProgram} {sp : UInt64} {ks : List UInt64} {s t u : Snap}
  {ws ws' ws'' : List (UInt64 × UInt64)} {n : Nat} {r r' : Reg} {off : Int16} {v k : UInt64}

/-- An edge of a plain instruction is a step on every cut input. -/
theorem CutStep.plain {j : Insn} (h : Fetch p s.pc j) (hj : plain j = true) (e : Edge p s t) :
    CutStep p sh sp ks s ws t ws := by
  have key : ∀ (sys : SyscallHandler) (f : VmState) (cu : Int64), StackBelow f → 0 < cu → ∀ m,
      stepInsn p sys { s.vm f cu with mem := m } = .cont { t.vm f (cu - 1) with mem := m } ∧
        t.data = s.data := by
    intro sys f cu hf hc m
    obtain ⟨a, b⟩ := step_plain (st := s.vm f cu) h hj sys (e sys f cu hf hc) m
    exact ⟨a, congrArg (fun m : GuestMem => m.input.data) b⟩
  have same : t.data = s.data := by
    refine (key defaultSyscallHandler { (default : VmState) with mem := { (default : GuestMem) with
      stack := ⟨0, ByteArray.empty, true⟩ } } 1 ?_ (by decide) default).2
    show 0 + 2 * 0 ≤ _
    exact Nat.zero_le _
  refine ⟨by rw [same], fun _ sys f cu hf hc => ?_⟩
  have := (key sys (pokes f sp ws) cu (hf.below.pokes sp ws) hc (cutMem sh s.data (pokes f sp ws).mem)).1
  unfold cutVm
  rw [this, same]

private theorem not_done {cu : Int64} (h : 0 < cu) : ¬cu ≤ 0 :=
  fun hl => Int.not_le_of_gt (Int64.lt_iff_toInt_lt.mp h) (Int64.le_iff_toInt_le.mp hl)

/-- A load inside a region. -/
theorem CutStep.load {w : MemWidth} {i : Nat} (h : Fetch p s.pc (.ldx w r r' off))
    (ha : addr s r' off = base + UInt64.ofNat i) (hz : readInput s.data w i = v)
    (acc : Acc sh i w.bytes.toNat false) : CutStep p sh sp ks s ws (s.put r v) ws := by
  refine ⟨rfl, fun cut sys f cu hf hc => ?_⟩
  have hl : (cutMem sh s.data (pokes f sp ws).mem).loadWithCfg p.cfg w (addr s r' off) = some v := by
    rw [ha, ← hz]
    simp only [GuestMem.loadWithCfg, hf.flat, Bool.not_false, ite_true]
    exact cut_load cut (hf.low.pokes sp ws) acc
  dsimp only [cutVm, Snap.vm]
  rw [stepInsn, if_neg (not_done hc), if_neg (Nat.not_le.mpr h.1), h.2]
  dsimp only [VmState.getReg, Insn.slots]
  unfold addr Snap.get at hl
  rw [hl]
  rfl

/-- A store inside a writable region. -/
theorem CutStep.store {w : MemWidth} {i : Nat} (h : Fetch p s.pc (.stx w r r' off))
    (ha : addr s r off = base + UInt64.ofNat i) (acc : Acc sh i w.bytes.toNat true) :
    CutStep p sh sp ks s ws { s with pc := s.pc + 1, data := writeBytesLE s.data i w (s.get r') } ws := by
  refine ⟨writeBytesLE_size .., fun cut sys f cu hf hc => ?_⟩
  have hl : (cutMem sh s.data (pokes f sp ws).mem).storeWithCfg p.cfg w (addr s r off) (s.get r') =
      some (cutMem sh (writeBytesLE s.data i w (s.get r')) (pokes f sp ws).mem) := by
    rw [ha]
    simp only [GuestMem.storeWithCfg, hf.flat, Bool.not_false, ite_true]
    exact cut_store cut (hf.low.pokes sp ws) acc _
  dsimp only [cutVm, Snap.vm]
  rw [stepInsn, if_neg (not_done hc), if_neg (Nat.not_le.mpr h.1), h.2]
  dsimp only [VmState.getReg, Insn.slots]
  unfold addr Snap.get at hl
  rw [hl]
  rfl

/-- An eight-byte spill to the stack. -/
theorem CutStep.spill (h : Fetch p s.pc (.stx .b8 r r' off)) (ha : addr s r off = sp + k)
    (hv : s.get r' = v) (hk : k ∈ ks) :
    CutStep p sh sp ks s ws { s with pc := s.pc + 1 } ((k, v) :: ws) := by
  refine ⟨rfl, fun _ sys f cu hf hc => ?_⟩
  have slot := (hf.slots k hk).pokes sp ws
  obtain ⟨e₁, -⟩ := slot.offsets
  have hl : (cutMem sh s.data (pokes f sp ws).mem).storeWithCfg p.cfg .b8 (addr s r off) (s.get r') =
      some (cutMem sh s.data (pokes f sp ((k, v) :: ws)).mem) := by
    rw [ha, hv]
    simp only [GuestMem.storeWithCfg, hf.flat, Bool.not_false, ite_true, GuestMem.store, cutMem,
      MemWidth.bytes, e₁, slot.2.1, pokes_cons, poke]
  dsimp only [cutVm, Snap.vm]
  rw [stepInsn, if_neg (not_done hc), if_neg (Nat.not_le.mpr h.1), h.2]
  dsimp only [VmState.getReg, Insn.slots]
  unfold addr Snap.get at hl
  rw [hl]
  simp only [pokes_cons, poke, cutMem]

/-- An eight-byte reload from the stack. -/
theorem CutStep.reload (h : Fetch p s.pc (.ldx .b8 r r' off)) (ha : addr s r' off = sp + k)
    (hk : k ∈ ks) (hv : spillLookup k ws = some v) :
    CutStep p sh sp ks s ws (s.put r v) ws := by
  refine ⟨rfl, fun _ sys f cu hf hc => ?_⟩
  have slot := (hf.slots k hk).pokes sp ws
  obtain ⟨e₁, -⟩ := slot.offsets
  have hr := read_pokes hv (hf.slots k hk).2.2.1
  rw [← (pokes_stack f sp ws).1] at hr
  have hl : (cutMem sh s.data (pokes f sp ws).mem).loadWithCfg p.cfg .b8 (addr s r' off) = some v := by
    rw [ha]
    simp only [GuestMem.loadWithCfg, hf.flat, Bool.not_false, ite_true, GuestMem.load, cutMem,
      MemWidth.bytes, e₁, hr]
  dsimp only [cutVm, Snap.vm]
  rw [stepInsn, if_neg (not_done hc), if_neg (Nat.not_le.mpr h.1), h.2]
  dsimp only [VmState.getReg, Insn.slots]
  unfold addr Snap.get at hl
  rw [hl]
  rfl

theorem CutPath.done (p : VerifiedProgram) (sh : RunShape) (sp : UInt64) (ks : List UInt64) (s : Snap)
    (ws : List (UInt64 × UInt64)) : CutPath p sh sp ks s ws 0 s ws := by
  refine ⟨rfl, fun _ sys f cu fuel _ _ => ?_⟩
  simp [show Int64.ofInt 0 = 0 from rfl]

private theorem charge {cu : Int64} (h : ((n + 1 : Nat) : Int) ≤ cu.toInt) :
    0 < cu ∧ (n : Int) ≤ (cu - 1).toInt ∧
      cu - 1 - Int64.ofInt n = cu - Int64.ofInt (n + 1 : Nat) := by
  have hl := cu.toInt_lt
  refine ⟨Int64.lt_iff_toInt_lt.mpr (by change (0 : Int) < _; omega), ?_, ?_⟩
  · rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl,
        Int.bmod_eq_of_le (by omega) (by omega)]
    omega
  · rw [Int64.sub_sub, Int64.add_comm, Int.natCast_add, Int64.ofInt_add]
    rfl

theorem CutStep.cons (e : CutStep p sh sp ks s ws t ws') (rest : CutPath p sh sp ks t ws' n u ws'') :
    CutPath p sh sp ks s ws (n + 1) u ws'' := by
  refine ⟨rest.1.trans e.1, fun cut sys f cu fuel hf hc => ?_⟩
  obtain ⟨hp, hn, he⟩ := charge hc
  rw [← Nat.add_assoc, runFuel, e.2 cut sys f cu hf hp, ← he]
  exact rest.2 (by rw [e.1]; exact cut) sys f (cu - 1) fuel hf hn

theorem CutPath.exit (path : CutPath p sh sp ks s [] n t ws) (h : Fetch p t.pc .exit) :
    CutReturns p sh sp ks s (n + 1) t ws := by
  refine ⟨path.1, fun cut sys f cu fuel hf hc => ?_⟩
  have hn : (n : Int) ≤ cu.toInt := by omega
  have hl := cu.toInt_lt
  have hpos : ¬cu - Int64.ofInt n ≤ 0 := by
    have hcast : (Int64.ofInt n).toInt = n := by
      rw [Int64.toInt_ofInt]
      apply Int.bmod_eq_of_le <;> unfold Int64.size <;> omega
    rw [Int64.le_iff_toInt_le, Int64.toInt_sub, hcast, Int.bmod_eq_of_le (by omega) (by omega)]
    change ¬_ ≤ (0 : Int)
    omega
  have first := path.2 cut sys f cu (fuel + 1) hf hn
  change runFuel p sys (fuel + 1 + n) (cutVm sh s f cu) = _ at first
  rw [Nat.add_comm n, ← Nat.add_assoc, first, runFuel]
  simp only [stepInsn, cutVm, Snap.vm, hpos, ite_false, Nat.not_le.mpr h.1, h.2]
  rw [Int64.sub_sub, Int.natCast_add, Int64.ofInt_add, Int64.add_comm]
  rfl

/-! ## The command -/

open Lean Elab Command Meta

/-- The slots of a `#decompile` code predicate: each conjunct `readRawWord text pc = some (word b)`. -/
private unsafe def readCodeImpl (code : Name) : MetaM (Array (Nat × ByteArray)) := do
  let some (.defnInfo d) := (← getEnv).find? code | throwError "no code predicate {code}"
  lambdaTelescope d.value fun _ body => do
    let mut e := body
    let mut out := #[]
    while e.isAppOfArity ``And 2 do
      let c := e.appFn!.appArg!
      e := e.appArg!
      let some (_, l, r) := c.eq? | throwError "not a slot: {c}"
      let some pc := (← instantiateMVars l.appArg!).nat? | throwError "no pc in {c}"
      let b ← evalExpr ByteArray (mkConst ``ByteArray) r.appArg!.appArg!
      out := out.push (pc, b)
    return out

@[implemented_by readCodeImpl]
private opaque readCode (code : Name) : MetaM (Array (Nat × ByteArray))

/-- `#cut_path name`: the path `#decompile name` proved on a flat input, on every cut one. The walk
    is `#decompile`'s, so the terms are its terms: the flat guard's conjuncts are projected in
    the order it wrote them, and the final snapshot and spills are `name` and `nameSpills`. -/
elab "#cut_path " name:ident : command => do
  let full ← liftCoreM (realizeGlobalConstNoOverload name)
  let codeName := full.appendAfter "Code"
  let slots ← liftTermElabM (readCode codeName)
  if slots.isEmpty then throwError "empty path"
  let codeId := mkIdent codeName
  let guardId := mkIdent (full.appendAfter "Guard")
  let nameId := mkIdent full
  let hasSpills := (← getEnv).contains (full.appendAfter "Spills")
  let accName := mkIdent (full.componentsRev.head!.appendAfter "Access")
  let cutName := mkIdent (full.componentsRev.head!.appendAfter "_cut")
  let mut buf ← `(b)
  let mut regs := (← `(0)) |> Array.replicate 11
  regs := ((regs.set! 1 (← `(Decompile.base))).set! 2 (← `(r2))).set! 10 (← `(sp))
  let mut guards := 0
  let mut accs : Array Term := #[]
  let mut edges : Array (Term × Term × Term × Term × Term) := #[]
  let mut slotKeys : Array UInt64 := #[]
  let mut spills : List (UInt64 × Term) := []
  let mut writes : Array (Nat × Nat) := #[]
  let mut staticWrites := true
  let mut exitProof ← `(True)
  for q in [:slots.size] do
    let (pc, bytes) := slots[q]!
    let bs := bytes.data.map (fun x => lit x.toNat)
    let raw ← `(ByteArray.mk #[$bs,*])
    let .ok insn := decodeAt .v0 bytes 0 | throwError "invalid slot at {pc}"
    let s ← snapshot pc regs buf
    let hw ← project (← `(hc)) q
    let fetch ← `(show Fetch p $(lit pc) (single $raw) from
      hd.fetch $hw (by decide) (by unfold decodeAtWithMode; rw [($hw)]; rfl))
    let last := q + 1 == slots.size
    let next := if last then pc else slots[q+1]!.1
    let mut edge ← `(True)
    let before ← spillList spills
    match insn with
    | .exit =>
      unless last do throwError "early exit at {pc}"
      exitProof := fetch
      continue
    | .alu64Imm op d imm =>
      let y ← alu op regs[d.toNat]! (lit (sext32To64 imm).toNat)
      regs := regs.set! d.toNat y
      edge ← `(CutStep.plain (s := $s) $fetch rfl (aluI (s := $s) (v := $y) $fetch rfl))
    | .alu64Reg op d r =>
      let y ← alu op regs[d.toNat]! regs[r.toNat]!
      regs := regs.set! d.toNat y
      edge ← `(CutStep.plain (s := $s) $fetch rfl (aluR (s := $s) (v := $y) $fetch rfl))
    | .ldx w _ _ off | .stx w _ _ off =>
      let ptr := match insn with
        | .ldx _ _ r _ | .stx _ r .. => regs[r.toNat]!
        | _ => unreachable!
      if ptr.raw == (← `(sp)).raw then
        let slot := (Int64.ofInt off.toInt).toUInt64
        unless slotKeys.contains slot do slotKeys := slotKeys.push slot
        match insn with
        | .stx _ _ r _ =>
          spills := (slot, regs[r.toNat]!) :: spills
          edge ← `(CutStep.spill (s := $s) (k := $(← slotKey slot)) (v := $(regs[r.toNat]!))
            $fetch rfl rfl (by decide))
        | .ldx _ d _ _ =>
          let some v := spilled slot spills
            | throwError "stack load at {pc} reads no earlier spill"
          regs := regs.set! d.toNat v
          edge ← `(CutStep.reload (s := $s) (k := $(← slotKey slot)) (v := $v) $fetch rfl (by decide) rfl)
        | _ => unreachable!
      else
        if off < 0 then throwError "expected nonnegative input offset at {pc}"
        let i := off.toInt.toNat
        let wi ← width w
        let fixed := ptr.raw == (← `(Decompile.base)).raw
        let mut pos := lit i
        let mut ha ← `(rfl)
        unless fixed do
          pos ← `(offset $ptr $(lit i))
          ha ← `(offset_addr $ptr $(lit i))
          guards := guards + 1
        let wr := match insn with | .stx .. => true | _ => false
        let acc ← project (← `(acc)) accs.size
        let wrT ← if wr then `(true) else `(false)
        accs := accs.push (← `(Acc sh $pos $(lit w.bytes.toNat) $wrT))
        match insn with
        | .ldx _ d _ _ =>
          let skip := fixed && staticWrites && !writes.isEmpty && writes.all fun (lo, hi) => i + w.bytes.toNat ≤ lo || hi ≤ i
          let src ← if skip then `(b) else pure buf
          let val ← if w == .b8 then `(readU64LE $src $pos)
                    else `((ByteArray.get! $src $pos).toUInt64)
          let mut eqProof ← `(rfl)
          if skip then
            let lemmaName := if w == .b8 then mkIdent ``Ir.readU64LE_writeBytesLE_disjoint
                             else mkIdent ``Ir.writeBytesLE_get!_out
            eqProof ← `(by
              dsimp only [readInput]
              repeat rw [$lemmaName:ident _ _ _ _ _ (by decide)]
              all_goals exact $eqProof)
          regs := regs.set! d.toNat val
          edge ← `(CutStep.load (s := $s) (v := $val) (i := $pos) $fetch $ha $eqProof $acc)
        | .stx _ _ r _ =>
          staticWrites := staticWrites && fixed
          writes := writes.push (i, i + w.bytes.toNat)
          buf ← `(writeBytesLE $buf $pos $wi $(regs[r.toNat]!))
          edge ← `(CutStep.store (s := $s) (i := $pos) $fetch $ha $acc)
        | _ => unreachable!
    | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off =>
      if pc + 1 == jumpTargetPc pc off then
        match insn with
        | .jcc64Imm .. => edge ← `(CutStep.plain (s := $s) $fetch rfl (neutralI (s := $s) $fetch rfl))
        | _ => edge ← `(CutStep.plain (s := $s) $fetch rfl (neutralR (s := $s) $fetch rfl))
      else
        let taken ← if next == jumpTargetPc pc off then `(true) else `(false)
        let proof ← project (← `(hg)) guards
        guards := guards + 1
        match insn with
        | .jcc64Imm .. =>
          edge ← `(CutStep.plain (s := $s) $fetch rfl (branchI (s := $s) (taken := $taken) $fetch $proof))
        | _ =>
          edge ← `(CutStep.plain (s := $s) $fetch rfl (branchR (s := $s) (taken := $taken) $fetch $proof))
    | _ => throwError "unsupported instruction at {pc}: {repr insn}"
    if last then throwError "expected a final exit"
    let t ← snapshot next regs buf
    edges := edges.push (edge, s, before, t, ← spillList spills)
  let final ← snapshot slots.back!.1 regs buf
  let access ← conjunction accs
  elabCommand (← `(/-- The input accesses of the path, each inside one region of `sh`. -/
    def $accName (sh : RunShape) (b : ByteArray) : Prop := $access))
  let ks ← `([$(← slotKeys.mapM slotKey),*])
  let ws ← spillList spills
  let mut path ← `(CutPath.done p sh sp $ks $final $ws)
  for (e, s, w, t, w') in edges.reverse do
    path ← `(CutStep.cons (let e := $e; show CutStep p sh sp $ks $s $w $t $w' from e) $path)
  let ended ← if hasSpills then
      let spillsId := mkIdent (full.appendAfter "Spills")
      `($spillsId b sp r2)
    else `([])
  elabCommand (← `(theorem $cutName {p : VerifiedProgram} {text b : ByteArray} (sp : UInt64)
      {r2 : UInt64} (sh : RunShape) (hd : Decoded p .v0 text false) (hc : $codeId text)
      (h : $guardId b) (acc : $accName sh b) :
      CutReturns p sh sp $ks (entry $(lit slots[0]!.1) b sp r2) $(lit slots.size) ($nameId b sp r2) $ended := by
    have hg := h.2
    exact CutPath.exit $path $exitProof))

end SolanaLift.CutRun
