-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Machine

/-!
# Where the product may be called

`ProdPre` asks of the memory what `prod` needs: tables, zeros, frames, and that they are apart. `prodPre_of_layout`:
all of it holds in a machine laid out as the runtime lays one out (the tables as read-only data at 0, a stack of 64
frames whose part past the thirtieth is zero), for a frame at most 29 deep and elements in the input or the heap. So
the hypotheses of `prod_exec` are ones a run has. `prod_emitted` is `prod_runs` of the program that was written, with
those hypotheses in place of `ProdPre`.
-/

namespace SolanaLift.Asm
open Trjitt Trjitt.Sbpf Dsig.BinField Dsig.Piop

set_option autoImplicit false

/-- `n` bytes at `a` are in the input or in the heap. -/
def InData (g : GuestMem) (a : UInt64) (n : Nat) : Prop :=
  (0x400000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x400000000 + g.input.data.size) ∨
  (0x300000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x300000000 + g.heap.data.size)

/-- A byte before a region, or after it, is not in it. -/
theorem not_in {x w n : UInt64} (hw : w.toNat + n.toNat ≤ 2 ^ 64) (h : x.toNat < w.toNat ∨ w.toNat + n.toNat ≤ x.toNat) :
    ¬ (x - w < n) := by
  have := x.toNat_lt
  have := w.toNat_lt
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub]
  omega

theorem toNat_add_of_lt (a i : UInt64) (h : a.toNat + i.toNat < 2 ^ 64) : (a + i).toNat = a.toNat + i.toNat := by
  rw [UInt64.toNat_add]; omega

/-- **`ProdPre` in a machine laid out as the runtime lays one out.** -/
theorem prodPre_of_layout {g : GuestMem} (F : Flat g) (T : Tower.TablesOk (memOf g).byte) (hsz : g.rodata.data.size = 401376)
    (hst : g.stack.data.size = 0x40000) (hz : ∀ i, 0x1E000 ≤ i → i < 0x40000 → g.stack.data.get! i = 0)
    (s : St) (hm : s.mem = memOf g)
    (hf : 0x200000000 + 160 ≤ (s.reg fp).toNat ∧ (s.reg fp).toNat + 4096 ≤ 0x20001E000)
    (hx : InData g (s.reg r1) 24) (hy : InData g (s.reg r2) 24) (ho : InData g (s.reg r3) 24) : Tower.ProdPre s := by
  have := F.inputSize
  have := F.heapSize
  have hzn : (UInt64.ofNat Tower.zeros).toNat = 0x20001E000 := rfl
  have e160 : (s.reg fp - 160).toNat = (s.reg fp).toNat - 160 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))
  have e4040 : (s.reg fp + 4040).toNat = (s.reg fp).toNat + 4040 :=
    toNat_add_of_lt _ _ (by simp only [UInt64.reduceToNat]; omega)
  -- a byte of the stack
  have stack : ∀ a : UInt64, 0x200000000 ≤ a.toNat → a.toNat < 0x200040000 → s.mem.rd a ∧ s.mem.wr a := fun a h1 h2 => by
    rw [hm]
    exact ⟨.inl ⟨h1, by rw [hst]; exact h2⟩, .inl ⟨h1, by rw [hst]; exact h2⟩⟩
  -- a byte of an element
  have data : ∀ (a : UInt64) (n : Nat), InData g a n → ∀ i : UInt64, i.toNat < n →
      (s.mem.rd (a + i) ∧ s.mem.wr (a + i)) ∧ 0x300000000 ≤ (a + i).toNat := fun a n h i hi => by
    rw [hm]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e := toNat_add_of_lt a i (by omega)
      exact ⟨⟨.inr (.inl ⟨by omega, by omega⟩), .inr (.inl ⟨by omega, by omega⟩)⟩, by omega⟩
    · have e := toNat_add_of_lt a i (by omega)
      exact ⟨⟨.inr (.inr (.inl ⟨by omega, by omega⟩)), .inr (.inr ⟨by omega, by omega⟩)⟩, by omega⟩
  -- a byte the tables or the zeros have
  have tabs : ∀ a, Tower.InTables a → ∀ i : UInt64, i < 2 →
      (a + i).toNat < 401376 ∨ (0x20001E000 ≤ (a + i).toNat ∧ (a + i).toNat < 0x200040000) := fun a h i hi => by
    have hi' := UInt64.lt_iff_toNat_lt.mp hi
    simp only [UInt64.reduceToNat] at hi'
    rcases h with h | ⟨h1, h2⟩
    · have h' := UInt64.lt_iff_toNat_lt.mp h
      simp only [UInt64.reduceToNat] at h'
      left; rw [toNat_add_of_lt a i (by omega)]; omega
    · have h1' := UInt64.le_iff_toNat_le.mp h1
      have h2' := UInt64.lt_iff_toNat_lt.mp h2
      rw [hzn] at h1'
      rw [show (UInt64.ofNat Tower.zeros + 139263).toNat = 0x20001E000 + 139263 from rfl] at h2'
      right; rw [toNat_add_of_lt a i (by omega)]; omega
  have w1 : (s.reg fp - 160).toNat + (160 : UInt64).toNat ≤ 2 ^ 64 := by rw [e160]; simp only [UInt64.reduceToNat]; omega
  have w2 : (s.reg fp + 4040).toNat + (56 : UInt64).toNat ≤ 2 ^ 64 := by rw [e4040]; simp only [UInt64.reduceToNat]; omega
  have lt24 : ∀ i : UInt64, i < 24 → i.toNat < 24 := fun i hi => UInt64.lt_iff_toNat_lt.mp hi
  refine {
    tab := by rw [hm]; exact T
    zero := ?_
    tabR := fun a h i hi => ?_
    xR := fun i hi => (data _ 24 hx i (lt24 i hi)).1.1
    yR := fun i hi => (data _ 24 hy i (lt24 i hi)).1.1
    outW := fun i hi => (data _ 24 ho i (lt24 i hi)).1.2
    frameR := fun i hi => ?_
    frameW := fun i hi => ?_
    nextR := fun i hi => ?_
    nextW := fun i hi => ?_
    tabF := fun a h i hi => ?_
    xF := fun i hi => ?_
    yF := fun i hi => ?_ }
  · intro i hi
    have hi' := UInt64.lt_iff_toNat_lt.mp hi
    simp only [UInt64.reduceToNat] at hi'
    have e : (UInt64.ofNat Tower.zeros + i).toNat = 0x20001E000 + i.toNat := by rw [toNat_add_of_lt _ _ (by omega), hzn]
    rw [hm]
    simp only [memOf, inStack, e]
    rw [ite_eq_left (by omega), show 0x20001E000 + i.toNat - 0x200000000 = 0x1E000 + i.toNat by omega]
    exact hz _ (by omega) (by omega)
  · rcases tabs a h i hi with k | ⟨k1, k2⟩
    · rw [hm]
      refine .inr (.inr (.inr ?_))
      show (a + i).toNat < g.rodata.data.size
      rw [hsz]; exact k
    · exact (stack _ (by omega) k2).1
  · have hi' := UInt64.lt_iff_toNat_lt.mp hi
    simp only [UInt64.reduceToNat] at hi'
    have e := toNat_add_of_lt (s.reg fp - 160) i (by omega)
    exact (stack _ (by omega) (by omega)).1
  · have hi' := UInt64.lt_iff_toNat_lt.mp hi
    simp only [UInt64.reduceToNat] at hi'
    have e := toNat_add_of_lt (s.reg fp - 160) i (by omega)
    exact (stack _ (by omega) (by omega)).2
  · have hi' := UInt64.lt_iff_toNat_lt.mp hi
    simp only [UInt64.reduceToNat] at hi'
    have e := toNat_add_of_lt (s.reg fp + 4040) i (by omega)
    exact (stack _ (by omega) (by omega)).1
  · have hi' := UInt64.lt_iff_toNat_lt.mp hi
    simp only [UInt64.reduceToNat] at hi'
    have e := toNat_add_of_lt (s.reg fp + 4040) i (by omega)
    exact (stack _ (by omega) (by omega)).2
  · have k := tabs a h i hi
    exact ⟨not_in w1 (by simp only [UInt64.reduceToNat]; omega), not_in w2 (by simp only [UInt64.reduceToNat]; omega)⟩
  · have k := (data _ 24 hx i (lt24 i hi)).2
    exact ⟨not_in w1 (by simp only [UInt64.reduceToNat]; omega), not_in w2 (by simp only [UInt64.reduceToNat]; omega)⟩
  · have k := (data _ 24 hy i (lt24 i hi)).2
    exact ⟨not_in w1 (by simp only [UInt64.reduceToNat]; omega), not_in w2 (by simp only [UInt64.reduceToNat]; omega)⟩

/-- **The product of the program that was written.** In a machine that has the tables `Tower.build` wrote and is laid
out as the runtime lays one out, standing at a call of `prod` at most 28 calls deep with the two elements and the
place of the result in the input or the heap, the three words at `r3` come back as the product in `GF(2^192)` of the
elements at `r1` and `r2`, in at most 789 steps and units. -/
theorem prod_emitted {out : Assembled} (h : Tower.build = .ok out) {vm : VmState} (A : AtCall out.prog Tower.functions 4 vm)
    (hro : vm.mem.rodata.data = Tower.tables) (hst : vm.mem.stack.data.size = 0x40000)
    (hz : ∀ i, 0x1E000 ≤ i → i < 0x40000 → vm.mem.stack.data.get! i = 0)
    (hf : 0x200000000 ≤ (vm.getReg fp).toNat ∧ (vm.getReg fp).toNat + 8192 ≤ 0x20001E000)
    (hx : InData vm.mem (vm.getReg r1) 24) (hy : InData vm.mem (vm.getReg r2) 24) (ho : InData vm.mem (vm.getReg r3) 24)
    (hc : 789 ≤ vm.cu.toInt) (hd : vm.frames.size < 61) :
    ∃ n vm', n ≤ 789 ∧ Steps out.prog n vm vm' ∧ vm'.pc = vm.pc + 1 ∧ vm'.cu.toInt = vm.cu.toInt - n ∧
      vm'.frames = vm.frames ∧
      val3 (get64 (memOf vm'.mem).byte (vm.getReg r3)) (get64 (memOf vm'.mem).byte (vm.getReg r3 + 8))
          (get64 (memOf vm'.mem).byte (vm.getReg r3 + 16)) =
        CommRingOps.mul
          (val3 (get64 (memOf vm.mem).byte (vm.getReg r1)) (get64 (memOf vm.mem).byte (vm.getReg r1 + 8))
            (get64 (memOf vm.mem).byte (vm.getReg r1 + 16)))
          (val3 (get64 (memOf vm.mem).byte (vm.getReg r2)) (get64 (memOf vm.mem).byte (vm.getReg r2 + 8))
            (get64 (memOf vm.mem).byte (vm.getReg r2 + 16))) := by
  obtain ⟨P, -, T⟩ := Tower.build_is h
  have hsz : vm.mem.rodata.data.size = 401376 := by
    rw [hro]
    unfold Tower.build at h
    split at h
    · rename_i hc
      simp only [Tower.tablesCheck, Bool.and_eq_true, beq_iff_eq] at hc
      exact hc.1.1.1.1.1.1
    · cases h
  have ef : ((stOf vm).enter.reg fp).toNat = (vm.getReg fp).toNat + 4096 := by
    rw [enter_fp]
    exact toNat_add_of_lt (vm.getReg fp) 4096 (by simp only [UInt64.reduceToNat]; omega)
  refine prod_runs P (f := 4) (cookFn := 1) (mulFn := 2) rfl rfl rfl A hc hd
    (prodPre_of_layout A.flat (T _ A.flat hro) hsz hst hz _ (enter_mem _) (by rw [ef]; omega) ?_ ?_ ?_)
  · rw [enter_reg _ r1 (by decide)]; exact hx
  · rw [enter_reg _ r2 (by decide)]; exact hy
  · rw [enter_reg _ r3 (by decide)]; exact ho

end SolanaLift.Asm
