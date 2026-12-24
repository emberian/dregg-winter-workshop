-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Refine.Mem
import SolanaLift.Vault.Claims

/-!
# The specification's memory, as the vault's proofs have it

`guest m` is the memory `m` of `Svm`'s machine, with the accounts in one copied buffer, as a memory of trjitt's: the same four regions with the same bytes. Nothing is lost on the way (`One`), so what a load reads, what
a store leaves and what a function of the runtime writes there can be said of either.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm
open SolanaLift.Vault hiding bytesAt

set_option autoImplicit false

/-- The bytes of the input. -/
def inputOf_ (m : Svm.Memory) : ByteArray := (m.input[0]?.map (·.data)).getD .empty

/-- The memory `m`, region by region. -/
def guest (m : Svm.Memory) : Sbpf.GuestMem :=
  ⟨⟨0, m.rodata, false⟩, ⟨0x200000000, m.stack, true⟩, ⟨0x300000000, m.heap, true⟩, ⟨0x400000000, inputOf_ m, true⟩, #[]⟩

/-- **The memory has one input region**, a copy of the accounts that may be written, and no region is so long that an access could run out of it into the next. -/
structure One (m : Svm.Memory) : Prop where
  input : ∃ b, m.input = #[{ vaddrOffset := 0, data := b, addressSpaceReserved := b.size, writable := true }]
  roSize : m.rodata.size + 8 ≤ 2 ^ 32
  stackSize : m.stack.size = Svm.stackMax
  heapSize : m.heap.size + 8 ≤ 2 ^ 32
  inputSize : (inputOf_ m).size + 8 ≤ 2 ^ 32

/-- How the program's memory is laid out: its version is one without gaps in the stack, with the read-only data at 0. -/
structure Lower (c : Svm.MemCfg) : Prop where
  ro : c.lowerRodata = true
  gaps : c.stackGaps = false
  vas : c.vasAdjust = false

section
variable {m : Svm.Memory} {c : Svm.MemCfg}

theorem One.region (o : One m) : m.input = #[{ vaddrOffset := 0, data := inputOf_ m, addressSpaceReserved := (inputOf_ m).size, writable := true }] := by
  obtain ⟨b, h⟩ := o.input
  have e : inputOf_ m = b := by unfold inputOf_; rw [h]; rfl
  rw [e, h]

theorem guest_flat (o : One m) : Flat (guest m) :=
  ⟨rfl, rfl, rfl, rfl, rfl, o.roSize, by show m.stack.size + 8 ≤ _; rw [o.stackSize]; decide, o.heapSize, o.inputSize, rfl, rfl, rfl⟩

/-- Two such memories that show the same are the same, but for what the transaction's accounts have grown. -/
theorem guest_inj {m' : Svm.Memory} (o : One m) (o' : One m') (h : guest m = guest m') : m' = { m with resizeDelta := m'.resizeDelta } := by
  have e1 : m.rodata = m'.rodata := congrArg (fun g : Sbpf.GuestMem => g.rodata.data) h
  have e2 : m.stack = m'.stack := congrArg (fun g : Sbpf.GuestMem => g.stack.data) h
  have e3 : m.heap = m'.heap := congrArg (fun g : Sbpf.GuestMem => g.heap.data) h
  have e4 : inputOf_ m = inputOf_ m' := congrArg (fun g : Sbpf.GuestMem => g.input.data) h
  have i := o.region
  have i' := o'.region
  rw [← e4] at i'
  obtain ⟨r, s, hp, inp, d⟩ := m
  obtain ⟨r', s', hp', inp', d'⟩ := m'
  simp only at e1 e2 e3 i i'
  subst e1 e2 e3
  rw [i, i']

/-! ## Where an address is -/

/-- The first address of each region. -/
def baseOf : Svm.RegionId → Nat
  | .rodata | .unmapped => 0
  | .stack => 0x200000000
  | .heap => 0x300000000
  | .input _ => 0x400000000

theorem low_part (a : UInt64) : (a >>> 32).toNat = a.toNat / 2 ^ 32 ∧ (a &&& 0xffffffff).toNat = a.toNat % 2 ^ 32 := by
  constructor
  · rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  · rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem inputIdx_one (o : One m) (x : Nat) : m.inputIdx x = 0 := by
  unfold Svm.Memory.inputIdx
  rw [o.region]
  simp only [List.findIdx?_toArray, List.findIdx?_cons, List.findIdx?_nil, Nat.zero_add]
  split <;> rfl

theorem of_ite {α : Type} {p : Prop} [Decidable p] {x y : α} (h : (if p then some x else none) = some y) : p ∧ x = y := by
  split at h
  · cases h; exact ⟨‹_›, rfl⟩
  · cases h

/-- **An access that goes through is inside one region**: not one that nothing is mapped to, unless it is empty. -/
theorem translate_there (o : One m) (l : Lower c) {a : UInt64} {n : Nat} {w : Bool} {q : Svm.Loc} (h : m.translate c a n w = some q) (pos : 0 < n) :
    q.region ≠ .unmapped ∧ a.toNat = baseOf q.region + q.off ∧ q.off + n ≤ (m.bytes q.region).size ∧ (w = true → q.region ≠ .rodata) ∧ ∀ i, q.region = .input i → i = 0 := by
  obtain ⟨hi, lo⟩ := low_part a
  have al := a.toNat_lt
  have key : a.toNat = a.toNat / 2 ^ 32 * 2 ^ 32 + a.toNat % 2 ^ 32 := by omega
  rw [← hi, ← lo] at key
  clear hi lo al
  unfold Svm.Memory.translate at h
  rw [l.ro, l.gaps] at h
  generalize (a >>> 32).toNat = r at h key
  generalize (a &&& 0xffffffff).toNat = x at h key
  have cases_ : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ 5 ≤ r := by omega
  rcases cases_ with e | e | e | e | e | big
  · rw [e] at h
    obtain ⟨c, rfl⟩ := of_ite (p := n ≤ (if w = true then 0 else m.rodata.size) - min x (if w = true then 0 else m.rodata.size)) (x := (⟨.rodata, x⟩ : Svm.Loc)) h
    cases w with
    | true => rw [ite_eq_left rfl] at c; omega
    | false => rw [ite_eq_right Bool.false_ne_true] at c; exact ⟨nofun, by simp only [baseOf]; omega, by show x + n ≤ m.rodata.size; omega, nofun, nofun⟩
  · rw [e] at h
    obtain ⟨c, -⟩ := of_ite (p := n ≤ 0 - min x 0) (x := (⟨.unmapped, x⟩ : Svm.Loc)) h
    omega
  · rw [e] at h
    obtain ⟨c, rfl⟩ := of_ite (p := n ≤ m.stack.size - min x m.stack.size) (x := (⟨.stack, x⟩ : Svm.Loc)) h
    exact ⟨nofun, by simp only [baseOf]; omega, by show x + n ≤ m.stack.size; omega, nofun, nofun⟩
  · rw [e] at h
    obtain ⟨c, rfl⟩ := of_ite (p := n ≤ m.heap.size - min x m.heap.size) (x := (⟨.heap, x⟩ : Svm.Loc)) h
    exact ⟨nofun, by simp only [baseOf]; omega, by show x + n ≤ m.heap.size; omega, nofun, nofun⟩
  · have g : m.input[0]? = some { vaddrOffset := 0, data := inputOf_ m, addressSpaceReserved := (inputOf_ m).size, writable := true } := by rw [o.region]; rfl
    simp only [e, inputIdx_one o, g, Nat.sub_zero, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false] at h
    by_cases c : n > (inputOf_ m).size - x
    · rw [ite_eq_left c] at h; cases h
    · rw [ite_eq_right c] at h; cases h
      exact ⟨nofun, by simp only [baseOf]; omega, by show x + n ≤ (inputOf_ m).size; omega, nofun, fun i e => by cases e; rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 5 := ⟨r - 5, by omega⟩
    obtain ⟨c, -⟩ := of_ite (p := n ≤ 0 - min x 0) (x := (⟨.unmapped, x⟩ : Svm.Loc)) h
    omega

/-- What is at an address of a region. -/
theorem byte_there (o : One m) {q : Svm.Loc} {n : Nat} (r : q.region ≠ .unmapped) (z : ∀ i, q.region = .input i → i = 0) (f : q.off + n ≤ (m.bytes q.region).size) {i : Nat} (hi : i < n) :
    (memOf (guest m)).byte (.ofNat (baseOf q.region + q.off + i)) = (m.bytes q.region).get! (q.off + i) ∧ (memOf (guest m)).rd (.ofNat (baseOf q.region + q.off + i)) ∧
      (q.region ≠ .rodata → (memOf (guest m)).wr (.ofNat (baseOf q.region + q.off + i))) := by
  have F := guest_flat o
  have s1 : m.rodata.size + 8 ≤ 2 ^ 32 := o.roSize
  have s2 : m.stack.size = 262144 := o.stackSize
  have s3 : m.heap.size + 8 ≤ 2 ^ 32 := o.heapSize
  have s4 : (inputOf_ m).size + 8 ≤ 2 ^ 32 := o.inputSize
  obtain ⟨g, x⟩ := q
  have ins : ∀ a, inStack (guest m) a = (0x200000000 ≤ a ∧ a < 0x200000000 + m.stack.size) := fun _ => rfl
  have ini : ∀ a, inInput (guest m) a = (0x400000000 ≤ a ∧ a < 0x400000000 + (inputOf_ m).size) := fun _ => rfl
  have inh : ∀ a, inHeap (guest m) a = (0x300000000 ≤ a ∧ a < 0x300000000 + m.heap.size) := fun _ => rfl
  have inr : ∀ a, inRo (guest m) a = (a < m.rodata.size) := fun _ => rfl
  cases g with
  | unmapped => exact absurd rfl r
  | rodata =>
    have f : x + n ≤ m.rodata.size := f
    have e : (UInt64.ofNat (0 + x + i)).toNat = x + i := by rw [UInt64.toNat_ofNat']; omega
    simp only [memOf, baseOf, e, ins, ini, inh, inr]
    refine ⟨?_, by omega, fun h => absurd rfl h⟩
    ifs; rfl
  | stack =>
    have f : x + n ≤ m.stack.size := f
    have e : (UInt64.ofNat (0x200000000 + x + i)).toNat = 0x200000000 + x + i := by rw [UInt64.toNat_ofNat']; omega
    simp only [memOf, baseOf, e, ins, ini, inh, inr]
    refine ⟨?_, by omega, fun _ => by omega⟩
    ifs; show m.stack.get! _ = _; rw [show 0x200000000 + x + i - 0x200000000 = x + i by omega]; rfl
  | heap =>
    have f : x + n ≤ m.heap.size := f
    have e : (UInt64.ofNat (0x300000000 + x + i)).toNat = 0x300000000 + x + i := by rw [UInt64.toNat_ofNat']; omega
    simp only [memOf, baseOf, e, ins, ini, inh, inr]
    refine ⟨?_, by omega, fun _ => by omega⟩
    ifs; show m.heap.get! _ = _; rw [show 0x300000000 + x + i - 0x300000000 = x + i by omega]; rfl
  | input k =>
    obtain rfl := z k rfl
    have f : x + n ≤ (inputOf_ m).size := f
    have e : (UInt64.ofNat (0x400000000 + x + i)).toNat = 0x400000000 + x + i := by rw [UInt64.toNat_ofNat']; omega
    simp only [memOf, baseOf, e, ins, ini, inh, inr]
    refine ⟨?_, by omega, fun _ => by omega⟩
    ifs; show (inputOf_ m).get! _ = _; rw [show 0x400000000 + x + i - 0x400000000 = x + i by omega]; rfl

/-- **What may be read**, and what is there. -/
theorem translate_reads (o : One m) (l : Lower c) {a : UInt64} {n : Nat} {w : Bool} {q : Svm.Loc} (h : m.translate c a n w = some q) (pos : 0 < n) :
    Readable (guest m) a n ∧ Vault.bytesAt (guest m) a n = ((m.bytes q.region).extract q.off (q.off + n)).data.toList := by
  obtain ⟨r, e, f, -, z⟩ := translate_there o l h pos
  have at_ : ∀ i, a + UInt64.ofNat i = .ofNat (baseOf q.region + q.off + i) := fun i => by rw [← e]; apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add]
  refine ⟨fun i hi => by rw [at_]; exact (byte_there o r z f hi).2.1, List.ext_getElem ?_ fun i h1 h2 => ?_⟩
  · simp only [Vault.bytesAt, List.length_map, List.length_range, Array.length_toList]
    show n = (ByteArray.extract _ _ _).size
    rw [ByteArray.size_extract]; omega
  · have hi : i < n := by simpa [Vault.bytesAt] using h1
    have hs : q.off + i < (m.bytes q.region).size := by omega
    simp only [Vault.bytesAt, List.getElem_map, List.getElem_range, at_, (byte_there o r z f hi).1, ByteArray.get!, Array.getElem_toList, ByteArray.data_extract, Array.getElem_extract]
    exact getElem!_pos (m.bytes q.region).data (q.off + i) hs
end

/-! ## The two machines -/

/-- **The machines are in the same state**, but that trjitt's may have more units left: what a function of the runtime costs is not said there. -/
structure SameVm (j : Sbpf.VmState) (s : Svm.VmState) : Prop where
  regs : j.regs.size = 11
  reg : ∀ r : Svm.Reg, r.val < 11 → j.regs[r.val]! = s.getReg r
  pc : j.pc = s.pc
  frames : Refine.FramesRel j.frames.toList.reverse s.frames
  mem : j.mem = guest s.mem
  cu : (s.cu : Int) ≤ j.cu.toInt

#assert_std_axioms guest_inj translate_there byte_there translate_reads
end SolanaLift.Ran
