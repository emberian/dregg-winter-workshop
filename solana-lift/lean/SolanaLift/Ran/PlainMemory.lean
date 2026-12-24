-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Plain
import SolanaLift.Cpi.Kept
import SolanaLift.Layout.Keys

/-!
# What a function of the runtime reads and writes, on both sides

The specification's functions translate an address to a place in a region, read a slice of its buffer, or lay bytes over it. The vault's proofs load and store at addresses. `slice_at` and `ld_at` say that what was read
is `bytesAt` of the memory that the proofs have, and `write_at` that what was laid is their `write`. After them are the encodings that both sides have of words, digests and seeds.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm Refine Cpi PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault hiding bytesAt
open Svm (SysState)
open Cpi.Kept (ok_bind)

set_option autoImplicit false

/-- One more step of a function that succeeded. -/
macro "step" h:ident "with" x:ident s:ident e:ident : tactic => `(tactic| (have hh := ok_bind $h; clear $h; obtain ⟨$x, $s, $e, $h⟩ := hh))

/-- A test that the function made and passed. -/
theorem passed {α β : Type} {p : Prop} [Decidable p] {e : Svm.SyscallErr} {f : α → Svm.SysM β} {y : Svm.SysM β} {σ σ' : SysState} {b : β}
    (h : exec (if p then (Svm.Sys.fail e : Svm.SysM α) >>= f else y) σ = (.ok b, σ')) : ¬ p ∧ exec y σ = (.ok b, σ') := by
  split at h
  · obtain ⟨_, _, e, _⟩ := ok_bind h; cases e
  · exact ⟨‹_›, h⟩

macro "past" h:ident "with" x:ident : tactic => `(tactic| (have hh := passed $h; clear $h; obtain ⟨$x, $h⟩ := hh))

/-! ## Bytes laid over a buffer -/

section
variable {m : Svm.Memory} {c : Svm.MemCfg}

/-- A region that is written: not the program's image, and of the inputs the first. -/
structure Open_ (r : Svm.RegionId) : Prop where
  there : r ≠ .unmapped
  own : r ≠ .rodata
  first : ∀ i, r = .input i → i = 0

theorem input_put (o : One m) (d : ByteArray) : (m.setBytes (.input 0) d).input = #[{ vaddrOffset := 0, data := d, addressSpaceReserved := (inputOf_ m).size, writable := true }] := by
  show (m.input.modify 0 fun x => { x with data := d }) = _
  rw [o.region]; simp [Array.modify, Array.modifyM, Id.run]; rfl

theorem bytes_put (o : One m) {r : Svm.RegionId} (w : Open_ r) (d : ByteArray) : (m.setBytes r d).bytes r = d := by
  cases r with
  | unmapped => exact absurd rfl w.there
  | rodata => exact absurd rfl w.own
  | stack | heap => rfl
  | input i =>
    obtain rfl := w.first i rfl
    show ((m.setBytes (.input 0) d).input[0]?.map _).getD _ = d
    rw [input_put o]; rfl

theorem put_put (o : One m) {r : Svm.RegionId} (w : Open_ r) (d d' : ByteArray) : (m.setBytes r d).setBytes r d' = m.setBytes r d' := by
  cases r with
  | unmapped | rodata | stack | heap => rfl
  | input i =>
    obtain rfl := w.first i rfl
    show ({ (m.setBytes (.input 0) d) with input := (m.setBytes (.input 0) d).input.modify 0 _ } : Svm.Memory) = { m with input := (m.setBytes (.input 0) d').input }
    rw [input_put o, input_put o]
    simp [Array.modify, Array.modifyM, Id.run, Svm.Memory.setBytes]; rfl

theorem put_same (o : One m) {r : Svm.RegionId} (w : Open_ r) : m.setBytes r (m.bytes r) = m := by
  cases r with
  | unmapped | rodata | stack | heap => rfl
  | input i =>
    obtain rfl := w.first i rfl
    have e : m.bytes (.input 0) = inputOf_ m := rfl
    show ({ m with input := (m.setBytes (.input 0) (m.bytes (.input 0))).input } : Svm.Memory) = m
    rw [input_put o, e, ← o.region]

theorem One.put (o : One m) {r : Svm.RegionId} (w : Open_ r) {d : ByteArray} (h : d.size = (m.bytes r).size) : One (m.setBytes r d) := by
  cases r with
  | unmapped => exact absurd rfl w.there
  | rodata => exact absurd rfl w.own
  | stack => exact ⟨o.input, o.roSize, h.trans o.stackSize, o.heapSize, o.inputSize⟩
  | heap => exact ⟨o.input, o.roSize, o.stackSize, by show d.size + 8 ≤ _; rw [h]; exact o.heapSize, o.inputSize⟩
  | input i =>
    obtain rfl := w.first i rfl
    have h : d.size = (inputOf_ m).size := h
    have e : inputOf_ (m.setBytes (.input 0) d) = d := bytes_put o w d
    exact ⟨⟨d, by rw [input_put o, h]⟩, o.roSize, o.stackSize, o.heapSize, by rw [e, h]; exact o.inputSize⟩

/-- A byte stored is a byte of the buffer. -/
theorem store_at (o : One m) {r : Svm.RegionId} (w : Open_ r) {x : Nat} (hx : x < (m.bytes r).size) (v : UInt64) :
    (guest m).store .b1 (.ofNat (baseOf r + x)) v = some (guest (m.setBytes r (Sbpf.writeBytesLE (m.bytes r) x .b1 v))) := by
  have s2 : m.stack.size = 262144 := o.stackSize
  have s3 : m.heap.size + 8 ≤ 2 ^ 32 := o.heapSize
  have s4 : (inputOf_ m).size + 8 ≤ 2 ^ 32 := o.inputSize
  have one : (Sbpf.MemWidth.b1.bytes).toNat = 1 := rfl
  unfold Sbpf.GuestMem.store
  cases r with
  | unmapped => exact absurd rfl w.there
  | rodata => exact absurd rfl w.own
  | stack =>
    have hx : x < m.stack.size := hx
    have e : (UInt64.ofNat (0x200000000 + x)).toNat = 0x200000000 + x := by rw [UInt64.toNat_ofNat']; omega
    simp only [offsetOf_eq, guest, baseOf, e, one, UInt64.reduceToNat]
    rw [ite_eq_left (by omega)]
    simp only [ite_true, show 0x200000000 + x - 0x200000000 = x by omega]
    rfl
  | heap =>
    have hx : x < m.heap.size := hx
    have e : (UInt64.ofNat (0x300000000 + x)).toNat = 0x300000000 + x := by rw [UInt64.toNat_ofNat']; omega
    simp only [offsetOf_eq, guest, baseOf, e, one, UInt64.reduceToNat]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [ite_true, show 0x300000000 + x - 0x300000000 = x by omega]
    rfl
  | input i =>
    obtain rfl := w.first i rfl
    have hx : x < (inputOf_ m).size := hx
    have e : (UInt64.ofNat (0x400000000 + x)).toNat = 0x400000000 + x := by rw [UInt64.toNat_ofNat']; omega
    have k : inputOf_ (m.setBytes (.input 0) (Sbpf.writeBytesLE (m.bytes (.input 0)) x .b1 v)) = Sbpf.writeBytesLE (inputOf_ m) x .b1 v := bytes_put o w _
    simp only [offsetOf_eq, guest, baseOf, e, one, UInt64.reduceToNat]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [ite_true, show 0x400000000 + x - 0x400000000 = x by omega, k]
    rfl

/-- The bytes `l` laid one by one over a buffer, from `x` on. -/
def lay : ByteArray → Nat → List UInt8 → ByteArray
  | d, _, [] => d
  | d, x, b :: l => lay (Sbpf.writeBytesLE d x .b1 b.toUInt64) (x + 1) l

theorem lay_size : ∀ (l : List UInt8) (d : ByteArray) (x : Nat), (lay d x l).size = d.size
  | [], _, _ => rfl
  | _ :: l, _, _ => by rw [lay, lay_size l, Sbpf.writeBytesLE_size]

theorem lay_get : ∀ (l : List UInt8) (d : ByteArray) (x i : Nat), x + l.length ≤ d.size → (lay d x l).get! i = if x ≤ i ∧ i < x + l.length then (ba l).get! (i - x) else d.get! i
  | [], d, x, i, _ => by rw [ite_eq_right (by simp only [List.length_nil]; omega)]; rfl
  | b :: l, d, x, i, h => by
    rw [List.length_cons] at h ⊢
    have eb : (b.toUInt64 &&& 0xFF).toUInt8 = b := by
      have := b.toNat_lt
      apply UInt8.toNat_inj.mp
      rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt8.toNat_toUInt64, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [lay, lay_get l _ _ _ (by rw [Sbpf.writeBytesLE_size]; omega)]
    by_cases c : x + 1 ≤ i ∧ i < x + 1 + l.length
    · rw [ite_eq_left c, ite_eq_left (by omega), show i - x = (i - (x + 1)) + 1 by omega]
      simp [ba, ByteArray.get!]
    · rw [ite_eq_right c]
      simp only [Sbpf.writeBytesLE, Asm.get!_set!, eb]
      by_cases e : x = i
      · subst e
        rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_left (by omega), Nat.sub_self]; rfl
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem ba_list (b : ByteArray) : ba b.data.toList = b := by simp [ba]

theorem lay_copy {b d : ByteArray} {x : Nat} (h : x + b.size ≤ d.size) : lay d x b.data.toList = b.copySlice 0 d x b.size := by
  have n : b.data.toList.length = b.size := Array.length_toList
  rw [copy_blit h]
  refine Refine.ba_ext (by rw [lay_size, SvmSyscalls.blitBytesSlice_size]) fun i hi => ?_
  rw [lay_size] at hi
  rw [lay_get _ _ _ _ (by omega), Decompile.Contract.blit_get! _ _ _ _ _ (by omega) h, n, Nat.zero_add, ba_list]

theorem fill_at {r : Svm.RegionId} (w : Open_ r) : ∀ (l : List UInt8) {x : Nat} {m : Svm.Memory}, One m → x + l.length ≤ (m.bytes r).size → Vault.fill l (baseOf r + x) (guest m) = some (guest (m.setBytes r (lay (m.bytes r) x l)))
  | [], x, m, o, _ => by rw [lay, put_same o w]; rfl
  | b :: l, x, m, o, h => by
    rw [List.length_cons] at h
    have sz : (Sbpf.writeBytesLE (m.bytes r) x .b1 b.toUInt64).size = (m.bytes r).size := Sbpf.writeBytesLE_size ..
    have o' := o.put w sz
    have ih := fill_at w l (x := x + 1) o' (by rw [bytes_put o w, sz]; omega)
    rw [bytes_put o w, put_put o w] at ih
    simp only [Vault.fill, store_at o w (show x < _ by omega), Option.bind_some, lay]
    exact ih

/-- **What the specification lays over a buffer is what the vault's proofs write.** -/
theorem write_at (o : One m) (l : Lower c) {a : UInt64} {b : ByteArray} {n : Nat} {q : Svm.Loc} (h : m.translate c a n true = some q) (e : b.size = n) (pos : 0 < n) :
    write b.data.toList a (guest m) = some (guest (m.setBytes q.region (b.copySlice 0 (m.bytes q.region) q.off b.size))) ∧ One (m.setBytes q.region (b.copySlice 0 (m.bytes q.region) q.off b.size)) ∧
      ∀ v k w, (m.setBytes q.region (b.copySlice 0 (m.bytes q.region) q.off b.size)).translate c v k w = m.translate c v k w := by
  subst e
  obtain ⟨r, e, f, ow, z⟩ := translate_there o l h pos
  have w : Open_ q.region := ⟨r, ow rfl, z⟩
  have len : b.data.toList.length = b.size := Array.length_toList
  have low : (m.bytes q.region).size ≤ 2 ^ 32 := by
    have := o.roSize; have := o.stackSize; have := o.heapSize; have := o.inputSize
    have sm : Svm.stackMax = 262144 := rfl
    cases hr : q.region with
    | unmapped => exact absurd hr r
    | rodata => simp only [Svm.Memory.bytes]; omega
    | stack => simp only [Svm.Memory.bytes]; omega
    | heap => simp only [Svm.Memory.bytes]; omega
    | input i => rw [z i hr]; show (inputOf_ m).size ≤ _; omega
  have bl : baseOf q.region ≤ 0x400000000 := by cases q.region <;> simp only [baseOf] <;> omega
  have sz : (b.copySlice 0 (m.bytes q.region) q.off b.size).size = (m.bytes q.region).size := by rw [← lay_copy f, lay_size]
  refine ⟨?_, o.put w sz, translate_setBytes c m _ _ sz⟩
  unfold write
  rw [ite_eq_left (.inr (by omega)), e, fill_at w _ o (by omega), lay_copy f]
end

/-! ## Slices read -/

section
variable {σ σ' : SysState}

theorem ld_found {va al n : Nat} {q : Svm.Loc} (h : exec (Svm.Sys.ld va al n) σ = (.ok q, σ')) : σ' = σ ∧ σ.vm.mem.translate σ.memCfg (.ofNat va) n false = some q ∧ n ≤ Svm.Sys.longMax := by
  unfold Svm.Sys.ld at h
  past h with big
  step h with s₀ s₁ e1
  cases e1
  exact ⟨(Kept.finish_ok h).1, (Kept.finish_ok h).2, by omega⟩

/-- **What was translated for reading may be read, and is what is there.** -/
theorem ld_at (o : One σ.vm.mem) (l : Lower σ.memCfg) {a : UInt64} {al n : Nat} {q : Svm.Loc} (pos : 0 < n) (h : exec (Svm.Sys.ld a.toNat al n) σ = (.ok q, σ')) :
    σ' = σ ∧ Readable (guest σ.vm.mem) a n ∧ ∀ τ : SysState, τ.vm.mem = σ.vm.mem → exec (Svm.Sys.readBytes q n) τ = (.ok (ba (Vault.bytesAt (guest σ.vm.mem) a n)), τ) := by
  obtain ⟨e, t, -⟩ := ld_found h
  rw [UInt64.ofNat_toNat] at t
  obtain ⟨r, b⟩ := translate_reads o l t pos
  refine ⟨e, r, fun τ hτ => ?_⟩
  rw [b, ba_list, ← hτ]; rfl

theorem slice_at (o : One σ.vm.mem) (l : Lower σ.memCfg) {a : UInt64} {al n : Nat} {q : Option Svm.Loc} (h : exec (Svm.Sys.sliceLd a.toNat al n) σ = (.ok q, σ')) :
    σ' = σ ∧ Readable (guest σ.vm.mem) a n ∧ n ≤ Svm.Sys.longMax ∧ ∀ τ : SysState, τ.vm.mem = σ.vm.mem → exec (Svm.Sys.readSlice q n) τ = (.ok (ba (Vault.bytesAt (guest σ.vm.mem) a n)), τ) := by
  unfold Svm.Sys.sliceLd at h
  past h with big
  split at h
  · rename_i z
    cases h; subst z
    exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), by omega, fun _ _ => rfl⟩
  · step h with k s₁ e1
    cases h
    obtain ⟨e, r, b⟩ := ld_at o l (by omega) e1
    exact ⟨e, r, by omega, b⟩

/-! ## Places to write -/

theorem mutSlice_at (l : Lower σ.memCfg) {a : UInt64} {n : Nat} (hz : n ≠ 0) {ls : List (Option Svm.Loc)}
    (h : exec (Svm.Sys.translateMut [{ vaddr := a.toNat, align := 1, sz := n, isSlice := true }]) σ = (.ok ls, σ')) : σ' = σ ∧ ∃ k, ls = [some k] ∧ σ.vm.mem.translate σ.memCfg a n true = some k := by
  have e : Svm.Sys.translateMut [{ vaddr := a.toNat, align := 1, sz := n, isSlice := true }] = (do
      Svm.Sys.touchSt a.toNat n
      let l ← Svm.Sys.sliceSt a.toNat 1 n
      Pure.pure [l]) := by
    unfold Svm.Sys.translateMut
    simp [hz]
  rw [e] at h
  step h with u s₁ e1
  obtain rfl := Kept.touchSt_ok l.vas e1
  step h with q s₂ e2
  cases h
  unfold Svm.Sys.sliceSt at e2
  past e2 with big
  rw [ite_eq_right hz] at e2
  step e2 with k s₃ e3
  cases e2
  obtain ⟨rfl, ht⟩ := Kept.st_ok l.vas e3
  rw [UInt64.ofNat_toNat] at ht
  exact ⟨rfl, k, rfl, ht⟩

theorem mutOne_at (l : Lower σ.memCfg) {a : UInt64} {n al : Nat} {ls : List (Option Svm.Loc)}
    (h : exec (Svm.Sys.translateMut [{ vaddr := a.toNat, align := al, sz := n, isSlice := false }]) σ = (.ok ls, σ')) : σ' = σ ∧ ∃ k, ls = [some k] ∧ σ.vm.mem.translate σ.memCfg a n true = some k := by
  have e : Svm.Sys.translateMut [{ vaddr := a.toNat, align := al, sz := n, isSlice := false }] = (do
      Svm.Sys.touchSt a.toNat n
      let l ← Svm.Sys.st a.toNat al n
      Pure.pure [some l]) := by
    unfold Svm.Sys.translateMut
    simp
  rw [e] at h
  step h with u s₁ e1
  obtain rfl := Kept.touchSt_ok l.vas e1
  step h with k s₂ e2
  cases h
  obtain ⟨rfl, ht⟩ := Kept.st_ok l.vas e2
  rw [UInt64.ofNat_toNat] at ht
  exact ⟨rfl, k, rfl, ht⟩

/-- The two places of a search: the bump's, and the address's. -/
theorem mutTwo_at (l : Lower σ.memCfg) {a b : UInt64} {ls : List (Option Svm.Loc)}
    (h : exec (Svm.Sys.translateMut [{ vaddr := b.toNat, align := 1, sz := 1, isSlice := false }, { vaddr := a.toNat, align := 1, sz := 32, isSlice := true }]) σ = (.ok ls, σ')) :
    σ' = σ ∧ ∃ j k, ls = [some j, some k] ∧ σ.vm.mem.translate σ.memCfg b 1 true = some j ∧ σ.vm.mem.translate σ.memCfg a 32 true = some k := by
  unfold Svm.Sys.translateMut at h
  simp at h
  step h with u s₁ e1
  obtain rfl := Kept.touchSt_ok l.vas e1
  step h with u s₁ e1
  obtain rfl := Kept.touchSt_ok l.vas e1
  step h with j s₂ e2
  obtain ⟨rfl, hj⟩ := Kept.st_ok l.vas e2
  step h with q s₂ e2
  unfold Svm.Sys.sliceSt at e2
  past e2 with big
  rw [ite_eq_right (by decide)] at e2
  step e2 with k s₃ e3
  cases e2
  obtain ⟨rfl, hk⟩ := Kept.st_ok l.vas e3
  dsimp only at h
  rw [UInt64.ofNat_toNat] at hj hk
  split at h
  · cases h
  · cases h
    exact ⟨rfl, j, k, rfl, hj, hk⟩
end

/-! ## Words, digests and seeds -/

theorem word_read (b : ByteArray) (i : Nat) (f : UInt64 → UInt8) (a : UInt64) (h : ∀ k, k < 8 → f (a + .ofNat k) = b.get! (i + k)) : Svm.loadLE64 b i 8 = wordOf f a .b8 := by
  have := Option.some.inj (region_word b i f a .b8 h)
  rw [← this]
  unfold Svm.loadLE64
  rw [loadLE8, UInt64.ofNat_toNat]

theorem leB_read (b : ByteArray) (i : Nat) (small : i < 2 ^ 32) : leB 8 (Svm.loadLE64 b i 8) = (List.range 8).map fun k => b.get! (i + k) := by
  rw [word_read b i (fun x => b.get! x.toNat) (.ofNat i) fun k hk => by rw [ofNat_add, lit_toNat (by omega)]]
  refine List.map_congr_left fun k hk => ?_
  have hk := List.mem_range.1 hk
  rw [word_byte _ _ hk, ofNat_add, lit_toNat (by omega)]

theorem bytes_list (b : ByteArray) : (List.range b.size).map (fun k => b.get! k) = b.data.toList := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, ByteArray.get!, Array.getElem_toList]
  exact getElem!_pos b.data i (by simpa using h2)

/-- **The four words of 32 bytes are the bytes.** -/
theorem digest_words {b : ByteArray} (h : b.size = 32) : digestB (wordAt b) = b.data.toList := by
  rw [← bytes_list, h]
  simp only [digestB, wordAt]
  rw [leB_read _ _ (by decide), leB_read _ _ (by decide), leB_read _ _ (by decide), leB_read _ _ (by decide)]
  rfl

theorem dg4_words (w : Nat → UInt64) : dgB (dg4 w) = digestB w := by simp only [digestB, dgB, dg4, List.append_assoc]

theorem le_byte (v k : Nat) (hk : k < 8) : (UInt64.ofNat v >>> .ofNat (8 * k)).toUInt8 = UInt8.ofNat (v / 256 ^ k % 256) := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 8 * k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 8 * k < 64 by omega),
    Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem le_eight (v : Nat) : Svm.Bytes.le 8 v = ba (leB 8 (.ofNat v)) := by
  have e : leB 8 (.ofNat v) = (List.range 8).map fun k => UInt8.ofNat (v / 256 ^ k % 256) := List.map_congr_left fun k hk => le_byte v k (List.mem_range.1 hk)
  rw [e]
  have h : Svm.Bytes.le 8 v = ⟨#[.ofNat (v % 256), .ofNat (v / 256 % 256), .ofNat (v / 256 / 256 % 256), .ofNat (v / 256 / 256 / 256 % 256), .ofNat (v / 256 / 256 / 256 / 256 % 256),
    .ofNat (v / 256 / 256 / 256 / 256 / 256 % 256), .ofNat (v / 256 / 256 / 256 / 256 / 256 / 256 % 256), .ofNat (v / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256)]⟩ := rfl
  rw [h]
  simp [ba, List.range_succ, Nat.div_div_eq_div_mul]

theorem le_four (v : Nat) : Svm.Bytes.le 4 v = ba (leB 4 (.ofNat v)) := by
  have e : leB 4 (.ofNat v) = (List.range 4).map fun k => UInt8.ofNat (v / 256 ^ k % 256) := List.map_congr_left fun k hk => le_byte v k (by have := List.mem_range.1 hk; omega)
  rw [e]
  have h : Svm.Bytes.le 4 v = ⟨#[.ofNat (v % 256), .ofNat (v / 256 % 256), .ofNat (v / 256 / 256 % 256), .ofNat (v / 256 / 256 / 256 % 256)]⟩ := rfl
  rw [h]
  simp [ba, List.range_succ, Nat.div_div_eq_div_mul]

theorem ba_append (x y : List UInt8) : ba x ++ ba y = ba (x ++ y) := by
  apply ByteArray.ext; simp [ba]

theorem clock_bytes (clock : Svm.ClockSysvar) : clock.encode = ba (leB 8 (.ofNat clock.slot) ++ stampOf clock) := by
  rw [Svm.ClockSysvar.encode_eq]
  simp only [le_eight, ba_append, stampOf, List.append_assoc, UInt64.ofNat_toNat]

theorem rent_bytes (rent : Svm.RentSysvar) : rent.encode ++ Svm.Bytes.zeros 7 = ba (leB 8 (.ofNat rent.lamportsPerByteYear) ++ (leB 8 (.ofNat rent.exemptionThresholdBits) ++ leB 8 rent.burnPercent.toUInt64)) := by
  have e : ByteArray.mk #[rent.burnPercent] ++ Svm.Bytes.zeros 7 = ba (leB 8 rent.burnPercent.toUInt64) := by
    have b := rent.burnPercent.toNat_lt
    have h : leB 8 rent.burnPercent.toUInt64 = [rent.burnPercent, 0, 0, 0, 0, 0, 0, 0] := by
      have k : ∀ k, 1 ≤ k → k < 8 → (rent.burnPercent.toUInt64 >>> .ofNat (8 * k)).toUInt8 = 0 := fun k h1 h2 => by
        apply UInt8.toNat_inj.mp
        rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt8.toNat_toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 8 * k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 8 * k < 64 by omega),
          Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
      have z : (rent.burnPercent.toUInt64 >>> .ofNat (8 * 0)).toUInt8 = rent.burnPercent := by
        apply UInt8.toNat_inj.mp
        rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt8.toNat_toUInt64]
        show rent.burnPercent.toNat >>> 0 % 256 = _
        simp only [Nat.shiftRight_zero]; omega
      show [(rent.burnPercent.toUInt64 >>> .ofNat (8 * 0)).toUInt8, (rent.burnPercent.toUInt64 >>> .ofNat (8 * 1)).toUInt8, (rent.burnPercent.toUInt64 >>> .ofNat (8 * 2)).toUInt8, (rent.burnPercent.toUInt64 >>> .ofNat (8 * 3)).toUInt8,
        (rent.burnPercent.toUInt64 >>> .ofNat (8 * 4)).toUInt8, (rent.burnPercent.toUInt64 >>> .ofNat (8 * 5)).toUInt8, (rent.burnPercent.toUInt64 >>> .ofNat (8 * 6)).toUInt8, (rent.burnPercent.toUInt64 >>> .ofNat (8 * 7)).toUInt8] = _
      rw [z, k 1 (by decide) (by decide), k 2 (by decide) (by decide), k 3 (by decide) (by decide), k 4 (by decide) (by decide), k 5 (by decide) (by decide), k 6 (by decide) (by decide), k 7 (by decide) (by decide)]
    rw [h]; rfl
  rw [Svm.RentSysvar.encode_eq, show ∀ (x : ByteArray) (y : UInt8), x.push y = x ++ ⟨#[y]⟩ from fun x y => by apply ByteArray.ext; simp, ByteArray.append_assoc, e]
  simp only [le_eight, ba_append, List.append_assoc]

/-- One seed more is what the specification calls a bump. -/
theorem derive_bump (I : Dg) (seeds : List (List UInt8)) (b : UInt8) :
    derive I (seeds ++ [[b]]) = (Svm.derivePda (ba (dgB I)) (seeds.map ba).toArray (some b)).map fun x => dg4 (wordAt x) := by
  have f : ((seeds ++ [[b]]).map ba).toArray.foldl (· ++ ·) ByteArray.empty = (seeds.map ba).toArray.foldl (· ++ ·) ByteArray.empty ++ ba [b] := by
    rw [← Array.foldl_toList, ← Array.foldl_toList]; simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have n : ((seeds ++ [[b]]).map ba).toArray.size = (seeds.map ba).toArray.size + 1 := by simp
  unfold derive Svm.derivePda
  rw [f, n]
  simp only [ByteArray.append_empty, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero]
  rfl

#assert_std_axioms write_at ld_at slice_at mutTwo_at digest_words clock_bytes rent_bytes derive_bump
end SolanaLift.Ran
