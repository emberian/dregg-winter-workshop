-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.Footprint

/-!
# Two memories that agree on a footprint

`Shape`: the same layout. `Agree K mt₀ m₀ mt m`: `mt` and `m` have one layout and the same bytes on the
footprint `K`; off it, a byte they differ in is one neither run has written since `mt₀` and `m₀`. Every
memory operation of the runtime keeps it: `setBytes`, `write`, `store`, `growForWrite`.
-/

namespace SolanaLift.Cpi
open Svm Svm.Sys

set_option autoImplicit false

/-! ## Memories of one layout -/

/-- Everything about an input region but its bytes. -/
def meta_ (r : InputRegion) : Nat × Nat × Nat × Bool × Nat :=
  (r.vaddrOffset, r.data.size, r.addressSpaceReserved, r.writable, r.hostBase)

structure Shape (a b : Memory) : Prop where
  rodata : a.rodata.size = b.rodata.size
  stack : a.stack.size = b.stack.size
  heap : a.heap.size = b.heap.size
  input : a.input.map meta_ = b.input.map meta_
  resize : a.resizeDelta = b.resizeDelta

namespace Shape

theorem refl (a : Memory) : Shape a a := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem symm {a b : Memory} (h : Shape a b) : Shape b a :=
  ⟨h.rodata.symm, h.stack.symm, h.heap.symm, h.input.symm, h.resize.symm⟩
theorem trans {a b c : Memory} (h : Shape a b) (g : Shape b c) : Shape a c :=
  ⟨h.rodata.trans g.rodata, h.stack.trans g.stack, h.heap.trans g.heap, h.input.trans g.input,
    h.resize.trans g.resize⟩

variable {a b : Memory}

theorem at_ (h : Shape a b) (i : Nat) : a.input[i]?.map meta_ = b.input[i]?.map meta_ := by
  have := congrArg (·[i]?) h.input
  simpa using this

theorem size (h : Shape a b) (r : RegionId) : (a.bytes r).size = (b.bytes r).size := by
  cases r with
  | unmapped => rfl
  | rodata => exact h.rodata
  | stack => exact h.stack
  | heap => exact h.heap
  | input i =>
    have e := h.at_ i
    simp only [Memory.bytes]
    cases ha : a.input[i]? <;> cases hb : b.input[i]? <;> simp_all [meta_]

theorem inputSize (h : Shape a b) : a.input.size = b.input.size := by
  simpa using congrArg Array.size h.input

theorem inputIdx (h : Shape a b) (o : Nat) : a.inputIdx o = b.inputIdx o := by
  have e := congrArg (fun x : Array _ => x.findIdx? fun (m : Nat × Nat × Nat × Bool × Nat) =>
    decide (o < m.1 + m.2.2.1)) h.input
  simp only [Array.findIdx?_map] at e
  unfold Memory.inputIdx
  rw [h.inputSize]
  exact congrArg (fun x : Option Nat => x.getD (b.input.size - 1)) e

theorem hostAddr (h : Shape a b) (l : Loc) : a.hostAddr l = b.hostAddr l := by
  unfold Memory.hostAddr
  split
  · rename_i i _
    have e := h.at_ i
    cases ha : a.input[i]? <;> cases hb : b.input[i]? <;> simp_all [meta_]
  · rfl

theorem translate (h : Shape a b) (c : MemCfg) (va : U64) (n : Nat) (w : Bool) :
    a.translate c va n w = b.translate c va n w := by
  unfold Memory.translate
  simp only [h.rodata, h.stack, h.heap, h.inputIdx]
  split <;> try rfl
  have e := h.at_ (b.inputIdx (va &&& 0xffffffff).toNat)
  revert e
  cases a.input[b.inputIdx (va &&& 0xffffffff).toNat]? <;>
    cases b.input[b.inputIdx (va &&& 0xffffffff).toNat]? <;> simp [meta_]
  intro h1 h2 _ h4 _
  simp [h1, h2, h4]

theorem setBytes (h : Shape a b) (r : RegionId) {x y : ByteArray} (e : x.size = y.size) :
    Shape (a.setBytes r x) (b.setBytes r y) := by
  cases r with
  | unmapped => exact h
  | rodata => exact h
  | stack => exact { h with stack := e }
  | heap => exact { h with heap := e }
  | input i =>
    refine { h with input := ?_ }
    apply Array.ext_getElem?
    intro j
    have := h.at_ j
    simp only [Memory.setBytes, Array.getElem?_map, Array.getElem?_modify] at this ⊢
    split
    · cases ha : a.input[j]? <;> cases hb : b.input[j]? <;> simp_all [meta_]
    · exact this

end Shape

/-- `setBytes` replaces the bytes of the one region, where it exists. -/
theorem bytes_setBytes (m : Memory) (r r' : RegionId) (b : ByteArray) :
    (m.setBytes r b).bytes r' = if r' = r then
      (match r with
        | .unmapped | .rodata => m.bytes r
        | .input i => if i < m.input.size then b else ByteArray.empty
        | _ => b)
      else m.bytes r' := by
  by_cases e : r' = r
  · subst e
    rw [ite_eq_left rfl]
    cases r' <;> try rfl
    rename_i i
    simp only [Memory.setBytes, Memory.bytes, Array.getElem?_modify, ite_true]
    by_cases hi : i < m.input.size <;> simp [hi]
  · rw [ite_eq_right e]
    cases r <;> cases r' <;> first | rfl | (exact absurd rfl e) | skip
    rename_i i j
    have : i ≠ j := fun x => e (x ▸ rfl)
    simp [Memory.setBytes, Memory.bytes, Array.getElem?_modify, this]

/-! ## Bytes -/

theorem ba_get (b : ByteArray) (i : Nat) (h : i < b.size) : b.get! i = b[i] := by
  show b.data[i]! = b.data[i]
  exact getElem!_pos b.data i h

theorem ba_ext {a b : ByteArray} (hs : a.size = b.size) (h : ∀ i, i < a.size → a.get! i = b.get! i) :
    a = b := by
  refine ByteArray.ext_getElem hs fun i h1 h2 => ?_
  rw [← ba_get a i h1, ← ba_get b i h2, h i h1]

theorem get_extract (b : ByteArray) (i j k : Nat) (h : k < min j b.size - i) :
    (b.extract i j).get! k = b.get! (i + k) := by
  rw [ba_get _ _ (by simpa using h), ba_get _ _ (by omega)]
  exact ByteArray.getElem_extract _

theorem get_append (a b : ByteArray) (k : Nat) (h : k < a.size + b.size) :
    (a ++ b).get! k = if k < a.size then a.get! k else b.get! (k - a.size) := by
  rw [ba_get _ _ (by simpa using h)]
  split
  · rename_i h'; rw [ba_get _ _ h', ByteArray.getElem_append_left h']
  · rename_i h'; rw [ba_get _ _ (by omega), ByteArray.getElem_append_right (by omega)]

theorem copy_eq (x d : ByteArray) (o : Nat) :
    x.copySlice 0 d o x.size = d.extract 0 o ++ x ++ d.extract (o + x.size) d.size := by
  apply ByteArray.ext
  have : x.data.extract 0 x.size = x.data := by simp [← ByteArray.size_data]
  simp [ByteArray.copySlice, ByteArray.data_append, ByteArray.data_extract, this]

/-- A write inside a buffer, byte by byte. -/
theorem get_copy (x d : ByteArray) (o k : Nat) (ho : o ≤ d.size) (h : k < max d.size (o + x.size)) :
    (x.copySlice 0 d o x.size).get! k =
      if o ≤ k ∧ k < o + x.size then x.get! (k - o) else d.get! k := by
  have s1 : (d.extract 0 o).size = o := by simp; omega
  have s2 : (d.extract 0 o ++ x).size = o + x.size := by rw [ByteArray.size_append, s1]
  rw [copy_eq, get_append _ _ _ (by rw [s2]; simp; omega), s2]
  by_cases h1 : k < o
  · rw [ite_eq_left (by omega), get_append _ _ _ (by omega), s1, ite_eq_left h1, ite_eq_right (by omega),
      get_extract _ _ _ _ (by omega), Nat.zero_add]
  · by_cases h2 : k < o + x.size
    · rw [ite_eq_left h2, get_append _ _ _ (by omega), s1, ite_eq_right h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h2, ite_eq_right (by omega), get_extract _ _ _ _ (by omega)]
      congr 1; omega

theorem size_copy (x d : ByteArray) (o : Nat) (ho : o ≤ d.size) :
    (x.copySlice 0 d o x.size).size = max d.size (o + x.size) := by
  rw [copy_eq]; simp; omega

/-! ## Agreement -/

/-- The buffers `xt` and `x` of region `r`, grown out of `yt` and `y`: the same size, the same bytes
on `K`, and a byte they differ in is still `yt`'s and `y`'s. -/
structure Near (K : Footprint) (r : RegionId) (yt y xt x : ByteArray) : Prop where
  size : xt.size = x.size
  byte : ∀ i, i < x.size → xt.get! i = x.get! i ∨
    (¬ K.Has r i ∧ i < y.size ∧ x.get! i = y.get! i ∧ xt.get! i = yt.get! i)

/-- `mt`, `m` have come from `mt₀`, `m₀` by the same operations. Without `grow`, `m` has `m₀`'s layout,
and its bytes off `K`. -/
structure Agree (K : Footprint) (mt₀ m₀ mt m : Memory) : Prop where
  shape : Shape mt m
  near : ∀ r, Near K r (mt₀.bytes r) (m₀.bytes r) (mt.bytes r) (m.bytes r)
  still : K.grow = false → Shape m m₀ ∧
    ∀ r i, i < (m.bytes r).size → ¬ K.Has r i → (m.bytes r).get! i = (m₀.bytes r).get! i

theorem Footprint.has_of_covers {K : Footprint} {r : RegionId} {off n i : Nat} (h : K.covers r off n = true)
    (h1 : off ≤ i) (h2 : i < off + n) : K.Has r i := by
  simp only [Footprint.covers, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with h | ⟨s, hs, h3, h4, h5⟩
  · omega
  · exact ⟨s, hs, h3, by omega, by omega⟩

namespace Agree
variable {K : Footprint} {mt₀ m₀ mt m : Memory}

/-- Where the footprint covers it, a byte is the same. -/
theorem get (h : Agree K mt₀ m₀ mt m) {l : Loc} {n : Nat} (hs : K.sees mt l n = true) {i : Nat}
    (h1 : l.off ≤ i) (h2 : i < l.off + n) (h3 : i < (m.bytes l.region).size) :
    (mt.bytes l.region).get! i = (m.bytes l.region).get! i := by
  rcases (h.near l.region).byte i h3 with e | ⟨hn, -⟩
  · exact e
  · refine absurd (Footprint.has_of_covers hs h1 ?_) hn
    rw [(h.near l.region).size]; omega

theorem sees (h : Agree K mt₀ m₀ mt m) (l : Loc) (n : Nat) : K.sees mt l n = K.sees m l n := by
  unfold Footprint.sees; rw [h.shape.size]

theorem extract (h : Agree K mt₀ m₀ mt m) {l : Loc} {n : Nat} (hs : K.sees mt l n = true) :
    (mt.bytes l.region).extract l.off (l.off + n) = (m.bytes l.region).extract l.off (l.off + n) := by
  have sz := (h.near l.region).size
  refine ba_ext (by simp [sz]) fun i hi => ?_
  simp only [ByteArray.size_extract] at hi
  rw [get_extract _ _ _ _ (by omega), get_extract _ _ _ _ (by omega)]
  exact h.get hs (by omega) (by omega) (by omega)

theorem loadLE (h : Agree K mt₀ m₀ mt m) {l : Loc} {n : Nat} (hs : K.sees mt l n = true) :
    ∀ k o, l.off ≤ o → o + k ≤ l.off + n →
      Svm.loadLE (mt.bytes l.region) o k = Svm.loadLE (m.bytes l.region) o k
  | 0, _, _, _ => rfl
  | k + 1, o, h1, h2 => by
    have sz := (h.near l.region).size
    simp only [Svm.loadLE]
    rw [loadLE h hs k (o + 1) (by omega) (by omega)]
    by_cases ho : o < (m.bytes l.region).size
    · rw [h.get hs h1 (by omega) ho]
    · have a1 : (mt.bytes l.region).get! o = default := getElem!_neg (mt.bytes l.region).data o (by
        show ¬ o < (mt.bytes l.region).size; omega)
      have a2 : (m.bytes l.region).get! o = default := getElem!_neg (m.bytes l.region).data o ho
      rw [a1, a2]

/-- One region replaced on both sides. -/
theorem setBytes (h : Agree K mt₀ m₀ mt m) (r : RegionId) {xt x : ByteArray}
    (hx : Near K r (mt₀.bytes r) (m₀.bytes r) xt x)
    (hk : K.grow = false → x.size = (m.bytes r).size ∧
      ∀ i, i < x.size → ¬ K.Has r i → x.get! i = (m₀.bytes r).get! i) :
    Agree K mt₀ m₀ (mt.setBytes r xt) (m.setBytes r x) := by
  have hi := h.shape.inputSize
  refine ⟨h.shape.setBytes r hx.size, fun r' => ?_, fun g => ⟨?_, fun r' => ?_⟩⟩
  · rw [bytes_setBytes, bytes_setBytes]
    split
    · rename_i e; subst e
      split
      · exact h.near _
      · exact h.near _
      · rw [hi]; split
        · exact hx
        · exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      · exact hx
    · exact h.near r'
  · refine Shape.trans ?_ (h.still g).1
    have hs := (hk g).1
    cases r with
    | unmapped => exact .refl m
    | rodata => exact .refl m
    | stack => exact { Shape.refl m with stack := hs }
    | heap => exact { Shape.refl m with heap := hs }
    | input i =>
      refine { Shape.refl m with input := ?_ }
      apply Array.ext_getElem?
      intro j
      simp only [Memory.setBytes, Array.getElem?_map, Array.getElem?_modify]
      split
      · rename_i e; subst e
        simp only [Memory.bytes] at hs
        cases hb : m.input[i]? <;> simp_all [meta_]
      · rfl
  · intro i
    rw [bytes_setBytes]
    split
    · rename_i e; subst e
      split
      · exact (h.still g).2 _ i
      · exact (h.still g).2 _ i
      · split
        · exact (hk g).2 i
        · intro hi; exact absurd hi (Nat.not_lt_zero i)
      · exact (hk g).2 i
    · exact (h.still g).2 r' i

/-- The same bytes written on both sides, in the footprint. -/
theorem write (h : Agree K mt₀ m₀ mt m) (l : Loc) (b : ByteArray) (hs : K.sees mt l b.size = true)
    (ho : l.off ≤ (mt.bytes l.region).size)
    (hg : K.grow = false → l.off + b.size ≤ (mt.bytes l.region).size) :
    Agree K mt₀ m₀ (mt.setBytes l.region (b.copySlice 0 (mt.bytes l.region) l.off b.size))
      (m.setBytes l.region (b.copySlice 0 (m.bytes l.region) l.off b.size)) := by
  have sz := (h.near l.region).size
  have ho' : l.off ≤ (m.bytes l.region).size := by omega
  refine h.setBytes l.region ⟨by rw [size_copy _ _ _ ho, size_copy _ _ _ ho', sz], fun i hi => ?_⟩ fun g => ?_
  · rw [size_copy _ _ _ ho'] at hi
    rw [get_copy _ _ _ _ ho (by omega), get_copy _ _ _ _ ho' hi]
    split
    · exact .inl rfl
    · exact (h.near l.region).byte i (by omega)
  · have fits := hg g
    have e : (b.copySlice 0 (m.bytes l.region) l.off b.size).size = (m.bytes l.region).size := by
      rw [size_copy _ _ _ ho']; omega
    refine ⟨e, fun i hi hn => ?_⟩
    rw [e] at hi
    rw [get_copy _ _ _ _ ho' (by omega)]
    split
    · rename_i hr
      exact absurd (Footprint.has_of_covers hs hr.1 (by rw [sz]; omega)) hn
    · exact (h.still g).2 _ i hi hn

theorem get_set (b : ByteArray) (o i : Nat) (u : UInt8) (h : i < b.size) :
    (b.set! o u).get! i = if o = i then u else b.get! i := by
  show (b.data.set! o u)[i]! = _
  have h' : i < b.data.size := h
  rw [getElem!_pos _ i (by simpa using h'), ba_get b i h]
  by_cases e : o = i
  · subst e; simp
  · have : (b.data.set! o u)[i]'(by simpa using h') = b.data[i] := by
      simp only [Array.set!_eq_setIfInBounds]
      exact Array.getElem_setIfInBounds_ne h' e
    rw [this, ite_eq_right e]; rfl

/-- A little-endian store on both sides. -/
theorem _root_.SolanaLift.Cpi.Near.storeLE {r : RegionId} {yt y : ByteArray} : ∀ (n o v : Nat) {xt x : ByteArray},
    Near K r yt y xt x → Near K r yt y (Svm.storeLE xt o v n) (Svm.storeLE x o v n)
  | 0, _, _, _, _, h => h
  | n + 1, o, v, xt, x, h => by
    refine Near.storeLE n (o + 1) (v / 256) ⟨by simp [h.size], fun i hi => ?_⟩
    rw [ByteArray.size_set!] at hi
    rw [get_set _ _ _ _ (by rw [h.size]; exact hi), get_set _ _ _ _ hi]
    split
    · exact .inl rfl
    · exact h.byte i hi

theorem storeLE_off {r : RegionId} {y : ByteArray} : ∀ (n o v : Nat) {x : ByteArray},
    (∀ i, i < x.size → o ≤ i → i < o + n → K.Has r i) →
    (∀ i, i < x.size → ¬ K.Has r i → x.get! i = y.get! i) →
    ∀ i, i < x.size → ¬ K.Has r i → (Svm.storeLE x o v n).get! i = y.get! i
  | 0, _, _, _, _, h => h
  | n + 1, o, v, x, hk, h => by
    intro i hi hn
    refine storeLE_off n (o + 1) (v / 256) (fun j hj h1 h2 => hk j (by simpa using hj) (by omega) (by omega))
      (fun j hj hn' => ?_) i (by simpa using hi) hn
    rw [ByteArray.size_set!] at hj
    rw [get_set _ _ _ _ hj]
    split
    · rename_i e; subst e; exact absurd (hk o hj (Nat.le_refl _) (by omega)) hn'
    · exact h j hj hn'

theorem store (h : Agree K mt₀ m₀ mt m) (l : Loc) (n : Nat) (v : UInt64) (hs : K.sees mt l n = true) :
    Agree K mt₀ m₀ (mt.store l n v) (m.store l n v) := by
  have sz := (h.near l.region).size
  refine h.setBytes l.region ((h.near _).storeLE n l.off v.toNat) fun g => ⟨storeLE_size _ _ _ _, ?_⟩
  intro i hi
  unfold storeLE64 at hi ⊢
  rw [storeLE_size] at hi
  exact storeLE_off n l.off v.toNat (fun i h1 h2 h3 => Footprint.has_of_covers hs h2 (by omega))
    ((h.still g).2 _) i hi

end Agree

/-! ## Growth before a store -/

theorem growForWrite_flat (c : MemCfg) (h : c.vasAdjust = false) (m : Memory) (va : U64) (n : Nat) :
    m.growForWrite c va n = m := by
  simp [Memory.growForWrite, h]

theorem Agree.resize {K : Footprint} {mt₀ m₀ mt m : Memory} (h : Agree K mt₀ m₀ mt m) (g : K.grow = true)
    (d : Int) : Agree K mt₀ m₀ { mt with resizeDelta := d } { m with resizeDelta := d } :=
  ⟨{ h.shape with resize := rfl }, h.near, fun e => by rw [g] at e; cases e⟩

theorem get_zeros (n i : Nat) : (Bytes.zeros n).get! i = 0 := by
  show (Array.replicate n (0 : UInt8))[i]! = 0
  by_cases h : i < n
  · simp [h]
  · rw [getElem!_neg _ _ (by simpa using h)]; rfl

/-- The same zeros appended to both sides of a region. -/
theorem Near.append {K : Footprint} {r : RegionId} {yt y xt x : ByteArray} (h : Near K r yt y xt x)
    (n : Nat) : Near K r yt y (xt ++ Bytes.zeros n) (x ++ Bytes.zeros n) := by
  refine ⟨by simp [h.size], fun i hi => ?_⟩
  rw [ByteArray.size_append] at hi
  rw [get_append _ _ _ (by rw [h.size]; exact hi), get_append _ _ _ hi, h.size]
  split
  · exact h.byte i ‹_›
  · exact .inl rfl

/-- Both sides of a region cut to `n` bytes. -/
theorem Near.extract {K : Footprint} {r : RegionId} {yt y xt x : ByteArray} (h : Near K r yt y xt x)
    (n : Nat) : Near K r yt y (xt.extract 0 n) (x.extract 0 n) := by
  refine ⟨by simp [h.size], fun i hi => ?_⟩
  rw [ByteArray.size_extract] at hi
  rw [get_extract _ _ _ _ (by rw [h.size]; exact hi), get_extract _ _ _ _ hi, Nat.zero_add]
  exact h.byte i (by omega)

/-- One region's writability set on both sides. -/
theorem Agree.writable {K : Footprint} {mt₀ m₀ mt m : Memory} (h : Agree K mt₀ m₀ mt m) (g : K.grow = true)
    (k : Nat) (w : Bool) : Agree K mt₀ m₀
      { mt with input := mt.input.modify k fun r => { r with writable := w } }
      { m with input := m.input.modify k fun r => { r with writable := w } } := by
  have same : ∀ (a : Memory) r, Memory.bytes { a with input := a.input.modify k fun r => { r with writable := w } } r =
      a.bytes r := by
    intro a r
    cases r <;> try rfl
    rename_i i
    simp only [Memory.bytes, Array.getElem?_modify]
    split
    · cases a.input[i]? <;> rfl
    · rfl
  refine ⟨{ h.shape with input := ?_ }, fun r => by rw [same, same]; exact h.near r,
    fun e => by rw [g] at e; cases e⟩
  apply Array.ext_getElem?
  intro j
  have := h.shape.at_ j
  simp only [Array.getElem?_map, Array.getElem?_modify]
  split
  · cases ha : mt.input[j]? <;> cases hb : m.input[j]? <;> simp_all [meta_]
  · exact this

theorem modify_eq (m : Memory) (k : Nat) (w : Bool) (F : ByteArray → ByteArray) :
    ({ m with input := m.input.modify k fun r => { r with writable := w, data := F r.data } } : Memory) =
      (let m' := m.setBytes (.input k) (F (m.bytes (.input k)))
       { m' with input := m'.input.modify k fun r => { r with writable := w } }) := by
  simp only [Memory.setBytes, Memory.bytes]
  congr 1
  apply Array.ext_getElem?
  intro j
  simp only [Array.getElem?_modify]
  split
  · rename_i e; subst e; cases m.input[k]? <;> rfl
  · rfl

/-- A caller's data region after the callee: `F` keeps the two sides near each other. -/
theorem Agree.region {K : Footprint} {mt₀ m₀ mt m : Memory} (h : Agree K mt₀ m₀ mt m) (g : K.grow = true)
    (k : Nat) (w : Bool) (F : ByteArray → ByteArray)
    (hF : ∀ xt x, Near K (.input k) (mt₀.bytes (.input k)) (m₀.bytes (.input k)) xt x →
      Near K (.input k) (mt₀.bytes (.input k)) (m₀.bytes (.input k)) (F xt) (F x)) :
    Agree K mt₀ m₀
      { mt with input := mt.input.modify k fun r => { r with writable := w, data := F r.data } }
      { m with input := m.input.modify k fun r => { r with writable := w, data := F r.data } } := by
  rw [modify_eq, modify_eq]
  exact (h.setBytes _ (hF _ _ (h.near _)) fun e => by rw [g] at e; cases e).writable g k w

theorem set_eq_modify (a : Array InputRegion) (i : Nat) (r : InputRegion) (b : ByteArray) (h : a[i]? = some r) :
    a.set! i { r with data := b } = a.modify i fun x => { x with data := b } := by
  apply Array.ext_getElem?
  intro j
  rw [Array.getElem?_modify]
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp h
  split
  · rename_i e'; subst e'; simp [hi]
  · rfl

theorem Agree.growForWrite {K : Footprint} {mt₀ m₀ mt m : Memory} (h : Agree K mt₀ m₀ mt m) (c : MemCfg)
    (hc : K.grow = true ∨ c.vasAdjust = false) (va : U64) (n : Nat) :
    Agree K mt₀ m₀ (mt.growForWrite c va n) (m.growForWrite c va n) := by
  rcases hc.symm with hc | g
  · rw [growForWrite_flat c hc, growForWrite_flat c hc]; exact h
  unfold Memory.growForWrite
  simp only [h.shape.inputIdx, h.shape.resize]
  split
  · exact h
  generalize hj : m.inputIdx (va &&& 0xffffffff).toNat = j
  have e := h.shape.at_ j
  have nr := h.near (.input j)
  revert e
  cases ha : mt.input[j]? with
  | none => cases hb : m.input[j]? with
    | none => intro _; exact h
    | some b => intro e; cases e
  | some a =>
    cases hb : m.input[j]? with
    | none => intro e; cases e
    | some b =>
      intro e
      simp only [Option.map_some, meta_, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3, e4, -⟩ := e
      obtain ⟨av, ad, ar, aw, ah⟩ := a
      obtain ⟨bv, bd, br, bw, bh⟩ := b
      dsimp only at e1 e2 e3 e4
      subst e1 e3 e4
      simp only [e2]
      split
      · exact h
      split
      · exact h
      split
      · exact h
      rw [set_eq_modify _ _ _ _ ha, set_eq_modify _ _ _ _ hb]
      simp only [Memory.bytes, ha, hb, Option.map_some, Option.getD_some] at nr
      exact (h.setBytes (.input j) (nr.append _) fun e => by rw [g] at e; cases e).resize g _

end SolanaLift.Cpi
