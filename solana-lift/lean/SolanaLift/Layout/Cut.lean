-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Path.Mapped
import SolanaLift.Cpi.Sim

/-!
# One buffer, and the same bytes cut into regions

Solana used to hand a program its accounts in one copied buffer. Since `virtual_address_space_adjustments` and `account_data_direct_mapping` it hands them over as regions: what is between accounts in some, each
account's data in one of its own, which ends where the data ends and grows by a store past that, up to 10,240 bytes further.

`Cut P a b`: the memory `a` has one buffer, `b` has regions at the places that `P` gives, one after another. Each region has the buffer's bytes; from its end up to the next region the buffer has zeros.

* `Cut.translate`: an access that `b` allows is one that `a` allows, at the place `P.flat` of the same bytes. The converse is false: `a` allows an access between an account's end and the next region, or across two.
* `Cut.grow`: a region that grows shows the buffer's zeros.
* `Cut.read`, `Cut.load`, `Cut.put`: both read the same there, and after the same bytes are written to both, one is the other cut again.
-/

namespace SolanaLift.Layout
open Svm

set_option autoImplicit false

/-- Where the regions are: `n` of them from address 0 on, the next where the room of the last ends. -/
structure Plan where
  n : Nat
  at_ : Nat → Nat
  room : Nat → Nat
  some_ : 0 < n
  first : at_ 0 = 0
  next : ∀ i, i + 1 < n → at_ (i + 1) = at_ i + room i

namespace Plan
variable (P : Plan)

def end_ : Nat := P.at_ (P.n - 1) + P.room (P.n - 1)

theorem after {i k : Nat} (h : i < k) (hk : k < P.n) : P.at_ i + P.room i ≤ P.at_ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [P.next k hk]
    by_cases e : i = k
    · subst e; exact Nat.le_refl _
    · have := ih (by omega) (by omega); omega

theorem le_end {i : Nat} (h : i < P.n) : P.at_ i + P.room i ≤ P.end_ := by
  by_cases e : i = P.n - 1
  · subst e; exact Nat.le_refl _
  · have := P.after (show i < P.n - 1 by omega) (by omega); unfold end_; omega

/-- The place in the one buffer. -/
def flat (l : Loc) : Loc := match l.region with
  | .input i => ⟨.input 0, P.at_ i + l.off⟩
  | _ => l

theorem flat_input (i o : Nat) : P.flat ⟨.input i, o⟩ = ⟨.input 0, P.at_ i + o⟩ := rfl
theorem flat_other {l : Loc} (h : ∀ i, l.region ≠ .input i) : P.flat l = l := by
  unfold flat; split
  · exact absurd ‹_› (h _)
  · rfl

/-- The whole input as one region. -/
def whole (B : ByteArray) : InputRegion := { vaddrOffset := 0, data := B, addressSpaceReserved := P.end_, writable := true, hostBase := 0 }

end Plan

/-- The region `r` is the `i`th of the plan and has the bytes of `B` at its place; where it may grow, `B` has zeros. -/
structure Part (P : Plan) (B : ByteArray) (i : Nat) (r : InputRegion) : Prop where
  place : r.vaddrOffset = P.at_ i
  room : r.addressSpaceReserved = P.room i
  fits : r.data.size ≤ P.room i
  same : ∀ k, k < r.data.size → B.get! (P.at_ i + k) = r.data.get! k
  zero : ∀ k, r.data.size ≤ k → k < P.room i → B.get! (P.at_ i + k) = 0
  host : r.hostBase % 8 = P.at_ i % 8

/-- `b` is `a` with its input cut into regions. -/
structure Cut (P : Plan) (a b : Memory) : Prop where
  rodata : a.rodata = b.rodata
  stack : a.stack = b.stack
  heap : a.heap = b.heap
  one : a.input = #[P.whole (a.bytes (.input 0))]
  long : (a.bytes (.input 0)).size = P.end_
  count : b.input.size = P.n
  parts : ∀ i r, b.input[i]? = some r → Part P (a.bytes (.input 0)) i r

section
variable {P : Plan} {a b : Memory}

theorem bytes_input {m : Memory} {i : Nat} {r : InputRegion} (h : m.input[i]? = some r) : m.bytes (.input i) = r.data := by
  simp only [Memory.bytes, h, Option.map_some, Option.getD_some]

theorem Cut.bytes_other (C : Cut P a b) {r : RegionId} (h : ∀ i, r ≠ .input i) : a.bytes r = b.bytes r := by
  cases r with
  | unmapped => rfl
  | rodata => exact C.rodata
  | stack => exact C.stack
  | heap => exact C.heap
  | input i => exact absurd rfl (h i)

/-! ## Where an address is -/

theorem Cut.idx_a (C : Cut P a b) (o : Nat) : a.inputIdx o = 0 := by
  unfold Memory.inputIdx
  rw [C.one]
  by_cases h : o < P.end_ <;> simp [List.findIdx?_cons, Plan.whole, h]

/-- The region that an address is in: it begins no later, and only the last begins so far before the address that it ends before it. -/
theorem Cut.idx_b (C : Cut P a b) (o : Nat) : ∃ r, b.input[b.inputIdx o]? = some r ∧ b.inputIdx o < P.n ∧ P.at_ (b.inputIdx o) ≤ o := by
  have n0 := P.some_
  have cn := C.count
  unfold Memory.inputIdx
  cases h : b.input.findIdx? fun r => decide (o < r.vaddrOffset + r.addressSpaceReserved) with
  | none =>
    rw [Array.findIdx?_eq_none_iff] at h
    simp only [Option.getD_none]
    have hl : b.input.size - 1 < b.input.size := by omega
    refine ⟨_, Array.getElem?_eq_getElem hl, by omega, ?_⟩
    have p := C.parts _ _ (Array.getElem?_eq_getElem hl)
    have := h _ (Array.getElem_mem hl)
    simp only [decide_eq_false_iff_not] at this
    rw [p.place] at this; omega
  | some i =>
    rw [Array.findIdx?_eq_some_iff_getElem] at h
    obtain ⟨hi, h1, h2⟩ := h
    simp only [Option.getD_some]
    refine ⟨_, Array.getElem?_eq_getElem hi, by omega, ?_⟩
    cases i with
    | zero => rw [P.first]; omega
    | succ i =>
      have := h2 i (by omega)
      have p := C.parts _ _ (Array.getElem?_eq_getElem (show i < b.input.size by omega))
      simp only [decide_eq_true_eq] at this
      rw [p.place, p.room] at this
      rw [P.next i (by omega)]; omega

/-- `n` bytes from there on are in the region, if there are any. -/
def Fits (m : Memory) (l : Loc) (n : Nat) : Prop := n = 0 ∨ l.off + n ≤ (m.bytes l.region).size

/-- **What today's memory allows, the one buffer allows**, at the place of the same bytes. -/
theorem Cut.translate (C : Cut P a b) {c c' : MemCfg} (hl : c.lowerRodata = c'.lowerRodata) (hg : c.stackGaps = c'.stackGaps) {va : U64} {n : Nat} {w : Bool} {l : Loc}
    (h : b.translate c' va n w = some l) : a.translate c va n w = some (P.flat l) ∧ Fits b l n := by
  have flat_ : ∀ {rid : RegionId} {size off : Nat}, (∀ i, rid ≠ .input i) → (size ≤ (b.bytes rid).size) → (if n ≤ size - min off size then some (⟨rid, off⟩ : Loc) else none) = some l →
      (if n ≤ size - min off size then some (⟨rid, off⟩ : Loc) else none) = some (P.flat l) ∧ Fits b l n := by
    intro rid size off ne sz e
    split at e
    · cases e
      rename_i g
      refine ⟨by rw [ite_eq_left g, P.flat_other ne], ?_⟩
      unfold Fits; dsimp only; omega
    · cases e
  unfold Memory.translate at h ⊢
  dsimp only at h ⊢
  rw [hl, hg, C.rodata, C.stack, C.heap]
  generalize (va >>> 32).toNat = R at h ⊢
  generalize (va &&& 0xffffffff).toNat = o at h ⊢
  have ro : ∀ i, RegionId.rodata ≠ .input i := fun _ e => by cases e
  have un : ∀ i, RegionId.unmapped ≠ .input i := fun _ e => by cases e
  have szro : (if w then 0 else b.rodata.size) ≤ (b.bytes .rodata).size := by split <;> simp [Memory.bytes]
  split at h
  · split at h <;> rename_i g <;> simp only [g, ite_true, ite_false, Bool.false_eq_true]
    · exact flat_ ro szro h
    · exact flat_ un (Nat.zero_le _) h
  · split at h <;> rename_i g <;> simp only [g, ite_true, ite_false, Bool.false_eq_true]
    · exact flat_ un (Nat.zero_le _) h
    · exact flat_ ro szro h
  · split at h <;> rename_i g <;> simp only [g, ite_true, ite_false, Bool.false_eq_true]
    · split at h <;> rename_i g'
      · cases h
      · simp only [g', ite_false]
        exact flat_ (fun _ e => by cases e) (Nat.le_refl _) h
    · exact flat_ (fun _ e => by cases e) (Nat.le_refl _) h
  · exact flat_ (fun _ e => by cases e) (Nat.le_refl _) h
  · obtain ⟨r, hr, hi, lo⟩ := C.idx_b o
    simp only [hr] at h
    have p := C.parts _ _ hr
    have lt := P.le_end hi
    have := p.fits
    split at h
    · cases h
    · rename_i g
      split at h
      · cases h
      · cases h
        have e0 : a.input[a.inputIdx o]? = some (P.whole (a.bytes (.input 0))) := by rw [C.idx_a, C.one]; simp [Memory.bytes]
        simp only [e0]
        simp only [Plan.whole, C.long, C.idx_a, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, Nat.sub_zero, p.place, P.flat_input]
        rw [p.place] at g
        refine ⟨?_, ?_⟩
        · rw [ite_eq_right (by omega), show P.at_ (b.inputIdx o) + (o - P.at_ (b.inputIdx o)) = o by omega]
        · unfold Fits; dsimp only
          rw [bytes_input hr]; omega
  · exact flat_ un (Nat.zero_le _) h

/-- The place of the bytes in the host's memory has the same remainder by eight. -/
theorem Cut.host (C : Cut P a b) {l : Loc} (h : ∀ i, l.region = .input i → i < P.n) : a.hostAddr (P.flat l) % 8 = b.hostAddr l % 8 := by
  obtain ⟨r, o⟩ := l
  cases r with
  | input i =>
    have hi := h i rfl
    have hs : i < b.input.size := by rw [C.count]; exact hi
    have p := C.parts _ _ (Array.getElem?_eq_getElem hs)
    have := p.host
    simp only [P.flat_input, Memory.hostAddr, Array.getElem?_eq_getElem hs, Option.map_some, Option.getD_some]
    rw [C.one]
    simp only [Plan.whole, List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_add_one, getElem?_pos, List.getElem_toArray, List.getElem_cons_zero, Option.map_some, Option.getD_some]
    omega
  | _ => rfl

/-! ## A region grows -/

theorem get_app_zeros (d : ByteArray) (m k : Nat) (h : k < d.size + m) : (d ++ Bytes.zeros m).get! k = if k < d.size then d.get! k else 0 := by
  rw [Cpi.get_append _ _ _ (by rw [Path.zeros_size]; exact h)]
  split
  · rfl
  · exact Cpi.get_zeros _ _

/-- **A store past an account's end** shows zeros of the buffer. -/
theorem Cut.grow (C : Cut P a b) (c : MemCfg) (va : U64) (n : Nat) : Cut P a (b.growForWrite c va n) := by
  unfold Memory.growForWrite
  split
  · exact C
  · dsimp only
    split
    · exact C
    · rename_i r hr
      split
      · exact C
      · split
        · exact C
        · split
          · exact C
          · rename_i g
            have hi : b.inputIdx (va &&& 0xffffffff).toNat < b.input.size := (Array.getElem?_eq_some_iff.1 hr).1
            have p := C.parts _ _ hr
            refine ⟨C.rodata, C.stack, C.heap, C.one, C.long, by simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact C.count, fun i r' h => ?_⟩
            simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at h
            split at h
            · rename_i e
              cases h
              subst e
              have q := p.room
              generalize hz : min (min r.addressSpaceReserved accSzMax) (r.data.size + ((maxAccountDataGrowthPerTxn : Int) - b.resizeDelta).toNat) = z at g ⊢
              have zz : z ≤ P.room (b.inputIdx (va &&& 0xffffffff).toNat) := by omega
              have s : (r.data ++ Bytes.zeros (z - r.data.size)).size = z := by rw [ByteArray.size_append, Path.zeros_size]; omega
              refine ⟨p.place, p.room, by show ByteArray.size _ ≤ _; rw [s]; exact zz, fun k hk => ?_, fun k h1 h2 => ?_, p.host⟩
              · have hk : k < (r.data ++ Bytes.zeros (z - r.data.size)).size := hk
                rw [s] at hk
                show _ = (r.data ++ Bytes.zeros (z - r.data.size)).get! k
                rw [get_app_zeros _ _ _ (by omega)]
                split
                · exact p.same k ‹_›
                · exact p.zero k (by omega) (by omega)
              · have h1 : (r.data ++ Bytes.zeros (z - r.data.size)).size ≤ k := h1
                exact p.zero k (by omega) h2
            · exact C.parts _ _ h

/-- No region gets shorter by it. -/
theorem grow_bytes (m : Memory) (c : MemCfg) (va : U64) (n : Nat) (r : RegionId) : (m.bytes r).size ≤ ((m.growForWrite c va n).bytes r).size := by
  unfold Memory.growForWrite
  split
  · exact Nat.le_refl _
  · dsimp only
    split
    · exact Nat.le_refl _
    · rename_i x hx
      repeat (split; exact Nat.le_refl _)
      cases r with
      | input i =>
        have hi := (Array.getElem?_eq_some_iff.1 hx).1
        simp only [Memory.bytes, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
        split
        · rename_i e; subst e
          rw [hx]
          simp only [Option.map_some, Option.getD_some, ByteArray.size_append]; omega
        · exact Nat.le_refl _
      | _ => exact Nat.le_refl _

/-! ## Reading -/

theorem Cut.lt (C : Cut P a b) {i o n : Nat} (n0 : 0 < n) (h : o + n ≤ (b.bytes (.input i)).size) : ∃ r, b.input[i]? = some r ∧ i < P.n ∧ o + n ≤ r.data.size := by
  cases e : b.input[i]? with
  | none => simp [Memory.bytes, e] at h; omega
  | some r =>
    rw [bytes_input e] at h
    exact ⟨r, rfl, by rw [← C.count]; exact (Array.getElem?_eq_some_iff.1 e).1, h⟩

/-- Every byte that is there is the buffer's. -/
theorem Cut.get (C : Cut P a b) {l : Loc} {n : Nat} (h : Fits b l n) {k : Nat} (hk : k < n) :
    (a.bytes (P.flat l).region).get! ((P.flat l).off + k) = (b.bytes l.region).get! (l.off + k) ∧ (P.flat l).off + n ≤ (a.bytes (P.flat l).region).size := by
  have h := h.resolve_left (by omega)
  obtain ⟨r, o⟩ := l
  cases r with
  | input i =>
    dsimp only at h ⊢
    obtain ⟨r, hr, hi, f⟩ := C.lt (by omega) h
    have p := C.parts _ _ hr
    have := P.le_end hi; have := p.fits
    simp only [P.flat_input]
    rw [bytes_input hr, Nat.add_assoc, C.long]
    exact ⟨p.same _ (by omega), by omega⟩
  | _ => exact ⟨by rw [P.flat_other (fun _ e => by cases e), C.bytes_other (fun _ e => by cases e)], by rw [P.flat_other (fun _ e => by cases e), C.bytes_other (fun _ e => by cases e)]; exact h⟩

theorem Cut.read (C : Cut P a b) {l : Loc} {n : Nat} (h : Fits b l n) :
    (a.bytes (P.flat l).region).extract (P.flat l).off ((P.flat l).off + n) = (b.bytes l.region).extract l.off (l.off + n) := by
  by_cases n0 : n = 0
  · subst n0
    apply Cpi.ba_ext <;> simp only [ByteArray.size_extract]
    · omega
    · intro i hi; omega
  · have h' := h.resolve_left n0
    have g := (C.get h (k := 0) (by omega)).2
    apply Cpi.ba_ext
    · simp only [ByteArray.size_extract]; omega
    · intro k hk
      simp only [ByteArray.size_extract] at hk
      rw [Cpi.get_extract _ _ _ _ (by omega), Cpi.get_extract _ _ _ _ (by omega)]
      exact (C.get h (by omega)).1

theorem loadLE_congr {x y : ByteArray} : ∀ (n o o' : Nat), (∀ k, k < n → x.get! (o + k) = y.get! (o' + k)) → loadLE x o n = loadLE y o' n
  | 0, _, _, _ => rfl
  | n + 1, o, o', h => by
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [loadLE, h0]
    rw [loadLE_congr n (o + 1) (o' + 1) fun k hk => by have := h (k + 1) (by omega); rwa [show o + 1 + k = o + (k + 1) by omega, show o' + 1 + k = o' + (k + 1) by omega]]

theorem Cut.load (C : Cut P a b) {l : Loc} {n : Nat} (h : Fits b l n) : a.load (P.flat l) n = b.load l n := by
  unfold Memory.load loadLE64
  rw [loadLE_congr n _ _ fun k hk => (C.get h hk).1]

/-! ## Writing -/

/-- `D'` is `D` with the `n` bytes `f` from `o` on. -/
structure Wrote (D D' : ByteArray) (o n : Nat) (f : Nat → UInt8) : Prop where
  size : D'.size = D.size
  get : ∀ k, k < D.size → D'.get! k = if o ≤ k ∧ k < o + n then f (k - o) else D.get! k

theorem wrote_copy (x D : ByteArray) (o : Nat) (h : o + x.size ≤ D.size) : Wrote D (x.copySlice 0 D o x.size) o x.size fun k => x.get! k :=
  ⟨by rw [Cpi.size_copy _ _ _ (by omega)]; omega, fun k hk => Cpi.get_copy _ _ _ _ (by omega) (by omega)⟩

theorem wrote_store (D : ByteArray) (o n v : Nat) (h : o + n ≤ D.size) : Wrote D (storeLE D o v n) o n fun k => UInt8.ofNat (v / 256 ^ k % 256) :=
  ⟨by simp, fun k hk => by rw [Refine.storeLE_get!]; congr 1; simp only [eq_iff_iff]; omega⟩

theorem bytes_set (m : Memory) (r r' : RegionId) (D : ByteArray) (h : r ≠ r') : (m.setBytes r D).bytes r' = m.bytes r' := by
  cases r <;> cases r' <;> simp_all [Memory.setBytes, Memory.bytes, Array.getElem?_modify]

theorem copy_empty (x D : ByteArray) (o : Nat) (h : x.size = 0) : x.copySlice 0 D o x.size = D := by
  rw [Cpi.copy_eq]
  have e : x = ByteArray.empty := by apply Cpi.ba_ext <;> simp [h]
  subst e
  apply Cpi.ba_ext
  · simp only [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_empty]; omega
  · intro k hk
    simp only [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_empty] at hk
    rw [ByteArray.append_empty, Cpi.get_append _ _ _ (by simp only [ByteArray.size_extract]; simp only [ByteArray.size_empty] at hk ⊢; omega)]
    simp only [ByteArray.size_extract, ByteArray.size_empty] at hk ⊢
    split
    · rw [Cpi.get_extract _ _ _ _ (by omega)]; simp
    · rw [Cpi.get_extract _ _ _ _ (by omega)]; congr 1; omega

/-- **The same bytes written to both** leave one the other, cut. -/
theorem Cut.put (C : Cut P a b) {l : Loc} {n : Nat} {f : Nat → UInt8} {F : ByteArray → Nat → ByteArray} (n0 : 0 < n) (hF : ∀ D o, o + n ≤ D.size → Wrote D (F D o) o n f) (h : Fits b l n) :
    Cut P (a.setBytes (P.flat l).region (F (a.bytes (P.flat l).region) (P.flat l).off)) (b.setBytes l.region (F (b.bytes l.region) l.off)) := by
  have g := (C.get h (k := 0) n0).2
  have h := h.resolve_left (by omega)
  obtain ⟨rg, o⟩ := l
  cases rg with
  | input i =>
    dsimp only at h ⊢
    obtain ⟨r, hr, hi, f'⟩ := C.lt n0 h
    have p := C.parts _ _ hr
    have := P.le_end hi; have := p.fits
    simp only [P.flat_input] at g ⊢
    have wa := hF _ _ g
    have wb := hF _ _ h
    rw [bytes_input hr] at wb
    have ea : (a.setBytes (.input 0) (F (a.bytes (.input 0)) (P.at_ i + o))).bytes (.input 0) = F (a.bytes (.input 0)) (P.at_ i + o) := by
      simp only [Memory.setBytes, Memory.bytes, Array.getElem?_modify, ite_true]
      rw [C.one]; simp [Plan.whole, Memory.bytes]
    have gl := C.long
    refine ⟨C.rodata, C.stack, C.heap, ?_, by rw [ea, wa.size]; exact gl, by simp only [Memory.setBytes, Array.size_modify]; exact C.count, fun k r' hk => ?_⟩
    · rw [ea]
      simp only [Memory.setBytes]
      rw [C.one]; simp [Plan.whole, Memory.bytes]
    · rw [ea]
      simp only [Memory.setBytes, Array.getElem?_modify] at hk
      split at hk
      · rename_i e; subst e
        rw [hr] at hk
        cases hk
        rw [bytes_input hr]
        refine ⟨p.place, p.room, by show (F r.data o).size ≤ _; rw [wb.size]; exact p.fits, fun k hk => ?_, fun k h1 h2 => ?_, p.host⟩
        · have hk : k < (F r.data o).size := hk
          rw [wb.size] at hk
          show _ = (F r.data o).get! k
          rw [wa.get _ (by omega), wb.get _ hk]
          by_cases c : o ≤ k ∧ k < o + n
          · rw [ite_eq_left c, ite_eq_left (by omega)]; congr 1; omega
          · rw [ite_eq_right c, ite_eq_right (by omega)]; exact p.same k hk
        · have h1 : (F r.data o).size ≤ k := h1
          rw [wb.size] at h1
          rw [wa.get _ (by omega), ite_eq_right (by omega)]; exact p.zero k h1 h2
      · rename_i e
        have q := C.parts _ _ hk
        have hk' : k < P.n := by rw [← C.count]; exact (Array.getElem?_eq_some_iff.1 hk).1
        have := P.le_end hk'; have := q.fits
        have apart : P.at_ i + P.room i ≤ P.at_ k ∨ P.at_ k + P.room k ≤ P.at_ i := by
          rcases Nat.lt_or_gt_of_ne e with e | e
          · exact .inl (P.after e hk')
          · exact .inr (P.after e hi)
        refine ⟨q.place, q.room, q.fits, fun j hj => ?_, fun j h1 h2 => ?_, q.host⟩
        · rw [wa.get _ (by omega), ite_eq_right (by omega)]; exact q.same j hj
        · rw [wa.get _ (by omega), ite_eq_right (by omega)]; exact q.zero j h1 h2
  | unmapped => rw [P.flat_other (fun _ e => by cases e)]; exact C
  | rodata => rw [P.flat_other (fun _ e => by cases e)]; exact C
  | stack =>
    rw [P.flat_other (fun _ e => by cases e)]
    have e : a.bytes .stack = b.bytes .stack := C.stack
    exact ⟨C.rodata, by show F _ _ = F _ _; rw [e], C.heap, C.one, C.long, C.count, C.parts⟩
  | heap =>
    rw [P.flat_other (fun _ e => by cases e)]
    have e : a.bytes .heap = b.bytes .heap := C.heap
    exact ⟨C.rodata, C.stack, by show F _ _ = F _ _; rw [e], C.one, C.long, C.count, C.parts⟩

theorem Cut.store (C : Cut P a b) {l : Loc} {n : Nat} (n0 : 0 < n) (h : Fits b l n) (v : U64) : Cut P (a.store (P.flat l) n v) (b.store l n v) :=
  C.put (F := fun D o => storeLE64 D o v n) n0 (fun D o h => wrote_store D o n v.toNat h) h

theorem Cut.write (C : Cut P a b) {l : Loc} (x : ByteArray) (h : Fits b l x.size) :
    Cut P (a.setBytes (P.flat l).region (x.copySlice 0 (a.bytes (P.flat l).region) (P.flat l).off x.size)) (b.setBytes l.region (x.copySlice 0 (b.bytes l.region) l.off x.size)) := by
  by_cases n0 : x.size = 0
  · have self : ∀ (m : Memory) (r : RegionId), m.setBytes r (m.bytes r) = m := fun m r => by
      cases r with
      | input i =>
        simp only [Memory.setBytes, Memory.bytes]
        congr 1
        apply Array.ext (by simp)
        intro k h1 h2
        simp only [Array.getElem_modify]
        split
        · subst_vars; simp only [Array.getElem?_eq_getElem h2, Option.map_some, Option.getD_some]
        · rfl
      | _ => rfl
    rw [copy_empty _ _ _ n0, copy_empty _ _ _ n0, self, self]; exact C
  · exact C.put (F := fun D o => x.copySlice 0 D o x.size) (by omega) (fun D o h => wrote_copy x D o h) h

end

#assert_std_axioms Cut.translate Cut.grow Cut.read Cut.load Cut.store Cut.write
end SolanaLift.Layout
