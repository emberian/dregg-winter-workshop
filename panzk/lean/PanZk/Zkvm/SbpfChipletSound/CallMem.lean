-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfCallRecord
import PanZk.Zkvm.SbpfChipletSound.CallBytes
import PanZk.Zkvm.SbpfChipletSound.SysLoop

/-!
# `PanZk.Zkvm.SbpfChipletSound.CallMem`: a chunk's bytes, lane after lane

`pack_read`: the cells of a chunk (`packCells`) hold its bytes. `bytes_loop`: a run of `sbpf_rec_bytes` that
does not trap has compared the whole chunk with memory, or written it (`ChunkDone`).
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfSyscalls
open PanZk.Zkvm.SbpfCallRegions
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfWordSem

set_option autoImplicit false

/-! ## Cells -/

/-- The cells from `at_` on hold `cs`. -/
def CellsAt (mem : Heap) (at_ : Word) (cs : List Cell) : Prop :=
  ∀ (i : Nat) (c : Cell), cs[i]? = some c → mem (at_ + BitVec.ofNat 64 i) = c

theorem CellsAt.cons {mem : Heap} {at_ : Word} {c : Cell} {cs : List Cell} (h : CellsAt mem at_ (c :: cs)) :
    mem at_ = c ∧ CellsAt mem (at_ + 1#64) cs := by
  constructor
  · have := h 0 c rfl
    rwa [show at_ + BitVec.ofNat 64 0 = at_ from BitVec.add_zero at_] at this
  · intro i d hd
    have := h (i + 1) d (by simpa using hd)
    rwa [show i + 1 = 1 + i from Nat.add_comm .., BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem CellsAt.append {mem : Heap} {at_ : Word} {a b : List Cell} (h : CellsAt mem at_ (a ++ b)) :
    CellsAt mem at_ a ∧ CellsAt mem (at_ + BitVec.ofNat 64 a.length) b := by
  constructor
  · intro i c hc
    refine h i c ?_
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hc).1]; exact hc
  · intro i c hc
    have := h (a.length + i) c (by rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]; exact hc)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem byteOf_spell : ∀ (l : ByteList) (j : Nat) (b : BitVec 8), l.length ≤ 8 → l[j]? = some b → byteOf (spell l) j = b
  | [], j, _, _, h => by simp at h
  | x :: l, 0, b, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_byteOf _ _ hi, spell_cons, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
    simp [hi, show i < 64 by omega]
  | x :: l, j + 1, b, hl, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.length_cons] at hl
    have hj := (List.getElem?_eq_some_iff.1 h).1
    rw [← byteOf_spell l j b (by omega) h]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_byteOf _ _ hi, getLsbD_byteOf _ _ hi, spell_cons, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_of_ge x _ (by omega), show 8 * (j + 1) + i - 8 = 8 * j + i by omega]
    simp [show 8 * (j + 1) + i < 64 by omega, show ¬ 8 * (j + 1) + i < 8 by omega]

theorem packCells_at : ∀ (n i : Nat) (bs : ByteList), i < n →
    (packCells n bs)[i]? = some (spell ((bs.drop (16 * i)).take 8), spell ((bs.drop (16 * i + 8)).take 8))
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, bs, _ => rfl
  | n + 1, i + 1, bs, h => by
    simp only [packCells, List.getElem?_cons_succ]
    rw [packCells_at n i _ (by omega), List.drop_drop, List.drop_drop, show 16 + 16 * i = 16 * (i + 1) by omega,
      show 16 + (16 * i + 8) = 16 * (i + 1) + 8 by omega]

theorem arenaBytes_eq (mem : Heap) (base o : Word) : arenaBytes mem base o = byteOf (cellWord mem base o) (o.toNat % 8) := by
  unfold arenaBytes byteOf
  rw [bitOff_eq]

theorem pack_byte {mem : Heap} {cell : Word} {n : Nat} {bs : ByteList} (h : CellsAt mem cell (packCells n bs))
    (hn : bs.length ≤ 16 * n) (hs : bs.length < 2 ^ 62) {k : Nat} {b : BitVec 8} (hb : bs[k]? = some b) :
    arenaBytes mem cell (BitVec.ofNat 64 k) = b := by
  have hk := (List.getElem?_eq_some_iff.1 hb).1
  have hkn : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  have hc := h _ _ (packCells_at n (k / 16) bs (by omega))
  have hi : BitVec.ofNat 64 k >>> 4 = BitVec.ofNat 64 (k / 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, hkn, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega
  rw [arenaBytes_eq, cellWord, getLsbD_three, hkn, hi, hc]
  have take : ∀ m, m + k % 8 = k → byteOf (spell ((bs.drop m).take 8)) (k % 8) = b := by
    intro m hm
    refine byteOf_spell _ _ _ (List.length_take_le ..) ?_
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, hm]; exact hb
  by_cases p : k / 8 % 2 = 1
  · simp only [p, decide_true, ↓reduceIte]
    exact take _ (by omega)
  · simp only [p, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact take _ (by omega)

/-- **The cells of a chunk hold its bytes.** -/
theorem pack_read {mem : Heap} {cell : Word} {n : Nat} {bs : ByteList} (h : CellsAt mem cell (packCells n bs))
    (hn : bs.length ≤ 16 * n) (hs : bs.length < 2 ^ 62) : readBytes (arenaBytes mem cell) 0#64 bs.length = bs := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < bs.length
  · have hb : bs[k]? = some bs[k] := List.getElem?_eq_getElem hk
    rw [hb]
    simp only [readBytes, List.getElem?_map, List.getElem?_range hk, Option.map_some, BitVec.zero_add]
    rw [pack_byte h hn hs hb]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk), List.getElem?_eq_none (by rw [readBytes_length]; exact Nat.le_of_not_lt hk)]

/-! ## One lane on the bytes -/

theorem cellWord_congr {mem : Heap} {base o o' : Word} (h : o.toNat / 8 = o'.toNat / 8) :
    cellWord mem base o = cellWord mem base o' := by
  have e : o >>> 4 = o' >>> 4 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    omega
  unfold cellWord
  rw [getLsbD_three, getLsbD_three, h, e]

/-- What the lanes over `n` bytes of a chunk have done: `rd` from `d` is the record, `a` the place in RAM, or in the
read-only data at `roBase`. -/
def ChunkDone (mem : Heap) (cfg : Cfg) (roBase : Word) (ram write : Bool) (rd m m' : Bytes) (a d : Word) (n : Nat) : Prop :=
  if ram then Mapped cfg a n ∧
    if write then m' = blit m rd a d n else m' = m ∧ ∀ k < n, m (a + BitVec.ofNat 64 k) = rd (d + BitVec.ofNat 64 k)
  else m' = m ∧ ∀ k < n, arenaBytes mem roBase (a + BitVec.ofNat 64 k) = rd (d + BitVec.ofNat 64 k)

theorem blit_append (m rd : Bytes) (a d : Word) {n1 n2 : Nat} (h : a.toNat + (n1 + n2) ≤ 2 ^ 64) (h0 : 0 < n2) :
    blit (blit m rd a d n1) rd (a + BitVec.ofNat 64 n1) (d + BitVec.ofNat 64 n1) n2 = blit m rd a d (n1 + n2) := by
  funext p
  have ha := a.isLt; have hp := p.isLt
  have e1 : (p - a).toNat = (2 ^ 64 - a.toNat + p.toNat) % 2 ^ 64 := BitVec.toNat_sub ..
  have e2 : (p - (a + BitVec.ofNat 64 n1)).toNat = (2 ^ 64 - (a.toNat + n1) + p.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n1 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show a.toNat + n1 < 2 ^ 64 by omega)]
  simp only [blit, e1, e2]
  by_cases c1 : (2 ^ 64 - (a.toNat + n1) + p.toNat) % 2 ^ 64 < n2
  · have c2 : (2 ^ 64 - a.toNat + p.toNat) % 2 ^ 64 < n1 + n2 := by omega
    simp only [c1, c2, ↓reduceIte]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, e2, BitVec.toNat_add d, e1, BitVec.toNat_ofNat]
    omega
  · by_cases c3 : (2 ^ 64 - a.toNat + p.toNat) % 2 ^ 64 < n1
    · simp only [c1, c3, show (2 ^ 64 - a.toNat + p.toNat) % 2 ^ 64 < n1 + n2 by omega, ↓reduceIte]
    · simp only [c1, c3, show ¬ (2 ^ 64 - a.toNat + p.toNat) % 2 ^ 64 < n1 + n2 by omega, ↓reduceIte]

theorem ChunkDone.append {mem : Heap} {cfg : Cfg} (hf : Fits cfg) {roBase : Word} {ram write : Bool} {rd m m1 m2 : Bytes}
    {a d : Word} {n1 n2 : Nat} (h0 : 0 < n2) (h1 : ChunkDone mem cfg roBase ram write rd m m1 a d n1)
    (h2 : ChunkDone mem cfg roBase ram write rd m1 m2 (a + BitVec.ofNat 64 n1) (d + BitVec.ofNat 64 n1) n2) :
    ChunkDone mem cfg roBase ram write rd m m2 a d (n1 + n2) := by
  have step : ∀ (x : Word) (j : Nat), x + BitVec.ofNat 64 n1 + BitVec.ofNat 64 j = x + BitVec.ofNat 64 (n1 + j) :=
    fun x j => by rw [BitVec.add_assoc, BitVec.ofNat_add]
  have join : ∀ P : Nat → Prop, (∀ k < n1, P k) → (∀ k < n2, P (n1 + k)) → ∀ k < n1 + n2, P k := by
    intro P p1 p2 k hk
    by_cases h : k < n1
    · exact p1 k h
    · have := p2 (k - n1) (by omega)
      rwa [show n1 + (k - n1) = k by omega] at this
  unfold ChunkDone at *
  cases ram
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    refine ⟨h2.1.trans h1.1, join _ h1.2 fun k hk => ?_⟩
    have := h2.2 k hk
    rwa [step, step] at this
  · simp only [↓reduceIte] at h1 h2 ⊢
    have hm : Mapped cfg a (n1 + n2) := join _ h1.1 fun k hk => by have := h2.1 k hk; rwa [step] at this
    refine ⟨hm, ?_⟩
    cases write
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      obtain ⟨_, e1, h1⟩ := h1
      obtain ⟨_, e2, h2⟩ := h2
      subst e1
      refine ⟨e2, join _ h1 fun k hk => ?_⟩
      have := h2 k hk
      rwa [step, step] at this
    · simp only [↓reduceIte] at h1 h2 ⊢
      have := (ramOk_lt hf (by omega) (mapped_range hf (by omega) hm)).2
      rw [h2.2, h1.2, blit_append m rd a d (by omega) h0]

variable {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {cfg : Cfg} {m₀ : Bytes} {recBase fin : Word}

/-- `R_21` as the book holds it. -/
abbrev recBytesSrc : SemSrc := SemM.regionC rRecBytes "sbpf_rec_bytes" 1 sysCarry recBytesProg

theorem bytes_step (hb : IsRegion b recBytesSrc) (hf : Fits cfg) (hfin : IsEnd cfg fin)
    {save units a done len1 mode cell op cp roBase ret : Word} {m : Bytes}
    (hw : mode.getLsbD 1 = true → mode.getLsbD 0 = true)
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rRecBytes) save units
      [a, done, len1, mode, cell, op, cp, roBase, recBase, fin] ret)
    (hr : RamAt mem cfg m₀ recBase op m) :
    let t1 := laneT1 false a len1
    ∃ m1 op1 : _, ChunkDone mem cfg roBase (mode.getLsbD 0) (mode.getLsbD 1) (arenaBytes mem cell) m m1 a done (t1.toNat + 1) ∧
      RamAt mem cfg m₀ recBase op1 m1 ∧
      if decide ((laneRoom false a len1).toNat < len1.toNat) then
        RunsTo b mem sponge K (BitVec.ofNat 64 rRecBytes) save units
          [a + t1 + 1#64, done + t1 + 1#64, len1 + ~~~t1, mode, cell, op1, cp, roBase, recBase, fin] ret
      else
        RunsTo b mem sponge K (BitVec.ofNat 64 rRecChunk) save units
          [cell + ((done + t1) >>> 4 + 1#64), 0#64, 0#64, 0#64, 0#64, op1, cp, 0#64, recBase, fin] ret := by
  have hl := bytes_lane hb h
  unfold BytesLane at hl
  dsimp only at hl ⊢
  obtain ⟨h7, _, h8⟩ := laneT1_le false a len1
  simp only [Bool.false_eq_true, ↓reduceIte, show a + 0#64 = a from BitVec.add_zero a] at h8
  generalize laneT1 false a len1 = t1 at *
  obtain ⟨cur, hram, hro, hread, hrun⟩ := hl
  have hwin : WindowIs mem false recBase op cell fin done t1
      (splice (cellWord mem cell done) (cellWord mem cell (done + t1)) done) := by
    refine ⟨_, _, rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    intro hx
    rw [crosses_iff _ _ h7, decide_eq_true_eq] at hx
    apply cellWord_congr
    have := done.isLt
    rw [BitVec.toNat_add, BitVec.toNat_add, alignW_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  obtain ⟨lo, hi, hz, hbytes⟩ := window_ro h7 hwin
  rw [hz] at hram hread
  have hy : ∀ j ≤ t1.toNat, byteOf (turn (done - a) (splice lo hi done)) (a.toNat % 8 + j) =
      arenaBytes mem cell (done + BitVec.ofNat 64 j) := fun j hj => by
    rw [byteOf_turn (by omega)]; exact hbytes j hj
  generalize turn (done - a) (splice lo hi done) = y at *
  have ha := a.isLt
  have hlast : (a + t1).toNat = a.toNat + t1.toNat := by rw [BitVec.toNat_add]; omega
  cases hm0 : mode.getLsbD 0
  · -- The read-only data.
    have hm1 : mode.getLsbD 1 = false := by
      cases hm : mode.getLsbD 1
      · rfl
      · have := hw hm; rw [hm0] at this; exact absurd this (by decide)
    rw [hm0] at hrun hro
    refine ⟨m, _, ?_, ?_, hrun⟩
    · unfold ChunkDone
      simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      intro j hj
      have hj8 : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [arenaBytes_eq, cellWord_congr (o' := a) (by rw [hj8]; omega), ← hro rfl, hj8,
        show (a.toNat + j) % 8 = a.toNat % 8 + j by omega]
      have := congrArg (fun w => byteOf w (a.toNat % 8 + j)) (hread hm1)
      rw [want_byte _ _ _ _ h8 (by omega), ite_eq_left (by omega)] at this
      rw [← this]; exact hy j (by omega)
    · rw [show op + bitN false 1 = op from BitVec.add_zero op]; exact hr
  · rw [hm0] at hrun
    obtain ⟨key, hacc, hkey, htag⟩ := hram hm0
    cases hm1 : mode.getLsbD 1
    · -- A chunk that was read.
      have hsame := hread hm1
      rw [hsame] at hacc
      obtain ⟨r1, _, r2⟩ := oneRead hf hfin hr (a := a) (last := a + t1) ⟨key, hacc, hkey, htag⟩
      have at_ : ∀ j ≤ t1.toNat, a + BitVec.ofNat 64 j = alignW a + BitVec.ofNat 64 (a.toNat % 8 + j) := fun j hj => by
        rw [addr_split a (by omega), ite_eq_left (by omega)]
      refine ⟨m, _, ?_, r1, hrun⟩
      unfold ChunkDone
      simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rw [at_ j (by omega)]; exact (r2 _ (by omega) (by omega)).2
      · rw [at_ j (by omega), ← (r2 _ (by omega) (by omega)).1]
        have := congrArg (fun w => byteOf w (a.toNat % 8 + j)) hsame
        rw [want_byte _ _ _ _ h8 (by omega), ite_eq_left (by omega)] at this
        rw [← this]; exact hy j (by omega)
    · obtain ⟨r1, r2⟩ := store_step hf hfin hr h8 hacc hkey htag hy
      refine ⟨_, _, ?_, r1, hrun⟩
      unfold ChunkDone
      simp only [↓reduceIte]
      exact ⟨r2, trivial⟩

/-- **The loop over a chunk's bytes.** -/
theorem bytes_loop (hb : IsRegion b recBytesSrc) (hf : Fits cfg) (hfin : IsEnd cfg fin) {save units mode cell cp roBase ret : Word}
    (hw : mode.getLsbD 1 = true → mode.getLsbD 0 = true) :
    ∀ (N : Nat) {a done len1 op : Word} {m : Bytes}, len1.toNat ≤ N →
    RunsTo b mem sponge K (BitVec.ofNat 64 rRecBytes) save units
      [a, done, len1, mode, cell, op, cp, roBase, recBase, fin] ret →
    RamAt mem cfg m₀ recBase op m →
    ∃ m' op' : _, ChunkDone mem cfg roBase (mode.getLsbD 0) (mode.getLsbD 1) (arenaBytes mem cell) m m' a done (len1.toNat + 1) ∧
      RamAt mem cfg m₀ recBase op' m' ∧
      RunsTo b mem sponge K (BitVec.ofNat 64 rRecChunk) save units
        [cell + ((done + len1) >>> 4 + 1#64), 0#64, 0#64, 0#64, 0#64, op', cp, 0#64, recBase, fin] ret := by
  intro N
  induction N with
  | zero | succ N ih =>
    intro a done len1 op m hN h hr
    obtain ⟨m1, op1, hd, hr1, hrun⟩ := bytes_step hb hf hfin hw h hr
    obtain ⟨_, h6, _⟩ := laneT1_le false a len1
    by_cases hmore : (laneRoom false a len1).toNat < len1.toNat
    · have hlt : (laneT1 false a len1).toNat < len1.toNat := more_iff.1 (BitVec.lt_def.2 hmore)
      first
        | exact absurd hlt (by omega)
        | (simp only [hmore, decide_true, ↓reduceIte] at hrun
           generalize laneT1 false a len1 = t1 at *
           have hl := len1.isLt
           have e1 : (len1 + ~~~t1).toNat = len1.toNat - t1.toNat - 1 := by
             rw [BitVec.toNat_add, BitVec.toNat_not]; omega
           have e2 : ∀ x : Word, x + t1 + 1#64 = x + BitVec.ofNat 64 (t1.toNat + 1) := fun x => by
             rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
           have e3 : done + t1 + 1#64 + (len1 + ~~~t1) = done + len1 := by
             apply BitVec.eq_of_toNat_eq
             rw [BitVec.toNat_add, e1]
             simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
             omega
           obtain ⟨m', op', hd', hr', hrun'⟩ := ih (by omega) hrun hr1
           rw [e3] at hrun'
           rw [e1, e2, e2] at hd'
           have := hd.append hf (by omega) hd'
           rw [show t1.toNat + 1 + (len1.toNat - t1.toNat - 1 + 1) = len1.toNat + 1 by omega] at this
           exact ⟨m', op', this, hr', hrun'⟩)
    · have ht : laneT1 false a len1 = len1 := by
        unfold laneT1; rw [ite_eq_right (fun h => hmore (BitVec.lt_def.1 h))]
      rw [ht] at hd hrun
      simp only [hmore, decide_false, Bool.false_eq_true, ↓reduceIte] at hrun
      exact ⟨m1, op1, hd, hr1, hrun⟩

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.pack_read
  PanZk.Zkvm.SbpfChipletSound.bytes_loop
