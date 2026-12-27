-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSparseSound.Entry
import PanZk.Zkvm.SbpfSparseSound.Decode
import PanZk.Zkvm.SbpfSparseSound.Touched

/-!
# `PanZk.Zkvm.SbpfSparseSound.Program`: the opened part of a program is the statement's

`sparseLoc`: which cells of the sparse decoded table stand for which slots. `sparse_program`: when the program's digest is
the statement's, the tables the entry ran are a `ProgramPart` of it: every cell that names a region holds the decoded
slot it stands for, and the window's bytes are the statement's.
-/

namespace PanZk.Zkvm.SbpfSparseSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SbpfSparse
open PanZk.Zkvm.SbpfCallRegions
open PanZk.Zkvm.SbpfSyscalls
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfWordSem
open PanZk.Zkvm.SbpfChipletSound

set_option autoImplicit false

/-! ## The call region -/

/-- What `entryCellW` finds: the cell of an entry for the slot. -/
def EntryCell (mem : Heap) (x : In) (t p : Word) : Prop :=
  ∃ rank : Word, rank.toNat < (mem pcsCell).2.toNat ∧ (mem ((mem pcsCell).1 + rank)).1 = p ∧ t = (mem x.cfg).1 + rank

/-- The two zero tests in `entryCellW` compare the requested pc with
the indexed table read and reject a rank beyond the table. -/
theorem entryCell_of_zeros {mem : Heap} {x : In} {rank p : Word}
    (pc : (mem ((mem pcsCell).1 + rank)).1 ^^^ p = 0#64)
    (bound : maskOf (!decide (rank.toNat < (mem pcsCell).2.toNat)) = 0#64) :
    EntryCell mem x ((mem x.cfg).1 + rank) p := by
  have ok := off_of_zero bound
  simp only [Bool.not_eq_false', decide_eq_true_eq] at ok
  exact ⟨rank, ok, BitVec.xor_eq_zero_iff.mp pc, rfl⟩

theorem entryCell_rule (mem : Heap) (sponge : SpongeRel) (x : In) : CellRule mem sponge x entryCellW (EntryCell mem x) := by
  intro V g n es isReg dec pc bb h hn h1 h2 h3 hv hd
  unfold entryCellW badBit
  have hcfg : st₀.cfg.id < 18 := by decide
  have hstep : st₀.step.id < 18 := by decide
  refine (bwp_withGuard_tail (Goal := fun (w : W .u64) n' _ => n < n' ∧ w.id < n' ∧ (bb = true → EntryCell mem x (V w.id) (V pc.id))) h1 ?_)
  intro g' n0 es0 a0 _
  simp only [sem_pure_bind]
  refine (SemBWP.of_semWP (wp_addKW (a := st₀.cfg) (by omega))).step ?_; intro q1 n1 _ _ ⟨a1, b1, _, v1⟩
  refine (bwp_consReadW (p := q1.toConsPtr) b1).step ?_; intro ⟨tape, j1⟩ n2 _ _ ⟨a2, b2, _, v2, _⟩
  dsimp only at b2 v2 ⊢
  refine (SemBWP.of_semWP (wp_shrW (a := st₀.step) (by omega))).step ?_; intro q3 n3 _ _ ⟨a3, b3, _, v3⟩
  refine (SemBWP.of_semWP (wp_addW (a := tape) (b := q3) (by omega) (by omega))).step ?_; intro q4 n4 _ _ ⟨a4, b4, _, v4⟩
  refine (bwp_consReadW (p := q4.toConsPtr) b4).step ?_; intro ⟨rank, j2⟩ n5 _ _ ⟨a5, b5, _, v5, _⟩
  dsimp only at b5 v5 ⊢
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro q6 n6 _ _ ⟨a6, b6, _, v6⟩
  refine (bwp_consReadW (p := q6.toConsPtr) b6).step ?_; intro ⟨pcs, m⟩ n7 _ _ ⟨a7, b7, b7', v7, _⟩
  dsimp only at b7 b7' v7 ⊢
  refine (SemBWP.of_semWP (wp_addW (a := pcs) (b := rank) (by omega) (by omega))).step ?_; intro q8 n8 _ _ ⟨a8, b8, _, v8⟩
  refine (bwp_consReadW (p := q8.toConsPtr) b8).step ?_; intro ⟨pcT, j3⟩ n9 _ _ ⟨a9, b9, _, v9, _⟩
  dsimp only at b9 v9 ⊢
  refine (SemBWP.of_semWP (wp_xorW (a := pcT) (b := pc) (by omega) (by omega))).step ?_; intro z1 n10 _ _ ⟨a10, b10, _, v10⟩
  refine (SemBWP.of_semWP (wp_ltW (a := rank) (b := m) (by omega) (by omega))).step ?_; intro q11 n11 _ _ ⟨a11, b11, _, v11⟩
  refine (SemBWP.of_semWP (wp_notW (a := q11) (by omega))).step ?_; intro z2 n12 _ _ ⟨a12, b12, _, v12⟩
  refine (SemBWP.of_semWP (wp_requireZerosW (xs := [z1, ⟨z2.id⟩]) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with e | e <;> subst e <;> (try dsimp only) <;> omega))).step ?_
  intro _ n13 _ _ ⟨a13, _, hz⟩
  refine (SemBWP.of_semWP (wp_addW (a := dec) (b := rank) (by omega) (by omega))).weaken ?_; intro w n14 _ _ ⟨a14, b14, _, v14⟩
  refine ⟨by omega, b14, fun hb => ?_⟩
  have hg : (true && (V isReg.id).getLsbD 0) = true := by rw [hv, hb]; rfl
  have hz := hz hg
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hz
  obtain ⟨y1, y2⟩ := hz
  obtain ⟨p1, p2⟩ := v7 hg
  rw [show V q6.toConsPtr.id = pcsCell from v6] at p1 p2
  rw [v10, (v9 hg).1, show V q8.toConsPtr.id = _ from v8, p1] at y1
  rw [show V (⟨z2.id⟩ : W .u64).id = _ from v12, v11, not_mask, p2] at y2
  rw [v14, hd]
  exact entryCell_of_zeros (rank := V rank.id) y1 y2

/-! ## The book's regions -/

theorem sparse_checks : checkBookCosts sparseCallBook = true ∧ checkUniqueRegionIds sparseCallBook = true := by
  refine ⟨by decide +kernel, by decide +kernel⟩

theorem sparse_region {s : SemSrc} (h : s ∈ sparseCallBook.srcs) : IsRegion sparseCallBook s := isRegion_of_mem sparse_checks.2 h

private theorem at_ {s : SemSrc} (i : Nat) (h : sparseCallBook.srcs[i]? = some s) : IsRegion sparseCallBook s :=
  sparse_region (List.mem_of_getElem? h)

instance : ExecBook sparseCallBook where
  callName := "sbpf_sparse_call"
  cellOf := entryCellW
  Target := EntryCell
  rule := entryCell_rule
  alu := at_ 1 rfl
  shift := at_ 2 rfl
  call := at_ 3 rfl
  mul := at_ 4 rfl
  mem := at_ 5 rfl
  branch := at_ 8 rfl
  div := at_ 11 rfl
  endian := at_ 12 rfl
  split := at_ 13 rfl
  rodata := at_ 14 rfl
  sys := fun _ h => sparse_region (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
  recs := fun _ h => sparse_region (List.mem_append_left _ (List.mem_append_right _ h))
  none := by decide +kernel

/-! ## A decoded slot under another successor -/

/-- The low halves of two words agree. -/
theorem low_bits {d d' : Word} (h : (d ^^^ d') <<< 32 = 0#64) {k : Nat} (hk : k < 32) : d.getLsbD k = d'.getLsbD k := by
  have := congrArg (fun v : Word => v.getLsbD (32 + k)) h
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, BitVec.getLsbD_zero, show 32 + k < 64 by omega, show ¬ 32 + k < 32 by omega,
    decide_true, decide_false, Bool.not_false, Bool.true_and, show 32 + k - 32 = k by omega] at this
  revert this
  cases d.getLsbD k <;> cases d'.getLsbD k <;> decide

theorem low_field {d d' : Word} (h : (d ^^^ d') <<< 32 = 0#64) {s : Nat} {m : Word} (hs : s ≤ 10) (hm : m.toNat < 32) :
    d >>> s &&& m = d' >>> s &&& m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
  by_cases hi : i < 5
  · rw [low_bits h (by omega)]
  · have : m.getLsbD i = false := by
      rw [← BitVec.testBit_toNat]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (n := 2) (by decide) (show 5 ≤ i by omega)))
    rw [this, Bool.and_false, Bool.and_false]

/-- The control word of slot `raw`. -/
abbrev ctlWord (ver : Version) (raw : Word) : Word :=
  routeD (BitVec.ofNat 64 (ctlOf ver.toWord.toNat (raw &&& 0xFF#64).toNat)) raw

/-- The control word of an instruction's slot is its kind's. -/
theorem ctlWord_kind {ver : Version} {raw : Word} {k : Kind} (hk : kindOf ver (fields raw).opc = some k) (hc : k.check ver = true)
    (one : k = .call → (fields raw).src = 1) : ctlWord ver raw = k.ctl ver := by
  obtain ⟨hs, _⟩ := ctlOf_kind ver (fields_opc_lt raw)
  unfold ctlWord
  rw [opc_low, (hs k hk).1]
  have hchk := hc
  unfold Kind.check at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have b42 : (k.ctl ver).getLsbD 42 = (k.asks ver).srcOne := by rw [← hchk.1.1]; rfl
  unfold routeD
  dsimp only
  by_cases hcall : k = .call
  · rw [(src_bits raw (k := 1) (by decide)).2 (one hcall)]; simp
  · rw [b42, show (k.asks ver).srcOne = false by cases k <;> first | rfl | exact absurd rfl hcall]; rfl

theorem ctlWord_sys {ver : Version} {raw : Word} (hk : kindOf ver (fields raw).opc = some .call) (h1 : (fields raw).src ≠ 1)
    (h0 : (fields raw).src = 0 ∨ !ver.staticSyscalls) : ctlWord ver raw = BitVec.ofNat 64 ctlSys := by
  obtain ⟨hs, _⟩ := ctlOf_kind ver (fields_opc_lt raw)
  obtain ⟨hc, hchk⟩ := hs _ hk
  unfold ctlWord
  rw [opc_low, hc]
  unfold Kind.check at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have b42 : (Kind.call.ctl ver).getLsbD 42 = (Kind.call.asks ver).srcOne := by rw [← hchk.1.1]; rfl
  have b45 : (Kind.call.ctl ver).getLsbD 45 = (Kind.call.asks ver).srcSys := by rw [← hchk.1.1]; rfl
  have n1 : ¬ raw >>> 12 &&& 15#64 = 1#64 := fun h => h1 ((src_bits raw (k := 1) (by decide)).1 h)
  unfold routeD
  dsimp only
  rw [ite_eq_left]
  simp only [n1, decide_false, Bool.not_false, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨b42, h0.imp (src_bits raw (k := 0) (by decide)).2 fun h => b45.trans h⟩

/-- **A decoded cell with another successor.** `d'` is the cell of a table that starts at cell `0`, so its successor is a slot's
number; `d` is it but for the successor, which stands for that slot. -/
theorem slotIs_move {ver : Version} {raw raw2 i n d d' imm : Word} {loc : Loc} (h : SlotIs ver raw raw2 i n (.whole 0#64) d' imm)
    (hlow : (d ^^^ d') <<< 32 = 0#64)
    (hhi : if (ctlWord ver raw).getLsbD 41 then (d ^^^ d') >>> 32 = 0#64 else ∀ t, d' >>> 32 = t → t < n → loc.At (d >>> 32) t) :
    SlotIs ver raw raw2 i n loc d imm := by
  have at0 : ∀ {t : Word}, (Loc.whole 0#64).At (d' >>> 32) t → d' >>> 32 = t := fun h => by
    have h : d' >>> 32 = 0#64 + _ := h
    rwa [BitVec.zero_add] at h
  cases h with
  | sys kind src route region hash next succ =>
    rw [ctlWord_sys kind src route, show (BitVec.ofNat 64 ctlSys).getLsbD 41 = false by decide, ite_eq_right (by decide)] at hhi
    exact .sys kind src route ((low_field hlow (by decide) (by decide)).trans region) hash next (hhi _ (at0 succ) next)
  | insn k kind check f region imm_eq one =>
    rw [ctlWord_kind kind check one] at hhi
    refine .insn k kind check ?_ ((low_field hlow (by decide) (by decide)).trans region) imm_eq one
    have off0 : (asks (k.ctl ver)).hOff = false → ∀ t, d' >>> 32 = t → t < n → loc.At (d >>> 32) t := fun ho => by
      rwa [show (k.ctl ver).getLsbD 41 = false from ho, ite_eq_right (by decide)] at hhi
    exact
      { flag := fun j h1 h2 => (low_bits hlow h2).trans (f.flag j h1 h2)
        bit0 := (low_bits hlow (by decide)).trans f.bit0
        region := (low_field hlow (by decide) (by decide)).trans f.region
        a := by rw [low_field hlow (by decide) (by decide)]; exact f.a
        y := by rw [low_field hlow (by decide) (by decide)]; exact f.y
        dst := f.dst, src := f.src, next := f.next, next2 := f.next2, jump := f.jump, one := f.one, below := f.below
        immReg := f.immReg, lddw := f.lddw
        succ := fun ho hj => off0 ho _ (at0 (f.succ ho hj)) (f.jump hj)
        fall := fun ho hj hn => off0 ho _ (at0 (f.fall ho hj hn)) (by
          cases hl : (asks (k.ctl ver)).iLddw with
          | true => exact f.next2 hl hn
          | false => exact f.next hn)
        off := fun ho => by
          rw [show (k.ctl ver).getLsbD 41 = true from ho, ite_eq_left rfl] at hhi
          have e : d = d' := by
            rw [← BitVec.xor_eq_zero_iff]
            apply BitVec.eq_of_getLsbD_eq
            intro j hj
            by_cases h32 : j < 32
            · have := congrArg (fun v : Word => v.getLsbD (32 + j)) hlow
              simpa only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, show 32 + j < 64 by omega, show ¬ 32 + j < 32 by omega,
                show 32 + j - 32 = j by omega, decide_true, decide_false, Bool.not_false, Bool.true_and] using this
            · have := congrArg (fun v : Word => v.getLsbD (j - 32)) hhi
              simpa only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, show 32 + (j - 32) = j by omega] using this
          rw [e]; exact f.off ho }

/-! ## Leaves -/

/-- A payload's slots, by the number of a slot in the table of payloads. -/
theorem codeAt_leaf {mem : Heap} {pays : Word} {st : Stmt} {r i s : Nat} (h : payAt mem (pays + BitVec.ofNat 64 (4 * r)) = codeLeaf st i)
    (hr : r < 2 ^ 40) (hs : s < 8) : codeAt mem pays (BitVec.ofNat 64 (8 * r + s)) = st.code.getD (8 * i + s) 0#64 := by
  have hb : (BitVec.ofNat 64 (8 * r + s)).getLsbD 0 = decide (s % 2 = 1) := by
    rw [← BitVec.testBit_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.testBit_zero]
    congr 1; apply propext; omega
  have hsh : pays + BitVec.ofNat 64 (8 * r + s) >>> 1 = pays + BitVec.ofNat 64 (4 * r) + BitVec.ofNat 64 (s / 2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]; omega
  unfold codeAt
  rw [hb, hsh]
  unfold payAt payloadOf codeLeaf at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨h0, h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases this with e | e | e | e | e | e | e | e <;> subst e
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

theorem placeOf_nat {row pc : Word} (h : row.toNat < 2 ^ 31) : placeOf row pc = BitVec.ofNat 64 (8 * row.toNat + pc.toNat % 8) := by
  unfold placeOf
  have h7 : (pc &&& 7#64).toNat = pc.toNat % 8 := by rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 3
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, shl_nat (k := 3) (by omega), h7, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := 8 * row.toNat + pc.toNat % 8) (by omega)]
  have key := Nat.two_pow_add_eq_or_of_lt (i := 3) (b := pc.toNat % 8) (by omega) row.toNat
  have e0 : (row.toNat * 2 ^ 3) ^^^ (pc.toNat % 8) = (row.toNat * 2 ^ 3) ||| (pc.toNat % 8) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_or]
    by_cases hi : i < 3
    · have : (row.toNat * 2 ^ 3).testBit i = false := by
        rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬ 3 ≤ i by omega]
      rw [this]; simp
    · have : (pc.toNat % 8).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show _ < 2 ^ 3 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [this]; simp
  rw [e0, Nat.mul_comm row.toNat, ← key]

/-! ## The table's cells -/

/-- Which cells of the sparse table stand for which slots. -/
def sparseLoc (mem : Heap) : Loc where
  dec := (mem 10#64).2
  At c p := c.toNat < 2 ^ 32 ∧ ((mem c).1 >>> 1 &&& 31#64 = 31#64 ∨ ∃ k : Word, k.toNat < (mem 23#64).2.toNat ∧ c = (mem 10#64).2 + k ∧
    (mem ((mem 23#64).1 + k)).1 = p ∧
    EntryOk mem (mem 23#64).2 (mem 23#64).1 (mem 25#64).1 (mem 2#64).1 (mem 12#64).2 (mem 10#64).2 (mem 1#64).2 (mem 25#64).2
      (mem 26#64).1 k)

/-- The seed block of a statement and what its digest binds of the header. -/
structure SeedIs (mem : Heap) (st : Stmt) : Prop where
  codeTag : (mem 26#64).1 = codeTag st
  ver : (mem 0#64).2 = st.ver.toWord
  slots : (mem 1#64).2 = st.numSlots
  entry : (mem 1#64).1 = st.entry
  roLen : (mem 3#64).1 = st.roLen
  text : (mem 18#64).1 = st.textVaddr
  roVaddr : (mem 18#64).2 = st.roVaddr
  gaps : (mem 19#64).1 = st.gapsW
  roTag : (mem 26#64).2 = roTag st

theorem codeDepth_le {st : Stmt} (h : st.code.length < 2 ^ 64) : codeDepth st ≤ 61 := depthOf_le (by omega)
theorem roDepth_le {st : Stmt} (h : st.ro.length < 2 ^ 64) : roDepth st ≤ 58 := depthOf_le (by omega)

theorem codeTag_nat {st : Stmt} (h : st.code.length < 2 ^ 64) : (codeTag st).toNat = 2 * 2 ^ codeDepth st := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) (codeDepth_le h)
  unfold codeTag
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem roTag_nat {st : Stmt} (h : st.ro.length < 2 ^ 64) : (roTag st).toNat = 3 * 2 ^ roDepth st := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) (roDepth_le h)
  unfold roTag
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem seedIs_of {mem : Heap} {st : Stmt} (sized : st.Sized) (hok : SparseHeader mem) (h : seedAt mem = sparseSeed st) : SeedIs mem st := by
  unfold seedAt sparseSeed at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := h
  have hs : (mem 26#64).2.toNat < 2 ^ 31 := hok.small _ (by simp)
  have hg := hok.gaps
  have hp := Nat.pow_le_pow_right (n := 2) (by decide) (roDepth_le sized.ro)
  have hg' : st.gapsW.toNat < 2 := by unfold Stmt.gapsW; split <;> decide
  have h8 := congrArg BitVec.toNat h8
  rw [BitVec.toNat_add, BitVec.toNat_add, shl_nat (by omega), shl_nat (by rw [roTag_nat sized.ro]; omega), roTag_nat sized.ro] at h8
  refine ⟨h1, h2, h3, h4, h5, h6, h7, BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq ?_⟩
  rw [roTag_nat sized.ro]; omega

section
variable {mem : Heap} {sponge : SpongeRel} {H : Dig → Dig → Dig} {st : Stmt} {K : Nat}

/-- What an entry's row and place give: the slot's word, and the next slot's where the instruction takes two. -/
theorem entry_words (sized : st.Sized) (hok : SparseHeader mem) (hs : SeedIs mem st)
    (hleaf : ∀ j < (mem 25#64).2.toNat, ∀ i < 2 ^ codeDepth st, (mem ((mem 25#64).1 + BitVec.ofNat 64 j)).1.toNat = 2 * 2 ^ codeDepth st + i →
      payAt mem ((mem 2#64).1 + BitVec.ofNat 64 (4 * j)) = codeLeaf st i) {k : Word}
    (he : EntryOk mem (mem 23#64).2 (mem 23#64).1 (mem 25#64).1 (mem 2#64).1 (mem 12#64).2 (mem 10#64).2 (mem 1#64).2 (mem 25#64).2
      (mem 26#64).1 k) :
    let e := mem ((mem 23#64).1 + k)
    let raw := codeAt mem (mem 2#64).1 (placeOf e.2 e.1)
    raw = st.codeWord e.1 ∧ ((routeD (mem ((mem 12#64).2 + (raw &&& 0xFF#64))).1 raw).getLsbD 34 = true → e.1 + 1#64 < st.numSlots →
      codeAt mem (mem 2#64).1 (placeOf e.2 e.1 + 1#64) = st.codeWord (e.1 + 1#64)) := by
  have hc := he.cell
  dsimp only at hc ⊢
  obtain ⟨_, _, h2⟩ := hc
  have hrow := he.row
  have hpc := he.pc
  have hlf := he.leaf
  generalize (mem ((mem 23#64).1 + k)).1 = pc at *
  generalize (mem ((mem 23#64).1 + k)).2 = row at *
  have hn : (mem 1#64).2.toNat < 2 ^ 31 := hok.small _ (by simp)
  have hN : (mem 25#64).2.toNat < 2 ^ 31 := hok.small _ (by simp)
  have hT : (mem 26#64).1.toNat < 2 ^ 31 := hok.small _ (by simp)
  have hlen : (mem 1#64).2.toNat = st.code.length := by
    rw [hs.slots, Stmt.numSlots, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sized.code]
  have hd : (st.code.length + 7) / 8 ≤ 2 ^ codeDepth st := le_depthOf _
  have ht : (mem 26#64).1.toNat = 2 * 2 ^ codeDepth st := by rw [hs.codeTag, codeTag_nat sized.code]
  -- A row whose number is the leaf of slot `p`.
  have leaf : ∀ {r p : Word}, r.toNat < (mem 25#64).2.toNat → p.toNat < st.code.length → (mem ((mem 25#64).1 + r)).1 = (mem 26#64).1 + p >>> 3 →
      payAt mem ((mem 2#64).1 + BitVec.ofNat 64 (4 * r.toNat)) = codeLeaf st (p.toNat / 8) := by
    intro r p hr hp hh
    refine hleaf r.toNat hr _ (by omega) ?_
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hh, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← ht]
    omega
  have l0 := leaf hrow (by omega) hlf
  have hplace := placeOf_nat (row := row) (pc := pc) (by omega)
  have w0 : codeAt mem (mem 2#64).1 (placeOf row pc) = st.codeWord pc := by
    rw [hplace, codeAt_leaf l0 (by omega) (by omega)]
    unfold Stmt.codeWord
    rw [show 8 * (pc.toNat / 8) + pc.toNat % 8 = pc.toNat by omega]
  refine ⟨w0, fun h34 hp1 => ?_⟩
  have hp1 : (pc + 1#64).toNat < st.numSlots.toNat := hp1
  rw [← hs.slots, hlen] at hp1
  have e1 : (pc + 1#64).toNat = pc.toNat + 1 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨g1, g2⟩ := h2 h34
  have hnat : placeOf row pc + 1#64 = BitVec.ofNat 64 (8 * row.toNat + pc.toNat % 8 + 1) := by
    rw [hplace, BitVec.ofNat_add (8 * row.toNat + pc.toNat % 8)]
  rw [hnat] at g1 g2 ⊢
  by_cases h7 : pc.toNat % 8 < 7
  · rw [show 8 * row.toNat + pc.toNat % 8 + 1 = 8 * row.toNat + (pc.toNat % 8 + 1) by omega, codeAt_leaf l0 (by omega) (by omega)]
    unfold Stmt.codeWord
    rw [e1, show 8 * (pc.toNat / 8) + (pc.toNat % 8 + 1) = pc.toNat + 1 by omega]
  · have hr1 : (BitVec.ofNat 64 (8 * row.toNat + pc.toNat % 8 + 1) >>> 3).toNat = row.toNat + 1 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]; omega
    have l1 := leaf (p := pc + 1#64) g2 hp1 g1
    rw [hr1] at l1
    rw [show 8 * row.toNat + pc.toNat % 8 + 1 = 8 * (row.toNat + 1) + 0 by omega, codeAt_leaf l1 (by omega) (by omega)]
    unfold Stmt.codeWord
    rw [show 8 * ((pc + 1#64).toNat / 8) + 0 = (pc + 1#64).toNat by omega]

/-- The region of the cell `(62, _)`. -/
theorem region_trap {w : Word} (h : w = 62#64) : w >>> 1 &&& 31#64 = 31#64 := by rw [h]; decide

/-- **The decoded table is the program's.** -/
theorem sparse_decoded (sized : st.Sized) (hok : SparseHeader mem) (hs : SeedIs mem st)
    (hleaf : ∀ j < (mem 25#64).2.toNat, ∀ i < 2 ^ codeDepth st, (mem ((mem 25#64).1 + BitVec.ofNat 64 j)).1.toNat = 2 * 2 ^ codeDepth st + i →
      payAt mem ((mem 2#64).1 + BitVec.ofNat 64 (4 * j)) = codeLeaf st i)
    {q1 q3 : Word} (rT : RunsTo sparseCallBook mem sponge K (BitVec.ofNat 64 rOpTab) 0#64 (mem 0#64).2 [(mem 12#64).2] q1)
    (rD : RunsTo sparseCallBook mem sponge K (BitVec.ofNat 64 rDecode) 0#64 (mem 23#64).2
      [(mem 23#64).1, (mem 25#64).1, (mem 2#64).1, (mem 12#64).2, (mem 10#64).2, (mem 1#64).2, (mem 25#64).2, (mem 26#64).1] q3) :
    (sparseLoc mem).At ((mem 10#64).2 + (mem 28#64).2) st.entry ∧
      ∀ cfg : Cfg, cfg.ver = st.ver → cfg.numSlots = st.numSlots → Decoded sparseCallBook mem cfg st.codeWord (sparseLoc mem) := by
  have hdec : (mem 10#64).2.toNat < 2 ^ 31 := hok.small _ (by simp)
  have hm : (mem 23#64).2.toNat < 2 ^ 31 := hok.small _ (by simp)
  have hstart := hok.start
  have all := fun i hi => entries_all (at_ 9 rfl) rD (by omega) i hi
  -- The cell of entry `k` stands for its slot.
  have entryAt : ∀ {k : Word}, k.toNat < (mem 23#64).2.toNat → (sparseLoc mem).At ((mem 10#64).2 + k) (mem ((mem 23#64).1 + k)).1 := by
    intro k hk
    refine ⟨by rw [BitVec.toNat_add]; omega, ?_⟩
    rcases all k hk with h | h
    · exact .inl (region_trap h)
    · exact .inr ⟨k, hk, rfl, rfl, h⟩
  have ho : ∀ j : Word, j.toNat < 256 → (mem ((mem 12#64).2 + j)).1 = BitVec.ofNat 64 (ctlOf st.ver.toWord.toNat j.toNat) := by
    intro j hj
    rw [← hs.ver]
    exact opTab_all (at_ 10 rfl) rT hok.ver j hj
  have hop : ∀ raw : Word, (raw &&& 0xFF#64).toNat < 256 := fun raw => by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  refine ⟨by rw [← hs.entry, ← hok.entryAt]; exact entryAt hstart, fun cfg hv hn => ⟨?_, ?_, ?_⟩⟩
  · rintro c p ⟨_, ha⟩ hp hr
    rcases ha with h | ⟨k, hk, rfl, rfl, he⟩
    · exact absurd h hr
    obtain ⟨g1, g2⟩ := entry_words sized hok hs hleaf he
    have hc := he.cell
    dsimp only at hc g1 g2
    obtain ⟨⟨hlow, hhi⟩, himm, _⟩ := hc
    rw [ho _ (hop _)] at hlow hhi himm g2
    rw [g1] at hlow hhi himm g2
    refine ⟨_, fun hkind hp1 => g2 ?_ (by rwa [hn] at hp1), ?_⟩
    · rw [hv] at hkind
      have hck := ((ctlOf_kind st.ver (fields_opc_lt (st.codeWord (mem ((mem 23#64).1 + k)).1))).1 _ hkind).2
      rw [show routeD _ _ = _ from ctlWord_kind hkind hck (fun h => nomatch h)]
      cases st.ver <;> decide
    · rw [himm, hv, hn, ← hs.slots]
      generalize hw : slotD _ _ _ _ _ _ = want at hlow hhi ⊢
      have hpn : (mem ((mem 23#64).1 + k)).1 < (mem 1#64).2 := he.pc
      have hreg : want.1 >>> 1 &&& 31#64 ≠ 31#64 := by rw [← low_field hlow (by decide) (by decide)]; exact hr
      have hn31 : (mem 1#64).2.toNat < 2 ^ 31 := hok.small _ (by simp)
      refine slotIs_move (slot_is (dec := 0#64) (by simp only [BitVec.toNat_ofNat]; omega) hpn (Prod.ext_iff.2 ⟨by rw [hw], by rw [hw]⟩) hreg) hlow ?_
      split
      · rename_i h41; rw [ite_eq_left h41] at hhi; exact hhi
      · rename_i h41
        rw [ite_eq_right h41] at hhi
        intro t ht _
        rcases hhi with ⟨h1, h2⟩ | h
        · have e : (mem ((mem 10#64).2 + k)).1 >>> 32 = (mem 10#64).2 + ((mem ((mem 10#64).2 + k)).1 >>> 32 - (mem 10#64).2) := by
            rw [BitVec.add_comm (mem 10#64).2 (_ - _), BitVec.sub_add_cancel]
          have := entryAt h2
          rw [← e, h1, ht] at this
          exact this
        · rw [h]
          exact ⟨by decide, .inl (region_trap hok.trap)⟩
  · rintro c p ⟨_, ha⟩ hp hr _
    rcases ha with h | ⟨k, hk, rfl, rfl, he⟩
    · exact absurd h hr
    rcases he.after with h | ⟨h1, h2⟩
    · refine ⟨?_, .inl (region_trap h)⟩
      rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    · have := entryAt h2
      rw [h1, ← BitVec.add_assoc] at this
      exact this
  · rintro x t p hx ⟨rank, h1, h2, rfl⟩ _
    rw [hx, ← h2]
    exact entryAt h1

/-! ## The window -/

/-- A list of bytes packs as its first `16 n` do. -/
theorem packCells_take : ∀ (n : Nat) (bs : ByteList), packCells n (bs.take (16 * n)) = packCells n bs
  | 0, _ => rfl
  | n + 1, bs => by
    simp only [packCells]
    rw [List.take_take, List.drop_take, List.drop_take, List.take_take, show min 8 (16 * (n + 1)) = 8 by omega,
      show min 8 (16 * (n + 1) - 8) = 8 by omega, show 16 * (n + 1) - 16 = 16 * n by omega, packCells_take n]

/-- **The window's bytes are the program's.** -/
theorem sparse_bytes (sized : st.Sized) (hok : SparseHeader mem) (hs : SeedIs mem st)
    (hleaf : ∀ j < (mem 25#64).2.toNat, ∀ i < 2 ^ roDepth st, (mem ((mem 25#64).1 + BitVec.ofNat 64 j)).1.toNat = 3 * 2 ^ roDepth st + i →
      payAt mem ((mem 2#64).1 + BitVec.ofNat 64 (4 * j)) = roLeaf st i)
    (hrows : ∀ j, (mem 27#64).1.toNat < j → j < (mem 25#64).2.toNat →
      (mem ((mem 25#64).1 + BitVec.ofNat 64 j)).1 = (mem ((mem 25#64).1 + BitVec.ofNat 64 (j - 1))).1 + 1#64) :
    64 * (mem 27#64).2.toNat + (mem 28#64).1.toNat ≤ st.ro.length ∧ ∀ k < (mem 28#64).1.toNat, ∀ hk : 64 * (mem 27#64).2.toNat + k < st.ro.length,
      arenaBytes mem ((mem 2#64).1 + (mem 27#64).1 <<< 2) (BitVec.ofNat 64 k) = st.ro[64 * (mem 27#64).2.toNat + k] := by
  have b1 : (mem 27#64).1.toNat < 2 ^ 31 := hok.small _ (by simp)
  have b2 : (mem 27#64).2.toNat < 2 ^ 31 := hok.small _ (by simp)
  have b3 : (mem 28#64).1.toNat < 2 ^ 31 := hok.small _ (by simp)
  have b4 : (mem 25#64).2.toNat < 2 ^ 31 := hok.small _ (by simp)
  have b5 : (mem 26#64).2.toNat < 2 ^ 31 := hok.small _ (by simp)
  have hrl : (mem 3#64).1.toNat = st.ro.length := by rw [hs.roLen, Stmt.roLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sized.ro]
  have w1 := hok.winIn
  have w2 := hok.winRows
  rw [BitVec.toNat_add, shl_nat (by omega), hrl] at w1
  rw [BitVec.toNat_add, shl_nat (by omega), shl_nat (by omega)] at w2
  have hin : 64 * (mem 27#64).2.toNat + (mem 28#64).1.toNat ≤ st.ro.length := by omega
  refine ⟨hin, fun k hk hk' => ?_⟩
  have hhead := hok.winHead (fun e => by rw [e] at hk; exact absurd hk (Nat.not_lt_zero _))
  generalize hR : (mem 27#64).1 = roRow at *
  generalize hF : (mem 27#64).2 = first at *
  generalize hW : (mem 28#64).1 = winLen at *
  have hd : (st.ro.length + 63) / 64 ≤ 2 ^ roDepth st := le_depthOf _
  have ht : (mem 26#64).2.toNat = 3 * 2 ^ roDepth st := by rw [hs.roTag, roTag_nat sized.ro]
  -- Row `q` of the window is leaf `first + q`.
  have hnum : ∀ q, 64 * q < winLen.toNat → (mem ((mem 25#64).1 + BitVec.ofNat 64 (roRow.toNat + q))).1 = (mem 26#64).2 + BitVec.ofNat 64 (first.toNat + q) := by
    intro q
    induction q with
    | zero => intro _; rw [Nat.add_zero, Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hhead
    | succ q ih =>
      intro hq
      rw [hrows _ (by omega) (by omega), show roRow.toNat + (q + 1) - 1 = roRow.toNat + q by omega, ih (by omega), BitVec.add_assoc]
      congr 1
      rw [show first.toNat + (q + 1) = first.toNat + q + 1 by omega, BitVec.ofNat_add (first.toNat + q)]
  have hpay : ∀ q, 64 * q < winLen.toNat → payAt mem ((mem 2#64).1 + BitVec.ofNat 64 (4 * (roRow.toNat + q))) = roLeaf st (first.toNat + q) := by
    intro q hq
    refine hleaf _ (by omega) _ (by omega) ?_
    rw [hnum q hq, BitVec.toNat_add, ht, BitVec.toNat_ofNat]; omega
  let bs : ByteList := st.ro.drop (64 * first.toNat)
  let W := (winLen.toNat + 63) / 64
  have hcells : CellsAt mem ((mem 2#64).1 + roRow <<< 2) (packCells (4 * W) (bs.take (16 * (4 * W)))) := by
    rw [packCells_take]
    intro i c hc
    have hi : i < 4 * W := by
      have := (List.getElem?_eq_some_iff.1 hc).1
      rwa [packCells_length] at this
    rw [packCells_at _ _ _ hi, Option.some.injEq] at hc
    have hq : 64 * (i / 4) < winLen.toNat := by
      have : i < 4 * ((winLen.toNat + 63) / 64) := hi
      omega
    have hp := hpay (i / 4) hq
    have ha : (mem 2#64).1 + roRow <<< 2 + BitVec.ofNat 64 i = (mem 2#64).1 + BitVec.ofNat 64 (4 * (roRow.toNat + i / 4)) + BitVec.ofNat 64 (i % 4) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, shl_nat (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hl : ∀ r < 4, (packCells 4 (st.ro.drop (64 * (first.toNat + i / 4)))).getD r (0#64, 0#64) =
        (spell ((bs.drop (16 * (4 * (i / 4) + r))).take 8), spell ((bs.drop (16 * (4 * (i / 4) + r) + 8)).take 8)) := by
      intro r hr
      rw [List.getD_eq_getElem?_getD, packCells_at 4 r _ hr, Option.getD_some, List.drop_drop, List.drop_drop]
      show _ = (spell (((st.ro.drop (64 * first.toNat)).drop _).take 8), spell (((st.ro.drop (64 * first.toNat)).drop _).take 8))
      rw [List.drop_drop, List.drop_drop]
      rw [show 64 * (first.toNat + i / 4) + 16 * r = 64 * first.toNat + 16 * (4 * (i / 4) + r) by omega,
        show 64 * (first.toNat + i / 4) + (16 * r + 8) = 64 * first.toNat + (16 * (4 * (i / 4) + r) + 8) by omega]
    rw [ha, ← hc]
    unfold payAt roLeaf payloadOf at hp
    simp only [Prod.mk.injEq] at hp
    obtain ⟨⟨p0, p1, p2, p3⟩, p4, p5, p6, p7⟩ := hp
    have hr : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hr with e | e | e | e
    · rw [e, show i = 4 * (i / 4) + 0 by omega, show (4 * (i / 4) + 0) / 4 = i / 4 by omega, ← hl 0 (by decide)]; exact Prod.ext p0 p1
    · rw [e]; conv => rhs; rw [show i = 4 * (i / 4) + 1 by omega]
      rw [← hl 1 (by decide)]; exact Prod.ext p2 p3
    · rw [e]; conv => rhs; rw [show i = 4 * (i / 4) + 2 by omega]
      rw [← hl 2 (by decide)]; exact Prod.ext p4 p5
    · rw [e]; conv => rhs; rw [show i = 4 * (i / 4) + 3 by omega]
      rw [← hl 3 (by decide)]; exact Prod.ext p6 p7
  refine pack_byte hcells (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) ?_
  rw [List.getElem?_take, ite_eq_left (by show k < 16 * (4 * ((winLen.toNat + 63) / 64)); omega), List.getElem?_drop]
  exact List.getElem?_eq_getElem hk'

/-- **The program part.** -/
theorem sparse_program (hH : IsHash H sponge) (sized : st.Sized) {bs : List Payload} (hno : ¬ Clash H sponge bs)
    (hbs : ∀ x ∈ progBlocks st H, x ∈ bs) (hok : SparseHeader mem)
    {q1 q2 q3 : Word} (rT : RunsTo sparseCallBook mem sponge K (BitVec.ofNat 64 rOpTab) 0#64 (mem 0#64).2 [(mem 12#64).2] q1)
    (rO : RunsTo sparseCallBook mem sponge K (BitVec.ofNat 64 rOpen) 1#64 (mem 25#64).2 [(mem 25#64).1, (mem 2#64).1, (mem 27#64).1, 1#64] q2)
    (rD : RunsTo sparseCallBook mem sponge K (BitVec.ofNat 64 rDecode) 0#64 (mem 23#64).2
      [(mem 23#64).1, (mem 25#64).1, (mem 2#64).1, (mem 12#64).2, (mem 10#64).2, (mem 1#64).2, (mem 25#64).2, (mem 26#64).1] q3)
    (qS : Queried H sponge (seedAt mem)) (qT : Queried H sponge (payAt mem (mem 2#64).1))
    (qP : Queried H sponge (H (seedAt mem).1 (seedAt mem).2, H (payAt mem (mem 2#64).1).1 (payAt mem (mem 2#64).1).2))
    (h : progAt H mem = sparseProgDigest st H) :
    SeedIs mem st ∧ ProgramPart sparseCallBook mem st ((mem 10#64).2 + (mem 28#64).2) ((mem 2#64).1 + (mem 27#64).1 <<< 2) (mem 28#64).1
      ((mem 18#64).2 + (mem 27#64).2 <<< 6) := by
  obtain ⟨e1, e2⟩ := eq_of_no_clash hno qP (hbs _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) h
  obtain ⟨s1, s2⟩ := eq_of_no_clash hno (a := (seedAt mem).1) (b := (seedAt mem).2) qS (hbs _ (List.mem_append_left _ List.mem_cons_self)) e1
  obtain ⟨t1, t2⟩ := eq_of_no_clash hno (a := (payAt mem (mem 2#64).1).1) (b := (payAt mem (mem 2#64).1).2) qT
    (hbs _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))) e2
  have hs := seedIs_of sized hok (Prod.ext s1 s2)
  have hN : (mem 25#64).2.toNat < 2 ^ 31 := hok.small _ (by simp)
  obtain ⟨hopen, hrows⟩ := open_all hH (at_ 23 rfl) rO hok.root hok.rows hN
  obtain ⟨l1, l2⟩ := opened_leaves hno hbs hopen (by
    show payAt mem ((mem 2#64).1 + BitVec.ofNat 64 (4 * 0)) = _
    rw [show (mem 2#64).1 + BitVec.ofNat 64 (4 * 0) = (mem 2#64).1 from BitVec.add_zero _]
    exact Prod.ext t1 t2)
  obtain ⟨hstart, hdecoded⟩ := sparse_decoded sized hok hs l1 rT rD
  obtain ⟨b1, b2⟩ := sparse_bytes sized hok hs l2 hrows
  have hlen : (mem 1#64).2.toNat = st.code.length := by
    rw [hs.slots, Stmt.numSlots, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sized.code]
  have hrl : (mem 3#64).1.toNat = st.ro.length := by rw [hs.roLen, Stmt.roLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sized.ro]
  have hn : (mem 1#64).2.toNat < 2 ^ 31 := hok.small _ (by simp)
  have hf : (mem 27#64).2.toNat < 2 ^ 31 := hok.small _ (by simp)
  have hoff : (mem 27#64).2 <<< 6 = BitVec.ofNat 64 (64 * (mem 27#64).2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [shl_nat (by omega), BitVec.toNat_ofNat]; omega
  refine ⟨hs, { slots := hs.slots, short := by omega, entry := by rw [← hs.entry, ← hlen]; exact hok.entry, text := hs.text, gaps := hs.gaps
                fits := ?_, window := ⟨64 * (mem 27#64).2.toNat, by rw [hs.roVaddr, hoff], b1⟩, bytes := fun ro hro k hk => ?_
                table := ⟨sparseLoc mem, rfl, hstart, fun c p h _ => h.1, hdecoded⟩ }⟩
  · have h1 := hok.ro
    have h2 := hok.roEnd
    rw [BitVec.toNat_add, hrl] at h2
    rw [hs.roVaddr] at h1 h2
    have h3 : (mem 3#64).1.toNat < 2 ^ 31 := hok.small _ (by simp)
    omega
  · show ro ((mem 18#64).2 + (mem 27#64).2 <<< 6 + BitVec.ofNat 64 k) = arenaBytes mem _ ((mem 18#64).2 + (mem 27#64).2 <<< 6 + BitVec.ofNat 64 k - ((mem 18#64).2 + (mem 27#64).2 <<< 6))
    rw [BitVec.add_comm ((mem 18#64).2 + (mem 27#64).2 <<< 6) (BitVec.ofNat 64 k), BitVec.add_sub_cancel, b2 k hk (by omega),
      ← hro (64 * (mem 27#64).2.toNat + k) (by omega)]
    congr 1
    rw [BitVec.add_comm, BitVec.add_assoc, hoff, ← BitVec.ofNat_add, hs.roVaddr]

end

end PanZk.Zkvm.SbpfSparseSound

#assert_std_axioms
  PanZk.Zkvm.SbpfSparseSound.entryCell_rule
  PanZk.Zkvm.SbpfSparseSound.slotIs_move
  PanZk.Zkvm.SbpfSparseSound.sparse_decoded
  PanZk.Zkvm.SbpfSparseSound.sparse_bytes
  PanZk.Zkvm.SbpfSparseSound.sparse_program
