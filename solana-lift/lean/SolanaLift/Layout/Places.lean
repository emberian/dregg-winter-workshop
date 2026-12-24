-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Cut
import SolanaLift.Path.ReadBack

/-!
# Where each account lies in the regions that Solana hands over

`serialize_places`: of the regions that the serializer makes today, for any instruction whose accounts are there, repeated ones among them. Each account that is named for the first time has two: the bytes up to the end of its
header, which are of a buffer without the accounts' data, and its data, by itself, which may grow by 10,240 bytes and be written if the program may change it. `Placed` says where both begin, there and in the one
buffer. `cut_start`: these regions are the one buffer, cut (`Cut`).
-/

namespace SolanaLift.Layout
open Svm SolanaLift.Refine SolanaLift.Path

set_option autoImplicit false

variable (t : TxnCtx) (instr : InstrInfo)

/-- The account in place `j` is named here for the first time. -/
abbrev Fresh (j : Nat) : Prop := Serialize.duplicateOf instr.accounts j (instr.accounts.getD j default) = none

/-- Where its record begins in the one buffer. -/
def near (j : Nat) : Nat := (legacyPre t instr j).size

/-- Where its record begins in the buffer that has no account's data. -/
def compact : Nat → Nat
  | 0 => 8
  | j + 1 => compact j + if (Serialize.duplicateOf instr.accounts j (instr.accounts.getD j default)).isNone then 104 else 8

/-- What the loader notes of where an account is. -/
def noted (j : Nat) (region : Option Nat) : AccMeta :=
  { originalDataLen := (acctOf t instr j).data.size, vmAddr := inputRegionStart.toNat + near t instr j, vmKeyAddr := inputRegionStart.toNat + near t instr j + 8, vmOwnerAddr := inputRegionStart.toNat + near t instr j + 40, vmLamportsAddr := inputRegionStart.toNat + near t instr j + 72, vmDataAddr := inputRegionStart.toNat + near t instr j + 88, regionIdx := region }

/-- The regions `m` and `m + 1` are the header of the account in place `j`, with what comes before it, and its data. -/
structure Placed (regions : Array RegionDesc) (j m : Nat) (h d : RegionDesc) : Prop where
  head : regions[m]? = some h
  data : regions[m + 1]? = some d
  headBuf : h.direct = false ∧ h.account = none ∧ h.writable = true
  headAt : h.bufOff ≤ compact instr j ∧ h.bufOff + h.regionSz = compact instr j + 88 ∧ h.vaddrOffset + h.regionSz = near t instr j + 88
  dataOf : d.direct = true ∧ d.account = some j ∧ d.writable = canChange t instr j
  dataAt : d.vaddrOffset = near t instr j + 88 ∧ d.regionSz = (acctOf t instr j).data.size ∧ d.addressSpaceReserved = (acctOf t instr j).data.size + 10240

/-- The descriptors that the loop has made when it comes to place `i`, and those that there are in the end. -/
structure Table (i : Nat) (regions : Array RegionDesc) (metas : Array AccMeta) : Prop where
  size : metas.size = instr.accounts.size
  placed : ∀ j, j < i → Fresh instr j → ∃ m h d, Placed t instr regions j m h d ∧ metas.getD j default = noted t instr j (some m)
  again : ∀ j f, j < i → Serialize.duplicateOf instr.accounts j (instr.accounts.getD j default) = some f → metas.getD j default = metas.getD f default
  of_ : ∀ (k : Nat) (d : RegionDesc), regions[k]? = some d → (d.direct = false ∧ d.account = none ∧ d.writable = true ∧ d.bufOff % 8 = d.vaddrOffset % 8 ∧ d.addressSpaceReserved = d.regionSz) ∨
    ∃ j m h, j < i ∧ Fresh instr j ∧ k = m + 1 ∧ Placed t instr regions j m h d ∧ d.vaddrOffset % 8 = 0
  one : ∀ (k k' : Nat) (d d' : RegionDesc) (j : Nat), regions[k]? = some d → regions[k']? = some d' → d.account = some j → d'.account = some j → k = k'
  apart : ∀ (k k' : Nat) (d d' : RegionDesc), k < k' → regions[k]? = some d → regions[k']? = some d' → d.direct = false → d'.direct = false → d.bufOff + d.regionSz ≤ d'.bufOff

/-- The state of the serializer when it comes to place `i`. -/
structure Coming (i : Nat) (st : Serialize.St × Array AccMeta × Array Nat) : Prop where
  good : Good t instr st.1 (legacyPre t instr i)
  buf : st.1.buf.size = compact instr i
  table : Table t instr i st.1.regions st.2.1
  host : st.1.regionStart % 8 = st.1.regionsEnd % 8
  behind : ∀ (k : Nat) (d : RegionDesc), st.1.regions[k]? = some d → d.direct = false → d.bufOff + d.regionSz ≤ st.1.regionStart
  round : st.1.buf.size % 8 = 0 ∧ near t instr i % 8 = 0

section
variable {t : TxnCtx} {instr : InstrInfo}

theorem Placed.push {regions : Array RegionDesc} {j m : Nat} {h d : RegionDesc} (p : Placed t instr regions j m h d) (x : RegionDesc) : Placed t instr (regions.push x) j m h d := by
  have a := (Array.getElem?_eq_some_iff.1 p.head).1
  have b := (Array.getElem?_eq_some_iff.1 p.data).1
  exact { p with head := by rw [Array.getElem?_push_lt a]; exact (Array.getElem?_eq_getElem a).symm.trans p.head, data := by rw [Array.getElem?_push_lt b]; exact (Array.getElem?_eq_getElem b).symm.trans p.data }

theorem get_push {regions : Array RegionDesc} {x d : RegionDesc} {k : Nat} (h : (regions.push x)[k]? = some d) : regions[k]? = some d ∨ (k = regions.size ∧ x = d) := by
  rw [Array.getElem?_push] at h
  split at h
  · exact .inr ⟨‹_›, Option.some.inj h⟩
  · exact .inl h

/-- One more region of the buffer. -/
theorem Table.buffer {i : Nat} {regions : Array RegionDesc} {metas : Array AccMeta} (T : Table t instr i regions metas) {x : RegionDesc} (h : x.direct = false ∧ x.account = none ∧ x.writable = true ∧ x.bufOff % 8 = x.vaddrOffset % 8 ∧ x.addressSpaceReserved = x.regionSz)
    (b : ∀ (k : Nat) (d : RegionDesc), regions[k]? = some d → d.direct = false → d.bufOff + d.regionSz ≤ x.bufOff) : Table t instr i (regions.push x) metas := by
  refine ⟨T.size, fun j hj f => ?_, T.again, fun k d hd => ?_, fun k k' d d' j hk hk' e e' => ?_, fun k k' d d' lt hk hk' e e' => ?_⟩
  · obtain ⟨m, a, c, p, q⟩ := T.placed j hj f
    exact ⟨m, a, c, p.push x, q⟩
  · rcases get_push hd with hd | ⟨-, rfl⟩
    · rcases T.of_ k d hd with g | ⟨j, m, a, h1, h2, h3, h4, h5⟩
      · exact .inl g
      · exact .inr ⟨j, m, a, h1, h2, h3, h4.push x, h5⟩
    · exact .inl h
  · rcases get_push hk with hk | ⟨-, rfl⟩
    · rcases get_push hk' with hk' | ⟨-, rfl⟩
      · exact T.one k k' d d' j hk hk' e e'
      · rw [h.2.1] at e'; cases e'
    · rw [h.2.1] at e; cases e
  · rcases get_push hk' with hk' | ⟨rfl, rfl⟩
    · rcases get_push hk with hk | ⟨rfl, rfl⟩
      · exact T.apart k k' d d' lt hk hk' e e'
      · have := (Array.getElem?_eq_some_iff.1 hk').1; omega
    · rcases get_push hk with hk | ⟨rfl, rfl⟩
      · exact b k d hk e
      · omega

theorem near_succ_fresh {i : Nat} (hi : i < instr.accounts.size) (f : Fresh instr i) (res : Resolves t instr) :
    ∃ H R : ByteArray, H.size = 88 ∧ R.size = 8 ∧ legacyPre t instr (i + 1) = legacyPre t instr i ++ H ++ (acctOf t instr i).data ++ Bytes.zeros (10240 + (Bytes.alignUp (acctOf t instr i).data.size 8 - (acctOf t instr i).data.size)) ++ R := by
  obtain ⟨ha, hk⟩ := res i hi f
  obtain ⟨acc, ha⟩ := Option.isSome_iff_exists.1 ha
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  have e : acctOf t instr i = acc := by simp only [acctOf, idxOf, ha, Option.getD_some]
  refine ⟨_, _, AlignedRecord.header_size (instr.accounts.getD i default).isSigner (instr.accounts.getD i default).isWritable acc.executable k acc.owner acc.lamports acc.data.size, u64le_size (2 ^ 64 - 1), ?_⟩
  rw [legacyPre_succ, e]
  simp only [legacyRecord, f, ha, hk, Option.getD_some, ByteArray.append_assoc]
  rfl

theorem near_next {i : Nat} (hi : i < instr.accounts.size) (f : Fresh instr i) (res : Resolves t instr) :
    near t instr (i + 1) = near t instr i + 88 + (acctOf t instr i).data.size + (10240 + (Bytes.alignUp (acctOf t instr i).data.size 8 - (acctOf t instr i).data.size)) + 8 := by
  obtain ⟨H, R, h, r, e⟩ := near_succ_fresh hi f res
  unfold near
  rw [e]
  simp only [ByteArray.size_append, h, r, zeros_size]

theorem near_again {i f : Nat} (h : Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = some f) : near t instr (i + 1) = near t instr i + 8 := by
  unfold near
  rw [legacyPre_succ, ByteArray.size_append]
  congr 1
  simp only [legacyRecord, h, ByteArray.size_append, zeros_size]
  rfl

theorem coming_again {i : Nat} (hi : i < instr.accounts.size) {s : Serialize.St} {metas : Array AccMeta} {pre : Array Nat} (inv : Coming t instr i (s, metas, pre)) {first : Nat}
    (hdu : Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = some first) :
    Coming t instr (i + 1) (s.push (ByteArray.mk #[UInt8.ofNat first] ++ Bytes.zeros (AlignedRecord.duplicateSize - 1)), metas.set! i (metas.getD first default), pre) := by
  obtain ⟨g, b, T, h, bh, r⟩ := inv
  dsimp only at g b T h bh r
  obtain ⟨hfi, -, hff⟩ := duplicateOf_first instr.accounts i first hdu
  have hms : i < metas.size := by rw [T.size]; exact hi
  have rec_ : legacyRecord t instr i = ByteArray.mk #[UInt8.ofNat first] ++ Bytes.zeros (AlignedRecord.duplicateSize - 1) := by simp only [legacyRecord, hdu]
  have sz : (ByteArray.mk #[UInt8.ofNat first] ++ Bytes.zeros (AlignedRecord.duplicateSize - 1)).size = 8 := by simp only [ByteArray.size_append, zeros_size]; rfl
  refine ⟨by rw [legacyPre_succ, rec_]; exact g.push _, ?_, ?_, h, bh, ?_⟩
  · show (s.buf ++ _).size = _
    rw [ByteArray.size_append, sz, b, compact, hdu]; rfl
  · refine ⟨by simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact T.size, fun j hj f => ?_, fun j f hj e => ?_, fun k d hd => ?_, T.one, T.apart⟩
    · have ne : i ≠ j := fun e => by subst e; cases hdu.symm.trans f
      obtain ⟨m, a, d, p, q⟩ := T.placed j (by omega) f
      exact ⟨m, a, d, p, by rw [getD_set' _ _ _ _ _ hms, ite_eq_right ne]; exact q⟩
    · rw [getD_set' _ _ _ _ _ hms, getD_set' _ _ _ _ _ hms]
      by_cases c : i = j
      · subst c
        rw [hdu] at e; cases e
        rw [ite_eq_left rfl, ite_eq_right (by omega)]
      · have := (duplicateOf_first instr.accounts j f e).1
        rw [ite_eq_right c, ite_eq_right (by omega)]
        exact T.again j f (by omega) e
    · rcases T.of_ k d hd with g | ⟨j, m, a, h1, h2⟩
      · exact .inl g
      · exact .inr ⟨j, m, a, by omega, h2⟩
  · refine ⟨?_, by rw [near_again hdu]; have := r.2; omega⟩
    show (s.buf ++ _).size % 8 = 0
    rw [ByteArray.size_append, sz]; have := r.1; omega

theorem coming_fresh {i : Nat} (hi : i < instr.accounts.size) (res : Resolves t instr) {s : Serialize.St} {metas : Array AccMeta} {pre : Array Nat} (inv : Coming t instr i (s, metas, pre)) (f : Fresh instr i)
    {acc : Account} (ha : t.accounts[(instr.accounts.getD i default).indexInTxn]? = some acc) {H R : ByteArray} (hH : H.size = 88) (hR : R.size = 8) (pre' : Array Nat)
    (hL : legacyPre t instr (i + 1) = legacyPre t instr i ++ H ++ acc.data ++ Bytes.zeros (maxPermittedDataIncrease + (Bytes.alignUp acc.data.size bpfAlignOfU128 - acc.data.size)) ++ R) :
    Coming t instr (i + 1) ((mappedAcc (s.push H) i acc.data (t.canDataBeChanged instr i).isOk).push R, metas.set! i (noted t instr i (some s.regions.size)), pre') := by
  obtain ⟨g, b, T, h, bh, r⟩ := inv
  dsimp only at g b T h bh r
  have hacc := instrAccount_of hi ha
  have ea : acctOf t instr i = acc := by simp only [acctOf, idxOf, ha, Option.getD_some]
  have hms : i < metas.size := by rw [T.size]; exact hi
  have gp := g.pos
  have gs := g.start
  have nn : (legacyPre t instr i).size = near t instr i := rfl
  have nx := near_next hi f res
  rw [ea] at nx
  obtain ⟨pl, ple⟩ := alignPad_lt acc.data.size
  have up : Bytes.alignUp acc.data.size 8 % 8 = 0 := by unfold Bytes.alignUp; omega
  have hb : (s.push H).buf.size = s.buf.size + 88 := by show (s.buf ++ H).size = _; rw [ByteArray.size_append, hH]
  -- The two regions.
  let M : RegionDesc := { bufOff := s.regionStart, regionSz := (s.push H).buf.size - s.regionStart, addressSpaceReserved := (s.push H).buf.size - s.regionStart, writable := true, vaddrOffset := s.regionsEnd, account := none, direct := false }
  let D : RegionDesc := { bufOff := (s.push H).buf.size - (acc.data.size + 10240), regionSz := acc.data.size, addressSpaceReserved := acc.data.size + 10240, writable := (t.canDataBeChanged instr i).isOk, vaddrOffset := ((s.push H).pushRegion s.regionStart ((s.push H).buf.size - s.regionStart) ((s.push H).buf.size - s.regionStart) true none false).regionsEnd, account := some i, direct := true }
  have hregs : ((mappedAcc (s.push H) i acc.data (t.canDataBeChanged instr i).isOk).push R).regions = (s.regions.push M).push D := rfl
  have hDv : D.vaddrOffset = near t instr i + 88 := by
    show (Serialize.St.pushRegion _ _ _ _ _ _ _).regionsEnd = _
    rw [regionsEnd_pushRegion]
    show s.regionsEnd + ((s.push H).buf.size - s.regionStart) = _
    omega
  have hbuf : ((mappedAcc (s.push H) i acc.data (t.canDataBeChanged instr i).isOk).push R).buf.size = s.buf.size + 104 := by
    show ((s.push H).buf ++ Bytes.zeros 8 ++ R).size = _
    simp only [ByteArray.size_append, zeros_size, hR, hb]
  have hstart : ((mappedAcc (s.push H) i acc.data (t.canDataBeChanged instr i).isOk).push R).regionStart = s.buf.size + 88 + (8 - (Bytes.alignUp acc.data.size 8 - acc.data.size)) := by
    show (s.push H).buf.size + _ = _; rw [hb]
  have hend : ((mappedAcc (s.push H) i acc.data (t.canDataBeChanged instr i).isOk).push R).regionsEnd = near t instr i + 88 + (acc.data.size + 10240) := by
    rw [St.regionsEnd_push, mappedAcc_regionsEnd]
    show s.regionsEnd + ((s.push H).buf.size - s.regionStart) + _ = _
    omega
  have pM : (s.regions.push M).size = s.regions.size + 1 := Array.size_push _
  have placed : Placed t instr ((s.regions.push M).push D) i s.regions.size M D := by
    refine ⟨?_, ?_, ⟨rfl, rfl, rfl⟩, ⟨?_, ?_, ?_⟩, ⟨rfl, rfl, rfl⟩, ⟨hDv, by rw [ea], by rw [ea]⟩⟩
    · rw [Array.getElem?_push_lt (by rw [pM]; omega)]; simp
    · rw [← pM]; exact Array.getElem?_push_size ..
    · show s.regionStart ≤ _; rw [← b]; exact gs
    · show s.regionStart + ((s.push H).buf.size - s.regionStart) = _; rw [← b]; omega
    · show s.regionsEnd + ((s.push H).buf.size - s.regionStart) = _; omega
  have T1 := T.buffer (x := M) ⟨rfl, rfl, rfl, h, rfl⟩ bh
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL]; exact g.acct H R hacc _
  · rw [hbuf, b, compact, f]; rfl
  · dsimp only
    rw [hregs]
    refine ⟨by simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact T.size, fun j hj f' => ?_, fun j e hj hd => ?_, fun k d hd => ?_, fun k k' d d' j hk hk' e e' => ?_, fun k k' d d' lt hk hk' e e' => ?_⟩
    · rw [getD_set' _ _ _ _ _ hms]
      by_cases c : i = j
      · subst c; exact ⟨_, _, _, placed, by rw [ite_eq_left rfl]⟩
      · obtain ⟨m, a, d, p, q⟩ := T1.placed j (by omega) f'
        exact ⟨m, a, d, p.push _, by rw [ite_eq_right c]; exact q⟩
    · have ne : i ≠ j := fun c => by subst c; cases hd.symm.trans f
      have := (duplicateOf_first instr.accounts j e hd).1
      rw [getD_set' _ _ _ _ _ hms, getD_set' _ _ _ _ _ hms, ite_eq_right ne, ite_eq_right (by omega)]
      exact T.again j e (by omega) hd
    · rcases get_push hd with hd | ⟨rfl, rfl⟩
      · rcases T1.of_ k d hd with g | ⟨j, m, a, h1, h2, h3, h4, h5⟩
        · exact .inl g
        · exact .inr ⟨j, m, a, by omega, h2, h3, h4.push _, h5⟩
      · exact .inr ⟨i, _, _, by omega, f, pM, placed, by rw [hDv]; have := r.2; omega⟩
    · have old : ∀ {k : Nat} {d : RegionDesc}, (s.regions.push M)[k]? = some d → d.account = some i → False := fun {k d} hk e => by
        rcases T1.of_ k d hk with g | ⟨j', m, a, h1, h2, h3, h4, h5⟩
        · rw [g.2.1] at e; cases e
        · rw [h4.dataOf.2.1] at e; cases e; omega
      rcases get_push hk with hk | ⟨rfl, rfl⟩
      · rcases get_push hk' with hk' | ⟨rfl, rfl⟩
        · exact T1.one k k' d d' j hk hk' e e'
        · cases e'; exact (old hk e).elim
      · rcases get_push hk' with hk' | ⟨rfl, rfl⟩
        · cases e; exact (old hk' e').elim
        · rfl
    · rcases get_push hk' with hk' | ⟨rfl, rfl⟩
      · rcases get_push hk with hk | ⟨rfl, rfl⟩
        · exact T1.apart k k' d d' lt hk hk' e e'
        · cases e
      · cases e'
  · dsimp only
    rw [hstart, hend]; have := r.1; have := r.2; omega
  · intro k d hd e
    dsimp only at hd ⊢
    rw [hregs] at hd
    rw [hstart]
    rcases get_push hd with hd | ⟨rfl, rfl⟩
    · rcases get_push hd with hd | ⟨rfl, rfl⟩
      · have := bh k d hd e; omega
      · show s.regionStart + ((s.push H).buf.size - s.regionStart) ≤ _; omega
    · cases e
  · dsimp only
    rw [hbuf]
    refine ⟨by have := r.1; omega, by have := r.2; omega⟩

theorem coming_start (hn : instr.accounts.size ≤ maxInstrAccounts) : Coming t instr 0 (Serialize.St.push {} (Bytes.u64le instr.accounts.size), Array.replicate instr.accounts.size {}, Array.replicate instr.accounts.size 0) := by
  have e : legacyPre t instr 0 = ByteArray.empty ++ Bytes.u64le instr.accounts.size := by simp only [legacyPre, legacyRecords, ByteArray.append_empty, ByteArray.empty_append]
  have s : (ByteArray.empty ++ Bytes.u64le instr.accounts.size).size = 8 := by rw [ByteArray.empty_append, u64le_size]
  refine ⟨by rw [e]; exact (Good.init t instr).push _, s, ⟨by simp, fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ hj => absurd hj (Nat.not_lt_zero j), fun k d hd => ?_, fun k k' d d' j hd => ?_, fun k k' d d' _ hd => ?_⟩, rfl, fun k d hd => ?_, ?_⟩
  all_goals try (have hd : (#[] : Array RegionDesc)[k]? = some d := hd; simp at hd)
  exact ⟨by show (ByteArray.empty ++ _).size % 8 = 0; rw [s], by unfold near; rw [e, s]⟩

/-- **The regions of today's input.** -/
theorem serialize_places (cfg : SerializeCfg) (hv : cfg.vasAdjust = true) (hd : cfg.directMapping = true) (pk : Pubkey) (count : instr.accounts.size ≤ maxInstrAccounts) (prog : t.programKey? instr = some pk)
    (res : Resolves t instr) : ∃ sr, serializeParameters cfg t instr false = .ok sr ∧ Table t instr instr.accounts.size sr.regions sr.metas ∧ compact instr instr.accounts.size ≤ sr.buffer.size := by
  simp only [serializeParameters, Serialize.run, prog, Nat.not_lt.2 count, ite_false]
  unfold Serialize.writeParameters
  simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and, writeAccount_mapped cfg hv hd]
  refine forIn_range_bind (Coming t instr) _ _ _ _ _ ?_ (coming_start count) ?_
  · rintro i ⟨s, metas, pre⟩ hi inv
    cases hdu : Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) with
    | some first => exact ⟨_, rfl, coming_again hi inv hdu⟩
    | none =>
      obtain ⟨ha, hk⟩ := res i hi hdu
      obtain ⟨acc, ha⟩ := Option.isSome_iff_exists.1 ha
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
      simp only [ha, hk]
      have hrec : legacyPre t instr (i + 1) = legacyPre t instr i ++ AlignedRecord.header (instr.accounts.getD i default).isSigner (instr.accounts.getD i default).isWritable acc.executable k acc.owner acc.lamports acc.data.size ++
          acc.data ++ Bytes.zeros (maxPermittedDataIncrease + (Bytes.alignUp acc.data.size bpfAlignOfU128 - acc.data.size)) ++ Bytes.u64le (2 ^ 64 - 1) := by
        rw [legacyPre_succ]
        simp only [legacyRecord, hdu, ha, hk, Option.getD_some, ByteArray.append_assoc]
      have key := coming_fresh hi res inv hdu ha (AlignedRecord.header_size (instr.accounts.getD i default).isSigner (instr.accounts.getD i default).isWritable acc.executable k acc.owner acc.lamports acc.data.size)
        (u64le_size (2 ^ 64 - 1)) (pre.set! i acc.data.size) hrec
      have va : s.vaddr = inputRegionStart.toNat + near t instr i := vaddr_good inv.good
      have ea : acctOf t instr i = acc := by simp only [acctOf, idxOf, ha, Option.getD_some]
      have me : noted t instr i (some s.regions.size) = { originalDataLen := acc.data.size, vmAddr := s.vaddr, vmKeyAddr := s.vaddr + AlignedRecord.keyOff, vmOwnerAddr := s.vaddr + AlignedRecord.ownerOff, vmLamportsAddr := s.vaddr + AlignedRecord.lamportsOff, vmDataAddr := s.vaddr + AlignedRecord.dataOff, regionIdx := some s.regions.size } := by
        unfold noted; rw [va, ea]
      rw [me] at key
      exact ⟨_, rfl, key⟩
  · rintro ⟨s, metas, pre⟩ ⟨g, b, T, h, bh, r⟩
    dsimp only at g b T h bh r
    have close : ∀ (s₂ : Serialize.St), s₂.regions = s.regions → s₂.regionStart = s.regionStart → s.buf.size ≤ s₂.buf.size →
        Table t instr instr.accounts.size (s₂.pushRegion s₂.regionStart (s₂.buf.size - s₂.regionStart) (s₂.buf.size - s₂.regionStart) true none false).regions metas ∧ compact instr instr.accounts.size ≤ s₂.buf.size := fun s₂ h1 h2 h3 => by
      have e : s₂.regionsEnd = s.regionsEnd := by unfold Serialize.St.regionsEnd; rw [h1]
      rw [pushRegion_regions, h1]
      exact ⟨T.buffer ⟨rfl, rfl, rfl, by show s₂.regionStart % 8 = s₂.regionsEnd % 8; rw [h2, e]; exact h, rfl⟩ fun k d hd e' => by show _ ≤ s₂.regionStart; rw [h2]; exact bh k d hd e', by rw [← b]; exact h3⟩
    by_cases hp : cfg.directAccountPointers = true
    · simp only [hp, ite_true]
      refine forIn_range_bind (fun _ (s' : Serialize.St) => s'.regions = s.regions ∧ s'.regionStart = s.regionStart ∧ s.buf.size ≤ s'.buf.size) _ _ _ _ _ ?_ ?_ ?_
      · rintro i s' hi ⟨r1, r2, r3⟩
        exact ⟨_, rfl, r1, r2, Nat.le_trans r3 (by show _ ≤ (s'.buf ++ _).size; rw [ByteArray.size_append]; omega)⟩
      · refine ⟨rfl, rfl, ?_⟩
        show _ ≤ (s.buf ++ _ ++ _ ++ _ ++ _).size
        simp only [ByteArray.size_append]; omega
      · rintro s₂ ⟨r1, r2, r3⟩
        exact ⟨_, rfl, close s₂ r1 r2 r3⟩
    · simp only [hp]
      refine ⟨_, rfl, close _ rfl rfl ?_⟩
      show _ ≤ (s.buf ++ _ ++ _ ++ _).size
      simp only [ByteArray.size_append]; omega

/-! ## The regions are the buffer, cut -/

/-- The places of a serialization's regions. -/
def planOf (rs : Array RegionDesc) (c : Chained rs) (ne : 0 < rs.size) : Plan where
  n := rs.size
  at_ i := (rs[i]?.map (·.vaddrOffset)).getD 0
  room i := (rs[i]?.map (·.addressSpaceReserved)).getD 0
  some_ := ne
  first := by simp only [Array.getElem?_eq_getElem ne, Option.map_some, Option.getD_some]; exact (c.zero ne).1
  next i h := by simp only [Array.getElem?_eq_getElem h, Array.getElem?_eq_getElem (show i < rs.size by omega), Option.map_some, Option.getD_some]; exact c.next i h

theorem pre_prefix {i n : Nat} (h : i ≤ n) : ∃ x, legacyPre t instr n = legacyPre t instr i ++ x := by
  induction n with
  | zero => obtain rfl : i = 0 := by omega
            exact ⟨.empty, by simp⟩
  | succ n ih =>
    by_cases e : i = n + 1
    · subst e; exact ⟨.empty, by simp⟩
    · obtain ⟨x, hx⟩ := ih (by omega)
      exact ⟨x ++ legacyRecord t instr n, by rw [legacyPre_succ, hx, ByteArray.append_assoc]⟩

theorem buf_prefix (cfg : SerializeCfg) (pk : Pubkey) {i : Nat} (h : i ≤ instr.accounts.size) : ∃ x, legacyBuf cfg t instr pk = legacyPre t instr i ++ x := by
  obtain ⟨x, hx⟩ := pre_prefix (t := t) h
  refine ⟨x ++ (Bytes.u64le instr.data.size ++ instr.data ++ pk.bytes ++ legacyTail cfg.directAccountPointers t instr), ?_⟩
  rw [← ByteArray.append_assoc, ← hx]
  simp only [legacyBuf, legacyPre, ByteArray.append_assoc]

/-- Past an account's data the buffer has zeros, as far as it may grow. -/
theorem buf_zero (cfg : SerializeCfg) (pk : Pubkey) (res : Resolves t instr) {j : Nat} (hj : j < instr.accounts.size) (f : Fresh instr j) {k : Nat} (h1 : (acctOf t instr j).data.size ≤ k)
    (h2 : k < (acctOf t instr j).data.size + 10240) : (legacyBuf cfg t instr pk).get! (near t instr j + 88 + k) = 0 := by
  obtain ⟨x, hx⟩ := buf_prefix (t := t) cfg pk (i := j + 1) hj
  obtain ⟨H, R, hH, hR, e⟩ := near_succ_fresh hj f res
  have nj : (legacyPre t instr j).size = near t instr j := rfl
  rw [hx, e, get!_append, ite_eq_left (by simp only [ByteArray.size_append, zeros_size]; omega), get!_append, ite_eq_left (by simp only [ByteArray.size_append, zeros_size]; omega),
    get!_append, ite_eq_right (by simp only [ByteArray.size_append]; omega), zeros_get]

/-- **Today's regions are the older buffer, cut.** -/
theorem cut_start {cfg : SerializeCfg} {pk : Pubkey} (res : Resolves t instr) {S : Shape} (hS : S.size = (legacyBuf cfg t instr pk).size) {sr : Serialized} (ok : MappedOk t instr (legacyBuf cfg t instr pk) S sr)
    (T : Table t instr instr.accounts.size sr.regions sr.metas) {a b : Memory} (h1 : a.rodata = b.rodata) (h2 : a.stack = b.stack) (h3 : a.heap = b.heap) (ha : a.input = #[wholeInput (legacyBuf cfg t instr pk)])
    (hb : b.input = sr.inputRegions t instr) : Cut (planOf sr.regions ok.chained ok.nonempty) a b := by
  have ab : a.bytes (.input 0) = legacyBuf cfg t instr pk := by simp [Memory.bytes, ha, wholeInput]
  have en : (planOf sr.regions ok.chained ok.nonempty).end_ = (legacyBuf cfg t instr pk).size := by
    have ne := ok.nonempty
    have hl : sr.regions.size - 1 < sr.regions.size := by omega
    have g := ok.regs _ hl
    have s := congrArg (fun x : Array RegionShape => x[x.size - 1]?) ok.shapes
    simp only [Array.size_map, Array.getElem?_map, Array.getElem?_eq_getElem hl, Option.map_some, Shape.mapped, Array.size_push, Nat.add_sub_cancel, Array.getElem?_push_size, Option.some.injEq, descShape, RegionShape.mk.injEq] at s
    have f := g.seg.fits
    rw [g.size] at f
    have rs : sr.regions[sr.regions.size - 1].addressSpaceReserved = sr.regions[sr.regions.size - 1].regionSz := by
      rcases T.of_ _ _ (Array.getElem?_eq_getElem hl) with x | ⟨j, m, h, hj, fj, e, p, -⟩
      · exact x.2.2.2.2
      · exfalso
        have w := s.2.1
        have := p.dataAt
        obtain ⟨x, hx⟩ := buf_prefix (t := t) cfg pk (i := j + 1) hj
        have := congrArg ByteArray.size hx
        rw [ByteArray.size_append] at this
        have nn : (legacyPre t instr (j + 1)).size = near t instr (j + 1) := rfl
        have := near_next hj fj res
        omega
    unfold Plan.end_
    simp only [planOf, Array.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]
    rw [rs]; omega
  refine ⟨h1, h2, h3, ?_, by rw [ab, en], by rw [hb]; simp [planOf, Serialized.inputRegions], fun i r hr => ?_⟩
  · rw [ab, ha]; simp only [Plan.whole, wholeInput, en]
  · rw [hb] at hr
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 hr
    have hi' : i < sr.regions.size := by simpa [Serialized.inputRegions] using hi
    obtain ⟨g1, g2, g3, g4⟩ := inputRegions_get sr t instr i hi
    obtain ⟨seg, le, -⟩ := ok.region i hi
    have pl : (planOf sr.regions ok.chained ok.nonempty).at_ i = sr.regions[i].vaddrOffset := by simp [planOf, Array.getElem?_eq_getElem hi']
    have pr : (planOf sr.regions ok.chained ok.nonempty).room i = sr.regions[i].addressSpaceReserved := by simp [planOf, Array.getElem?_eq_getElem hi']
    rw [ab]
    refine ⟨by rw [g1, pl], by rw [g3, pr], by rw [pr, ← g3]; exact le, fun k hk => by rw [pl, ← g1]; exact seg.get k hk, fun k h1 h2 => ?_, ?_⟩
    · rw [pr] at h2
      rw [g2, (ok.regs i hi').size] at h1
      rcases T.of_ _ _ (Array.getElem?_eq_getElem hi') with x | ⟨j, m, h, hj, fj, e, p, -⟩
      · rw [x.2.2.2.2] at h2; omega
      · rw [pl, p.dataAt.1]
        rw [p.dataAt.2.1] at h1; rw [p.dataAt.2.2] at h2
        exact buf_zero cfg pk res hj fj h1 h2
    · rw [pl]
      simp only [Serialized.inputRegions, Array.getElem_map]
      rcases T.of_ _ _ (Array.getElem?_eq_getElem hi') with x | ⟨j, m, h, hj, fj, e, p, q⟩
      · rw [x.1]; exact x.2.2.2.1
      · rw [p.dataOf.1, q]; rfl

end
#assert_std_axioms serialize_places cut_start
end SolanaLift.Layout
