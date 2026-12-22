-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Path.CutLeaf
import SolanaLift.Refine.SystemTransfer

/-!
# The runtime's read-back of a mapped input whose headers changed

`Path.ReadBack` covers programs that change account data alone. A program that closes an account changes the
records' headers: lamports, the owner, the data length. On current mainnet's mapped input the headers lie in the
metadata regions, which `Svm.Serialized.bufferAfter` writes back to the serialization buffer, and
`Svm.deserializeParameters` applies them to the account table.

* `header_after`: after the write-back, header `i` of the buffer holds the 88 bytes the program left at the record's
  place in the input space.
* `abiV1Step_closed`: the walk over a header left with no lamports, no data and the System program's zero address
  empties the account; `abiV1Step_paid`: over one left with more lamports, pays it.
* `readBack_closed`: both together, for an instruction on a closed account, a paid one and one left as it was.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.Decompile SolanaLift.Refine

set_option autoImplicit false

variable {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {acc : Nat → Svm.Account} {key : Nat → Svm.Pubkey}

/-! ## Where the metadata lies in the buffer -/

theorem mst_start : ∀ i, 1 ≤ i → 8 + 104 * (i - 1) + 88 ≤ (mst t instr acc key i).regionStart ∧
    (mst t instr acc key i).regionStart ≤ 8 + 104 * i
  | i + 1, _ => by
    obtain ⟨pl, -⟩ := alignPad_lt (acc i).data.size
    have sz := mst_size (t := t) (instr := instr) (acc := acc) (key := key) i
    have rs : (mst t instr acc key (i + 1)).regionStart =
        ((mst t instr acc key i).buf ++ hdrOf instr acc key i).size +
          (8 - (Svm.Bytes.alignUp (acc i).data.size 8 - (acc i).data.size)) := rfl
    rw [rs, ByteArray.size_append, hdrOf_size, sz]
    simp only [Nat.add_sub_cancel]
    omega

theorem mst_start_le (i : Nat) : (mst t instr acc key i).regionStart ≤ 8 + 104 * i := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => exact (mst_start (i + 1) (by omega)).2

/-- Account `i`'s metadata region: the buffer from the open region's start to the end of header `i`, at the record's
header in the input space. -/
theorem mst_meta (i : Nat) : ∃ m d : Svm.RegionDesc,
    (mst t instr acc key (i + 1)).regions = ((mst t instr acc key i).regions.push m).push d ∧
      m.direct = false ∧ d.direct = true ∧ m.bufOff = (mst t instr acc key i).regionStart ∧
      m.bufOff + m.regionSz = 8 + 104 * i + 88 ∧ m.vaddrOffset + m.regionSz = recOff acc i + 88 := by
  have sz := mst_size (t := t) (instr := instr) (acc := acc) (key := key) i
  have st := mst_start_le (t := t) (instr := instr) (acc := acc) (key := key) i
  have en := mst_end (t := t) (instr := instr) (acc := acc) (key := key) i
  refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · show (mst t instr acc key i).regionStart +
      (((mst t instr acc key i).buf ++ hdrOf instr acc key i).size - (mst t instr acc key i).regionStart) = _
    rw [ByteArray.size_append, hdrOf_size, sz]; omega
  · show (mst t instr acc key i).regionsEnd +
      (((mst t instr acc key i).buf ++ hdrOf instr acc key i).size - (mst t instr acc key i).regionStart) = _
    rw [ByteArray.size_append, hdrOf_size, ← en, sz]; omega

theorem append_tail' (a b c d e : ByteArray) : ∃ x, a ++ b ++ c ++ d ++ e = a ++ x :=
  ⟨b ++ c ++ d ++ e, by simp only [ByteArray.append_assoc]⟩

/-- `serialize_closed`, with where the last region starts. -/
theorem serialize_last (cfg : Svm.SerializeCfg) (hv : cfg.vasAdjust = true)
    (hd : cfg.directMapping = true) {pk : Svm.Pubkey}
    (count : instr.accounts.size ≤ Svm.maxInstrAccounts) (prog : t.programKey? instr = some pk)
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (acc i))
    (hkey : ∀ i, i < instr.accounts.size → t.keys[idxOf instr i]? = some (key i))
    {sr : Svm.Serialized} (ok : Svm.serializeParameters cfg t instr false = .ok sr) :
    ∃ last, sr.regions = (mst t instr acc key instr.accounts.size).regions.push last ∧
      last.account = none ∧ last.direct = false ∧
      last.bufOff = (mst t instr acc key instr.accounts.size).regionStart ∧ 8 + 104 * instr.accounts.size ≤ sr.buffer.size := by
  have full : ∀ x : ByteArray, 8 + 104 * instr.accounts.size ≤ ((mst t instr acc key instr.accounts.size).buf ++ x).size := by
    intro x; rw [ByteArray.size_append, mst_size]; omega
  suffices h : ∃ sr, Svm.Serialize.writeParameters cfg t instr false pk = .ok sr ∧
      ∃ last, sr.regions = (mst t instr acc key instr.accounts.size).regions.push last ∧
        last.account = none ∧ last.direct = false ∧
        last.bufOff = (mst t instr acc key instr.accounts.size).regionStart ∧ 8 + 104 * instr.accounts.size ≤ sr.buffer.size by
    obtain ⟨sr', ok', h⟩ := h
    simp only [Svm.serializeParameters, Svm.Serialize.run, prog, Nat.not_lt.2 count, ite_false] at ok
    have : sr' = sr := Except.ok.inj (ok'.symm.trans ok)
    exact this ▸ h
  unfold Svm.Serialize.writeParameters
  simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and, writeAccount_mapped cfg hv hd]
  refine forIn_range_bind (fun i (st : Svm.Serialize.St × Array Svm.AccMeta × Array Nat) =>
    st.1 = mst t instr acc key i) _ _ _ _ _ ?step rfl ?cont
  case step =>
    rintro i ⟨s, metas, pre⟩ hi inv
    simp only at inv
    subst inv
    have ha := hacc i hi
    have hk := hkey i hi
    unfold idxOf at ha hk
    simp only [fresh i hi, ha, hk]
    exact ⟨_, rfl, rfl⟩
  case cont =>
    rintro ⟨s, metas, pre⟩ inv
    simp only at inv
    subst inv
    by_cases hp : cfg.directAccountPointers = true
    · simp only [hp, ite_true]
      refine forIn_range_bind (fun _ (s' : Svm.Serialize.St) =>
        s'.regions = (mst t instr acc key instr.accounts.size).regions ∧
          s'.regionStart = (mst t instr acc key instr.accounts.size).regionStart ∧
          ∃ x, s'.buf = (mst t instr acc key instr.accounts.size).buf ++ x) _ _ _ _ _ ?_ ?_ ?_
      · rintro i s' - ⟨r, b, x, e⟩
        exact ⟨_, rfl, r, b, _, (congrArg (· ++ Svm.Bytes.u64le _) e).trans ByteArray.append_assoc⟩
      · exact ⟨rfl, rfl, append_tail' _ _ _ _ _⟩
      · rintro s' ⟨r, b, x, e⟩
        exact ⟨_, rfl, _, congrArg (fun a : Array Svm.RegionDesc => a.push _) r, rfl, rfl, b, by
          show _ ≤ s'.buf.size
          rw [e]; exact full x⟩
    · simp only [hp]
      refine ⟨_, rfl, _, rfl, rfl, rfl, rfl, ?_⟩
      show _ ≤ (_ ++ _ ++ _ ++ _ : ByteArray).size
      rw [ByteArray.append_assoc, ByteArray.append_assoc]; exact full _

/-! ## Writing the metadata back -/

theorem copy_get (r b : ByteArray) (off : Nat) (fit : off + r.size ≤ b.size) :
    (r.copySlice 0 b off r.size).size = b.size ∧ ∀ p, (r.copySlice 0 b off r.size).get! p =
      if off ≤ p ∧ p < off + r.size then r.get! (p - off) else b.get! p := by
  have e : r.copySlice 0 b off r.size = b.extract 0 off ++ r ++ b.extract (off + r.size) b.size := by
    ext1
    have hr : r.data.size = r.size := rfl
    have hb : b.data.size = b.size := rfl
    simp only [ByteArray.copySlice, ByteArray.data_append, ByteArray.data_extract]
    congr 1
    · congr 1
      rw [← hr, Nat.zero_add, Array.extract_size]
    · rw [Nat.min_eq_left (by omega)]; simp only [hb]
  have s1 : (b.extract 0 off).size = off := by rw [ByteArray.size_extract]; omega
  rw [e]
  refine ⟨by simp only [ByteArray.size_append, ByteArray.size_extract]; omega, fun p => ?_⟩
  rw [get!_append, ByteArray.size_append, s1]
  by_cases h1 : p < off
  · rw [ite_eq_left (by omega), get!_append, s1, ite_eq_left h1, ite_eq_right (by omega)]
    have := extract_get!' (b := b) (a := 0) (n := off) (i := p) (by omega) h1
    simp only [Nat.zero_add] at this
    exact this
  · by_cases h2 : p < off + r.size
    · rw [ite_eq_left h2, get!_append, s1, ite_eq_right h1, ite_eq_left ⟨by omega, h2⟩]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]
      by_cases h3 : p < b.size
      · have := extract_get!' (b := b) (a := off + r.size) (n := b.size - (off + r.size)) (i := p - (off + r.size))
          (by omega) (by omega)
        rw [show off + r.size + (b.size - (off + r.size)) = b.size by omega,
          show off + r.size + (p - (off + r.size)) = p by omega] at this
        exact this
      · rw [get!_oob _ _ (by rw [ByteArray.size_extract]; omega), get!_oob _ _ (by omega)]

/-- One descriptor of `Svm.Serialized.bufferAfter`. -/
def bufStep (B' : ByteArray) (b : ByteArray) (d : Svm.RegionDesc) : ByteArray :=
  if d.direct then b else (leftRegion B' d).data.copySlice 0 b d.bufOff (leftRegion B' d).data.size

theorem bufferAfter_fold (sr : Svm.Serialized) (B' : ByteArray) :
    sr.bufferAfter (sr.regions.map (leftRegion B')) = sr.regions.foldl (bufStep B') sr.buffer := by
  unfold Svm.Serialized.bufferAfter
  rw [zip_left]; rfl

theorem fold_headers (B' b : ByteArray) : ∀ n, 8 + 104 * n ≤ b.size → (∀ i, i < n → recOff acc i + 88 ≤ B'.size) →
    let b' := (mst t instr acc key n).regions.foldl (bufStep B') b
    b'.size = b.size ∧ ∀ i, i < n → ∀ x, x < 88 → b'.get! (8 + 104 * i + x) = B'.get! (recOff acc i + x)
  | 0, _, _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, hb, hB => by
    obtain ⟨s, g⟩ := fold_headers B' b n (by omega) fun i hi => hB i (by omega)
    obtain ⟨m, d, e, md, dd, mo, ms, mv⟩ := mst_meta (t := t) (instr := instr) (acc := acc) (key := key) n
    have fitB := hB n (by omega)
    have st := mst_start_le (t := t) (instr := instr) (acc := acc) (key := key) n
    simp only [e, Array.foldl_push]
    generalize (mst t instr acc key n).regions.foldl (bufStep B') b = c at s g
    have rs : (leftRegion B' m).data.size = m.regionSz := by
      show (B'.extract _ _).size = _
      rw [ByteArray.size_extract]; omega
    obtain ⟨cs, cg⟩ := copy_get (leftRegion B' m).data c m.bufOff (by rw [rs, s]; omega)
    have lg : ∀ y, y < m.regionSz → (leftRegion B' m).data.get! y = B'.get! (m.vaddrOffset + y) := fun y hy =>
      extract_get!' (by omega) hy
    have step : bufStep B' (bufStep B' c m) d = (leftRegion B' m).data.copySlice 0 c m.bufOff (leftRegion B' m).data.size := by
      simp only [bufStep, dd, md, ite_true, Bool.false_eq_true, ite_false]
    rw [step]
    refine ⟨cs.trans s, fun i hi x hx => ?_⟩
    rw [cg]
    by_cases hn : i = n
    · subst hn
      rw [ite_eq_left ⟨by omega, by rw [rs]; omega⟩]
      rw [lg _ (by omega), show m.vaddrOffset + (8 + 104 * i + x - m.bufOff) = recOff acc i + x by omega]
    · have start := (mst_start (t := t) (instr := instr) (acc := acc) (key := key) n (by omega)).1
      rw [ite_eq_right (by omega)]
      exact g i (by omega) x hx

/-- **The headers after the write-back** are the bytes the program left at the records' places. -/
theorem header_after (cfg : Svm.SerializeCfg) (hv : cfg.vasAdjust = true) (hd : cfg.directMapping = true) {pk : Svm.Pubkey}
    (some_ : 1 ≤ instr.accounts.size) (count : instr.accounts.size ≤ Svm.maxInstrAccounts) (prog : t.programKey? instr = some pk)
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (acc i))
    (hkey : ∀ i, i < instr.accounts.size → t.keys[idxOf instr i]? = some (key i))
    {sr : Svm.Serialized} (ok : Svm.serializeParameters cfg t instr false = .ok sr) {L B' : ByteArray} {S : Shape}
    (mo : MappedOk t instr L S sr) (fits : ∀ i, i < instr.accounts.size → recOff acc i + 88 ≤ B'.size) :
    8 + 104 * instr.accounts.size ≤ (sr.bufferAfter (sr.regions.map (leftRegion B'))).size ∧
    ∀ i, i < instr.accounts.size → ∀ x, x < 88 →
      (sr.bufferAfter (sr.regions.map (leftRegion B'))).get! (8 + 104 * i + x) = B'.get! (recOff acc i + x) := by
  obtain ⟨last, regs, -, ld, lo, full⟩ := serialize_last cfg hv hd count prog fresh hacc hkey ok
  obtain ⟨s, g⟩ := fold_headers (t := t) (instr := instr) (key := key) B' sr.buffer instr.accounts.size full fits
  have inbuf : last.bufOff + last.regionSz ≤ sr.buffer.size := by
    have lt : (mst t instr acc key instr.accounts.size).regions.size < sr.regions.size := by rw [regs]; simp
    have e : sr.regions[(mst t instr acc key instr.accounts.size).regions.size] = last := by simp only [regs]; simp
    have := (mo.regs _ lt).inbuf (by rw [e]; exact ld)
    rwa [e] at this
  rw [bufferAfter_fold, regs, Array.foldl_push]
  generalize (mst t instr acc key instr.accounts.size).regions.foldl (bufStep B') sr.buffer = c at s g
  have small : (leftRegion B' last).data.size ≤ last.regionSz := by
    show (B'.extract _ _).size ≤ _
    rw [ByteArray.size_extract]; omega
  obtain ⟨cs, cg⟩ := copy_get (leftRegion B' last).data c last.bufOff (by rw [s]; omega)
  have start := (mst_start (t := t) (instr := instr) (acc := acc) (key := key) _ some_).1
  simp only [bufStep, ld, Bool.false_eq_true, ite_false]
  refine ⟨by rw [cs, s]; exact full, fun i hi x hx => ?_⟩
  rw [cg, ite_eq_right (by rw [lo]; omega)]
  exact g i hi x hx

/-! ## The walk over a changed header -/

/-- A closed account: no lamports, no data, the System program's. -/
def emptied (a : Svm.Account) : Svm.Account :=
  { a with lamports := 0, data := ByteArray.empty, owner := Svm.Pubkey.systemProgram }

/-- The table with account `idx` closed; its bytes leave the transaction's growth total. -/
def closeAt (t : Svm.TxnCtx) (idx : Nat) (a : Svm.Account) : Svm.TxnCtx :=
  ({ t with resizeDelta := t.resizeDelta + ((0 : Int) - a.data.size) } : Svm.TxnCtx).setAccount idx (emptied a)

theorem closeAt_get {t : Svm.TxnCtx} {idx : Nat} {a : Svm.Account} (hacc : t.accounts[idx]? = some a) (j : Nat) :
    (closeAt t idx a).accounts[j]? = if idx = j then some (emptied a) else t.accounts[j]? :=
  setAccount_get (t := { t with resizeDelta := t.resizeDelta + ((0 : Int) - a.data.size) }) _ hacc j

theorem set_twice (t : Svm.TxnCtx) (r : Int) (idx : Nat) (x y : Svm.Account) :
    ({ t.setAccount idx x with resizeDelta := r } : Svm.TxnCtx).setAccount idx y =
      ({ t with resizeDelta := r } : Svm.TxnCtx).setAccount idx y := by
  have e : (t.accounts.set! idx x).set! idx y = t.accounts.set! idx y := by
    apply Array.ext_getElem?
    intro j
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
    split <;> rfl
  show ({ t with resizeDelta := r, accounts := _ } : Svm.TxnCtx) = { t with resizeDelta := r, accounts := _ }
  rw [show (t.setAccount idx x).accounts.set! idx y = (t.accounts.set! idx x).set! idx y from rfl, e]

theorem set_twice' (t : Svm.TxnCtx) (idx : Nat) (x y : Svm.Account) :
    (t.setAccount idx x).setAccount idx y = t.setAccount idx y := set_twice t t.resizeDelta idx x y

section Step
open Svm

variable {i idx : Nat} {ia : InstrAccount} {a : Account} {pk : Pubkey}

theorem set_get {t : TxnCtx} (hacc : t.accounts[idx]? = some a) (v : Account) : (t.setAccount idx v).accounts[idx]? = some v := by
  rw [setAccount_get _ hacc, ite_eq_left rfl]

theorem owned_of {t : TxnCtx} (hia : instr.accounts[i]? = some ia) (hacc : t.accounts[ia.indexInTxn]? = some a)
    (prog : t.programKey? instr = some pk) (own : a.owner = pk) : t.isOwnedByCurrentProgram instr i = true := by
  simp [TxnCtx.isOwnedByCurrentProgram, instrAcct_of hia hacc, prog, own]

theorem setDataLength_zero {t : TxnCtx} (hia : instr.accounts[i]? = some ia) (hacc : t.accounts[ia.indexInTxn]? = some a)
    (prog : t.programKey? instr = some pk) (own : a.owner = pk) (wr : ia.isWritable = true) (ne : a.data.size ≠ 0)
    (growth : t.resizeDelta ≤ maxAccountDataAllocsPerTxn) :
    t.setDataLength instr i 0 = .ok (({ t with resizeDelta := t.resizeDelta + ((0 : Int) - a.data.size) } : TxnCtx).setAccount
      ia.indexInTxn { a with data := ByteArray.empty }) := by
  have hacct := instrAcct_of hia hacc
  have ha : t.instrAccount? instr i = some a := by simp [TxnCtx.instrAccount?, hia, hacc]
  have can : t.canDataBeChanged instr i = .ok () := by
    simp [TxnCtx.canDataBeChanged, hia, ha, prog, wr, own]
  have g : ¬ (t.resizeDelta + (((0 : Nat) : Int) - a.data.size) > maxAccountDataAllocsPerTxn) := by omega
  have data : a.data.extract 0 0 ++ Bytes.zeros (0 - a.data.size) = ByteArray.empty := by
    rw [Nat.zero_sub]
    apply ba_ext
    · rw [ByteArray.size_append, ByteArray.size_extract, zeros_size]; rfl
    · intro j hj; rw [ByteArray.size_append, ByteArray.size_extract, zeros_size] at hj; omega
  unfold TxnCtx.setDataLength TxnCtx.canDataBeResized
  simp only [hacct, bind, Except.bind, pure, Except.pure, Nat.not_lt_zero, gt_iff_lt, ite_false, g, can, ne, data]
  rfl

theorem setOwner_empty {t : TxnCtx} (hia : instr.accounts[i]? = some ia) (hacc : t.accounts[ia.indexInTxn]? = some a)
    (prog : t.programKey? instr = some pk) (own : a.owner = pk) (wr : ia.isWritable = true) (empty : a.data = ByteArray.empty)
    (o : Pubkey) (ne : a.owner ≠ o) :
    t.setOwner instr i o = .ok (t.setAccount ia.indexInTxn { a with owner := o }) := by
  have hacct := instrAcct_of hia hacc
  have hw : TxnCtx.isWritableIdx instr i = true := by simp [TxnCtx.isWritableIdx, hia, wr]
  have none_ : (ByteArray.empty.data.any fun x => decide (x ≠ 0)) = false := by
    show (#[] : Array UInt8).any _ = false
    simp
  unfold TxnCtx.setOwner
  simp only [hacct, owned_of hia hacc prog own, hw, empty, none_, ne, bind, Except.bind, pure, Except.pure, Bool.not_true,
    Bool.false_eq_true, ite_false]

set_option maxHeartbeats 1000000 in
/-- **A header left empty closes its account.** -/
theorem abiV1Step_closed (cfg : SerializeCfg) (hv : cfg.vasAdjust = true) (hd : cfg.directMapping = true)
    (preLens : Array Nat) (buf : ByteArray) (base : Nat) (seen : Array Nat) {t : TxnCtx}
    (hia : instr.accounts[i]? = some ia) (hacc : t.accounts[ia.indexInTxn]? = some a) (hseen : seen.contains ia.indexInTxn = false)
    (hpre : preLens.getD i 0 = a.data.size) (hlam : loadLE buf (base + AlignedRecord.lamportsOff) 8 = 0)
    (hlen : loadLE buf (base + AlignedRecord.dataLenOff) 8 = 0)
    (hown : buf.extract (base + AlignedRecord.ownerOff) (base + AlignedRecord.ownerOff + 32) = Pubkey.systemProgram.bytes)
    (prog : t.programKey? instr = some pk) (own : a.owner = pk) (notSystem : pk ≠ Pubkey.systemProgram)
    (wr : ia.isWritable = true) (some_ : a.lamports ≠ 0) (data : a.data.size ≠ 0)
    (growth : t.resizeDelta ≤ maxAccountDataAllocsPerTxn) :
    ((Deserialize.abiV1Step cfg instr preLens buf i (base, seen)).run).run t =
      (.ok (.yield (base + AlignedRecord.dataOff + bpfAlignOfU128 + AlignedRecord.rentEpochSize, seen.push ia.indexInTxn)),
        closeAt t ia.indexInTxn a) := by
  subst own
  have hget : instr.accounts.getD i default = ia := by rw [Array.getD_eq_getD_getElem?, hia]; rfl
  have hacct := instrAcct_of hia hacc
  -- The lamports, then the data length, then the owner.
  obtain ⟨t₁, d₁, e₁, a₁⟩ : ∃ t₁, t₁ = t.setAccount ia.indexInTxn { a with lamports := 0 } ∧ t.setLamports instr i 0 = .ok t₁ ∧
      t₁.instrAcct? instr i = some (ia.indexInTxn, { a with lamports := 0 }) :=
    ⟨_, rfl, setLamports_ok 0 hia hacc (.inl (owned_of hia hacc prog rfl)) wr, instrAcct_of hia (set_get hacc _)⟩
  have h₁ : t₁.accounts[ia.indexInTxn]? = some { a with lamports := 0 } := by rw [d₁]; exact set_get hacc _
  have p₁ : t₁.programKey? instr = some a.owner := by rw [d₁]; exact prog
  obtain ⟨t₂, d₂, e₂, a₂⟩ : ∃ t₂, t₂ = ({ t₁ with resizeDelta := t₁.resizeDelta + ((0 : Int) - a.data.size) } : TxnCtx).setAccount
      ia.indexInTxn { a with lamports := 0, data := ByteArray.empty } ∧ t₁.setDataLength instr i 0 = .ok t₂ ∧
      t₂.instrAcct? instr i = some (ia.indexInTxn, { a with lamports := 0, data := ByteArray.empty }) :=
    ⟨_, rfl, setDataLength_zero (pk := a.owner) hia h₁ p₁ rfl wr data (by rw [d₁]; exact growth),
      instrAcct_of hia (set_get (t := { t₁ with resizeDelta := t₁.resizeDelta + ((0 : Int) - a.data.size) }) h₁ _)⟩
  have h₂ : t₂.accounts[ia.indexInTxn]? = some { a with lamports := 0, data := ByteArray.empty } := by
    rw [d₂]; exact set_get (t := { t₁ with resizeDelta := t₁.resizeDelta + ((0 : Int) - a.data.size) }) h₁ _
  have p₂ : t₂.programKey? instr = some a.owner := by rw [d₂]; exact p₁
  have e₃ : t₂.setOwner instr i Pubkey.systemProgram = .ok (closeAt t ia.indexInTxn a) := by
    rw [setOwner_empty (pk := a.owner) hia h₂ p₂ rfl wr rfl Pubkey.systemProgram notSystem, d₂, d₁, set_twice', set_twice]; rfl
  have some_data : ¬ a.data = ByteArray.empty := fun e => data (by rw [e]; rfl)
  have c1 : ¬ (0 - a.data.size > maxPermittedDataIncrease ∨ 0 > maxPermittedDataLength) := by
    rw [Nat.zero_sub]; decide
  simp only [Deserialize.abiV1Step, hget, hseen, Bool.false_eq_true, ite_false, hv, hd, Bool.not_true,
    Bool.false_and, Bool.and_self, Deserialize.acctOf, Deserialize.upd, Deserialize.u64At, hlam,
    hlen, hpre, ne_eq, c1, hown, ofBytes_bytes]
  simp [bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont, StateT.bind, StateT.run, get,
    getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, set, StateT.set,
    Functor.map, StateT.map, pure, ExceptT.pure, StateT.pure, hacct, Ne.symm some_, e₁, a₁, some_data, e₂, a₂, notSystem, e₃]

set_option maxHeartbeats 1000000 in
/-- **A header left with more lamports pays its account.** -/
theorem abiV1Step_paid (cfg : SerializeCfg) (hv : cfg.vasAdjust = true) (hd : cfg.directMapping = true)
    (preLens : Array Nat) (buf : ByteArray) (base : Nat) (seen : Array Nat) {t : TxnCtx} {L : Nat}
    (hia : instr.accounts[i]? = some ia) (hacc : t.accounts[ia.indexInTxn]? = some a) (hseen : seen.contains ia.indexInTxn = false)
    (hpre : preLens.getD i 0 = a.data.size) (hlam : loadLE buf (base + AlignedRecord.lamportsOff) 8 = L)
    (hlen : loadLE buf (base + AlignedRecord.dataLenOff) 8 = a.data.size) (hbig : a.data.size ≤ maxPermittedDataLength)
    (hown : buf.extract (base + AlignedRecord.ownerOff) (base + AlignedRecord.ownerOff + 32) = a.owner.bytes)
    (more : a.lamports < L) (wr : ia.isWritable = true) :
    ((Deserialize.abiV1Step cfg instr preLens buf i (base, seen)).run).run t =
      (.ok (.yield (base + AlignedRecord.dataOff + bpfAlignOfU128 + AlignedRecord.rentEpochSize, seen.push ia.indexInTxn)),
        t.setAccount ia.indexInTxn { a with lamports := L }) := by
  have hget : instr.accounts.getD i default = ia := by rw [Array.getD_eq_getD_getElem?, hia]; rfl
  have hacct := instrAcct_of hia hacc
  have e₁ := setLamports_ok L hia hacc (.inr (by omega)) wr
  have a₁ := instrAcct_of hia (set_get hacc { a with lamports := L })
  have c1 : ¬ (a.data.size - a.data.size > maxPermittedDataIncrease ∨ a.data.size > maxPermittedDataLength) := by
    simp only [Nat.sub_self]
    rintro (h | h)
    · cases h
    · omega
  simp only [Deserialize.abiV1Step, hget, hseen, Bool.false_eq_true, ite_false, hv, hd, Bool.not_true,
    Bool.false_and, Bool.and_self, Deserialize.acctOf, Deserialize.upd, Deserialize.u64At, hlam,
    hlen, hpre, ne_eq, c1, hown, ofBytes_bytes]
  simp [bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont, StateT.bind, StateT.run, get,
    getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, set, StateT.set,
    Functor.map, StateT.map, pure, ExceptT.pure, StateT.pure, hacct, Nat.ne_of_gt more, e₁, a₁]

end Step

/-! ## The read-back -/

/-- The account table after the instruction: account 0 closed, account 1 paid what it held. -/
def closedTable (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (a₀ a₁ : Svm.Account) : Svm.TxnCtx :=
  (closeAt t (idxOf instr 0) a₀).setAccount (idxOf instr 1) { a₁ with lamports := a₁.lamports + a₀.lamports }

theorem closedTable_get {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {a₀ a₁ : Svm.Account} (h₀ : t.accounts[idxOf instr 0]? = some a₀)
    (h₁ : t.accounts[idxOf instr 1]? = some a₁) (ne : idxOf instr 0 ≠ idxOf instr 1) (j : Nat) :
    (closedTable t instr a₀ a₁).accounts[j]? = if idxOf instr 1 = j then some { a₁ with lamports := a₁.lamports + a₀.lamports }
      else if idxOf instr 0 = j then some (emptied a₀) else t.accounts[j]? := by
  unfold closedTable
  rw [setAccount_get _ (by rw [closeAt_get h₀, ite_eq_right ne]; exact h₁), closeAt_get h₀]

/-- What a program left at the records of a closed account, a paid one and one it kept, against the input `L`. -/
structure ClosedLeft (acc : Nat → Svm.Account) (L B' : ByteArray) : Prop where
  data : ∀ i, i < 3 → recordData B' (recOff acc i) (acc i).data.size = (acc i).data
  lamports₀ : readU64LE B' (recOff acc 0 + 72) = 0
  len₀ : readU64LE B' (recOff acc 0 + 80) = 0
  owner₀ : ∀ x, x < 32 → B'.get! (recOff acc 0 + 40 + x) = 0
  lamports₁ : (readU64LE B' (recOff acc 1 + 72)).toNat = (acc 1).lamports + (acc 0).lamports
  kept₁ : ∀ x, x < 88 → ¬ (72 ≤ x ∧ x < 80) → B'.get! (recOff acc 1 + x) = L.get! (recOff acc 1 + x)
  kept₂ : ∀ x, x < 88 → B'.get! (recOff acc 2 + x) = L.get! (recOff acc 2 + x)

theorem writeBack_same {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {B' : ByteArray} {acc : Nat → Svm.Account} {n : Nat}
    (hacc : ∀ i, i < n → t.accounts[idxOf instr i]? = some (acc i))
    (same : ∀ i, i < n → recordData B' (recOff acc i) (acc i).data.size = (acc i).data) :
    ∀ i, i ≤ n → writeBack t instr B' acc i = t
  | 0, _ => rfl
  | i + 1, hi => by
    rw [writeBack, writeBack_same hacc same i (by omega), same i (by omega)]
    exact setAccount_self (hacc i (by omega))

set_option maxHeartbeats 1000000 in
/-- **The read-back of a closed account.** -/
theorem readBack_closed (cfg : Svm.SerializeCfg) (hv : cfg.vasAdjust = true) (hd : cfg.directMapping = true) {pk : Svm.Pubkey}
    (count : instr.accounts.size = 3) (prog : t.programKey? instr = some pk)
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (acc i))
    (hkey : ∀ i, i < instr.accounts.size → t.keys[idxOf instr i]? = some (key i))
    {sr : Svm.Serialized} (ok : Svm.serializeParameters cfg t instr false = .ok sr) {L B' : ByteArray} {S : Shape}
    (mo : MappedOk t instr L S sr) (hpre : ∀ i, i < instr.accounts.size → sr.preLens.getD i 0 = (acc i).data.size)
    (R : ∀ i, i < instr.accounts.size → RecordAt L (recOff acc i) (instr.accounts.getD i default).isSigner (key i) (acc i))
    (size : B'.size = L.size) (left : ClosedLeft acc L B')
    (own : (acc 0).owner = pk) (notSystem : pk ≠ Svm.Pubkey.systemProgram)
    (w₀ : (instr.accounts.getD 0 default).isWritable = true) (w₁ : (instr.accounts.getD 1 default).isWritable = true)
    (some₀ : (acc 0).lamports ≠ 0) (data₀ : (acc 0).data.size ≠ 0) (growth : t.resizeDelta ≤ Svm.maxAccountDataAllocsPerTxn)
    (lam₂ : (acc 2).lamports < 2 ^ 64)
    (big : ∀ i, i < instr.accounts.size → (acc i).data.size ≤ Svm.maxPermittedDataLength) :
    (sr.regions.zip (sr.regions.map (leftRegion B'))).foldl (init := t)
      (fun t (desc, r) => match desc.account with
        | none => t
        | some i => t.syncMappedData instr i desc.direct r) = t ∧
    Svm.deserializeParameters cfg t instr false sr.preLens (sr.bufferAfter (sr.regions.map (leftRegion B'))) =
      (.ok (), closedTable t instr (acc 0) (acc 1)) := by
  have max3 : instr.accounts.size ≤ Svm.maxInstrAccounts := by rw [count]; decide
  have distinct := fresh_distinct fresh
  have fits : ∀ i, i < instr.accounts.size → recOff acc i + 88 ≤ B'.size := fun i hi => by
    have := (R i hi).fits; omega
  refine ⟨?_, ?_⟩
  · obtain ⟨last, x, hregs, hla, -, -⟩ := serialize_closed cfg hv hd max3 prog fresh hacc hkey ok
    have same : ∀ i, i < instr.accounts.size → recordData B' (recOff acc i) (acc i).data.size = (acc i).data :=
      fun i hi => left.data i (by omega)
    have := pull_writeBack (key := key) B' prog fresh hacc (fun i hi => .inr (same i hi)) instr.accounts.size (Nat.le_refl _)
    unfold pullStep at this
    rw [writeBack_same hacc same _ (Nat.le_refl _)] at this
    rw [zip_left, hregs, Array.foldl_push]
    simp only [hla]
    exact this
  · obtain ⟨full, H⟩ := header_after cfg hv hd (by omega) max3 prog fresh hacc hkey ok mo fits
    generalize sr.bufferAfter (sr.regions.map (leftRegion B')) = nb at H full
    -- A header's fields, read off the space the program left.
    have rd : ∀ i, i < instr.accounts.size → ∀ o, o + 8 ≤ 88 →
        Svm.loadLE nb (8 + 104 * i + o) 8 = (readU64LE B' (recOff acc i + o)).toNat := fun i hi o ho => by
      rw [loadLE8]
      exact congrArg UInt64.toNat (read64_congr fun x hx => by
        rw [Nat.add_assoc, H i hi (o + x) (by omega), ← Nat.add_assoc])
    have ow : ∀ i, i < instr.accounts.size → ∀ y : Svm.Pubkey, (∀ x, x < 32 → B'.get! (recOff acc i + 40 + x) = y.bytes.get! x) →
        nb.extract (8 + 104 * i + 40) (8 + 104 * i + 40 + 32) = y.bytes := fun i hi y h => by
      have sg : Seg nb (8 + 104 * i + 40) y.bytes := by
        refine ⟨by rw [Svm.Pubkey.size_eq]; omega, fun x hx => ?_⟩
        rw [Svm.Pubkey.size_eq] at hx
        rw [Nat.add_assoc, H i hi (40 + x) (by omega), ← Nat.add_assoc]; exact h x hx
      have e := sg.extract
      rw [Svm.Pubkey.size_eq] at e; exact e
    have len64 : ∀ i, i < instr.accounts.size → (acc i).data.size < 2 ^ 64 := fun i hi => by
      have := big i hi; unfold Svm.maxPermittedDataLength at this; omega
    have own_ : ∀ i, i < instr.accounts.size → (∀ x, x < 32 → B'.get! (recOff acc i + (40 + x)) = L.get! (recOff acc i + (40 + x))) →
        nb.extract (8 + 104 * i + 40) (8 + 104 * i + 40 + 32) = (acc i).owner.bytes := fun i hi h =>
      ow i hi _ fun x hx => by
        rw [Nat.add_assoc, h x hx, ← Nat.add_assoc]
        exact (R i hi).ownerSeg.get x (by rw [Svm.Pubkey.size_eq]; exact hx)
    have i0 : 0 < instr.accounts.size := by omega
    have i1 : 1 < instr.accounts.size := by omega
    have i2 : 2 < instr.accounts.size := by omega
    have ne01 := distinct 0 1 (by omega) i1
    have ne02 := distinct 0 2 (by omega) i2
    have ne12 := distinct 1 2 (by omega) i2
    -- The three steps.
    have s0 := abiV1Step_closed (instr := instr) cfg hv hd sr.preLens nb (8 + 104 * 0) (seenUpTo instr 0) (getD_get? instr.accounts 0 i0)
      (hacc 0 i0) (seenUpTo_not instr _ 0 fun j hj => absurd hj (Nat.not_lt_zero j)) (hpre 0 i0)
      (by rw [show Svm.AlignedRecord.lamportsOff = 72 from rfl, rd 0 i0 72 (by omega), left.lamports₀]; rfl)
      (by rw [show Svm.AlignedRecord.dataLenOff = 80 from rfl, rd 0 i0 80 (by omega), left.len₀]; rfl)
      (ow 0 i0 _ fun x hx => by
        rw [left.owner₀ x hx]
        have z : ∀ x, x < 32 → Svm.Pubkey.systemProgram.bytes.get! x = 0 := by decide
        exact (z x hx).symm)
      prog own notSystem w₀ some₀ data₀ growth
    have h1 : (closeAt t (idxOf instr 0) (acc 0)).accounts[idxOf instr 1]? = some (acc 1) := by
      rw [closeAt_get (hacc 0 i0), ite_eq_right ne01]
      exact hacc 1 i1
    have s1 := abiV1Step_paid (instr := instr) cfg hv hd sr.preLens nb (8 + 104 * 1) (seenUpTo instr 1)
      (t := closeAt t (idxOf instr 0) (acc 0)) (L := (acc 1).lamports + (acc 0).lamports) (getD_get? instr.accounts 1 i1) h1
      (seenUpTo_not instr _ 1 fun j hj => distinct j 1 hj i1) (hpre 1 i1)
      (by rw [show Svm.AlignedRecord.lamportsOff = 72 from rfl, rd 1 i1 72 (by omega), left.lamports₁])
      (by
        rw [show Svm.AlignedRecord.dataLenOff = 80 from rfl, rd 1 i1 80 (by omega),
          read64_congr (c := L) (q := recOff acc 1 + 80) fun x hx => by
            rw [Nat.add_assoc, left.kept₁ (80 + x) (by omega) (by omega)],
          (R 1 i1).len, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (len64 1 i1)])
      (big 1 i1) (own_ 1 i1 fun x hx => left.kept₁ (40 + x) (by omega) (by omega)) (by omega) w₁
    have h2 : (closedTable t instr (acc 0) (acc 1)).accounts[idxOf instr 2]? = some (acc 2) := by
      unfold closedTable
      rw [setAccount_get _ h1, ite_eq_right ne12, closeAt_get (hacc 0 i0), ite_eq_right ne02]
      exact hacc 2 i2
    have s2 := abiV1Step_mapped cfg hv hd instr sr.preLens nb 2 (8 + 104 * 2) (seenUpTo instr 2)
      (closedTable t instr (acc 0) (acc 1)) (instr.accounts.getD 2 default) (acc 2) (getD_get? instr.accounts 2 i2) h2
      (seenUpTo_not instr _ 2 fun j hj => distinct j 2 hj i2) (hpre 2 i2)
      (by
        rw [show Svm.AlignedRecord.lamportsOff = 72 from rfl, rd 2 i2 72 (by omega),
          read64_congr (c := L) (q := recOff acc 2 + 72) fun x hx => by
            rw [Nat.add_assoc, left.kept₂ (72 + x) (by omega)],
          (R 2 i2).lamports, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lam₂])
      (by
        rw [show Svm.AlignedRecord.dataLenOff = 80 from rfl, rd 2 i2 80 (by omega),
          read64_congr (c := L) (q := recOff acc 2 + 80) fun x hx => by
            rw [Nat.add_assoc, left.kept₂ (80 + x) (by omega)],
          (R 2 i2).len, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (len64 2 i2)])
      (big 2 i2) (own_ 2 i2 fun x hx => left.kept₂ (40 + x) (by omega))
    obtain ⟨st, s', loop, ⟨-, hs'⟩⟩ := forIn_M
      (fun i (st : Nat × Array Nat) s₁ => st = (8 + 104 * i, seenUpTo instr i) ∧
        s₁ = if i = 0 then t else if i = 1 then closeAt t (idxOf instr 0) (acc 0) else closedTable t instr (acc 0) (acc 1))
      (Svm.Deserialize.abiV1Step cfg instr sr.preLens nb) 3
      (by
        rintro i st s₁ hi ⟨rfl, rfl⟩
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact ⟨_, _, s0, rfl, rfl⟩
        · exact ⟨_, _, s1, rfl, rfl⟩
        · exact ⟨_, _, s2, rfl, rfl⟩)
      3 0 (8, #[]) t (by omega) ⟨rfl, rfl⟩
    unfold Svm.deserializeParameters
    simp only [Bool.false_eq_true, ite_false]
    unfold Svm.Deserialize.abiV1
    rw [Std.Legacy.Range.forIn_eq_forIn_range', count,
      show List.range' ([0:3] : Std.Legacy.Range).start ([0:3] : Std.Legacy.Range).size ([0:3] : Std.Legacy.Range).step =
          List.range' 0 3 1 by simp [Std.Legacy.Range.size],
      M_bind_ok _ _ loop, hs']
    rfl

end SolanaLift.Path

#assert_std_axioms SolanaLift.Path.header_after SolanaLift.Path.abiV1Step_closed SolanaLift.Path.abiV1Step_paid
  SolanaLift.Path.readBack_closed
