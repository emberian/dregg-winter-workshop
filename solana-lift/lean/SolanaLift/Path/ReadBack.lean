import SolanaLift.Path.Mapped
import SolanaLift.Refine.DataLeaf

/-!
# The runtime's read-back of a mapped input

With `virtual_address_space_adjustments` and `account_data_direct_mapping` (current mainnet) the
runtime takes a program's result in two pieces: `Svm.pullAccounts` copies each account's data
region into the account table, then `Svm.deserializeParameters` reads the records' headers out
of the serialization buffer. For an instruction whose accounts are first references and a program
that changed only account data, this file gives both in closed form.

* `serialize_closed`: the buffer and the regions of the mapped serialization, as the state
  `mst` its loop leaves: per account a metadata region and a region that maps the data.
* `pull_writeBack`: `Svm.pullAccounts` on regions that are windows of a buffer `B'` of the
  aligned layout is `writeBack` of `B'`.
* `bufferAfter_same`: the metadata regions kept, the serialization buffer is unchanged.
* `deserialize_mapped`: the walk over the kept headers succeeds and changes nothing.
* `readBack_mapped`: the three together. The result is `writeBack`, the same table
  `deserialize_frame` gives for a copied input.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.Decompile SolanaLift.Refine

set_option autoImplicit false

/-! ## The serializer's final state -/

/-- The header the serializer writes for account `a` at position `i`. -/
def hdrOf (instr : Svm.InstrInfo) (acc : Nat → Svm.Account) (key : Nat → Svm.Pubkey) (i : Nat) :
    ByteArray :=
  Svm.AlignedRecord.header (instr.accounts.getD i default).isSigner
    (instr.accounts.getD i default).isWritable (acc i).executable (key i) (acc i).owner
    (acc i).lamports (acc i).data.size

/-- The serializer's state after `i` first references `acc 0 .. acc (i - 1)`. -/
def mst (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (acc : Nat → Svm.Account) (key : Nat → Svm.Pubkey) :
    Nat → Svm.Serialize.St
  | 0 => Svm.Serialize.St.push {} (Svm.Bytes.u64le instr.accounts.size)
  | i + 1 => (mappedAcc ((mst t instr acc key i).push (hdrOf instr acc key i)) i (acc i).data
      (canChange t instr i)).push (Svm.Bytes.u64le (2 ^ 64 - 1))

variable {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {acc : Nat → Svm.Account} {key : Nat → Svm.Pubkey}

private theorem append_tail (a b c d e : ByteArray) : ∃ x, a ++ b ++ c ++ d ++ e = a ++ x :=
  ⟨b ++ c ++ d ++ e, by simp only [ByteArray.append_assoc]⟩

private theorem append_tail3 (a b c d : ByteArray) : a ++ b ++ c ++ d = a ++ (b ++ c ++ d) := by
  simp only [ByteArray.append_assoc]

/-- **The mapped serialization of first references, written out**: its regions are `mst`'s and
    a last metadata region, its buffer starts with `mst`'s. -/
theorem serialize_closed (cfg : Svm.SerializeCfg) (hv : cfg.vasAdjust = true)
    (hd : cfg.directMapping = true) {pk : Svm.Pubkey}
    (count : instr.accounts.size ≤ Svm.maxInstrAccounts) (prog : t.programKey? instr = some pk)
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (acc i))
    (hkey : ∀ i, i < instr.accounts.size → t.keys[idxOf instr i]? = some (key i))
    {sr : Svm.Serialized} (ok : Svm.serializeParameters cfg t instr false = .ok sr) :
    ∃ last x, sr.regions = (mst t instr acc key instr.accounts.size).regions.push last ∧
      last.account = none ∧ last.direct = false ∧
      sr.buffer = (mst t instr acc key instr.accounts.size).buf ++ x := by
  suffices h : ∃ sr, Svm.Serialize.writeParameters cfg t instr false pk = .ok sr ∧
      ∃ last x, sr.regions = (mst t instr acc key instr.accounts.size).regions.push last ∧
        last.account = none ∧ last.direct = false ∧
        sr.buffer = (mst t instr acc key instr.accounts.size).buf ++ x by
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
          ∃ x, s'.buf = (mst t instr acc key instr.accounts.size).buf ++ x) _ _ _ _ _ ?_ ?_ ?_
      · rintro i s' - ⟨r, x, b⟩
        exact ⟨_, rfl, r, _, (congrArg (· ++ Svm.Bytes.u64le _) b).trans ByteArray.append_assoc⟩
      · exact ⟨rfl, append_tail _ _ _ _ _⟩
      · rintro s' ⟨r, x, b⟩
        exact ⟨_, rfl, _, x, congrArg (fun a : Array Svm.RegionDesc => a.push _) r, rfl, rfl, b⟩
    · simp only [hp]
      exact ⟨_, rfl, _, Svm.Bytes.u64le instr.data.size ++ instr.data ++ pk.bytes,
        rfl, rfl, rfl, append_tail3 _ _ _ _⟩

theorem mst_succ (i : Nat) : mst t instr acc key (i + 1) =
    (mappedAcc ((mst t instr acc key i).push (hdrOf instr acc key i)) i (acc i).data
      (canChange t instr i)).push (Svm.Bytes.u64le (2 ^ 64 - 1)) := rfl

theorem mst_buf (i : Nat) : (mst t instr acc key (i + 1)).buf =
    (mst t instr acc key i).buf ++ hdrOf instr acc key i ++ Svm.Bytes.zeros 8 ++
      Svm.Bytes.u64le (2 ^ 64 - 1) := rfl

theorem hdrOf_size (i : Nat) : (hdrOf instr acc key i).size = 88 := by
  unfold hdrOf; exact Svm.AlignedRecord.header_size ..

theorem mst_size : ∀ i, (mst t instr acc key i).buf.size = 8 + 104 * i
  | 0 => by
    show (ByteArray.empty ++ _).size = _
    rw [ByteArray.size_append, u64le_size]; rfl
  | i + 1 => by
    rw [mst_buf]
    simp only [ByteArray.size_append, mst_size i, hdrOf_size, zeros_size, u64le_size]
    omega

/-- Header `j` sits at `8 + 104 * j` in the serialization buffer. -/
theorem mst_header : ∀ n j, j < n → Seg (mst t instr acc key n).buf (8 + 104 * j) (hdrOf instr acc key j)
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | n + 1, j, h => by
    rw [mst_buf]
    refine (Seg.app ?_ _).app _
    by_cases e : j = n
    · subst e
      exact (Seg.tail _ _).at (mst_size j)
    · exact (mst_header n j (by omega)).app _

theorem mst_end : ∀ i, (mst t instr acc key i).regionsEnd +
    ((mst t instr acc key i).buf.size - (mst t instr acc key i).regionStart) = recOff acc i
  | 0 => by
    show 0 + ((ByteArray.empty ++ _).size - 0) = 8
    rw [ByteArray.size_append, u64le_size]; rfl
  | i + 1 => by
    have ih := mst_end i
    have sz := mst_size (t := t) (instr := instr) (acc := acc) (key := key) i
    have sz' := mst_size (t := t) (instr := instr) (acc := acc) (key := key) (i + 1)
    obtain ⟨pl, ple⟩ := alignPad_lt (acc i).data.size
    have re : (mst t instr acc key (i + 1)).regionsEnd = (mst t instr acc key i).regionsEnd +
        (((mst t instr acc key i).buf ++ hdrOf instr acc key i).size - (mst t instr acc key i).regionStart) +
        ((acc i).data.size + 10240) := by
      rw [mst_succ, St.regionsEnd_push, mappedAcc_regionsEnd, St.regionsEnd_push, St.push_buf, St.push_start]
    have rs : (mst t instr acc key (i + 1)).regionStart =
        ((mst t instr acc key i).buf ++ hdrOf instr acc key i).size +
          (8 - (Svm.Bytes.alignUp (acc i).data.size 8 - (acc i).data.size)) := rfl
    have start : (mst t instr acc key i).regionStart ≤ (mst t instr acc key i).buf.size := by
      cases i with
      | zero => exact Nat.zero_le _
      | succ i =>
        obtain ⟨pl, -⟩ := alignPad_lt (acc i).data.size
        show ((mst t instr acc key i).buf ++ hdrOf instr acc key i).size +
          (8 - (Svm.Bytes.alignUp (acc i).data.size 8 - (acc i).data.size)) ≤ _
        rw [mst_buf]
        simp only [ByteArray.size_append, zeros_size, u64le_size]
        omega
    rw [re, rs, sz']
    simp only [ByteArray.size_append, hdrOf_size, recOff, sz]
    rw [← ih, sz]
    unfold Svm.Bytes.alignUp at *
    unfold Layout.aligned
    omega

/-- Account `i`'s data region starts where the aligned layout puts its data. -/
theorem mst_data (i : Nat) : ∃ m d : Svm.RegionDesc,
    (mst t instr acc key (i + 1)).regions = ((mst t instr acc key i).regions.push m).push d ∧
      m.account = none ∧ m.direct = false ∧ d.account = some i ∧ d.direct = true ∧
      d.regionSz = (acc i).data.size ∧ d.writable = canChange t instr i ∧
      d.vaddrOffset = recOff acc i + 88 := by
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  show (Svm.Serialize.St.pushRegion _ _ _ _ _ _ _).regionsEnd = _
  rw [regionsEnd_pushRegion]
  show (mst t instr acc key i).regionsEnd +
    (((mst t instr acc key i).buf ++ hdrOf instr acc key i).size - (mst t instr acc key i).regionStart) = _
  have ih := mst_end (t := t) (instr := instr) (acc := acc) (key := key) i
  have start : (mst t instr acc key i).regionStart ≤ (mst t instr acc key i).buf.size := by
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      obtain ⟨pl, -⟩ := alignPad_lt (acc i).data.size
      show ((mst t instr acc key i).buf ++ hdrOf instr acc key i).size +
        (8 - (Svm.Bytes.alignUp (acc i).data.size 8 - (acc i).data.size)) ≤ _
      rw [mst_buf]
      simp only [ByteArray.size_append, zeros_size, u64le_size]
      omega
  rw [ByteArray.size_append, hdrOf_size, ← ih]
  omega

/-- Every account's data region is among the regions. -/
theorem mst_mem : ∀ n j, j < n → ∃ d ∈ (mst t instr acc key n).regions, d.direct = true ∧
    d.regionSz = (acc j).data.size ∧ d.vaddrOffset = recOff acc j + 88
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | n + 1, j, h => by
    obtain ⟨m, d, e, -, -, -, hd, hs, -, hv⟩ := mst_data (t := t) (instr := instr) (acc := acc) (key := key) n
    rw [e]
    by_cases c : j = n
    · subst c
      exact ⟨d, by simp, hd, hs, hv⟩
    · obtain ⟨d', hm, r⟩ := mst_mem n j (by omega)
      exact ⟨d', by simp [hm], r⟩

/-! ## The account table -/

/-- The input region of descriptor `d` once the program has left the space `B'`. -/
def leftRegion (B' : ByteArray) (d : Svm.RegionDesc) : Svm.InputRegion :=
  { vaddrOffset := d.vaddrOffset, data := B'.extract d.vaddrOffset (d.vaddrOffset + d.regionSz),
    addressSpaceReserved := d.addressSpaceReserved, writable := d.writable }

theorem zip_left {γ : Type} (F : γ → Svm.RegionDesc × Svm.InputRegion → γ) (h : Svm.RegionDesc → Svm.InputRegion)
    (rs : Array Svm.RegionDesc) (c : γ) :
    (rs.zip (rs.map h)).foldl F c = rs.foldl (fun c d => F c (d, h d)) c := by
  have : rs.zip (rs.map h) = rs.map fun d => (d, h d) := by
    apply Array.ext (by simp)
    intro i h1 h2
    simp
  rw [this, Array.foldl_map]

/-- One descriptor of `Svm.pullAccounts`. -/
def pullStep (instr : Svm.InstrInfo) (B' : ByteArray) (t : Svm.TxnCtx) (d : Svm.RegionDesc) : Svm.TxnCtx :=
  match d.account with
  | none => t
  | some i => t.syncMappedData instr i d.direct (leftRegion B' d)

/-- **The account table after the mapped data regions are copied back** is `writeBack`: each
    account the program may change gets its record's bytes, and every other one had them. -/
theorem pull_writeBack {pk : Svm.Pubkey} (B' : ByteArray) (prog : t.programKey? instr = some pk)
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (acc i))
    (mayWrite : ∀ i, i < instr.accounts.size →
      ((instr.accounts.getD i default).isWritable = true ∧ (acc i).owner = pk) ∨
        recordData B' (recOff acc i) (acc i).data.size = (acc i).data) :
    ∀ i, i ≤ instr.accounts.size →
      (mst t instr acc key i).regions.foldl (pullStep instr B') t = writeBack t instr B' acc i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    obtain ⟨m, d, e, hm, -, ha, hd, hs, hw, hv⟩ :=
      mst_data (t := t) (instr := instr) (acc := acc) (key := key) i
    rw [e, Array.foldl_push, Array.foldl_push, ih (by omega)]
    have stepM : ∀ s, pullStep instr B' s m = s := fun s => by simp only [pullStep, hm]
    rw [stepM]
    have hi' : i < instr.accounts.size := by omega
    have hia := getD_get? instr.accounts i hi'
    have cur := writeBack_get (buf := B') hacc (fresh_distinct fresh) i i (Nat.le_refl i) hi'
    obtain ⟨keys, -⟩ := writeBack_keys t instr B' acc i
    have acct := instrAcct_of hia cur
    have a0 := instrAccount_of hi' (hacc i hi')
    have a1 := instrAccount_of hi' cur
    have can : (writeBack t instr B' acc i).canDataBeChanged instr i = t.canDataBeChanged instr i := by
      simp only [Svm.TxnCtx.canDataBeChanged, a0, a1, Svm.TxnCtx.programKey?, keys]
    have data : (leftRegion B' d).data = recordData B' (recOff acc i) (acc i).data.size := by
      show B'.extract _ _ = B'.extract _ _
      rw [hv, hs]
    simp only [pullStep, ha, hd, Svm.TxnCtx.syncMappedData, can, acct, ite_true, data]
    show (if (d.writable && _) = true then _ else _) = _
    rw [hw]
    by_cases c : canChange t instr i = true
    · have c' : (t.canDataBeChanged instr i).isOk = true := c
      rw [c, c']
      simp only [Bool.and_self, ite_true]
      rfl
    · rw [if_neg (by simp [c])]
      rcases mayWrite i hi' with ⟨wr, own⟩ | same
      · exfalso; apply c
        show (t.canDataBeChanged instr i).isOk = true
        simp only [Svm.TxnCtx.canDataBeChanged, hia, a0, prog, wr, own, Bool.not_true, Bool.false_eq_true,
          ite_false, ne_eq, not_true_eq_false]
        rfl
      · show _ = Svm.TxnCtx.setAccount _ _ _
        rw [same]
        exact (setAccount_self cur).symm

/-! ## The serialization buffer -/

theorem copy_same (b : ByteArray) (off n : Nat) (h : off + n ≤ b.size) :
    (b.extract off (off + n)).copySlice 0 b off n = b := by
  ext1
  have hs : b.data.size = b.size := rfl
  simp only [ByteArray.copySlice, ByteArray.data_extract]
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    simp only [Array.getElem_append, Array.getElem_extract, Array.size_append, Array.size_extract]
    split
    · split
      · congr 1; omega
      · congr 1; omega
    · congr 1; omega

/-- **The buffer keeps the metadata the program kept.** -/
theorem bufferAfter_same (sr : Svm.Serialized) (B' : ByteArray)
    (kept : ∀ d ∈ sr.regions, d.direct = false → d.bufOff + d.regionSz ≤ sr.buffer.size ∧
      B'.extract d.vaddrOffset (d.vaddrOffset + d.regionSz) =
        sr.buffer.extract d.bufOff (d.bufOff + d.regionSz)) :
    sr.bufferAfter (sr.regions.map (leftRegion B')) = sr.buffer := by
  unfold Svm.Serialized.bufferAfter
  rw [zip_left]
  refine Array.foldl_induction (motive := fun _ b => b = sr.buffer) rfl fun i b hb => ?_
  subst hb
  have hm : sr.regions[i] ∈ sr.regions := Array.getElem_mem _
  cases hd : sr.regions[i].direct
  · obtain ⟨fit, e⟩ := kept _ hm hd
    simp only [hd, Bool.false_eq_true, ite_false, leftRegion, e]
    rw [show (sr.buffer.extract sr.regions[i].bufOff (sr.regions[i].bufOff + sr.regions[i].regionSz)).size =
      sr.regions[i].regionSz by rw [ByteArray.size_extract]; omega]
    exact copy_same _ _ _ fit
  · simp only [hd, ite_true]

/-! ## The walk over the headers -/

/-- What the walk reads of a header: the lamports, the data length and the owner. -/
theorem header_fields {b : ByteArray} {off i : Nat} (h : Seg b off (hdrOf instr acc key i))
    (lam : (acc i).lamports < 2 ^ 64) (big : (acc i).data.size ≤ Svm.maxPermittedDataLength) :
    Svm.loadLE b (off + Svm.AlignedRecord.lamportsOff) 8 = (acc i).lamports ∧
    Svm.loadLE b (off + Svm.AlignedRecord.dataLenOff) 8 = (acc i).data.size ∧
    b.extract (off + Svm.AlignedRecord.ownerOff) (off + Svm.AlignedRecord.ownerOff + 32) =
      (acc i).owner.bytes := by
  let full := fullRecord (instr.accounts.getD i default).isSigner (instr.accounts.getD i default).isWritable
    (key i) (acc i)
  have r : RecordAt full 0 (instr.accounts.getD i default).isSigner (key i) (acc i) := recordAt (Seg.refl full)
  have hs := hdrOf_size (instr := instr) (acc := acc) (key := key) i
  have byte : ∀ x, x < 88 → b.get! (off + x) = full.get! (0 + x) := by
    intro x hx
    rw [h.get x (by omega), Nat.zero_add]
    show _ = (hdrOf instr acc key i ++ (acc i).data ++ _ ++ _).get! x
    rw [get!_append, if_pos (by simp only [ByteArray.size_append]; omega), get!_append,
      if_pos (by simp only [ByteArray.size_append]; omega), get!_append, if_pos (by omega)]
  have read : ∀ o, o + 8 ≤ 88 → readU64LE b (off + o) = readU64LE full (0 + o) := fun o ho =>
    read64_congr fun x hx => by rw [Nat.add_assoc, Nat.add_assoc]; exact byte (o + x) (by omega)
  unfold Svm.maxPermittedDataLength at big
  refine ⟨?_, ?_, ?_⟩
  · show Svm.loadLE b (off + 72) 8 = _
    rw [loadLE8, read 72 (by omega), r.lamports, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lam]
  · show Svm.loadLE b (off + 80) 8 = _
    rw [loadLE8, read 80 (by omega), r.len, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  · have o : Seg b (off + 40) (acc i).owner.bytes := by
      refine ⟨?_, fun x hx => ?_⟩
      · have := h.fits; rw [Svm.Pubkey.size_eq]; omega
      · rw [Svm.Pubkey.size_eq] at hx
        rw [Nat.add_assoc, byte (40 + x) (by omega), ← Nat.add_assoc]
        exact r.ownerSeg.get x (by rw [Svm.Pubkey.size_eq]; exact hx)
    have e := o.extract
    rw [Svm.Pubkey.size_eq] at e
    exact e

open Svm in
/-- **One header of a mapped input.** When it carries the account's present lamports, data length
    and owner, the walk moves 104 bytes on and changes nothing. -/
theorem abiV1Step_mapped (cfg : SerializeCfg) (hv : cfg.vasAdjust = true) (hd : cfg.directMapping = true)
    (instr : InstrInfo) (preLens : Array Nat) (buf : ByteArray) (i base : Nat) (seen : Array Nat)
    (t : TxnCtx) (ia : InstrAccount) (a : Account) (hia : instr.accounts[i]? = some ia)
    (hacc : t.accounts[ia.indexInTxn]? = some a) (hseen : seen.contains ia.indexInTxn = false)
    (hpre : preLens.getD i 0 = a.data.size)
    (hlam : loadLE buf (base + AlignedRecord.lamportsOff) 8 = a.lamports)
    (hlen : loadLE buf (base + AlignedRecord.dataLenOff) 8 = a.data.size)
    (hbig : a.data.size ≤ maxPermittedDataLength)
    (hown : buf.extract (base + AlignedRecord.ownerOff) (base + AlignedRecord.ownerOff + 32) =
      a.owner.bytes) :
    ((Deserialize.abiV1Step cfg instr preLens buf i (base, seen)).run).run t =
      (.ok (.yield (base + AlignedRecord.dataOff + bpfAlignOfU128 + AlignedRecord.rentEpochSize,
        seen.push ia.indexInTxn)), t) := by
  have hget : instr.accounts.getD i default = ia := by
    rw [Array.getD_eq_getD_getElem?, hia]; rfl
  have hacct := instrAcct_of hia hacc
  have c1 : ¬ (a.data.size - a.data.size > maxPermittedDataIncrease ∨
      a.data.size > maxPermittedDataLength) := by
    simp only [Nat.sub_self]
    rintro (h | h)
    · cases h
    · omega
  simp only [Deserialize.abiV1Step, hget, hseen, Bool.false_eq_true, ite_false, hv, hd, Bool.not_true,
    Bool.false_and, Bool.and_self, ite_true, Deserialize.acctOf, Deserialize.upd, Deserialize.u64At, hlam,
    hlen, hpre, ne_eq, c1, hown, ofBytes_bytes]
  simp [bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont, StateT.bind, StateT.run, get,
    getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift,
    Functor.map, StateT.map, pure, ExceptT.pure, StateT.pure, hacct]

/-- **The walk changes nothing**: every header of the buffer is the one serialized, and every
    account of the table still has its lamports, owner and data length. -/
theorem deserialize_mapped (cfg : Svm.SerializeCfg) (hv : cfg.vasAdjust = true)
    (hd : cfg.directMapping = true) (s : Svm.TxnCtx) (preLens : Array Nat) (buf : ByteArray)
    (now : Nat → Svm.Account)
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hnow : ∀ i, i < instr.accounts.size → s.accounts[idxOf instr i]? = some (now i))
    (same : ∀ i, i < instr.accounts.size → (now i).lamports = (acc i).lamports ∧
      (now i).owner = (acc i).owner ∧ (now i).data.size = (acc i).data.size)
    (hpre : ∀ i, i < instr.accounts.size → preLens.getD i 0 = (acc i).data.size)
    (lam : ∀ i, i < instr.accounts.size → (acc i).lamports < 2 ^ 64)
    (big : ∀ i, i < instr.accounts.size → (acc i).data.size ≤ Svm.maxPermittedDataLength)
    (hdr : ∀ i, i < instr.accounts.size → Seg buf (8 + 104 * i) (hdrOf instr acc key i)) :
    Svm.deserializeParameters cfg s instr false preLens buf = (.ok (), s) := by
  have distinct := fresh_distinct fresh
  obtain ⟨st, s', loop, ⟨-, hs'⟩⟩ := forIn_M
    (fun i (st : Nat × Array Nat) s₁ => st = (8 + 104 * i, seenUpTo instr i) ∧ s₁ = s)
    (Svm.Deserialize.abiV1Step cfg instr preLens buf) instr.accounts.size
    (by
      rintro i st s₁ hi ⟨rfl, rfl⟩
      obtain ⟨e1, e2, e3⟩ := same i hi
      obtain ⟨f1, f2, f3⟩ := header_fields (hdr i hi) (lam i hi) (big i hi)
      have step := abiV1Step_mapped cfg hv hd instr preLens buf i (8 + 104 * i) (seenUpTo instr i) s₁
        (instr.accounts.getD i default) (now i) (getD_get? instr.accounts i hi) (hnow i hi)
        (seenUpTo_not instr _ i (fun j hj => distinct j i hj hi)) (by rw [e3]; exact hpre i hi)
        (by rw [e1]; exact f1) (by rw [e3]; exact f2) (by rw [e3]; exact big i hi) (by rw [e2]; exact f3)
      refine ⟨_, _, step, ?_, rfl⟩
      simp only [seenUpTo, idxOf, Prod.mk.injEq, and_true]
      show 8 + 104 * i + 88 + 8 + 8 = _
      omega)
    instr.accounts.size 0 (8, #[]) s (by omega) ⟨rfl, rfl⟩
  unfold Svm.deserializeParameters
  simp only [Bool.false_eq_true, ite_false]
  unfold Svm.Deserialize.abiV1
  rw [Std.Legacy.Range.forIn_eq_forIn_range',
    show List.range' ([0:instr.accounts.size] : Std.Legacy.Range).start
        ([0:instr.accounts.size] : Std.Legacy.Range).size ([0:instr.accounts.size] : Std.Legacy.Range).step =
        List.range' 0 instr.accounts.size 1 by simp [Std.Legacy.Range.size],
    M_bind_ok _ _ loop, hs']
  rfl

/-! ## The read-back -/

/-- **The read-back after a run that changed only account data, on a mapped input.** The runtime
    serialized an instruction of first references (`ok`); the program left the space `B'`, which
    has the aligned buffer's size and agrees with it outside the accounts' data bytes, and each
    account it changed is writable and owned by it. Then `Svm.pullAccounts` and
    `Svm.deserializeParameters` succeed and leave the table `writeBack` of `B'`. -/
theorem readBack_mapped (cfg : Svm.SerializeCfg) (hv : cfg.vasAdjust = true)
    (hd : cfg.directMapping = true) {pk : Svm.Pubkey}
    (count : instr.accounts.size ≤ Svm.maxInstrAccounts) (prog : t.programKey? instr = some pk)
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (acc i))
    (hkey : ∀ i, i < instr.accounts.size → t.keys[idxOf instr i]? = some (key i))
    (lam : ∀ i, i < instr.accounts.size → (acc i).lamports < 2 ^ 64)
    (big : ∀ i, i < instr.accounts.size → (acc i).data.size ≤ Svm.maxPermittedDataLength)
    {sr : Svm.Serialized} (ok : Svm.serializeParameters cfg t instr false = .ok sr)
    {L B' : ByteArray} {S : Shape} (mo : MappedOk t instr L S sr)
    (hpre : ∀ i, i < instr.accounts.size → sr.preLens.getD i 0 = (acc i).data.size)
    (size : B'.size = L.size) (fits : ∀ i, i < instr.accounts.size →
      recOff acc i + 88 + (acc i).data.size ≤ L.size)
    (frame : ∀ j, (∀ i, i < instr.accounts.size →
      ¬ (recOff acc i + 88 ≤ j ∧ j < recOff acc i + 88 + (acc i).data.size)) → B'.get! j = L.get! j)
    (mayWrite : ∀ i, i < instr.accounts.size →
      ((instr.accounts.getD i default).isWritable = true ∧ (acc i).owner = pk) ∨
        recordData B' (recOff acc i) (acc i).data.size = (acc i).data) :
    (sr.regions.zip (sr.regions.map (leftRegion B'))).foldl (init := t)
      (fun t (desc, r) => match desc.account with
        | none => t
        | some i => t.syncMappedData instr i desc.direct r) = writeBack t instr B' acc instr.accounts.size ∧
    Svm.deserializeParameters cfg (writeBack t instr B' acc instr.accounts.size) instr false sr.preLens
      (sr.bufferAfter (sr.regions.map (leftRegion B'))) =
        (.ok (), writeBack t instr B' acc instr.accounts.size) := by
  obtain ⟨last, x, hregs, hla, hld, hbuf⟩ := serialize_closed cfg hv hd count prog fresh hacc hkey ok
  refine ⟨?_, ?_⟩
  · rw [zip_left, hregs, Array.foldl_push]
    have := pull_writeBack (key := key) B' prog fresh hacc mayWrite instr.accounts.size (Nat.le_refl _)
    unfold pullStep at this
    rw [this]
    simp only [hla]
  · -- A metadata region keeps its bytes: it is apart from every data region.
    have kept : ∀ d ∈ sr.regions, d.direct = false → d.bufOff + d.regionSz ≤ sr.buffer.size ∧
        B'.extract d.vaddrOffset (d.vaddrOffset + d.regionSz) =
          sr.buffer.extract d.bufOff (d.bufOff + d.regionSz) := by
      intro d hdm hdd
      obtain ⟨q, hq, rfl⟩ := Array.mem_iff_getElem.mp hdm
      have g := mo.regs q hq
      have hview : view t instr sr.buffer sr.regions[q] =
          sr.buffer.extract sr.regions[q].bufOff (sr.regions[q].bufOff + sr.regions[q].regionSz) := by
        simp only [view, hdd, Bool.false_eq_true, ite_false]
      have sg := g.seg
      have sz := g.size
      rw [hview] at sg sz
      refine ⟨g.inbuf hdd, ?_⟩
      have moved := (sg.frame size fun y hy => by
        refine frame _ fun i hi => ?_
        obtain ⟨d', hm', hd', hs', hv'⟩ := mst_mem (t := t) (instr := instr) (acc := acc) (key := key) _ i hi
        have hm'' : d' ∈ sr.regions := by rw [hregs]; simp [hm']
        obtain ⟨q', hq', e'⟩ := Array.mem_iff_getElem.mp hm''
        have ne : q ≠ q' := by
          rintro rfl
          rw [← e', hdd] at hd'; cases hd'
        have le := (mo.regs q hq).le
        have le' := (mo.regs q' hq').le
        rw [sz] at hy
        rcases Nat.lt_or_gt_of_ne ne with lt | gt
        · have := mo.chained.ordered q q' lt hq'
          rw [e', hv'] at this
          omega
        · have := mo.chained.ordered q' q gt hq
          rw [e'] at this le'
          rw [hv', hs'] at *
          omega).extract
      rw [sz] at moved
      exact moved
    rw [bufferAfter_same sr B' kept, hbuf]
    refine deserialize_mapped (acc := acc) (key := key) cfg hv hd _ _ _
      (fun i => { acc i with data := recordData B' (recOff acc i) (acc i).data.size }) fresh
      (fun i hi => ?_) (fun i hi => ⟨rfl, rfl, ?_⟩) hpre lam big
      (fun i hi => (mst_header _ i hi).app x)
    · exact writeBack_written hacc (fresh_distinct fresh) _ (Nat.le_refl _) i hi
    · have := fits i hi
      show (B'.extract _ _).size = _
      rw [ByteArray.size_extract, size]
      show min (recOff acc i + 88 + _) _ - (recOff acc i + 88) = _
      omega

end SolanaLift.Path
