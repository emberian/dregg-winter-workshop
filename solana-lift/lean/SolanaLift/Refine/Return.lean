import SolanaLift.Refine.Input
import Svm.Spec.Runtime.Deserialize

/-!
# Reading one account record back

After a program returns, `Svm.deserializeParameters` walks the input buffer
record by record and writes each account's lamports, data and owner back
through the account modification rules. `abiV1Step_data` is one step of that
walk for the common case: the record's lamports, length and owner are the
account's own, so only the data is written. The account's data becomes the
record's data bytes when the instruction may change it, and otherwise the
step succeeds only if those bytes are the account's data already.

Nothing here is specific to a program.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf

set_option autoImplicit false

/-! ## Bytes -/

/-- `Svm`'s eight-byte load is trjitt's word read. -/
theorem loadLE8 (b : ByteArray) (off : Nat) : Svm.loadLE b off 8 = (readU64LE b off).toNat := by
  rw [readU64LE_toNat, readU32LE_toNat, readU32LE_toNat]
  simp only [Svm.loadLE, Nat.add_assoc, Nat.reduceAdd]
  omega

theorem read64_congr {b c : ByteArray} {p q : Nat} (h : ∀ k, k < 8 → b.get! (p + k) = c.get! (q + k)) :
    readU64LE b p = readU64LE c q := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [readU64LE, readU32LE, Nat.add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, h5, h6, h7]

theorem get!_eq_getElem? (b : ByteArray) (i : Nat) : b.get! i = b.data[i]?.getD 0 := by
  simp only [ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  rfl

/-- A piece of a buffer, cut out, is that piece. -/
theorem Seg.extract {b : ByteArray} {off : Nat} {x : ByteArray} (h : Seg b off x) :
    b.extract off (off + x.size) = x := by
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_extract]
  have fits := h.fits
  have bs : b.data.size = b.size := rfl
  have xs : x.data.size = x.size := rfl
  by_cases hi : i < x.size
  · rw [ite_eq_left (by omega)]
    have g := h.get i hi
    rw [get!_eq_getElem?, get!_eq_getElem?, Array.getElem?_eq_getElem (by omega),
      Array.getElem?_eq_getElem (by omega)] at g
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)]
    exact congrArg some g
  · rw [ite_eq_right (by omega), Array.getElem?_eq_none (by omega)]

/-- What is cut out of a buffer sits in it. -/
theorem seg_extract (b : ByteArray) (off len : Nat) (fits : off + len ≤ b.size) :
    Seg b off (b.extract off (off + len)) := by
  have sz : (b.extract off (off + len)).size = len := by
    rw [ByteArray.size_extract]; omega
  refine ⟨by rw [sz]; exact fits, fun i hi => ?_⟩
  rw [sz] at hi
  have bs : b.data.size = b.size := rfl
  rw [get!_eq_getElem?, get!_eq_getElem?, ByteArray.data_extract, Array.getElem?_extract,
    ite_eq_left (by omega)]

/-! ## Accounts -/

theorem ofBytes_bytes (k : Svm.Pubkey) : Svm.Pubkey.ofBytes? k.bytes = some k := by
  unfold Svm.Pubkey.ofBytes?
  rw [dite_eq_left k.size_eq]

theorem instrAcct_of {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {i : Nat} {ia : Svm.InstrAccount}
    {a : Svm.Account} (hia : instr.accounts[i]? = some ia)
    (hacc : t.accounts[ia.indexInTxn]? = some a) :
    t.instrAcct? instr i = some (ia.indexInTxn, a) := by
  simp [Svm.TxnCtx.instrAcct?, hia, hacc]

theorem setAccount_get {t : Svm.TxnCtx} {idx : Nat} {a : Svm.Account} (v : Svm.Account)
    (hacc : t.accounts[idx]? = some a) (j : Nat) :
    (t.setAccount idx v).accounts[j]? = if idx = j then some v else t.accounts[j]? := by
  have lt : idx < t.accounts.size := by
    rcases Nat.lt_or_ge idx t.accounts.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hacc; cases hacc
  simp only [Svm.TxnCtx.setAccount, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, lt,
    ite_true]

/-- Writing an account's own value back changes nothing. -/
theorem setAccount_self {t : Svm.TxnCtx} {idx : Nat} {a : Svm.Account}
    (hacc : t.accounts[idx]? = some a) : t.setAccount idx a = t := by
  have e : t.accounts.set! idx a = t.accounts := by
    apply Array.ext_getElem?
    intro j
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    split
    · rename_i h; subst h
      split
      · exact hacc.symm
      · rename_i h; rw [Array.getElem?_eq_none (by omega)]
    · rfl
  show { t with accounts := t.accounts.set! idx a } = t
  rw [e]

/-- Copying a whole buffer over one of the same length gives the buffer. -/
theorem copySlice_full (src dest : ByteArray) (h : dest.size = src.size) :
    src.copySlice 0 dest 0 src.size = src := by
  apply ByteArray.ext
  have h' : dest.data.size = src.data.size := h
  have hs : src.size = src.data.size := rfl
  simp only [ByteArray.copySlice, hs]
  simp [h']
  have e1 : src.data.extract 0 src.size = src.data := by
    show src.data.extract 0 src.data.size = _
    simp
  have e2 : dest.data.extract src.size src.size = #[] := by
    simp
    exact Nat.min_le_left _ _
  rw [e1, e2, Array.append_empty]

/-- A first reference names a different account than every earlier position. -/
theorem fresh_ne (accounts : Array Svm.InstrAccount) (pos j : Nat) (hj : j < pos)
    (hp : pos < accounts.size)
    (h : Svm.Serialize.duplicateOf accounts pos (accounts.getD pos default) = none) :
    (accounts.getD j default).indexInTxn ≠ (accounts.getD pos default).indexInTxn := by
  intro e
  unfold Svm.Serialize.duplicateOf at h
  rw [List.findIdx?_eq_none_iff] at h
  have mem : accounts.getD j default ∈ accounts.toList.take pos := by
    rw [List.mem_take_iff_getElem]
    refine ⟨j, by simp; omega, ?_⟩
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show j < accounts.size by omega)]
  have := h _ mem
  simp only [Svm.Serialize.indexByte, e, beq_self_eq_true] at this
  cases this

/-- The instruction may resize a writable account its program owns to the
    account's present length, while the transaction's growth total is within
    its limit. -/
theorem canResize_ok {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {i : Nat} {ia : Svm.InstrAccount}
    {a : Svm.Account} {pk : Svm.Pubkey} (hia : instr.accounts[i]? = some ia)
    (hacc : t.accounts[ia.indexInTxn]? = some a) (prog : t.programKey? instr = some pk)
    (wr : ia.isWritable = true) (own : a.owner = pk)
    (big : a.data.size ≤ Svm.maxPermittedDataLength)
    (res : t.resizeDelta ≤ Svm.maxAccountDataAllocsPerTxn) :
    t.canDataBeResized instr i a.data.size = .ok () := by
  have c1 : ¬ a.data.size > Svm.maxPermittedDataLength := Nat.not_lt.2 big
  have c2 : ¬ t.resizeDelta > Svm.maxAccountDataAllocsPerTxn := Int.not_lt.2 res
  simp [Svm.TxnCtx.canDataBeResized, instrAcct_of hia hacc, Svm.TxnCtx.canDataBeChanged, hia,
    Svm.TxnCtx.instrAccount?, hacc, prog, wr, own, c1, c2]

/-! ## The walk -/

theorem M_bind_ok {α β : Type} (x : Svm.Deserialize.M α) (g : α → Svm.Deserialize.M β)
    {t t' : Svm.TxnCtx} {a : α} (h : x.run.run t = (.ok a, t')) :
    (x >>= g).run.run t = (g a).run.run t' := by
  simp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.run, StateT.bind, StateT.run,
    ExceptT.bindCont] at h ⊢
  rw [h]

/-- Three steps that each succeed and continue. -/
theorem forIn_three {β : Type} (f : Nat → β → Svm.Deserialize.M (ForInStep β)) {b₀ b₁ b₂ b₃ : β}
    {t₀ t₁ t₂ t₃ : Svm.TxnCtx} (h₀ : (f 0 b₀).run.run t₀ = (.ok (.yield b₁), t₁))
    (h₁ : (f 1 b₁).run.run t₁ = (.ok (.yield b₂), t₂))
    (h₂ : (f 2 b₂).run.run t₂ = (.ok (.yield b₃), t₃)) :
    (forIn [0:3] b₀ f).run.run t₀ = (.ok b₃, t₃) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [show List.range' ([0:3] : Std.Legacy.Range).start ([0:3] : Std.Legacy.Range).size
    ([0:3] : Std.Legacy.Range).step = [0, 1, 2] from rfl]
  simp only [List.forIn_cons, List.forIn_nil]
  rw [M_bind_ok _ _ h₀]
  simp only []
  rw [M_bind_ok _ _ h₁]
  simp only []
  rw [M_bind_ok _ _ h₂]
  rfl

/-! ## One step of the walk -/

/-- The `len` data bytes of the record at `base`. -/
def recordData (buf : ByteArray) (base len : Nat) : ByteArray :=
  buf.extract (base + Svm.AlignedRecord.dataOff) (base + Svm.AlignedRecord.dataOff + len)

open Svm in
/-- **One record, data only.** At a first reference whose record carries the
    account's own lamports, data length and owner, the step leaves the
    account with the record's data bytes and moves to the next record. Its
    last hypothesis: the instruction may resize the account to its present
    length (true of a writable account the program owns), or the record's
    data bytes are the account's data. -/
theorem abiV1Step_data (cfg : SerializeCfg) (hc : cfg.vasAdjust = false) (instr : InstrInfo)
    (preLens : Array Nat) (buf : ByteArray) (i base : Nat) (seen : Array Nat) (t : TxnCtx)
    (ia : InstrAccount) (a : Account) (hia : instr.accounts[i]? = some ia)
    (hacc : t.accounts[ia.indexInTxn]? = some a) (hseen : seen.contains ia.indexInTxn = false)
    (hpre : preLens.getD i 0 = a.data.size)
    (hlam : loadLE buf (base + AlignedRecord.lamportsOff) 8 = a.lamports)
    (hlen : loadLE buf (base + AlignedRecord.dataLenOff) 8 = a.data.size)
    (hbig : a.data.size ≤ maxPermittedDataLength)
    (hfit : base + AlignedRecord.dataOff + a.data.size ≤ buf.size)
    (hown : buf.extract (base + AlignedRecord.ownerOff) (base + AlignedRecord.ownerOff + 32) =
      a.owner.bytes)
    (hdata : t.canDataBeResized instr i a.data.size = .ok () ∨
      recordData buf base a.data.size = a.data) :
    ((Deserialize.abiV1Step cfg instr preLens buf i (base, seen)).run).run t =
      (.ok (.yield (base + AlignedRecord.dataOff +
          (maxPermittedDataIncrease + a.data.size +
            (Bytes.alignUp a.data.size bpfAlignOfU128 - a.data.size)) +
          AlignedRecord.rentEpochSize, seen.push ia.indexInTxn)),
        t.setAccount ia.indexInTxn { a with data := recordData buf base a.data.size }) := by
  unfold recordData
  unfold recordData at hdata
  have hget : instr.accounts.getD i default = ia := by
    rw [Array.getD_eq_getD_getElem?, hia]; rfl
  have hacct := instrAcct_of hia hacc
  have c1 : ¬ (a.data.size - a.data.size > maxPermittedDataIncrease ∨
      a.data.size > maxPermittedDataLength) := by
    simp only [Nat.sub_self]
    rintro (h | h)
    · cases h
    · omega
  have c2 : ¬ (base + AlignedRecord.dataOff + a.data.size > buf.size) := by omega
  generalize hd : buf.extract (base + AlignedRecord.dataOff)
    (base + AlignedRecord.dataOff + a.data.size) = d at hdata ⊢
  have dsz : d.size = a.data.size := by
    rw [← hd, ByteArray.size_extract]; omega
  have hacct' : (t.setAccount ia.indexInTxn { a with data := d }).instrAcct? instr i =
      some (ia.indexInTxn, { a with data := d }) := by
    apply instrAcct_of hia
    rw [setAccount_get _ hacc, ite_eq_left rfl]
  cases hr : t.canDataBeResized instr i a.data.size with
  | ok u =>
    have hset : t.setDataFromSlice instr i d =
        .ok (t.setAccount ia.indexInTxn { a with data := d }) := by
      simp only [TxnCtx.setDataFromSlice, dsz, hr, hacct, Int.sub_self, Int.add_zero]
      rfl
    simp only [Deserialize.abiV1Step, hget, hseen, Bool.false_eq_true, ite_false, hc, Bool.not_false,
      ite_true, Deserialize.acctOf, Deserialize.upd, Deserialize.u64At, hlam, hlen, hpre, ne_eq, c1,
      c2, hown, ofBytes_bytes, hd]
    simp [bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont, StateT.bind, StateT.run, get,
      getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift,
      Functor.map, StateT.map, pure, ExceptT.pure, StateT.pure, hacct, set, StateT.set, hr, hset, hacct']
  | error e =>
    rcases hdata with h | h
    · rw [hr] at h; cases h
    · subst h
      rw [setAccount_self hacc]
      simp only [Deserialize.abiV1Step, hget, hseen, Bool.false_eq_true, ite_false, hc, Bool.not_false,
        ite_true, Deserialize.acctOf, Deserialize.upd, Deserialize.u64At, hlam, hlen, hpre, ne_eq, c1,
        c2, hown, ofBytes_bytes, hd]
      simp [bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont, StateT.bind, StateT.run,
        get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift,
        ExceptT.lift, Functor.map, StateT.map, pure, ExceptT.pure, StateT.pure, hacct, hr]

end SolanaLift.Refine
