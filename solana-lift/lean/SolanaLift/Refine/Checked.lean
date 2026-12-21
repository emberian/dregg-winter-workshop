import SolanaLift.Refine.DataLeaf
import SolanaLift.CheckedTransfer
import SolanaLift.Path.CutToken

/-!
# The TransferChecked leaf's input is the buffer the runtime serializes

`SolanaLift.Checked.CheckedSerialized` states the layout the lifted
TransferChecked path reads. This file proves it of the buffer
`Svm.serializeParameters` builds for a four-account TransferChecked held in
the runtime's transaction context, through the general `records_at`.

* `MintWords k a w o`: the 21 circuit words at `o` are the mint account `a`
  at address `k` (lamports, 82 data bytes, executable flag, owner, address).
* `mintWord`, `mintWords_of`: the circuit words of any 82-byte mint
  account, which are its image.
* `CheckedCall`: the instruction as the runtime holds it.
* `checked_input`: `serializeParameters` succeeds with one writable region
  holding a buffer that satisfies `CheckedSerialized`, records every account
  at `recOff`, and records each account's data length.
* `checked_exec_mapped`: on current mainnet's layout, where the runtime maps a
  metadata region and a data region per account, the bytecode runs on those
  regions and the runtime reads them back.
* `checked_bpfExecute`, `checked_commit`: the leaf as `Svm.bpfExecute` and as
  the commit of the transaction, on either layout (`Path.InputLayout`).
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf Trjitt.Decompile SolanaLift SolanaLift.Checked
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound

set_option autoImplicit false

/-- The 21 circuit words at `o` are the mint account `a` at address `k`: lamports,
    the 82 data bytes as ten words and a two-byte tail, the executable flag, the
    owner and the address. -/
structure MintWords (k : Svm.Pubkey) (a : Svm.Account) (w : Nat → Word) (o : Nat) : Prop where
  lamports : a.lamports = (w o).toNat
  size : a.data.size = 82
  data : ∀ i, i < 10 → readU64LE a.data (8 * i) = U (w (o + 1 + i))
  tail : (readU64LE a.data 80).toBitVec &&& 0xffff#64 = w (o + 11)
  executable : (w (o + 12)).toNat = if a.executable then 1 else 0
  owner : ∀ i, i < 4 → readU64LE a.owner.bytes (8 * i) = U (w (o + 13 + i))
  key : ∀ i, i < 4 → readU64LE k.bytes (8 * i) = U (w (o + 17 + i))

theorem MintWords.mintAt {b : ByteArray} {h : Nat} {signer : Bool} {k : Svm.Pubkey}
    {a : Svm.Account} {w : Nat → Word} {o : Nat} (mw : MintWords k a w o)
    (r : RecordAt b h signer k a) : MintAt b h w o where
  lamports := by
    rw [r.lamports, mw.lamports]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', U_toNat, Nat.mod_eq_of_lt (w o).isLt]
  data i hi := by
    rw [r.data (8 * i) (by rw [mw.size]; omega)]
    exact mw.data i hi
  tail := by
    rw [show h + 168 = h + 88 + 80 by omega, r.data 80 (by rw [mw.size]; omega)]
    exact mw.tail
  executable := by
    rw [r.executable]
    apply UInt64.toNat_inj.mp
    rw [U_toNat, mw.executable]
    split <;> rfl
  owner i hi := by
    rw [r.owner (8 * i) (by omega)]
    exact mw.owner i hi
  key i hi := by
    rw [r.key (8 * i) (by omega)]
    exact mw.key i hi

theorem MintWords.congr {k : Svm.Pubkey} {a : Svm.Account} {w v : Nat → Word} {o : Nat}
    (same : ∀ j, j < 21 → v (o + j) = w (o + j)) (mw : MintWords k a w o) : MintWords k a v o where
  lamports := by rw [show v o = v (o + 0) from rfl, same 0 (by decide)]; exact mw.lamports
  size := mw.size
  data i hi := by
    rw [show o + 1 + i = o + (1 + i) by omega, same (1 + i) (by omega),
      show o + (1 + i) = o + 1 + i by omega]
    exact mw.data i hi
  tail := by rw [same 11 (by decide)]; exact mw.tail
  executable := by rw [same 12 (by decide)]; exact mw.executable
  owner i hi := by
    rw [show o + 13 + i = o + (13 + i) by omega, same (13 + i) (by omega),
      show o + (13 + i) = o + 13 + i by omega]
    exact mw.owner i hi
  key i hi := by
    rw [show o + 17 + i = o + (17 + i) by omega, same (17 + i) (by omega),
      show o + (17 + i) = o + 17 + i by omega]
    exact mw.key i hi

/-- **Circuit words that are an `Svm` mint account decode to the mapped
    account** (`mintAccount`, `mintAddress`). -/
theorem MintWords.account {k : Svm.Pubkey} {a : Svm.Account} {w : Nat → Word} {o : Nat}
    (mw : MintWords k a w o) : mintAccount w o = ofSvm a ∧ mintAddress w o = keyOf k := by
  have data : mintData w o = a.data.data.toList := by
    unfold mintData
    rw [Transfer.wordsBytes_read (b := a.data) (p := 0) (n := 10) (fun i hi => by
        rw [Nat.zero_add]; exact mw.data i hi),
      tail2_read a.data 80 _ mw.tail, show (80 : Nat) = 0 + 8 * 10 from rfl, Transfer.bytesAt_append,
      ← bytesAt_all, mw.size]
  have owner : Transfer.wordsBytes w (o + 13) 4 = a.owner.bytes.data.toList := by
    rw [Transfer.wordsBytes_read (b := a.owner.bytes) (p := 0) (fun i hi => by
        rw [Nat.zero_add]; exact mw.owner i hi), ← bytesAt_all, Svm.Pubkey.size_eq]
  have key : Transfer.wordsBytes w (o + 17) 4 = k.bytes.data.toList := by
    rw [Transfer.wordsBytes_read (b := k.bytes) (p := 0) (fun i hi => by
        rw [Nat.zero_add]; exact mw.key i hi), ← bytesAt_all, Svm.Pubkey.size_eq]
  refine ⟨?_, key⟩
  have lam : (⟨w o⟩ : UInt64) = UInt64.ofNat a.lamports := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', mw.lamports, Nat.mod_eq_of_lt (w o).isLt]
    rfl
  have exe : (w (o + 12) != 0#64) = a.executable := by
    have e := mw.executable
    cases hx : a.executable <;> rw [hx] at e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at e
    · have : w (o + 12) = 0#64 := BitVec.eq_of_toNat_eq e
      rw [this]; rfl
    · have : w (o + 12) = 1#64 := BitVec.eq_of_toNat_eq e
      rw [this]; rfl
  simp only [mintAccount, ofSvm, data, owner, lam, exe]

/-- Word `j` of the image of mint account `a` at address `k`: lamports, the
    ten data words, the two-byte tail, the executable flag, the owner, the
    address. -/
def mintWord (k : Svm.Pubkey) (a : Svm.Account) (j : Nat) : Word :=
  if j = 0 then BitVec.ofNat 64 a.lamports
  else if j < 11 then (readU64LE a.data (8 * (j - 1))).toBitVec
  else if j = 11 then (readU64LE a.data 80).toBitVec &&& 0xffff#64
  else if j = 12 then (if a.executable then 1#64 else 0#64)
  else if j < 17 then (readU64LE a.owner.bytes (8 * (j - 13))).toBitVec
  else (readU64LE k.bytes (8 * (j - 17))).toBitVec

/-- Words that are a mint account's `mintWord`s are its image. -/
theorem mintWords_of {k : Svm.Pubkey} {a : Svm.Account} {w : Nat → Word} {o : Nat}
    (hw : ∀ j, j < 21 → w (o + j) = mintWord k a j) (size : a.data.size = 82)
    (lam : a.lamports < 2 ^ 64) : MintWords k a w o where
  lamports := by
    rw [show o = o + 0 from rfl, hw 0 (by decide)]
    simp [mintWord, Nat.mod_eq_of_lt lam]
  size := size
  data i hi := by
    rw [show o + 1 + i = o + (1 + i) by omega, hw (1 + i) (by omega)]
    unfold mintWord
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show 1 + i - 1 = i by omega]
    rfl
  tail := by
    rw [hw 11 (by decide)]
    rfl
  executable := by
    rw [hw 12 (by decide)]
    unfold mintWord
    simp only [show (12 : Nat) ≠ 0 by decide, show ¬ (12 : Nat) < 11 by decide,
      show (12 : Nat) ≠ 11 by decide, ite_false, ite_true]
    cases a.executable <;> rfl
  owner i hi := by
    rw [show o + 13 + i = o + (13 + i) by omega, hw (13 + i) (by omega)]
    unfold mintWord
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), show 13 + i - 13 = i by omega]
    rfl
  key i hi := by
    rw [show o + 17 + i = o + (17 + i) by omega, hw (17 + i) (by omega)]
    unfold mintWord
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), show 17 + i - 17 = i by omega]
    rfl

/-- An owner `TransferChecked` in the runtime's instruction and transaction
    context: four account positions, none repeating an earlier one, resolving
    to the source `acc 0`, the mint `acc 1`, the destination `acc 2` and the
    authority `acc 3` at the addresses `key i`; the authority signs; the
    instruction data is tag 12, the amount and the decimals; the published
    words carry the authority's address, its data length, the amount and the
    decimals.

    Discharged by: transaction loading (positions resolve), the transaction
    itself (signer flag, instruction data, distinct accounts), and the
    account-size limits of the bank. -/
structure CheckedCall (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (acc : Nat → Svm.Account)
    (key : Nat → Svm.Pubkey) (w : Nat → Word) (n : UInt64) : Prop where
  count : instr.accounts.size = 4
  fresh : ∀ i, i < instr.accounts.size →
    Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none
  hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (acc i)
  hkey : ∀ i, i < instr.accounts.size → t.keys[idxOf instr i]? = some (key i)
  signer : (instr.accounts.getD 3 default).isSigner = true
  authSize : (acc 3).data.size ≤ Svm.maxPermittedDataLength
  authLen : n = UInt64.ofNat (acc 3).data.size
  authLenWord : n = U (w authLenW)
  authKey : ∀ i, i < 4 → readU64LE (key 3).bytes (8 * i) = U (w (authW + i))
  ixSize : instr.data.size ≤ 2 ^ 20
  ixLen : 10 ≤ instr.data.size
  tag : instr.data.get! 0 = 12
  amount : readU64LE instr.data 1 = U (w amountW)
  decimals : (instr.data.get! 9).toUInt64 = U (w decimalsW)

set_option maxHeartbeats 1000000 in
/-- **The runtime serializes the TransferChecked leaf's input.** For an owner
    `TransferChecked` whose source, mint and destination are the circuit's
    input images, under the aligned layout with copied data:
    `Svm.serializeParameters` succeeds, maps its buffer as one writable region
    at offset 0, the buffer satisfies `CheckedSerialized`, it is shorter than
    4 GiB, every account's record is at `recOff`, and the recorded data
    lengths are the accounts'. -/
theorem checked_input (cfg : Svm.SerializeCfg) (hc : cfg.vasAdjust = false) {t : Svm.TxnCtx}
    {instr : Svm.InstrInfo} {pk : Svm.Pubkey} {acc : Nat → Svm.Account} {key : Nat → Svm.Pubkey}
    {w : Nat → Word} {n : UInt64} (prog : t.programKey? instr = some pk)
    (call : CheckedCall t instr acc key w n) (src : AccountWords (key 0) (acc 0) w srcW)
    (mint : MintWords (key 1) (acc 1) w mintW) (dst : AccountWords (key 2) (acc 2) w dstW) :
    ∃ sr, Svm.serializeParameters cfg t instr false = .ok sr ∧
      sr.inputRegions t instr = #[wholeInput sr.buffer] ∧
      sr.regions = #[wholeRegion sr.buffer.size] ∧
      CheckedSerialized n sr.buffer w srcW mintW dstW ∧
      sr.buffer.size < 2 ^ 32 ∧
      (∀ i, i < instr.accounts.size →
        RecordAt sr.buffer (recOff acc i) (instr.accounts.getD i default).isSigner (key i) (acc i)) ∧
      ∀ i, i < instr.accounts.size → sr.preLens.getD i 0 = (acc i).data.size := by
  have count := call.count
  have res : Resolves t instr := fun i hi _ => by
    rw [show (instr.accounts.getD i default).indexInTxn = idxOf instr i from rfl, call.hacc i hi,
      call.hkey i hi]
    exact ⟨rfl, rfl⟩
  obtain ⟨sr, ok, input, regions, buf, addr, preSize, pre⟩ :=
    serialize_legacy cfg hc t instr pk (by rw [count]; decide) prog res
  have tailSize := legacyTail_size_le cfg.directAccountPointers t instr
  generalize legacyTail cfg.directAccountPointers t instr = tail at buf tailSize
  have whole := Seg.refl sr.buffer
  rw [buf] at whole
  have recs := whole.inl.inl.inl.inl
  rw [← buf] at recs
  have R := records_at call.fresh call.hacc call.hkey recs
  have sizeR := legacyRecords_size call.fresh call.hacc call.hkey _ (Nat.le_refl _)
  -- The offsets.
  have authSize := call.authSize
  unfold Svm.maxPermittedDataLength at authSize
  have nNat : n.toNat = (acc 3).data.size := by
    rw [call.authLen, UInt64.toNat_ofNat']; omega
  have o₁ : recOff acc 1 = 10512 := by
    show 8 + (Layout.aligned (acc 0).data.size + 10336) = 10512
    rw [src.size]; rfl
  have o₂ : recOff acc 2 = 20936 := by
    rw [show recOff acc 2 = recOff acc 1 + (Layout.aligned (acc 1).data.size + 10336) from rfl, o₁,
      mint.size]; rfl
  have o₃ : recOff acc 3 = 31440 := by
    rw [show recOff acc 3 = recOff acc 2 + (Layout.aligned (acc 2).data.size + 10336) from rfl, o₂,
      dst.size]; rfl
  have o₄ : recOff acc 4 = Layout.aligned (acc 3).data.size + 41776 := by
    rw [show recOff acc 4 = recOff acc 3 + (Layout.aligned (acc 3).data.size + 10336) from rfl, o₃]
    omega
  rw [count] at sizeR
  rw [o₄] at sizeR
  have R₀ := R 0 (by omega)
  have R₁ := R 1 (by omega)
  have R₂ := R 2 (by omega)
  have R₃ := R 3 (by omega)
  rw [show recOff acc 0 = 8 from rfl] at R₀
  rw [o₁] at R₁
  rw [o₂] at R₂
  rw [o₃] at R₃
  -- The instruction data and its length.
  have ixS := whole.inl.inl.inr
  have ixLenS := whole.inl.inl.inl.inr
  simp only [ByteArray.size_append, u64le_size, Nat.zero_add] at ixS ixLenS
  rw [← buf] at ixS ixLenS
  rw [count] at ixS ixLenS
  have alignedLe : Layout.aligned (acc 3).data.size ≤ (acc 3).data.size + 7 := by
    unfold Layout.aligned; omega
  have ixOff : checkedIx n = Layout.aligned (acc 3).data.size + 41784 := by
    unfold checkedIx; rw [nNat]
  have ixS' : Seg sr.buffer (checkedIx n) instr.data := ixS.at (by rw [ixOff]; omega)
  have ixLenS' : Seg sr.buffer (checkedIx n - 8) (Svm.Bytes.u64le instr.data.size) :=
    ixLenS.at (by rw [ixOff]; omega)
  have size : sr.buffer.size = Layout.aligned (acc 3).data.size + 41784 + instr.data.size + 32 +
      tail.size := by
    rw [buf]
    simp only [ByteArray.size_append, u64le_size, Svm.Pubkey.size_eq]
    rw [count]
    omega
  have ixSize := call.ixSize
  have ixLen := call.ixLen
  rw [count] at tailSize
  refine ⟨sr, ok, input, regions, ?_, by rw [size]; omega, fun i hi => R i hi, fun i hi => ?_⟩
  · refine {
      size := by rw [size, ixOff]; omega
      bounded := by
        rw [size, show base.toNat = 0x400000000 from rfl, show UInt64.size = 2 ^ 64 from rfl]
        omega
      count := by
        have := recs.inl.get 0 (by rw [u64le_size]; decide)
        rw [Nat.add_zero, u64le_get _ _ (by decide), count] at this
        rw [this]; rfl
      srcLen := by rw [show (88 : Nat) = 8 + 80 from rfl, R₀.len, src.size]; rfl
      mintMark := R₁.mark
      mintLen := by rw [show (10592 : Nat) = 10512 + 80 from rfl, R₁.len, mint.size]; rfl
      dstMark := R₂.mark
      dstLen := by rw [show (21016 : Nat) = 20936 + 80 from rfl, R₂.len, dst.size]; rfl
      authMark := R₃.mark
      authLen := by rw [show (31520 : Nat) = 31440 + 80 from rfl, R₃.len, call.authLen]
      authLenWord := call.authLenWord
      signer := by rw [show (31441 : Nat) = 31440 + 1 from rfl, R₃.signer, call.signer]; rfl
      ixLen := by
        have := ixLenS'.read64 0 (by rw [u64le_size]; omega)
        rw [Nat.add_zero, read64_u64le] at this
        rw [this]
        apply UInt64.le_iff_toNat_le.mpr
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact ixLen
      tag := by
        have := ixS'.get 0 (by omega)
        rw [Nat.add_zero] at this
        rw [this, call.tag]
      amount := by rw [ixS'.read64 1 (by omega), call.amount]
      decimals := by
        rw [ixS'.get 9 (by omega)]
        exact call.decimals
      authKey := fun i hi => by
        rw [show 31448 + 8 * i = 31440 + 8 + 8 * i by omega, R₃.key (8 * i) (by omega)]
        exact call.authKey i hi
      src := src.imageAt R₀
      mint := mint.mintAt R₁
      dst := dst.imageAt R₂ }
  · rw [pre i hi]
    simp only [legacyPreLen, call.fresh i hi]
    rw [show (instr.accounts.getD i default).indexInTxn = idxOf instr i from rfl, call.hacc i hi]
    rfl

/-! ## The mapped layout -/

/-- The buffer `checked_input` serializes is the aligned buffer of the mapped layout. -/
theorem checked_legacy (cfg : Svm.SerializeCfg) {t : Svm.TxnCtx} {instr : Svm.InstrInfo}
    {pk : Svm.Pubkey} {acc : Nat → Svm.Account} {key : Nat → Svm.Pubkey} {w : Nat → Word} {n : UInt64}
    (prog : t.programKey? instr = some pk) (call : CheckedCall t instr acc key w n) {sr : Svm.Serialized}
    (ok : Svm.serializeParameters (Path.legacyCfg cfg) t instr false = .ok sr) :
    sr.buffer = Path.legacyBuf cfg t instr pk := by
  have res : Resolves t instr := fun i hi _ => by
    rw [show (instr.accounts.getD i default).indexInTxn = idxOf instr i from rfl, call.hacc i hi,
      call.hkey i hi]
    exact ⟨rfl, rfl⟩
  obtain ⟨sr', ok', buf⟩ := Path.legacyBuf_serialized cfg t instr pk (by rw [call.count]; decide) prog res
  rw [← buf, Except.ok.inj (ok.symm.trans ok')]

set_option maxHeartbeats 1000000 in
/-- **The TransferChecked bytecode on the runtime's mapped regions.** On a bank with current
    mainnet's layout, the program run on the instruction's regions executes as `Svm.bpfExecute`
    with the two balance words stored: `transferChecked_cut` at the certified code, its accesses
    inside the regions (`transferChecked_access`), and `bpfExecute_of_cut`. -/
theorem checked_exec_mapped (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) (tc : SplToken.CheckedCertificate elf)
    (fm : Path.Mapped env.features) {s x tt : List Word}
    (rel : Relation checkedStep checkedPorts s x tt) {t : Svm.TxnCtx} {instr : Svm.InstrInfo}
    {pk : Svm.Pubkey} {acc : Nat → Svm.Account} {key : Nat → Svm.Pubkey} {n : UInt64}
    (prog : t.programKey? instr = some pk) (count : instr.accounts.size = 4)
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (acc i))
    (hkey : ∀ i, i < instr.accounts.size → t.keys[idxOf instr i]? = some (key i))
    (s₀ : (acc 0).data.size = 165) (s₁ : (acc 1).data.size = 82) (s₂ : (acc 2).data.size = 165)
    (hn : n = UInt64.ofNat (acc 3).data.size) (authSize : (acc 3).data.size ≤ 10 * 1024 * 1024)
    (wr₀ : (instr.accounts.getD 0 default).isWritable = true)
    (wr₂ : (instr.accounts.getD 2 default).isWritable = true)
    (own₀ : (acc 0).owner = pk) (own₂ : (acc 2).owner = pk)
    (ser : CheckedInputs n (Path.legacyBuf (.ofFeatures env.features) t instr pk) s x)
    (small : (Path.legacyBuf (.ofFeatures env.features) t instr pk).size < 2 ^ 32)
    (lam : ∀ i, i < instr.accounts.size → (acc i).lamports < 2 ^ 64)
    (big : ∀ i, i < instr.accounts.size → (acc i).data.size ≤ Svm.maxPermittedDataLength) {B' : ByteArray}
    (hB : B' = write64 (write64 (Path.legacyBuf (.ofFeatures env.features) t instr pk) 160
      (U (checkedView tt x 9))) 21088 (U (checkedView tt x 61)))
    (frame : ∀ j, (∀ i, i < instr.accounts.size →
      ¬ (recOff acc i + 88 ≤ j ∧ j < recOff acc i + 88 + (acc i).data.size)) →
        B'.get! j = (Path.legacyBuf (.ofFeatures env.features) t instr pk).get! j)
    (mayWrite : ∀ i, i < instr.accounts.size →
      ((instr.accounts.getD i default).isWritable = true ∧ (acc i).owner = pk) ∨
        recordData B' (recOff acc i) (acc i).data.size = (acc i).data)
    (cu : Nat) (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize) (heapMax : env.heapSize ≤ Svm.heapMax)
    (budget : Svm.heapCost env.heapSize + 105 ≤ cu) :
    Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      ⟨writeBack t instr B' acc instr.accounts.size, cu - Svm.heapCost env.heapSize - 105, .ok ()⟩ := by
  have res : Resolves t instr := fun i hi _ => by
    rw [show (instr.accounts.getD i default).indexInTxn = idxOf instr i from rfl, hacc i hi, hkey i hi]
    exact ⟨rfl, rfl⟩
  have himg : tc.image = rc.image := Except.ok.inj (tc.loaded.symm.trans rc.parsed)
  have hver : rc.image.version = .v0 := himg ▸ tc.version
  have hv := rc.verified
  rw [hver] at hv
  obtain ⟨dec, hentry, -⟩ := decoded_config _ hv
  have pc : rc.prog.entryPc = 225 := by rw [hentry, ← himg]; exact tc.start
  have code := himg ▸ tc.code
  -- The path's input facts and what it stores.
  obtain ⟨inp, stores⟩ := checked_path rel tc ser
  have hW : ∀ i, i < instr.accounts.size → (instr.accounts.getD i default).isWritable = true →
      (acc i).owner = pk → Path.canChange t instr i = true := fun i hi wr own => by
    have hia := getD_get? instr.accounts i hi
    have a0 := Path.instrAccount_of hi (hacc i hi)
    show (t.canDataBeChanged instr i).isOk = true
    simp only [Svm.TxnCtx.canDataBeChanged, hia, a0, prog, wr, own, Bool.not_true, Bool.false_eq_true,
      ite_false, ne_eq, not_true_eq_false]
    rfl
  have nNat : n.toNat = (acc 3).data.size := by rw [hn, UInt64.toNat_ofNat']; omega
  have acc_ : ∀ r2, CutRun.transferCheckedAccess (CutRun.leafShape
      (Path.Shape.of (.ofFeatures env.features) t instr) (Path.canChange t instr) r2)
      (Path.legacyBuf (.ofFeatures env.features) t instr pk) := fun r2 => by
    refine CutRun.transferChecked_access inp (W := Path.canChange t instr) (hW 0 (by omega) wr₀ own₀)
      (hW 2 (by omega) wr₂ own₂) ?_
    show (Path.Shape.of (.ofFeatures env.features) t instr).mapped _ = _
    rw [CutRun.checked_regions _ _ count fresh hacc s₀ s₁ s₂, Path.legacyBuf_size, nNat]
  refine CutRun.bpfExecute_of_cut invoke env rc fm (by rw [count]; decide) prog fresh hacc hkey lam big small
    (ks := [18446744073709549536])
    (fun k hk => by rw [List.mem_singleton.mp hk]; decide +kernel) (N := 105)
    (last := fun r2 => SplToken.transferChecked (Path.legacyBuf (.ofFeatures env.features) t instr pk)
      0x200001000 r2)
    (ws := fun r2 => SplToken.transferCheckedSpills (Path.legacyBuf (.ofFeatures env.features) t instr pk)
      0x200001000 r2)
    (fun r2 => ?_) (fun r2 => (stores r2).trans hB.symm) (fun _ => rfl) frame mayWrite cu hcu heap heapMax budget
  rw [pc]
  exact CutRun.transferChecked_cut 0x200001000 _ dec code inp.guard (acc_ r2)

/-! ## The instruction -/

/-- The account rules the read-back applies to an owner `TransferChecked`:
    source and destination are writable, the invoked program is the SPL Token
    program (the circuit's rows fix the three token accounts' owners to its id:
    `checked_owners`), the transaction's data-growth total is within its
    limit, and the authority's lamports fit a word.

    Discharged by: the transaction (writable flags, program id), the
    runtime's growth accounting, and the bank's account invariants. -/
structure CheckedRules (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (pk : Svm.Pubkey)
    (acc : Nat → Svm.Account) : Prop where
  writable₀ : (instr.accounts.getD 0 default).isWritable = true
  writable₂ : (instr.accounts.getD 2 default).isWritable = true
  program : pk = Svm.Pubkey.tokenProgram
  growth : t.resizeDelta ≤ Svm.maxAccountDataAllocsPerTxn
  authLamports : (acc 3).lamports < 2 ^ 64

/-- **The token program owns the source, the mint and the destination.** -/
theorem checked_owners {s x tt : List Word} (rel : Relation checkedStep checkedPorts s x tt)
    {acc : Nat → Svm.Account} {key : Nat → Svm.Pubkey}
    (src : AccountWords (key 0) (acc 0) (checkedView s x) srcW)
    (mint : MintWords (key 1) (acc 1) (checkedView s x) mintW)
    (dst : AccountWords (key 2) (acc 2) (checkedView s x) dstW) :
    (acc 0).owner = Svm.Pubkey.tokenProgram ∧ (acc 1).owner = Svm.Pubkey.tokenProgram ∧
      (acc 2).owner = Svm.Pubkey.tokenProgram := by
  refine ⟨pubkey_of_words fun i hi => ?_, pubkey_of_words fun i hi => ?_,
    pubkey_of_words fun i hi => ?_⟩ <;> apply UInt64.eq_of_toBitVec_eq
  · rw [src.owner i hi, ← programWord_token i hi, ← (checked_relation_program rel i hi).1]; rfl
  · rw [mint.owner i hi, ← programWord_token i hi, ← (checked_relation_program rel i hi).2.1]; rfl
  · rw [dst.owner i hi, ← programWord_token i hi, ← (checked_relation_program rel i hi).2.2]; rfl

/-- The change a step publishes at token image `o`, when the words before and
    after are the `Svm` accounts `a` and `a'` at address `k`. -/
theorem checked_change {s x t : List Word} {o : Nat} (ho : o + 31 ≤ 83) {k : Svm.Pubkey}
    {a a' : Svm.Account} (pre : AccountWords k a (checkedView s x) o)
    (post : AccountWords k a' (checkedView t x) o) :
    Transfer.change s t o = ⟨keyOf k, some (ofSvm a), some (ofSvm a')⟩ := by
  have inState : ∀ (l : List Word) (j : Nat), j < 31 → Transfer.at! l (o + j) = checkedView l x (o + j) := by
    intro l j hj
    unfold checkedView
    rw [ite_eq_left (by omega)]
  obtain ⟨acc, key⟩ := (pre.congr (inState s)).account
  obtain ⟨acc', -⟩ := (post.congr (inState t)).account
  simp only [Transfer.change, acc, key, acc']

/-- The change a step publishes at the mint, which the step reads and keeps:
    the `Svm` account `a` at address `k`, before and after. -/
theorem checked_mintChange {s x t : List Word} {k : Svm.Pubkey} {a : Svm.Account}
    (pre : MintWords k a (checkedView s x) mintW)
    (same : (mintChange s t mintW).old = (mintChange s t mintW).new) :
    mintChange s t mintW = ⟨keyOf k, some (ofSvm a), some (ofSvm a)⟩ := by
  have inState : ∀ j, j < 21 → Transfer.at! s (mintW + j) = checkedView s x (mintW + j) := by
    intro j hj
    unfold checkedView
    rw [ite_eq_left (by omega)]
  obtain ⟨acc, key⟩ := (pre.congr inState).account
  simp only [mintChange, Option.some.injEq] at same ⊢
  rw [← same, acc, key]

set_option maxHeartbeats 2000000 in
/-- **A step of the TransferChecked circuit is `Svm.bpfExecute` of the
    instruction.** For a step `(s, x, tt)` of the registered TransferChecked
    relation, a runtime certificate of the program and the TransferChecked
    path's certificate, and an owner `TransferChecked` whose source, mint and
    destination are the images of `s`: `Svm.bpfExecute` succeeds, charges the
    heap cost and 105 compute units, and returns the transaction's accounts
    written back from a buffer that holds the images of `tt`. The effect the
    circuit publishes for the step (`checkedEffect`) is the write-back's
    change to the source, the mint and the destination: each account at its
    address, before, and with its record's data after; the mint's record and
    the authority's keep their data. -/
theorem checked_bpfExecute {s x tt : List Word} (rel : Relation checkedStep checkedPorts s x tt)
    (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) (tc : SplToken.CheckedCertificate elf)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {pk : Svm.Pubkey} {acc : Nat → Svm.Account}
    {key : Nat → Svm.Pubkey} {n : UInt64} (prog : t.programKey? instr = some pk)
    (call : CheckedCall t instr acc key (checkedView s x) n)
    (src : AccountWords (key 0) (acc 0) (checkedView s x) srcW)
    (mint : MintWords (key 1) (acc 1) (checkedView s x) mintW)
    (dst : AccountWords (key 2) (acc 2) (checkedView s x) dstW)
    (rules : CheckedRules t instr pk acc) (cu : Nat) (hcu : cu < 2 ^ 63)
    (heap : 32768 ≤ env.heapSize) (heapMax : env.heapSize ≤ Svm.heapMax)
    (budget : Svm.heapCost env.heapSize + 105 ≤ cu)
    (layout : Path.InputLayout env.features) :
    ∃ B' : ByteArray,
      Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
        ⟨writeBack t instr B' acc instr.accounts.size, cu - Svm.heapCost env.heapSize - 105, .ok ()⟩ ∧
      CheckedInputs n B' tt x ∧
      (∀ i, i < instr.accounts.size →
        (recordData B' (recOff acc i) (acc i).data.size).size = (acc i).data.size) ∧
      checkedEffect s tt = ⟨[leafChange acc key B' 0, leafChange acc key B' 1, leafChange acc key B' 2]⟩ ∧
      recordData B' (recOff acc 1) (acc 1).data.size = (acc 1).data ∧
      recordData B' (recOff acc 3) (acc 3).data.size = (acc 3).data := by
  -- The aligned buffer: the runtime's input, or the space its mapped regions are windows of.
  obtain ⟨sr, ok, input, regions, ser, small, R, pre⟩ :=
    checked_input (Path.legacyCfg (.ofFeatures env.features)) rfl prog call src mint dst
  have count := call.count
  have cost₀ : (105 : Int64).toInt ≤
      (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)).toInt := by
    rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by simp [Int64.size])
      (by simp [Int64.size]; omega)]
    simp; omega
  let B' := write64 (write64 sr.buffer 160 (U (checkedView tt x 9))) 21088 (U (checkedView tt x 61))
  obtain ⟨out₀, -, -, -, stores, post, -⟩ :=
    checked_relation_executes rel tc ser defaultSyscallHandler
      (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)) 0 cost₀ 0
  -- Offsets and facts about the four accounts.
  have o₁ : recOff acc 1 = 10512 := by
    show 8 + (Layout.aligned (acc 0).data.size + 10336) = 10512
    rw [src.size]; rfl
  have o₂ : recOff acc 2 = 20936 := by
    rw [show recOff acc 2 = recOff acc 1 + (Layout.aligned (acc 1).data.size + 10336) from rfl, o₁,
      mint.size]; rfl
  have o₃ : recOff acc 3 = 31440 := by
    rw [show recOff acc 3 = recOff acc 2 + (Layout.aligned (acc 2).data.size + 10336) from rfl, o₂,
      dst.size]; rfl
  have below : ∀ i, i < instr.accounts.size → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := fun i hi => by omega
  have authSize := call.authSize
  unfold Svm.maxPermittedDataLength at authSize
  obtain ⟨own₀, -, own₂⟩ := checked_owners rel src mint dst
  have size' : B'.size = sr.buffer.size := by
    show (write64 (write64 sr.buffer 160 _) 21088 _).size = _
    rw [write64_size, write64_size]
  -- A record's data outside both stores is kept.
  have kept : ∀ i, i < instr.accounts.size → (recOff acc i + 88 + (acc i).data.size ≤ 160 ∨
        168 ≤ recOff acc i + 88) → (recOff acc i + 88 + (acc i).data.size ≤ 21088 ∨
        21096 ≤ recOff acc i + 88) →
      recordData B' (recOff acc i) (acc i).data.size = (acc i).data := by
    intro i hi d₁ d₂
    have seg := ((R i hi).dataSeg.frame size' fun j hj => get_after _ _ _ _ (by omega) (by omega))
    exact seg.extract
  have lam : ∀ i, i < instr.accounts.size → (acc i).lamports < 2 ^ 64 := fun i hi => by
    rcases below i hi with rfl | rfl | rfl | rfl
    · rw [src.lamports]; exact (checkedView s x srcW).isLt
    · rw [mint.lamports]; exact (checkedView s x mintW).isLt
    · rw [dst.lamports]; exact (checkedView s x dstW).isLt
    · exact rules.authLamports
  have big : ∀ i, i < instr.accounts.size → (acc i).data.size ≤ Svm.maxPermittedDataLength := fun i hi => by
    unfold Svm.maxPermittedDataLength
    rcases below i hi with rfl | rfl | rfl | rfl
    · rw [src.size]; decide
    · rw [mint.size]; decide
    · rw [dst.size]; decide
    · exact authSize
  have frame : ∀ j, (∀ i, i < instr.accounts.size →
      ¬ (recOff acc i + 88 ≤ j ∧ j < recOff acc i + 88 + (acc i).data.size)) →
        B'.get! j = sr.buffer.get! j := fun j hj => by
    have h₀ := hj 0 (by omega)
    have h₂ := hj 2 (by omega)
    rw [show recOff acc 0 = 8 from rfl, src.size] at h₀
    rw [o₂, dst.size] at h₂
    exact get_after _ _ _ _ (by omega) (by omega)
  have mayWrite : ∀ i, i < instr.accounts.size →
      ((instr.accounts.getD i default).isWritable = true ∧ (acc i).owner = pk) ∨
        recordData B' (recOff acc i) (acc i).data.size = (acc i).data := fun i hi => by
    rcases below i hi with rfl | rfl | rfl | rfl
    · exact .inl ⟨rules.writable₀, own₀.trans rules.program.symm⟩
    · exact .inr (kept 1 hi (by rw [o₁]; omega) (by rw [o₁, mint.size]; omega))
    · exact .inl ⟨rules.writable₂, own₂.trans rules.program.symm⟩
    · exact .inr (kept 3 hi (by rw [o₃]; omega) (by rw [o₃]; omega))
  have exec : Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      ⟨writeBack t instr B' acc instr.accounts.size, cu - Svm.heapCost env.heapSize - 105, .ok ()⟩ := by
    rcases layout with hv | fm
    · -- One copied region.
      have hvas : (Svm.SerializeCfg.ofFeatures env.features).vasAdjust = false := hv
      rw [Path.legacyCfg_of hvas] at ok
      obtain ⟨hi, hp⟩ := rc.checked tc hv
      have run : ∀ r2 : UInt64, ∃ out : VmState, ∃ F : Nat, runFuel rc.prog defaultSyscallHandler F
            (MainnetBench.scenarioVm rc.image rc.prog sr.buffer
              (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)) r2) = .halt .ok out ∧
          out.getReg 0 = 0 ∧
          out.cu = Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int) - OfNat.ofNat 105 ∧
          out.mem.input.data = B' := by
        intro r2
        obtain ⟨out, run, r0, left, stores, -, -⟩ :=
          checked_relation_executes rel tc ser defaultSyscallHandler
            (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)) 0 cost₀ r2
        rw [hi, hp] at run
        exact ⟨out, _, run, r0, left, stores⟩
      exact bpfExecute_of_run invoke env rc ok input regions small cu 105 hcu heap heapMax budget size' run
        (deserialize_frame _ hvas t instr sr.preLens sr.buffer B' acc prog rules.growth call.fresh call.hacc
          pre (fun i hi => ⟨_, _, R i hi⟩) lam big size' frame mayWrite)
    · -- A metadata region and a data region per account.
      have hL := checked_legacy (.ofFeatures env.features) prog call ok
      rw [hL] at small ser frame stores
      exact checked_exec_mapped invoke env rc tc fm rel prog call.count call.fresh call.hacc call.hkey
        src.size mint.size dst.size call.authLen authSize rules.writable₀ rules.writable₂
        (own₀.trans rules.program.symm) (own₂.trans rules.program.symm) ser small lam big
        (by show write64 (write64 sr.buffer _ _) _ _ = _; rw [hL]) frame mayWrite cu hcu heap heapMax budget
  have post' : CheckedInputs n (write64 (write64 sr.buffer 160 (U (checkedView tt x 9))) 21088
      (U (checkedView tt x 61))) tt x := by
    rw [← stores]; exact post
  -- The images after, read off the records the program left.
  have R₀ := R 0 (by omega)
  have R₂ := R 2 (by omega)
  rw [show recOff acc 0 = 8 from rfl] at R₀
  rw [o₂] at R₂
  have post₀ : AccountWords (key 0) { acc 0 with data := recordData B' 8 165 } (checkedView tt x) srcW :=
    AccountWords.after R₀ _ _ post'.src (by rw [src.lamports]; exact (checkedView s x srcW).isLt)
      src.size (by omega) (by omega) (by omega) (by omega)
  have post₂ : AccountWords (key 2) { acc 2 with data := recordData B' 20936 165 } (checkedView tt x)
      dstW :=
    AccountWords.after R₂ _ _ post'.dst (by rw [dst.lamports]; exact (checkedView s x dstW).isLt)
      dst.size (by omega) (by omega) (by omega) (by omega)
  have kept₁ := kept 1 (by omega) (by rw [o₁]; omega) (by rw [o₁, mint.size]; omega)
  have kept₃ := kept 3 (by omega) (by rw [o₃]; omega) (by rw [o₃]; omega)
  obtain ⟨-, -, -, same, -⟩ := checked_relation_effect rel
  have eff : checkedEffect s tt =
      ⟨[leafChange acc key B' 0, leafChange acc key B' 1, leafChange acc key B' 2]⟩ := by
    unfold checkedEffect leafChange
    rw [checked_change (by decide) src post₀, checked_change (by decide) dst post₂,
      checked_mintChange mint same, kept₁, show recOff acc 0 = 8 from rfl, o₂, src.size, dst.size]
  refine ⟨B', exec, post', fun i hi => ?_, eff, kept₁, kept₃⟩
  have fits := (R i hi).fits
  unfold recordData
  rw [ByteArray.size_extract, size', show recOff acc i + Svm.AlignedRecord.dataOff = recOff acc i + 88 from rfl]
  omega

/-! ## The bank -/

/-- A `CheckedCall` depends on the transaction only through its accounts and keys. -/
theorem CheckedCall.of_accounts {t t' : Svm.TxnCtx} {instr : Svm.InstrInfo} {acc : Nat → Svm.Account}
    {key : Nat → Svm.Pubkey} {w : Nat → Word} {n : UInt64} (ha : t'.accounts = t.accounts)
    (hk : t'.keys = t.keys) (call : CheckedCall t instr acc key w n) : CheckedCall t' instr acc key w n :=
  { call with
    hacc := fun i hi => by rw [ha]; exact call.hacc i hi
    hkey := fun i hi => by rw [hk]; exact call.hkey i hi }

set_option maxHeartbeats 4000000 in
/-- **The TransferChecked leaf in the bank.** For a step `(s, x, tt)` of the
    registered TransferChecked relation and a transaction the runtime admits
    against bank `b` (unseen by its status cache) whose instruction `m` is an
    owner `TransferChecked` on the images of `s` and whose other instructions
    are ComputeBudget instructions (the shape of real token transfers), with a
    fee payer that validates and accounts that load:

    * `Svm.executeTxn` executes it without error, and the commit is a run of
      its changes from the bank's state to the next bank's;
    * the effect the circuit publishes (`checkedEffect`) is the write-back's
      change to the source, the mint and the destination (`leafChange`), and
      the bank holds those three accounts as the step's images before: so the
      effect's accounts before are the bank's;
    * the source's and the destination's changes are among the commit's;
    * every change of the commit is one of the effect's, the fee payer's, or
      leaves its account as it was (the mint, the authority, any other);
    * the fee payer's change is `commitAt` of the fee payer charged.

    The instance of `dataLeaf_commit` at `checked_bpfExecute`. The source, the
    mint and the destination are owned by the token program, so none is the
    fee payer; the authority may be. Hypotheses beyond the leaf's
    (`CheckedCall`, `CheckedRules`, `Deployed`, discharged by the
    transaction and the bank's program account): `hfee`, `hload`
    (evaluations of `Svm.validateFeePayer` and `Svm.loadAccounts` on the
    bank), `hsys` (no instructions sysvar among the keys), `budgetIxs` and
    `room` (the transaction's other instructions), the compute budget's
    limits, and `layout`: the bank's feature set, whose input layout is current mainnet's
    (`virtual_address_space_adjustments` and `account_data_direct_mapping` active) or the copied
    single buffer from before it. -/
theorem checked_commit {s x tt : List Word} (rel : Relation checkedStep checkedPorts s x tt)
    (b : Svm.SlotBank) (tx : Svm.Txn) (a : Svm.Admitted) {elf : ByteArray}
    (rc : RuntimeCertificate b.features elf) (tc : SplToken.CheckedCertificate elf)
    (layout : Path.InputLayout b.features)
    (admit : Svm.admitTxn b.toBank tx = .ok a)
    (unseen : (a.nonce.isNone && b.toBank.alreadyProcessed tx) = false) {L : Nat}
    (hfee : (if tx.isWritableInMessage 0 then
        Svm.validateFeePayer b.toBank a.rent (a.before[0]?.getD Svm.emptyAccount)
          (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1))
      else .error .accountNotFound) = .ok L)
    (hload : (Svm.loadAccounts b.toBank tx a.keys (a.instructionContext tx L).accounts
      a.budget.loadedAccountsDataSizeLimit).2 = .ok ())
    (hsys : a.keys.findIdx? (· = Svm.Pubkey.sysvarInstructions) = none)
    {ix : Svm.CompiledInstr} {m : Nat} (hix : tx.instrs[m]? = some ix)
    (budgetIxs : ∀ j c, j ≠ m → tx.instrs[j]? = some c →
      BudgetIx (a.instructionContext tx L) (tx.instrInfo a.writable c))
    (room : tx.instrs.size ≤ Svm.maxInstructionTraceLength)
    {pk : Svm.Pubkey}
    (prog : (a.instructionContext tx L).programKey? (tx.instrInfo a.writable ix) = some pk)
    (dep : Deployed (a.executionEnv b.toBank (a.instructionContext tx L).accounts)
      (a.instructionContext tx L) (tx.instrInfo a.writable ix) elf)
    {acc : Nat → Svm.Account} {key : Nat → Svm.Pubkey} {n : UInt64}
    (call : CheckedCall (a.instructionContext tx L) (tx.instrInfo a.writable ix) acc key
      (checkedView s x) n)
    (src : AccountWords (key 0) (acc 0) (checkedView s x) srcW)
    (mint : MintWords (key 1) (acc 1) (checkedView s x) mintW)
    (dst : AccountWords (key 2) (acc 2) (checkedView s x) dstW)
    (rules : CheckedRules (a.instructionContext tx L) (tx.instrInfo a.writable ix) pk acc)
    (hcu : a.budget.unitLimit < 2 ^ 63) (heap : 32768 ≤ a.budget.heapSize)
    (heapMax : a.budget.heapSize ≤ Svm.heapMax)
    (budget : Svm.heapCost a.budget.heapSize + 105 + Svm.computeBudgetUnits * (tx.instrs.size - 1) ≤
      a.budget.unitLimit) :
    ∃ r : Svm.ExecutedTxn,
      Svm.executeTxn b.toBank tx = .ok (.executed r none) ∧
      PanZk.Solana.run (stateOf b.account) (txnChanges b r) =
        some (stateOf (b.commitAccounts tx.numSignatures (.executed r none)).account) ∧
      (∃ B' : ByteArray, checkedEffect s tt =
        ⟨[leafChange acc key B' 0, leafChange acc key B' 1, leafChange acc key B' 2]⟩) ∧
      (∀ i, i < 3 → b.account (key i) = some (acc i)) ∧
      Transfer.change s tt srcW ∈ txnChanges b r ∧ Transfer.change s tt dstW ∈ txnChanges b r ∧
      (∀ c ∈ txnChanges b r, c ∈ (checkedEffect s tt).changes ∨
        c.key = keyOf (a.keys.getD 0 default) ∨ c.old = c.new) ∧
      (∀ c ∈ txnChanges b r, c.key = keyOf (a.keys.getD 0 default) →
        c = commitAt b (a.keys.getD 0 default) (paidPayer a L)) ∧
      (a.writable[0]? = some true →
        commitAt b (a.keys.getD 0 default) (paidPayer a L) ∈ txnChanges b r) := by
  have count := call.count
  have cb : Svm.computeBudgetUnits = 150 := rfl
  have hm : m < tx.instrs.size := by
    rcases Nat.lt_or_ge m tx.instrs.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hix; cases hix
  rw [cb] at budget
  -- The transaction where the loop reaches the leaf.
  obtain ⟨facc, fkeys, fres, -⟩ := ranFrom_fields tx a.writable (a.instructionContext tx L) 0 m
  have call' := CheckedCall.of_accounts
    (t' := cleared (ranFrom tx a.writable (a.instructionContext tx L) 0 m) (tx.instrInfo a.writable ix) m)
    facc fkeys call
  have rules' : CheckedRules
      (cleared (ranFrom tx a.writable (a.instructionContext tx L) 0 m) (tx.instrInfo a.writable ix) m)
      (tx.instrInfo a.writable ix) pk acc :=
    ⟨rules.writable₀, rules.writable₂, rules.program,
      by show (ranFrom tx a.writable (a.instructionContext tx L) 0 m).resizeDelta ≤ _
         rw [fres]; exact rules.growth,
      rules.authLamports⟩
  have prog' : (cleared (ranFrom tx a.writable (a.instructionContext tx L) 0 m)
      (tx.instrInfo a.writable ix) m).programKey? (tx.instrInfo a.writable ix) = some pk := by
    show (ranFrom tx a.writable (a.instructionContext tx L) 0 m).keys[_]? = _
    rw [fkeys]; exact prog
  have heapEnv : (a.executionEnv b.toBank (a.instructionContext tx L).accounts).heapSize =
      a.budget.heapSize := rfl
  obtain ⟨B', run, -, sizes, eff, -, kept₃⟩ := checked_bpfExecute rel
    (Svm.executeInstrN 4 (a.executionEnv b.toBank (a.instructionContext tx L).accounts))
    (a.executionEnv b.toBank (a.instructionContext tx L).accounts) rc tc prog' call' src mint dst rules'
    (a.budget.unitLimit - Svm.computeBudgetUnits * m) (by omega) heap heapMax
    (by rw [heapEnv, cb]; omega) layout
  -- The fee payer is a system account; the three token accounts are not it.
  obtain ⟨hk, hbefore, -⟩ := admitTxn_ok admit
  have hsize : a.before.size = a.keys.size := by rw [hbefore, Array.size_map]
  have payer : (a.before[0]?.getD Svm.emptyAccount).lamports ≠ 0 ∧
      (a.before[0]?.getD Svm.emptyAccount).owner = Svm.Pubkey.systemProgram := by
    split at hfee
    · exact validateFeePayer_ok hfee
    · cases hfee
  have hpos : 0 < a.before.size := by
    rcases Nat.eq_zero_or_pos a.before.size with e | p
    · exfalso; apply payer.1; rw [Array.getElem?_eq_none (by omega)]; rfl
    · exact p
  have ctx := instructionContext_accounts a tx L hsize hsys
  obtain ⟨own₀, own₁, own₂⟩ := checked_owners rel src mint dst
  have notPayer : ∀ i, i < 4 → (acc i).owner = Svm.Pubkey.tokenProgram →
      idxOf (tx.instrInfo a.writable ix) i ≠ 0 := by
    intro i hi own e
    have h := call.hacc i (by omega)
    rw [e, ctx, set!_get? _ _ _ _ hpos, ite_eq_left rfl] at h
    have := congrArg Svm.Account.owner (Option.some.inj h)
    exact token_ne_system (own.symm.trans (this.symm.trans payer.2))
  have token : ∀ i, i < 3 → idxOf (tx.instrInfo a.writable ix) i ≠ 0 := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact notPayer 0 (by decide) own₀
    · exact notPayer 1 (by decide) own₁
    · exact notPayer 2 (by decide) own₂
  obtain ⟨l₀, l₁, l₂⟩ := checked_relation_live rel
  have live : ∀ i, i < 3 → (acc i).lamports ≠ 0 := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [src.lamports]; omega
    · rw [mint.lamports]; omega
    · rw [dst.lamports]; omega
  -- The source and destination are writable.
  have ixs : 3 < ix.accounts.size := by
    have := call.count; simp [Svm.Txn.instrInfo] at this; omega
  have wr₀ := rules.writable₀
  rw [instrInfo_writable tx a.writable ix 0 (by omega)] at wr₀
  have wr₂ := rules.writable₂
  rw [instrInfo_writable tx a.writable ix 2 (by omega)] at wr₂
  obtain ⟨r, exec, runC, held, mem, cls, payerOf⟩ := dataLeaf_commit b tx a rc admit unseen hfee hload hsys hix
    budgetIxs room prog (rules.program ▸ token_not_precompile) dep call.fresh call.hacc call.hkey
    sizes (by rw [cb]; omega) run (by rw [heapEnv, cb]; omega)
  have bank : ∀ i, i < 3 → b.account (key i) = some (acc i) := fun i hi => by
    rw [held i (by omega) (token i hi), stored_live (live i hi)]
  have leaf : ∀ i, i < 3 → commitAt b (key i)
      { acc i with data := recordData B' (recOff acc i) (acc i).data.size } = leafChange acc key B' i :=
    fun i hi => commitAt_leafChange b B' (bank i hi) (live i hi)
  have effs := congrArg PanZk.Solana.Effect.changes eff
  simp only [checkedEffect, List.cons.injEq] at effs
  obtain ⟨e₀, -, e₂, -⟩ := effs
  have kept : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size → idxOf (tx.instrInfo a.writable ix) i = 0 →
      recordData B' (recOff acc i) (acc i).data.size = (acc i).data := by
    intro i hi z
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact absurd z (token 0 (by decide))
    · exact absurd z (token 1 (by decide))
    · exact absurd z (token 2 (by decide))
    · exact kept₃
  obtain ⟨payerIs, payerIn⟩ := payerOf kept
  refine ⟨r, exec, runC, ⟨B', eff⟩, bank, ?_, ?_, ?_, payerIs, payerIn⟩
  · rw [e₀, ← leaf 0 (by decide)]; exact mem 0 (by omega) (getD_true wr₀)
  · rw [e₂, ← leaf 2 (by decide)]; exact mem 2 (by omega) (getD_true wr₂)
  · intro c hc
    rcases cls c hc with h | h | ⟨i, hi, rfl⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · left; rw [leaf 0 (by decide), eff]; simp
      · left; rw [leaf 1 (by decide), eff]; simp
      · left; rw [leaf 2 (by decide), eff]; simp
      · rw [kept₃]
        by_cases z : idxOf (tx.instrInfo a.writable ix) 3 = 0
        · right; left
          show keyOf (key 3) = keyOf (a.keys.getD 0 default)
          have hk3 : a.keys[idxOf (tx.instrInfo a.writable ix) 3]? = some (key 3) := call.hkey 3 (by omega)
          rw [Array.getD_eq_getD_getElem?, ← z, hk3]
          rfl
        · right; right
          exact commitAt_kept b (held 3 (by omega) z)

end SolanaLift.Refine
