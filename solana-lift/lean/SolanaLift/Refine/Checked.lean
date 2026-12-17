import SolanaLift.Refine.DataLeaf
import SolanaLift.CheckedTransfer

/-!
# The TransferChecked leaf's input is the buffer the runtime serializes

`SolanaLift.Checked.CheckedSerialized` states the layout the lifted
TransferChecked path reads. This file proves it of the buffer
`Svm.serializeParameters` builds for a four-account TransferChecked held in
the runtime's transaction context, through the general `records_at`.

* `MintWords k a w o`: the 21 circuit words at `o` are the mint account `a`
  at address `k` (lamports, 82 data bytes, executable flag, owner, address).
* `CheckedCall`: the instruction as the runtime holds it.
* `checked_input`: `serializeParameters` succeeds with one writable region
  holding a buffer that satisfies `CheckedSerialized`, records every account
  at `recOff`, and records each account's data length.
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
  obtain ⟨sr, ok, input, regions, ⟨tail, buf, tailSize⟩, addr, preSize, pre⟩ :=
    serialize_legacy cfg hc t instr pk (by rw [count]; decide) prog res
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

set_option maxHeartbeats 2000000 in
/-- **A step of the TransferChecked circuit is `Svm.bpfExecute` of the
    instruction.** For a step `(s, x, tt)` of the registered TransferChecked
    relation, a runtime certificate of the program and the TransferChecked
    path's certificate, and an owner `TransferChecked` whose source, mint and
    destination are the images of `s`: `Svm.bpfExecute` succeeds, charges the
    heap cost and 105 compute units, and returns the transaction's accounts
    written back from a buffer that holds the images of `tt`. -/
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
    (budget : Svm.heapCost env.heapSize + 105 ≤ cu) :
    ∃ B' : ByteArray,
      Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
        ⟨writeBack t instr B' acc instr.accounts.size, cu - Svm.heapCost env.heapSize - 105, .ok ()⟩ ∧
      CheckedInputs n B' tt x ∧
      ∀ i, i < instr.accounts.size →
        (recordData B' (recOff acc i) (acc i).data.size).size = (acc i).data.size := by
  have hvas : (Svm.SerializeCfg.ofFeatures env.features).vasAdjust = false := rc.progRel.vas
  obtain ⟨sr, ok, input, regions, layout, small, R, pre⟩ :=
    checked_input (Svm.SerializeCfg.ofFeatures env.features) hvas prog call src mint dst
  have count := call.count
  have cost₀ : (105 : Int64).toInt ≤
      (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)).toInt := by
    rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by simp [Int64.size])
      (by simp [Int64.size]; omega)]
    simp; omega
  obtain ⟨hi, hp⟩ := rc.checked tc
  let B' := write64 (write64 sr.buffer 160 (U (checkedView tt x 9))) 21088 (U (checkedView tt x 61))
  have run : ∀ r2 : UInt64, ∃ out : VmState, ∃ F : Nat, runFuel rc.prog defaultSyscallHandler F
        (MainnetBench.scenarioVm rc.image rc.prog sr.buffer
          (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)) r2) = .halt .ok out ∧
      out.getReg 0 = 0 ∧
      out.cu = Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int) - OfNat.ofNat 105 ∧
      out.mem.input.data = B' := by
    intro r2
    obtain ⟨out, run, r0, left, stores, -, -⟩ :=
      checked_relation_executes rel tc layout defaultSyscallHandler
        (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)) 0 cost₀ r2
    rw [hi, hp] at run
    exact ⟨out, _, run, r0, left, stores⟩
  obtain ⟨out₀, -, -, -, stores, post, -⟩ :=
    checked_relation_executes rel tc layout defaultSyscallHandler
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
  have back := deserialize_frame (Svm.SerializeCfg.ofFeatures env.features) hvas t instr sr.preLens
    sr.buffer B' acc prog rules.growth call.fresh call.hacc pre (fun i hi => ⟨_, _, R i hi⟩)
    (fun i hi => by
      rcases below i hi with rfl | rfl | rfl | rfl
      · rw [src.lamports]; exact (checkedView s x srcW).isLt
      · rw [mint.lamports]; exact (checkedView s x mintW).isLt
      · rw [dst.lamports]; exact (checkedView s x dstW).isLt
      · exact rules.authLamports)
    (fun i hi => by
      unfold Svm.maxPermittedDataLength
      rcases below i hi with rfl | rfl | rfl | rfl
      · rw [src.size]; decide
      · rw [mint.size]; decide
      · rw [dst.size]; decide
      · exact authSize)
    size'
    (fun j hj => by
      have h₀ := hj 0 (by omega)
      have h₂ := hj 2 (by omega)
      rw [show recOff acc 0 = 8 from rfl, src.size] at h₀
      rw [o₂, dst.size] at h₂
      exact get_after _ _ _ _ (by omega) (by omega))
    (fun i hi => by
      rcases below i hi with rfl | rfl | rfl | rfl
      · exact .inl ⟨rules.writable₀, own₀.trans rules.program.symm⟩
      · exact .inr (kept 1 hi (by rw [o₁]; omega) (by rw [o₁, mint.size]; omega))
      · exact .inl ⟨rules.writable₂, own₂.trans rules.program.symm⟩
      · exact .inr (kept 3 hi (by rw [o₃]; omega) (by rw [o₃]; omega)))
  have post' : CheckedInputs n B' tt x := by
    show CheckedInputs n (write64 (write64 sr.buffer 160 _) 21088 _) tt x
    rw [← stores]; exact post
  refine ⟨B', bpfExecute_of_run invoke env rc ok input regions small cu 105 hcu heap heapMax budget
    size' run back, post', fun i hi => ?_⟩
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

set_option maxHeartbeats 2000000 in
/-- **The TransferChecked leaf in the bank.** For a step `(s, x, tt)` of the
    registered TransferChecked relation and a transaction the runtime admits
    against bank `b` (unseen by its status cache), whose only instruction is an
    owner `TransferChecked` on the images of `s`, with a fee payer that
    validates and accounts that load: `Svm.executeTxn` executes it without
    error; the commit is a run of its changes from the bank's state to the next
    bank's; the buffer the program left holds the images of `tt`; the bank
    holds each of the instruction's accounts other than the fee payer before;
    each such writable account's change is among the commit's; and every
    change is the fee payer's, a no-op, or one of those.

    The instance of `dataLeaf_commit` at `checked_bpfExecute`. The authority
    may be the fee payer; otherwise `authLive` (it holds lamports) is a
    hypothesis, discharged by the bank. -/
theorem checked_commit {s x tt : List Word} (rel : Relation checkedStep checkedPorts s x tt)
    (b : Svm.SlotBank) (tx : Svm.Txn) (a : Svm.Admitted) {elf : ByteArray}
    (rc : RuntimeCertificate b.features elf) (tc : SplToken.CheckedCertificate elf)
    (admit : Svm.admitTxn b.toBank tx = .ok a)
    (unseen : (a.nonce.isNone && b.toBank.alreadyProcessed tx) = false)
    {ix : Svm.CompiledInstr} (hin : tx.instrs = #[ix]) {L : Nat}
    (hfee : (if tx.isWritableInMessage 0 then
        Svm.validateFeePayer b.toBank a.rent (a.before[0]?.getD Svm.emptyAccount)
          (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1))
      else .error .accountNotFound) = .ok L)
    (hload : (Svm.loadAccounts b.toBank tx a.keys (a.instructionContext tx L).accounts
      a.budget.loadedAccountsDataSizeLimit).2 = .ok ())
    (hsys : a.keys.findIdx? (· = Svm.Pubkey.sysvarInstructions) = none)
    {pk : Svm.Pubkey}
    (prog : (a.instructionContext tx L).programKey? (tx.instrInfo a.writable ix) = some pk)
    (pa : ProgramAccount (a.instructionContext tx L) (tx.instrInfo a.writable ix) elf)
    {acc : Nat → Svm.Account} {key : Nat → Svm.Pubkey} {n : UInt64}
    (call : CheckedCall (a.instructionContext tx L) (tx.instrInfo a.writable ix) acc key
      (checkedView s x) n)
    (src : AccountWords (key 0) (acc 0) (checkedView s x) srcW)
    (mint : MintWords (key 1) (acc 1) (checkedView s x) mintW)
    (dst : AccountWords (key 2) (acc 2) (checkedView s x) dstW)
    (rules : CheckedRules (a.instructionContext tx L) (tx.instrInfo a.writable ix) pk acc)
    (authLive : idxOf (tx.instrInfo a.writable ix) 3 ≠ 0 → (acc 3).lamports ≠ 0)
    (hcu : a.budget.unitLimit < 2 ^ 63) (heap : 32768 ≤ a.budget.heapSize)
    (heapMax : a.budget.heapSize ≤ Svm.heapMax)
    (budget : Svm.heapCost a.budget.heapSize + 105 ≤ a.budget.unitLimit) :
    ∃ (r : Svm.ExecutedTxn) (B' : ByteArray),
      Svm.executeTxn b.toBank tx = .ok (.executed r none) ∧
      PanZk.Solana.run (stateOf b.account) (txnChanges b r) =
        some (stateOf (b.commitAccounts tx.numSignatures (.executed r none)).account) ∧
      CheckedInputs n B' tt x ∧
      (∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
        idxOf (tx.instrInfo a.writable ix) i ≠ 0 → b.account (key i) = some (acc i)) ∧
      (∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
        idxOf (tx.instrInfo a.writable ix) i ≠ 0 →
        a.writable[idxOf (tx.instrInfo a.writable ix) i]? = some true →
        leafChange acc key B' i ∈ txnChanges b r) ∧
      (∀ c ∈ txnChanges b r, c.key = keyOf (a.keys.getD 0 default) ∨ c.old = c.new ∨
        ∃ i, i < (tx.instrInfo a.writable ix).accounts.size ∧
          idxOf (tx.instrInfo a.writable ix) i ≠ 0 ∧ c = leafChange acc key B' i) := by
  have count := call.count
  have rules' : CheckedRules (cleared (a.instructionContext tx L) (tx.instrInfo a.writable ix) 0)
      (tx.instrInfo a.writable ix) pk acc :=
    ⟨rules.writable₀, rules.writable₂, rules.program, rules.growth, rules.authLamports⟩
  obtain ⟨B', run, post, sizes⟩ := checked_bpfExecute rel
    (Svm.executeInstrN 4 (a.executionEnv b.toBank (a.instructionContext tx L).accounts))
    (a.executionEnv b.toBank (a.instructionContext tx L).accounts) rc tc
    (t := cleared (a.instructionContext tx L) (tx.instrInfo a.writable ix) 0) prog
    (CheckedCall.of_accounts (t := a.instructionContext tx L) rfl rfl call) src mint dst rules'
    a.budget.unitLimit hcu heap heapMax budget
  have live : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      idxOf (tx.instrInfo a.writable ix) i ≠ 0 → (acc i).lamports ≠ 0 := by
    obtain ⟨l₀, l₁, l₂⟩ := checked_relation_live rel
    intro i hi hne
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rw [src.lamports]; omega
    · rw [mint.lamports]; omega
    · rw [dst.lamports]; omega
    · exact authLive hne
  obtain ⟨r, exec, runC, bank, mem, cls⟩ := dataLeaf_commit b tx a rc admit unseen hin hfee hload hsys
    prog (rules.program ▸ token_not_precompile) pa call.fresh call.hacc call.hkey live sizes run
  exact ⟨r, B', exec, runC, post, bank, mem, cls⟩

end SolanaLift.Refine
