import SolanaLift.Refine.Return
import SolanaLift.Refine.NoSyscalls
import SolanaLift.Refine.Leaf
import SolanaLift.Accounts
import Svm.Spec.Runtime.Executor

/-!
# The Transfer leaf is what `Svm.bpfExecute` does to the accounts

`transfer_bpfExecute`: for a step `(s, x, t)` in the relation of the emitted
Transfer circuit and an owner `Transfer` instruction whose source and
destination accounts are the images of `s`, the runtime model's
`Svm.bpfExecute` of the certified program succeeds, charges the heap cost
and 76 compute units, and returns the transaction's account table with the
data of exactly those two accounts replaced; the replaced accounts are the
images of `t`.

The proof joins the pieces of this directory: `transfer_input` (the buffer
`serializeParameters` builds is the leaf's input), `start_rel` and
`runRefinesWithoutSyscalls` (the lifted run is a completed `Svm.run`),
`run_any_handler` and `run_resize` (under the runtime's syscall handler, with
the growth total untouched), and `abiV1Step_data` three times (the read-back
writes the two changed data fields and nothing else).
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf Trjitt.Decompile SolanaLift SolanaLift.Transfer
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound

set_option autoImplicit false

/-! ## The buffer after the two balance stores -/

theorem Seg.after {b : ByteArray} {off : Nat} {x : ByteArray} (h : Seg b off x) (y z : UInt64)
    (d₁ : off + x.size ≤ 160 ∨ 168 ≤ off) (d₂ : off + x.size ≤ 10664 ∨ 10672 ≤ off) :
    Seg (write64 (write64 b 160 y) 10664 z) off x :=
  ⟨by rw [write64_size, write64_size]; exact h.fits, fun i hi => by
    rw [get_after _ _ _ _ (by omega) (by omega)]; exact h.get i hi⟩

/-- A record whose header the stores do not touch still carries its account's
    lamports, data length and owner, as the read-back loads them. -/
theorem record_after {b : ByteArray} {h : Nat} {signer : Bool} {k : Svm.Pubkey} {a : Svm.Account}
    (r : RecordAt b h signer k a) (y z : UInt64) (lam : a.lamports < 2 ^ 64)
    (sz : a.data.size < 2 ^ 64) (d₁ : h + 88 ≤ 160 ∨ 168 ≤ h) (d₂ : h + 88 ≤ 10664 ∨ 10672 ≤ h) :
    Svm.loadLE (write64 (write64 b 160 y) 10664 z) (h + Svm.AlignedRecord.lamportsOff) 8 =
        a.lamports ∧
      Svm.loadLE (write64 (write64 b 160 y) 10664 z) (h + Svm.AlignedRecord.dataLenOff) 8 =
        a.data.size ∧
      h + Svm.AlignedRecord.dataOff + a.data.size ≤ (write64 (write64 b 160 y) 10664 z).size ∧
      (write64 (write64 b 160 y) 10664 z).extract (h + Svm.AlignedRecord.ownerOff)
        (h + Svm.AlignedRecord.ownerOff + 32) = a.owner.bytes := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Svm.loadLE _ (h + 72) 8 = _
    rw [loadLE8, read_after _ _ _ _ (by omega) (by omega), r.lamports, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt lam]
  · show Svm.loadLE _ (h + 80) 8 = _
    rw [loadLE8, read_after _ _ _ _ (by omega) (by omega), r.len, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt sz]
  · show h + 88 + a.data.size ≤ _
    rw [write64_size, write64_size]
    have := r.fits
    omega
  · have := (r.ownerSeg.after y z (by rw [Svm.Pubkey.size_eq]; omega)
      (by rw [Svm.Pubkey.size_eq]; omega)).extract
    rw [Svm.Pubkey.size_eq] at this
    exact this

/-- The account whose record sits at `h` of a buffer, with the record's data
    bytes as its data, is the image the buffer's layout names. -/
theorem AccountWords.of_buffer {b : ByteArray} {h : Nat} {k : Svm.Pubkey} {a : Svm.Account}
    {w : Nat → Word} {o : Nat} (img : ImageAt b h w o)
    (fits : h + 88 + 165 ≤ b.size)
    (lamports : readU64LE b (h + 72) = UInt64.ofNat a.lamports) (lam : a.lamports < 2 ^ 64)
    (executable : b.get! (h + 3) = if a.executable then 1 else 0)
    (owner : ∀ i, i + 8 ≤ 32 → readU64LE b (h + 40 + i) = readU64LE a.owner.bytes i)
    (key : ∀ i, i + 8 ≤ 32 → readU64LE b (h + 8 + i) = readU64LE k.bytes i)
    (pad : ∀ i, 165 ≤ i → i < 168 → b.get! (h + 88 + i) = 0) :
    AccountWords k { a with data := recordData b h 165 } w o := by
  have seg : Seg b (h + 88) (recordData b h 165) := seg_extract b (h + 88) 165 fits
  have dsz : (recordData b h 165).size = 165 := by
    unfold recordData
    rw [ByteArray.size_extract]
    show min (h + 88 + 165) b.size - (h + 88) = 165
    omega
  refine ⟨?_, dsz, ?_, ?_, ?_, ?_, ?_⟩
  · have := img.lamports
    rw [lamports] at this
    have := congrArg UInt64.toNat this
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt lam, U_toNat] at this
    exact this
  · intro i hi
    show readU64LE (recordData b h 165) (8 * i) = _
    rw [← seg.read64 (8 * i) (by rw [dsz]; omega)]
    exact img.data i hi
  · have e : readU64LE (recordData b h 165) 160 = readU64LE b (h + 248) := by
      apply read64_congr
      intro j hj
      by_cases lt : 160 + j < 165
      · have := seg.get (160 + j) (by rw [dsz]; exact lt)
        rw [← this]
        congr 1
        omega
      · rw [get!_oob _ _ (by rw [dsz]; omega), show h + 248 + j = h + 88 + (160 + j) by omega,
          pad (160 + j) (by omega) (by omega)]
    show (readU64LE (recordData b h 165) 160).toBitVec &&& 0xffffffffff#64 = w (o + 21)
    rw [e]
    exact img.tail
  · have := img.executable
    rw [executable] at this
    have := congrArg UInt64.toNat this
    rw [U_toNat] at this
    rw [← this]
    show _ = if a.executable = true then 1 else 0
    split <;> rfl
  · intro i hi
    rw [← owner (8 * i) (by omega)]
    exact img.owner i hi
  · intro i hi
    rw [← key (8 * i) (by omega)]
    exact img.key i hi

/-! ## What the read-back needs beyond the layout -/

/-- The account rules the read-back applies to an owner `Transfer`: source
    and destination are writable, the invoked program is the SPL Token
    program (the circuit's rows fix both accounts' owners to its id, so the
    program owns them: `owner_of_relation`), the transaction's data-growth
    total is within its limit, and the authority's lamports fit a word.

    Discharged by: the transaction (writable flags, program id), the
    runtime's growth accounting, and the bank's account invariants. -/
structure TransferRules (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (pk : Svm.Pubkey)
    (a₂ : Svm.Account) : Prop where
  writable₀ : (instr.accounts.getD 0 default).isWritable = true
  writable₁ : (instr.accounts.getD 1 default).isWritable = true
  program : pk = Svm.Pubkey.tokenProgram
  growth : t.resizeDelta ≤ Svm.maxAccountDataAllocsPerTxn
  authLamports : a₂.lamports < 2 ^ 64

/-- Addresses whose four words agree are equal. -/
theorem pubkey_of_words {a b : Svm.Pubkey}
    (h : ∀ i, i < 4 → readU64LE a.bytes (8 * i) = readU64LE b.bytes (8 * i)) : a = b := by
  have bytes : ∀ j, j < 32 → a.bytes.get! j = b.bytes.get! j := by
    intro j hj
    have e := h (j / 8) (by omega)
    have ja := byte_of_read a.bytes (8 * (j / 8)) (j % 8) (Nat.mod_lt _ (by decide))
    have jb := byte_of_read b.bytes (8 * (j / 8)) (j % 8) (Nat.mod_lt _ (by decide))
    rw [show 8 * (j / 8) + j % 8 = j by omega] at ja jb
    rw [← ja, ← jb, e]
  have data : a.bytes = b.bytes := by
    apply ByteArray.ext
    apply Array.ext_getElem?
    intro j
    have sa : a.bytes.data.size = 32 := a.size_eq
    have sb : b.bytes.data.size = 32 := b.size_eq
    by_cases hj : j < 32
    · have e := bytes j hj
      rw [get!_eq_getElem?, get!_eq_getElem?, Array.getElem?_eq_getElem (by omega),
        Array.getElem?_eq_getElem (by omega)] at e
      rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)]
      exact congrArg some e
    · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
  cases a; cases b; simp_all

set_option maxRecDepth 48000 in
/-- The circuit's program words are the runtime's SPL Token program id. -/
theorem programWord_token : ∀ i, i < 4 →
    programWord i = (readU64LE Svm.Pubkey.tokenProgram.bytes (8 * i)).toBitVec := by
  decide

/-- **The program owns both accounts.** In a step of the registered relation,
    the accounts whose images the source and destination words are have the
    SPL Token program as owner. -/
theorem owner_of_relation {s x t : List Word} (rel : Relation transferStep ports s x t)
    {k₀ k₁ : Svm.Pubkey} {a₀ a₁ : Svm.Account} (src : AccountWords k₀ a₀ (view s x) srcW)
    (dst : AccountWords k₁ a₁ (view s x) dstW) :
    a₀.owner = Svm.Pubkey.tokenProgram ∧ a₁.owner = Svm.Pubkey.tokenProgram := by
  constructor
  · apply pubkey_of_words
    intro i hi
    apply UInt64.eq_of_toBitVec_eq
    rw [src.owner i hi, ← programWord_token i hi, ← (relation_program rel i hi).1]
    rfl
  · apply pubkey_of_words
    intro i hi
    apply UInt64.eq_of_toBitVec_eq
    rw [dst.owner i hi, ← programWord_token i hi, ← (relation_program rel i hi).2]
    rfl

/-- The transaction after the transfer: the data of the source and of the
    destination replaced. -/
def transferred (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (a₀ a₁ : Svm.Account) (d₀ d₁ : ByteArray) :
    Svm.TxnCtx :=
  (t.setAccount (instr.accounts.getD 0 default).indexInTxn { a₀ with data := d₀ }).setAccount
    (instr.accounts.getD 1 default).indexInTxn { a₁ with data := d₁ }

theorem contains_one (x y : Nat) (h : x ≠ y) : ((#[] : Array Nat).push x).contains y = false := by
  simp; omega

theorem contains_two (x₁ x₂ y : Nat) (h₁ : x₁ ≠ y) (h₂ : x₂ ≠ y) :
    (((#[] : Array Nat).push x₁).push x₂).contains y = false := by
  simp; omega

theorem getD_get? {α : Type} [Inhabited α] (xs : Array α) (j : Nat) (h : j < xs.size) :
    xs[j]? = some (xs.getD j default) := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
  rfl

set_option maxHeartbeats 1000000 in
/-- **The read-back of the Transfer buffer.** From the buffer the program
    left (the serialized input with the two balance words stored), the
    runtime writes the data of the source and the destination back and
    changes nothing else. -/
theorem transfer_deserialize (cfg : Svm.SerializeCfg) (hc : cfg.vasAdjust = false) {t : Svm.TxnCtx}
    {instr : Svm.InstrInfo} {pk k₀ k₁ k₂ : Svm.Pubkey} {a₀ a₁ a₂ : Svm.Account} {w : Nat → Word}
    {n : UInt64} (prog : t.programKey? instr = some pk)
    (call : TransferCall t instr k₀ k₁ k₂ a₀ a₁ a₂ w n) (src : AccountWords k₀ a₀ w srcW)
    (dst : AccountWords k₁ a₁ w dstW) (rules : TransferRules t instr pk a₂) (owner₀ : a₀.owner = pk)
    (owner₁ : a₁.owner = pk) {b : ByteArray}
    (R₀ : RecordAt b 8 (instr.accounts.getD 0 default).isSigner k₀ a₀)
    (R₁ : RecordAt b 10512 (instr.accounts.getD 1 default).isSigner k₁ a₁)
    (R₂ : RecordAt b 21016 (instr.accounts.getD 2 default).isSigner k₂ a₂) (y z : UInt64) :
    Svm.deserializeParameters cfg t instr false #[165, 165, a₂.data.size]
        (write64 (write64 b 160 y) 10664 z) =
      (.ok (), transferred t instr a₀ a₁ (recordData (write64 (write64 b 160 y) 10664 z) 8 165)
        (recordData (write64 (write64 b 160 y) 10664 z) 10512 165)) := by
  generalize hb' : write64 (write64 b 160 y) 10664 z = b'
  have count := call.count
  have ia₀ := getD_get? instr.accounts 0 (by omega)
  have ia₁ := getD_get? instr.accounts 1 (by omega)
  have ia₂ := getD_get? instr.accounts 2 (by omega)
  have ne₀₁ := fresh_ne instr.accounts 1 0 (by decide) (by omega) (call.fresh 1 (by decide))
  have ne₀₂ := fresh_ne instr.accounts 2 0 (by decide) (by omega) (call.fresh 2 (by decide))
  have ne₁₂ := fresh_ne instr.accounts 2 1 (by decide) (by omega) (call.fresh 2 (by decide))
  have big : (165 : Nat) ≤ Svm.maxPermittedDataLength := by decide
  have authSize := call.authSize
  have lam₀ : a₀.lamports < 2 ^ 64 := by rw [src.lamports]; exact (w srcW).isLt
  have lam₁ : a₁.lamports < 2 ^ 64 := by rw [dst.lamports]; exact (w dstW).isLt
  obtain ⟨l₀, n₀, f₀, o₀⟩ := record_after R₀ y z lam₀ (by rw [src.size]; decide) (by omega) (by omega)
  obtain ⟨l₁, n₁, f₁, o₁⟩ := record_after R₁ y z lam₁ (by rw [dst.size]; decide) (by omega) (by omega)
  obtain ⟨l₂, n₂, f₂, o₂⟩ := record_after R₂ y z rules.authLamports
    (by unfold Svm.maxPermittedDataLength at authSize; omega) (by omega) (by omega)
  rw [hb'] at l₀ n₀ f₀ o₀ l₁ n₁ f₁ o₁ l₂ n₂ f₂ o₂
  -- The states between the steps.
  let t₁ := t.setAccount (instr.accounts.getD 0 default).indexInTxn
    { a₀ with data := recordData b' 8 165 }
  let t₂ := t₁.setAccount (instr.accounts.getD 1 default).indexInTxn
    { a₁ with data := recordData b' 10512 165 }
  have acc₁ : t₁.accounts[(instr.accounts.getD 1 default).indexInTxn]? = some a₁ := by
    rw [setAccount_get _ call.acc₀, ite_eq_right ne₀₁]; exact call.acc₁
  have acc₂' : t₁.accounts[(instr.accounts.getD 2 default).indexInTxn]? = some a₂ := by
    rw [setAccount_get _ call.acc₀, ite_eq_right ne₀₂]; exact call.acc₂
  have acc₂ : t₂.accounts[(instr.accounts.getD 2 default).indexInTxn]? = some a₂ := by
    rw [setAccount_get _ acc₁, ite_eq_right ne₁₂]; exact acc₂'
  have step₀ := abiV1Step_data cfg hc instr #[165, 165, a₂.data.size] b' 0 8 #[] t _ a₀ ia₀
    call.acc₀ (by simp) (by rw [src.size]; rfl) l₀ n₀ (by rw [src.size]; exact big) f₀ o₀
    (.inl (canResize_ok ia₀ call.acc₀ prog rules.writable₀ owner₀
      (by rw [src.size]; exact big) rules.growth))
  rw [src.size, show 8 + Svm.AlignedRecord.dataOff + (Svm.maxPermittedDataIncrease + 165 +
    (Svm.Bytes.alignUp 165 Svm.bpfAlignOfU128 - 165)) + Svm.AlignedRecord.rentEpochSize = 10512
    from rfl] at step₀
  have step₁ := abiV1Step_data cfg hc instr #[165, 165, a₂.data.size] b' 1 10512
    (#[].push (instr.accounts.getD 0 default).indexInTxn) t₁ _ a₁ ia₁ acc₁
    (contains_one _ _ ne₀₁) (by rw [dst.size]; rfl) l₁ n₁
    (by rw [dst.size]; exact big) f₁ o₁
    (.inl (canResize_ok (t := t₁) ia₁ acc₁ prog rules.writable₁ owner₁
      (by rw [dst.size]; exact big) rules.growth))
  rw [dst.size, show 10512 + Svm.AlignedRecord.dataOff + (Svm.maxPermittedDataIncrease + 165 +
    (Svm.Bytes.alignUp 165 Svm.bpfAlignOfU128 - 165)) + Svm.AlignedRecord.rentEpochSize = 21016
    from rfl] at step₁
  have data₂ : recordData b' 21016 a₂.data.size = a₂.data := by
    have := (R₂.dataSeg.after y z (by omega) (by omega)).extract
    rw [hb'] at this
    exact this
  have step₂ := abiV1Step_data cfg hc instr #[165, 165, a₂.data.size] b' 2 21016
    ((#[].push (instr.accounts.getD 0 default).indexInTxn).push
      (instr.accounts.getD 1 default).indexInTxn) t₂ _ a₂ ia₂ acc₂
    (contains_two _ _ _ ne₀₂ ne₁₂) rfl l₂ n₂ authSize f₂ o₂
    (.inr data₂)
  rw [data₂, setAccount_self acc₂] at step₂
  have loop := forIn_three (Svm.Deserialize.abiV1Step cfg instr #[165, 165, a₂.data.size] b')
    step₀ step₁ step₂
  unfold Svm.deserializeParameters
  simp only [Bool.false_eq_true, ite_false]
  unfold Svm.Deserialize.abiV1
  rw [count, M_bind_ok _ _ loop]
  rfl

/-- The image after the stores of an account whose record's header and
    padding the stores do not touch. -/
theorem AccountWords.after {b : ByteArray} {h : Nat} {signer : Bool} {k : Svm.Pubkey}
    {a : Svm.Account} {w : Nat → Word} {o : Nat} (r : RecordAt b h signer k a) (y z : UInt64)
    (img : ImageAt (write64 (write64 b 160 y) 10664 z) h w o) (lam : a.lamports < 2 ^ 64)
    (size : a.data.size = 165) (d₁ : h + 88 ≤ 160 ∨ 168 ≤ h) (d₂ : h + 88 ≤ 10664 ∨ 10672 ≤ h)
    (p₁ : h + 256 ≤ 160 ∨ 168 ≤ h + 253) (p₂ : h + 256 ≤ 10664 ∨ 10672 ≤ h + 253) :
    AccountWords k { a with data := recordData (write64 (write64 b 160 y) 10664 z) h 165 } w o :=
  AccountWords.of_buffer img (by rw [write64_size, write64_size]; have := r.fits; omega)
    (by rw [read_after _ _ _ _ (by omega) (by omega)]; exact r.lamports) lam
    (by rw [get_after _ _ _ _ (by omega) (by omega)]; exact r.executable)
    (fun i hi => by rw [read_after _ _ _ _ (by omega) (by omega)]; exact r.owner i hi)
    (fun i hi => by rw [read_after _ _ _ _ (by omega) (by omega)]; exact r.key i hi)
    (fun i lo hi => by
      rw [get_after _ _ _ _ (by omega) (by omega)]; exact r.pad i (by omega) (by omega))

/-- The meter after 76 instructions, read through trjitt's signed counter. -/
theorem cu_after {c c' : Nat} {j : Int64} (hc : c < 2 ^ 63) (h76 : 76 ≤ c) (hc' : c' < 2 ^ 63)
    (e₁ : j = Int64.ofInt (c : Int) - 76) (e₂ : j = Int64.ofInt (c' : Int)) : c' = c - 76 := by
  have e := congrArg Int64.toInt (e₂.symm.trans e₁)
  rw [Int64.toInt_sub, Int64.toInt_ofInt, Int64.toInt_ofInt,
    Int.bmod_eq_of_le (n := (c' : Int)) (by simp) (by simp [Int64.size]; omega),
    Int.bmod_eq_of_le (n := (c : Int)) (by simp) (by simp [Int64.size]; omega),
    show (76 : Int64).toInt = 76 from rfl,
    Int.bmod_eq_of_le (by simp; omega) (by simp; omega)] at e
  omega

/-! ## The instruction -/

set_option maxHeartbeats 1000000 in
/-- **A step of the Transfer circuit is `Svm.bpfExecute` of the instruction.** -/
theorem transfer_bpfExecute {s x tt : List Word} (rel : Relation transferStep ports s x tt)
    (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) {t : Svm.TxnCtx} {instr : Svm.InstrInfo}
    {pk k₀ k₁ k₂ : Svm.Pubkey} {a₀ a₁ a₂ : Svm.Account} {n : UInt64}
    (prog : t.programKey? instr = some pk)
    (call : TransferCall t instr k₀ k₁ k₂ a₀ a₁ a₂ (view s x) n)
    (src : AccountWords k₀ a₀ (view s x) srcW) (dst : AccountWords k₁ a₁ (view s x) dstW)
    (rules : TransferRules t instr pk a₂) (cu : Nat) (hcu : cu < 2 ^ 63)
    (heap : 32768 ≤ env.heapSize) (heapMax : env.heapSize ≤ Svm.heapMax)
    (budget : Svm.heapCost env.heapSize + 76 ≤ cu) :
    ∃ d₀ d₁,
      Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
        ⟨transferred t instr a₀ a₁ d₀ d₁, cu - Svm.heapCost env.heapSize - 76, .ok ()⟩ ∧
      AccountWords k₀ { a₀ with data := d₀ } (view tt x) srcW ∧
      AccountWords k₁ { a₁ with data := d₁ } (view tt x) dstW := by
  have hvas : (Svm.SerializeCfg.ofFeatures env.features).vasAdjust = false := rc.progRel.vas
  obtain ⟨sr, ok, input, regions, layout, small, addr, pre, R₀, R₁, R₂⟩ :=
    transfer_input (Svm.SerializeCfg.ofFeatures env.features) hvas prog call src dst
  generalize hr2 : UInt64.ofNat
    (if env.features.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0) =
    r2
  generalize hcost : Svm.heapCost env.heapSize = cost at budget ⊢
  have hb76 : (76 : Int64).toInt ≤ (Int64.ofInt ((cu - cost : Nat) : Int)).toInt := by
    rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by simp [Int64.size])
      (by simp [Int64.size]; omega)]
    simp; omega
  obtain ⟨out, run, r0, left, stores, post, -⟩ :=
    relation_executes rel rc.trj layout defaultSyscallHandler (Int64.ofInt ((cu - cost : Nat) : Int))
      0 hb76 r2
  have start := start_rel rc (cu - cost) (by omega) env.heapSize heap
    (by unfold Svm.heapMax at heapMax; omega) (wholeInput sr.buffer) sr.buffer rfl rfl rfl
    (Nat.le_refl _) small r2 t.resizeDelta
  obtain ⟨sv', hrun, hs'⟩ :=
    runRefinesWithoutSyscalls rc.trj.prog _ Svm.noSyscalls _ _ out _ () rc.progRel start run
  have resize := run_resize hrun rc.progRel.vas
  obtain ⟨r', hin, -, hdata, -⟩ := hs'.mem.input
  have any := run_any_handler hrun
    (Svm.syscallHandler env.features (rc.loaded.toProgram env.features).memCfg invoke)
  -- The state the run ends in.
  have status : (sv'.getReg 0).toNat = 0 := by
    rw [← hs'.reg 0 (by decide)]
    exact congrArg UInt64.toNat r0
  have left' : sv'.cu = cu - cost - 76 :=
    cu_after (by omega) (by omega) hs'.cuSmall left hs'.cu
  have hbuf : r'.data = write64 (write64 sr.buffer 160 (U (view tt x 9))) 10664 (U (view tt x 40)) :=
    hdata.trans stores
  have pull : Svm.pullAccounts sr.regions instr t sv'.mem = t := by
    have : sv'.mem.resizeDelta = t.resizeDelta := resize
    simp [Svm.pullAccounts, regions, hin, wholeRegion, this]
  have after : sr.bufferAfter sv'.mem.input =
      write64 (write64 sr.buffer 160 (U (view tt x 9))) 10664 (U (view tt x 40)) := by
    have size : sr.buffer.size = r'.data.size := by rw [hbuf, write64_size, write64_size]
    simp only [Svm.Serialized.bufferAfter, regions, hin, wholeRegion]
    simp
    rw [copySlice_full _ _ size, hbuf]
  obtain ⟨owner₀, owner₁⟩ := owner_of_relation rel src dst
  have des := transfer_deserialize (Svm.SerializeCfg.ofFeatures env.features) hvas prog call src dst
    rules (owner₀.trans rules.program.symm) (owner₁.trans rules.program.symm) R₀ R₁ R₂
    (U (view tt x 9)) (U (view tt x 40))
  have post' : SolanaLift.Transfer.Serialized n
      (write64 (write64 sr.buffer 160 (U (view tt x 9))) 10664 (U (view tt x 40))) (view tt x) srcW
      dstW := stores ▸ post
  refine ⟨_, _, ?_,
    AccountWords.after R₀ _ _ post'.src (by rw [src.lamports]; exact (view s x srcW).isLt) src.size
      (by omega) (by omega) (by omega) (by omega),
    AccountWords.after R₁ _ _ post'.dst (by rw [dst.lamports]; exact (view s x dstW).isLt) dst.size
      (by omega) (by omega) (by omega) (by omega)⟩
  simp only [Svm.bpfExecute, ok, hcost, pure_bind, Id.run, show ¬ cost > cu by omega,
    show ¬ env.heapSize > Svm.heapMax by omega, ite_false, input, hr2, any, Svm.bpfReturn, pull,
    status, ne_eq, not_true_eq_false, after, pre, des, left']
  rfl

end SolanaLift.Refine
