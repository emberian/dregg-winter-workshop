import SolanaLift.Refine.Records
import SolanaLift.Refine.Syscalls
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
`run_keyRel` (the lifted run is a completed `Svm.run` under the runtime's
syscall handler, with the growth total untouched; `bpfExecute_of_runWith`
takes any trjitt handler whose keys meet `KeyRel`), and `abiV1Step_data`
three times (the read-back writes the two changed data fields and nothing
else).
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

/-- The Transfer leaf's three accounts by position: source, destination,
    authority. -/
def transferAcc {α : Type} (a₀ a₁ a₂ : α) : Nat → α
  | 0 => a₀
  | 1 => a₁
  | _ => a₂

set_option maxHeartbeats 1000000 in
/-- **The read-back of the Transfer buffer.** From the buffer the program
    left (the serialized input with the two balance words stored), the
    runtime writes each account's record data back (`writeBack`); the
    authority's record keeps its data. -/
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
      (.ok (), writeBack t instr (write64 (write64 b 160 y) 10664 z) (transferAcc a₀ a₁ a₂)
        instr.accounts.size) ∧
      recordData (write64 (write64 b 160 y) 10664 z) (recOff (transferAcc a₀ a₁ a₂) 2) a₂.data.size =
        a₂.data := by
  have count := call.count
  let a : Nat → Svm.Account := transferAcc a₀ a₁ a₂
  have off₁ : recOff a 1 = 10512 := by
    show 8 + (Layout.aligned a₀.data.size + 10336) = 10512
    rw [src.size]; rfl
  have off₂ : recOff a 2 = 21016 := by
    show 8 + (Layout.aligned a₀.data.size + 10336) + (Layout.aligned a₁.data.size + 10336) = 21016
    rw [src.size, dst.size]; rfl
  have below : ∀ i, i < instr.accounts.size → i = 0 ∨ i = 1 ∨ i = 2 := fun i hi => by omega
  have hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (a i) := by
    intro i hi
    rcases below i hi with rfl | rfl | rfl
    · exact call.acc₀
    · exact call.acc₁
    · exact call.acc₂
  have authSize := call.authSize
  unfold Svm.maxPermittedDataLength at authSize
  have data₂ : recordData (write64 (write64 b 160 y) 10664 z) 21016 a₂.data.size = a₂.data :=
    (R₂.dataSeg.after y z (by omega) (by omega)).extract
  have fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none :=
    fun i hi => call.fresh i (by omega)
  have hres := deserialize_frame cfg hc t instr #[165, 165, a₂.data.size] b
    (write64 (write64 b 160 y) 10664 z) a prog rules.growth fresh hacc
    (fun i hi => by
      rcases below i hi with rfl | rfl | rfl
      · show (165 : Nat) = a₀.data.size; rw [src.size]
      · show (165 : Nat) = a₁.data.size; rw [dst.size]
      · rfl)
    (fun i hi => by
      rcases below i hi with rfl | rfl | rfl
      · exact ⟨_, _, R₀⟩
      · exact ⟨_, _, by rw [off₁]; exact R₁⟩
      · exact ⟨_, _, by rw [off₂]; exact R₂⟩)
    (fun i hi => by
      rcases below i hi with rfl | rfl | rfl
      · show a₀.lamports < 2 ^ 64; rw [src.lamports]; exact (w srcW).isLt
      · show a₁.lamports < 2 ^ 64; rw [dst.lamports]; exact (w dstW).isLt
      · exact rules.authLamports)
    (fun i hi => by
      unfold Svm.maxPermittedDataLength
      rcases below i hi with rfl | rfl | rfl
      · show a₀.data.size ≤ _; rw [src.size]; decide
      · show a₁.data.size ≤ _; rw [dst.size]; decide
      · exact authSize)
    (by rw [write64_size, write64_size])
    (fun j hj => by
      have h₀ : ¬ (8 + 88 ≤ j ∧ j < 8 + 88 + a₀.data.size) := hj 0 (by omega)
      have h₁ : ¬ (recOff a 1 + 88 ≤ j ∧ j < recOff a 1 + 88 + a₁.data.size) := hj 1 (by omega)
      rw [src.size] at h₀
      rw [off₁, dst.size] at h₁
      exact get_after _ _ _ _ (by omega) (by omega))
    (fun i hi => by
      rcases below i hi with rfl | rfl | rfl
      · exact .inl ⟨rules.writable₀, owner₀⟩
      · exact .inl ⟨rules.writable₁, owner₁⟩
      · exact .inr (by rw [off₂]; exact data₂))
  exact ⟨hres, by rw [off₂]; exact data₂⟩

/-- The image after two word stores, at `i` and `j`, of an account whose
    record's header and padding the stores do not touch. -/
theorem AccountWords.after {b : ByteArray} {h i j : Nat} {signer : Bool} {k : Svm.Pubkey}
    {a : Svm.Account} {w : Nat → Word} {o : Nat} (r : RecordAt b h signer k a) (y z : UInt64)
    (img : ImageAt (write64 (write64 b i y) j z) h w o) (lam : a.lamports < 2 ^ 64)
    (size : a.data.size = 165) (d₁ : h + 88 ≤ i ∨ i + 8 ≤ h) (d₂ : h + 88 ≤ j ∨ j + 8 ≤ h)
    (p₁ : h + 256 ≤ i ∨ i + 8 ≤ h + 253) (p₂ : h + 256 ≤ j ∨ j + 8 ≤ h + 253) :
    AccountWords k { a with data := recordData (write64 (write64 b i y) j z) h 165 } w o :=
  AccountWords.of_buffer img (by rw [write64_size, write64_size]; have := r.fits; omega)
    (by rw [read_after _ _ _ _ (by omega) (by omega)]; exact r.lamports) lam
    (by rw [get_after _ _ _ _ (by omega) (by omega)]; exact r.executable)
    (fun i hi => by rw [read_after _ _ _ _ (by omega) (by omega)]; exact r.owner i hi)
    (fun i hi => by rw [read_after _ _ _ _ (by omega) (by omega)]; exact r.key i hi)
    (fun i lo hi => by
      rw [get_after _ _ _ _ (by omega) (by omega)]; exact r.pad i (by omega) (by omega))

/-- The meter after `N` instructions, read through trjitt's signed counter. -/
theorem cu_after {c c' N : Nat} {j : Int64} (hc : c < 2 ^ 63) (hN : N ≤ c) (hc' : c' < 2 ^ 63)
    (e₁ : j = Int64.ofInt (c : Int) - OfNat.ofNat N) (e₂ : j = Int64.ofInt (c' : Int)) :
    c' = c - N := by
  have e := congrArg Int64.toInt (e₂.symm.trans e₁)
  rw [Int64.toInt_sub, Int64.toInt_ofInt, Int64.toInt_ofInt, Int64.toInt_ofNat,
    Int.bmod_eq_of_le (n := (c' : Int)) (by simp) (by simp [Int64.size]; omega),
    Int.bmod_eq_of_le (n := (c : Int)) (by simp) (by simp [Int64.size]; omega),
    Int.bmod_eq_of_le (n := (N : Int)) (by simp) (by simp [Int64.size]; omega),
    Int.bmod_eq_of_le (by simp; omega) (by simp; omega)] at e
  omega

/-! ## A run that returns zero, read back -/

theorem zip_singleton {α β : Type} (d : α) (a : Array β) (h : 0 < a.size) :
    (#[d] : Array α).zip a = #[(d, a[0])] := by
  rcases a with ⟨l⟩
  cases l with
  | nil => simp at h
  | cons x xs => simp [Array.zip]

set_option maxHeartbeats 1000000 in
/-- **`Svm.bpfExecute` of a certified program, from one run.** The runtime
    serializes the instruction into one writable region holding buffer `b`
    (`ok`, `input`, `regions`; for the aligned layout with copied data,
    `serialize_legacy`). If, from the state the runtime starts the program in
    (with the instruction-data address it passes in r2), trjitt's machine
    runs the certified program under the handler `sysJ` to a normal exit
    after `N` instructions with `code` in r0 and the input region holding
    `B'` of the same size, then `Svm.bpfExecute` charges the heap cost and
    `N`, and: with `code = 0` it succeeds with the runtime's read-back `t'` of
    `B'`; with any other code it fails with the program error the runtime
    makes of `code`, the transaction's accounts as they were.

    `hk` is what each key of `sysJ` must meet against the runtime's handler:
    `keyRel_default` for a run without syscalls (`bpfExecute_of_run`), the
    per-key lemmas of `SolanaLift.Refine.SyscallKeys` for the memory and log
    syscalls (`SolanaLift.Refine.bpfExecute_of_path`). Program-independent:
    each leaf supplies its layout, its run (from its path certificate,
    transported by `RuntimeCertificate.same`) and, for `code = 0`, its
    read-back (`deserialize_frame`). -/
theorem bpfExecute_of_runWith (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) {sysJ : SyscallHandler}
    (hk : ∀ key, KeyRel (rc.loaded.toProgram env.features) Eq key sysJ
      (Svm.syscallHandler env.features (rc.loaded.toProgram env.features).memCfg invoke))
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {sr : Svm.Serialized}
    (ok : Svm.serializeParameters (Svm.SerializeCfg.ofFeatures env.features) t instr false = .ok sr)
    (input : sr.inputRegions t instr = #[wholeInput sr.buffer])
    (regions : sr.regions = #[wholeRegion sr.buffer.size]) (small : sr.buffer.size < 2 ^ 32)
    (cu N : Nat) (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize)
    (heapMax : env.heapSize ≤ Svm.heapMax) (budget : Svm.heapCost env.heapSize + N ≤ cu)
    {B' : ByteArray} {t' : Svm.TxnCtx} (code : UInt64) (size : B'.size = sr.buffer.size)
    (run : ∃ out : VmState, ∃ F : Nat, runFuel rc.prog sysJ F
        (MainnetBench.scenarioVm rc.image rc.prog sr.buffer
          (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int))
          (UInt64.ofNat (if env.features.active .provide_instruction_data_offset_in_vm_r2 then
            sr.instrDataAddr else 0))) = .halt .ok out ∧
      out.getReg 0 = code ∧
      out.cu = Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int) - OfNat.ofNat N ∧
      out.mem.input.data = B')
    (back : code = 0 → Svm.deserializeParameters (Svm.SerializeCfg.ofFeatures env.features) t instr
      false sr.preLens B' = (.ok (), t')) :
    Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      if code = 0 then ⟨t', cu - Svm.heapCost env.heapSize - N, .ok ()⟩
      else ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError code.toNat)⟩ := by
  generalize hr2 : UInt64.ofNat
    (if env.features.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0) =
    r2 at run
  obtain ⟨out, F, hrun₀, r0, left, hB⟩ := run
  generalize hcost : Svm.heapCost env.heapSize = cost at budget hrun₀ left ⊢
  have start := start_rel rc (cu - cost) (by omega) env.heapSize heap
    (by unfold Svm.heapMax at heapMax; omega) (wholeInput sr.buffer) sr.buffer rfl rfl rfl
    (Nat.le_refl _) small r2 t.resizeDelta
  let ctx : Svm.InvokeCtx :=
    { features := env.features, txn := t, instr := instr, isDeprecated := false
      sysvars := env.sysvars, epochStakes := env.epochStakes, accMetas := sr.metas
      regions := sr.regions }
  obtain ⟨sv', c', any, hc', hs', resize⟩ := run_keyRel rc.progRel hk (I := (· = ctx))
    (fun a b ha hb => hb ▸ ha) start rfl hrun₀
  subst hc'
  simp only [ctx] at any
  obtain ⟨h0, -⟩ := input_first hs'.mem
  have hdata : sv'.mem.input[0].data = out.mem.input.data := (hs'.mem.input 0 h0).data.symm
  have hz : sr.regions.zip sv'.mem.input =
      #[(wholeRegion sr.buffer.size, sv'.mem.input[0])] := by
    rw [regions]; exact zip_singleton _ _ h0
  have status : (sv'.getReg 0).toNat = code.toNat := by
    rw [← hs'.reg 0 (by decide)]
    exact congrArg UInt64.toNat r0
  have left' : sv'.cu = cu - cost - N :=
    cu_after (by omega) (by omega) hs'.cuSmall left hs'.cu
  have hbuf : sv'.mem.input[0].data = B' := hdata.trans hB
  have pull : Svm.pullAccounts sr.regions instr t sv'.mem = t := by
    have : sv'.mem.resizeDelta = t.resizeDelta := resize
    unfold Svm.pullAccounts
    rw [hz]
    simp [wholeRegion, this]
  have after : sr.bufferAfter sv'.mem.input = B' := by
    have sz : sr.buffer.size = sv'.mem.input[0].data.size := by rw [hbuf, size]
    unfold Svm.Serialized.bufferAfter
    rw [hz]
    simp only [wholeRegion]
    simp
    rw [copySlice_full _ _ sz, hbuf]
  by_cases hc : code = 0
  · subst hc
    simp only [Svm.bpfExecute, ok, hcost, pure_bind, Id.run, show ¬ cost > cu by omega,
      show ¬ env.heapSize > Svm.heapMax by omega, ite_false, input, hr2, any, Svm.bpfReturn, pull,
      status, UInt64.toNat_zero, ne_eq, not_true_eq_false, after, back rfl, left', ite_true]
    rfl
  · have hne : code.toNat ≠ 0 := fun e => hc (UInt64.toNat_inj.mp e)
    simp only [Svm.bpfExecute, ok, hcost, pure_bind, Id.run, show ¬ cost > cu by omega,
      show ¬ env.heapSize > Svm.heapMax by omega, ite_false, input, hr2, any, Svm.bpfReturn, pull,
      status, ne_eq, hne, not_false_eq_true, ite_true, left', hc]
    rfl

/-- **`Svm.bpfExecute` of a certified program, from one run without
    syscalls that returns zero**: `bpfExecute_of_runWith` at trjitt's handler
    that stops at every syscall, for a run that returns 0 from every
    instruction-data address. -/
theorem bpfExecute_of_run (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) {t : Svm.TxnCtx} {instr : Svm.InstrInfo}
    {sr : Svm.Serialized}
    (ok : Svm.serializeParameters (Svm.SerializeCfg.ofFeatures env.features) t instr false = .ok sr)
    (input : sr.inputRegions t instr = #[wholeInput sr.buffer])
    (regions : sr.regions = #[wholeRegion sr.buffer.size]) (small : sr.buffer.size < 2 ^ 32)
    (cu N : Nat) (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize)
    (heapMax : env.heapSize ≤ Svm.heapMax) (budget : Svm.heapCost env.heapSize + N ≤ cu)
    {B' : ByteArray} {t' : Svm.TxnCtx} (size : B'.size = sr.buffer.size)
    (run : ∀ r2 : UInt64, ∃ out : VmState, ∃ F : Nat, runFuel rc.prog defaultSyscallHandler F
        (MainnetBench.scenarioVm rc.image rc.prog sr.buffer
          (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)) r2) = .halt .ok out ∧
      out.getReg 0 = 0 ∧
      out.cu = Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int) - OfNat.ofNat N ∧
      out.mem.input.data = B')
    (back : Svm.deserializeParameters (Svm.SerializeCfg.ofFeatures env.features) t instr false
      sr.preLens B' = (.ok (), t')) :
    Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      ⟨t', cu - Svm.heapCost env.heapSize - N, .ok ()⟩ :=
  (bpfExecute_of_runWith invoke env rc (keyRel_default _ _ · _) ok input regions small cu N hcu heap
    heapMax budget 0 size (run _) (fun _ => back)).trans (ite_eq_left rfl)

/-! ## The instruction -/

set_option maxHeartbeats 1000000 in
/-- **A step of the Transfer circuit is `Svm.bpfExecute` of the instruction.**
    It returns the transaction's accounts written back from a buffer whose
    source and destination records hold the images of `tt`; each record's
    data keeps its account's size, and the authority's keeps its data. -/
theorem transfer_bpfExecute {s x tt : List Word} (rel : Relation transferStep ports s x tt)
    (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) (tc : Decompile.SplToken.Certificate elf)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo}
    {pk k₀ k₁ k₂ : Svm.Pubkey} {a₀ a₁ a₂ : Svm.Account} {n : UInt64}
    (prog : t.programKey? instr = some pk)
    (call : TransferCall t instr k₀ k₁ k₂ a₀ a₁ a₂ (view s x) n)
    (src : AccountWords k₀ a₀ (view s x) srcW) (dst : AccountWords k₁ a₁ (view s x) dstW)
    (rules : TransferRules t instr pk a₂) (cu : Nat) (hcu : cu < 2 ^ 63)
    (heap : 32768 ≤ env.heapSize) (heapMax : env.heapSize ≤ Svm.heapMax)
    (budget : Svm.heapCost env.heapSize + 76 ≤ cu)
    (hvas : (Svm.SerializeCfg.ofFeatures env.features).vasAdjust = false) :
    ∃ B' : ByteArray,
      Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
        ⟨writeBack t instr B' (transferAcc a₀ a₁ a₂) instr.accounts.size,
          cu - Svm.heapCost env.heapSize - 76, .ok ()⟩ ∧
      AccountWords k₀ { a₀ with data := recordData B' 8 165 } (view tt x) srcW ∧
      AccountWords k₁ { a₁ with data := recordData B' 10512 165 } (view tt x) dstW ∧
      (∀ i, i < instr.accounts.size →
        (recordData B' (recOff (transferAcc a₀ a₁ a₂) i) (transferAcc a₀ a₁ a₂ i).data.size).size =
          (transferAcc a₀ a₁ a₂ i).data.size) ∧
      recordData B' (recOff (transferAcc a₀ a₁ a₂) 2) a₂.data.size = a₂.data := by
  obtain ⟨sr, ok, input, regions, layout, small, addr, pre, R₀, R₁, R₂⟩ :=
    transfer_input (Svm.SerializeCfg.ofFeatures env.features) hvas prog call src dst
  have cost₀ : (76 : Int64).toInt ≤ (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)).toInt := by
    rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by simp [Int64.size])
      (by simp [Int64.size]; omega)]
    simp; omega
  obtain ⟨hi, hp⟩ := rc.transfer tc hvas
  -- The run, the same for every instruction-data address.
  have run : ∀ r2 : UInt64, ∃ out : VmState, ∃ F : Nat, runFuel rc.prog defaultSyscallHandler F
        (MainnetBench.scenarioVm rc.image rc.prog sr.buffer
          (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)) r2) = .halt .ok out ∧
      out.getReg 0 = 0 ∧
      out.cu = Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int) - OfNat.ofNat 76 ∧
      out.mem.input.data = write64 (write64 sr.buffer 160 (U (view tt x 9))) 10664
        (U (view tt x 40)) := by
    intro r2
    obtain ⟨out, run, r0, left, stores, -, -⟩ :=
      relation_executes rel tc layout defaultSyscallHandler
        (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)) 0 cost₀ r2
    rw [hi, hp] at run
    exact ⟨out, _, run, r0, left, stores⟩
  -- The read-back, from what the run leaves.
  obtain ⟨owner₀, owner₁⟩ := owner_of_relation rel src dst
  obtain ⟨des, kept₂⟩ := transfer_deserialize (Svm.SerializeCfg.ofFeatures env.features) hvas prog call
    src dst rules (owner₀.trans rules.program.symm) (owner₁.trans rules.program.symm) R₀ R₁ R₂
    (U (view tt x 9)) (U (view tt x 40))
  rw [← pre] at des
  obtain ⟨out₀, -, -, -, stores, post, -⟩ :=
    relation_executes rel tc layout defaultSyscallHandler
      (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)) 0 cost₀ 0
  have post' : SolanaLift.Transfer.Serialized n
      (write64 (write64 sr.buffer 160 (U (view tt x 9))) 10664 (U (view tt x 40))) (view tt x) srcW
      dstW := stores ▸ post
  have count := call.count
  have size' : (write64 (write64 sr.buffer 160 (U (view tt x 9))) 10664 (U (view tt x 40))).size =
      sr.buffer.size := by rw [write64_size, write64_size]
  refine ⟨_, bpfExecute_of_run invoke env rc ok input regions small cu 76 hcu heap heapMax budget
      size' run des,
    AccountWords.after R₀ _ _ post'.src (by rw [src.lamports]; exact (view s x srcW).isLt) src.size
      (by omega) (by omega) (by omega) (by omega),
    AccountWords.after R₁ _ _ post'.dst (by rw [dst.lamports]; exact (view s x dstW).isLt) dst.size
      (by omega) (by omega) (by omega) (by omega), fun i hi => ?_, kept₂⟩
  have fits : ∀ j, j < 3 → recOff (transferAcc a₀ a₁ a₂) j + 88 + (transferAcc a₀ a₁ a₂ j).data.size ≤
      sr.buffer.size := by
    intro j hj
    have off₁ : recOff (transferAcc a₀ a₁ a₂) 1 = 10512 := by
      show 8 + (Layout.aligned a₀.data.size + 10336) = 10512
      rw [src.size]; rfl
    have off₂ : recOff (transferAcc a₀ a₁ a₂) 2 = 21016 := by
      show 8 + (Layout.aligned a₀.data.size + 10336) + (Layout.aligned a₁.data.size + 10336) = 21016
      rw [src.size, dst.size]; rfl
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · have := R₀.fits; show 8 + 88 + a₀.data.size ≤ _; omega
    · have := R₁.fits; rw [off₁]; show 10512 + 88 + a₁.data.size ≤ _; omega
    · have := R₂.fits; rw [off₂]; show 21016 + 88 + a₂.data.size ≤ _; omega
  have f := fits i (by omega)
  unfold recordData
  rw [ByteArray.size_extract, size',
    show recOff (transferAcc a₀ a₁ a₂) i + Svm.AlignedRecord.dataOff = recOff (transferAcc a₀ a₁ a₂) i + 88 from rfl]
  omega

end SolanaLift.Refine
