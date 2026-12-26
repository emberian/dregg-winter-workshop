import SolanaLift.Compile.BushelSound
import SolanaLift.Compile.BushelSvm

/-!
# The principal registry on Solana: what the runtime does to the registry's accounts

`register_bpfExecute`: `Svm.bpfExecute` of the program `Svm.Elf.load` makes of the ELF compiled
from the registry's program (`Principal.regProgram root`), on an instruction that names a
signer, the root account and a principal account (`RegCall`), does to the two accounts what
`Principal.register` says:

* when the signer signed and account `1` is the root (its key is `root`) and `register` of the
  signer's key on the counter and the principal account's words is `some s`, it succeeds, and the
  root's data becomes `s.next` and the principal account's data `s.key` then `s.id`, nothing else
  changing;
* when the signer signed, account `1` is the root and `register` is `none` (the principal
  account is not zeros, or the counter is at its last value), it fails with `rejectCode`;
* when account `0` did not sign, it fails with `3`; when it signed and account `1` is not the
  root, it fails with `6`; nothing changes in either case.

The other checks of `regPre` (codes `2`, `4`, `5`, `7`, `8`, `9`, `10`: the shape of the
instruction) hold of every `RegCall` (`reg_checks`).

The proof is the three-account sibling of `cell_bpfExecute`: `reg_input` (the runtime's
serialization), `reg_checks`, `cellFun_run` at the frame `slotFrame` with `regLayout_slotFits`,
trjitt's `compileToElf_start_stepBound`, `bpfExecute_of_runWith` and `deserialize_frame` for the
two accounts written.
-/

namespace SolanaLift.Compile.Principal

open PanZk.Bushel PanZk.Pancake PanZk.Compile PanZk.Bushel.Kit
open SolanaLift.Compile.Bushel
open Trjitt Trjitt.Lcnf Trjitt.Sbpf Trjitt.Decompile
open SolanaLift.Refine

set_option autoImplicit false

/-- A 32-byte address as a key of four words. -/
def addrKey (x : Addr) : D4 := ⟨x.a.toBitVec, x.b.toBitVec, x.c.toBitVec, x.d.toBitVec⟩

/-- The offsets of a registration, as numbers. -/
theorem reg_offs : rootRecOff = 10344 ∧ acctRecOff = 20688 ∧ regIxLenOff = 31064 := by
  unfold regIxLenOff acctRecOff rootRecOff
  omega

/-! ## The runtime's input for a registration -/

/-- A registration as the runtime holds it: three account positions, none repeating an earlier
    one, resolving to the signer `aa` (no data), the root account `ra` and the principal account
    `pa`, with their keys; no instruction data.

    Discharged by the transaction (accounts, keys, data) and transaction loading (the positions
    resolve). -/
structure RegCall (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (ka kr kp : Svm.Pubkey)
    (aa ra pa : Svm.Account) : Prop where
  count : instr.accounts.size = 3
  fresh : ∀ i, i < 3 →
    Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none
  acc₀ : t.accounts[(instr.accounts.getD 0 default).indexInTxn]? = some aa
  acc₁ : t.accounts[(instr.accounts.getD 1 default).indexInTxn]? = some ra
  acc₂ : t.accounts[(instr.accounts.getD 2 default).indexInTxn]? = some pa
  key₀ : t.keys[(instr.accounts.getD 0 default).indexInTxn]? = some ka
  key₁ : t.keys[(instr.accounts.getD 1 default).indexInTxn]? = some kr
  key₂ : t.keys[(instr.accounts.getD 2 default).indexInTxn]? = some kp
  signerSize : aa.data.size = 0
  ixSize : instr.data.size = 0

/-- The serialized input of a registration: the account count, the three records at the offsets
    `Principal` names, and the instruction data's length `0`. -/
structure RegBuf (b : ByteArray) (instr : Svm.InstrInfo) (ka kr kp : Svm.Pubkey)
    (aa ra pa : Svm.Account) : Prop where
  big : regIxLenOff + 8 ≤ b.size
  small : b.size < 2 ^ 32
  r₀ : RecordAt b 8 (instr.accounts.getD 0 default).isSigner ka aa
  r₁ : RecordAt b rootRecOff (instr.accounts.getD 1 default).isSigner kr ra
  r₂ : RecordAt b acctRecOff (instr.accounts.getD 2 default).isSigner kp pa
  cnt : readU64LE b 0 = 3
  ixLen : readU64LE b regIxLenOff = 0

/-- **The runtime serializes a registration into the input `regLayout` and `regPre` read.**
    Under the aligned layout with copied data: one writable region at offset 0 holding the whole
    buffer, under 4 GiB; the data lengths `0, 8, 40`; and `RegBuf`. -/
theorem reg_input (cfg : Svm.SerializeCfg) (hc : cfg.vasAdjust = false)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {pk ka kr kp : Svm.Pubkey}
    {aa ra pa : Svm.Account} (prog : t.programKey? instr = some pk)
    (call : RegCall t instr ka kr kp aa ra pa) (hr : ra.data.size = 8) (hp : pa.data.size = 40) :
    ∃ sr, Svm.serializeParameters cfg t instr false = .ok sr ∧
      sr.inputRegions t instr = #[wholeInput sr.buffer] ∧
      sr.regions = #[wholeRegion sr.buffer.size] ∧
      sr.preLens = #[0, 8, 40] ∧
      RegBuf sr.buffer instr ka kr kp aa ra pa := by
  have res : Resolves t instr := by
    intro i hi _
    rw [call.count] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact ⟨by rw [call.acc₀]; rfl, by rw [call.key₀]; rfl⟩
    · exact ⟨by rw [call.acc₁]; rfl, by rw [call.key₁]; rfl⟩
    · exact ⟨by rw [call.acc₂]; rfl, by rw [call.key₂]; rfl⟩
  obtain ⟨sr, ok, input, regions, buf, -, preSize, pre⟩ :=
    serialize_legacy cfg hc t instr pk (by rw [call.count]; decide) prog res
  have tailSize := legacyTail_size_le cfg.directAccountPointers t instr
  generalize legacyTail cfg.directAccountPointers t instr = tail at buf tailSize
  have r₀ : legacyRecord t instr 0 =
      fullRecord (instr.accounts.getD 0 default).isSigner (instr.accounts.getD 0 default).isWritable
        ka aa := legacyRecord_fresh (call.fresh 0 (by decide)) call.acc₀ call.key₀
  have r₁ : legacyRecord t instr 1 =
      fullRecord (instr.accounts.getD 1 default).isSigner (instr.accounts.getD 1 default).isWritable
        kr ra := legacyRecord_fresh (call.fresh 1 (by decide)) call.acc₁ call.key₁
  have r₂ : legacyRecord t instr 2 =
      fullRecord (instr.accounts.getD 2 default).isSigner (instr.accounts.getD 2 default).isWritable
        kp pa := legacyRecord_fresh (call.fresh 2 (by decide)) call.acc₂ call.key₂
  have recs : legacyRecords t instr 3 = legacyRecord t instr 0 ++ legacyRecord t instr 1 ++
      legacyRecord t instr 2 := by
    simp only [legacyRecords, ByteArray.empty_append]
  rw [call.count, recs, r₀, r₁, r₂] at buf
  have s₀ := fullRecord_size (instr.accounts.getD 0 default).isSigner
    (instr.accounts.getD 0 default).isWritable ka aa
  have s₁ := fullRecord_size (instr.accounts.getD 1 default).isSigner
    (instr.accounts.getD 1 default).isWritable kr ra
  have s₂ := fullRecord_size (instr.accounts.getD 2 default).isSigner
    (instr.accounts.getD 2 default).isWritable kp pa
  rw [call.signerSize, show Decompile.Layout.aligned 0 = 0 from rfl] at s₀
  rw [hr, show Decompile.Layout.aligned 8 = 8 from rfl] at s₁
  rw [hp, show Decompile.Layout.aligned 40 = 40 from rfl] at s₂
  have whole := Seg.refl sr.buffer
  rw [buf] at whole
  have ixLenS := whole.inl.inl.inl.inr
  have rec₂ := whole.inl.inl.inl.inl.inr.inr
  have rec₁ := whole.inl.inl.inl.inl.inr.inl.inr
  have rec₀ := whole.inl.inl.inl.inl.inr.inl.inl
  have cntS := whole.inl.inl.inl.inl.inl
  simp only [ByteArray.size_append, u64le_size, s₀, s₁, s₂, Nat.zero_add] at ixLenS rec₂ rec₁ rec₀
  rw [← buf] at ixLenS rec₂ rec₁ rec₀ cntS
  have o := reg_offs
  have size : sr.buffer.size = regIxLenOff + 8 + 32 + tail.size := by
    rw [buf]
    simp only [ByteArray.size_append, u64le_size, s₀, s₁, s₂, Svm.Pubkey.size_eq, call.ixSize]
    omega
  rw [call.count] at tailSize
  refine ⟨sr, ok, input, regions, ?_, ⟨by omega, by omega, recordAt (rec₀.at (by omega)),
    recordAt (rec₁.at (by omega)), recordAt (rec₂.at (by omega)), ?_, ?_⟩⟩
  · apply Array.ext
    · rw [preSize, call.count]; rfl
    · intro i h₁ h₂
      rw [preSize, call.count] at h₁
      have e := pre i (by rw [call.count]; exact h₁)
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [preSize, call.count]; exact h₁),
        Option.getD_some] at e
      rw [e]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · simp only [legacyPreLen, call.fresh 0 (by decide), call.acc₀, Option.getD_some,
          call.signerSize]; rfl
      · simp only [legacyPreLen, call.fresh 1 (by decide), call.acc₁, Option.getD_some, hr]; rfl
      · simp only [legacyPreLen, call.fresh 2 (by decide), call.acc₂, Option.getD_some, hp]; rfl
  · have := cntS.read64 0 (by rw [u64le_size]; omega)
    rw [Nat.add_zero, read64_u64le] at this
    exact this
  · have := (ixLenS.at (by omega : _ = regIxLenOff)).read64 0 (by rw [u64le_size]; omega)
    rw [Nat.add_zero, read64_u64le, call.ixSize] at this
    exact this

/-! ## The checks of the registry's program, in account terms -/

/-- **The code of the first check of the registry's program that fails**, in terms of the
    instruction: whether account `0` signed (`3`), and whether account `1`'s key `kr` is the
    root `root` (`6`). `none` when both hold. -/
def regFail (root : Addr) (signed : Bool) (kr : Svm.Pubkey) : Option UInt64 :=
  if signed = true then if keyAddr kr = root then none else some 6 else some 3

theorem regPre_inBuf (root : Addr) {b : ByteArray} (big : regIxLenOff + 8 ≤ b.size) :
    ∀ q ∈ regPre root, q.inBuf b.size := by
  have o := reg_offs
  intro q hq
  simp only [regPre, isAddr, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Pre.inBuf, Chk.inBuf]
  all_goals omega

theorem regPre_fits (root : Addr) : ∀ q ∈ regPre root, q.fits regLayout := by
  have o := reg_offs
  intro q hq
  simp only [regPre, isAddr, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Pre.fits, Chk.fits, Layout.reach, regLayout]
  all_goals omega

/-- **The checks of the registry's program, in account terms.** On a memory holding the input
    the runtime serializes for a `RegCall` (`reg_input`): every check reads mapped memory, and
    the code of the first that fails is `regFail`. -/
theorem reg_checks (root : Addr) {b : ByteArray} {S : Nat} {mem : GuestMem}
    (hm : SlotMem regSg regLayout b S mem) (hd : mem.input.data = b) (hS : S ≤ 2 ^ 32)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {ka kr kp : Svm.Pubkey} {aa ra pa : Svm.Account}
    (call : RegCall t instr ka kr kp aa ra pa) (hr : ra.data.size = 8) (hp : pa.data.size = 40)
    (rb : RegBuf b instr ka kr kp aa ra pa) :
    (∀ q ∈ regPre root, q.mapped mem 0x400000000) ∧
      preFail mem 0x400000000 (regPre root) =
        regFail root (instr.accounts.getD 0 default).isSigner kr := by
  have big := rb.big
  have small := rb.small
  have o := reg_offs
  refine ⟨fun q hq => pre_mapped hm hS small q (regPre_inBuf root big q hq), ?_⟩
  have R₀ := rb.r₀
  generalize hs : (instr.accounts.getD 0 default).isSigner = s at R₀ ⊢
  have fb : ∀ off, off + 8 ≤ b.size → ∀ v code : UInt64,
      Pre.fail mem 0x400000000 (.chk (.is .b8 off v code)) =
        if readU64LE b off = v then none else some code := fun off h v code => by
    rw [fail_is8 hm hS small h, hd]
  have f1 : ∀ off, off + 1 ≤ b.size → ∀ v code : UInt64,
      Pre.fail mem 0x400000000 (.chk (.is .b1 off v code)) =
        if (b.get! off).toUInt64 = v then none else some code := fun off h v code => by
    rw [fail_is1 hm hS small h, hd]
  have q2 : Pre.fail mem 0x400000000 (.chk (.is .b8 0 3 2)) = none := by
    rw [fb 0 (by omega), rb.cnt]; rfl
  have q3 : Pre.fail mem 0x400000000 (.chk (.is .b1 9 1 3)) =
      if s = true then none else some 3 := by
    have e : b.get! 9 = if s then 1 else 0 := R₀.signer
    rw [f1 9 (by omega), e]
    cases s <;> rfl
  have q4 : Pre.fail mem 0x400000000 (.chk (.is .b8 88 0 4)) = none := by
    have e : readU64LE b 88 = UInt64.ofNat aa.data.size := R₀.len
    rw [fb 88 (by omega), e, call.signerSize]; rfl
  have q5 : Pre.fail mem 0x400000000 (.chk (.is .b1 rootRecOff 0xff 5)) = none := by
    rw [f1 _ (by omega), rb.r₁.mark]; rfl
  have q6 : ∀ i, i < 4 → ∀ v : UInt64,
      Pre.fail mem 0x400000000 (.chk (.is .b8 (rootRecOff + 8 + 8 * i) v 6)) =
        if readU64LE kr.bytes (8 * i) = v then none else some 6 := fun i hi v => by
    rw [fb _ (by omega), rb.r₁.key (8 * i) (by omega)]
  have q7 : Pre.fail mem 0x400000000 (.chk (.is .b8 (rootRecOff + 80) 8 7)) = none := by
    rw [fb _ (by omega), rb.r₁.len, hr]; rfl
  have q8 : Pre.fail mem 0x400000000 (.chk (.is .b1 acctRecOff 0xff 8)) = none := by
    rw [f1 _ (by omega), rb.r₂.mark]; rfl
  have q9 : Pre.fail mem 0x400000000 (.chk (.is .b8 (acctRecOff + 80) 40 9)) = none := by
    rw [fb _ (by omega), rb.r₂.len, hp]; rfl
  have q10 : Pre.fail mem 0x400000000 (.chk (.is .b8 regIxLenOff 0 10)) = none := by
    rw [fb _ (by omega), rb.ixLen]; rfl
  have rt : keyAddr kr = root ↔ readU64LE kr.bytes (8 * 0) = root.a ∧
      readU64LE kr.bytes (8 * 1) = root.b ∧ readU64LE kr.bytes (8 * 2) = root.c ∧
      readU64LE kr.bytes (8 * 3) = root.d := bytesAddr_iff _ _
  simp only [regPre, isAddr, List.cons_append, List.nil_append]
  rw [preFail_none q2, preFail_if q3, preFail_none q4, preFail_none q5,
    preFail_group4 rt (q6 0 (by decide) _) (q6 1 (by decide) _) (q6 2 (by decide) _)
      (q6 3 (by decide) _),
    preFail_none q7, preFail_none q8, preFail_none q9, preFail_none q10]
  rfl

/-! ## The instruction -/

/-- The three accounts of a registration by position. -/
def regAcc (aa ra pa : Svm.Account) : Nat → Svm.Account
  | 0 => aa
  | 1 => ra
  | _ => pa

/-- What the runtime's read-back needs to accept the two accounts' new data: both are writable
    and owned by the invoked program, the transaction's growth total is within its limit, and the
    three accounts' lamports fit a word.

    Discharged by the transaction (the writable flags), the deployment (the registry's program
    owns the root and every principal account), the runtime's growth accounting and the bank's
    account invariants. -/
structure RegRules (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (pk : Svm.Pubkey)
    (aa ra pa : Svm.Account) : Prop where
  writable₁ : (instr.accounts.getD 1 default).isWritable = true
  writable₂ : (instr.accounts.getD 2 default).isWritable = true
  owner₁ : ra.owner = pk
  owner₂ : pa.owner = pk
  growth : t.resizeDelta ≤ Svm.maxAccountDataAllocsPerTxn
  lamports₀ : aa.lamports < 2 ^ 64
  lamports₁ : ra.lamports < 2 ^ 64
  lamports₂ : pa.lamports < 2 ^ 64

/-- Where the registry's program reads each argument word and cell. -/
theorem reg_inOff (i : Nat) (hi : i < 10) :
    inOff regSg regLayout i =
      if i < 4 then 16 + 8 * i else if i = 4 then 10432 else 20776 + 8 * (i - 5) := by
  show (if i < 4 then 16 + 8 * i else (if i - 4 = 0 then 10432 else 20776 + 8 * (i - 4 - 1))) = _
  repeat' split
  all_goals omega

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **What the runtime does to the principal registry's accounts on a registration.**
    `Svm.bpfExecute` of the program `Svm.Elf.load` makes of the ELF compiled from the registry's
    program for the root account at `root` (`regProgram root`), on an instruction whose account
    `0` is a signer with key `ka` and no data, account `1` an account with key `kr` whose data is
    the counter `next`, and account `2` an account whose data is a key `key` then a word `id`
    (`wordBytes`, little-endian), with no instruction data, charges the heap cost and `N ≤ B`
    units, and, writing `k` for the signer's key as four words (`addrKey (keyAddr ka)`):

    * if account `0` signed, `kr` is `root` and `register k ⟨next, key, id⟩ = some s`, it
      succeeds, and the transaction's accounts are as before except the data of account `1`,
      which is `s.next`, and of account `2`, which is `s.key` then `s.id`;
    * if account `0` signed, `kr` is `root` and `register k ⟨next, key, id⟩ = none` (account `2`
      is not zeros, or the counter is at its last value), it fails with the program error
      `rejectCode` and the accounts are as before;
    * if account `0` did not sign, it fails with the program error `3`, and if it signed and `kr`
      is not `root`, with `6`; the accounts are as before.

    Hypotheses, and who discharges them: `h`, `hB` and `hframe`, the emitter
    `solana-lift-cell registry` (it evaluates the equations when it writes the registry's ELF and its bound); `rc`,
    `certifyRuntime` on the ELF's bytes; `prog`, `call`, `hroot`, `hacct`, the transaction
    (program id, accounts, keys, data) and transaction loading; `rules`, the transaction's
    writable flags, the deployment (the registry's program owns its accounts), the runtime's
    growth accounting and the bank's account invariants, used only when the program succeeds;
    `hcu`, `heap`, `heapMax`, `budget`, the invocation's compute budget and heap; `hvas`, the feature set: without
    `virtual_address_space_adjustments`, the input is the aligned layout with copied account
    data that this proof reads.

    Not stated here: that the root account exists once, at `root`, which is the deployment;
    that only the registry's program writes the accounts it owns, which is the runtime's rule;
    and that a sequence of these steps issues each word once, to the key that signed for it,
    which is `Principal.World.register_ok` on the accounts this theorem says are written. -/
theorem register_bpfExecute (root : Addr) (invoke : Svm.Invoker) (env : Svm.ExecEnv)
    {out : CompiledElf} (rc : RuntimeCertificate env.features out.elf)
    (hvas : (Svm.SerializeCfg.ofFeatures env.features).vasAdjust = false)
    (h : compileToElf (regProgram root) = .ok out) {B : Nat} (hB : stepBound out.prog = some B)
    (hframe : frameWords (regProgram root) = 0)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {pk ka kr kp : Svm.Pubkey}
    {aa ra pa : Svm.Account}
    (prog : t.programKey? instr = some pk) (call : RegCall t instr ka kr kp aa ra pa)
    (rules : RegRules t instr pk aa ra pa) (next : W) (key : D4) (id : W)
    (hroot : ra.data = wordBytes [next]) (hacct : pa.data = wordBytes (keyWords key ++ [id]))
    (cu : Nat) (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize)
    (heapMax : env.heapSize ≤ Svm.heapMax) (budget : Svm.heapCost env.heapSize + B ≤ cu) :
    ∃ N, N ≤ B ∧
      ((instr.accounts.getD 0 default).isSigner = true → keyAddr kr = root →
        ∀ s, register (addrKey (keyAddr ka)) ⟨next, key, id⟩ = some s →
          Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩
              false =
            ⟨(t.setAccount (instr.accounts.getD 1 default).indexInTxn
                { ra with data := wordBytes [s.next] }).setAccount
                (instr.accounts.getD 2 default).indexInTxn
                { pa with data := wordBytes (keyWords s.key ++ [s.id]) },
              cu - Svm.heapCost env.heapSize - N, .ok ()⟩) ∧
      ((instr.accounts.getD 0 default).isSigner = true → keyAddr kr = root →
        register (addrKey (keyAddr ka)) ⟨next, key, id⟩ = none →
          Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩
              false =
            ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError rejectCode.toNat)⟩) ∧
      ((instr.accounts.getD 0 default).isSigner = false →
        Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
          ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError 3)⟩) ∧
      ((instr.accounts.getD 0 default).isSigner = true → keyAddr kr ≠ root →
        Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
          ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError 6)⟩) := by
  have o := reg_offs
  have hrs : ra.data.size = 8 := by rw [hroot, wordBytes_size]; rfl
  have hps : pa.data.size = 40 := by rw [hacct, wordBytes_size]; rfl
  obtain ⟨sr, ok, input, regions, pre, rb⟩ := reg_input _ hvas prog call hrs hps
  have big := rb.big
  have small := rb.small
  have hp := (Weth.certified rc hvas h).2
  -- The start state.
  obtain ⟨st0, hst0⟩ : ∃ st0, st0 = MainnetBench.scenarioVm rc.image rc.prog sr.buffer
      (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int))
      (UInt64.ofNat (if env.features.active .provide_instruction_data_offset_in_vm_r2 then
        sr.instrDataAddr else 0)) := ⟨_, rfl⟩
  have hm : SlotMem regSg regLayout sr.buffer st0.mem.stack.data.size st0.mem := by
    rw [hst0]; exact scenario_slotMem ..
  have hstk : 4096 ≤ st0.mem.stack.data.size ∧ st0.mem.stack.data.size ≤ 131072 := by
    rw [hst0]; exact scenario_stack ..
  have hS : st0.mem.stack.data.size ≤ 2 ^ 32 := by omega
  have hneed : regProg.need = 1 := rfl
  have hf : SlotFits regSg regLayout sr.buffer st0.mem.stack.data.size
      (regSg.nargs + regSg.ncells + 1 + regProg.need) :=
    regLayout_slotFits (by omega) small hS (by omega)
  have hin : st0.mem.input.data = sr.buffer := by rw [hst0]; rfl
  obtain ⟨hpre, hfail⟩ := reg_checks root hm hin hS call hrs hps rb
  -- The words the program reads: the signer's key, the counter, the principal account's words.
  have hslots : ∀ i a, i < regSg.nargs + regSg.ncells →
      slotAddr regSg regLayout 0x400000000 i = some a →
      st0.mem.load .b8 a = some (UInt64.ofBitVec
        ((keyWords (addrKey (keyAddr ka)) ++ Reg.cells ⟨next, key, id⟩).getD i 0)) := by
    intro i a hi ha
    have hi' : i < 10 := hi
    rw [load_slot hf hm (by omega) ha, slotRead, ite_eq_left hi, hin, reg_inOff i hi']
    refine congrArg some ?_
    by_cases h₁ : i < 4
    · rw [ite_eq_left h₁]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact rb.r₀.key 0 (by decide)
      · exact rb.r₀.key 8 (by decide)
      · exact rb.r₀.key 16 (by decide)
      · exact rb.r₀.key 24 (by decide)
    · by_cases h₂ : i = 4
      · subst h₂
        have e := rb.r₁.dataSeg.read64 (8 * 0) (by rw [hrs]; omega)
        rw [hroot, wordBytes_read [next] 0 Nat.zero_lt_one] at e
        exact e
      · rw [ite_eq_right h₁, ite_eq_right h₂]
        have e := rb.r₂.dataSeg.read64 (8 * (i - 5)) (by rw [hps]; omega)
        rw [hacct, wordBytes_read _ _ (by
          simp only [keyWords, List.length_append, List.length_cons, List.length_nil]; omega)] at e
        rw [gd_append_ge _ _ _ (by show 4 ≤ i; omega)]
        show readU64LE sr.buffer (20776 + 8 * (i - 5)) =
          UInt64.ofBitVec ((next :: (keyWords key ++ [id])).getD (i - 4) 0)
        rw [show i - 4 = (i - 5) + 1 by omega, List.getD_cons_succ]
        exact e
  have hfit : regLayout.fits regSg (regSg.nargs + regSg.ncells + 1 + regProg.need) := by
    refine ⟨fun i hi => ?_, fun j hj => ?_, by omega⟩
    · have : i < 4 := hi
      show 0 ≤ 16 + 8 * i + 32768 ∧ 16 + 8 * i < 0 + 32768
      omega
    · have : j < 6 := hj
      show 0 ≤ (if j = 0 then 10432 else 20776 + 8 * (j - 1)) + 32768 ∧
        (if j = 0 then 10432 else 20776 + 8 * (j - 1)) < 0 + 32768
      split <;> omega
  -- The translated function computes `register`.
  have hrun := cellFun_run regSg regLayout (regPre root) [] 6 regProg regProg_ok (by decide)
    (regSg.nargs + regSg.ncells + 1 + regProg.need) (Nat.le_refl _) hfit (regPre_fits root)
    (fun q hq => by cases hq) 0x400000000 _ (slotFrame hf) st0.mem hm hpre
    (fun _ _ q hq => by cases hq) (keyWords (addrKey (keyAddr ka))) (Reg.cells ⟨next, key, id⟩) rfl rfl hslots
    (cellFuel regSg (regPre root) [] 6 regProg) (Nat.le_refl _)
  have htake : (Reg.cells ⟨next, key, id⟩).take 6 ++ List.replicate (regSg.ncells - 6) 0 =
      Reg.cells ⟨next, key, id⟩ := rfl
  rw [htake, regProg_run (addrKey (keyAddr ka)) ⟨next, key, id⟩] at hrun
  generalize hres : evalLcnfFun (cellFuel regSg (regPre root) [] 6 regProg)
    (cellFun regSg regLayout (regPre root) [] 6 regProg) [0x400000000] st0.mem = res at hrun
  have hshape : ∃ v m, res = .ok v m ∨ res = .abort v m := by
    split at hrun
    · exact ⟨_, _, .inr hrun⟩
    · split at hrun
      · obtain ⟨m, -, -, e⟩ := hrun
        split at e
        · exact ⟨_, _, .inr e⟩
        · exact ⟨_, _, .inl e⟩
      · obtain ⟨m, -, e⟩ := hrun; exact ⟨_, _, .inr e⟩
  obtain ⟨v₀, m₀, hvm⟩ := hshape
  have hno : res ≠ .outOfFuel := by rcases hvm with e | e <;> rw [e] <;> nofun
  have hnt : res ≠ .typeError := by rcases hvm with e | e <;> rw [e] <;> nofun
  have hexit : outcomeExitCode res = .ok := by rcases hvm with e | e <;> rw [e] <;> rfl
  -- The deployed program runs as the function evaluates.
  have hfuel : (cellFuel regSg (regPre root) [] 6 regProg + 1) * 32767 < 2 ^ 63 := by
    have e : cellFuel regSg (regPre root) [] 6 regProg =
        cellFuel regSg (regPre ⟨0, 0, 0, 0⟩) [] 6 regProg := rfl
    rw [e]
    decide +kernel
  have hc' : cu - Svm.heapCost env.heapSize < 2 ^ 63 := by omega
  have hc : (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)).toInt =
      ((cu - Svm.heapCost env.heapSize : Nat) : Int) := by
    rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by simp [Int64.size]) (by simp [Int64.size]; omega)]
  have hcu0 : st0.cu = Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int) := by
    rw [hst0]; rfl
  have hcap : (cellFuel regSg (regPre root) [] 6 regProg + 1) * out.prog.numSlots < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (compileToElf_numSlots h)) hfuel
  have hav : ∀ k, AccessOk k res := fun k e => by
    rcases hvm with e' | e' <;> rw [e'] at e <;> cases e
  obtain ⟨o', hrunE, hmatch, hlo⟩ := compileToElf_start_stepBound _ out h B hB _ hcap st0.mem
    (fun _ => some .erased) res hres hno hnt (hav _) st0 (by rw [hp, hst0]; rfl) (by rw [hst0]; rfl)
    (by rw [hst0]; simp [MainnetBench.scenarioVm]) (by rw [hst0]; rfl)
    (by rw [hframe]; exact frameReady_zero st0) (by rw [hframe]; rfl)
    (by rw [hcu0, hc]; omega) B (Nat.le_refl _)
  rw [hexit, hp] at hrunE
  rw [hexit, hframe] at hmatch
  have hle := Weth.runFuel_cu_le rc.prog B st0
  rw [hrunE] at hle
  simp only [StepOutcome.cu] at hle
  rw [hcu0, hc] at hle hlo
  have left : o'.cu = Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int) -
      OfNat.ofNat ((((cu - Svm.heapCost env.heapSize : Nat) : Int) - o'.cu.toInt).toNat) :=
    Weth.cu_sub_of_toInt hc' (by omega) (by omega)
  have hNB : (((cu - Svm.heapCost env.heapSize : Nat) : Int) - o'.cu.toInt).toNat ≤ B := by omega
  refine ⟨((((cu - Svm.heapCost env.heapSize : Nat) : Int) - o'.cu.toInt).toNat), hNB, ?_⟩
  generalize ((((cu - Svm.heapCost env.heapSize : Nat) : Int) - o'.cu.toInt).toNat) = N
    at left hNB ⊢
  rw [hst0] at hrunE
  have budget' : Svm.heapCost env.heapSize + N ≤ cu := by omega
  have exec : ∀ (code : UInt64) (t' : Svm.TxnCtx), o'.getReg 0 = code →
      o'.mem.input.data.size = sr.buffer.size →
      (code = 0 → Svm.deserializeParameters (Svm.SerializeCfg.ofFeatures env.features) t instr
        false sr.preLens o'.mem.input.data = (.ok (), t')) →
      Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
        if code = 0 then ⟨t', cu - Svm.heapCost env.heapSize - N, .ok ()⟩
        else ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError code.toNat)⟩ :=
    fun code t' r0 size back => bpfExecute_of_runWith invoke env rc (keyRel_default _ _ · _) ok
      input regions small cu N hcu heap heapMax budget' code size ⟨o', B, hrunE, r0, left, rfl⟩ back
  -- A check fails: the code, nothing written.
  have fails : ∀ code : UInt64, code ≠ 0 → preFail st0.mem 0x400000000 (regPre root) = some code →
      Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
        ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError code.toNat)⟩ := by
    intro code hc0 hcode
    rw [hcode] at hrun
    simp only at hrun
    rw [hrun] at hmatch
    obtain ⟨-, r0, hmo⟩ := hmatch
    rw [frameMask_zero] at hmo
    rw [exec code t r0 (by rw [hmo, hin]) (fun e => absurd e hc0), ite_eq_right hc0]
  have pass : ∀ s, s = true → keyAddr kr = root →
      preFail st0.mem 0x400000000 (regPre root) = regFail root s kr →
      preFail st0.mem 0x400000000 (regPre root) = none := by
    intro s hs hk e
    rw [e, hs, regFail, ite_eq_left rfl, ite_eq_left hk]
  refine ⟨fun hs hk s hr => ?_, fun hs hk hr => ?_,
    fun hs => fails 3 (by decide) (by rw [hfail, hs]; rfl),
    fun hs hk => fails 6 (by decide) (by rw [hfail, hs, regFail, ite_eq_left rfl, ite_eq_right hk])⟩
  · -- Signed, the root, and `register` accepts: both accounts written.
    rw [pass _ hs hk hfail] at hrun
    simp only [hr, Option.map, preFail] at hrun
    obtain ⟨m', hm', hcl, e⟩ := hrun
    rw [e] at hmatch
    obtain ⟨-, r0, hmo⟩ := hmatch
    rw [frameMask_zero] at hmo
    rw [← hmo] at hm' hcl
    have sz : o'.mem.input.data.size = sr.buffer.size := hm'.inSize
    have c0 : regLayout.cellOff 0 = rootRecOff + 88 := rfl
    have cS : ∀ m, regLayout.cellOff (m + 1) = acctRecOff + 88 + 8 * m := fun m => by
      show (if m + 1 = 0 then rootRecOff + 88 else acctRecOff + 88 + 8 * (m + 1 - 1)) = _
      rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    have hcellw : ∀ j, j < 6 → readU64LE o'.mem.input.data (regLayout.cellOff j) =
        UInt64.ofBitVec (s.cells.getD j 0) := by
      intro j hj
      have ha := slotAddr_inOff regSg regLayout (i := regSg.nargs + j)
        (by show 4 + j < 4 + 6; omega)
      have e := hcl j _ hj ha
      rw [load_slot hf hm' (by show 4 + j < 4 + 6 + 1 + 1; omega) ha, slotRead,
        ite_eq_left (by show 4 + j < 4 + 6; omega), Option.some.injEq] at e
      have io : inOff regSg regLayout (regSg.nargs + j) = regLayout.cellOff j := by
        unfold inOff
        rw [ite_eq_right (by omega), show regSg.nargs + j - regSg.nargs = j by omega]
      rw [← io]
      exact e
    have notIn : ∀ j, ¬ (rootRecOff + 88 ≤ j ∧ j < rootRecOff + 88 + 8) →
        ¬ (acctRecOff + 88 ≤ j ∧ j < acctRecOff + 88 + 40) → ¬ InCells regSg regLayout j := by
      rintro j h₁ h₂ ⟨c', hc', l₁, l₂⟩
      rcases c' with _ | m
      · rw [c0] at l₁ l₂; exact h₁ ⟨l₁, l₂⟩
      · have hm5 : m < 5 := by have : m + 1 < 6 := hc'; omega
        rw [cS] at l₁ l₂; exact h₂ ⟨by omega, by omega⟩
    -- The two accounts' new data, read back.
    have win₁ : recordData o'.mem.input.data rootRecOff ra.data.size = wordBytes [s.next] := by
      unfold recordData
      show o'.mem.input.data.extract (rootRecOff + 88) (rootRecOff + 88 + ra.data.size) = _
      have fitsB := rb.r₁.fits
      have cut := seg_extract o'.mem.input.data (rootRecOff + 88) ra.data.size (by omega)
      refine Weth.bytes_eq_of_words 1 (by rw [ByteArray.size_extract]; omega)
        (by rw [wordBytes_size]; rfl) fun m hm1 => ?_
      obtain rfl : m = 0 := by omega
      rw [← cut.read64 (8 * 0) (by rw [ByteArray.size_extract]; omega)]
      exact (hcellw 0 (by decide)).trans (wordBytes_read [s.next] 0 Nat.zero_lt_one).symm
    have win₂ : recordData o'.mem.input.data acctRecOff pa.data.size =
        wordBytes (keyWords s.key ++ [s.id]) := by
      unfold recordData
      show o'.mem.input.data.extract (acctRecOff + 88) (acctRecOff + 88 + pa.data.size) = _
      have fitsB := rb.r₂.fits
      have cut := seg_extract o'.mem.input.data (acctRecOff + 88) pa.data.size (by omega)
      refine Weth.bytes_eq_of_words 5 (by rw [ByteArray.size_extract]; omega)
        (by rw [wordBytes_size]; rfl) fun m hm5 => ?_
      rw [← cut.read64 (8 * m) (by rw [ByteArray.size_extract]; omega), ← cS m,
        hcellw (m + 1) (by omega), wordBytes_read _ _ (by
          simp only [keyWords, List.length_append, List.length_cons, List.length_nil]; omega)]
      rfl
    have data₀ : recordData o'.mem.input.data 8 aa.data.size = aa.data := by
      rw [call.signerSize]
      exact Weth.bytes_eq_of_words 0 (by unfold recordData; rw [ByteArray.size_extract]; omega)
        call.signerSize (fun _ h => absurd h (Nat.not_lt_zero _))
    let acct : Nat → Svm.Account := regAcc aa ra pa
    have count := call.count
    have below : ∀ i, i < instr.accounts.size → i = 0 ∨ i = 1 ∨ i = 2 := fun i hi => by omega
    have off₁ : recOff acct 1 = rootRecOff := by
      show 8 + (Decompile.Layout.aligned aa.data.size + 10336) = _
      rw [call.signerSize]; unfold Decompile.Layout.aligned; omega
    have off₂ : recOff acct 2 = acctRecOff := by
      show 8 + (Decompile.Layout.aligned aa.data.size + 10336) +
        (Decompile.Layout.aligned ra.data.size + 10336) = _
      rw [call.signerSize, hrs]; unfold Decompile.Layout.aligned; omega
    have des := deserialize_frame (Svm.SerializeCfg.ofFeatures env.features) hvas t instr
      #[0, 8, 40] sr.buffer o'.mem.input.data acct prog rules.growth
      (fun i hi => call.fresh i (by omega))
      (fun i hi => by
        rcases below i hi with rfl | rfl | rfl
        · exact call.acc₀
        · exact call.acc₁
        · exact call.acc₂)
      (fun i hi => by
        rcases below i hi with rfl | rfl | rfl
        · show (0 : Nat) = aa.data.size; rw [call.signerSize]
        · show (8 : Nat) = ra.data.size; rw [hrs]
        · show (40 : Nat) = pa.data.size; rw [hps])
      (fun i hi => by
        rcases below i hi with rfl | rfl | rfl
        · exact ⟨_, _, rb.r₀⟩
        · exact ⟨_, _, by rw [off₁]; exact rb.r₁⟩
        · exact ⟨_, _, by rw [off₂]; exact rb.r₂⟩)
      (fun i hi => by
        rcases below i hi with rfl | rfl | rfl
        · exact rules.lamports₀
        · exact rules.lamports₁
        · exact rules.lamports₂)
      (fun i hi => by
        unfold Svm.maxPermittedDataLength
        rcases below i hi with rfl | rfl | rfl
        · show aa.data.size ≤ _; rw [call.signerSize]; decide
        · show ra.data.size ≤ _; rw [hrs]; decide
        · show pa.data.size ≤ _; rw [hps]; decide)
      sz
      (fun j hj => by
        have h₁ := hj 1 (by omega)
        have h₂ := hj 2 (by omega)
        rw [off₁] at h₁
        rw [off₂] at h₂
        have s₁ : (acct 1).data.size = 8 := hrs
        have s₂ : (acct 2).data.size = 40 := hps
        rw [s₁] at h₁
        rw [s₂] at h₂
        exact hm'.inKeep j (notIn j h₁ h₂))
      (fun i hi => by
        rcases below i hi with rfl | rfl | rfl
        · exact .inr data₀
        · exact .inl ⟨rules.writable₁, rules.owner₁⟩
        · exact .inl ⟨rules.writable₂, rules.owner₂⟩)
    rw [← pre] at des
    rw [exec 0 _ r0 sz (fun _ => des), ite_eq_left rfl, count]
    have wb : writeBack t instr o'.mem.input.data acct 3 =
        ((t.setAccount (instr.accounts.getD 0 default).indexInTxn aa).setAccount
          (instr.accounts.getD 1 default).indexInTxn { ra with data := wordBytes [s.next] }).setAccount
          (instr.accounts.getD 2 default).indexInTxn
            { pa with data := wordBytes (keyWords s.key ++ [s.id]) } := by
      show ((t.setAccount (idxOf instr 0)
          { aa with data := recordData o'.mem.input.data (recOff acct 0) aa.data.size }).setAccount
          (idxOf instr 1)
          { ra with data := recordData o'.mem.input.data (recOff acct 1) ra.data.size }).setAccount
          (idxOf instr 2)
          { pa with data := recordData o'.mem.input.data (recOff acct 2) pa.data.size } = _
      rw [off₁, off₂, show recOff acct 0 = 8 from rfl, data₀, win₁, win₂]
      rfl
    rw [wb, setAccount_self call.acc₀]
  · -- Signed, the root, and `register` rejects.
    rw [pass _ hs hk hfail] at hrun
    simp only [hr, Option.map] at hrun
    obtain ⟨m', hm', e⟩ := hrun
    rw [e] at hmatch
    obtain ⟨-, r0, hmo⟩ := hmatch
    rw [frameMask_zero] at hmo
    rw [← hmo] at hm'
    rw [exec rejectCode t r0 hm'.inSize (fun e => absurd e (by decide)), ite_eq_right (by decide)]

#assert_std_axioms reg_input reg_checks register_bpfExecute

end SolanaLift.Compile.Principal
