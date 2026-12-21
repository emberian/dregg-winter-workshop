import SolanaLift.Refine.DataLeaf
import SolanaLift.Path.CutToken

/-!
# The Transfer leaf in the bank

`transfer_commit` joins the SPL Token owner `Transfer` leaf to the bank as an
instance of `dataLeaf_commit`, in the transaction shape real blocks have: the
`Transfer` among ComputeBudget instructions. For a step of the emitted
Transfer circuit and a transaction the runtime model admits against a bank:

* `Svm.executeTxn` executes it without error, and committing it is a run of
  its changes from the bank's state to the next bank's;
* the bank holds the source and the destination as the step's images;
* both changes of the leaf's published effect are among the commit's;
* every other change is the fee payer's, or leaves its account as it was
  (the authority's, when it does not pay); the fee payer's change is
  `commitAt` of the fee payer charged.

`transfer_effect_mapped` is `transfer_effect` on current mainnet's input, where the runtime maps
a metadata region and a data region per account; `transfer_commit` takes either layout
(`Path.InputLayout`).
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf SolanaLift SolanaLift.Transfer PanZk.Solana
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound

set_option autoImplicit false

/-! ## The mapped layout -/

set_option maxHeartbeats 2000000 in
/-- **The leaf's published effect is the runtime's change to the account table, on current
    mainnet's input.** `transfer_effect` for a bank whose runtime maps the input region by region
    (`fm`): the lifted path runs on the regions (`transfer_cut`, its accesses inside them by
    `transfer_access`), and the runtime copies the data regions back (`bpfExecute_of_cut`). -/
theorem transfer_effect_mapped {s x tt : List Word} (rel : Relation transferStep ports s x tt)
    (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) (tc : Decompile.SplToken.Certificate elf)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo}
    {pk k₀ k₁ k₂ : Svm.Pubkey} {a₀ a₁ a₂ : Svm.Account} {n : UInt64}
    (prog : t.programKey? instr = some pk)
    (call : TransferCall t instr k₀ k₁ k₂ a₀ a₁ a₂ (view s x) n)
    (src : AccountWords k₀ a₀ (view s x) srcW) (dst : AccountWords k₁ a₁ (view s x) dstW)
    (rules : TransferRules t instr pk a₂) (cu : Nat) (hcu : cu < 2 ^ 63)
    (heap : 32768 ≤ env.heapSize) (heapMax : env.heapSize ≤ Svm.heapMax)
    (budget : Svm.heapCost env.heapSize + 76 ≤ cu) (fm : Path.Mapped env.features) :
    ∃ B' : ByteArray,
      Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
        ⟨writeBack t instr B' (transferAcc a₀ a₁ a₂) instr.accounts.size,
          cu - Svm.heapCost env.heapSize - 76, .ok ()⟩ ∧
      effect s tt = ⟨[leafChange (transferAcc a₀ a₁ a₂) (transferAcc k₀ k₁ k₂) B' 0,
        leafChange (transferAcc a₀ a₁ a₂) (transferAcc k₀ k₁ k₂) B' 1]⟩ ∧
      (∀ i, i < instr.accounts.size →
        (recordData B' (recOff (transferAcc a₀ a₁ a₂) i) (transferAcc a₀ a₁ a₂ i).data.size).size =
          (transferAcc a₀ a₁ a₂ i).data.size) ∧
      recordData B' (recOff (transferAcc a₀ a₁ a₂) 2) a₂.data.size = a₂.data := by
  obtain ⟨sr, ok, -, -, ser, small, -, -, R₀, R₁, R₂⟩ :=
    transfer_input (Path.legacyCfg (.ofFeatures env.features)) rfl prog call src dst
  have count := call.count
  let acc : Nat → Svm.Account := transferAcc a₀ a₁ a₂
  let key : Nat → Svm.Pubkey := transferAcc k₀ k₁ k₂
  have below : ∀ i, i < instr.accounts.size → i = 0 ∨ i = 1 ∨ i = 2 := fun i hi => by omega
  have hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (acc i) := by
    intro i hi
    rcases below i hi with rfl | rfl | rfl
    · exact call.acc₀
    · exact call.acc₁
    · exact call.acc₂
  have hkey : ∀ i, i < instr.accounts.size → t.keys[idxOf instr i]? = some (key i) := by
    intro i hi
    rcases below i hi with rfl | rfl | rfl
    · exact call.key₀
    · exact call.key₁
    · exact call.key₂
  have fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none :=
    fun i hi => call.fresh i (by omega)
  have res : Resolves t instr := fun i hi _ => by
    rw [show (instr.accounts.getD i default).indexInTxn = idxOf instr i from rfl, hacc i hi, hkey i hi]
    exact ⟨rfl, rfl⟩
  have hL : sr.buffer = Path.legacyBuf (.ofFeatures env.features) t instr pk := by
    obtain ⟨sr', ok', buf⟩ := Path.legacyBuf_serialized (.ofFeatures env.features) t instr pk
      (by rw [count]; decide) prog res
    rw [← buf, Except.ok.inj (ok.symm.trans ok')]
  generalize hb : sr.buffer = L at ser small R₀ R₁ R₂ hL
  obtain ⟨inp, stores⟩ := relation_path rel tc ser
  obtain ⟨owner₀, owner₁⟩ := owner_of_relation rel src dst
  have own₀ : a₀.owner = pk := owner₀.trans rules.program.symm
  have own₁ : a₁.owner = pk := owner₁.trans rules.program.symm
  obtain ⟨-, kept₂⟩ := transfer_deserialize (Path.legacyCfg (.ofFeatures env.features)) rfl prog call
    src dst rules own₀ own₁ R₀ R₁ R₂ (U (view tt x 9)) (U (view tt x 40))
  obtain ⟨out₀, -, -, -, stores₀, post, -⟩ := relation_executes rel tc ser defaultSyscallHandler 76 0 (by decide)
  have post' : SolanaLift.Transfer.Serialized n
      (Decompile.write64 (Decompile.write64 L 160 (U (view tt x 9))) 10664 (U (view tt x 40))) (view tt x) srcW dstW :=
    stores₀ ▸ post
  let B' := Decompile.write64 (Decompile.write64 L 160 (U (view tt x 9))) 10664 (U (view tt x 40))
  have size' : B'.size = L.size := by
    show (Decompile.write64 (Decompile.write64 L 160 _) 10664 _).size = _
    rw [Decompile.write64_size, Decompile.write64_size]
  have authSize := call.authSize
  unfold Svm.maxPermittedDataLength at authSize
  have off₁ : recOff acc 1 = 10512 := by
    show 8 + (Decompile.Layout.aligned a₀.data.size + 10336) = 10512
    rw [src.size]; rfl
  have off₂ : recOff acc 2 = 21016 := by
    show 8 + (Decompile.Layout.aligned a₀.data.size + 10336) + (Decompile.Layout.aligned a₁.data.size + 10336) = 21016
    rw [src.size, dst.size]; rfl
  -- The run on the runtime's regions.
  have himg : tc.image = rc.image := Except.ok.inj (tc.loaded.symm.trans rc.parsed)
  have hver : rc.image.version = .v0 := himg ▸ tc.version
  have hv := rc.verified
  rw [hver] at hv
  obtain ⟨dec, hentry, -⟩ := Decompile.decoded_config _ hv
  have pc : rc.prog.entryPc = 225 := by rw [hentry, ← himg]; exact tc.start
  have code := himg ▸ tc.code
  have hW : ∀ i, i < instr.accounts.size → (instr.accounts.getD i default).isWritable = true →
      (acc i).owner = pk → Path.canChange t instr i = true := fun i hi wr own => by
    have hia := getD_get? instr.accounts i hi
    have a0 := Path.instrAccount_of hi (hacc i hi)
    show (t.canDataBeChanged instr i).isOk = true
    simp only [Svm.TxnCtx.canDataBeChanged, hia, a0, prog, wr, own, Bool.not_true, Bool.false_eq_true,
      ite_false, ne_eq, not_true_eq_false]
    rfl
  have nNat : n.toNat = a₂.data.size := by rw [call.authLen, UInt64.toNat_ofNat']; omega
  have acc_ : ∀ r2, CutRun.transferAccess (CutRun.leafShape
      (Path.Shape.of (.ofFeatures env.features) t instr) (Path.canChange t instr) r2) L := fun r2 => by
    refine CutRun.transfer_access inp (W := Path.canChange t instr) (hW 0 (by omega) rules.writable₀ own₀)
      (hW 1 (by omega) rules.writable₁ own₁) ?_
    show (Path.Shape.of (.ofFeatures env.features) t instr).mapped _ = _
    rw [CutRun.transfer_regions (acc := acc) _ _ count fresh hacc src.size dst.size, hL, Path.legacyBuf_size, nNat]
    rfl
  have mayWrite : ∀ i, i < instr.accounts.size →
      ((instr.accounts.getD i default).isWritable = true ∧ (acc i).owner = pk) ∨
        recordData B' (recOff acc i) (acc i).data.size = (acc i).data := fun i hi => by
    rcases below i hi with rfl | rfl | rfl
    · exact .inl ⟨rules.writable₀, own₀⟩
    · exact .inl ⟨rules.writable₁, own₁⟩
    · exact .inr kept₂
  have exec := CutRun.bpfExecute_of_cut (acc := acc) (key := key) invoke env rc fm (by rw [count]; decide) prog
    fresh hacc hkey
    (fun i hi => by
      rcases below i hi with rfl | rfl | rfl
      · show a₀.lamports < 2 ^ 64; rw [src.lamports]; exact (view s x srcW).isLt
      · show a₁.lamports < 2 ^ 64; rw [dst.lamports]; exact (view s x dstW).isLt
      · exact rules.authLamports)
    (fun i hi => by
      unfold Svm.maxPermittedDataLength
      rcases below i hi with rfl | rfl | rfl
      · show a₀.data.size ≤ _; rw [src.size]; decide
      · show a₁.data.size ≤ _; rw [dst.size]; decide
      · exact authSize)
    (hL ▸ small) (ks := []) (fun k hk => absurd hk (List.not_mem_nil)) (N := 76)
    (last := fun r2 => Decompile.SplToken.transfer L 0x200001000 r2) (ws := fun _ => [])
    (fun r2 => by
      rw [pc, ← hL]
      exact CutRun.transfer_cut 0x200001000 _ dec code inp.guard (acc_ r2))
    (B' := B') stores (fun _ => rfl)
    (fun j hj => by
      have h₀ : ¬ (8 + 88 ≤ j ∧ j < 8 + 88 + a₀.data.size) := hj 0 (by omega)
      have h₁ : ¬ (recOff acc 1 + 88 ≤ j ∧ j < recOff acc 1 + 88 + a₁.data.size) := hj 1 (by omega)
      rw [src.size] at h₀
      rw [off₁, dst.size] at h₁
      rw [← hL]
      exact get_after _ _ _ _ (by omega) (by omega))
    mayWrite cu hcu heap heapMax budget
  -- What the leaf publishes.
  have post₀ : AccountWords k₀ { a₀ with data := recordData B' 8 165 } (view tt x) srcW :=
    AccountWords.after R₀ _ _ post'.src (by rw [src.lamports]; exact (view s x srcW).isLt) src.size
      (by omega) (by omega) (by omega) (by omega)
  have post₁ : AccountWords k₁ { a₁ with data := recordData B' 10512 165 } (view tt x) dstW :=
    AccountWords.after R₁ _ _ post'.dst (by rw [dst.lamports]; exact (view s x dstW).isLt) dst.size
      (by omega) (by omega) (by omega) (by omega)
  refine ⟨B', exec, ?_, fun i hi => ?_, kept₂⟩
  · unfold effect leafChange
    rw [change_ofSvm (by decide) src post₀, change_ofSvm (by decide) dst post₁,
      show recOff (transferAcc a₀ a₁ a₂) 1 = 10512 from off₁,
      show recOff (transferAcc a₀ a₁ a₂) 0 = 8 from rfl]
    simp only [transferAcc]
    rw [src.size, dst.size]
  · have fits : recOff acc i + 88 + (acc i).data.size ≤ L.size := by
      rcases below i hi with rfl | rfl | rfl
      · have := R₀.fits; show 8 + 88 + a₀.data.size ≤ _; omega
      · have := R₁.fits; rw [off₁]; show 10512 + 88 + a₁.data.size ≤ _; omega
      · have := R₂.fits; rw [off₂]; show 21016 + 88 + a₂.data.size ≤ _; omega
    show (B'.extract _ _).size = (acc i).data.size
    rw [ByteArray.size_extract, size']
    show min (recOff acc i + 88 + (acc i).data.size) _ - (recOff acc i + 88) = _
    omega

/-! ## The bank -/

set_option maxHeartbeats 4000000 in
/-- **The Transfer leaf in the bank.** For a step `(s, x, tt)` of the
    registered Transfer relation and a transaction the runtime admits against
    bank `b` (unseen by its status cache) whose instruction `m` is an owner
    `Transfer` on the images of `s` and whose other instructions are
    ComputeBudget instructions, with a fee payer that validates and accounts
    that load: `Svm.executeTxn` executes it without error; committing it is a
    run of its changes from the bank's state to the state of the bank after
    the commit; the bank holds the source and the destination as the step's
    images; both changes of the leaf's published effect are among the
    commit's; and every other change is the fee payer's or leaves its account
    as it was.

    The instance of `dataLeaf_commit` at `transfer_effect`. Hypotheses beyond
    the leaf's (`TransferCall`, `TransferRules`, `Deployed`, discharged
    by the transaction and the bank's program account): `hfee`, `hload`
    (evaluations of `Svm.validateFeePayer` and `Svm.loadAccounts`), `hsys` (no
    instructions sysvar among the keys), `budgetIxs`, `room`, and the compute
    budget's limits, and `layout`: the bank's feature set, whose input layout is current mainnet's
    (`virtual_address_space_adjustments` and `account_data_direct_mapping` active) or the copied
    single buffer from before it. -/
theorem transfer_commit {s x tt : List Word} (rel : Relation transferStep ports s x tt)
    (b : Svm.SlotBank) (tx : Svm.Txn) (a : Svm.Admitted) {elf : ByteArray}
    (rc : RuntimeCertificate b.features elf) (tc : Decompile.SplToken.Certificate elf)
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
    {pk k₀ k₁ k₂ : Svm.Pubkey} {a₀ a₁ a₂ : Svm.Account} {n : UInt64}
    (prog : (a.instructionContext tx L).programKey? (tx.instrInfo a.writable ix) = some pk)
    (call : TransferCall (a.instructionContext tx L) (tx.instrInfo a.writable ix) k₀ k₁ k₂ a₀ a₁ a₂
      (view s x) n)
    (src : AccountWords k₀ a₀ (view s x) srcW) (dst : AccountWords k₁ a₁ (view s x) dstW)
    (rules : TransferRules (a.instructionContext tx L) (tx.instrInfo a.writable ix) pk a₂)
    (dep : Deployed (a.executionEnv b.toBank (a.instructionContext tx L).accounts)
      (a.instructionContext tx L) (tx.instrInfo a.writable ix) elf)
    (hcu : a.budget.unitLimit < 2 ^ 63) (heap : 32768 ≤ a.budget.heapSize)
    (heapMax : a.budget.heapSize ≤ Svm.heapMax)
    (budget : Svm.heapCost a.budget.heapSize + 76 + Svm.computeBudgetUnits * (tx.instrs.size - 1) ≤
      a.budget.unitLimit) :
    ∃ r : Svm.ExecutedTxn,
      Svm.executeTxn b.toBank tx = .ok (.executed r none) ∧
      run (stateOf b.account) (txnChanges b r) =
        some (stateOf (b.commitAccounts tx.numSignatures (.executed r none)).account) ∧
      b.account k₀ = some a₀ ∧ b.account k₁ = some a₁ ∧
      (∀ c ∈ (effect s tt).changes, c ∈ txnChanges b r) ∧
      (∀ c ∈ txnChanges b r,
        c ∈ (effect s tt).changes ∨ c.key = keyOf (a.keys.getD 0 default) ∨ c.old = c.new) ∧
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
  -- The leaf where the loop reaches it.
  obtain ⟨facc, fkeys, fres, -⟩ := ranFrom_fields tx a.writable (a.instructionContext tx L) 0 m
  have call' := TransferCall.of_accounts
    (t' := cleared (ranFrom tx a.writable (a.instructionContext tx L) 0 m) (tx.instrInfo a.writable ix) m)
    facc fkeys call
  have rules' : TransferRules
      (cleared (ranFrom tx a.writable (a.instructionContext tx L) 0 m) (tx.instrInfo a.writable ix) m)
      (tx.instrInfo a.writable ix) pk a₂ :=
    ⟨rules.writable₀, rules.writable₁, rules.program,
      by show (ranFrom tx a.writable (a.instructionContext tx L) 0 m).resizeDelta ≤ _
         rw [fres]; exact rules.growth,
      rules.authLamports⟩
  have prog' : (cleared (ranFrom tx a.writable (a.instructionContext tx L) 0 m)
      (tx.instrInfo a.writable ix) m).programKey? (tx.instrInfo a.writable ix) = some pk := by
    show (ranFrom tx a.writable (a.instructionContext tx L) 0 m).keys[_]? = _
    rw [fkeys]; exact prog
  have heapEnv : (a.executionEnv b.toBank (a.instructionContext tx L).accounts).heapSize =
      a.budget.heapSize := rfl
  have leaf := Or.elim layout
    (fun hv => transfer_effect rel
      (Svm.executeInstrN 4 (a.executionEnv b.toBank (a.instructionContext tx L).accounts))
      (a.executionEnv b.toBank (a.instructionContext tx L).accounts) rc tc prog' call' src dst rules'
      (a.budget.unitLimit - Svm.computeBudgetUnits * m) (by omega) heap heapMax
      (by rw [heapEnv, cb]; omega) hv)
    (fun fm => transfer_effect_mapped rel
      (Svm.executeInstrN 4 (a.executionEnv b.toBank (a.instructionContext tx L).accounts))
      (a.executionEnv b.toBank (a.instructionContext tx L).accounts) rc tc prog' call' src dst rules'
      (a.budget.unitLimit - Svm.computeBudgetUnits * m) (by omega) heap heapMax
      (by rw [heapEnv, cb]; omega) fm)
  obtain ⟨B', run, eff, sizes, kept₂⟩ := leaf
  -- The fee payer is a system account; the source and the destination are not it.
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
  have hacc : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      (a.instructionContext tx L).accounts[idxOf (tx.instrInfo a.writable ix) i]? =
        some (transferAcc a₀ a₁ a₂ i) := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact call.acc₀
    · exact call.acc₁
    · exact call.acc₂
  have hkey : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      a.keys[idxOf (tx.instrInfo a.writable ix) i]? = some (transferAcc k₀ k₁ k₂ i) := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact call.key₀
    · exact call.key₁
    · exact call.key₂
  obtain ⟨own₀, own₁⟩ := owner_of_relation rel src dst
  have notPayer : ∀ i, i < 3 → (transferAcc a₀ a₁ a₂ i).owner = Svm.Pubkey.tokenProgram →
      idxOf (tx.instrInfo a.writable ix) i ≠ 0 := by
    intro i hi own e
    have h := hacc i (by omega)
    rw [e, ctx, set!_get? _ _ _ _ hpos, ite_eq_left rfl] at h
    have := congrArg Svm.Account.owner (Option.some.inj h)
    exact token_ne_system (own.symm.trans (this.symm.trans payer.2))
  have ne₀ := notPayer 0 (by decide) own₀
  have ne₁ := notPayer 1 (by decide) own₁
  obtain ⟨l₀, l₁⟩ := relation_live rel
  have live₀ : a₀.lamports ≠ 0 := by rw [src.lamports]; omega
  have live₁ : a₁.lamports ≠ 0 := by rw [dst.lamports]; omega
  -- The source and destination are writable.
  have ixs : 2 < ix.accounts.size := by
    have := call.count; simp [Svm.Txn.instrInfo] at this; omega
  have wr₀ := rules.writable₀
  rw [instrInfo_writable tx a.writable ix 0 (by omega)] at wr₀
  have wr₁ := rules.writable₁
  rw [instrInfo_writable tx a.writable ix 1 (by omega)] at wr₁
  obtain ⟨r, exec, runC, held, mem, cls, payerOf⟩ := dataLeaf_commit b tx a rc admit unseen hfee hload hsys hix
    budgetIxs room prog (rules.program ▸ token_not_precompile) dep (fun i hi => call.fresh i (by omega))
    hacc hkey sizes (by rw [cb]; omega) run (by rw [heapEnv, cb]; omega)
  have bank₀ : b.account k₀ = some a₀ := by
    rw [show k₀ = transferAcc k₀ k₁ k₂ 0 from rfl, held 0 (by omega) ne₀]
    exact stored_live live₀
  have bank₁ : b.account k₁ = some a₁ := by
    rw [show k₁ = transferAcc k₀ k₁ k₂ 1 from rfl, held 1 (by omega) ne₁]
    exact stored_live live₁
  have leaf₀ := commitAt_leafChange b B' (acc := transferAcc a₀ a₁ a₂) (k := transferAcc k₀ k₁ k₂)
    (i := 0) bank₀ live₀
  have leaf₁ := commitAt_leafChange b B' (acc := transferAcc a₀ a₁ a₂) (k := transferAcc k₀ k₁ k₂)
    (i := 1) bank₁ live₁
  have kept₂' : recordData B' (recOff (transferAcc a₀ a₁ a₂) 2) (transferAcc a₀ a₁ a₂ 2).data.size =
      (transferAcc a₀ a₁ a₂ 2).data := kept₂
  have kept : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size → idxOf (tx.instrInfo a.writable ix) i = 0 →
      recordData B' (recOff (transferAcc a₀ a₁ a₂) i) (transferAcc a₀ a₁ a₂ i).data.size =
        (transferAcc a₀ a₁ a₂ i).data := by
    intro i hi z
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact absurd z ne₀
    · exact absurd z ne₁
    · exact kept₂'
  obtain ⟨payerIs, payerIn⟩ := payerOf kept
  refine ⟨r, exec, runC, bank₀, bank₁, ?_, ?_, payerIs, payerIn⟩
  · rw [eff]
    intro c hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · rw [← leaf₀]; exact mem 0 (by omega) (getD_true wr₀)
    · rw [← leaf₁]; exact mem 1 (by omega) (getD_true wr₁)
  · intro c hc
    rcases cls c hc with h | h | ⟨i, hi, rfl⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · left; rw [leaf₀, eff]; simp
      · left; rw [leaf₁, eff]; simp
      · rw [kept₂']
        by_cases z : idxOf (tx.instrInfo a.writable ix) 2 = 0
        · right; left
          show keyOf (transferAcc k₀ k₁ k₂ 2) = keyOf (a.keys.getD 0 default)
          rw [Array.getD_eq_getD_getElem?, ← z, hkey 2 (by omega)]
          rfl
        · right; right
          exact commitAt_kept b (held 2 (by omega) z)

end SolanaLift.Refine
