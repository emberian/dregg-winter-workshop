import SolanaLift.Refine.Execute
import SolanaLift.Refine.AccountMap
import SolanaLift.Accounts

/-!
# The runtime's accounts as the accounts of the consensus statement

The consensus side states a bank step over `PanZk.Solana.Change`: an address
and the account before and after, as `PanZk.Solana.Account`. The runtime
model holds `Svm.Account` at `Svm.Pubkey`. The map between them (`ofSvm`,
`keyOf`, `image_ofSvm`) is in `SolanaLift.Refine.AccountMap`; this file states
the leaf in that shape.

* `AccountWords.account`: circuit words that are the image of an `Svm`
  account decode (`imageAccount`, `imageKey`) to the mapped account.
* `transfer_effect`: the `PanZk.Solana.Effect` a Transfer leaf publishes is
  the list of (address, account before, account after) of exactly the two
  entries `Svm.bpfExecute` changes in the transaction's account table.
* `accountWord`, `accountWords_of`: the circuit words of any 165-byte
  account, which are its image.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf SolanaLift SolanaLift.Transfer PanZk.Solana
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound

set_option autoImplicit false

theorem bytesAt_all (b : ByteArray) : bytesAt b 0 b.size = b.data.toList := by
  apply List.ext_getElem
  · simp [bytesAt]
  · intro i h₁ h₂
    have lt : i < b.data.size := by simpa [bytesAt] using h₁
    simp only [bytesAt, List.getElem_map, List.getElem_range, Nat.zero_add, Array.getElem_toList]
    rw [get!_eq_getElem?, Array.getElem?_eq_getElem lt]
    rfl

/-- **Circuit words that are an `Svm` account decode to the mapped account.** -/
theorem AccountWords.account {k : Svm.Pubkey} {a : Svm.Account} {w : Nat → Word} {o : Nat}
    (aw : AccountWords k a w o) : imageAccount w o = ofSvm a ∧ imageKey w o = keyOf k := by
  have data : imageData w o = a.data.data.toList := by
    unfold imageData
    have d := aw.data
    rw [wordsBytes_read (b := a.data) (p := 0) (n := 8) (fun i hi => by
        rw [Nat.zero_add]; exact d i (by omega)),
      show w (o + 9) = (readU64LE a.data (0 + 8 * 8)).toBitVec by
        rw [Nat.zero_add, d 8 (by decide)]; rfl,
      wordBytes_read,
      wordsBytes_read (b := a.data) (p := 0 + 8 * 9) (n := 11) (fun i hi => by
        rw [show 0 + 8 * 9 + 8 * i = 8 * (9 + i) by omega, d (9 + i) (by omega)]
        congr 2; omega),
      tail_read a.data 160 _ aw.tail, bytesAt_append, bytesAt_append,
      show (160 : Nat) = 0 + (8 * 8 + 8 + 8 * 11) from rfl, bytesAt_append, ← bytesAt_all, aw.size]
  have owner : wordsBytes w (o + 23) 4 = a.owner.bytes.data.toList := by
    rw [wordsBytes_read (b := a.owner.bytes) (p := 0) (fun i hi => by
        rw [Nat.zero_add]; exact aw.owner i hi), ← bytesAt_all, Svm.Pubkey.size_eq]
  have key : wordsBytes w (o + 27) 4 = k.bytes.data.toList := by
    rw [wordsBytes_read (b := k.bytes) (p := 0) (fun i hi => by
        rw [Nat.zero_add]; exact aw.key i hi), ← bytesAt_all, Svm.Pubkey.size_eq]
  refine ⟨?_, key⟩
  have lam : (⟨w o⟩ : UInt64) = UInt64.ofNat a.lamports := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', aw.lamports, Nat.mod_eq_of_lt (w o).isLt]
    rfl
  have exe : (w (o + 22) != 0#64) = a.executable := by
    have e := aw.executable
    cases hx : a.executable <;> rw [hx] at e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at e
    · have : w (o + 22) = 0#64 := BitVec.eq_of_toNat_eq e
      rw [this]; rfl
    · have : w (o + 22) = 1#64 := BitVec.eq_of_toNat_eq e
      rw [this]; rfl
  simp only [imageAccount, ofSvm, data, owner, lam, exe]

theorem AccountWords.congr {k : Svm.Pubkey} {a : Svm.Account} {w v : Nat → Word} {o : Nat}
    (same : ∀ j, j < 31 → v (o + j) = w (o + j)) (aw : AccountWords k a w o) :
    AccountWords k a v o where
  lamports := by rw [show v o = v (o + 0) from rfl, same 0 (by decide)]; exact aw.lamports
  size := aw.size
  data i hi := by
    rw [show o + 1 + i = o + (1 + i) by omega, same (1 + i) (by omega),
      show o + (1 + i) = o + 1 + i by omega]
    exact aw.data i hi
  tail := by rw [same 21 (by decide)]; exact aw.tail
  executable := by rw [same 22 (by decide)]; exact aw.executable
  owner i hi := by
    rw [show o + 23 + i = o + (23 + i) by omega, same (23 + i) (by omega),
      show o + (23 + i) = o + 23 + i by omega]
    exact aw.owner i hi
  key i hi := by
    rw [show o + 27 + i = o + (27 + i) by omega, same (27 + i) (by omega),
      show o + (27 + i) = o + 27 + i by omega]
    exact aw.key i hi

/-- The change a step publishes at image `o`, when the words before and after
    are the `Svm` accounts `a` and `a'` at address `k`. -/
theorem change_ofSvm {s x t : List Word} {o : Nat} (ho : o + 31 ≤ 62) {k : Svm.Pubkey}
    {a a' : Svm.Account} (pre : AccountWords k a (view s x) o)
    (post : AccountWords k a' (view t x) o) :
    change s t o = ⟨keyOf k, some (ofSvm a), some (ofSvm a')⟩ := by
  have inState : ∀ (l : List Word) (j : Nat), j < 31 → at! l (o + j) = view l x (o + j) := by
    intro l j hj
    unfold view
    rw [ite_eq_left (by omega)]
  obtain ⟨acc, key⟩ := (pre.congr (inState s)).account
  obtain ⟨acc', -⟩ := (post.congr (inState t)).account
  simp only [change, acc, key, acc']

/-- The change the commit makes for account `i` of a leaf whose program
    changes only account data: the account before at its address, and after
    with its record's data in the buffer the program left. -/
def leafChange (acc : Nat → Svm.Account) (k : Nat → Svm.Pubkey) (B' : ByteArray) (i : Nat) : Change :=
  ⟨keyOf (k i), some (ofSvm (acc i)),
    some (ofSvm { acc i with data := recordData B' (recOff acc i) (acc i).data.size })⟩

set_option maxHeartbeats 1000000 in
/-- **The leaf's published effect is the runtime's change to the account
    table.** Under the hypotheses of `transfer_bpfExecute`: `Svm.bpfExecute`
    returns the transaction's accounts written back, and the
    `PanZk.Solana.Effect` the leaf publishes for the step is the source's and
    the destination's (address, account before, account after) as the
    write-back leaves them (`leafChange`). -/
theorem transfer_effect {s x tt : List Word} (rel : Relation transferStep ports s x tt)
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
      effect s tt = ⟨[leafChange (transferAcc a₀ a₁ a₂) (transferAcc k₀ k₁ k₂) B' 0,
        leafChange (transferAcc a₀ a₁ a₂) (transferAcc k₀ k₁ k₂) B' 1]⟩ ∧
      (∀ i, i < instr.accounts.size →
        (recordData B' (recOff (transferAcc a₀ a₁ a₂) i) (transferAcc a₀ a₁ a₂ i).data.size).size =
          (transferAcc a₀ a₁ a₂ i).data.size) ∧
      recordData B' (recOff (transferAcc a₀ a₁ a₂) 2) a₂.data.size = a₂.data := by
  obtain ⟨B', run, post₀, post₁, sizes, kept₂⟩ :=
    transfer_bpfExecute rel invoke env rc tc prog call src dst rules cu hcu heap heapMax budget hvas
  refine ⟨B', run, ?_, sizes, kept₂⟩
  have off₁ : recOff (transferAcc a₀ a₁ a₂) 1 = 10512 := by
    show 8 + (Trjitt.Decompile.Layout.aligned a₀.data.size + 10336) = 10512
    rw [src.size]; rfl
  unfold effect leafChange
  rw [change_ofSvm (by decide) src post₀, change_ofSvm (by decide) dst post₁, off₁,
    show recOff (transferAcc a₀ a₁ a₂) 0 = 8 from rfl]
  simp only [transferAcc]
  rw [src.size, dst.size]

/-! ## Accounts as circuit words -/

/-- Word `j` of the image of account `a` at address `k`: lamports, the
    twenty data words, the five-byte tail, the executable flag, the owner,
    the address. -/
def accountWord (k : Svm.Pubkey) (a : Svm.Account) (j : Nat) : Word :=
  if j = 0 then BitVec.ofNat 64 a.lamports
  else if j < 21 then (readU64LE a.data (8 * (j - 1))).toBitVec
  else if j = 21 then (readU64LE a.data 160).toBitVec &&& 0xffffffffff#64
  else if j = 22 then (if a.executable then 1#64 else 0#64)
  else if j < 27 then (readU64LE a.owner.bytes (8 * (j - 23))).toBitVec
  else (readU64LE k.bytes (8 * (j - 27))).toBitVec

/-- Words that are an account's `accountWord`s are its image. -/
theorem accountWords_of {k : Svm.Pubkey} {a : Svm.Account} {w : Nat → Word} {o : Nat}
    (hw : ∀ j, j < 31 → w (o + j) = accountWord k a j) (size : a.data.size = 165)
    (lam : a.lamports < 2 ^ 64) : AccountWords k a w o where
  lamports := by
    rw [show o = o + 0 from rfl, hw 0 (by decide)]
    simp [accountWord, Nat.mod_eq_of_lt lam]
  size := size
  data i hi := by
    rw [show o + 1 + i = o + (1 + i) by omega, hw (1 + i) (by omega)]
    unfold accountWord
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show 1 + i - 1 = i by omega]
    rfl
  tail := by
    rw [hw 21 (by decide)]
    rfl
  executable := by
    rw [hw 22 (by decide)]
    unfold accountWord
    simp only [show (22 : Nat) ≠ 0 by decide, show ¬ (22 : Nat) < 21 by decide,
      show (22 : Nat) ≠ 21 by decide, ite_false, ite_true]
    cases a.executable <;> rfl
  owner i hi := by
    rw [show o + 23 + i = o + (23 + i) by omega, hw (23 + i) (by omega)]
    unfold accountWord
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), show 23 + i - 23 = i by omega]
    rfl
  key i hi := by
    rw [show o + 27 + i = o + (27 + i) by omega, hw (27 + i) (by omega)]
    unfold accountWord
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), show 27 + i - 27 = i by omega]
    rfl

end SolanaLift.Refine
