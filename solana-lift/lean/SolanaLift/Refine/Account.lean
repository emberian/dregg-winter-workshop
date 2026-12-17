import SolanaLift.Refine.Execute
import SolanaLift.Accounts

/-!
# The runtime's accounts as the accounts of the consensus statement

The consensus side states a bank step over `PanZk.Solana.Change`: an address
and the account before and after, as `PanZk.Solana.Account`. The runtime
model holds `Svm.Account` at `Svm.Pubkey`. This file is the map between them
and the leaf's statement in that shape.

* `ofSvm`, `keyOf`: an `Svm` account and address as the consensus side's.
* `image_ofSvm`: `PanZk.Solana.image` of the mapped account is the byte
  string `Svm.LtHash.ofAccount` hashes.
* `AccountWords.account`: circuit words that are the image of an `Svm`
  account decode (`imageAccount`, `imageKey`) to the mapped account.
* `transfer_effect`: the `PanZk.Solana.Effect` a Transfer leaf publishes is
  the list of (address, account before, account after) of exactly the two
  entries `Svm.bpfExecute` changes in the transaction's account table.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf SolanaLift SolanaLift.Transfer PanZk.Solana
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound

set_option autoImplicit false

/-- An `Svm` account as the consensus statement's account. -/
def ofSvm (a : Svm.Account) : Account :=
  { lamports := UInt64.ofNat a.lamports, data := a.data.data.toList, executable := a.executable,
    owner := a.owner.bytes.data.toList }

/-- An `Svm` address as bytes. -/
def keyOf (k : Svm.Pubkey) : Bytes := k.bytes.data.toList

theorem bytesAt_all (b : ByteArray) : bytesAt b 0 b.size = b.data.toList := by
  apply List.ext_getElem
  · simp [bytesAt]
  · intro i h₁ h₂
    have lt : i < b.data.size := by simpa [bytesAt] using h₁
    simp only [bytesAt, List.getElem_map, List.getElem_range, Nat.zero_add, Array.getElem_toList]
    rw [get!_eq_getElem?, Array.getElem?_eq_getElem lt]
    rfl

theorem u64le_toList (v : Nat) : (Svm.Bytes.u64le v).data.toList = leBytes 8 v := by
  rw [leBytes_eq_map, ← bytesAt_all, u64le_size]
  apply List.map_congr_left
  intro i hi
  rw [Nat.zero_add, u64le_get v i (List.mem_range.1 hi)]

/-- **The mapped account's image is what the runtime's lattice hash absorbs**
    (the argument of `Svm.LtHash.ofAccount`), for lamports that fit a word. -/
theorem image_ofSvm (k : Svm.Pubkey) (a : Svm.Account) (h : a.lamports < 2 ^ 64) :
    image (keyOf k) (ofSvm a) =
      (Svm.Bytes.le 8 a.lamports ++ a.data ++ ByteArray.mk #[if a.executable then 1 else 0] ++
        a.owner.bytes ++ k.bytes).data.toList := by
  simp only [image, ofSvm, keyOf, ByteArray.data_append, Array.toList_append, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt h]
  rw [show (Svm.Bytes.le 8 a.lamports).data.toList = leBytes 8 a.lamports from u64le_toList _]
  cases a.executable <;> rfl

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

/-- **The leaf's published effect is the runtime's change to the account
    table.** Under the hypotheses of `transfer_bpfExecute`: `Svm.bpfExecute`
    returns the transaction with the data of the source and destination
    replaced, and the `PanZk.Solana.Effect` the leaf publishes for the step is
    the source's and the destination's (address, account before, account
    after), read off that table. -/
theorem transfer_effect {s x tt : List Word} (rel : Relation transferStep ports s x tt)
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
      effect s tt = ⟨[⟨keyOf k₀, some (ofSvm a₀), some (ofSvm { a₀ with data := d₀ })⟩,
        ⟨keyOf k₁, some (ofSvm a₁), some (ofSvm { a₁ with data := d₁ })⟩]⟩ ∧
      d₀.size = 165 ∧ d₁.size = 165 := by
  obtain ⟨d₀, d₁, run, post₀, post₁⟩ :=
    transfer_bpfExecute rel invoke env rc prog call src dst rules cu hcu heap heapMax budget
  refine ⟨d₀, d₁, run, ?_, post₀.size, post₁.size⟩
  unfold effect
  rw [change_ofSvm (by decide) src post₀, change_ofSvm (by decide) dst post₁]

end SolanaLift.Refine
