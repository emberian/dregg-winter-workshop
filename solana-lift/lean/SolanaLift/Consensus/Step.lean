import SolanaLift.Consensus.Track
import SolanaLift.Consensus.LtHash
import SolanaLift.Refine.AccountMap
import PanZk.Solana.Table

/-!
# A block the runtime specification executes is one bank step of the consensus statement

`executeBlock_step`: when `Svm.executeBlock` runs a block on a child of a finished bank `b`, the
bank it returns is a `PanZk.Solana.Table.Step` from `b`: its lattice vector is `b`'s advanced by a
change table that is exactly the accounts Svm changed, each as (`keyOf` address, `ofSvm` account
before, `ofSvm` account after), in increasing address order; and its bank hash is
`BankSlab.bankHash` of the parent hash, the signature count, the blockhash and that vector. The
change table includes every write of the slot (fees, sysvars, rewards, the epoch transition and
the footer), since each goes through `Svm.SlotBank.put` and `Tracks.executeBlock` covers them all.

The route: `Tracks.executeBlock` gives a covering list of addresses; its changed addresses,
sorted by `keyOf`, are the table; an unchanged address adds nothing (`sum_delta_cover`), sorting
keeps the sum, and per address the lane of `Svm.LtHash.ofAccount` is `Blake3.lattice` of
`PanZk.Solana.image` (`SolanaLift.Consensus.LtHash.ofAccount_lane`,
`SolanaLift.Refine.image_ofSvm`). The bank hash is `Svm.SlotBank.bankHash` without a hard-fork
suffix (`SolanaLift.Consensus.BankHash.bankHash_eq`).
-/

namespace SolanaLift.Consensus.Step

open Svm
open SolanaLift.Consensus.Track
open SolanaLift.Refine (ofSvm keyOf)
open PanZk.Solana.BankStep (latOpt Increasing)

set_option autoImplicit false

/-- The change at an address from bank `b` to bank `b'`. -/
def changeAt (b b' : Svm.SlotBank) (k : Svm.Pubkey) : PanZk.Solana.Change :=
  ⟨keyOf k, (b.account k).map ofSvm, (b'.account k).map ofSvm⟩

/-! ## Lanes of one account -/

theorem zeros_get (n j : Nat) : (Svm.Bytes.zeros n).get! j = 0 := by
  show (Array.replicate n (0 : UInt8))[j]! = 0
  rw [getElem!_def, Array.getElem?_replicate]
  by_cases h : j < n <;> simp [h] <;> rfl

/-- An absent account adds nothing to a lane. -/
theorem term_none (k : Pubkey) (i : Nat) : term k none i = 0 := by
  have e : LtHash.ofAccount k emptyAccount = LtHash.zero := ite_eq_left_iff.2 fun h => absurd rfl h
  simp only [term, Option.getD_none, e, LtHash.zero, lane, zeros_get]
  rfl

/-- A live account's lane is the lattice coordinate of its image. -/
theorem term_some (k : Pubkey) (a : Account) (live : a.lamports ≠ 0) (lt : a.lamports < 2 ^ 64)
    (small : a.data.size ≤ PanZk.Solana.maxData) (i : Fin 1024) :
    term k (some a) i.val = (PanZk.Solana.Blake3.lattice (PanZk.Solana.image (keyOf k) (ofSvm a)) i).val := by
  have sz : (LtHash.preimage k a).size ≤ 1024 * 2 ^ 64 := by
    have h1 := a.owner.size_eq
    have h2 := k.size_eq
    have h3 : (ByteArray.mk #[if a.executable then (1 : UInt8) else 0]).size = 1 := rfl
    have h4 : (Svm.Bytes.le 8 a.lamports).size = 8 := by
      simp only [Svm.Bytes.le, Svm.storeLE_size, Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate]
    simp only [LtHash.preimage, ByteArray.size_append, h1, h2, h3, h4]
    unfold PanZk.Solana.maxData at small
    omega
  rw [Refine.image_ofSvm k a lt]
  have := LtHash.ofAccount_lane k a live sz i
  simp only [term, Option.getD_some, lane]
  rw [this]
  rfl

/-- `latOpt` of a side of a change is the lane of what the bank holds there. -/
theorem latOpt_side (k : Pubkey) (x : Option Account)
    (ok : ∀ a, x = some a → a.lamports ≠ 0 ∧ a.lamports < 2 ^ 64 ∧ a.data.size ≤ PanZk.Solana.maxData)
    (i : Fin 1024) :
    latOpt ((x.map ofSvm).map (PanZk.Solana.image (keyOf k))) i = term k x i.val := by
  cases x with
  | none => exact (term_none k i).symm
  | some a =>
    obtain ⟨l, t, s⟩ := ok a rfl
    exact (term_some k a l t s i).symm

/-- The mapped account of a live account that fits is well-formed. -/
theorem wf_ofSvm (x : Account) (h : x.lamports ≠ 0 ∧ x.lamports < 2 ^ 64 ∧ x.data.size ≤ PanZk.Solana.maxData) :
    (ofSvm x).WF := by
  obtain ⟨l, t, s⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp only [ofSvm, UInt64.toNat_ofNat', Nat.mod_eq_of_lt t]
    omega
  · simp only [ofSvm, Array.length_toList]
    exact x.owner.size_eq
  · rw [Refine.ofSvm_data_length]
    exact s

/-! ## The bank hash -/

theorem finalize_hash {b b' : SlotBank} {blockhash hash : ByteArray}
    (h : b.finalize blockhash = some (b', hash)) : hash = b'.bankHash blockhash := by
  unfold SlotBank.finalize at h
  simp only [bind, Option.bind, pure] at h
  split at h
  · simp at h
  · dsimp only at h
    split at h
    · simp at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

/-- The bank hash of a block is the finished bank's `Svm.SlotBank.bankHash` of its blockhash. -/
theorem executeBlock_hash {c : SlotBank} {blk : Block} {o : BlockOutcome}
    (h : Svm.executeBlock c blk = .ok o) : o.bankHash = o.bank.bankHash blk.blockhash := by
  unfold Svm.executeBlock at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hp : c.prepareBlock with
  | error e => simp [hp] at h
  | ok b1 =>
    cases hr : Svm.executeBlockTxns b1 blk.txns with
    | error e => simp [hp, hr] at h
    | ok p =>
      obtain ⟨last, os⟩ := p
      simp only [hp, hr] at h
      cases hf : last.applyFooter blk.footer with
      | error e => simp [hf] at h
      | ok b3 =>
        cases hfin : b3.finalize blk.blockhash with
        | none => simp [hf, hfin] at h
        | some p =>
          obtain ⟨bank, hash⟩ := p
          simp [hf, hfin] at h
          subst o
          exact finalize_hash hfin

theorem crossed_zero (p s : Nat) : ∀ (l : List (Nat × Nat)) (n : Nat), (∀ f ∈ l, ¬ (p < f.1 ∧ f.1 ≤ s)) →
    l.foldl (fun n (x : Nat × Nat) => if (decide (p < x.1) && decide (x.1 ≤ s)) = true then n + x.2 else n) n = n := by
  intro l
  induction l with
  | nil => intro n _; rfl
  | cons f rest ih =>
    intro n h
    rw [List.foldl_cons]
    have hf := h f (List.mem_cons_self ..)
    have : (decide (p < f.1) && decide (f.1 ≤ s)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    rw [this]
    exact ih n fun g hg => h g (List.mem_cons_of_mem _ hg)

/-- A slot that crosses no hard fork hashes no restart count. -/
theorem bankHash_noFork (b : SlotBank) (blockhash : ByteArray)
    (h : ∀ f ∈ b.hardForks, ¬ (b.parentSlot < f.1 ∧ f.1 ≤ b.slot)) :
    b.bankHash blockhash = Crypto.Sha256.hash
      (Crypto.Sha256.hash (b.parentBankHash ++ Bytes.le 8 b.signatureCount ++ blockhash) ++ b.lthash) := by
  unfold SlotBank.bankHash
  dsimp only
  rw [crossed_zero b.parentSlot b.slot b.hardForks 0 h]
  rfl

/-! ## Sorted tables -/

theorem increasing_of {l : List PanZk.Solana.Bytes} (s : l.Pairwise (· ≤ ·)) (n : l.Nodup) : Increasing l := by
  induction l with
  | nil => trivial
  | cons x rest ih =>
    cases rest with
    | nil => trivial
    | cons y rest' =>
      have hxy : x ≤ y := List.rel_of_pairwise_cons s (List.mem_cons_self ..)
      have ne : x ≠ y := fun e => (List.nodup_cons.1 n).1 (e ▸ List.mem_cons_self ..)
      refine ⟨?_, ih (List.pairwise_cons.1 s).2 (List.nodup_cons.1 n).2⟩
      rcases List.le_iff_lt_or_eq.1 hxy with h | h
      · exact h
      · exact absurd h ne

/-- Addresses in `keyOf` order. -/
def byKey (a c : Pubkey) : Bool := decide (keyOf a ≤ keyOf c)

theorem sorted_keys (L : List Pubkey) : ((L.mergeSort byKey).map keyOf).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  have := List.pairwise_mergeSort (le := byKey)
    (fun a b c hab hbc => by
      simp only [byKey, decide_eq_true_eq] at hab hbc ⊢
      exact List.le_trans hab hbc)
    (fun a b => by
      simp only [byKey, Bool.or_eq_true, decide_eq_true_eq]
      exact List.le_total _ _) L
  exact this.imp fun h => by simpa [byKey] using h

/-! ## The step -/

open Classical in
/-- **A block on a child of a finished bank is one bank step.** For a run of `Svm.executeBlock`
on `b.child h slot`, the change table of every address whose account changed, in increasing
address order, takes `b`'s lattice vector to the returned bank's, and the returned bank hash is
`BankSlab.bankHash` of `h`, the signature count, the blockhash and that vector.

Who discharges the hypotheses:
* `run`: the runtime specification's execution of the block, the statement's subject.
* `noFork`: the loader; `SolanaLift.Consensus.Block` refuses a block whose slot crosses a hard
  fork, whose restart count the circuits do not hash.
* `size`: the parent bank's lattice hash has 2048 bytes. Every `put` leaves 2048 bytes
  (`Track.update_size`), so any bank that has been written to has them; the loader checks it for
  a captured bank.
* `last`: a blockhash is a 32-byte PoH hash; the loader checks the block's.
* `sig`: the signature count is a `u64` in Agave (`Bank::signature_count`); Svm states it as
  `Nat`, so the loader checks the run's count.
* `fits`, `few`: limits Agave enforces that Svm does not state (lamports are `u64`,
  `MAX_PERMITTED_DATA_LENGTH` is 10 MiB, a bank proof holds at most 65,536 changes), checked per
  block by the loader. -/
theorem executeBlock_step (b : Svm.SlotBank) (h : ByteArray) (slot : Nat) (blk : Svm.Block)
    (o : Svm.BlockOutcome)
    (run : Svm.executeBlock (b.child h slot) blk = .ok o)
    (noFork : ∀ f ∈ b.hardForks, ¬ (b.slot < f.1 ∧ f.1 ≤ slot))
    (size : b.lthash.size = 2048) (last : blk.blockhash.size = 32)
    (sig : o.bank.signatureCount < 2 ^ 64)
    (fits : ∀ k a, o.bank.account k ≠ b.account k → (b.account k = some a ∨ o.bank.account k = some a) →
      a.lamports < 2 ^ 64 ∧ a.data.size ≤ PanZk.Solana.maxData)
    (few : ∀ K : List Svm.Pubkey, K.Nodup → (∀ k ∈ K, o.bank.account k ≠ b.account k) → K.length ≤ 65536) :
    ∃ cs : List PanZk.Solana.Change,
      (∀ c, c ∈ cs ↔ ∃ k, o.bank.account k ≠ b.account k ∧ c = changeAt b o.bank k) ∧
      PanZk.Solana.Table.Step (Sha256.bytes h) (BankHash.lanes b.lthash)
        (UInt64.ofNat o.bank.signatureCount) (Sha256.bytes blk.blockhash) cs (Sha256.bytes o.bankHash)
        (BankHash.lanes o.bank.lthash) := by
  obtain ⟨frame, hsize, K, nK, cover, hl⟩ := Tracks.executeBlock run
  have cacc : ∀ k, (b.child h slot).account k = b.account k := SlotBank.child_account b h slot
  have cover' : ∀ k, o.bank.account k ≠ b.account k → k ∈ K := fun k hk => cover k (by rw [cacc]; exact hk)
  let L := K.filter fun k => decide (o.bank.account k ≠ b.account k)
  let S := L.mergeSort byKey
  have nL : L.Nodup := nK.sublist List.filter_sublist
  have memL : ∀ k, k ∈ L ↔ o.bank.account k ≠ b.account k := by
    intro k
    simp only [L, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨cover' k h, h⟩⟩
  have memS : ∀ k, k ∈ S ↔ o.bank.account k ≠ b.account k := fun k => List.mem_mergeSort.trans (memL k)
  have nS : S.Nodup := (List.mergeSort_perm L byKey).nodup_iff.2 nL
  -- What a changed address holds on either side is a live account that fits.
  have okSide : ∀ k, o.bank.account k ≠ b.account k → ∀ (x : Option Account),
      (x = b.account k ∨ x = o.bank.account k) →
      ∀ a, x = some a → a.lamports ≠ 0 ∧ a.lamports < 2 ^ 64 ∧ a.data.size ≤ PanZk.Solana.maxData := by
    intro k hk x hx a ha
    subst ha
    obtain ⟨lt, sm⟩ := fits k a hk (hx.imp Eq.symm Eq.symm)
    refine ⟨?_, lt, sm⟩
    rcases hx with e | e
    · exact Refine.account_live b k a e.symm
    · exact Refine.account_live o.bank k a e.symm
  refine ⟨S.map (changeAt b o.bank), ?_, ?_⟩
  · intro c
    simp only [List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, (memS k).1 hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, (memS k).2 hk, rfl⟩
  -- The lanes: the table's sum is the covering list's.
  have net : ∀ i : Fin 1024, PanZk.Solana.Table.net (S.map (changeAt b o.bank)) i =
      (K.map fun k => term k (o.bank.account k) i.val - term k ((b.child h slot).account k) i.val).sum := by
    intro i
    unfold PanZk.Solana.Table.net
    rw [List.map_map]
    have pointwise : S.map ((fun c : PanZk.Solana.Change => latOpt c.post i - latOpt c.pre i) ∘ changeAt b o.bank) =
        S.map (delta (b.child h slot) o.bank i.val) := by
      apply List.map_congr_left
      intro k hk
      have hk' := (memS k).1 hk
      simp only [Function.comp_apply, changeAt, PanZk.Solana.Change.post, PanZk.Solana.Change.pre, delta, cacc]
      rw [latOpt_side k _ (okSide k hk' _ (.inr rfl)) i, latOpt_side k _ (okSide k hk' _ (.inl rfl)) i]
    rw [pointwise, sum_perm_int ((List.mergeSort_perm L byKey).map _)]
    exact sum_delta_cover i.val nL nK (fun k hk => (memL k).2 (by rw [cacc] at hk; exact hk)) cover
  -- The bank hash.
  have hb : o.bank.lthash.size = 2048 := hsize size
  have hash : o.bankHash = Crypto.Sha256.hash
      (Crypto.Sha256.hash (h ++ Bytes.le 8 o.bank.signatureCount ++ blk.blockhash) ++ o.bank.lthash) := by
    rw [executeBlock_hash run, bankHash_noFork o.bank blk.blockhash ?_, frame.parentBankHash]
    · rfl
    · rw [frame.hardForks, frame.parentSlot, frame.slot]
      exact noFork
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- Every row is well-formed.
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
    have hk' := (memS k).1 hk
    refine ⟨Refine.keyOf_length k, ?_, ?_⟩
    · intro a' ha'
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 ha'
      exact wf_ofSvm x (okSide k hk' _ (.inl rfl) x hx)
    · intro a' ha'
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 ha'
      exact wf_ofSvm x (okSide k hk' _ (.inr rfl) x hx)
  · -- Every row is a change.
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
    have hk' := (memS k).1 hk
    intro e
    apply hk'
    have side := okSide k hk'
    cases hb' : b.account k with
    | none =>
      cases ho : o.bank.account k with
      | none => rfl
      | some a => simp [changeAt, hb', ho] at e
    | some a =>
      cases ho : o.bank.account k with
      | none => simp [changeAt, hb', ho] at e
      | some a' =>
        simp only [changeAt, hb', ho, Option.map_some, Option.some.injEq] at e
        rw [Refine.ofSvm_injective (side _ (.inr ho.symm) a' rfl).2.1 (side _ (.inl hb'.symm) a rfl).2.1 e.symm]
  · -- Addresses strictly increase.
    rw [List.map_map, show PanZk.Solana.Change.key ∘ changeAt b o.bank = keyOf from rfl]
    exact increasing_of (sorted_keys L) (by
      unfold List.Nodup
      rw [List.pairwise_map]
      exact nS.imp fun hne e => hne (Refine.keyOf_injective e))
  · rw [List.length_map]
    exact few S nS fun k hk => (memS k).1 hk
  · simp only [Sha256.bytes, Array.length_toList]
    exact last
  · funext i
    apply Fin.ext
    have l1 := hl i.val i.isLt
    have lb := lane_lt b.lthash i.val
    have lo := lane_lt o.bank.lthash i.val
    simp only [PanZk.Solana.Table.advance, net i]
    show lane o.bank.lthash i.val % 65536 = ((((lane b.lthash i.val % 65536 : Nat) : Int) + _) % 65536).toNat
    rw [Nat.mod_eq_of_lt lb, Nat.mod_eq_of_lt lo]
    have : (b.child h slot).lthash = b.lthash := rfl
    rw [this] at l1
    omega
  · rw [hash, BankHash.bankHash_eq h blk.blockhash o.bank.lthash o.bank.signatureCount sig hb]

end SolanaLift.Consensus.Step
