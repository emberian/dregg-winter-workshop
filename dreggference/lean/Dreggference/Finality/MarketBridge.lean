-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dreggference.Finality.EthereumChain
import Dreggference.Finality.EthereumCheck
import Dreggference.Finality.EthStep
import Dreggference.Evm.MarketEvidence
import Solana.MarketAccount

/-!
# Bridge from Finalized Ethereum Beacon / `EthStep` & MPT Walks to `Solana.MarketAccount.Evidence`

Connects the Ethereum sync-committee light client (`Dreggference.Finality.EthereumChain`,
`EthereumCheck`, `EthStep`), the Osaka RLP & Merkle-Patricia trie engine (`Osaka`, `Trie`), and
`Dreggference.Evm.MarketEvidence` directly to the multi-chain zero-signer market settlement
predicate `Solana.MarketAccount.Evidence (.evm chain account slot)`:

1. `osaka_keccak_eq`, `trie_lookup_eq`, `marketEvidence_storageWord_eq`, `marketEvidence_evm_iff`:
   `Osaka.keccak`, `Trie.lookup`, and `Dreggference.Evm.MarketEvidence.storageWord` agree
   identically with `Solana.MarketAccount.{evmKeccak, mptLookup, evmStorageWord}` on all inputs.
2. `receipt_to_market_evidence`, `receiptCheck_to_market_evidence`, `ethStep_to_market_evidence`:
   any verified Ethereum light-client `Receipt` (including executable BLS `receiptCheck` and
   `EthStep` slab circuit traces) whose finalized execution state root opens `(account, slot)` to
   `val` establishes `Solana.MarketAccount.Evidence` for `.evm chainId account slot`.
3. `beacon_finalized_markets_agree`: under `EthereumChain.Beacon` + `Honest` from a finalized
   weak-subjectivity checkpoint, two receivers evaluating any multi-chain `MarketRule.Rule` across
   `.evm`, `.solana`, and `.ledger` feeds agree when the first result fits a 256-bit word,
   or exhibit a collision or a ledger query with the reserved zero digest.
-/

namespace Dreggference.Finality.MarketBridge

open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open PanZk.Zkvm.SolanaSquared.MarketRule (Feed Shown Rule)
open PanZk.Zkvm.SolanaSquared.Book (ZeroBlock)

set_option autoImplicit false

/-! ## Byte-for-Byte Equivalence of `Osaka` / `Trie` / `Evm.MarketEvidence` and `Solana.MarketAccount` -/

private theorem map_opt_bind {α β γ : Type} (f : β → γ) (x : Option α) (k : α → Option β) :
    (x >>= k).map f = x >>= (fun a => (k a).map f) := by
  cases x <;> rfl

private theorem opt_bind_map {α β γ : Type} (f : α → β) (x : Option α) (k : β → Option γ) :
    (x.map f) >>= k = x >>= (fun a => k (f a)) := by
  cases x <;> rfl

private theorem some_bind {α β : Type} (a : α) (k : α → Option β) : (some a >>= k) = k a := rfl

private theorem map_ite {α β : Type} (f : α → β) (c : Prop) [Decidable c] (a b : Option α) :
    (if c then a else b).map f = if c then a.map f else b.map f := by
  split <;> rfl

theorem osaka_big_eq : Osaka.big = Solana.MarketAccount.evmBig := rfl

theorem osaka_keccak_eq : Osaka.keccak = Solana.MarketAccount.evmKeccak := rfl

theorem osaka_integer_eq : Osaka.integer = Solana.MarketAccount.rlpInteger := rfl

theorem evm_be_eq : Dreggference.Evm.MarketEvidence.be = Solana.MarketAccount.evmBe := rfl

theorem trie_hash_eq : Trie.hash = Solana.MarketAccount.evmHash := rfl

theorem trie_nibbles_eq : Trie.nibbles = Solana.MarketAccount.mptNibbles := rfl

theorem trie_emptyRoot_eq : Trie.emptyRoot = Solana.MarketAccount.emptyTrieRoot := rfl

def toRlpItem (x : Osaka.Item) : Solana.MarketAccount.RlpItem :=
  ⟨x.list, x.body, x.rest⟩

theorem splitItem_eq (list : Bool) (n : Nat) (tail : Raw) :
    (Osaka.splitItem list n tail).map toRlpItem = Solana.MarketAccount.rlpSplitItem list n tail := by
  unfold Osaka.splitItem Solana.MarketAccount.rlpSplitItem
  rcases tail.splitAt n with ⟨body, rest⟩
  simp only [map_opt_bind, pure, Option.map_some, toRlpItem]

theorem take_eq (raw : Raw) :
    (Osaka.take raw).map toRlpItem = Solana.MarketAccount.rlpTake raw := by
  cases raw with
  | nil => rfl
  | cons tag tail =>
    unfold Osaka.take Solana.MarketAccount.rlpTake
    change Option.map toRlpItem _ = _
    simp only [osaka_integer_eq, guard, pure, map_opt_bind, map_ite, Option.map_some, toRlpItem, splitItem_eq]

theorem listBody_eq (raw : Raw) :
    Osaka.listBody raw = Solana.MarketAccount.rlpListBody raw := by
  unfold Osaka.listBody Solana.MarketAccount.rlpListBody
  rw [← take_eq]
  cases Osaka.take raw <;> rfl

theorem blob_eq (raw : Raw) :
    Trie.blob raw = Solana.MarketAccount.rlpBlob raw := by
  unfold Trie.blob Solana.MarketAccount.rlpBlob
  rw [← take_eq]
  cases Osaka.take raw <;> rfl

theorem parts_eq (fuel : Nat) (body : Raw) :
    Trie.parts fuel body = Solana.MarketAccount.rlpParts fuel body := by
  induction fuel generalizing body with
  | zero => rfl
  | succ n ih =>
    unfold Trie.parts Solana.MarketAccount.rlpParts
    by_cases he : body.isEmpty = true
    · simp [he]
    · simp only [he, ← take_eq, opt_bind_map, toRlpItem]
      cases Osaka.take body with
      | none => rfl
      | some it => simp [ih]

theorem items_eq (limit : Nat) (raw : Raw) :
    Trie.items limit raw = Solana.MarketAccount.rlpItems limit raw := by
  unfold Trie.items Solana.MarketAccount.rlpItems
  rw [listBody_eq]
  cases Solana.MarketAccount.rlpListBody raw <;> simp [parts_eq]

def toMptRef : Trie.Ref → Solana.MarketAccount.MptRef
  | .root d => .root d
  | .child d => .child d
  | .embedded r => .embedded r

theorem reference_eq (encoded : Raw) :
    (Trie.reference encoded).map toMptRef = Solana.MarketAccount.mptReference encoded := by
  unfold Trie.reference Solana.MarketAccount.mptReference
  rw [← take_eq]
  cases Osaka.take encoded with
  | none => rfl
  | some it =>
    simp [osaka_big_eq, guard, pure, bind, Option.bind, Alternative.failure, toRlpItem]
    (repeat' split) <;> first | rfl | simp_all

theorem load_eq (ref : Trie.Ref) (proof : List Raw) :
    Trie.load ref proof = Solana.MarketAccount.mptLoad (toMptRef ref) proof := by
  cases ref <;> cases proof <;> rfl

def toMptAction : Trie.Action → Solana.MarketAccount.MptAction
  | .stop a => .stop a
  | .follow c s => .follow (toMptRef c) s

theorem pair_eq (path child key : Raw) :
    (Trie.pair path child key).map toMptAction = Solana.MarketAccount.mptPair path child key := by
  unfold Trie.pair Solana.MarketAccount.mptPair
  rw [blob_eq, blob_eq, ← reference_eq, trie_nibbles_eq]
  cases Solana.MarketAccount.rlpBlob path with
  | none => rfl
  | some encoded =>
    simp only [bind, Option.bind]
    rcases Solana.MarketAccount.mptNibbles encoded with _ | ⟨flag, _ | ⟨low, more⟩⟩
    · rfl
    · rfl
    · simp [guard, pure, Alternative.failure]
      cases Solana.MarketAccount.rlpBlob child <;> cases Trie.reference child <;>
        (repeat' split) <;> first | rfl | simp_all [toMptAction]

theorem branch_eq (children : List Raw) (key : Raw) :
    (Trie.branch children key).map toMptAction = Solana.MarketAccount.mptBranch children key := by
  unfold Trie.branch Solana.MarketAccount.mptBranch
  cases key with
  | nil => simp only [blob_eq, map_opt_bind, pure, Option.map_some, toMptAction]
  | cons nib rest =>
    simp only [blob_eq, ← reference_eq, map_opt_bind, opt_bind_map, map_ite, pure, Option.map_some, toMptAction]

theorem inspect_eq (raw key : Raw) :
    (Trie.inspect raw key).map toMptAction = Solana.MarketAccount.mptInspect raw key := by
  unfold Trie.inspect Solana.MarketAccount.mptInspect
  by_cases empty : raw = [0x80]
  · rw [ite_eq_left empty, ite_eq_left empty]
    rfl
  · rw [ite_eq_right empty, ite_eq_right empty, items_eq]
    cases Solana.MarketAccount.rlpItems 17 raw with
    | none => rfl
    | some xs =>
      simp only [some_bind]
      rcases xs with _ | ⟨p, _ | ⟨child, _ | _⟩⟩
      · simp only [map_opt_bind, branch_eq]
      · simp only [map_opt_bind, branch_eq]
      · exact pair_eq p child key
      · simp only [map_opt_bind, branch_eq]

theorem walk_eq (fuel : Nat) (ref : Trie.Ref) (key : Raw) (proof : List Raw) :
    Trie.walk fuel ref key proof = Solana.MarketAccount.mptWalk fuel (toMptRef ref) key proof := by
  induction fuel generalizing ref key proof with
  | zero => rfl
  | succ n ih =>
    unfold Trie.walk Solana.MarketAccount.mptWalk
    rw [load_eq]
    cases Solana.MarketAccount.mptLoad (toMptRef ref) proof with
    | none => rfl
    | some rr =>
      rcases rr with ⟨raw, rest⟩
      simp only [bind, Option.bind]
      rw [← inspect_eq]
      cases Trie.inspect raw key with
      | none => rfl
      | some act => cases act <;> simp [toMptAction, ih]

/-- **Exact equivalence of `Dreggference.Finality.Trie.lookup` and `Solana.MarketAccount.mptLookup`.** -/
theorem trie_lookup_eq (root : Nat) (key : Raw) (proof : List Raw) :
    Trie.lookup root key proof = Solana.MarketAccount.mptLookup root key proof := by
  unfold Trie.lookup Solana.MarketAccount.mptLookup
  split
  · rw [trie_nibbles_eq]; exact walk_eq (2 * key.length + 1) (.root root) _ proof
  · rfl

theorem storageOf_eq (leaf : Raw) :
    Dreggference.Evm.MarketEvidence.storageOf leaf = Solana.MarketAccount.accountStorageOf leaf := by
  unfold Dreggference.Evm.MarketEvidence.storageOf Solana.MarketAccount.accountStorageOf
  rw [items_eq]
  cases Solana.MarketAccount.rlpItems 4 leaf with
  | none => rfl
  | some xs =>
    simp only [bind, Option.bind]
    rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨s, _ | ⟨_, _ | _⟩⟩⟩⟩ <;>
      simp [blob_eq, osaka_big_eq, guard, pure, Alternative.failure]

theorem wordOf_eq (leaf : Raw) :
    Dreggference.Evm.MarketEvidence.wordOf leaf = Solana.MarketAccount.storageWordOf leaf := by
  unfold Dreggference.Evm.MarketEvidence.wordOf Solana.MarketAccount.storageWordOf
  rw [blob_eq]
  cases Solana.MarketAccount.rlpBlob leaf <;> rfl

/-- **Exact equivalence of `Dreggference.Evm.MarketEvidence.storageWord` and `Solana.MarketAccount.evmStorageWord`.** -/
theorem marketEvidence_storageWord_eq (root account slot : Nat) (ap sp : List Raw) :
    Dreggference.Evm.MarketEvidence.storageWord root account slot ap sp =
      Solana.MarketAccount.evmStorageWord root account slot ap sp := by
  unfold Dreggference.Evm.MarketEvidence.storageWord Solana.MarketAccount.evmStorageWord
  rw [trie_lookup_eq, trie_hash_eq, evm_be_eq]
  cases Solana.MarketAccount.mptLookup root (Solana.MarketAccount.evmHash (Solana.MarketAccount.evmBe 20 account)) ap with
  | none => rfl
  | some ans =>
    cases ans with
    | none => rfl
    | some leaf =>
      simp only [Option.bind_some, storageOf_eq]
      cases Solana.MarketAccount.accountStorageOf leaf with
      | none => rfl
      | some s =>
        simp only [Option.bind_some]
        change (if s = Solana.MarketAccount.emptyTrieRoot then _ else _) = _
        split
        · rfl
        · rw [trie_lookup_eq]
          cases Solana.MarketAccount.mptLookup s (Solana.MarketAccount.evmHash (Solana.MarketAccount.evmBe 32 slot)) sp with
          | none => rfl
          | some valOpt =>
            cases valOpt with
            | none => rfl
            | some v => simp [Option.bind_some, wordOf_eq]

theorem marketEvidence_evm_iff {I N : Raw → Prop} {F : Solana.MarketAccount.Followed}
    {chain account slot t n : Nat} :
    Dreggference.Evm.MarketEvidence.Evidence N F.evm (.evm chain account slot) t n ↔
      Solana.MarketAccount.Evidence I N F (.evm chain account slot) t n := by
  simp only [Dreggference.Evm.MarketEvidence.Evidence, Solana.MarketAccount.Evidence,
    marketEvidence_storageWord_eq]

/-! ## Bridging Finalized Beacon / `EthStep` Receipts to `Solana.MarketAccount.Evidence` -/

/-- Big-endian 256-bit execution state root extracted from an SSZ 32-byte `Word`. -/
def execRootNat (w : Ssz.Word) : Nat := Osaka.big w.toList

/-- Install a light-client store's finalized execution state root at `(chainId, blockNum)` in `Followed`.

**`blockNum` is the caller's.** The store has the final beacon root, its slot and the execution state root, and neither the number nor the hash of the execution block
(`EthereumChain.State`), so nothing below ties the root to the number it is installed at: the theorems of this section hold for whichever number is given, and two receivers agree
when they give the same one (`beacon_finalized_markets_agree`). A receiver that takes numbers from headers needs the block's hash, by an opening of the execution payload's
`block_hash` under the final beacon root, and then `Solana.MarketAccount.AncestryEvidence` from that hash. A header that merely has the state root in it names no block: its number and
its parent are whatever its writer put there. -/
def followedWithBeacon (F : Solana.MarketAccount.Followed) (chainId blockNum : Nat)
    (store : EthereumChain.State) : Solana.MarketAccount.Followed :=
  { F with evm := fun c b => if c = chainId ∧ b = blockNum then some (execRootNat store.stateRoot) else F.evm c b }

/-- **Any verified Ethereum light-client `Receipt` + Merkle-Patricia storage opening establishes `Solana.MarketAccount.Evidence`.** -/
theorem receipt_to_market_evidence {agg : EthereumChain.Aggregate} {net : EthereumChain.Network}
    {trustedRoot : Ssz.Word} {bs : EthereumChain.Bootstrap}
    {ps : List (EthereumChain.Update × Ssz.Committee)} {store : EthereumChain.State}
    (r : EthereumChain.Receipt agg net trustedRoot bs ps store)
    (I N : Raw → Prop) (F : Solana.MarketAccount.Followed) (chainId blockNum account slot val : Nat)
    {ap sp : List Raw} (hap : ∀ x ∈ ap, N x) (hsp : ∀ x ∈ sp, N x)
    (hword : Dreggference.Evm.MarketEvidence.storageWord (execRootNat store.stateRoot) account slot ap sp = some val) :
    (EthereumChain.finalHeader bs ps).execution.stateRoot = store.stateRoot ∧
      Solana.MarketAccount.Evidence I N (followedWithBeacon F chainId blockNum store)
        (.evm chainId account slot) blockNum val := by
  refine ⟨(EthereumChain.receipt_opens r).2.2.2, ?_⟩
  refine ⟨execRootNat store.stateRoot, ap, sp, ?_, hap, hsp, ?_⟩
  · simp [followedWithBeacon]
  · rwa [← marketEvidence_storageWord_eq]

/-- **Executable BLS `EthereumCheck.receiptCheck` acceptance yields `Solana.MarketAccount.Evidence`.** -/
theorem receiptCheck_to_market_evidence {net : EthereumChain.Network} {trustedRoot : Ssz.Word}
    {bs : EthereumChain.Bootstrap} {ps : List (EthereumChain.Update × Ssz.Committee)}
    {store : EthereumChain.State}
    (ok : EthereumCheck.receiptCheck net trustedRoot bs ps = some store)
    (I N : Raw → Prop) (F : Solana.MarketAccount.Followed) (chainId blockNum account slot val : Nat)
    {ap sp : List Raw} (hap : ∀ x ∈ ap, N x) (hsp : ∀ x ∈ sp, N x)
    (hword : Dreggference.Evm.MarketEvidence.storageWord (execRootNat store.stateRoot) account slot ap sp = some val) :
    (EthereumChain.finalHeader bs ps).execution.stateRoot = store.stateRoot ∧
      Solana.MarketAccount.Evidence I N (followedWithBeacon F chainId blockNum store)
        (.evm chainId account slot) blockNum val :=
  receipt_to_market_evidence (EthereumCheck.receiptCheck_sound ok) I N F chainId blockNum account slot val hap hsp hword

/-- **`EthStep` slab circuit bootstrap & update traces establish `Solana.MarketAccount.Evidence`.** -/
theorem ethStep_to_market_evidence {agg : EthereumChain.Aggregate} {net : EthereumChain.Network}
    {dom : Ssz.Word} {e0 : Nat}
    (hdom : ∀ e, e0 ≤ e → net.domainAt e = dom) (he0 : 32 * e0 + 1 < 2 ^ 64)
    {wb : Nat → BitVec 64} (br : ∀ r ∈ EthStep.bootRows, r.Sat wb)
    (bi : ∀ x ∈ EthStep.bootInsts, PanZk.Passkey.Sha256ArxChain.ShaSat wb x)
    {store : EthereumChain.State}
    {ts : List ((Nat → BitVec 64) × EthereumChain.Bytes × Ssz.Committee)}
    (tr : EthStep.Traces agg dom e0 (EthStep.stateOf wb EthStep.sOut) ts store)
    (I N : Raw → Prop) (F : Solana.MarketAccount.Followed) (chainId blockNum account slot val : Nat)
    {ap sp : List Raw} (hap : ∀ x ∈ ap, N x) (hsp : ∀ x ∈ sp, N x)
    (hword : Dreggference.Evm.MarketEvidence.storageWord (execRootNat store.stateRoot) account slot ap sp = some val) :
    EthereumChain.Receipt agg net (EthSlab.wordOf wb EthStep.rootG) (EthStep.bootstrapOf wb)
      (ts.map EthStep.signedOf) store ∧
    (EthereumChain.finalHeader (EthStep.bootstrapOf wb) (ts.map EthStep.signedOf)).execution.stateRoot =
      store.stateRoot ∧
    Solana.MarketAccount.Evidence I N (followedWithBeacon F chainId blockNum store)
      (.evm chainId account slot) blockNum val := by
  have r := EthStep.receipt_of_traces hdom he0 br bi tr
  exact ⟨r, receipt_to_market_evidence r I N F chainId blockNum account slot val hap hsp hword⟩

open PanZk.Zkvm.SolanaSquared.Book in
/-- One zero reply breaks the commitment even without two different requests. -/
#tooth single_zero_is_not_a_clash :
    let ask : Asked := fun a b => a = Dg.zero ∧ b = Dg.zero
    let compress : Comp := fun a _ => a
    Broken compress ask ∧ ¬ Clash compress ask := by
  intro ask compress
  refine ⟨Or.inr ⟨Dg.zero, Dg.zero, ⟨rfl, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨a, b, c, d, ⟨ha, hb⟩, ⟨hc, hd⟩, ne, _⟩
  exact ne (Prod.ext (ha.trans hc.symm) (hb.trans hd.symm))

#assert_std_axioms single_zero_is_not_a_clash

/-- The first receiver checks the result fits a settlement word. Agreement transfers that
bound to the other receiver. A query returning the reserved zero digest is a separate outcome. -/
theorem accounts_agree_word {I N : Raw → Prop} {F : Solana.MarketAccount.Followed}
    (sh : ∀ c, ∀ e ∈ F.solana c, Solana.Root.Shape e.2.delta)
    {l l' : Shown}
    (ok : ∀ e ∈ l, Solana.MarketAccount.Evidence I N F e.1.1 e.1.2 e.2)
    (ok' : ∀ e ∈ l', Solana.MarketAccount.Evidence I N F e.1.1 e.1.2 e.2)
    {rule : Rule} {v v' : Nat} (hv : rule.eval l.view = some v) (hv' : rule.eval l'.view = some v')
    (fits : v < 2 ^ 256) :
    (∃ i j, I i ∧ I j ∧ Solana.MarketAccount.Collides i j) ∨
    (∃ c d, N c ∧ N d ∧ c ≠ d ∧ Osaka.keccak c = Osaka.keccak d) ∨
    PanZk.Zkvm.SolanaSquared.Book.Clash F.comp F.asked ∨
    ZeroBlock F.comp F.asked ∨
    v = v' ∧ v < 2 ^ 256 ∧ v' < 2 ^ 256 := by
  rcases Solana.MarketAccount.accounts_agree sh ok ok' hv hv' with a | b | (c | z) | e
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr (.inl c))
  · exact .inr (.inr (.inr (.inl z)))
  · exact .inr (.inr (.inr (.inr ⟨e, fits, e ▸ fits⟩)))

/-- **Two receivers anchoring Ethereum state roots via any finalized Beacon light-client receipts settle
multi-chain market rules (`.evm`, `.solana`, `.ledger`) at one number** if the first result fits a word,
unless there is a collision or a ledger query returns the reserved zero digest. -/
theorem beacon_finalized_markets_agree
    {agg : EthereumChain.Aggregate} {net : EthereumChain.Network} {b : EthereumChain.Beacon}
    (hon : EthereumChain.Honest agg net b) {f : Ssz.Header} {trustedRoot : Ssz.Word}
    (trusted : b.final f) (anchor : f.root Ssz.sha = trustedRoot)
    {bs₁ bs₂ : EthereumChain.Bootstrap}
    {ps₁ ps₂ : List (EthereumChain.Update × Ssz.Committee)}
    {store₁ store₂ : EthereumChain.State}
    (r₁ : EthereumChain.Receipt agg net trustedRoot bs₁ ps₁ store₁)
    (r₂ : EthereumChain.Receipt agg net trustedRoot bs₂ ps₂ store₂)
    (sameSlot : store₁.slot = store₂.slot)
    {I N : Raw → Prop} {F : Solana.MarketAccount.Followed} {chainId blockNum : Nat}
    (sh : ∀ c, ∀ e ∈ F.solana c, Solana.Root.Shape e.2.delta)
    {l₁ l₂ : Shown}
    (ok₁ : ∀ e ∈ l₁, Solana.MarketAccount.Evidence I N (followedWithBeacon F chainId blockNum store₁) e.1.1 e.1.2 e.2)
    (ok₂ : ∀ e ∈ l₂, Solana.MarketAccount.Evidence I N (followedWithBeacon F chainId blockNum store₂) e.1.1 e.1.2 e.2)
    {rule : Rule} {x₁ x₂ : Nat}
    (eval₁ : rule.eval l₁.view = some x₁) (eval₂ : rule.eval l₂.view = some x₂) (fits : x₁ < 2 ^ 256) :
    Ssz.Clash (EthereumChain.receiptSeen hon f bs₁ ps₁ ++ EthereumChain.receiptSeen hon f bs₂ ps₂ ++
      (EthereumChain.finalHeader bs₁ ps₁).blocks ++ (EthereumChain.finalHeader bs₂ ps₂).blocks) ∨
    (∃ i j, I i ∧ I j ∧ Solana.MarketAccount.Collides i j) ∨
    (∃ a c, N a ∧ N c ∧ a ≠ c ∧ Osaka.keccak a = Osaka.keccak c) ∨
    PanZk.Zkvm.SolanaSquared.Book.Clash F.comp F.asked ∨
    ZeroBlock F.comp F.asked ∨
    x₁ = x₂ ∧ x₁ < 2 ^ 256 ∧ x₂ < 2 ^ 256 := by
  rcases EthereumChain.finalized_binds hon trusted anchor r₁ r₂ sameSlot with ⟨_, srEq⟩ | shaCol
  · have hF : followedWithBeacon F chainId blockNum store₂ = followedWithBeacon F chainId blockNum store₁ := by
      simp [followedWithBeacon, srEq]
    rw [hF] at ok₂
    have sh' : ∀ c, ∀ e ∈ (followedWithBeacon F chainId blockNum store₁).solana c, Solana.Root.Shape e.2.delta := sh
    exact .inr (accounts_agree_word sh' ok₁ ok₂ eval₁ eval₂ fits)
  · exact .inl shaCol

#assert_std_axioms map_opt_bind opt_bind_map some_bind map_ite
#assert_std_axioms osaka_big_eq osaka_keccak_eq osaka_integer_eq evm_be_eq trie_hash_eq trie_nibbles_eq trie_emptyRoot_eq
  splitItem_eq take_eq listBody_eq blob_eq parts_eq items_eq reference_eq load_eq pair_eq branch_eq
  inspect_eq walk_eq trie_lookup_eq storageOf_eq wordOf_eq marketEvidence_storageWord_eq
  marketEvidence_evm_iff receipt_to_market_evidence receiptCheck_to_market_evidence
  ethStep_to_market_evidence accounts_agree_word beacon_finalized_markets_agree

end Dreggference.Finality.MarketBridge
