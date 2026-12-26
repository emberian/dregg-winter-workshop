-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.MarketBridge
import Dreggference.Finality.Receipt

/-!
# Blocks of Base and of Robinhood Chain, from a finalized state of Ethereum

Both chains settle to Ethereum, so a state root of Ethereum's that is final has in it which of their blocks the rollup's contract took for final. This file opens that,
reads the L2 block's header, walks from it to earlier ones, and reads markets and fills there. `solana_squared::l2_rollup_finality` is the same in Rust.

* **Base** (OP Stack, `OpStackAnchorProof`). The `AnchorStateRegistry` keeps the *address* of the last dispute game that it took for an anchor (`anchorGame`, slot 2 in version 3.7.0).
  Its root claim is in no storage: the game is a clone whose immutable arguments, `creator ‖ rootClaim ‖ …`, are in its code. So the registry's slot is opened, then the game's
  account for its code hash, then the code. The claim is `keccak256(0³² ‖ stateRoot ‖ messagePasserStorageRoot ‖ blockHash)`. (`startingAnchorRoot`, slots 3 and 4, is
  what the registry began with, and not where it is.)
* **Robinhood Chain** (Arbitrum Nitro with BoLD, `ArbitrumOrbitConfirmProof`). The rollup keeps the hash of the last *confirmed* assertion (`_latestConfirmed`, slot 116), which is
  `keccak256(parent ‖ keccak256(abi.encode(state)) ‖ inboxAcc)`, and the state begins with the L2 block's hash and its send root. The rollup before BoLD kept
  `confirmData = keccak256(blockHash ‖ sendRoot)` in each node, from the node's creation on: that alone would show what somebody *said*, and not that it was confirmed.

What a receiver has to have for itself is in `Settlement`: the contract, the words of its storage that say which code runs behind its proxy, and where the anchor is. Whoever
may upgrade those contracts can change what they mean. A proof is then refused, for the words are others, until the receiver takes new ones.

* `rollup_unique` (`opStack_l2_stateRoot_unique`, `orbit_l2_stateRoot_unique`): under one state root of Ethereum's a rollup has one block at a height, or two of the byte strings
  shown have one Keccak-256 digest. `rollup_beacon_unique`: so it is for two receivers of Ethereum's light client.
* `rollup_market_evidence`, `base_and_robinhood_market_evidence`: a storage word of such a block is evidence of the market's feed on that chain.
* `authenticate_8453_and_4663_crosschain_fill`: a fill's record, from the receipts of such a block.
-/

namespace Dreggference.Finality.RollupL2Bridge

open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Finality.Trie (word blob nodes items lookup lookup_unique Binds)
open Dreggference.Finality.Receipt (Bundle Context Events VerifiedFill Delivered logs event publish quad insertName)
open Dreggference.Finality.Funded (part num textBytes)
open Dreggference.Evm.MarketEvidence (storageWord word_unique binds be Apart)
open Dreggference.Finality.MarketBridge (execRootNat)
open Solana.MarketAccount (EvmAncestry decodeEvmHeader rlpItems rlpBlob evmTopNumber)
open PanZk.Zkvm.SolanaSquared.MarketRule (Feed Shown Rule)
open PanZk.Zkvm.SolanaSquared.Book (ZeroBlock)

set_option autoImplicit false

/-! ## Collisions at hand, and what a digest binds -/

/-- Two of the byte strings `S` have one Keccak-256 digest. -/
def Clash (S : List Raw) : Prop := ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Osaka.keccak a = Osaka.keccak b

theorem Clash.mono {S T : List Raw} (h : Clash S) (sub : ∀ x ∈ S, x ∈ T) : Clash T := by
  obtain ⟨a, ha, b, hb, r⟩ := h
  exact ⟨a, sub a ha, b, sub b hb, r⟩

theorem apart_or_clash (S : List Raw) : Apart (· ∈ S) ∨ Clash S := by
  by_cases h : Apart (· ∈ S)
  · exact .inl h
  · simp only [Apart, Classical.not_forall] at h
    obtain ⟨a, b, ha, hb, e, ne⟩ := h
    exact .inr ⟨a, ha, b, hb, ne, e⟩

private theorem foldl_bound (xs : Raw) (a : Nat) :
    xs.foldl (fun a b => 256 * a + b.toNat) a < (a + 1) * 256 ^ xs.length := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
    rw [List.foldl_cons, List.length_cons, Nat.pow_succ']
    refine Nat.lt_of_lt_of_le (ih _) ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by have := b.toNat_lt; omega)

/-- A digest has 256 bits. -/
theorem keccak_lt (x : Raw) : Osaka.keccak x < 256 ^ 32 := by
  have h : ∀ xs : Raw, xs.length = 32 → Osaka.big xs < 256 ^ 32 := fun xs e => by
    have := foldl_bound xs 0
    rw [e] at this
    simpa [Osaka.big] using this
  exact h _ (by simp)

private theorem low_digits {n m k : Nat} (h : ∀ i < k, n / 256 ^ i % 256 = m / 256 ^ i % 256) :
    n % 256 ^ k = m % 256 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih fun i hi => h i (by omega), h k (by omega)]

theorem word_inj {n m : Nat} (hn : n < 256 ^ 32) (hm : m < 256 ^ 32) (h : word n = word m) : n = m := by
  have digits : ∀ i < 32, n / 256 ^ i % 256 = m / 256 ^ i % 256 := fun i hi => by
    have e := List.map_inj_left.1 h i (by simpa using hi)
    simpa using congrArg UInt8.toNat e
  have e := low_digits digits
  rwa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at e

theorem word_length (n : Nat) : (word n).length = 32 := by simp [word]

/-- One digest, written as bytes, is one digest. -/
theorem hash_eq {a b : Raw} (h : Trie.hash a = Trie.hash b) : Osaka.keccak a = Osaka.keccak b :=
  word_inj (keccak_lt a) (keccak_lt b) h

theorem hash_length (a : Raw) : (Trie.hash a).length = 32 := word_length _

/-! ## A block of the rollup -/

/-- The fields of a rollup's header that a reader of its state and receipts needs. A header of Base has 21 fields and one of Nitro 16, and the ones read are at the same places. -/
def l2Block (raw : Raw) : Option Receipt.Block := do
  let h ← decodeEvmHeader raw
  let xs ← rlpItems 32 raw
  let receipts ← rlpBlob (← xs[5]?)
  if receipts.length = 32 then
    return ⟨⟨h.parent, h.number, h.timestamp⟩, h.stateRoot, Osaka.big receipts⟩
  else none

/-- A header and what it says. -/
structure L2 where
  raw : Raw
  block : Receipt.Block
  reads : l2Block raw = some block

namespace L2

def hash (b : L2) : Nat := Osaka.keccak b.raw
def height (b : L2) : Nat := b.block.header.height
def state (b : L2) : Nat := b.block.state
def receipts (b : L2) : Nat := b.block.receipts
def stamp (b : L2) : Nat := b.block.header.stamp
def parent (b : L2) : Nat := b.block.header.parent

theorem ext_raw {a b : L2} (h : a.raw = b.raw) : a = b := by
  obtain ⟨r, x, hx⟩ := a
  obtain ⟨r', y, hy⟩ := b
  obtain rfl : r = r' := h
  obtain rfl := Option.some.inj (hx.symm.trans hy)
  rfl

theorem decodes (b : L2) : decodeEvmHeader b.raw = some ⟨b.parent, b.state, b.height, b.stamp⟩ := by
  obtain ⟨raw, block, reads⟩ := b
  obtain ⟨h, hh, r⟩ := Option.bind_eq_some_iff.mp reads
  obtain ⟨xs, _, r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨x, _, r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨p, _, r⟩ := Option.bind_eq_some_iff.mp r
  split at r
  · obtain rfl := Option.some.inj r
    exact hh
  · cases r

end L2

def readL2 (raw : Raw) : Option L2 :=
  match h : l2Block raw with
  | some b => some ⟨raw, b, h⟩
  | none => none

theorem readL2_raw {raw : Raw} {b : L2} (h : readL2 raw = some b) : b.raw = raw := by
  unfold readL2 at h
  split at h
  · obtain rfl := Option.some.inj h; rfl
  · cases h

/-- The header whose digest is the 32 bytes `digest`. -/
def openHeader (raw digest : Raw) : Option L2 :=
  if digest.length = 32 ∧ Trie.hash raw = digest then readL2 raw else none

theorem openHeader_spec {raw digest : Raw} {b : L2} (h : openHeader raw digest = some b) :
    b.raw = raw ∧ digest.length = 32 ∧ Trie.hash raw = digest := by
  unfold openHeader at h
  split at h
  · next ok => exact ⟨readL2_raw h, ok⟩
  · cases h

/-! ## Base: the registry's game, its code, and the output root -/

/-- Each of the words that say which code runs behind a proxy is as the receiver has it. -/
def wordsHold (root account : Nat) (ap : List Raw) : List (Nat × Nat) → List (List Raw) → Bool
  | [], [] => true
  | (slot, w) :: ps, sp :: sps => storageWord root account slot ap sp == some w && wordsHold root account ap ps sps
  | _, _ => false

/-- What a receiver has of an OP Stack chain. -/
structure OpStackPins where
  registry : Nat
  /-- Slots of the registry and the words in them that say which code it runs. -/
  logic : List (Nat × Nat)
  /-- Where the registry keeps the address of its anchor game. -/
  anchorSlot : Nat
  /-- The game's code up to its immutable arguments, with the address of its implementation in it. -/
  clone : Raw
  deriving Repr

structure OpStackAnchorProof where
  account : List Raw
  logic : List (List Raw)
  anchor : List Raw
  game : List Raw
  code : Raw
  stateRoot : Raw
  messagePasserRoot : Raw
  blockHash : Raw
  header : Raw
  deriving Repr

/-- The 128 bytes that an output root of version 0 is the digest of. -/
def outputPreimage (state passer block : Raw) : Raw := List.replicate 32 0 ++ state ++ passer ++ block

/-- The code hash in an account's leaf. -/
def codeHashOf (leaf : Raw) : Option Raw := do
  let [_, _, _, c] ← items 4 leaf | none
  blob c

/-- The root claim in a game's code, after the address of its creator. -/
def rootClaim (clone code : Raw) : Raw := (code.drop (clone.length + 20)).take 32

namespace OpStackAnchorProof

def verify (pins : OpStackPins) (root : Nat) (p : OpStackAnchorProof) : Option L2 :=
  if wordsHold root pins.registry p.account pins.logic p.logic = true then
    (storageWord root pins.registry pins.anchorSlot p.account p.anchor).bind fun game =>
    if game ≠ 0 ∧ game < 2 ^ 160 then
      (lookup root (Trie.hash (be 20 game)) p.game).bind fun leaf =>
      leaf.bind fun leaf =>
      if codeHashOf leaf = some (Trie.hash p.code) ∧ p.code.take pins.clone.length = pins.clone ∧
          p.stateRoot.length = 32 ∧ p.messagePasserRoot.length = 32 ∧
          rootClaim pins.clone p.code = Trie.hash (outputPreimage p.stateRoot p.messagePasserRoot p.blockHash) then
        (openHeader p.header p.blockHash).bind fun b =>
        if b.state = Osaka.big p.stateRoot then some b else none
      else none
    else none
  else none

/-- The byte strings that the proof has hashed. -/
def seen (p : OpStackAnchorProof) : List Raw :=
  p.account ++ p.anchor ++ p.game ++ [p.code, outputPreimage p.stateRoot p.messagePasserRoot p.blockHash, p.header]

/-- What an accepted proof shows. -/
theorem verify_spec {pins : OpStackPins} {root : Nat} {p : OpStackAnchorProof} {b : L2} (ok : p.verify pins root = some b) :
    wordsHold root pins.registry p.account pins.logic p.logic = true ∧
    ∃ game leaf, storageWord root pins.registry pins.anchorSlot p.account p.anchor = some game ∧ game ≠ 0 ∧
      lookup root (Trie.hash (be 20 game)) p.game = some (some leaf) ∧ codeHashOf leaf = some (Trie.hash p.code) ∧
      p.code.take pins.clone.length = pins.clone ∧ p.stateRoot.length = 32 ∧ p.messagePasserRoot.length = 32 ∧
      rootClaim pins.clone p.code = Trie.hash (outputPreimage p.stateRoot p.messagePasserRoot p.blockHash) ∧
      b.raw = p.header ∧ Trie.hash p.header = p.blockHash ∧ b.state = Osaka.big p.stateRoot := by
  unfold verify at ok
  split at ok
  · next logic =>
    obtain ⟨game, hg, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · next live =>
      obtain ⟨leaf?, hl, some_⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨leaf, rfl, ok'⟩ := Option.bind_eq_some_iff.mp some_
      split at ok'
      · next c =>
        obtain ⟨x, hx, ok⟩ := Option.bind_eq_some_iff.mp ok'
        split at ok
        · next st =>
          obtain rfl := Option.some.inj ok
          obtain ⟨hr, _, hh⟩ := openHeader_spec hx
          exact ⟨logic, game, leaf, hg, live.1, hl, c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2, hr, hh, st⟩
        · cases ok
      · cases ok'
    · cases ok
  · cases ok

theorem unique {pins : OpStackPins} {root : Nat} {p q : OpStackAnchorProof} {a b : L2}
    (hp : p.verify pins root = some a) (hq : q.verify pins root = some b) : a = b ∨ Clash (p.seen ++ q.seen) := by
  rcases (apart_or_clash (p.seen ++ q.seen)).symm with c | apart
  · exact .inr c
  obtain ⟨_, g, l, hg, _, hl, hc, _, ls, lm, claim, hr, hh, _⟩ := verify_spec hp
  obtain ⟨_, g', l', hg', _, hl', hc', _, ls', lm', claim', hr', hh', _⟩ := verify_spec hq
  have inp : ∀ {x}, x ∈ p.seen → x ∈ p.seen ++ q.seen := List.mem_append_left _
  have inq : ∀ {x}, x ∈ q.seen → x ∈ p.seen ++ q.seen := List.mem_append_right _
  obtain rfl := word_unique apart (fun n h => inp (by simp [seen, h])) (fun n h => inp (by simp [seen, h]))
    (fun n h => inq (by simp [seen, h])) (fun n h => inq (by simp [seen, h])) hg hg'
  have leaves := lookup_unique hl hl' (binds apart (fun n h => inp (by simp [seen, h])) (fun n h => inq (by simp [seen, h])))
  obtain rfl := Option.some.inj leaves
  have codes : p.code = q.code := apart _ _ (inp (by simp [seen])) (inq (by simp [seen]))
    (hash_eq (Option.some.inj (hc.symm.trans hc')))
  rw [codes] at claim
  have pre := apart _ _ (inp (by simp [seen])) (inq (by simp [seen])) (hash_eq (claim.symm.trans claim'))
  have blocks : p.blockHash = q.blockHash := (List.append_inj pre (by simp [ls, ls', lm, lm'])).2
  have headers : p.header = q.header := apart _ _ (inp (by simp [seen])) (inq (by simp [seen]))
    (hash_eq (hh.trans (blocks.trans hh'.symm)))
  exact .inl (L2.ext_raw (hr.trans (headers.trans hr'.symm)))

end OpStackAnchorProof

/-! ## Robinhood Chain: the confirmed assertion -/

/-- What a receiver has of a Nitro chain with BoLD. -/
structure OrbitPins where
  rollup : Nat
  /-- Slots of the rollup and the words in them that say which code it runs: its administrator's and everybody's. -/
  logic : List (Nat × Nat)
  /-- Where the rollup keeps the hash of its last confirmed assertion. -/
  confirmedSlot : Nat
  deriving Repr

structure ArbitrumOrbitConfirmProof where
  account : List Raw
  logic : List (List Raw)
  confirmed : List Raw
  parentAssertion : Raw
  blockHash : Raw
  sendRoot : Raw
  inboxPosition : Nat
  positionInMessage : Nat
  endHistoryRoot : Raw
  inboxAcc : Raw
  header : Raw
  deriving Repr

namespace ArbitrumOrbitConfirmProof

/-- `abi.encode` of the state after an assertion, whose machine finished (status 1). A machine that failed has shown no block. -/
def statePreimage (p : ArbitrumOrbitConfirmProof) : Raw :=
  p.blockHash ++ (p.sendRoot ++ word p.inboxPosition ++ word p.positionInMessage ++ word 1 ++ p.endHistoryRoot)

def assertionPreimage (p : ArbitrumOrbitConfirmProof) : Raw :=
  p.parentAssertion ++ (Trie.hash p.statePreimage ++ p.inboxAcc)

def verify (pins : OrbitPins) (root : Nat) (p : ArbitrumOrbitConfirmProof) : Option L2 :=
  if wordsHold root pins.rollup p.account pins.logic p.logic = true then
    (storageWord root pins.rollup pins.confirmedSlot p.account p.confirmed).bind fun assertion =>
    if assertion = Osaka.keccak p.assertionPreimage ∧ p.parentAssertion.length = 32 ∧ p.sendRoot.length = 32 ∧
        p.endHistoryRoot.length = 32 ∧ p.inboxAcc.length = 32 ∧ p.inboxPosition < 2 ^ 64 ∧ p.positionInMessage < 2 ^ 64 then
      openHeader p.header p.blockHash
    else none
  else none

def seen (p : ArbitrumOrbitConfirmProof) : List Raw :=
  p.account ++ p.confirmed ++ [p.assertionPreimage, p.statePreimage, p.header]

theorem verify_spec {pins : OrbitPins} {root : Nat} {p : ArbitrumOrbitConfirmProof} {b : L2} (ok : p.verify pins root = some b) :
    wordsHold root pins.rollup p.account pins.logic p.logic = true ∧
    storageWord root pins.rollup pins.confirmedSlot p.account p.confirmed = some (Osaka.keccak p.assertionPreimage) ∧
    p.parentAssertion.length = 32 ∧ p.blockHash.length = 32 ∧ b.raw = p.header ∧ Trie.hash p.header = p.blockHash := by
  unfold verify at ok
  split at ok
  · next logic =>
    obtain ⟨a, ha, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · next c =>
      obtain ⟨hr, hl, hh⟩ := openHeader_spec ok
      exact ⟨logic, by rw [ha, c.1], c.2.1, hl, hr, hh⟩
    · cases ok
  · cases ok

theorem unique {pins : OrbitPins} {root : Nat} {p q : ArbitrumOrbitConfirmProof} {a b : L2}
    (hp : p.verify pins root = some a) (hq : q.verify pins root = some b) : a = b ∨ Clash (p.seen ++ q.seen) := by
  rcases (apart_or_clash (p.seen ++ q.seen)).symm with c | apart
  · exact .inr c
  obtain ⟨_, ha, lp, lb, hr, hh⟩ := verify_spec hp
  obtain ⟨_, ha', lp', lb', hr', hh'⟩ := verify_spec hq
  have inp : ∀ {x}, x ∈ p.seen → x ∈ p.seen ++ q.seen := List.mem_append_left _
  have inq : ∀ {x}, x ∈ q.seen → x ∈ p.seen ++ q.seen := List.mem_append_right _
  have one := word_unique apart (fun n h => inp (by simp [seen, h])) (fun n h => inp (by simp [seen, h]))
    (fun n h => inq (by simp [seen, h])) (fun n h => inq (by simp [seen, h])) ha ha'
  have pre := apart _ _ (inp (by simp [seen])) (inq (by simp [seen])) one
  have states := (List.append_inj (List.append_inj pre (lp.trans lp'.symm)).2
    ((hash_length _).trans (hash_length _).symm)).1
  have state := apart _ _ (inp (by simp [seen])) (inq (by simp [seen])) (hash_eq states)
  have blocks := (List.append_inj state (lb.trans lb'.symm)).1
  have headers : p.header = q.header := apart _ _ (inp (by simp [seen])) (inq (by simp [seen]))
    (hash_eq (hh.trans (blocks.trans hh'.symm)))
  exact .inl (L2.ext_raw (hr.trans (headers.trans hr'.symm)))

end ArbitrumOrbitConfirmProof

/-! ## A rollup, whichever it is, and the blocks before its anchor -/

inductive Settlement where
  | opStack (pins : OpStackPins)
  | orbit (pins : OrbitPins)
  deriving Repr

/-- A rollup: its chain's id, that of the chain it settles to, and what a receiver has of the contracts there. -/
structure Rollup where
  chain : Nat
  parentChain : Nat
  settlement : Settlement
  deriving Repr

inductive Anchor where
  | opStack (p : OpStackAnchorProof)
  | orbit (p : ArbitrumOrbitConfirmProof)
  deriving Repr

def Anchor.seen : Anchor → List Raw
  | .opStack p => p.seen
  | .orbit p => p.seen

/-- The rollup's block that its contract holds for final in the state `root` of the chain it settles to. -/
def Rollup.anchor (r : Rollup) (root : Nat) (a : Anchor) : Option L2 :=
  match r.settlement, a with
  | .opStack pins, .opStack p => p.verify pins root
  | .orbit pins, .orbit p => p.verify pins root
  | _, _ => none

theorem anchor_unique {r : Rollup} {root : Nat} {a a' : Anchor} {x y : L2}
    (h : r.anchor root a = some x) (h' : r.anchor root a' = some y) : x = y ∨ Clash (a.seen ++ a'.seen) := by
  unfold Rollup.anchor at h h'
  cases hs : r.settlement <;> cases a <;> cases a' <;> simp only [hs] at h h' <;> first
    | exact OpStackAnchorProof.unique h h'
    | exact ArbitrumOrbitConfirmProof.unique h h'
    | cases h
    | cases h'

/-- The block before `b`, by its header. Blocks of one second have one timestamp on both chains, so the height alone says that it is before. -/
def child (b : L2) (raw : Raw) : Option L2 :=
  if Osaka.keccak raw = b.parent then
    (readL2 raw).bind fun a => if a.height + 1 = b.height then some a else none
  else none

theorem child_spec {b a : L2} {raw : Raw} (h : child b raw = some a) :
    a.raw = raw ∧ Osaka.keccak raw = b.parent ∧ a.height + 1 = b.height := by
  unfold child at h
  split at h
  · next e =>
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next n => obtain rfl := Option.some.inj h; exact ⟨readL2_raw hx, e, n⟩
    · cases h
  · cases h

/-- Down from `b` by the headers before it. -/
def descend (b : L2) : List Raw → Option L2
  | [] => some b
  | raw :: rest => (child b raw).bind fun a => descend a rest

theorem descend_height {b a : L2} {hs : List Raw} (h : descend b hs = some a) : a.height + hs.length = b.height := by
  induction hs generalizing b with
  | nil => obtain rfl := Option.some.inj h; rfl
  | cons raw rest ih =>
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    have := ih h
    have := (child_spec hx).2.2
    rw [List.length_cons]
    omega

theorem descend_unique {b x y : L2} {hs hs' : List Raw} (h : descend b hs = some x) (h' : descend b hs' = some y)
    (same : x.height = y.height) : x = y ∨ Clash (hs ++ hs') := by
  rcases (apart_or_clash (hs ++ hs')).symm with c | apart
  · exact .inr c
  refine .inl ?_
  have len : hs.length = hs'.length := by
    have := descend_height h
    have := descend_height h'
    omega
  have inp : ∀ r ∈ hs, r ∈ hs ++ hs' := fun _ => List.mem_append_left _
  have inq : ∀ r ∈ hs', r ∈ hs ++ hs' := fun _ => List.mem_append_right _
  generalize hs ++ hs' = S at apart inp inq
  induction hs generalizing b hs' with
  | nil =>
    cases hs' with
    | nil => exact Option.some.inj (h.symm.trans h')
    | cons => cases len
  | cons raw rest ih =>
    cases hs' with
    | nil => cases len
    | cons raw' rest' =>
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, h'⟩ := Option.bind_eq_some_iff.mp h'
      have e : raw = raw' := apart _ _ (inp _ List.mem_cons_self) (inq _ List.mem_cons_self)
        ((child_spec hu).2.1.trans (child_spec hv).2.1.symm)
      subst e
      obtain rfl := Option.some.inj (hu.symm.trans hv)
      exact ih h h' (Nat.succ.inj len) (fun r m => inp r (List.mem_cons_of_mem _ m)) (fun r m => inq r (List.mem_cons_of_mem _ m))

/-- The headers from the anchor down are the ancestry that `Solana.MarketAccount` reads. -/
theorem descend_ancestry {b a : L2} {hs : List Raw} (h : descend b hs = some a) :
    EvmAncestry b.hash (b.raw :: hs) a.height a.state := by
  induction hs generalizing b with
  | nil =>
    obtain rfl := Option.some.inj h
    exact .here rfl b.decodes rfl rfl
  | cons raw rest ih =>
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hr, hp, hn⟩ := child_spec hx
    have tail := ih h
    have hash : x.hash = b.parent := by rw [L2.hash, hr, hp]
    rw [hash, hr] at tail
    refine .parent rfl b.decodes tail (below := x.height) ?_ hn.symm
    rw [← hr, evmTopNumber, x.decodes]
    rfl

/-- The rollup's block that the headers `hs` come down to from its anchor. -/
def Rollup.follow (r : Rollup) (root : Nat) (a : Anchor) (hs : List Raw) : Option L2 :=
  (r.anchor root a).bind fun b => descend b hs

/-- What a receiver has hashed to come to a block. -/
def followSeen (a : Anchor) (hs : List Raw) : List Raw := a.seen ++ hs

/-- **Under one state of the chain it settles to, a rollup has one block at a height**: one header, so one state root and one root of receipts. -/
theorem rollup_unique {r : Rollup} {root : Nat} {a a' : Anchor} {hs hs' : List Raw} {x y : L2}
    (h : r.follow root a hs = some x) (h' : r.follow root a' hs' = some y) (same : x.height = y.height) :
    x = y ∨ Clash (followSeen a hs ++ followSeen a' hs') := by
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b', hb', h'⟩ := Option.bind_eq_some_iff.mp h'
  rcases anchor_unique hb hb' with rfl | c
  · rcases descend_unique h h' same with e | c
    · exact .inl e
    · exact .inr (c.mono fun x hx => by simp only [followSeen, List.mem_append] at hx ⊢; grind)
  · exact .inr (c.mono fun x hx => by simp only [followSeen, List.mem_append] at hx ⊢; grind)

/-- **Base's state and receipts at a height are one** under one state root of Ethereum's, or a collision is at hand. -/
theorem opStack_l2_stateRoot_unique {chain parentChain : Nat} {pins : OpStackPins} {root : Nat} {p q : OpStackAnchorProof} {hs hs' : List Raw} {x y : L2}
    (h : (Rollup.mk chain parentChain (.opStack pins)).follow root (.opStack p) hs = some x)
    (h' : (Rollup.mk chain parentChain (.opStack pins)).follow root (.opStack q) hs' = some y) (same : x.height = y.height) :
    (x.state = y.state ∧ x.receipts = y.receipts) ∨ Clash (p.seen ++ hs ++ (q.seen ++ hs')) :=
  (rollup_unique h h' same).imp_left fun e => by rw [e]; exact ⟨rfl, rfl⟩

/-- **Robinhood Chain's state and receipts at a height are one** under one state root of Ethereum's, or a collision is at hand. -/
theorem orbit_l2_stateRoot_unique {chain parentChain : Nat} {pins : OrbitPins} {root : Nat} {p q : ArbitrumOrbitConfirmProof} {hs hs' : List Raw} {x y : L2}
    (h : (Rollup.mk chain parentChain (.orbit pins)).follow root (.orbit p) hs = some x)
    (h' : (Rollup.mk chain parentChain (.orbit pins)).follow root (.orbit q) hs' = some y) (same : x.height = y.height) :
    (x.state = y.state ∧ x.receipts = y.receipts) ∨ Clash (p.seen ++ hs ++ (q.seen ++ hs')) :=
  (rollup_unique h h' same).imp_left fun e => by rw [e]; exact ⟨rfl, rfl⟩

/-! ## The four chains, as they are deployed -/

/-- Where a proxy keeps the address of its code (ERC-1967), and Nitro's rollup that of the code for everybody but its administrator. -/
def implementationSlot : Nat := 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc
def secondarySlot : Nat := 0x2b1dbce74324248c222f0ec2d5ed7bd323cfc425b336f0253c5ccfda7265546d

/-- A clone that delegates to `implementation` and has 778 bytes of arguments and their length behind its code. -/
def gameClone (implementation : Nat) : Raw :=
  be 98 (0x36602c57343d527f9e4ac34f21c619cefc926c8bd93b54bf5a39c7ab2127a895af1cc0691d7e3dff593da1005b363d3d373d3d3d3d61030a806062363936013d73 * 256 ^ 33
    + implementation * 256 ^ 13 + 0x5af43d3d93803e606057fd5bf3)

/-- Base, by the contracts on Ethereum's mainnet of December 2026. -/
def base : Rollup :=
  ⟨8453, 1, .opStack ⟨0x909f6cf47ed12f010A796527f562bFc26C7F4E72, [(implementationSlot, 0x4483f964f6711cb55f633820ed174e780369b99d)], 2,
    gameClone 0x25bc6cc6b8731d038d87c5ca1cb707f16f927f46⟩⟩

/-- Base Sepolia, by those on Sepolia. -/
def baseSepolia : Rollup :=
  ⟨84532, 11155111, .opStack ⟨0x2fF5cC82dBf333Ea30D8ee462178ab1707315355, [(implementationSlot, 0xb1cc9f8422042eda9eb36a408002517d7c772ac7)], 2,
    gameClone 0xbd53275ae41202c3eca97cbb1bdb7c8db5b4ea19⟩⟩

def nitroLogic : List (Nat × Nat) :=
  [(implementationSlot, 0xab7a44ce7e66963d2116dce74ab63eef88266c82), (secondarySlot, 0xedc23dfc7d1e57ec07ea5ff7419634dbae08ed2c)]

/-- Robinhood Chain, by the contracts on Ethereum's mainnet of December 2026. -/
def robinhood : Rollup := ⟨4663, 1, .orbit ⟨0x23A19d23e89166adedbDcB432518AB01e4272D94, nitroLogic, 116⟩⟩

/-- Robinhood Chain's testnet, by those on Sepolia. -/
def robinhoodTestnet : Rollup := ⟨46630, 11155111, .orbit ⟨0xdc5F8E399DBd8a9F5F87AeC4C23Beb12431b386D, nitroLogic, 116⟩⟩

/-! ## From the finality of Ethereum's beacon chain -/

/-- **Two receivers of Ethereum's light client have one block of a rollup at a height**, if their stores are at one slot, or a collision of SHA-256 or of Keccak-256 is at hand.
Nobody but Ethereum's sync committees is taken at their word. -/
theorem rollup_beacon_unique {agg : EthereumChain.Aggregate} {net : EthereumChain.Network} {b : EthereumChain.Beacon}
    (hon : EthereumChain.Honest agg net b) {f : Ssz.Header} {trustedRoot : Ssz.Word}
    (trusted : b.final f) (anchor : f.root Ssz.sha = trustedRoot)
    {bs₁ bs₂ : EthereumChain.Bootstrap} {ps₁ ps₂ : List (EthereumChain.Update × Ssz.Committee)} {store₁ store₂ : EthereumChain.State}
    (r₁ : EthereumChain.Receipt agg net trustedRoot bs₁ ps₁ store₁) (r₂ : EthereumChain.Receipt agg net trustedRoot bs₂ ps₂ store₂)
    (sameSlot : store₁.slot = store₂.slot)
    {r : Rollup} {a₁ a₂ : Anchor} {hs₁ hs₂ : List Raw} {x y : L2}
    (h₁ : r.follow (execRootNat store₁.stateRoot) a₁ hs₁ = some x) (h₂ : r.follow (execRootNat store₂.stateRoot) a₂ hs₂ = some y)
    (same : x.height = y.height) :
    Ssz.Clash (EthereumChain.receiptSeen hon f bs₁ ps₁ ++ EthereumChain.receiptSeen hon f bs₂ ps₂ ++
      (EthereumChain.finalHeader bs₁ ps₁).blocks ++ (EthereumChain.finalHeader bs₂ ps₂).blocks) ∨
    Clash (followSeen a₁ hs₁ ++ followSeen a₂ hs₂) ∨ x = y := by
  rcases EthereumChain.finalized_binds hon trusted anchor r₁ r₂ sameSlot with ⟨_, e⟩ | c
  · rw [← e] at h₂
    exact .inr (rollup_unique h₁ h₂ same).symm
  · exact .inl c

/-! ## Markets -/

/-- What a receiver follows, with the state root of the rollup's block at the height that its header has. -/
def withBlock (F : Solana.MarketAccount.Followed) (chain : Nat) (b : L2) : Solana.MarketAccount.Followed :=
  { F with evm := fun c n => if c = chain ∧ n = b.height then some b.state else F.evm c n }

/-- **A storage word of a rollup's block is evidence of the feed on that chain at that height**: under what the receiver follows with the block, and under the anchor's hash
alone by the headers down from it. Of the state of the other chain, `F.evm r.parentChain n`, only the root is asked. -/
theorem rollup_market_evidence {I N : Raw → Prop} {F : Solana.MarketAccount.Followed} {r : Rollup} {root n : Nat} {a : Anchor} {hs : List Raw} {head x : L2}
    (_final : F.evm r.parentChain n = some root) (ha : r.anchor root a = some head) (hd : descend head hs = some x)
    {account slot val : Nat} {ap sp : List Raw} (hN : ∀ e ∈ head.raw :: hs, N e) (hap : ∀ e ∈ ap, N e) (hsp : ∀ e ∈ sp, N e)
    (opened : storageWord x.state account slot ap sp = some val) :
    r.follow root a hs = some x ∧
    Solana.MarketAccount.Evidence I N (withBlock F r.chain x) (.evm r.chain account slot) x.height val ∧
    Solana.MarketAccount.AncestryEvidence I N F (fun c => if c = r.chain then some head.hash else none) (.evm r.chain account slot) x.height val := by
  rw [MarketBridge.marketEvidence_storageWord_eq] at opened
  refine ⟨Option.bind_eq_some_iff.mpr ⟨head, ha, hd⟩, ⟨x.state, ap, sp, by simp [withBlock], hap, hsp, opened⟩,
    ⟨head.hash, head.raw :: hs, x.state, ap, sp, by simp, hN, descend_ancestry hd, hap, hsp, opened⟩⟩

/-- **Markets on Base and on Robinhood Chain have evidence** from a final state of Ethereum, at any block down from the one that the rollup's contract holds for final. -/
theorem base_and_robinhood_market_evidence {I N : Raw → Prop} {F : Solana.MarketAccount.Followed} {root n : Nat} (final : F.evm 1 n = some root)
    {a : Anchor} {hs : List Raw} {head x : L2} (hd : descend head hs = some x)
    {account slot val : Nat} {ap sp : List Raw} (hN : ∀ e ∈ head.raw :: hs, N e) (hap : ∀ e ∈ ap, N e) (hsp : ∀ e ∈ sp, N e)
    (opened : storageWord x.state account slot ap sp = some val) :
    (base.anchor root a = some head →
      base.follow root a hs = some x ∧
      Solana.MarketAccount.Evidence I N (withBlock F 8453 x) (.evm 8453 account slot) x.height val ∧
      Solana.MarketAccount.AncestryEvidence I N F (fun c => if c = 8453 then some head.hash else none) (.evm 8453 account slot) x.height val) ∧
    (robinhood.anchor root a = some head →
      robinhood.follow root a hs = some x ∧
      Solana.MarketAccount.Evidence I N (withBlock F 4663 x) (.evm 4663 account slot) x.height val ∧
      Solana.MarketAccount.AncestryEvidence I N F (fun c => if c = 4663 then some head.hash else none) (.evm 4663 account slot) x.height val) :=
  ⟨fun ha => rollup_market_evidence (r := base) final ha hd hN hap hsp opened,
    fun ha => rollup_market_evidence (r := robinhood) final ha hd hN hap hsp opened⟩

/-- **Two receivers settle a rule on a rollup's block at one number** if the first result
fits a word, unless there is a collision or a ledger query returns the reserved zero digest. -/
theorem rollup_markets_agree {I N : Raw → Prop} {F : Solana.MarketAccount.Followed} (sh : ∀ c, ∀ e ∈ F.solana c, Solana.Root.Shape e.2.delta)
    {r : Rollup} {root : Nat} {a a' : Anchor} {hs hs' : List Raw} {x y : L2}
    (h : r.follow root a hs = some x) (h' : r.follow root a' hs' = some y) (same : x.height = y.height) {l l' : Shown}
    (ok : ∀ e ∈ l, Solana.MarketAccount.Evidence I N (withBlock F r.chain x) e.1.1 e.1.2 e.2)
    (ok' : ∀ e ∈ l', Solana.MarketAccount.Evidence I N (withBlock F r.chain y) e.1.1 e.1.2 e.2)
    {rule : Rule} {v v' : Nat} (hv : rule.eval l.view = some v) (hv' : rule.eval l'.view = some v') (fits : v < 2 ^ 256) :
    Clash (followSeen a hs ++ followSeen a' hs') ∨
    (∃ i j, I i ∧ I j ∧ Solana.MarketAccount.Collides i j) ∨
    (∃ c d, N c ∧ N d ∧ c ≠ d ∧ Osaka.keccak c = Osaka.keccak d) ∨
    PanZk.Zkvm.SolanaSquared.Book.Clash F.comp F.asked ∨
    ZeroBlock F.comp F.asked ∨
    v = v' ∧ v < 2 ^ 256 ∧ v' < 2 ^ 256 := by
  rcases rollup_unique h h' same with rfl | c
  · exact .inr (MarketBridge.accounts_agree_word (F := withBlock F r.chain x) sh ok ok' hv hv' fits)
  · exact .inl c

/-! ## Fills

A fill is shown as `Dreggference.Finality.Receipt` has it, with the block of the rollup for the checkpoint. Three things are different on a rollup.
Its header is read by `l2Block`, for Nitro's has 16 fields. The block before may have the same timestamp. And the first transaction of every block is the chain's own, of a type
that is no fill's (`0x7e` on Base, `0x6a` on Nitro), so the two forms of evidence for a fill in the first transaction (`DRGFEV01` and `DRGFEV02`) have no instance here. -/

/-- Where the receipts of a fill are: in one transaction, in two of one block, or in one of the block before and one of this. -/
inductive Place where
  | one (index : Nat)
  | two (filled published : Nat)
  | across (filled published : Nat)
  deriving DecidableEq, Repr

/-- The logs are those of the receipts at a place, by paths out of `S`. -/
inductive Placed (l2 : L2) (S : List Raw) : Place → Events → Prop
  | one {i : Nat} {ps : List Raw} {a b d frontier : Raw} (used : ∀ n ∈ ps, n ∈ S)
      (read : logs l2.receipts i ps 3 = some [a, b, d]) : Placed l2 S (.one i) ⟨a, b, d, l2.stamp, frontier⟩
  | two {i j : Nat} {ps qs : List Raw} {a b d frontier : Raw} (order : i < j) (used : ∀ n ∈ ps, n ∈ S) (used' : ∀ n ∈ qs, n ∈ S)
      (read : logs l2.receipts i ps 2 = some [a, b]) (read' : logs l2.receipts j qs 1 = some [d]) :
      Placed l2 S (.two i j) ⟨a, b, d, l2.stamp, frontier⟩
  | across {i j : Nat} {raw : Raw} {older : L2} {ps qs : List Raw} {a b d frontier : Raw} (header : raw ∈ S) (before : child l2 raw = some older)
      (used : ∀ n ∈ ps, n ∈ S) (used' : ∀ n ∈ qs, n ∈ S)
      (read : logs older.receipts i ps 2 = some [a, b]) (read' : logs l2.receipts j qs 1 = some [d]) :
      Placed l2 S (.across i j) ⟨a, b, d, older.stamp, frontier⟩

/-- The receipts of a fill, by the order of their logs and of their transactions. -/
def events (l2 : L2) (tag : Raw) (tail : List Raw) : Option (Place × Events) :=
  match tail with
  | [i, p, path] => if tag = textBytes "DRGFEV05" then do
      let i ← Osaka.integer (← blob i)
      let ps ← nodes 19 p
      let path ← blob path
      match logs l2.receipts i ps 3 with
      | some [a, b, d] => some (.one i, ⟨a, b, d, l2.stamp, path⟩)
      | _ => none
    else none
  | [i, p, j, q, path] => if tag = textBytes "DRGFEV03" then do
      let i ← Osaka.integer (← blob i)
      let j ← Osaka.integer (← blob j)
      let ps ← nodes 19 p
      let qs ← nodes 19 q
      let path ← blob path
      if i < j then
        match logs l2.receipts i ps 2, logs l2.receipts j qs 1 with
        | some [a, b], some [d] => some (.two i j, ⟨a, b, d, l2.stamp, path⟩)
        | _, _ => none
      else none
    else none
  | [prev, i, p, j, q, path] => if tag = textBytes "DRGFEV04" then do
      let raw ← blob prev
      let older ← child l2 raw
      let i ← Osaka.integer (← blob i)
      let j ← Osaka.integer (← blob j)
      let ps ← nodes 19 p
      let qs ← nodes 19 q
      let path ← blob path
      match logs older.receipts i ps 2, logs l2.receipts j qs 1 with
      | some [a, b], some [d] => some (.across i j, ⟨a, b, d, older.stamp, path⟩)
      | _, _ => none
    else none
  | _ => none

/-- The headers and nodes in the last fields of the evidence. -/
def tailSeen (tail : List Raw) : List Raw := tail.flatMap fun x => (blob x).toList ++ (nodes 19 x).getD []

private theorem tail_nodes {tail ps : List Raw} {p : Raw} (m : p ∈ tail) (h : nodes 19 p = some ps) : ∀ n ∈ ps, n ∈ tailSeen tail :=
  fun n hn => List.mem_flatMap.2 ⟨p, m, by simp [h, hn]⟩

private theorem tail_blob {tail : List Raw} {p raw : Raw} (m : p ∈ tail) (h : blob p = some raw) : raw ∈ tailSeen tail :=
  List.mem_flatMap.2 ⟨p, m, by simp [h]⟩

theorem events_placed {l2 : L2} {tag : Raw} {tail : List Raw} {pl : Place} {e : Events} (ok : events l2 tag tail = some (pl, e)) :
    Placed l2 (tailSeen tail) pl e := by
  unfold events at ok
  split at ok
  · next i p path =>
    split at ok
    · obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨n, _, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨ps, hp, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨f, _, ok⟩ := Option.bind_eq_some_iff.mp ok
      split at ok
      · next read =>
        cases ok
        exact .one (tail_nodes (by simp) hp) read
      · cases ok
    · cases ok
  · next i p j q path =>
    split at ok
    · obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨n, _, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨m, _, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨ps, hp, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨qs, hq, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨f, _, ok⟩ := Option.bind_eq_some_iff.mp ok
      split at ok
      · next lt =>
        split at ok
        · next read read' =>
          cases ok
          exact .two lt (tail_nodes (by simp) hp) (tail_nodes (by simp) hq) read read'
        · cases ok
      · cases ok
    · cases ok
  · next prev i p j q path =>
    split at ok
    · obtain ⟨raw, hr, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨older, ho, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨n, _, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨m, _, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨ps, hp, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨qs, hq, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨f, _, ok⟩ := Option.bind_eq_some_iff.mp ok
      split at ok
      · next read read' =>
        cases ok
        exact .across (tail_blob (by simp) hr) ho (tail_nodes (by simp) hp) (tail_nodes (by simp) hq) read read'
      · cases ok
    · cases ok
  · cases ok

theorem logs_unique {root i count : Nat} {p q xs ys : List Raw} (h : logs root i p count = some xs) (h' : logs root i q count = some ys)
    (bind : Binds p q) : xs = ys := by
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v', hv', h'⟩ := Option.bind_eq_some_iff.mp h'
  obtain rfl := lookup_unique hv hv' bind
  cases v with
  | none => cases h
  | some => exact Option.some.inj (h.symm.trans h')

/-- **The receipts at one place of one block have one set of logs**, or two nodes or headers collide. -/
theorem placed_unique {l2 : L2} {S T : List Raw} {pl : Place} {e e' : Events} (h : Placed l2 S pl e) (h' : Placed l2 T pl e') :
    (e.insertLog = e'.insertLog ∧ e.fillLog = e'.fillLog ∧ e.publishLog = e'.publishLog ∧ e.stamp = e'.stamp) ∨ Clash (S ++ T) := by
  rcases (apart_or_clash (S ++ T)).symm with c | apart
  · exact .inr c
  refine .inl ?_
  have two {ps qs : List Raw} (hp : ∀ n ∈ ps, n ∈ S) (hq : ∀ n ∈ qs, n ∈ T) : Binds ps qs :=
    binds apart (fun n m => List.mem_append_left _ (hp n m)) (fun n m => List.mem_append_right _ (hq n m))
  cases h with
  | one used read =>
    cases h' with
    | one used' read' =>
      have e := logs_unique read read' (two used used')
      simp only [List.cons.injEq, and_true] at e
      exact ⟨e.1, e.2.1, e.2.2, rfl⟩
  | two _ used used₂ read read₂ =>
    cases h' with
    | two _ used' used₂' read' read₂' =>
      have e := logs_unique read read' (two used used')
      have g := logs_unique read₂ read₂' (two used₂ used₂')
      simp only [List.cons.injEq, and_true] at e g
      exact ⟨e.1, e.2, g, rfl⟩
  | across header before used used₂ read read₂ =>
    cases h' with
    | across header' before' used' used₂' read' read₂' =>
      have raws := apart _ _ (List.mem_append_left _ header) (List.mem_append_right _ header')
        ((child_spec before).2.1.trans (child_spec before').2.1.symm)
      subst raws
      obtain rfl := Option.some.inj (before.symm.trans before')
      have e := logs_unique read read' (two used used')
      have g := logs_unique read₂ read₂' (two used₂ used₂')
      simp only [List.cons.injEq, and_true] at e g
      exact ⟨e.1, e.2, g, rfl⟩

/-- The 32 bytes that `publish` hashes at each level, on the way from a note to the root of its tree. -/
def quads : Nat → Nat → Raw → Raw → Raw → List Raw
  | 0, _, _, _, _ => []
  | n + 1, i, current, zero, path =>
    let left := path.take (i % 4 * 32)
    let children := left ++ current ++ (List.replicate (3 - i % 4) zero).flatten
    (textBytes "DRGQN5K" ++ children) :: quads n (i / 4) (quad children) (quad (List.replicate 4 zero).flatten) (path.drop (i % 4 * 32))

/-- **One note at one place in one tree has one way up**, or two of its nodes collide. -/
theorem publish_unique {n i : Nat} {c c' zero path path' root : Raw} (len : c.length = c'.length)
    (h : publish n i c zero path = some root) (h' : publish n i c' zero path' = some root) :
    (c = c' ∧ path = path') ∨ Clash (quads n i c zero path ++ quads n i c' zero path') := by
  rcases (apart_or_clash (quads n i c zero path ++ quads n i c' zero path')).symm with bad | apart
  · exact .inr bad
  refine .inl ?_
  have inp : ∀ x ∈ quads n i c zero path, x ∈ quads n i c zero path ++ quads n i c' zero path' := fun _ => List.mem_append_left _
  have inq : ∀ x ∈ quads n i c' zero path', x ∈ quads n i c zero path ++ quads n i c' zero path' := fun _ => List.mem_append_right _
  generalize quads n i c zero path ++ quads n i c' zero path' = S at apart inp inq
  induction n generalizing i c c' zero path path' with
  | zero =>
    simp only [publish] at h h'
    split at h <;> split at h' <;> simp_all
  | succ n ih =>
    simp only [publish, List.splitAt_eq] at h h'
    obtain ⟨_, g, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, g', h'⟩ := Option.bind_eq_some_iff.mp h'
    have l : (path.take (i % 4 * 32)).length = i % 4 * 32 := by simpa [guard] using g
    have l' : (path'.take (i % 4 * 32)).length = i % 4 * 32 := by simpa [guard] using g'
    obtain ⟨e, rest⟩ := ih (by simp [quad, hash_length]) h h' (fun x m => inp x (List.mem_cons_of_mem _ m)) (fun x m => inq x (List.mem_cons_of_mem _ m))
    have pre := apart _ _ (inp _ List.mem_cons_self) (inq _ List.mem_cons_self) (hash_eq e)
    have pre := List.append_cancel_left pre
    have pre := (List.append_inj pre (by simp only [List.length_append, l, l', len])).1
    obtain ⟨left, cur⟩ := List.append_inj pre (l.trans l'.symm)
    refine ⟨cur, ?_⟩
    rw [← List.take_append_drop (i % 4 * 32) path, ← List.take_append_drop (i % 4 * 32) path', left, rest]

/-- The vault of the order in the block's state, with the code that the receiver has for it and the pool that the order names. -/
def Opened (l2 : L2) (chain : Nat) (vault code raw : Raw) (c : Context) : Prop :=
  Receipt.unpack raw = some c.bundle ∧ c.bundle.header = l2.raw ∧ c.block = l2.block ∧ c.vault = vault ∧
  part c.bundle.order 96 28 = be 8 chain ++ vault ∧ Funded.order c.bundle.order = some c.terms ∧ num c.terms 144 32 = 0 ∧
  ∃ leaf scope, lookup l2.state (Trie.hash vault) c.bundle.account = some (some leaf) ∧ Receipt.vaultAccount code leaf = some c.storage ∧
    lookup c.storage (Trie.hash (word 2)) c.bundle.scope = some (some scope) ∧ Receipt.storageWord scope = some (num c.terms 32 32)

def openVault (l2 : L2) (chain : Nat) (vault code raw : Raw) : Option Context :=
  (Receipt.unpack raw).bind fun b =>
  (Funded.order b.order).bind fun t =>
  if b.header = l2.raw ∧ part b.order 96 28 = be 8 chain ++ vault ∧ num t 144 32 = 0 then
    (lookup l2.state (Trie.hash vault) b.account).bind fun leaf => leaf.bind fun leaf =>
    (Receipt.vaultAccount code leaf).bind fun storage =>
    (lookup storage (Trie.hash (word 2)) b.scope).bind fun scope => scope.bind fun scope =>
    if Receipt.storageWord scope = some (num t 32 32) then some ⟨b, l2.block, vault, t, storage⟩ else none
  else none

theorem openVault_spec {l2 : L2} {chain : Nat} {vault code raw : Raw} {c : Context} (ok : openVault l2 chain vault code raw = some c) :
    Opened l2 chain vault code raw c := by
  obtain ⟨b, hb, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t, ht, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · next live =>
    obtain ⟨leaf?, hl, a⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨leaf, rfl, b₁⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨storage, hs, b₂⟩ := Option.bind_eq_some_iff.mp b₁
    obtain ⟨scope?, hp, b₃⟩ := Option.bind_eq_some_iff.mp b₂
    obtain ⟨scope, rfl, b₄⟩ := Option.bind_eq_some_iff.mp b₃
    split at b₄
    · next hw =>
      obtain rfl := Option.some.inj b₄
      exact ⟨hb, live.1, rfl, rfl, live.2.1, ht, live.2.2, leaf, scope, hl, hs, hp, hw⟩
    · cases b₄
  · cases ok

/-- A fill and where its receipts are. -/
structure Fill where
  place : Place
  events : Events
  record : VerifiedFill

/-- The fill that `raw` shows in the block `l2` of the chain `chain`, by the vault `vault` whose code has the hash `code`. -/
def verifyFill (l2 : L2) (chain : Nat) (vault code raw : Raw) : Option Fill :=
  (openVault l2 chain vault code raw).bind fun c =>
  (events l2 c.bundle.tag c.bundle.tail).bind fun r =>
  (Receipt.delivery c r.2).bind fun v => some ⟨r.1, r.2, v.val⟩

/-- What is hashed of a fill's evidence: the nodes and headers of its receipts, and the way from its note to the root. -/
def fillSeen (vault raw : Raw) (f : Fill) : List Raw :=
  (match Receipt.unpack raw with
    | some b => tailSeen b.tail
    | none => []) ++
  match event vault f.events.insertLog insertName 3 with
    | some ([_, _, cm], _) => quads 16 f.record.index cm (word 0) f.record.frontier
    | _ => []

/-- What an accepted fill is: an order of this chain and vault, whose code and pool are opened in the block's state; receipts of this block, or of it and the one before;
and what `Receipt.Delivered` reads in them. -/
theorem verifyFill_spec {l2 : L2} {chain : Nat} {vault code raw : Raw} {f : Fill} (ok : verifyFill l2 chain vault code raw = some f) :
    ∃ c, Opened l2 chain vault code raw c ∧ Placed l2 (tailSeen c.bundle.tail) f.place f.events ∧ Delivered c f.events f.record := by
  obtain ⟨c, hc, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨pl, e⟩, he, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl := Option.some.inj ok
  exact ⟨c, openVault_spec hc, events_placed he, v.property⟩

/-- **The order's terms hold in an accepted fill**: it is of this block of this chain, not after its expiry, and of no less than the least amount. -/
theorem verifyFill_terms {l2 : L2} {chain : Nat} {vault code raw : Raw} {f : Fill} (ok : verifyFill l2 chain vault code raw = some f) :
    f.record.checkpoint = l2.hash ∧ part (f.record.legacy.take 596) 96 28 = be 8 chain ++ vault ∧
    Funded.legacy f.record.legacy = some f.record.observation ∧
    f.record.observation.stamp ≤ num f.record.observation.terms 288 8 ∧ num f.record.observation.terms 176 16 ≤ f.record.observation.delivered ∧
    f.record.count = f.record.index + 1 := by
  obtain ⟨c, o, _, d⟩ := verifyFill_spec ok
  obtain ⟨_, hh, _, _, lane, _⟩ := o
  obtain ⟨cp, ord, leg, _, _, cnt, _⟩ := d
  exact ⟨cp.trans (by rw [hh]; rfl), by rw [ord]; exact lane, leg, (Receipt.terms_sound leg).2.1, (Receipt.terms_sound leg).2.2, cnt⟩

private theorem tail_seen {vault raw : Raw} {f : Fill} {b : Bundle} (h : Receipt.unpack raw = some b) : ∀ x ∈ tailSeen b.tail, x ∈ fillSeen vault raw f := by
  intro x m
  unfold fillSeen
  rw [h]
  exact List.mem_append_left _ m

private theorem quads_seen {vault raw t i cm data : Raw} {f : Fill} (h : event vault f.events.insertLog insertName 3 = some ([t, i, cm], data)) :
    ∀ x ∈ quads 16 f.record.index cm (word 0) f.record.frontier, x ∈ fillSeen vault raw f := by
  intro x m
  unfold fillSeen
  rw [h]
  exact List.mem_append_right _ m

/-- **A place in a block has one fill of an order**, all of its record, or two of the byte strings hashed collide. -/
theorem fill_unique {l2 : L2} {chain : Nat} {vault code raw raw' : Raw} {f g : Fill} (hf : verifyFill l2 chain vault code raw = some f)
    (hg : verifyFill l2 chain vault code raw' = some g) (order : f.record.legacy.take 596 = g.record.legacy.take 596) (place : f.place = g.place) :
    f.record = g.record ∨ Clash (fillSeen vault raw f ++ fillSeen vault raw' g) := by
  obtain ⟨c, o, p, d⟩ := verifyFill_spec hf
  obtain ⟨c', o', p', d'⟩ := verifyFill_spec hg
  obtain ⟨hu, hh, hb, hv, _⟩ := o
  obtain ⟨hu', hh', hb', hv', _⟩ := o'
  rw [place] at p
  rcases (placed_unique p p').symm with bad | ⟨ei, ef, ep, es⟩
  · exact .inr (bad.mono fun x m => (List.mem_append.1 m).elim (fun m => List.mem_append_left _ (tail_seen hu x m))
      (fun m => List.mem_append_right _ (tail_seen hu' x m)))
  obtain ⟨cp, ord, leg, _, _, cnt, _, ti, idx, cm, tf, payload, tp, count, root, hi, hidx, _, hl, hleg, hp, _, hroot, pub⟩ := d
  obtain ⟨cp', ord', leg', _, _, cnt', _, ti', idx', cm', tf', payload', tp', count', root', hi', hidx', _, hl', hleg', hp', _, hroot', pub'⟩ := d'
  have shown : event vault f.events.insertLog insertName 3 = some ([ti, idx, cm], []) := by rw [← hv]; exact hi
  have shown' : event vault g.events.insertLog insertName 3 = some ([ti', idx', cm'], []) := by rw [← hv']; exact hi'
  rw [hv, ei] at hi
  rw [hv', hi] at hi'
  rw [hv, ef] at hl
  rw [hv', hl] at hl'
  rw [hv, ep] at hp
  rw [hv', hp] at hp'
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hi' hl' hp'
  obtain ⟨_, rfl, rfl⟩ := hi'
  obtain ⟨rfl, rfl⟩ := hl'
  obtain ⟨⟨_, _, rfl⟩, _⟩ := hp'
  have legacies : f.record.legacy = g.record.legacy := by rw [hleg, hleg', ← ord, ← ord', order]
  have index : f.record.index = g.record.index := hidx.symm.trans hidx'
  rw [legacies] at leg
  have obs := Option.some.inj (leg.symm.trans leg')
  rw [index] at pub
  rcases publish_unique rfl pub pub' with ⟨_, front⟩ | bad
  · refine .inl ?_
    have counts : f.record.count = g.record.count := by rw [cnt, cnt', index]
    have roots : f.record.root = g.record.root := hroot.symm.trans hroot'
    have points : f.record.checkpoint = g.record.checkpoint := by rw [cp, cp', hh, hh']
    obtain ⟨_, _, ⟨_, _, _, _, _, _, _⟩⟩ := f
    obtain ⟨_, _, ⟨_, _, _, _, _, _, _⟩⟩ := g
    simp only at legacies obs roots index counts front points
    subst legacies obs roots index counts front points
    rfl
  · rw [← index] at bad
    refine .inr (bad.mono fun x m => (List.mem_append.1 m).elim (fun m => List.mem_append_left _ (quads_seen shown x m))
      (fun m => List.mem_append_right _ (quads_seen shown' x (index ▸ m))))

/-- **A fill on Base or on Robinhood Chain has one record, from the finality of Ethereum's beacon chain alone.**
Two receivers of Ethereum's light client, each with proofs of its own, follow the rollup from a final state of Ethereum's to its block at one height and read there the fill of
one order at one place. Then they have one record of it, whose terms hold; or two of the byte strings that they hashed collide. No registrar and no observer says which fill was made.

What stays with the receiver is the choice of the contracts (`Rollup`, `vault`, `code`), and what stays with the vault's code is that it fills an order once: evidence of one order at
two places would be two successful receipts of that code. -/
theorem authenticate_8453_and_4663_crosschain_fill {agg : EthereumChain.Aggregate} {net : EthereumChain.Network} {b : EthereumChain.Beacon}
    (hon : EthereumChain.Honest agg net b) {f : Ssz.Header} {trustedRoot : Ssz.Word}
    (trusted : b.final f) (anchor : f.root Ssz.sha = trustedRoot)
    {bs₁ bs₂ : EthereumChain.Bootstrap} {ps₁ ps₂ : List (EthereumChain.Update × Ssz.Committee)} {store₁ store₂ : EthereumChain.State}
    (r₁ : EthereumChain.Receipt agg net trustedRoot bs₁ ps₁ store₁) (r₂ : EthereumChain.Receipt agg net trustedRoot bs₂ ps₂ store₂)
    (sameSlot : store₁.slot = store₂.slot)
    {r : Rollup} (_which : r = base ∨ r = robinhood) {a₁ a₂ : Anchor} {hs₁ hs₂ : List Raw} {x y : L2}
    (h₁ : r.follow (execRootNat store₁.stateRoot) a₁ hs₁ = some x) (h₂ : r.follow (execRootNat store₂.stateRoot) a₂ hs₂ = some y)
    (same : x.height = y.height)
    {vault code raw₁ raw₂ : Raw} {f₁ f₂ : Fill}
    (hf : verifyFill x r.chain vault code raw₁ = some f₁) (hg : verifyFill y r.chain vault code raw₂ = some f₂)
    (order : f₁.record.legacy.take 596 = f₂.record.legacy.take 596) (place : f₁.place = f₂.place) :
    Ssz.Clash (EthereumChain.receiptSeen hon f bs₁ ps₁ ++ EthereumChain.receiptSeen hon f bs₂ ps₂ ++
      (EthereumChain.finalHeader bs₁ ps₁).blocks ++ (EthereumChain.finalHeader bs₂ ps₂).blocks) ∨
    Clash (followSeen a₁ hs₁ ++ followSeen a₂ hs₂) ∨
    Clash (fillSeen vault raw₁ f₁ ++ fillSeen vault raw₂ f₂) ∨
    (f₁.record = f₂.record ∧ f₁.record.checkpoint = x.hash ∧ part (f₁.record.legacy.take 596) 96 28 = be 8 r.chain ++ vault ∧
      f₁.record.observation.stamp ≤ num f₁.record.observation.terms 288 8 ∧
      num f₁.record.observation.terms 176 16 ≤ f₁.record.observation.delivered) := by
  rcases rollup_beacon_unique hon trusted anchor r₁ r₂ sameSlot h₁ h₂ same with c | c | rfl
  · exact .inl c
  · exact .inr (.inl c)
  · rcases fill_unique hf hg order place with e | c
    · obtain ⟨cp, lane, _, st, am, _⟩ := verifyFill_terms hf
      exact .inr (.inr (.inr ⟨e, cp, lane, st, am⟩))
    · exact .inr (.inr (.inl c))

/-! ## A witness -/

namespace Example

private def str (x : Raw) : Raw := if x.length = 1 ∧ x.headD 0 < 128 then x else if x.length < 56 then UInt8.ofNat (128 + x.length) :: x else [0xb8, UInt8.ofNat x.length] ++ x
private def list (xs : List Raw) : Raw :=
  let b := xs.flatten
  if b.length < 56 then UInt8.ofNat (192 + b.length) :: b else [0xf8, UInt8.ofNat b.length] ++ b

-- The digests of the account's address, of the slot, of the header, of the state after the assertion, of the assertion and of the contract's storage.
private def addressDigest : Nat := 23120255167975492656151319008151745165526743070080971353953467008938177178977
private def slotDigest : Nat := 11591756326471999264895421442065030704299572019615264954066775150057963321363
private def headerDigest : Nat := 74167720613618598353153204312687485267082183519684791354445137185195418198511
private def stateDigest : Nat := 62098527549065248691622385476456932613493281563909598120792302046429611692997
private def assertionDigest : Nat := 111046192343370669152301790869501399191885969002740819816853779978633303950938
private def storageDigest : Nat := 64106530717499552734545403507335419773086230040671322111855775856509265472070
private def rootDigest : Nat := 2334537177616999323179977563845008863140817606240031628464301385604253960578

private def header : Raw := list [str (word 5), [0x80], [0x80], str (word 6), [0x80], str (word 7), [0x80], [0x80], [9], [0x80], [0x80], [3]]
/-- Tries of one key: a leaf with all of it. -/
private def storage : Raw := list [str (0x20 :: word slotDigest), str (str (word assertionDigest))]
private def account : Raw := list [[1], [0x80], str (word storageDigest), str (word 9)]
private def state : Raw := list [str (0x20 :: word addressDigest), str account]
private def pins : OrbitPins := ⟨77, [], 116⟩
private def proof : ArbitrumOrbitConfirmProof := ⟨[state], [], [storage], word 1, word headerDigest, word 2, 4, 0, word 3, word 8, header⟩

private theorem k_address : Osaka.keccak (be 20 77) = addressDigest := by decide +kernel
private theorem k_slot : Osaka.keccak (be 32 116) = slotDigest := by decide +kernel
private theorem k_header : Osaka.keccak header = headerDigest := by decide +kernel
private theorem k_state : Osaka.keccak proof.statePreimage = stateDigest := by decide +kernel
private theorem k_assertion : Osaka.keccak (word 1 ++ (word stateDigest ++ word 8)) = assertionDigest := by decide +kernel
private theorem k_storage : Osaka.keccak storage = storageDigest := by decide +kernel
private theorem k_root : Osaka.keccak state = rootDigest := by decide +kernel

private theorem one_leaf {root digest : Nat} {key node : Raw} {value : Option Raw} (hk : Osaka.keccak key = digest) (hn : Osaka.keccak node = root)
    (read : Trie.inspect node (Trie.nibbles (word digest)) = some (.stop value)) : lookup root (Trie.hash key) [node] = some value := by
  unfold lookup Trie.hash
  rw [hk, ite_eq_left ⟨Nat.le_of_eq (word_length _), by simp⟩, word_length]
  change Trie.walk (64 + 1) (.root root) (Trie.nibbles (word digest)) [node] = some value
  rw [Trie.walk, Trie.load, ite_eq_left hn, Option.bind_eq_bind, Option.bind_some]
  dsimp only
  rw [read]
  rfl

private theorem opens_account : lookup rootDigest (Trie.hash (be 20 77)) [state] = some (some account) :=
  one_leaf k_address k_root (by decide +kernel)

private theorem opens_slot : lookup storageDigest (Trie.hash (be 32 116)) [storage] = some (some (str (word assertionDigest))) :=
  one_leaf k_slot k_storage (by decide +kernel)

private theorem not_empty : storageDigest ≠ Trie.emptyRoot := by
  have e : Trie.emptyRoot = Solana.MarketAccount.emptyTrieRoot := MarketBridge.trie_emptyRoot_eq
  rw [e, Solana.MarketAccount.emptyTrieRoot_known]
  decide

private theorem opens_assertion : storageWord rootDigest 77 116 [state] [storage] = some assertionDigest := by
  have s : Dreggference.Evm.MarketEvidence.storageOf account = some storageDigest := by decide +kernel
  have w : Dreggference.Evm.MarketEvidence.wordOf (str (word assertionDigest)) = some assertionDigest := by decide +kernel
  unfold storageWord
  simp only [opens_account, Option.bind_some, s, not_empty, ↓reduceIte, opens_slot, w]

private theorem reads_header : (readL2 header).map (fun b => (b.height, b.state, b.receipts, b.stamp)) = some (9, 6, 7, 3) := by decide +kernel

/-- A rollup's contract with one confirmed assertion, and the block that it is of: number 9, with state root 6 and receipts root 7. -/
theorem orbit_opens : (proof.verify pins rootDigest).map (fun b => (b.height, b.state, b.receipts, b.stamp)) = some (9, 6, 7, 3) := by
  have a : Osaka.keccak proof.assertionPreimage = assertionDigest := by
    have e : proof.assertionPreimage = word 1 ++ (word (Osaka.keccak proof.statePreimage) ++ word 8) := rfl
    rw [e, k_state, k_assertion]
  have o : openHeader header (word headerDigest) = readL2 header := by
    unfold openHeader Trie.hash
    rw [k_header, ite_eq_left ⟨word_length _, rfl⟩]
  have v : proof.verify pins rootDigest = readL2 header := by
    unfold ArbitrumOrbitConfirmProof.verify
    have w : wordsHold rootDigest pins.rollup proof.account pins.logic proof.logic = true := rfl
    have r : storageWord rootDigest pins.rollup pins.confirmedSlot proof.account proof.confirmed = some assertionDigest := opens_assertion
    rw [ite_eq_left w, r, Option.bind_some, a, ite_eq_left ⟨rfl, word_length _, word_length _, word_length _, word_length _, by decide, by decide⟩]
    exact o
  rw [v, reads_header]

end Example

#assert_std_axioms Clash.mono apart_or_clash keccak_lt word_inj hash_eq L2.ext_raw L2.decodes openHeader_spec
  OpStackAnchorProof.verify_spec OpStackAnchorProof.unique ArbitrumOrbitConfirmProof.verify_spec ArbitrumOrbitConfirmProof.unique
  anchor_unique child_spec descend_height descend_unique descend_ancestry rollup_unique opStack_l2_stateRoot_unique orbit_l2_stateRoot_unique
  rollup_beacon_unique rollup_market_evidence base_and_robinhood_market_evidence rollup_markets_agree
  events_placed logs_unique placed_unique publish_unique openVault_spec verifyFill_spec verifyFill_terms fill_unique
  authenticate_8453_and_4663_crosschain_fill Example.orbit_opens word_length hash_length readL2_raw

#assert_std_axioms foldl_bound low_digits tail_nodes tail_blob tail_seen quads_seen Example.k_address Example.k_slot
  Example.k_header Example.k_state Example.k_assertion Example.k_storage Example.k_root Example.one_leaf Example.opens_account
  Example.opens_slot Example.not_empty Example.opens_assertion Example.reads_header

end Dreggference.Finality.RollupL2Bridge
