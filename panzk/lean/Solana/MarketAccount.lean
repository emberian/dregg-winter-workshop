-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Solana.Root
import PanZk.Zkvm.MarketRule
import PanZk.Zkvm.MarketEvidence
import Dsig.Emit.MlDsa.Spec

/-!
# Multi-chain state evidence (`.solana`, `.evm`, `.ledger`), for a market's number

What `solana_squared::market_evidence` takes as zero-signer evidence across all three `MarketRule.Feed` arms:

* **`Feed.solana`** at slot `t`: the image of the account in the change table of the last block up to `t` that wrote it, and that no
  later block through `t` rewrote the key. The receiver checks only post tables (`LastWritten`).
  A pre-only removal invalidates `Left` but can leave that evidence intact, as
  `tooth_closed_account_still_has_evidence` shows on shaped deltas.
* **`Feed.evm`** at block `t`: a finalized execution state root for `(chain, t)` (directly or via an authenticated RLP header ancestry
  `EvmAncestry` from a finalized head), an RLP Merkle-Patricia path (`mptLookup`) in the state trie opening `account` to its
  `storageRoot` (or authenticated absence `0`), and an RLP Merkle-Patricia path in the account's storage trie opening `slot` to its
  32-byte word (or authenticated absence `0`). A trie without keys has the root of the node `[0x80]`, which shows every key absent
  (`mptLookup_empty`, `evmStorage_empty_state`, `evmStorage_no_storage`). A chain of headers has one for each number (`evmAncestry_tight`).
* **`Feed.ledger`** at slot `t`: a settled ledger state root for `(inst, t)` and a Merkle commitment opening (`Reading`) down `way` from
  `block` of the account record at `key`.

* `lastWritten_unique`, `evmWord_unique`, `reading_unique`: at one slot or block of one chain each feed opens one way, or an explicit
  BLAKE3, Keccak-256, or Sponge64 (`Comp`) collision is at hand.
* `evidence_unique` & `accounts_agree`: two receivers following the same finalized multi-chain history never come to two numbers on
  any rule over `.solana`, `.evm`, and `.ledger` feeds, or an explicit hash collision is exhibited.
-/

namespace Solana.MarketAccount

open Solana.Root (Root Block Shape rootOf)
open PanZk.Solana.Blake3 (compChain rootOutputInputs)
open PanZk.Zkvm.SolanaSquared.MarketRule (Feed Shown Rule shown_agree)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked Dg Broken)
open PanZk.Zkvm.SolanaSquared.Book.MarketEvidence (Down Reading Roots reading_unique)

set_option autoImplicit false

abbrev Bytes := List UInt8

/-- Slots and what their banks changed, in order. A slot without a block is not there. -/
abbrev History := List (Nat × Block)

/-- The block leaves the account at `a` with the record `r`. -/
def Wrote (b : Block) (a : Bytes) (r : Root) : Prop := r ∈ b.delta.post ∧ r.key = a

/-- A delta can remove a record without putting a replacement in its post table. -/
def Touched (b : Block) (a : Bytes) : Prop :=
  a ∈ b.delta.pre.map Root.key ∨ a ∈ b.delta.post.map Root.key

theorem Wrote.touched {b : Block} {a : Bytes} {r : Root} (w : Wrote b a r) : Touched b a :=
  .inr (List.mem_map.2 ⟨r, w.1, w.2⟩)

/-- The last delta touching the address through slot `t` must have written this record. -/
def Left (h : History) (t : Nat) (a : Bytes) (r : Root) : Prop :=
  ∃ (i s : Nat) (b : Block), h[i]? = some (s, b) ∧ s ≤ t ∧ Wrote b a r ∧
    ∀ (j s' : Nat) (b' : Block), i < j → h[j]? = some (s', b') → s' ≤ t → ¬ Touched b' a

/-- The receiver opens the changed live addresses in each later post table.
A pre-only removal does not appear among those addresses. -/
def LastWritten (h : History) (t : Nat) (a : Bytes) (r : Root) : Prop :=
  ∃ (i s : Nat) (b : Block), h[i]? = some (s, b) ∧ s ≤ t ∧ Wrote b a r ∧
    ∀ (j s' : Nat) (b' : Block), i < j → h[j]? = some (s', b') → s' ≤ t →
      a ∉ b'.delta.post.map Root.key

theorem Left.lastWritten {h : History} {t : Nat} {a : Bytes} {r : Root}
    (l : Left h t a r) : LastWritten h t a r := by
  obtain ⟨i, s, b, hi, hs, w, silent⟩ := l
  exact ⟨i, s, b, hi, hs, w, fun j s' b' lt hj ht key => silent j s' b' lt hj ht (.inr key)⟩

/-- Evidence for the last write establishes the live record when subsequent
pre-table occurrences of the key through the sample also have a post entry. -/
theorem LastWritten.left_of_no_close {h : History} {t : Nat} {a : Bytes} {r : Root}
    (l : LastWritten h t a r)
    (persist : ∀ (i s : Nat) (b : Block) (j u : Nat) (c : Block), h[i]? = some (s, b) → s ≤ t → Wrote b a r →
      i < j → h[j]? = some (u, c) → u ≤ t →
      a ∈ c.delta.pre.map Root.key → a ∈ c.delta.post.map Root.key) : Left h t a r := by
  obtain ⟨i, s, b, hi, hs, w, silent⟩ := l
  refine ⟨i, s, b, hi, hs, w, ?_⟩
  intro j u c lt hj hu hit
  exact silent j u c lt hj hu (hit.elim (persist i s b j u c hi hs w lt hj hu) id)

/-- One record has one key in a table. -/
theorem wrote_unique {b : Block} (sh : Shape b.delta) {a : Bytes} {r r' : Root} (h : Wrote b a r) (h' : Wrote b a r') : r = r' := by
  have key : ∀ {l : List Root}, l.Pairwise (fun x y => x.key < y.key) → r ∈ l → r' ∈ l → r = r' := by
    intro l
    induction l with
    | nil => intro _ m _; cases m
    | cons x l ih =>
      intro p m m'
      obtain ⟨lt, p⟩ := List.pairwise_cons.1 p
      have same : r.key = r'.key := h.2.trans h'.2.symm
      rcases List.mem_cons.1 m with e | n <;> rcases List.mem_cons.1 m' with e' | n'
      · exact e.trans e'.symm
      · have q := lt r' n'
        rw [← e, same] at q
        exact absurd q (List.lt_irrefl _)
      · have q := lt r n
        rw [← e', same] at q
        exact absurd q (List.lt_irrefl _)
      · exact ih p n n'
  exact key sh.2.1 h.1 h'.1

/-- A single latest post record determines what the receiver reads. -/
theorem lastWritten_record_unique {h : History} (sh : ∀ e ∈ h, Shape e.2.delta) {t : Nat} {a : Bytes} {r r' : Root} (l : LastWritten h t a r) (l' : LastWritten h t a r') : r = r' := by
  obtain ⟨i, s, b, hi, hs, w, no⟩ := l
  obtain ⟨i', s', b', hi', hs', w', no'⟩ := l'
  rcases Nat.lt_trichotomy i i' with lt | rfl | lt
  · exact False.elim (no i' s' b' lt hi' hs' (List.mem_map.2 ⟨r', w'.1, w'.2⟩))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hi.symm.trans hi'))
    exact wrote_unique (sh _ (List.mem_of_getElem? hi)) w w'
  · exact False.elim (no' i s b lt hi hs (List.mem_map.2 ⟨r, w.1, w.2⟩))

/-- **One slot left the account one way.** -/
theorem left_record_unique {h : History} (sh : ∀ e ∈ h, Shape e.2.delta) {t : Nat} {a : Bytes} {r r' : Root} (l : Left h t a r) (l' : Left h t a r') : r = r' :=
  lastWritten_record_unique sh l.lastWritten l'.lastWritten

/-- What was hashed for an image was hashed twice to one end with another. -/
def Collides (img img' : Bytes) : Prop := Dsig.CollisionIn compChain (rootOutputInputs img ++ rootOutputInputs img')

/-- The images shown are among `I`, and no two of them collide. -/
def Apart (I : Bytes → Prop) : Prop := ∀ x y, I x → I y → ¬ Collides x y

theorem apart_empty : Apart (fun _ => False) := fun _ _ h => h.elim

/-- Only compare outputs for distinct compression inputs. Shared subtrees and
repeated images legitimately repeat inputs. This finite check is optional,
independent of the post-table read performed by the market receiver. -/
def checkApart (images : List Bytes) : Bool :=
  decide (((images.flatMap rootOutputInputs).eraseDups.map compChain).Nodup)

theorem apart_of_check {images : List Bytes} (ok : checkApart images = true) :
    Apart (fun img => img ∈ images) := by
  let qs := (images.flatMap rootOutputInputs).eraseDups
  have nd : (qs.map compChain).Nodup := of_decide_eq_true ok
  intro a b ha hb col
  have mem : ∀ q ∈ rootOutputInputs a ++ rootOutputInputs b, q ∈ qs := by
    intro q hq
    unfold qs
    rw [List.mem_eraseDups]
    rcases List.mem_append.1 hq with h | h
    · exact List.mem_flatMap.2 ⟨a, ha, h⟩
    · exact List.mem_flatMap.2 ⟨b, hb, h⟩
  obtain ⟨x, hx, y, hy, ne, eq⟩ := col
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem x hx)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem y hy)
  have ij : i = j := nd.eq_of_getElem_eq (by simpa using hi) (by simpa using hj)
    (by rw [List.getElem_map, List.getElem_map]; exact eq)
  subst j
  exact ne rfl

/-- **And with one image**, or the hashes made of two of them collide. -/
theorem lastWritten_unique {h : History} (sh : ∀ e ∈ h, Shape e.2.delta) {t : Nat} {a img img' : Bytes} (hl : img.length < 2 ^ 64) (hl' : img'.length < 2 ^ 64)
    (l : LastWritten h t a (rootOf img)) (l' : LastWritten h t a (rootOf img')) : img = img' ∨ Collides img img' :=
  PanZk.Solana.Blake3.rootOutput_binds hl hl' (congrArg Root.out (lastWritten_record_unique sh l l'))

/-- **Appending later slots preserves the receiver’s reading at `t`.** -/
theorem lastWritten_extends {h more : History} {t : Nat} (later : ∀ e ∈ more, t < e.1) {a : Bytes} {r : Root} (l : LastWritten h t a r) : LastWritten (h ++ more) t a r := by
  obtain ⟨i, s, b, hi, hs, w, no⟩ := l
  have lt : i < h.length := (List.getElem?_eq_some_iff.1 hi).1
  refine ⟨i, s, b, by rw [List.getElem?_append_left lt]; exact hi, hs, w, fun j s' b' hj e hs' => ?_⟩
  by_cases in_ : j < h.length
  · rw [List.getElem?_append_left in_] at e; exact no j s' b' hj e hs'
  · rw [List.getElem?_append_right (by omega)] at e
    have : t < s' := later _ (List.mem_of_getElem? e)
    omega

/-- **And with one image**, or the hashes made of two of them collide. -/
theorem left_unique {h : History} (sh : ∀ e ∈ h, Shape e.2.delta) {t : Nat} {a img img' : Bytes} (hl : img.length < 2 ^ 64) (hl' : img'.length < 2 ^ 64)
    (l : Left h t a (rootOf img)) (l' : Left h t a (rootOf img')) : img = img' ∨ Collides img img' :=
  PanZk.Solana.Blake3.rootOutput_binds hl hl' (congrArg Root.out (left_record_unique sh l l'))

/-- **What slot `t` left later slots do not change.** -/
theorem left_extends {h more : History} {t : Nat} (later : ∀ e ∈ more, t < e.1) {a : Bytes} {r : Root} (l : Left h t a r) : Left (h ++ more) t a r := by
  obtain ⟨i, s, b, hi, hs, w, no⟩ := l
  have lt : i < h.length := (List.getElem?_eq_some_iff.1 hi).1
  refine ⟨i, s, b, by rw [List.getElem?_append_left lt]; exact hi, hs, w, fun j s' b' hj e hs' => ?_⟩
  by_cases in_ : j < h.length
  · rw [List.getElem?_append_left in_] at e; exact no j s' b' hj e hs'
  · rw [List.getElem?_append_right (by omega)] at e
    have : t < s' := later _ (List.mem_of_getElem? e)
    omega

/-- **What shows it**: a block that wrote the record, and that the address is no key of any table after it up to `t`. -/
theorem silence_after {h : History} {t i s : Nat} {b : Block} {a : Bytes} {r : Root} (hi : h[i]? = some (s, b)) (hs : s ≤ t) (w : Wrote b a r)
    (silent : ∀ j s' b', i < j → h[j]? = some (s', b') → s' ≤ t → ¬ Touched b' a) : Left h t a r :=
  ⟨i, s, b, hi, hs, w, silent⟩

/-- Removing the key without writing a replacement invalidates every earlier opening.
The address stays empty until a later write, even if intervening blocks omit the key. -/
theorem closing_leaves_no_record {h : History} {t i s : Nat} {b : Block} {a : Bytes}
    (atClose : h[i]? = some (s, b)) (bySlot : s ≤ t)
    (removed : a ∈ b.delta.pre.map Root.key) (closed : a ∉ b.delta.post.map Root.key)
    (noReopen : ∀ j s' b', i < j → h[j]? = some (s', b') → s' ≤ t → a ∉ b'.delta.post.map Root.key) :
    ∀ r, ¬ Left h t a r := by
  rintro r ⟨j, s', b', hj, hs, w, last⟩
  rcases Nat.lt_trichotomy j i with lt | rfl | lt
  · exact last i s b lt atClose bySlot (.inl removed)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hj.symm.trans atClose))
    exact closed (List.mem_map.2 ⟨r, w.1, w.2⟩)
  · exact noReopen j s' b' lt hj hs (List.mem_map.2 ⟨r, w.1, w.2⟩)

/-- With identical empty post tables, omission leaves the old opening valid and removal
invalidates it. Recreating the account makes a new opening possible. -/
#tooth tooth_closure_is_not_silence :
    ∀ r : Root,
      let put : Block := ⟨0, [], ⟨[r], []⟩⟩
      let skip : Block := ⟨0, [], ⟨[], []⟩⟩
      let dropKey : Block := ⟨0, [], ⟨[], [r]⟩⟩
      Left [(1, put), (2, skip)] 2 r.key r ∧
      (∀ old, ¬ Left [(1, put), (2, dropKey)] 2 r.key old) ∧
      Left [(1, put), (2, dropKey), (3, put)] 3 r.key r := by
  intro r put skip dropKey
  have wrote : Wrote put r.key r := ⟨List.mem_singleton.mpr rfl, rfl⟩
  refine ⟨silence_after (i := 0) (s := 1) rfl (by decide) wrote ?_,
    closing_leaves_no_record (i := 1) (s := 2) (b := dropKey) rfl (by decide)
      (List.mem_singleton.mpr rfl) (by simp [dropKey]) ?_,
    silence_after (i := 2) (s := 3) rfl (by decide) wrote ?_⟩
  · intro j s b lt hj _
    have bound := (List.getElem?_eq_some_iff.1 hj).1
    simp only [List.length_cons, List.length_nil] at bound
    have : j = 1 := by omega
    subst j
    change some (2, skip) = some (s, b) at hj
    obtain ⟨_, hb⟩ := Prod.mk.inj (Option.some.inj hj)
    subst b
    simp [Touched, skip]
  all_goals
    intro j s b lt hj _
    have bound := (List.getElem?_eq_some_iff.1 hj).1
    simp only [List.length_cons, List.length_nil] at bound
    omega

/-! ## Ethereum Keccak-256, Canonical RLP, Header Ancestry, and Merkle-Patricia State & Storage Walks -/

/-- Big-endian value of a byte string. -/
def evmBig (xs : Bytes) : Nat := xs.foldl (fun a b => 256 * a + b.toNat) 0

/-- `n` as `len` big-endian bytes. -/
def evmBe (len n : Nat) : Bytes := (List.range len).reverse.map fun i => UInt8.ofNat (n / 256 ^ i)

def evmWord (n : Nat) : Bytes := evmBe 32 n

open Dsig.Emit.MlDsa in
/-- Ethereum `KECCAK256` (domain `0x01`, rate 136 bytes, all 24 `Keccak-f[1600]` rounds). -/
def evmKeccak (msg : Bytes) : Nat :=
  let fill := 135 - msg.length % 136
  let suffix : Bytes := if fill = 0 then [0x81] else [1] ++ List.replicate (fill - 1) 0 ++ [128]
  let blocks := chunks 136 (msg ++ suffix)
  let final := blocks.foldl (fun st b => keccakF (xorBytes st b)) zeroState
  evmBig ((List.range 32).map (stateByte final))

def evmHash (raw : Bytes) : Bytes := evmWord (evmKeccak raw)

set_option maxRecDepth 100000 in
/-- Known answers of Keccak-256, as Ethereum publishes them: of the empty string and of `abc`. -/
theorem evmKeccak_known :
    evmKeccak [] = 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470 ∧
    evmKeccak [0x61, 0x62, 0x63] = 0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45 := by decide

/-- Canonical RLP unsigned integer up to 8 bytes (zero encoded as empty byte string, no leading zero byte). -/
def rlpInteger (raw : Bytes) : Option Nat :=
  if raw.length ≤ 8 ∧ raw.head? ≠ some 0 then some (evmBig raw) else none

structure RlpItem where
  list : Bool
  body : Bytes
  rest : Bytes

def rlpSplitItem (list : Bool) (n : Nat) (tail : Bytes) : Option RlpItem := do
  let (body, rest) := tail.splitAt n
  guard (body.length == n)
  guard (list || n != 1 || (body.headD 0).toNat ≥ 128)
  return ⟨list, body, rest⟩

/-- Parse one canonical RLP item header and body without recursing into child lists. -/
def rlpTake : Bytes → Option RlpItem
  | [] => none
  | tag :: tail => do
    let n := tag.toNat
    if n < 128 then return ⟨false, [tag], tail⟩
    let list := n ≥ 192
    let len := if list then n - 192 else n - 128
    if len < 56 then return ← rlpSplitItem list len tail
    let width := len - 55
    guard (width ≤ 2)
    let (bytes, rest) := tail.splitAt width
    guard (bytes.length == width)
    let actual ← rlpInteger bytes
    guard (56 ≤ actual)
    rlpSplitItem list actual rest

def rlpListBody (raw : Bytes) : Option Bytes := do
  let item ← rlpTake raw
  guard (item.list && item.rest.isEmpty)
  return item.body

def rlpBlob (raw : Bytes) : Option Bytes := do
  let item ← rlpTake raw
  guard (!item.list && item.rest.isEmpty)
  return item.body

def rlpParts : Nat → Bytes → Option (List Bytes)
  | 0, body => if body.isEmpty then some [] else none
  | fuel + 1, body => do
    if body.isEmpty then return []
    let item ← rlpTake body
    let raw := body.take (body.length - item.rest.length)
    return raw :: (← rlpParts fuel item.rest)

/-- Split one canonical RLP list into at most `limit` encoded children, preserving each child's prefix. -/
def rlpItems (limit : Nat) (raw : Bytes) : Option (List Bytes) := do
  rlpParts limit (← rlpListBody raw)

/-- Decoded execution block header fields needed for state-root ancestry (`state::header`). -/
structure EvmExecHeader where
  parent : Nat
  stateRoot : Nat
  number : Nat
  timestamp : Nat
  deriving DecidableEq, Repr

/-- Extract parent hash, execution state root, block number, and timestamp from an RLP execution header. -/
def decodeEvmHeader (raw : Bytes) : Option EvmExecHeader := do
  guard (raw.length ≤ 4096)
  let xs ← rlpItems 32 raw
  let parent ← rlpBlob (← xs[0]?)
  let state ← rlpBlob (← xs[3]?)
  let num ← rlpInteger (← rlpBlob (← xs[8]?))
  let ts ← rlpInteger (← rlpBlob (← xs[11]?))
  guard (parent.length == 32 && state.length == 32)
  return ⟨evmBig parent, evmBig state, num, ts⟩

/-- Of the RLP byte strings `N`, no two distinct ones share a `Keccak-256` digest. -/
def EvmApart (N : Bytes → Prop) : Prop := ∀ a b, N a → N b → evmKeccak a = evmKeccak b → a = b

theorem evmApart_empty : EvmApart (fun _ => False) := fun _ _ h => h.elim

/-- The number of the block that a chain of headers begins with. -/
def evmTopNumber : List Bytes → Option Nat
  | [] => none
  | raw :: _ => (decodeEvmHeader raw).map (·.number)

/-- An authenticated backward chain of execution headers from a finalized block digest `head` to block `number`'s `stateRoot`.
Each header is that of its child's parent hash and has the number before its child's (`state::header`, `Blocks::follow`). -/
inductive EvmAncestry : Nat → List Bytes → Nat → Nat → Prop where
  | here {head : Nat} {raw : Bytes} {h : EvmExecHeader} {num sr : Nat}
      (hashOk : evmKeccak raw = head) (decOk : decodeEvmHeader raw = some h)
      (numOk : h.number = num) (srOk : h.stateRoot = sr) :
      EvmAncestry head [raw] num sr
  | parent {head : Nat} {raw : Bytes} {rest : List Bytes} {h : EvmExecHeader} {num sr below : Nat}
      (hashOk : evmKeccak raw = head) (decOk : decodeEvmHeader raw = some h)
      (tail : EvmAncestry h.parent rest num sr)
      (adjacent : evmTopNumber rest = some below) (next : h.number = below + 1) :
      EvmAncestry head (raw :: rest) num sr

/-- **A chain of headers has no gap**: from the block `top` that it begins with down to `num` it holds one header for each number. -/
theorem evmAncestry_tight {head num sr : Nat} {hs : List Bytes} (a : EvmAncestry head hs num sr) :
    ∃ top, evmTopNumber hs = some top ∧ num ≤ top ∧ hs.length = top - num + 1 := by
  induction a with
  | here _ decOk numOk _ =>
    exact ⟨_, by rw [evmTopNumber, decOk, Option.map_some, numOk], Nat.le_refl _, by simp⟩
  | parent _ decOk _ adjacent next ih =>
    obtain ⟨top, ht, le, len⟩ := ih
    obtain rfl := Option.some.inj (ht.symm.trans adjacent)
    refine ⟨_, by rw [evmTopNumber, decOk, Option.map_some], by omega, ?_⟩
    rw [List.length_cons, len]
    omega

/-- **Two header ancestries under one finalized block digest agree on the execution state root at every height.** -/
theorem evmAncestry_unique {N : Bytes → Prop} (apart : EvmApart N) {head num sr₁ sr₂ : Nat} {hs₁ hs₂ : List Bytes}
    (h₁ : ∀ x ∈ hs₁, N x) (h₂ : ∀ x ∈ hs₂, N x)
    (a₁ : EvmAncestry head hs₁ num sr₁) (a₂ : EvmAncestry head hs₂ num sr₂) : sr₁ = sr₂ := by
  induction a₁ generalizing hs₂ sr₂ with
  | @here head raw₁ hdr₁ num sr₁ hash₁ dec₁ num₁ srEq₁ =>
    cases a₂ with
    | @here _ raw₂ hdr₂ _ _ hash₂ dec₂ _ srEq₂ =>
      have eqRaw := apart raw₁ raw₂ (h₁ _ List.mem_cons_self) (h₂ _ List.mem_cons_self) (hash₁.trans hash₂.symm)
      subst eqRaw
      have eqHdr := Option.some.inj (dec₁.symm.trans dec₂)
      rw [← srEq₁, ← srEq₂, eqHdr]
    | @parent _ raw₂ rest₂ hdr₂ _ _ below₂ hash₂ dec₂ tail₂ adj₂ next₂ =>
      have eqRaw := apart raw₁ raw₂ (h₁ _ List.mem_cons_self) (h₂ _ List.mem_cons_self) (hash₁.trans hash₂.symm)
      subst eqRaw
      obtain rfl := Option.some.inj (dec₁.symm.trans dec₂)
      obtain ⟨top, ht, le, _⟩ := evmAncestry_tight tail₂
      obtain rfl := Option.some.inj (ht.symm.trans adj₂)
      omega
  | @parent head raw₁ rest₁ hdr₁ num sr₁ below₁ hash₁ dec₁ tail₁ adj₁ next₁ ih =>
    cases a₂ with
    | @here _ raw₂ hdr₂ _ _ hash₂ dec₂ num₂ _ =>
      have eqRaw := apart raw₁ raw₂ (h₁ _ List.mem_cons_self) (h₂ _ List.mem_cons_self) (hash₁.trans hash₂.symm)
      subst eqRaw
      obtain rfl := Option.some.inj (dec₁.symm.trans dec₂)
      obtain ⟨top, ht, le, _⟩ := evmAncestry_tight tail₁
      obtain rfl := Option.some.inj (ht.symm.trans adj₁)
      omega
    | @parent _ raw₂ rest₂ hdr₂ _ sr₂ below₂ hash₂ dec₂ tail₂ _ _ =>
      have eqRaw := apart raw₁ raw₂ (h₁ _ List.mem_cons_self) (h₂ _ List.mem_cons_self) (hash₁.trans hash₂.symm)
      subst eqRaw
      obtain rfl := Option.some.inj (dec₁.symm.trans dec₂)
      exact ih (fun x hx => h₁ x (List.mem_cons_of_mem _ hx)) (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) tail₂

def mptNibbles (key : Bytes) : Bytes :=
  key.flatMap fun (b : UInt8) => [b >>> 4, b &&& 15]

inductive MptRef where
  | root (digest : Nat)
  | child (digest : Nat)
  | embedded (raw : Bytes)
  deriving DecidableEq, Repr

def mptReference (encoded : Bytes) : Option MptRef := do
  let item ← rlpTake encoded
  guard item.rest.isEmpty
  if item.list then
    guard (encoded.length < 32)
    return .embedded encoded
  guard (item.body.length == 32)
  return .child (evmBig item.body)

def mptLoad : MptRef → List Bytes → Option (Bytes × List Bytes)
  | .embedded raw, proof => some (raw, proof)
  | .root digest, raw :: rest =>
    if evmKeccak raw = digest then some (raw, rest) else none
  | .child digest, raw :: rest =>
    if raw.length ≥ 32 ∧ evmKeccak raw = digest then some (raw, rest) else none
  | _, [] => none

inductive MptAction where
  | stop (answer : Option Bytes)
  | follow (child : MptRef) (suffix : Bytes)
  deriving DecidableEq, Repr

def mptPair (path child key : Bytes) : Option MptAction := do
  let encoded ← rlpBlob path
  let flag :: low :: more := mptNibbles encoded | none
  guard (flag ≤ 3)
  let odd := flag &&& 1 == 1
  guard (odd || low == 0)
  let segment := if odd then low :: more else more
  guard (flag ≥ 2 || !segment.isEmpty)
  if key.take segment.length != segment then return .stop none
  let suffix := key.drop segment.length
  if flag ≥ 2 then
    if suffix.isEmpty then return .stop (some (← rlpBlob child))
    else return .stop none
  return .follow (← mptReference child) suffix

def mptBranch (children : List Bytes) (key : Bytes) : Option MptAction := do
  match key with
  | [] =>
    let value ← rlpBlob (← children[16]?)
    return .stop (if value.isEmpty then none else some value)
  | nib :: rest =>
    guard (nib < 16)
    let child ← children[nib.toNat]?
    if rlpBlob child == some [] then return .stop none
    return .follow (← mptReference child) rest

/-- The encoding of the empty string is the whole of an empty trie, under which every key is absent. Only a root can be it: a hashed
child has 32 bytes or more and an embedded one is a list. -/
def mptInspect (raw key : Bytes) : Option MptAction := do
  if raw = [0x80] then return .stop none
  let xs ← rlpItems 17 raw
  match xs with
  | [p, child] => mptPair p child key
  | _ =>
    guard (xs.length == 17)
    mptBranch xs key

def mptWalk : Nat → MptRef → Bytes → List Bytes → Option (Option Bytes)
  | 0, _, _, _ => none
  | fuel + 1, ref, key, proof => do
    let (raw, rest) ← mptLoad ref proof
    match ← mptInspect raw key with
    | .stop answer => if rest.isEmpty then some answer else none
    | .follow next suffix => mptWalk fuel next suffix rest

/-- Canonical bounded Ethereum Merkle-Patricia lookup (`Dreggference.Finality.Trie.lookup`). -/
def mptLookup (root : Nat) (key : Bytes) (proof : List Bytes) : Option (Option Bytes) :=
  if key.length ≤ 32 ∧ proof.length ≤ 65 then
    mptWalk (2 * key.length + 1) (.root root) (mptNibbles key) proof
  else none

/-- Pairwise Keccak-256 binding on the proof nodes consumed by two walks. -/
def MptBinds (p q : List Bytes) : Prop :=
  ∀ a ∈ p, ∀ b ∈ q, evmKeccak a = evmKeccak b → a = b

theorem mptBinds_empty : MptBinds [] [] := fun _ h => False.elim (List.not_mem_nil h)

private theorem mptHead_bound {a b : Bytes} {ps qs : List Bytes}
    (bound : MptBinds (a :: ps) (b :: qs)) (equal : evmKeccak a = evmKeccak b) :
    a = b ∧ MptBinds ps qs := by
  refine ⟨bound _ List.mem_cons_self _ List.mem_cons_self equal, ?_⟩
  intro i hi j hj
  exact bound i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)

theorem mptLoad_unique {ref : MptRef} {raw other : Bytes} {p q ps qs : List Bytes}
    (left : mptLoad ref p = some (raw, ps))
    (right : mptLoad ref q = some (other, qs)) (bind : MptBinds p q) :
    raw = other ∧ MptBinds ps qs ∧ (ps = qs → p = q) := by
  cases ref with
  | embedded =>
    simp [mptLoad] at left right
    obtain ⟨rfl, rfl⟩ := left
    obtain ⟨rfl, rfl⟩ := right
    exact ⟨rfl, bind, id⟩
  | root | child =>
    cases p <;> cases q <;> simp [mptLoad] at left right
    all_goals
      obtain ⟨same, tails⟩ := mptHead_bound bind (by
        first | exact left.1.trans right.1.symm | exact left.1.2.trans right.1.2.symm)
      obtain ⟨_, rfl, rfl⟩ := left
      obtain ⟨_, rfl, rfl⟩ := right
      exact ⟨same, tails, fun t => by rw [same, t]⟩

theorem mptWalk_unique {fuel : Nat} {ref : MptRef} {key : Bytes} {p q : List Bytes} {x y : Option Bytes}
    (left : mptWalk fuel ref key p = some x)
    (right : mptWalk fuel ref key q = some y) (bind : MptBinds p q) : x = y ∧ p = q := by
  induction fuel generalizing ref key p q with
  | zero => simp [mptWalk] at left
  | succ n ih =>
    rw [mptWalk] at left right
    obtain ⟨⟨a, as⟩, la, l⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨⟨b, bs⟩, lb, r⟩ := Option.bind_eq_some_iff.mp right
    obtain ⟨rfl, tails, join⟩ := mptLoad_unique la lb bind
    obtain ⟨action, tested, l⟩ := Option.bind_eq_some_iff.mp l
    obtain ⟨action', tested', r⟩ := Option.bind_eq_some_iff.mp r
    cases Option.some.inj (tested.symm.trans tested')
    cases action with
    | stop =>
      simp at l r
      exact ⟨l.2.symm.trans r.2, join (l.1.trans r.1.symm)⟩
    | follow =>
      obtain ⟨same, equal⟩ := ih l r tails
      exact ⟨same, join equal⟩

theorem mptLookup_binding {root : Nat} {key : Bytes} {p q : List Bytes} {x y : Option Bytes}
    (left : mptLookup root key p = some x)
    (right : mptLookup root key q = some y) (bind : MptBinds p q) : x = y ∧ p = q := by
  unfold mptLookup at left right
  split at left <;> split at right <;> try contradiction
  exact mptWalk_unique left right bind

theorem mptLookup_unique {root : Nat} {key : Bytes} {p q : List Bytes} {x y : Option Bytes}
    (left : mptLookup root key p = some x)
    (right : mptLookup root key q = some y) (bind : MptBinds p q) : x = y :=
  (mptLookup_binding left right bind).1

/-- Keccak-256 digest of the empty Ethereum Merkle-Patricia trie (`[0x80]`). -/
def emptyTrieRoot : Nat := evmKeccak [0x80]

set_option maxRecDepth 100000 in
/-- The root that Ethereum gives a trie without keys. -/
theorem emptyTrieRoot_known : emptyTrieRoot = 0x56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421 := by decide

/-- **Under the root of the empty trie every key is absent**, by the one node `[0x80]`. -/
theorem mptLookup_empty {key : Bytes} (small : key.length ≤ 32) : mptLookup emptyTrieRoot key [[0x80]] = some none := by
  have budget : key.length ≤ 32 ∧ ([[0x80]] : List Bytes).length ≤ 65 := ⟨small, by decide⟩
  unfold mptLookup
  rw [ite_eq_left budget]
  simp [mptWalk, mptLoad, mptInspect, emptyTrieRoot]

/-- Extract the 32-byte `storageRoot` field from an Ethereum account RLP leaf `[nonce, balance, storageRoot, codeHash]`. -/
def accountStorageOf (leaf : Bytes) : Option Nat := do
  let [_, _, s, _] ← rlpItems 4 leaf | none
  let s ← rlpBlob s
  guard (s.length = 32)
  return evmBig s

/-- Decode the canonical non-zero 256-bit word in a storage trie leaf (no leading zero bytes). -/
def storageWordOf (leaf : Bytes) : Option Nat := do
  let n ← rlpBlob leaf
  guard (0 < n.length ∧ n.length ≤ 32 ∧ n.head? ≠ some 0)
  return evmBig n

/-- The 256-bit storage word at `slot` of `account` under execution `stateRoot`, via account path `ap` and storage path `sp`.
An account without storage has the root of the empty trie: its path is nothing, or the one node `[0x80]` that `eth_getProof` may give for it. -/
def evmStorageWord (root account slot : Nat) (ap sp : List Bytes) : Option Nat :=
  (mptLookup root (evmHash (evmBe 20 account)) ap).bind fun
    | none => if sp = [] then some 0 else none
    | some leaf => (accountStorageOf leaf).bind fun s =>
      if s = emptyTrieRoot then (if sp = [] ∨ sp = [[0x80]] then some 0 else none) else
      (mptLookup s (evmHash (evmBe 32 slot)) sp).bind fun
        | none => some 0
        | some v => storageWordOf v

/-- **A state without accounts reads zero everywhere**: under the root of the empty trie the node `[0x80]` shows any account absent. -/
theorem evmStorage_empty_state (account slot : Nat) : evmStorageWord emptyTrieRoot account slot [[0x80]] [] = some 0 := by
  have small : (evmHash (evmBe 20 account)).length ≤ 32 := by simp [evmHash, evmWord, evmBe]
  simp [evmStorageWord, mptLookup_empty small]

/-- **An account without storage reads zero at every slot**, shown by no node or by the node of the empty trie. -/
theorem evmStorage_no_storage {root account : Nat} {ap : List Bytes} {leaf : Bytes} (slot : Nat)
    (opened : mptLookup root (evmHash (evmBe 20 account)) ap = some (some leaf)) (none : accountStorageOf leaf = some emptyTrieRoot) :
    evmStorageWord root account slot ap [] = some 0 ∧ evmStorageWord root account slot ap [[0x80]] = some 0 := by
  simp [evmStorageWord, opened, none]

theorem evmBinds {N : Bytes → Prop} (apart : EvmApart N) {p q : List Bytes} (hp : ∀ x ∈ p, N x) (hq : ∀ x ∈ q, N x) : MptBinds p q :=
  fun a ha b hb e => apart a b (hp a ha) (hq b hb) e

/-- **One Ethereum contract storage slot has at most one 256-bit word under one execution state root.** -/
theorem evmWord_unique {N : Bytes → Prop} (apart : EvmApart N) {root account slot x y : Nat} {ap sp ap' sp' : List Bytes}
    (hap : ∀ n ∈ ap, N n) (hsp : ∀ n ∈ sp, N n) (hap' : ∀ n ∈ ap', N n) (hsp' : ∀ n ∈ sp', N n)
    (h : evmStorageWord root account slot ap sp = some x) (h' : evmStorageWord root account slot ap' sp' = some y) : x = y := by
  obtain ⟨a, la, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a', la', h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain rfl := mptLookup_unique la la' (evmBinds apart hap hap')
  cases a with
  | none =>
    simp only at h h'
    split at h <;> split at h' <;> simp_all
  | some leaf =>
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s', hs', h'⟩ := Option.bind_eq_some_iff.1 h'
    obtain rfl := Option.some.inj (hs.symm.trans hs')
    by_cases e : s = emptyTrieRoot
    · rw [ite_eq_left e] at h h'
      split at h <;> split at h' <;> simp_all
    · rw [ite_eq_right e] at h h'
      obtain ⟨v, lv, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨v', lv', h'⟩ := Option.bind_eq_some_iff.1 h'
      obtain rfl := mptLookup_unique lv lv' (evmBinds apart hsp hsp')
      cases v with
      | none => exact (Option.some.inj h).symm.trans (Option.some.inj h')
      | some v => exact Option.some.inj (h.symm.trans h')

/-! ## Multi-chain `Followed` State & Unified `Evidence` Across `.solana`, `.evm`, and `.ledger` -/

/-- A number of bytes, the lowest first. -/
def le : Bytes → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * le l

/-- An account's image is `lamports ‖ data ‖ executable ‖ owner ‖ address` (SIMD-0215): 32 bytes of its data. -/
def dataAt (img : Bytes) (offset : Nat) : Option Nat :=
  if offset + 32 + 73 ≤ img.length then some (le ((img.drop (8 + offset)).take 32)) else none

/-- What a receiver follows across Solana bank chains, finalized Ethereum execution state roots, and settled ledgers (`market_evidence::Seen`). -/
structure Followed where
  /-- Solana bank histories by genesis hash. -/
  solana : Nat → History
  /-- Highest received Solana slot per genesis hash. -/
  solanaTip : Nat → Nat
  /-- Finalized Ethereum execution state roots by `(chainId, blockNumber)`. -/
  evm : Nat → Nat → Option Nat
  /-- Settled ledger state roots by `(instance, slot)`. -/
  ledgers : Roots
  /-- Ledger compression function (`SolanaSquaredBook`). -/
  comp : Comp
  /-- Ledger queried compression pairs (`SolanaSquaredBook`). -/
  asked : Asked

/-- Evidence of a feed at time `t` yielding 256-bit value `n`, discharged across all three `Feed` arms (`.solana`, `.evm`, `.ledger`). -/
def Evidence (I N : Bytes → Prop) (F : Followed) : Feed → Nat → Nat → Prop
  | .solana chain address offset, t, n =>
      ∃ a img, t ≤ F.solanaTip chain ∧ le a = address ∧ a.length = 32 ∧ I img ∧ img.length < 2 ^ 64 ∧
        LastWritten (F.solana chain) t a (rootOf img) ∧ dataAt img offset = some n
  | .evm chain account slot, t, n =>
      ∃ root ap sp, F.evm chain t = some root ∧ (∀ x ∈ ap, N x) ∧ (∀ x ∈ sp, N x) ∧
        evmStorageWord root account slot ap sp = some n
  | .ledger inst key block way, t, n =>
      ∃ (root k y : Dg), F.ledgers inst t = some root ∧ k.nat = key ∧
        Reading F.comp F.asked root k block way y ∧ y.nat = n

theorem le_inj : ∀ {a b : Bytes}, a.length = b.length → le a = le b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, e => by
    simp only [le] at e
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    have : x = y := UInt8.toNat_inj.1 (by omega)
    subst this
    rw [le_inj (a := a) (b := b) (by simpa using h) (by omega)]

/-! ## Reading a Solana sample from the followed tables -/

theorem wrote_of_find {b : Block} {a : Bytes} {r : Root}
    (found : b.delta.post.find? (fun x => x.key == a) = some r) : Wrote b a r :=
  ⟨List.mem_of_find?_eq_some found,
    beq_iff_eq.mp (List.find?_some (p := fun x : Root => x.key == a) found)⟩

/-- Check one side of every later delta through the sample time. -/
def silentSide (side : Block → List Root) (h : History) (i t : Nat) (a : Bytes) : Bool :=
  (h.drop (i + 1)).all fun e => decide (t < e.1) || !((side e.2).map Root.key).contains a

theorem silentSide_sound {side : Block → List Root} {h : History} {i t : Nat} {a : Bytes}
    (ok : silentSide side h i t a = true) {j u : Nat} {c : Block}
    (lt : i < j) (atj : h[j]? = some (u, c)) (le : u ≤ t) : a ∉ (side c).map Root.key := by
  have hj : (h.drop (i + 1))[j - (i + 1)]? = some (u, c) := by
    rw [List.getElem?_drop, Nat.add_sub_of_le lt, atj]
  have silent := List.all_eq_true.1 ok _ (List.mem_of_getElem? hj)
  simpa [Nat.not_lt_of_ge le] using silent

/-- The write at position `i` and the receiver's post-only silence test.
The lookup compares the entire record, including its BLAKE3 output. -/
def checkWrite (h : History) (i t : Nat) (a : Bytes) (r : Root) : Bool :=
  match h[i]? with
  | none => false
  | some (s, b) => decide (s ≤ t) && (b.delta.post.find? (fun x => x.key == a) == some r) &&
      silentSide (fun x => x.delta.post) h i t a

theorem lastWritten_of_check {h : History} {i t : Nat} {a : Bytes} {r : Root}
    (ok : checkWrite h i t a r = true) :
    ∃ s b, h[i]? = some (s, b) ∧ s ≤ t ∧ Wrote b a r ∧
      ∀ j u c, i < j → h[j]? = some (u, c) → u ≤ t → a ∉ c.delta.post.map Root.key := by
  unfold checkWrite at ok
  split at ok
  · contradiction
  · rename_i s b atI
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    exact ⟨s, b, atI, ok.1.1, wrote_of_find ok.1.2,
      fun _ _ _ lt hj le => silentSide_sound ok.2 lt hj le⟩

/-- A live read additionally checks the pre tables. A pre-only closure passes
the ordinary post test, so this extra comparison cannot be inferred from it. -/
theorem left_of_checks {h : History} {i t : Nat} {a : Bytes} {r : Root}
    (write : checkWrite h i t a r = true)
    (pre : silentSide (fun x => x.delta.pre) h i t a = true) : Left h t a r := by
  obtain ⟨s, b, atI, le, w, post⟩ := lastWritten_of_check write
  exact silence_after atI le w fun j u c lt hj hu hit =>
    hit.elim (silentSide_sound pre lt hj hu) (post j u c lt hj hu)

theorem live_read_unique {h : History} (sh : ∀ e ∈ h, Shape e.2.delta)
    {i j t : Nat} {a : Bytes} {r r' : Root}
    (w : checkWrite h i t a r = true) (p : silentSide (fun x => x.delta.pre) h i t a = true)
    (w' : checkWrite h j t a r' = true) (p' : silentSide (fun x => x.delta.pre) h j t a = true) :
    r = r' :=
  left_record_unique sh (left_of_checks w p) (left_of_checks w' p')

def readSolana (F : Followed) (chain address offset t i : Nat) (a img : Bytes) : Option Nat :=
  if t ≤ F.solanaTip chain ∧ le a = address ∧ a.length = 32 ∧ img.length < 2 ^ 64 ∧
      checkWrite (F.solana chain) i t a (rootOf img) = true then dataAt img offset else none

theorem evidence_of_readSolana {I N : Bytes → Prop} {F : Followed}
    {chain address offset t i n : Nat} {a img : Bytes} (shown : I img)
    (ok : readSolana F chain address offset t i a img = some n) :
    Evidence I N F (.solana chain address offset) t n := by
  unfold readSolana at ok
  split at ok
  · rename_i h
    exact ⟨a, img, h.1, h.2.1, h.2.2.1, shown, h.2.2.2.1, ⟨i, lastWritten_of_check h.2.2.2.2⟩, ok⟩
  · contradiction

theorem solana_unique {I N : Bytes → Prop} {F : Followed} {chain address offset t x y : Nat}
    (apart : Apart I) (sh : ∀ e ∈ F.solana chain, Shape e.2.delta)
    (l : Evidence I N F (.solana chain address offset) t x)
    (r : Evidence I N F (.solana chain address offset) t y) : x = y := by
  obtain ⟨a, img, _, ha, la, hi, hl, w, d⟩ := l
  obtain ⟨a', img', _, ha', la', hi', hl', w', d'⟩ := r
  obtain rfl := le_inj (la.trans la'.symm) (ha.trans ha'.symm)
  rcases lastWritten_unique sh hl hl' w w' with rfl | col
  · exact Option.some.inj (d.symm.trans d')
  · exact absurd col (apart _ _ hi hi')

/-- Agreement for two reads at the same feed, with the finite comparison
restricted to the actual two images. No condition on other chains is needed. -/
theorem readSolana_unique {F : Followed} {chain address offset t i j x y : Nat} {a b img img' : Bytes}
    (sh : ∀ e ∈ F.solana chain, Shape e.2.delta) (checked : checkApart [img, img'] = true)
    (l : readSolana F chain address offset t i a img = some x)
    (r : readSolana F chain address offset t j b img' = some y) : x = y :=
  solana_unique (F := F) (chain := chain) (address := address) (offset := offset) (t := t)
    (N := fun node => node ∈ [img, img']) (apart_of_check checked) sh
    (evidence_of_readSolana List.mem_cons_self l)
    (evidence_of_readSolana (List.mem_cons_of_mem _ List.mem_cons_self) r)

/-- **At every feed (`.solana`, `.evm`, `.ledger`) and every time, evidence opens at most one 256-bit value.** -/
theorem evidence_unique {I N : Bytes → Prop} {F : Followed}
    (apartSol : Apart I) (apartEvm : EvmApart N) (nbLedger : ¬ Broken F.comp F.asked)
    (sh : ∀ c, ∀ e ∈ F.solana c, Shape e.2.delta) :
    ∀ (f : Feed) (t x y : Nat), Evidence I N F f t x → Evidence I N F f t y → x = y
  | .solana c addr off, t, _, _, l, r =>
    solana_unique (N := N) (F := F) (chain := c) (address := addr) (offset := off) (t := t)
      apartSol (sh c) l r
  | .evm _ _ _, _, _, _, ⟨_, _, _, hr, ha, hs, h⟩, ⟨_, _, _, hr', ha', hs', h'⟩ => by
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    exact evmWord_unique apartEvm ha hs ha' hs' h h'
  | .ledger _ _ _ _, _, _, _, ⟨_, _, _, hr, hk, h, rfl⟩, ⟨_, _, _, hr', hk', h', rfl⟩ => by
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    obtain rfl := Dg.nat_inj (hk.trans hk'.symm)
    rw [reading_unique nbLedger h h']

/-- **Two receivers of one multi-chain history settle any market rule (`.solana`, `.evm`, `.ledger`) at one number**,
whichever account images, Ethereum trie paths, or ledger commitment ways each was shown, or an explicit BLAKE3,
Keccak-256, or Sponge64 (`Comp`) collision is exhibited. -/
theorem accounts_agree {I N : Bytes → Prop} {F : Followed}
    (sh : ∀ c, ∀ e ∈ F.solana c, Shape e.2.delta) {l l' : Shown}
    (ok : ∀ e ∈ l, Evidence I N F e.1.1 e.1.2 e.2)
    (ok' : ∀ e ∈ l', Evidence I N F e.1.1 e.1.2 e.2)
    {r : Rule} {x x' : Nat}
    (h : r.eval l.view = some x) (h' : r.eval l'.view = some x') :
    (∃ i j, I i ∧ I j ∧ Collides i j) ∨
    (∃ a b, N a ∧ N b ∧ a ≠ b ∧ evmKeccak a = evmKeccak b) ∨
    Broken F.comp F.asked ∨
    x = x' := by
  by_cases apartSol : Apart I
  · by_cases apartEvm : EvmApart N
    · by_cases br : Broken F.comp F.asked
      · exact .inr (.inr (.inl br))
      · exact .inr (.inr (.inr (shown_agree (evidence_unique apartSol apartEvm br sh) ok ok' h h')))
    · simp only [EvmApart, Classical.not_forall] at apartEvm
      obtain ⟨a, b, ha, hb, e, ne⟩ := apartEvm
      exact .inr (.inl ⟨a, b, ha, hb, ne, e⟩)
  · simp only [Apart, Classical.not_forall, Classical.not_not] at apartSol
    obtain ⟨i, j, hi, hj, c⟩ := apartSol
    exact .inl ⟨i, j, hi, hj, c⟩

/-- Evidence of an Ethereum feed anchored directly to a finalized execution block digest `heads chain` via `EvmAncestry`. -/
def AncestryEvidence (I N : Bytes → Prop) (F : Followed) (heads : Nat → Option Nat) : Feed → Nat → Nat → Prop
  | .evm chain account slot, t, n =>
      ∃ head hs root ap sp, heads chain = some head ∧ (∀ x ∈ hs, N x) ∧ EvmAncestry head hs t root ∧
        (∀ x ∈ ap, N x) ∧ (∀ x ∈ sp, N x) ∧ evmStorageWord root account slot ap sp = some n
  | f, t, n => Evidence I N F f t n

theorem ancestryEvidence_unique {I N : Bytes → Prop} {F : Followed} {heads : Nat → Option Nat}
    (apartSol : Apart I) (apartEvm : EvmApart N) (nbLedger : ¬ Broken F.comp F.asked)
    (sh : ∀ c, ∀ e ∈ F.solana c, Shape e.2.delta) :
    ∀ (f : Feed) (t x y : Nat), AncestryEvidence I N F heads f t x → AncestryEvidence I N F heads f t y → x = y
  | .evm _ _ _, _, _, _, ⟨_, hs, _, _, _, hh, hhs, anc, ha, hsP, h⟩, ⟨_, hs', _, _, _, hh', hhs', anc', ha', hsP', h'⟩ => by
    obtain rfl := Option.some.inj (hh.symm.trans hh')
    obtain rfl := evmAncestry_unique apartEvm hhs hhs' anc anc'
    exact evmWord_unique apartEvm ha hsP ha' hsP' h h'
  | .solana c a o, t, x, y, h, h' => evidence_unique apartSol apartEvm nbLedger sh (.solana c a o) t x y h h'
  | .ledger i k b w, t, x, y, h, h' => evidence_unique apartSol apartEvm nbLedger sh (.ledger i k b w) t x y h h'

/-- **Receivers following only the finalized execution block digest `heads chain` settle multi-chain rules at one number**,
even when each receiver walks its own RLP header ancestry down to the queried block heights. -/
theorem ancestry_accounts_agree {I N : Bytes → Prop} {F : Followed} {heads : Nat → Option Nat}
    (sh : ∀ c, ∀ e ∈ F.solana c, Shape e.2.delta) {l l' : Shown}
    (ok : ∀ e ∈ l, AncestryEvidence I N F heads e.1.1 e.1.2 e.2)
    (ok' : ∀ e ∈ l', AncestryEvidence I N F heads e.1.1 e.1.2 e.2)
    {r : Rule} {x x' : Nat}
    (h : r.eval l.view = some x) (h' : r.eval l'.view = some x') :
    (∃ i j, I i ∧ I j ∧ Collides i j) ∨
    (∃ a b, N a ∧ N b ∧ a ≠ b ∧ evmKeccak a = evmKeccak b) ∨
    Broken F.comp F.asked ∨
    x = x' := by
  by_cases apartSol : Apart I
  · by_cases apartEvm : EvmApart N
    · by_cases br : Broken F.comp F.asked
      · exact .inr (.inr (.inl br))
      · exact .inr (.inr (.inr (shown_agree (ancestryEvidence_unique apartSol apartEvm br sh) ok ok' h h')))
    · simp only [EvmApart, Classical.not_forall] at apartEvm
      obtain ⟨a, b, ha, hb, e, ne⟩ := apartEvm
      exact .inr (.inl ⟨a, b, ha, hb, ne, e⟩)
  · simp only [Apart, Classical.not_forall, Classical.not_not] at apartSol
    obtain ⟨i, j, hi, hj, c⟩ := apartSol
    exact .inl ⟨i, j, hi, hj, c⟩

/-! ## Concrete Examples & Constructive Inhabitants -/

/-- Where the first word of an image's data is: after its lamports. -/
theorem data_example : dataAt ([9, 0, 0, 0, 0, 0, 0, 0] ++ (7 :: List.replicate 31 0) ++ List.replicate 65 1) 0 = some 7 ∧
    dataAt ([9, 0, 0, 0, 0, 0, 0, 0] ++ (7 :: List.replicate 31 0) ++ List.replicate 65 1) 1 = none := by decide

/-- The market receiver can still read seven after closure. A live-state
opening fails at the same slot, even though both deltas are well shaped. -/
#tooth tooth_closed_account_still_has_evidence :
    ∀ (H : Comp) (Q : Asked),
      let img : Bytes := [9, 0, 0, 0, 0, 0, 0, 0] ++ (7 :: List.replicate 31 0) ++ List.replicate 65 1
      let r := rootOf img
      let put : Block := ⟨0, [], ⟨[r], []⟩⟩
      let dropKey : Block := ⟨0, [], ⟨[], [r]⟩⟩
      let h : History := [(1, put), (2, dropKey)]
      let F : Followed := ⟨fun _ => h, fun _ => 2, fun _ _ => none, fun _ _ => none, H, Q⟩
      (∀ e ∈ h, Shape e.2.delta) ∧
      Evidence (fun x => x = img) (fun _ => False) F (.solana 0 (le r.key) 0) 2 7 ∧
      (∀ old, ¬ Left h 2 r.key old) := by
  intro H Q img r put dropKey h F
  have size : 32 ≤ img.length ∧ img.length < 2 ^ 64 := by decide
  have bound : ∃ t, Solana.Root.Bound r t := ⟨_, Solana.Root.bound_rootOf img size⟩
  have last : LastWritten h 2 r.key r := by
    refine ⟨0, 1, put, rfl, by decide, ⟨List.mem_singleton.mpr rfl, rfl⟩, ?_⟩
    intro j s b lt hj _
    have len := (List.getElem?_eq_some_iff.mp hj).1
    simp only [h, List.length_cons, List.length_nil] at len
    have : j = 1 := by omega
    subst j
    change some (2, dropKey) = some (s, b) at hj
    obtain ⟨_, hb⟩ := Prod.mk.inj (Option.some.inj hj)
    subst b
    simp [dropKey]
  refine ⟨?_, ⟨r.key, img, Nat.le_refl 2, rfl, ?_, rfl, size.2, last, data_example.1⟩,
    (tooth_closure_is_not_silence r).2.1⟩
  · simp [h, put, dropKey, Shape, bound]
  · decide

/-- Canonical RLP 17-item empty branch node (`0xd1` followed by seventeen empty byte strings `0x80`). -/
theorem mptNibbles_length (key : Bytes) : (mptNibbles key).length = 2 * key.length := by
  induction key with
  | nil => simp [mptNibbles]
  | cons _ _ ih =>
    simp only [mptNibbles, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at *
    omega

/-- Canonical RLP 3-byte single-nibble leaf node (`[[0x30], [0x07]]`), under which every 32-byte (64-nibble) key is absent. -/
def singleLeafTrieNode : Bytes := [0xc2, 0x30, 0x07]

private theorem mptInspect_singleLeaf (nibs : Bytes) (hdrop : (nibs.drop 1).isEmpty = false) :
    mptInspect singleLeafTrieNode nibs = some (.stop none) := by
  have hitems : rlpItems 17 singleLeafTrieNode = some [[0x30], [0x07]] := by decide
  have hb1 : rlpBlob [0x30] = some [0x30] := by decide
  have hn1 : mptNibbles [0x30] = [3, 0] := by decide
  have hc1 : (3 : UInt8) ≤ 3 := by decide
  have hc3 : ((3 : UInt8) &&& 1 == 1) = true := by decide
  have hc4 : (3 : UInt8) ≥ 2 := by decide
  have hne : ¬ singleLeafTrieNode = [0x80] := by decide
  unfold mptInspect
  rw [ite_eq_right hne, hitems]
  simp only [mptPair, hb1, hn1, guard, hc1, hc3, hc4, decide_true,
    Bool.true_or, ↓reduceIte, pure, bind, Option.bind, List.length_singleton, hdrop, Bool.false_eq_true]
  split <;> rfl

/-- Under `singleLeafTrieNode`, every 20-byte Ethereum account is absent and every storage slot evaluates to `0` (while a non-empty storage proof is refused). -/
theorem evmStorage_absent_example (account slot : Nat) :
    evmStorageWord (evmKeccak singleLeafTrieNode) account slot [singleLeafTrieNode] [] = some 0 ∧
    evmStorageWord (evmKeccak singleLeafTrieNode) account slot [singleLeafTrieNode] [singleLeafTrieNode] = none := by
  let nibs := mptNibbles (evmHash (evmBe 20 account))
  have hk : (evmHash (evmBe 20 account)).length = 32 := by simp [evmHash, evmWord, evmBe]
  have hnlen : nibs.length = 64 := by
    show (mptNibbles (evmHash (evmBe 20 account))).length = 64
    rw [mptNibbles_length, hk]
  have hdrop : (nibs.drop 1).isEmpty = false := by
    cases hd : nibs.drop 1 with
    | nil =>
      have hl := congrArg List.length hd
      simp [hnlen] at hl
    | cons _ _ => rfl
  have hload : mptLoad (.root (evmKeccak singleLeafTrieNode)) [singleLeafTrieNode] = some (singleLeafTrieNode, []) := by
    simp [mptLoad]
  have h1 : mptLookup (evmKeccak singleLeafTrieNode) (evmHash (evmBe 20 account)) [singleLeafTrieNode] = some none := by
    unfold mptLookup
    have hcond : (evmHash (evmBe 20 account)).length ≤ 32 ∧ ([singleLeafTrieNode] : List Bytes).length ≤ 65 :=
      ⟨Nat.le_of_eq hk, by decide⟩
    rw [ite_eq_left hcond, hk]
    show mptWalk 65 (.root (evmKeccak singleLeafTrieNode)) nibs [singleLeafTrieNode] = some none
    unfold mptWalk
    rw [hload]
    simp only [bind, Option.bind, mptInspect_singleLeaf nibs hdrop, List.isEmpty_nil, ↓reduceIte]
  simp [evmStorageWord, h1]

/-- Concrete `.evm` evidence inhabitant under `singleLeafTrieNode`. -/
theorem evm_evidence_example (chain account slot t : Nat) (H : Comp) (Q : Asked) :
    let F : Followed := ⟨fun _ => [], fun _ => 0, fun _ _ => some (evmKeccak singleLeafTrieNode), fun _ _ => none, H, Q⟩
    Evidence (fun _ => False) (fun x => x = singleLeafTrieNode) F (.evm chain account slot) t 0 ∧
    AncestryEvidence (fun _ => False) (fun x => x = singleLeafTrieNode) F (fun _ => none) (.solana 0 0 0) 0 0 = False := by
  intro F
  refine ⟨⟨evmKeccak singleLeafTrieNode, [singleLeafTrieNode], [], rfl, by simp, by simp, (evmStorage_absent_example account slot).1⟩, ?_⟩
  simp only [AncestryEvidence, Evidence, eq_iff_iff, iff_false]
  rintro ⟨_, _, -, -, -, hf, -⟩
  exact hf

/-- A concrete minimal canonical RLP 12-field execution header establishes `EvmAncestry.here`. -/
theorem evmAncestry_self_example :
    let z32 : Bytes := 0xa0 :: List.replicate 32 0
    let body : Bytes := [z32, [0x80], [0x80], z32, [0x80], [0x80], [0x80], [0x80], [1], [0x80], [0x80], [2]].flatten
    let raw : Bytes := [0xf8, UInt8.ofNat body.length] ++ body
    EvmAncestry (evmKeccak raw) [raw] 1 0 := by
  intro z32 body raw
  have hdec : decodeEvmHeader raw = some ⟨0, 0, 1, 2⟩ := by decide
  exact EvmAncestry.here rfl hdec rfl rfl

set_option maxRecDepth 100000 in
/-- Two headers in a chain: block 2, whose parent hash is that of block 1's header, opens block 1's state root. -/
theorem evmAncestry_parent_example :
    let z32 : Bytes := 0xa0 :: List.replicate 32 0
    let frame (body : Bytes) : Bytes := [0xf8, UInt8.ofNat body.length] ++ body
    let one : Bytes := frame [z32, [0x80], [0x80], 0xa0 :: evmWord 7, [0x80], [0x80], [0x80], [0x80], [1], [0x80], [0x80], [2]].flatten
    let two : Bytes := frame [0xa0 :: evmHash one, [0x80], [0x80], z32, [0x80], [0x80], [0x80], [0x80], [2], [0x80], [0x80], [3]].flatten
    EvmAncestry (evmKeccak two) [two, one] 1 7 ∧ ¬ EvmAncestry (evmKeccak two) [two, one] 0 7 := by
  intro z32 frame one two
  have d1 : decodeEvmHeader one = some ⟨0, 7, 1, 2⟩ := by decide
  have d2 : decodeEvmHeader two = some ⟨evmKeccak one, 0, 2, 3⟩ := by decide
  have top : evmTopNumber [one] = some 1 := by rw [evmTopNumber, d1]; rfl
  refine ⟨EvmAncestry.parent rfl d2 (EvmAncestry.here rfl d1 rfl rfl) top rfl, fun a => ?_⟩
  obtain ⟨t, ht, _, len⟩ := evmAncestry_tight a
  have : evmTopNumber [two, one] = some 2 := by rw [evmTopNumber, d2]; rfl
  obtain rfl := Option.some.inj (ht.symm.trans this)
  simp at len

set_option maxRecDepth 100000 in
/-- **Evidence from a finalized digest alone**: a header with that digest, the state root that it states, and a trie node under that root, in which the account
is absent, so that its slot reads 0. -/
theorem evm_ancestryEvidence_example (I : Bytes → Prop) (F : Followed) (chain account slot : Nat) :
    let z32 : Bytes := 0xa0 :: List.replicate 32 0
    let body : Bytes := [z32, [0x80], [0x80], 0xa0 :: evmHash singleLeafTrieNode, [0x80], [0x80], [0x80], [0x80], [1], [0x80], [0x80], [2]].flatten
    let raw : Bytes := [0xf8, UInt8.ofNat body.length] ++ body
    AncestryEvidence I (fun x => x = raw ∨ x = singleLeafTrieNode) F (fun _ => some (evmKeccak raw)) (.evm chain account slot) 1 0 := by
  intro z32 body raw
  have hdec : decodeEvmHeader raw = some ⟨0, evmKeccak singleLeafTrieNode, 1, 2⟩ := by decide
  exact ⟨evmKeccak raw, [raw], evmKeccak singleLeafTrieNode, [singleLeafTrieNode], [], rfl, fun x hx => .inl (List.mem_singleton.1 hx),
    .here rfl hdec rfl rfl, fun x hx => .inr (List.mem_singleton.1 hx), fun x hx => absurd hx List.not_mem_nil, (evmStorage_absent_example account slot).1⟩

#assert_std_axioms Left.lastWritten LastWritten.left_of_no_close lastWritten_record_unique
  lastWritten_unique lastWritten_extends tooth_closed_account_still_has_evidence
  Wrote.touched tooth_closure_is_not_silence wrote_unique left_record_unique apart_empty left_unique left_extends silence_after closing_leaves_no_record
  evmKeccak_known evmApart_empty evmAncestry_tight evmAncestry_unique mptBinds_empty mptLoad_unique mptWalk_unique mptLookup_binding mptLookup_unique
  evmBinds evmWord_unique le_inj evidence_unique accounts_agree ancestryEvidence_unique ancestry_accounts_agree
  data_example evmStorage_absent_example evm_evidence_example evm_ancestryEvidence_example evmAncestry_self_example evmAncestry_parent_example
  emptyTrieRoot_known mptLookup_empty evmStorage_empty_state evmStorage_no_storage

end Solana.MarketAccount
