-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.Trie
import PanZk.Zkvm.MarketRule
import Dsig.Tactics.StdAxioms

/-!
# A storage word of Ethereum, for a market's number

What `solana_squared::market_evidence` takes as evidence of a `Feed.evm`: a path in the state trie of a block and one in the account's storage trie
(`dreggference_wire::solana_fill::evidence::state::storage_word`). The state roots are those of blocks under a head that the receiver takes for final. An account that is not there and a slot
that nobody wrote have zero, as the machine reads them. So has every slot under the root of the empty trie (`empty_state_word`).

* `word_unique`: under one state root a slot has one word, or two of the nodes that were hashed have one Keccak-256 digest.
* `words_agree`: two receivers with one history of state roots never come to two numbers by a rule on Ethereum, or a collision is at hand.
-/

namespace Dreggference.Evm.MarketEvidence

open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Finality.Trie (lookup lookup_unique Binds blob items hash emptyRoot empty_absent)
open PanZk.Zkvm.SolanaSquared.MarketRule (Feed Shown Rule shown_agree)

set_option autoImplicit false

/-- `n` as `len` bytes, the highest first. -/
def be (len n : Nat) : Raw := (List.range len).reverse.map fun i => UInt8.ofNat (n / 256 ^ i)

/-- The storage root in an account's leaf. -/
def storageOf (leaf : Raw) : Option Nat := do
  let [_, _, s, _] ← items 4 leaf | none
  let s ← blob s
  guard (s.length = 32)
  return Osaka.big s

/-- The word in a storage leaf: a number without leading zeros. -/
def wordOf (leaf : Raw) : Option Nat := do
  let n ← blob leaf
  guard (0 < n.length ∧ n.length ≤ 32 ∧ n.head? ≠ some 0)
  return Osaka.big n

/-- The word at `slot` in the storage of `account` under the state root `root`, by the nodes of two paths. An account without storage has the root of the empty trie:
its path is nothing, or the one node `[0x80]` that `eth_getProof` may give for it. -/
def storageWord (root account slot : Nat) (ap sp : List Raw) : Option Nat :=
  (lookup root (hash (be 20 account)) ap).bind fun
    | none => if sp = [] then some 0 else none
    | some leaf => (storageOf leaf).bind fun s =>
      if s = emptyRoot then (if sp = [] ∨ sp = [[0x80]] then some 0 else none) else
      (lookup s (hash (be 32 slot)) sp).bind fun
        | none => some 0
        | some v => wordOf v

/-- Of the nodes `N` no two have one digest. -/
def Apart (N : Raw → Prop) : Prop := ∀ a b, N a → N b → Osaka.keccak a = Osaka.keccak b → a = b

theorem binds {N : Raw → Prop} (apart : Apart N) {p q : List Raw} (hp : ∀ x ∈ p, N x) (hq : ∀ x ∈ q, N x) : Binds p q :=
  fun a ha b hb e => apart a b (hp a ha) (hq b hb) e

/-- **One slot has one word under one state root.** -/
theorem word_unique {N : Raw → Prop} (apart : Apart N) {root account slot x y : Nat} {ap sp ap' sp' : List Raw} (hap : ∀ n ∈ ap, N n) (hsp : ∀ n ∈ sp, N n)
    (hap' : ∀ n ∈ ap', N n) (hsp' : ∀ n ∈ sp', N n) (h : storageWord root account slot ap sp = some x) (h' : storageWord root account slot ap' sp' = some y) : x = y := by
  obtain ⟨a, la, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a', la', h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain rfl := lookup_unique la la' (binds apart hap hap')
  cases a with
  | none =>
    simp only at h h'
    split at h <;> split at h' <;> simp_all
  | some leaf =>
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s', hs', h'⟩ := Option.bind_eq_some_iff.1 h'
    obtain rfl := Option.some.inj (hs.symm.trans hs')
    by_cases e : s = emptyRoot
    · rw [ite_eq_left e] at h h'
      split at h <;> split at h' <;> simp_all
    · rw [ite_eq_right e] at h h'
      obtain ⟨v, lv, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨v', lv', h'⟩ := Option.bind_eq_some_iff.1 h'
      obtain rfl := lookup_unique lv lv' (binds apart hsp hsp')
      cases v with
      | none => exact (Option.some.inj h).symm.trans (Option.some.inj h')
      | some v => exact Option.some.inj (h.symm.trans h')

/-- Evidence of a feed after a block, by the state roots `S` that a receiver holds: of each chain, by the block's number. -/
def Evidence (N : Raw → Prop) (S : Nat → Nat → Option Nat) : Feed → Nat → Nat → Prop
  | .evm chain account slot, t, n => ∃ root ap sp, S chain t = some root ∧ (∀ x ∈ ap, N x) ∧ (∀ x ∈ sp, N x) ∧ storageWord root account slot ap sp = some n
  | _, _, _ => False

theorem evidence_unique {N : Raw → Prop} (apart : Apart N) {S : Nat → Nat → Option Nat} :
    ∀ (f : Feed) (t x y : Nat), Evidence N S f t x → Evidence N S f t y → x = y
  | .evm _ _ _, _, _, _, ⟨_, _, _, hr, ha, hs, h⟩, ⟨_, _, _, hr', ha', hs', h'⟩ => by
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    exact word_unique apart ha hs ha' hs' h h'
  | .ledger _ _ _ _, _, _, _, h, _ => h.elim
  | .solana _ _ _, _, _, _, h, _ => h.elim

/-- **Two receivers of one chain settle a market at one number**, whichever nodes each was shown, or two of these have one digest. -/
theorem words_agree {N : Raw → Prop} {S : Nat → Nat → Option Nat} {l l' : Shown} (ok : ∀ e ∈ l, Evidence N S e.1.1 e.1.2 e.2)
    (ok' : ∀ e ∈ l', Evidence N S e.1.1 e.1.2 e.2) {r : Rule} {x x' : Nat} (h : r.eval l.view = some x) (h' : r.eval l'.view = some x') :
    (∃ a b, N a ∧ N b ∧ a ≠ b ∧ Osaka.keccak a = Osaka.keccak b) ∨ x = x' := by
  by_cases apart : Apart N
  · exact .inr (shown_agree (evidence_unique apart) ok ok' h h')
  · simp only [Apart, Classical.not_forall] at apart
    obtain ⟨a, b, ha, hb, e, ne⟩ := apart
    exact .inl ⟨a, b, ha, hb, ne, e⟩

theorem be_example : be 4 0x01020304 = [1, 2, 3, 4] := by decide

/-- **A state without accounts reads zero everywhere**: under the root of the empty trie the node `[0x80]` shows any account absent. -/
theorem empty_state_word (account slot : Nat) : storageWord emptyRoot account slot [[0x80]] [] = some 0 := by
  have small : (Trie.hash (be 20 account)).length ≤ 32 := by simp [Trie.hash, Trie.word]
  simp [storageWord, empty_absent small]

/-! ## Agreement from a finite pair of submissions -/

/-- Hash each supplied node once. Equal digests must name the same bytes.
Repeated occurrences of the same trie node are allowed. -/
def checkApart (nodes : List Raw) : Bool :=
  let table := nodes.map fun n => (Osaka.keccak n, n)
  table.all fun a => table.all fun b => a.1 != b.1 || a.2 == b.2

theorem checkApart_iff (nodes : List Raw) :
    checkApart nodes = true ↔ Apart (· ∈ nodes) := by
  simp only [checkApart, List.all_eq_true, List.forall_mem_map, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq, Apart]
  constructor
  · intro ok a b ha hb e
    exact (ok a ha b hb).resolve_left (fun ne => ne e)
  · intro apart a ha b hb
    by_cases e : Osaka.keccak a = Osaka.keccak b
    · exact .inr (apart a b ha hb e)
    · exact .inl e

/-- One claimed reading and the two trie paths offered for it. -/
structure Opening where
  chain : Nat
  account : Nat
  slot : Nat
  height : Nat
  value : Nat
  ap : List Raw
  sp : List Raw

def Opening.nodes (o : Opening) := o.ap ++ o.sp

def Opening.sample (o : Opening) : (Feed × Nat) × Nat :=
  ((.evm o.chain o.account o.slot, o.height), o.value)

/-- Use the receiver's root at this chain and height, including for a zero claim. -/
def Opening.check (S : Nat → Nat → Option Nat) (o : Opening) : Bool :=
  ((S o.chain o.height).bind fun root => storageWord root o.account o.slot o.ap o.sp) == some o.value

theorem Opening.evidence {S : Nat → Nat → Option Nat} {o : Opening}
    (ok : o.check S = true) {N : Raw → Prop} (seen : ∀ n ∈ o.nodes, N n) :
    Evidence N S (.evm o.chain o.account o.slot) o.height o.value := by
  obtain ⟨root, hr, hw⟩ := Option.bind_eq_some_iff.mp (beq_iff_eq.mp ok)
  exact ⟨root, o.ap, o.sp, hr, fun n h => seen n (List.mem_append_left _ h),
    fun n h => seen n (List.mem_append_right _ h), hw⟩

/-- With the two actual bundles available, check their joint node set and
each opening. Neither agreement on a global node set nor evidence for a
caller-chosen list of numbers is an input. -/
theorem checked_words_agree {S : Nat → Nat → Option Nat} {a b : List Opening}
    (checked : (a ++ b).all (Opening.check S) = true)
    (distinct : checkApart ((a ++ b).flatMap Opening.nodes) = true)
    {r : Rule} {v w : Nat}
    (left : r.eval (Shown.view (a.map Opening.sample)) = some v)
    (right : r.eval (Shown.view (b.map Opening.sample)) = some w) : v = w := by
  have ev : ∀ e ∈ (a ++ b).map Opening.sample,
      Evidence (· ∈ (a ++ b).flatMap Opening.nodes) S e.1.1 e.1.2 e.2 := by
    intro e he
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
    exact Opening.evidence (List.all_eq_true.mp checked o ho) fun n hn =>
      List.mem_flatMap.mpr ⟨o, ho, hn⟩
  rw [List.map_append] at ev
  exact shown_agree (evidence_unique ((checkApart_iff _).mp distinct))
    (fun e h => ev e (List.mem_append_left _ h)) (fun e h => ev e (List.mem_append_right _ h)) left right

/-- Two actual zero readings at an empty state share the same node. Changing
the claim to one fails the path check, as does dropping the followed root. -/
theorem checked_empty_state :
    let o : Opening := ⟨1, 7, 4, 12, 0, [[0x80]], []⟩
    let S := fun (_ _ : Nat) => some emptyRoot
    let rule := Rule.path ⟨.evm 1 7 4, .whole ⟨0, 64⟩, ⟨12, 1, 1⟩, .last⟩
    ([o] ++ [o]).all (Opening.check S) = true ∧
    checkApart (([o] ++ [o]).flatMap Opening.nodes) = true ∧
    rule.eval (Shown.view [o.sample]) = some 0 ∧
    Opening.check S { o with value := 1 } = false ∧ o.check (fun _ _ => none) = false := by
  intro o S rule
  refine ⟨?_, ?_, by decide +revert, ?_, rfl⟩
  · simp [o, S, Opening.check, empty_state_word]
  · simp [o, Opening.nodes, checkApart]
  · simp [o, S, Opening.check, empty_state_word]

#assert_std_axioms checkApart_iff Opening.evidence checked_words_agree checked_empty_state

#assert_std_axioms word_unique evidence_unique words_agree be_example empty_state_word

end Dreggference.Evm.MarketEvidence
