-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.Root
import PanZk.Zkvm.MarketRule

/-!
# A Solana account as a slot was left, for a market's number

What `solana_squared::market_evidence` takes as evidence of a `Feed.solana` at slot `t`: the image of the account in the change table of the last block that wrote it, and that no
block from there to `t` did. The blocks are those of a chain of banks that the receiver follows (`Root.Chain`, whose last bank hash a certificate finalizes): of each it holds the table
that the bank step commits to, whose records are `Root.Block`'s.

* `left_unique`: at one slot of one chain an account was left one way, or the BLAKE3 compressions made for the images collide.
* `left_extends`: later blocks change nothing of it. So a receiver that follows the chain further comes to the same.
* `accounts_agree`: two receivers of one chain never come to two numbers by a rule on Solana accounts, or a collision is at hand.
* `silence_after`: what is shown of each block since is just that the address is none of its table's keys.

An account that a block closes leaves no record there: its last bytes stand (`closing_leaves_no_record`).
-/

namespace Solana.MarketAccount

open Solana.Root (Root Block Shape rootOf)
open PanZk.Solana.Blake3 (compChain rootOutputInputs)
open PanZk.Zkvm.SolanaSquared.MarketRule (Feed Shown Rule shown_agree)

set_option autoImplicit false

abbrev Bytes := List UInt8

/-- Slots and what their banks changed, in order. A slot without a block is not there. -/
abbrev History := List (Nat × Block)

/-- The block leaves the account at `a` with the record `r`. -/
def Wrote (b : Block) (a : Bytes) (r : Root) : Prop := r ∈ b.delta.post ∧ r.key = a

/-- The record at `a` as slot `t` was left: of the last block up to `t` that wrote one. -/
def Left (h : History) (t : Nat) (a : Bytes) (r : Root) : Prop :=
  ∃ (i s : Nat) (b : Block), h[i]? = some (s, b) ∧ s ≤ t ∧ Wrote b a r ∧
    ∀ (j s' : Nat) (b' : Block), i < j → h[j]? = some (s', b') → s' ≤ t → ∀ r', ¬ Wrote b' a r'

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

/-- **One slot left the account one way.** -/
theorem left_record_unique {h : History} (sh : ∀ e ∈ h, Shape e.2.delta) {t : Nat} {a : Bytes} {r r' : Root} (l : Left h t a r) (l' : Left h t a r') : r = r' := by
  obtain ⟨i, s, b, hi, hs, w, no⟩ := l
  obtain ⟨i', s', b', hi', hs', w', no'⟩ := l'
  rcases Nat.lt_trichotomy i i' with lt | rfl | lt
  · exact absurd w' (no i' s' b' lt hi' hs' r')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hi.symm.trans hi'))
    exact wrote_unique (sh _ (List.mem_of_getElem? hi)) w w'
  · exact absurd w (no' i s b lt hi hs r)

/-- What was hashed for an image was hashed twice to one end with another. -/
def Collides (img img' : Bytes) : Prop := Dsig.CollisionIn compChain (rootOutputInputs img ++ rootOutputInputs img')

/-- The images shown are among `I`, and no two of them collide. -/
def Apart (I : Bytes → Prop) : Prop := ∀ x y, I x → I y → ¬ Collides x y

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
    (silent : ∀ j s' b', i < j → h[j]? = some (s', b') → s' ≤ t → a ∉ b'.delta.post.map Root.key) : Left h t a r :=
  ⟨i, s, b, hi, hs, w, fun j s' b' lt e le r' w' => silent j s' b' lt e le (List.mem_map.2 ⟨r', w'.1, w'.2⟩)⟩

/-- A block that takes an account's record away and puts none there says nothing of what it is left with. -/
theorem closing_leaves_no_record {b : Block} {a : Bytes} (closed : a ∉ b.delta.post.map Root.key) : ∀ r, ¬ Wrote b a r :=
  fun r w => closed (List.mem_map.2 ⟨r, w.1, w.2⟩)

/-! ## The number -/

/-- A number of bytes, the lowest first. -/
def le : Bytes → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * le l

/-- An account's image is `lamports ‖ data ‖ executable ‖ owner ‖ address` (SIMD-0215): 32 bytes of its data. -/
def dataAt (img : Bytes) (offset : Nat) : Option Nat :=
  if offset + 32 + 73 ≤ img.length then some (le ((img.drop (8 + offset)).take 32)) else none

/-- Evidence of a feed at a slot, by the chains `C` that a receiver follows, each by the number of its genesis hash. It has no slot that `C` does not reach. -/
def Evidence (I : Bytes → Prop) (C : Nat → History) (tip : Nat → Nat) : Feed → Nat → Nat → Prop
  | .solana chain address offset, t, n => ∃ a img, t ≤ tip chain ∧ le a = address ∧ a.length = 32 ∧ I img ∧ img.length < 2 ^ 64 ∧ Left (C chain) t a (rootOf img) ∧ dataAt img offset = some n
  | _, _, _ => False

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

theorem evidence_unique {I : Bytes → Prop} (apart : Apart I) {C : Nat → History} {tip : Nat → Nat} (sh : ∀ c, ∀ e ∈ C c, Shape e.2.delta) :
    ∀ (f : Feed) (t x y : Nat), Evidence I C tip f t x → Evidence I C tip f t y → x = y
  | .solana c _ _, _, _, _, ⟨a, img, _, ha, la, hi, hl, l, d⟩, ⟨a', img', _, ha', la', hi', hl', l', d'⟩ => by
    obtain rfl := le_inj (la.trans la'.symm) (ha.trans ha'.symm)
    rcases left_unique (sh c) hl hl' l l' with rfl | col
    · exact Option.some.inj (d.symm.trans d')
    · exact absurd col (apart _ _ hi hi')
  | .ledger _ _ _ _, _, _, _, h, _ => h.elim
  | .evm _ _ _, _, _, _, h, _ => h.elim

/-- **Two receivers of one chain settle a market at one number**, whichever images each was shown, or the hashes made of two of these collide. -/
theorem accounts_agree {I : Bytes → Prop} {C : Nat → History} {tip : Nat → Nat} (sh : ∀ c, ∀ e ∈ C c, Shape e.2.delta) {l l' : Shown}
    (ok : ∀ e ∈ l, Evidence I C tip e.1.1 e.1.2 e.2) (ok' : ∀ e ∈ l', Evidence I C tip e.1.1 e.1.2 e.2) {r : Rule} {x x' : Nat}
    (h : r.eval l.view = some x) (h' : r.eval l'.view = some x') : (∃ i j, I i ∧ I j ∧ Collides i j) ∨ x = x' := by
  by_cases apart : Apart I
  · exact .inr (shown_agree (evidence_unique apart sh) ok ok' h h')
  · simp only [Apart, Classical.not_forall, Classical.not_not] at apart
    obtain ⟨i, j, hi, hj, c⟩ := apart
    exact .inl ⟨i, j, hi, hj, c⟩

/-- Where the first word of an image's data is: after its lamports. -/
theorem data_example : dataAt ([9, 0, 0, 0, 0, 0, 0, 0] ++ (7 :: List.replicate 31 0) ++ List.replicate 65 1) 0 = some 7 ∧
    dataAt ([9, 0, 0, 0, 0, 0, 0, 0] ++ (7 :: List.replicate 31 0) ++ List.replicate 65 1) 1 = none := by decide

#assert_std_axioms wrote_unique left_record_unique left_unique left_extends silence_after closing_leaves_no_record evidence_unique accounts_agree data_example

end Solana.MarketAccount
