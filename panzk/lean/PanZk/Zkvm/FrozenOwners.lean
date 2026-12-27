-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.FrozenAside
import PanZk.Zkvm.SolanaSquaredPayWord

/-! Single-owner balances and the final split of a native PayWord account.
A house has a separate free balance. Its cells, including escrow, contribute nothing.
A channel has two ids. Only its payee fixes the last word, including a decision to take zero.
The payer can then take the difference even if the payee has lost the receipt. -/
namespace PanZk.Zkvm.FrozenOwners
open SolanaSquared.Book
open PanZk.Bushel.PqSmartWallet (le)
open Dsig.Crypto.PqSequentialBeacon (run turbo)
open FrozenAside (bytes framed)
set_option autoImplicit false

structure House where
  owner : Dg
  programs : List UInt8
  authors : List UInt8
  members : List (List UInt8)
  cells : List (List UInt8)
  free : List (Word × Word)
  posts : List (List UInt8)

def House.key (h : House) := framed "solana-squared.vk.house/v1" [h.programs, le 50 h.owner.nat, h.authors]

def chunk (xs : List (List UInt8)) := le 8 xs.length ++ xs.flatten

def House.cm (h : House) := framed "solana-squared.house/v1"
  [chunk h.members ++ chunk h.cells ++ chunk (h.free.map fun (a,n) => le 8 a.toNat ++ le 8 n.toNat) ++ chunk h.posts]

def House.native (h : House) :=
  (h.free.map fun (a,n) => if a = 0#64 then n.toNat else 0).sum

theorem escrow_stays (h : House) (cells : List (List UInt8)) :
    { h with cells := cells }.native = h.native := rfl

structure Bounty where
  owner : Dg
  terms : Dg
  genesis : List UInt8
  admits : List UInt8
  ratchets : List UInt8

def Bounty.key (b : Bounty) := framed "solana-squared.vk.bounty/v1"
  [bytes b.owner, bytes b.terms, b.genesis, b.admits, b.ratchets]

structure Final where
  terms : SolanaSquaredPayWord.Channel
  state : SolanaSquaredPayWord.State
  tick : Nat
  word : List UInt8

def Final.key (f : Final) := framed "solana-squared.vk.payword/v1" [f.terms.bytes]
def Final.cm (f : Final) := framed "solana-squared.payword/v1" [f.state.bytes]
def Final.due (f : Final) := (f.tick - f.state.settled) * f.terms.price

def Final.Valid (f : Final) (i : Dg) (port : Nat) : Prop :=
  f.terms.asset = 0#64 ∧ f.state.settled ≤ f.tick ∧ f.tick ≤ f.terms.ticks ∧ f.terms.ticks ≤ SolanaSquaredPayWord.maxTicks ∧
    run turbo (turbo (SolanaSquaredPayWord.tagBytes f.terms (le 50 i.nat))) f.word (f.tick - f.state.settled) = f.state.anchor ∧ f.due ≤ port

theorem split_final {f : Final} {i : Dg} {port : Nat} (valid : f.Valid i port) :
    f.due + (port - f.due) = port := Nat.add_sub_of_le valid.2.2.2.2.2

/-- An account with three ticks at two lamports, one already settled. -/
theorem final_example :
    let c : SolanaSquaredPayWord.Channel := ⟨bytes (dgOf 1), bytes (dgOf 2), 0#64, 2, 3, 50, []⟩
    let w := bytes (dgOf 5)
    let a := run turbo (turbo (SolanaSquaredPayWord.tagBytes c (le 50 Dg.zero.nat))) w 1
    let f : Final := ⟨c, ⟨1, a⟩, 2, w⟩
    f.Valid Dg.zero 4 ∧ f.due = 2 ∧ 4 - f.due = 2 := by
  exact ⟨⟨rfl, by decide, by decide, by decide, rfl, by decide⟩, rfl, rfl⟩

theorem free_example :
    let h : House := ⟨dgOf 1, List.replicate 50 0, [], [List.replicate 50 1], [List.replicate 472 3], [(0, 7), (1, 18)], []⟩
    h.native = 7 := by decide

#assert_std_axioms escrow_stays split_final final_example free_example
end PanZk.Zkvm.FrozenOwners
