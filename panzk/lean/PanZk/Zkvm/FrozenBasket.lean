-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.FrozenAside
import PanZk.Zkvm.BasketMarket

/-! The deposit id is the trie key. An unresolved order has no leaf in this trie.
A passed buyer gets its native collateral, a resolved order only the native part of what is owed. -/
namespace PanZk.Zkvm.FrozenBasket
open SolanaSquared.Book SolanaSquared.BasketMarket
open PanZk.Bushel.PqSmartWallet (le)
open FrozenAside (bytes framed)

set_option autoImplicit false

structure Leaf where
  owner : Dg
  tag : Dg
  salt : BitVec 192
  batch : Word
  asset : Word
  span : Word
  quantity : Word
  passed : Bool
  owed : List (Word × Word)

def Leaf.out (e : Leaf) : Nat :=
  if e.passed then (if e.asset = 0#64 ∧ e.span = 1#64 then e.quantity.toNat else 0)
  else (e.owed.map fun (a, n) => if a = 0#64 then n.toNat else 0).sum

def Leaf.encode (e : Leaf) : List UInt8 :=
  bytes e.owner ++ bytes e.tag ++ le 24 e.salt.toNat ++
    [e.batch.toNat, e.asset.toNat, e.span.toNat, e.quantity.toNat, if e.passed then 1 else 2, e.owed.length].flatMap (le 8) ++
    e.owed.flatMap fun (a, n) => le 8 a.toNat ++ le 8 n.toNat

def key (market : Dg) (roster : List UInt8) :=
  framed "solana-squared.vk.basket-market/v1" [bytes market, roster]

def commitment (waiting : List UInt8) (id : Dg) (e : Leaf) (path : List Dg) :=
  framed "solana-squared.basket-market/v1" [waiting ++ bytes (FrozenAside.root id e.encode path)]

/-- Omitting the unresolved entries cannot increase the total of the claims. -/
def ready (m : Market) : List Entry → Int
  | [] => 0
  | .waiting _ :: rest => ready m rest
  | .passed d :: rest => own d 0 + ready m rest
  | .filled d x p g :: rest => owed m d.order x p g 0 + ready m rest

theorem covered {m : Market} {s : State} (run : Runs m .empty s) : ready m s.entries ≤ s.port 0 := by
  rw [port_is_claims run]
  have good := (run.sound (empty_sound m)).good
  generalize s.entries = es at good ⊢
  induction es with
  | nil => exact Int.le_refl _
  | cons e es ih =>
    have h := ih fun q h => good q (List.mem_cons_of_mem _ h)
    have k := claim_nonneg (good e List.mem_cons_self) 0
    cases e <;> simp only [claims, ready, Entry.claim] at * <;> omega

theorem example_payouts :
    let e : Leaf := ⟨dgOf 7, dgOf 2, 0, 3, 0, 1, 19, true, []⟩
    e.out = 19 ∧ { e with passed := false, owed := [(7, 6), (0, 4)] }.out = 4 ∧ { e with asset := 7 }.out = 0 := by decide

#assert_std_axioms covered example_payouts
end PanZk.Zkvm.FrozenBasket
