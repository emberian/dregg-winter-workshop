-- SPDX-License-Identifier: Apache-2.0 OR MIT
namespace Dreggference.DarkFbaFarkas

structure Order where
  buy : Bool
  tick : Fin 64
  quantity : UInt16
  deriving DecidableEq

def lots (book : List Order) (accept : Order → Bool) : Nat :=
  ((book.filter accept).map fun o => o.quantity.toNat).sum

def supply (book : List Order) (t : Nat) := lots book fun o => !o.buy && o.tick.val ≤ t
def demand (book : List Order) (t : Nat) := lots book fun o => o.buy && t ≤ o.tick.val

def volume (book : List Order) : Nat := (List.range 64).foldl
  (fun best t => max best (min (supply book t) (demand book t))) 0

def dual (book : List Order) : Nat :=
  ((List.range 64).find? fun t => supply book t ≥ demand book (t+1)).getD 64

def payment (book : List Order) := if volume book == 0 then 64 else dual book

/-- Filling one side, with its remaining marginal budget, in input order (instruction 2). -/
def fifo (buy : Bool) (d : Nat) : Nat → List Order → List Nat
  | _, [] => []
  | budget, o :: rest =>
    if o.buy != buy then 0 :: fifo buy d budget rest
    else if o.tick.val == d then
      let take := min budget o.quantity.toNat
      take :: fifo buy d (budget - take) rest
    else
      (if (o.tick.val > d) == buy then o.quantity.toNat else 0) :: fifo buy d budget rest

theorem strict_bid_full (book rest : List Order) (o : Order) (budget : Nat)
    (trades : volume book ≠ 0) (bid : o.buy = true) (itm : o.tick.val > payment book) :
    (fifo true (dual book) budget (o :: rest)).head? = some o.quantity.toNat := by
  simp [payment, trades] at itm
  simp [fifo, bid, Nat.ne_of_gt itm, itm]

theorem marginal_exhausted (d : Nat) (a b : Order) (rest : List Order) (budget : Nat)
    (aa : a.buy = true) (bb : b.buy = true) (atick : a.tick.val = d) (btick : b.tick.val = d)
    (short : budget ≤ a.quantity.toNat) :
    (fifo true d budget (a :: b :: rest))[1]? = some 0 := by
  simp [fifo, aa, bb, atick, btick, Nat.min_eq_left short]

def uneven : List Order := [⟨true,30,10⟩, ⟨true,20,10⟩, ⟨false,10,10⟩]
example : (volume uneven, dual uneven, payment uneven) = (10,20,20) := by decide

end Dreggference.DarkFbaFarkas
