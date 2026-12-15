import Dsig.DarkCoord.OrderLock

namespace AuctionExample
open Dsig.DarkCoord.DarkFbaSound DirectPayout OrderLock

def terms : Terms := ⟨10, 100, 5⟩
def note (key : Nat) (order : FbaOrder) : Note :=
  ⟨key, key + 10, 7, 20, terms, order, lock terms order⟩
def notes : List Note :=
  [note 1 ⟨true, 7, 2⟩, note 2 ⟨true, 5, 3⟩, note 3 ⟨true, 5, 3⟩,
   note 4 ⟨false, 2, 4⟩, note 5 ⟨false, 3, 1⟩]
def book : Book := fun k => notes.find? (fun n => n.key == k)
def batch : Batch := ⟨7, terms, [1, 2, 3, 4, 5]⟩
def cert : DarkFbaCert := ⟨notes.map Note.order, [2, 3, 0, 4, 1], 3, 5, 5⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
example : (settle book 19 batch notes cert).map Prod.snd =
    some [(11,20,40), (12,30,30), (13,0,375), (14,0,460), (15,0,115)] := by
  decide +kernel
example : checkDarkFbaCert {cert with fills := [2, 0, 3, 4, 1]} = false := by
  decide +kernel
example : primalSurplus cert.orders cert.fills = 18 := by decide
end AuctionExample

namespace AuctionRange
open Dsig.DarkCoord.DarkFbaSound DirectPayout OrderLock

def terms : Terms := ⟨1, 2^63, 0⟩
def note (key : Nat) (order : FbaOrder) : Note :=
  ⟨key, key + 10, 8, 20, terms, order, lock terms order⟩
def notes : List Note :=
  [note 1 ⟨true, 0, 1⟩, note 2 ⟨true, 0, 1⟩, note 3 ⟨false, 0, 2⟩]
def book : Book := fun k => notes.find? (fun n => n.key == k)
def batch : Batch := ⟨8, terms, [1, 2, 3]⟩
def cert : DarkFbaCert := ⟨notes.map Note.order, [1, 1, 2], 0, 0, 2⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
example : checkDarkFbaCert cert = true := by decide +kernel
example : payouts batch notes cert = [(11,1,0), (12,1,0), (13,0,2^64)] := by decide
example : (settle book 19 batch notes cert).isSome = false := by decide +kernel
example : ∀ n ∈ notes, (recover book 20 n).isSome = true := by decide +kernel
end AuctionRange
