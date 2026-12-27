-- SPDX-License-Identifier: AGPL-3.0-or-later
import ClosedWorld.Search
import PanZk.Zkvm.SolanaSquaredL2

/-!
# The ledger, searched

`PanZk.Zkvm.SolanaSquared.apply`, the kernel, from an empty ledger, under everything that three parties can do in a small world of addresses, keys and deposits. A party has a Solana address and a key.
What is looked for is an address of one party from which another took something, or at which another's key is.

`Party` is what evidence and proofs are made of here: who made it. The verifiers accept what that party can prove: a leg under its own key, a consent of its own key, a run in which nobody's lamports but
its own fell (a transfer that it signed).
-/

namespace ClosedWorld.Ledger
open PanZk.Zkvm.SolanaSquared Veil Veil.ModelChecker

set_option autoImplicit false

abbrev Party := Fin 2

/-- The Solana address of a party, whose signatures the runtime asks for there. -/
def home (p : Party) : Key := .ofNat _ (1 + p.val)
def keyOf (p : Party) : Digest := .ofNat _ (100 + p.val)
def owner (vk : Digest) : Option Party := if vk = keyOf 0 then some 0 else if vk = keyOf 1 then some 1 else none

/-- The address of an account that is made of a key (`Config.home`): no two are one. -/
def made (vk : Digest) (floor : Option Digest) (c : Digest) (n : Nat) : Key := .ofNat _ (10000 + 1000 * vk.toNat + 100 * (floor.getD 0#400).toNat + 10 * c.toNat + n)
/-- The first account that a party would make. -/
def first (p : Party) : Key := made (keyOf p) none 0#400 0

/-- Whose an address is: a Solana address is the party's who signs there, and the address of a key's account the key's. -/
def holder (k : Key) : Option Party := if k = home 0 ∨ k = first 0 then some 0 else if k = home 1 ∨ k = first 1 then some 1 else none

def lamports (a : Option Account) : Int := net (heldBy a) native

def be : Backend Party where
  builtin st p := (st.before.zip st.after).all fun (b, a) => decide (lamports b.2 ≤ lamports (some a.2)) || holder a.1 == some p
  bytecode _ _ := false
  leg vk _ p := owner vk == some p
  handover vk _ _ _ _ p := owner vk == some p
  floor _ _ _ := true

/-- Transfers by number: from, to. -/
def places : List Key := [home 0, home 1, first 0, first 1]
def transferOf (n : Nat) : Option (Key × Key) := (places.flatMap fun x => (places.filter (· != x)).map (x, ·))[n]?

def cfg : Config where
  bridged a := a == native
  assetOf _ := 7#64
  deposits := [⟨native, 2, home 0, none, none, none⟩, ⟨native, 2, first 0, none, none, none⟩, ⟨native, 1, home 1, none, none, none⟩]
  empty := 0#400
  home := made
  names tx := if tx.toNat < 200 then (transferOf (tx.toNat / 10)).map fun (x, y) => [x, y] else some ((places[tx.toNat % 10]?).toList)
  handoverTx k n vk := .ofNat _ (1000 + k.toNat * 1000 + n * 10 + vk.toNat)

/-- The ledger, and whether an address was ever wronged. -/
structure World where
  s : L2State
  wronged : Bool
  deriving DecidableEq

/-- Who acts: the maker of the evidence. The rest is anybody's. -/
def by_ : Action Party → Option Party
  | .exec e => match e.evidence, e.legs with
    | _, g :: _ => some g.proof
    | .builtin p, _ => some p
    | _, _ => none
  | .upgrade _ _ _ p _ => some p
  | _ => none

def keyAt (s : L2State) (k : Key) : Option Digest := match get k s.accounts with
  | some (.vk v) => some v.vk
  | _ => none

/-- What is done to the address `k` by an action that is not its holder's: it has less, or the key of somebody else is there that was not. -/
def wrongs (s s' : L2State) (a : Action Party) (k : Key) : Bool :=
  by_ a != holder k && (decide (lamports (get k s'.accounts) < lamports (get k s.accounts)) || (keyAt s' k != keyAt s k && ((keyAt s' k).bind owner) != holder k))

/-- **The step is the kernel's.** -/
def step (w : World) (a : Action Party) : Option World := (apply cfg be w.s a).map fun s' => ⟨s', w.wronged || places.any (wrongs w.s s' a)⟩

def moves (w : World) : List (Action Party) :=
  let parties : List Party := [0, 1]
  let pays := (List.range 12).flatMap fun n => parties.filterMap fun p => (transferOf n).bind fun (x, y) =>
    match get x w.s.accounts, get y w.s.accounts with
    | some (.svm a t d), some (.svm b u e) => if a = 0 then none else some <| .exec ⟨.ofNat _ (10 * n + p.val), [(x, .svm (a - 1) t d), (y, .svm (b + 1) u e)], .builtin p, [], [], 0⟩
    | some (.svm a t d), none => if a = 0 then none else some <| .exec ⟨.ofNat _ (10 * n + p.val), [(x, .svm (a - 1) t d), (y, .svm 1 none cfg.empty)], .builtin p, [], [], 0⟩
    | _, _ => none
  let leaves := places.zipIdx.flatMap fun (k, i) => parties.map fun p => .exec ⟨.ofNat _ (200 + 100 * p.val + i), [], .builtin p, [⟨k, 7#400, [⟨native, -1#64⟩], p, 0⟩], [(native, 1)], 0⟩
  let registers := (parties.map keyOf).filterMap fun vk => if w.s.registry.contains vk then none else some (.register vk)
  let creates := parties.map fun p => .create (keyOf p) none 0#400 0 p
  let upgrades := places.flatMap fun k => parties.flatMap fun p => parties.map fun q => .upgrade k (keyOf q) 0 p p
  .deposit :: pays ++ leaves ++ registers ++ creates ++ upgrades

def start : World := ⟨⟨[], [], [], 0, 0, [], 0, 0⟩, false⟩

/-! ## The search -/

deriving instance Hashable for PanZk.Zkvm.SolanaSquared.VkAccount, PanZk.Zkvm.SolanaSquared.Account, PanZk.Zkvm.SolanaSquared.L2State
instance : Hashable World := ⟨fun w => mixHash (hash w.s) (hash w.wronged)⟩

def name (k : Key) : String := if k = home 0 then "alice" else if k = home 1 then "mallory" else if k = first 0 then "alice's first account" else if k = first 1 then "mallory's first account" else toString k.toNat
def say (vk : Digest) : String := if vk = keyOf 0 then "alice's key" else if vk = keyOf 1 then "mallory's key" else toString vk.toNat

def tell : Action Party → String
  | .exec e => match e.writes, e.legs with
    | [(x, _), (y, _)], _ => s!"{name x} pays {name y}, signed by {maker e.evidence}"
    | _, g :: _ => s!"a leg of the account at {name g.key} pays out, proved by {name (home g.proof)}"
    | _, _ => "nothing"
  | .register vk => s!"{say vk} is registered"
  | .create vk f c n _ => s!"an account of {say vk} is made, at {name (made vk f c n)}"
  | .upgrade k vk _ p _ => s!"the account at {name k} gets {say vk}, agreed by {name (home p)}"
  | .deposit => "the next deposit is taken in"
  | .refund _ => "a deposit goes back"
  | .tick => "a slot"
  | .draw n => s!"{n} lamports of fees are drawn"
where
  maker : Evidence Party → String
    | .builtin p | .bytecode p | .ordered p => name (home p)

end ClosedWorld.Ledger
