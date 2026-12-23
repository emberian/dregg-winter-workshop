-- SPDX-License-Identifier: AGPL-3.0-or-later
import ClosedWorld.Search
import PanZk.Zkvm.SovereignReflex

/-!
# An agent without a key, searched

The rule is `PanZk.Zkvm.SolanaSquared.Sovereign.step` itself, with a mind of three rules or with a brain, among people who write to it, pay into it, cut its letters off, make its episodes, collect and wait, in any order.
Beside the agent a world has what its account holds, by the legs alone, and what the episode of the present cut came to when it could first be made. What is looked for is a world (`fine`) in which

* the account holds less than the agent says it has;
* the treasury is below the reserve that it began above, or an epoch's spending is over the cap;
* the episode can come out in two ways, or otherwise now than when it could first be made. Of a brain both what it gave is shown and something else.

`planted` are rules with one fault each: whoever cranks takes the last block's draw and not the one after the cut; an episode reads what the treasury has when it is made; a letter's fee is promised to the keeper and
not taken in; nothing keeps an act from the reserve; a receiver takes what is shown of a brain's thought without its proof; and an episode is passed over that can still be proved. The search has to find a run for each, or it would not find much. The theorems (`episode_output_unique`, `step_held`, `reserve_is_kept`, `epoch_cap`) are about all runs and every mind.
-/

namespace ClosedWorld.SovereignAgent
open PanZk.Zkvm.SolanaSquared (Digest Key)
open PanZk.Zkvm.SolanaSquared.Sovereign

set_option autoImplicit false

abbrev S := Agent Reflex
abbrev M := Move Reflex
abbrev H_ := Host Reflex
abbrev Rule_ := Nat → S → M → Option S

def terms : Terms := { least := 1, reserve := 10, epochCap := 9, epochSlots := 8, bounty := 1, room := 2, words := 2, lapse := 3, delay := 2 }
def alice : Key := 1#400
def bob : Key := 2#400
/-- A letter with a 1 is paid what it asks, half of the time, and has the agent wake up; else Bob gets a letter. At a wakeup Alice is paid. -/
def mind : Mind Reflex := .reflex
  [⟨some 1, 128, 3, [.pay .sender (.word 1), .wake 1]⟩, ⟨some 1, 256, 3, [.write (.lit bob) [7] (.lit 1)]⟩, ⟨none, 256, 2, [.pay (.lit alice) (.lit 2)]⟩]

def draws (t : Nat) : Option Digest := some (BitVec.ofNat 400 t)
/-- A brain that pays the first letter what it asks, half of the time. -/
def brain : Digest := 7#400
def gives (p : Prompt Reflex) (seed : Digest) : List (BitVec 64) :=
  let l := p.cut.letters.head?.getD ⟨0, [], 0⟩
  let act := if seed.toNat % 2 = 0 then BitVec.ofNat 64 1 :: Brain.ofKey l.sender ++ [BitVec.ofNat 64 (l.words.getD 1 0), 0] else List.replicate 10 0
  [1, BitVec.ofNat 64 p.episode] ++ List.replicate 7 0 ++ act ++ List.replicate 70 0
/-- With the seeds that receivers use. A proof of a brain's thought is of what it gives. -/
def real : H_ := host terms 9#400 draws fun d p seed x => d == brain && x.words == gives p seed
/-- What keepers show: nothing, what the brain gave, and what would pay Bob. -/
def showings (H : H_) (s : S) : List (Option Shown) :=
  match s.mind, s.cut with
  | .vk _, some c => match H.beacon (c.slot + 1) with
    | some b => [gives (s.asks c) (H.seed (s.asks c) b), [0, 0] ++ List.replicate 7 0 ++ 1 :: Brain.ofKey bob ++ [3, 0]].map fun ws => some ⟨ws, []⟩
    | none => []
  | _, _ => [none]
/-- With seeds that take less time. -/
def quick : H_ := { real with seed := fun p b => BitVec.ofNat 400 (mixHash (hash p.bytes) (hash (key b))).toNat }

/-! ## Rules with a fault -/

/-- Whoever cranks takes the draw of the last block there is. -/
def anyDraw (H : Host Reflex) : Rule_ := fun slot s m =>
  step { H with beacon := fun _ => H.beacon (slot - 1) } terms slot s m
/-- The episode spends out of what there is when it is made. -/
def liveBudget (H : Host Reflex) : Rule_ := fun slot s m =>
  match m with
  | .crank _ => step H terms slot { s with cut := s.cut.map fun c => { c with budget := s.treasury } } m
  | _ => step H terms slot s m
/-- Nobody checks a proof. -/
def unproved (H : H_) : Rule_ := fun slot s m => step { H with verify := fun _ _ _ _ => true } terms slot s m
/-- An episode of a brain can be passed over from the beginning. -/
def early (H : H_) : Rule_ := fun slot s m =>
  match m, s.cut with
  | .pass, some c => some (s.passed c)
  | _, _ => step H terms slot s m
/-- Nothing keeps an act from the reserve. -/
def noReserve (H : Host Reflex) : Rule_ := fun slot s m => step H { terms with reserve := 0 } slot s m

/-- The rule, and whether a letter's fee comes into the account. -/
structure Game where
  host : H_
  rule : Rule_
  taken : Bool := true

def sound (H : Host Reflex) : Game := { host := H, rule := step H terms }
/-- Each with the mind that it is a fault for. -/
def planted (H : H_) : List (String × Mind Reflex × Game) :=
  [("the draw is of any later block", mind, { host := H, rule := anyDraw H }), ("the budget is not of the cut", mind, { host := H, rule := liveBudget H }),
    ("a letter's fee is not taken in", mind, { host := H, rule := step H terms, taken := false }), ("no reserve", mind, { host := H, rule := noReserve H }),
    ("a brain's thought is taken without its proof", .vk brain, { host := H, rule := unproved H }), ("an episode is passed over that can be proved", .vk brain, { host := H, rule := early H })]

/-! ## Worlds -/

/-- What an episode did, whatever else the agent has. -/
abbrev Did := List Nat × Nat × Nat × List Due × Option Nat

structure World where
  s : S
  slot : Nat
  /-- What the account holds. -/
  port : Int
  /-- What the episode of the cut comes to, since it can be made. -/
  first : Option Did := none
  /-- An episode was passed over at a time when it could be made. -/
  robbed : Bool := false

inductive Act_ where
  | move (m : M)
  | wait

/-- All that the episode can come to now, whatever is shown. -/
def dids (g : Game) (w : World) : List Did :=
  ((showings g.host w.s).filterMap fun x => (g.rule w.slot w.s (.crank x)).map fun t => (t.memory, t.spent, w.s.treasury - t.treasury, t.dues.drop w.s.dues.length, t.wakeAt)).eraseDups

def noted (g : Game) (w : World) : World :=
  if w.s.cut.isNone then { w with first := none } else { w with first := w.first.orElse fun _ => (dids g w).head? }

def stepW (g : Game) (w : World) : Act_ → Option World
  | .wait => some (noted g { w with slot := w.slot + 1 })
  | .move m => (g.rule w.slot w.s m).map fun t =>
    let gain := match m with | .mail _ => if g.taken then m.gain terms w.s else 0 | _ => m.gain terms w.s
    noted g { w with s := t, port := w.port + gain, robbed := w.robbed || match m with | .pass => !(dids g w).isEmpty | _ => false }

def last : Nat := 9

def moves (H : H_) (w : World) : List Act_ :=
  (if w.slot < last then [.wait] else []) ++
    ([.mail ⟨alice, [1, 3], 1⟩, .mail ⟨bob, [1, 8], 2⟩, .fund 2, .cut, .pass, .collect 0, .lapse 0] ++ (showings H w.s).map .crank : List M).map .move

def fine (g : Game) (w : World) : Bool :=
  decide ((w.s.held : Int) ≤ w.port) && decide (terms.reserve ≤ w.s.treasury) && decide (w.s.spent ≤ terms.epochCap) &&
    !w.robbed && (dids g w).all fun d => (w.first.getD d) == d

/-- With 14 lamports, 4 of which are not the reserve's. -/
def start (m : Mind Reflex) : World := { s := { mind := m, treasury := 14 }, slot := 1, port := 14 }

instance : Hashable World := ⟨fun w => mixHash (hash w.s.bytes) (mixHash (hash w.slot) (mixHash (hash w.port) (hash (reprStr w.first, w.robbed))))⟩

def tell : Act_ → String
  | .wait => "a block"
  | .move (.mail l) => s!"a letter {l.words} with {l.fee}"
  | .move (.fund n) => s!"{n} for the treasury"
  | .move .cut => "the letters are cut off"
  | .move (.crank none) => "the episode"
  | .move (.crank (some x)) => if x.words.length = 89 then "the episode, with its proof" else "the episode, with something else shown"
  | .move .pass => "the episode is passed over"
  | .move (.fulfil ..) => "a call is answered"
  | .move (.collect _) => "a payment is collected"
  | .move (.lapse _) => "a payment goes back"
  | .move (.adopt _) => "another mind"

/-- The rule to `depth` moves, which has to be fine, and each planted fault, which has to be found within `faults`. -/
def check (H : Host Reflex) (depth faults : Nat) : IO Unit := do
  for (name, m) in [("a reflex", mind), ("a brain", .vk brain)] do
    match ← search [start m] (moves H) (stepW (sound H)) (fine (sound H)) depth with
    | .broken found => throw (IO.userError s!"{name}: the rule is broken by: {", ".intercalate (found.map tell)}")
    | .none_ n all => IO.println s!"{name}: {n} states, {if all then "all there are" else s!"to {depth} moves"}: nothing"
  for (name, m, g) in planted H do
    match ← search [start m] (moves H) (stepW g) (fine g) faults with
    | .broken found => IO.println s!"{name}: {", ".intercalate (found.map tell)}"
    | .none_ n _ => throw (IO.userError s!"{name}: not found in {n} states")

#eval check quick 5 8

end ClosedWorld.SovereignAgent
