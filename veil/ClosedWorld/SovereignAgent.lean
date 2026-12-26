-- SPDX-License-Identifier: AGPL-3.0-or-later
import ClosedWorld.Search
import PanZk.Zkvm.SovereignReflex

/-!
# An agent without a key, searched

The rule is `PanZk.Zkvm.SolanaSquared.Sovereign.step` itself, with a mind of three rules or with a brain, among people who write to it, pay into it, cut its letters off, make its episodes, collect and wait, in any order.
A third mind asks for the same call twice in each episode. Keepers made the calls in the order of their numbers, and show their receipts in any order, those that were paid too.
Beside the agent a world has what its account holds, by the legs alone, and what the episode of the present cut came to when it could first be made. What is looked for is a world (`fine`) in which

* the account holds less than the agent says it has;
* the treasury is below the reserve that it began above, or an epoch's spending is over the cap;
* the episode can come out in two ways, or otherwise now than when it could first be made. Of a brain both what it gave is shown and something else;
* a call waits, there is room for its answer, and its receipt is refused;
* one receipt was paid twice.

`planted` are rules with one fault each: whoever cranks takes the last block's draw and not the one after the cut; an episode reads what the treasury has when it is made; a letter's fee is promised to the keeper and
not taken in; nothing keeps an act from the reserve; a receiver takes what is shown of a brain's thought without its proof; an episode is passed over that can still be proved;
no receipt is taken that is older than one that was; and a receipt is taken for any call of the same request. The search has to find a run for each, or it would not find much. The theorems (`episode_output_unique`, `step_held`,
`reserve_never_touched`, `epoch_cap`, `fulfil_iff`, `receipt_pays_once`) are about all runs and every mind.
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
/-- A brain that asks for one call twice, for 2 each. -/
def asker : Digest := 8#400
def request : Digest := 5#400
def asks : List (BitVec 64) :=
  let act := BitVec.ofNat 64 7 :: Brain.ofKey request ++ [2, 0]
  List.replicate 9 0 ++ act ++ act ++ List.replicate 60 0
def thinks (d : Digest) (p : Prompt Reflex) (seed : Digest) : List (BitVec 64) := if d = asker then asks else gives p seed
/-- The receipt of Alice's call for a number, and when she made it: in the order of the numbers. -/
def receipt (a : Ask) : List UInt8 := [.ofNat a.episode, .ofNat a.place]
def madeAt : List UInt8 → Nat
  | [e, p] => 2 * e.toNat + p.toNat + 1
  | _ => 0
/-- With the seeds that receivers use. A proof of a brain's thought is of what it gives. -/
def real : H_ := host terms 9#400 draws (fun d p seed x => (d == brain || d == asker) && x.words == thinks d p seed) fun
  | [e, p] => some ⟨request, ⟨e.toNat, p.toNat⟩, alice, [7]⟩
  | _ => none
/-- What keepers show: nothing, what the brain gave, and what would pay Bob. -/
def showings (H : H_) (s : S) : List (Option Shown) :=
  match s.mind, s.cut with
  | .vk d, some c => match H.beacon (c.slot + 1) with
    | some b => [thinks d (s.asks c) (H.seed (s.asks c) b), [0, 0] ++ List.replicate 7 0 ++ 1 :: Brain.ofKey bob ++ [3, 0]].map fun ws => some ⟨ws, []⟩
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

/-- A receipt is for whichever call of its request waits. -/
def anyNumber (H : H_) : Rule_ := fun slot s m =>
  let call := match m with
    | .fulfil _ r => (H.answers r).bind fun a => (s.dues.find? fun d => d.to == a.request && d.ask.isSome).bind fun d => d.ask.map fun n => { a with ask := n }
    | _ => none
  step (match call with | some a => { H with answers := fun _ => some a } | none => H) terms slot s m

/-- The rule, whether a letter's fee comes into the account, and whether a receipt has to be later than the last that was taken. -/
structure Game where
  host : H_
  rule : Rule_
  taken : Bool := true
  watermark : Bool := false

def sound (H : Host Reflex) : Game := { host := H, rule := step H terms }
/-- Each with the mind that it is a fault for. -/
def planted (H : H_) : List (String × Mind Reflex × Game) :=
  [("the draw is of any later block", mind, { host := H, rule := anyDraw H }), ("the budget is not of the cut", mind, { host := H, rule := liveBudget H }),
    ("a letter's fee is not taken in", mind, { host := H, rule := step H terms, taken := false }), ("no reserve", mind, { host := H, rule := noReserve H }),
    ("a brain's thought is taken without its proof", .vk brain, { host := H, rule := unproved H }), ("an episode is passed over that can be proved", .vk brain, { host := H, rule := early H }),
    ("no receipt is taken that is older than the last", .vk asker, { host := H, rule := step H terms, watermark := true }), ("a receipt is taken for any call of its request", .vk asker, { host := H, rule := anyNumber H })]

/-! ## Worlds -/

/-- What an episode did, whatever else the agent has. -/
abbrev Did := List Nat × Nat × Nat × List Due × List AssetDue × Option Nat

structure World where
  s : S
  slot : Nat
  /-- What the account holds. -/
  port : Int
  /-- What the episode of the cut comes to, since it can be made. -/
  first : Option Did := none
  /-- An episode was passed over at a time when it could be made. -/
  robbed : Bool := false
  /-- The receipts that were paid, the last one first. -/
  paid : List (List UInt8) := []

inductive Act_ where
  | move (m : M)
  | wait

/-- All that the episode can come to now, whatever is shown. -/
def dids (g : Game) (w : World) : List Did :=
  ((showings g.host w.s).filterMap fun x => (g.rule w.slot w.s (.crank x)).map fun t => (t.memory, t.spent, w.s.treasury - t.treasury, t.dues.drop w.s.dues.length, t.assetDues.drop w.s.assetDues.length, t.wakeAt)).eraseDups

def noted (g : Game) (w : World) : World :=
  if w.s.cut.isNone then { w with first := none } else { w with first := w.first.orElse fun _ => (dids g w).head? }

/-- What the game's rule makes of a receipt now. -/
def answered (g : Game) (w : World) (k : Key) (r : List UInt8) : Option S :=
  if g.watermark && w.paid.any fun q => madeAt r ≤ madeAt q then none else g.rule w.slot w.s (.fulfil k r)

def stepW (g : Game) (w : World) : Act_ → Option World
  | .wait => some (noted g { w with slot := w.slot + 1 })
  | .move m =>
    let after : Option S := match m with | .fulfil k r => answered g w k r | _ => g.rule w.slot w.s m
    after.map fun t =>
    let gain := match m with | .mail _ => if g.taken then m.gain g.host terms w.s else 0 | _ => m.gain g.host terms w.s
    noted g { w with
      s := t, port := w.port + gain, robbed := w.robbed || match m with | .pass => !(dids g w).isEmpty | _ => false
      paid := match m with | .fulfil _ r => r :: w.paid | _ => w.paid }

def last : Nat := 9

def moves (H : H_) (w : World) : List Act_ :=
  (if w.slot < last then [.wait] else []) ++
    ([.mail ⟨alice, [1, 3], 1⟩, .mail ⟨bob, [1, 8], 2⟩, .fund 2, .cut, .pass, .collect 0, .lapse 0] ++ (showings H w.s).map .crank ++
      (if w.s.mind = .vk asker then (List.range w.s.episode).flatMap fun e => [.fulfil alice (receipt ⟨e, 0⟩), .fulfil alice (receipt ⟨e, 1⟩)] else []) : List M).map .move

def fine (g : Game) (w : World) : Bool :=
  decide ((w.s.held : Int) ≤ w.port) && decide (terms.reserve ≤ w.s.treasury) && decide (w.s.spent ≤ terms.epochCap) &&
    !w.robbed && ((dids g w).all fun d => (w.first.getD d) == d) &&
    (terms.room ≤ w.s.inbox.length || w.s.calls.all fun a => (answered g w alice (receipt a)).isSome) && decide w.paid.Nodup

/-- With 14 lamports, 4 of which are not the reserve's. -/
def start (m : Mind Reflex) : World := { s := { mind := m, treasury := 14 }, slot := 1, port := 14 }
/-- The one that asks begins with an episode made, so that two calls wait. -/
def begin_ (H : H_) (m : Mind Reflex) : World :=
  if m = .vk asker then
    let made := [.move (.mail ⟨alice, [1, 3], 1⟩), .move .cut, .wait, .wait, .move (.crank (some ⟨asks, []⟩))].foldl (fun w a => w.bind (stepW (sound H) · a)) (some (start m))
    made.getD (start m)
  else start m

-- The search sees only 64-bit fingerprints. Keep those exact, but start the
-- byte fold at the hash of the shared mind instead of copying its encoding
-- through every append in Agent.bytes for every successor.
private def stateHash (s : S) : UInt64 := hash s.bytes

private def mindHash (m : Mind Reflex) : UInt64 :=
  if m = mind then hash mind.bytes
  else if m = .vk brain then hash (Mind.vk (R := Reflex) brain).bytes
  else if m = .vk asker then hash (Mind.vk (R := Reflex) asker).bytes
  else hash m.bytes

private def stateHashFast (s : S) : UInt64 :=
  let fields := [listed w s.memory, w s.episode, listed Letter.bytes s.inbox, maybe Cut.bytes s.cut,
    w s.treasury, w s.epoch, w s.spent, maybe w s.wakeAt, listed Due.bytes s.dues,
    maybe (fun (d, n) => key d ++ w n) s.next, listed AssetVault.bytes s.assetVaults, listed AssetDue.bytes s.assetDues]
  fields.foldl (fun h bs => bs.foldl (fun h b => mixHash h (hash b)) h) (mindHash s.mind)

@[csimp] private theorem stateHash_eq_fast : stateHash = stateHashFast := by
  funext s
  have prefixEq : mindHash s.mind = hash s.mind.bytes := by
    unfold mindHash
    split
    · rename_i h; rw [h]
    split
    · rename_i h; rw [h]
    split
    · rename_i h; rw [h]
    · rfl
  unfold stateHashFast
  rw [prefixEq]
  change s.bytes.foldl (fun h b => mixHash h (hash b)) 7 = _
  simp only [Agent.bytes, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

instance : Hashable World := ⟨fun w => mixHash (stateHash w.s) (mixHash (hash w.slot) (mixHash (hash w.port) (hash (reprStr w.first, w.robbed, w.paid.map fun r => r.map (·.toNat)))))⟩

def tell : Act_ → String
  | .wait => "a block"
  | .move (.mail l) => s!"a letter {l.words} with {l.fee}"
  | .move (.fund n) => s!"{n} for the treasury"
  | .move .cut => "the letters are cut off"
  | .move (.crank none) => "the episode"
  | .move (.crank (some x)) => if x.words.length = 89 then "the episode, with its proof" else "the episode, with something else shown"
  | .move .pass => "the episode is passed over"
  | .move (.fulfil _ r) => s!"the receipt {r} is taken"
  | .move (.collect _) => "a payment is collected"
  | .move (.lapse _) => "a payment goes back"
  | .move (.adopt _) => "another mind"
  | .move (.fundVec ds) => s!"{ds.map fun (a, n) => (a.toNat, n)} for the vaults"
  | .move (.collectAsset _) => "an asset payment is collected"
  | .move (.lapseAsset _) => "an asset payment goes back"

/-- The rule to `depth` moves, which has to be fine, and each planted fault, which has to be found within `faults`. -/
def check (H : Host Reflex) (depth faults : Nat) : IO Unit := do
  unless (begin_ H (.vk asker)).s.calls = [⟨0, 0⟩, ⟨0, 1⟩] do throw (IO.userError "two calls do not wait")
  for (name, m) in [("a reflex", mind), ("a brain", .vk brain), ("a brain that asks for a call twice", .vk asker)] do
    match ← search [begin_ H m] (moves H) (stepW (sound H)) (fine (sound H)) depth with
    | .broken found => throw (IO.userError s!"{name}: the rule is broken by: {", ".intercalate (found.map tell)}")
    | .none_ n all => IO.println s!"{name}: {n} states, {if all then "all there are" else s!"to {depth} moves"}: nothing"
  for (name, m, g) in planted H do
    match ← search [begin_ H m] (moves H) (stepW g) (fine g) faults with
    | .broken found => IO.println s!"{name}: {", ".intercalate (found.map tell)}"
    | .none_ n _ => throw (IO.userError s!"{name}: not found in {n} states")

#eval check quick 5 8

end ClosedWorld.SovereignAgent
