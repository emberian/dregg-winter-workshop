-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Authmesh.Decision
import PanZk.Bushel.GuardedWallet
import PanZk.Zkvm.SovereignMind

/-!
# The minds that every receiver runs itself, and the bytes of an agent

`Reflex` is a mind small enough to be in the agent's state: rules, each for the letters whose first word is its tag, or for the agent's own wakeups. A rule may fire so many times in the agent's life, which it counts
in the memory, and by so many chances of 256, which it draws from the episode's seed. A draw is of the letter's place, so what one letter gets does not hang on the others' words.

The receivers' `spend64`, which is linked from Lean, is `SpendOk` (`admits_eq_spend64`), and what it admits is a charge on Authmesh's meter on the agent's own grant (`spend_debits_epoch_grant`).

`host` is what is around such an agent in a ledger: digests of the bytes of a prompt and of a mind. `Agent.bytes` is what a commitment is of. `panzk_zkvm::solana_squared::agent` has the same functions, and the
`#guard`s at the end are in its tests too: a run of two letters, an episode with a payment, a letter, a promise and a change of mind in it, and then a brain's episodes, one of them a call that is answered and one
that nobody proves, and then calls that are answered in another order than they were asked, digest by digest; then payments of another asset under its own cap and reserve, and a brain's thought whose acts take
more than one place.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign

open PanZk.Bushel.PqSmartWallet (Bytes le)
open PanZk.Bushel.GuardedWallet (digest50 num)

set_option autoImplicit false

/-! ## The linked decision -/

/-- What an act costs is a charge on Authmesh's meter: the agent is the holder of its own grant of `cap` lamports an epoch, of which `spent` are used. -/
theorem spend_debits_epoch_grant (spent n cap budget reserve : UInt64) (pos : 0 < n.toNat)
    (ok : spend64 spent n cap budget reserve = 0) :
    PanZk.Authmesh.Decision.debit64 cap spent n ≠ 0 ∧ PanZk.Authmesh.Decision.debit64 cap spent n = spentAfter64 spent n := by
  have h := (spend64_iff spent n cap budget reserve).mp ok
  have ne := (PanZk.Authmesh.Decision.debit64_ne_zero_iff cap spent n).mpr ⟨pos, h.1⟩
  refine ⟨ne, UInt64.toNat_inj.mp ?_⟩
  rw [PanZk.Authmesh.Decision.debit64_toNat ne, (spend64_after ok).1]

/-- On the words that a program has, an act with a cost is admitted when the linked `spend64` says so. -/
theorem admits_eq_spend64 (T : Terms) (p : Purse) (a : Act) (spent n cap budget reserve : UInt64) (cost : a.cost = some n.toNat)
    (hs : p.spent = spent.toNat) (hb : p.budget = budget.toNat) (hc : T.epochCap = cap.toNat) (hr : T.reserve = reserve.toNat) :
    p.admits T a = (decide (0 < n.toNat) && spend64 spent n cap budget reserve == 0 && decide (0 < p.places)) := by
  have iff : spend64 spent n cap budget reserve = 0 ↔ SpendOk spent.toNat n.toNat cap.toNat budget.toNat reserve.toNat :=
    spend64_iff spent n cap budget reserve
  rw [(Purse.admits_of_cost_some T p a n.toNat cost).1, Bool.eq_iff_iff]
  simp only [hs, hb, hc, hr, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, iff, and_assoc]

/-! ## Reflexes -/

/-- An amount: as it is, or the word of the letter at a place (none: `0`, which nothing pays). -/
inductive Amount where
  | lit (n : Nat)
  | word (k : Nat)
  deriving DecidableEq, Repr, Hashable

inductive Whom where
  /-- Whoever wrote the letter; nobody at a wakeup. -/
  | sender
  | lit (k : Key)
  deriving DecidableEq, Repr

inductive Does where
  | pay (to : Whom) (n : Amount)
  | send (to : Whom) (n : Amount)
  | write (to : Whom) (words : List Nat) (fee : Amount)
  | wake (after : Nat)
  | become (mind : Digest)
  | soon (hdr : PanZk.Bushel.Soonvar.SoonPortHeader)
  | ask (request : Digest) (n : Amount)
  | payVec (to : Whom) (deltas : List (Asset × Amount))
  deriving DecidableEq, Repr

structure Rule where
  /-- The first word of the letters that it is for; `none`: wakeups. -/
  tag : Option Nat
  /-- Chances of 256. -/
  odds : Nat
  /-- How often it fires, at most. -/
  times : Nat
  does : List Does
  deriving DecidableEq, Repr

abbrev Reflex := List Rule

def Amount.of (l : Option Letter) : Amount → Nat
  | .lit n => n
  | .word k => ((l.bind fun l => l.words[k]?)).getD 0

def Whom.of (l : Option Letter) : Whom → Option Key
  | .sender => l.map (·.sender)
  | .lit k => some k

def Does.act (l : Option Letter) : Does → Option Act
  | .pay to n => (to.of l).map (.pay · (n.of l))
  | .send to n => (to.of l).map (.send · (n.of l))
  | .write to ws n => (to.of l).map (.write · ws (n.of l))
  | .wake k => some (.wake k)
  | .become d => some (.become d)
  | .soon hdr => some (.soon hdr)
  | .ask d n => some (.ask d (n.of l))
  | .payVec to ds => (to.of l).map fun k => .payVec k (ds.map fun (a, amt) => (a, amt.of l))

/-- The draw for the thing at place `i`: a byte of the seed. An agent with room for more than 49 letters draws the same for two of them. -/
def draw (seed : Digest) (i : Nat) : Nat := seed.toNat / 256 ^ (i % 50) % 256

def fired (memory : List Nat) (j : Nat) : Nat := memory[j]?.getD 0

def Rule.fires (memory : List Nat) (l : Option Letter) (luck : Nat) (j : Nat) (r : Rule) : Bool :=
  r.tag == (l.map fun l => l.words[0]?.getD 0) && fired memory j < r.times && luck < r.odds

/-- One more in the count of rule `j`. -/
def count (memory : List Nat) (j : Nat) : List Nat :=
  (memory ++ List.replicate (j + 1 - memory.length) 0).set j (fired memory j + 1)

/-- The first rule that is for the thing at place `i` and fires. -/
def Reflex.meets (r : Reflex) (seed : Digest) (memory : List Nat) (i : Nat) (l : Option Letter) : List Nat × List Act :=
  match r.zipIdx.find? fun (x, j) => x.fires memory l (draw seed i) j with
  | none => (memory, [])
  | some (x, j) => (count memory j, x.does.filterMap (·.act l))

def Reflex.all (r : Reflex) (seed : Digest) : List Nat → List (Option Letter × Nat) → List Nat × List Act
  | memory, [] => (memory, [])
  | memory, (l, i) :: rest =>
    let (m, as) := r.meets seed memory i l
    let (m', bs) := r.all seed m rest
    (m', as ++ bs)

/-- The letters in their order, and then the wakeup. -/
def Cut.met (c : Cut) : List (Option Letter × Nat) := (c.letters.map some ++ if c.woke then [none] else []).zipIdx

def Reflex.think (r : Reflex) (p : Prompt Reflex) (seed : Digest) : Thought :=
  let (memory, acts) := r.all seed p.memory p.cut.met
  ⟨memory, acts⟩

/-! ## Bytes -/

def w (n : Nat) : Bytes := le 8 n
def key (k : BitVec 400) : Bytes := le 50 k.toNat
def listed {α : Type} (f : α → Bytes) (l : List α) : Bytes := w l.length ++ l.flatMap f
def maybe {α : Type} (f : α → Bytes) : Option α → Bytes
  | none => w 0
  | some a => w 1 ++ f a

/-- Amounts of assets: the asset and the amount of each. -/
def amounts (l : List (Asset × Nat)) : Bytes := listed (fun (a, n) => w a.toNat ++ w n) l

def AssetCap.bytes (c : AssetCap) : Bytes := w c.asset.toNat ++ w c.reserve ++ w c.epochCap
def AssetVault.bytes (v : AssetVault) : Bytes := w v.asset.toNat ++ w v.treasury ++ w v.spent
def AssetDue.bytes (d : AssetDue) : Bytes := key d.to ++ amounts d.deltas ++ w d.last

def Terms.bytes (T : Terms) : Bytes :=
  [T.least, T.reserve, T.epochCap, T.epochSlots, T.bounty, T.room, T.words, T.lapse, T.delay].flatMap w ++ listed AssetCap.bytes T.assetCaps ++ listed key T.soonVks ++
    match T.asks with
    | none => w 0
    | some a => w 1 ++ [a.reward, a.mul, a.and, a.shifted, a.shout].flatMap w

def Letter.bytes (l : Letter) : Bytes := key l.sender ++ listed w l.words ++ w l.fee

def Way.bytes : Way → Bytes
  | .here => w 0
  | .above => w 1
  | .letter ws => w 2 ++ listed w ws
  | .call a => w 3 ++ w a.episode ++ w a.place

def Due.bytes (d : Due) : Bytes := key d.to ++ w d.lamports ++ d.way.bytes ++ w d.last

def Cut.bytes (c : Cut) : Bytes :=
  w c.slot ++ listed Letter.bytes c.letters ++ w c.woke.toNat ++ w c.reward ++ w c.budget ++ w c.places ++ amounts c.assetSpent ++ amounts c.assetBudgets ++ w c.assetPlaces

/-- The four words of a 256-bit digest. -/
def words4 (h : PanZk.Bushel.Hash256) : Bytes := [h.1, h.2.1, h.2.2.1, h.2.2.2].flatMap fun x => w x.toNat

/-- A promise's header, field by field. -/
def promiseBytes (h : PanZk.Bushel.Soonvar.SoonPortHeader) : Bytes :=
  w h.soonId.toNat ++ w h.mode.tag.toNat ++ key h.constraintBookVk ++ words4 h.fullMembraneRoot ++ w h.openEra.toNat ++ w h.expiryEra.toNat ++ words4 h.stapledValueDigest ++
    words4 h.latticeBoundDigest

def Amount.bytes : Amount → Bytes
  | .lit n => w 0 ++ w n
  | .word k => w 1 ++ w k

def Whom.bytes : Whom → Bytes
  | .sender => w 0
  | .lit k => w 1 ++ key k

def Does.bytes : Does → Bytes
  | .pay to n => w 0 ++ to.bytes ++ n.bytes
  | .send to n => w 1 ++ to.bytes ++ n.bytes
  | .write to ws n => w 2 ++ to.bytes ++ listed w ws ++ n.bytes
  | .wake k => w 3 ++ w k
  | .become d => w 4 ++ key d
  | .soon hdr => w 5 ++ promiseBytes hdr
  | .ask d n => w 6 ++ key d ++ n.bytes
  | .payVec to ds => w 7 ++ to.bytes ++ listed (fun (a, n) => w a.toNat ++ n.bytes) ds

def Rule.bytes (r : Rule) : Bytes := maybe w r.tag ++ w r.odds ++ w r.times ++ listed Does.bytes r.does
def Reflex.bytes (r : Reflex) : Bytes := listed Rule.bytes r

def Mind.bytes : Mind Reflex → Bytes
  | .reflex r => w 0 ++ r.bytes
  | .vk d => w 1 ++ key d

def Agent.bytes (s : Agent Reflex) : Bytes :=
  s.mind.bytes ++ listed w s.memory ++ w s.episode ++ listed Letter.bytes s.inbox ++ maybe Cut.bytes s.cut ++ w s.treasury ++ w s.epoch ++ w s.spent ++ maybe w s.wakeAt ++
    listed Due.bytes s.dues ++ maybe (fun (d, n) => key d ++ w n) s.next ++ listed AssetVault.bytes s.assetVaults ++ listed AssetDue.bytes s.assetDues

def Prompt.bytes (p : Prompt Reflex) : Bytes := w p.episode ++ p.mind.bytes ++ listed w p.memory ++ w p.spent ++ p.cut.bytes

def digest (label : String) (parts : List Bytes) : Digest := BitVec.ofNat 400 (num (digest50 label parts))

/-- What the account's key is the digest of. -/
def Terms.digest (T : Terms) : Digest := Sovereign.digest "solana-squared.vk.agent/v1" [T.bytes]
def Agent.commitment (s : Agent Reflex) : Digest := Sovereign.digest "solana-squared.agent/v1" [s.bytes]
def Mind.digest (m : Mind Reflex) : Digest := Sovereign.digest "solana-squared.agent-mind/v1" [m.bytes]

/-- What is around the agent at `me`, in a ledger whose blocks draw `beacon`, for a receiver that checks brains' proofs with `verify` and reads receipts with `answers` (`SovereignCall.reads`). -/
def host (T : Terms) (me : Key) (beacon : Nat → Option Digest) (verify : Digest → Prompt Reflex → Digest → Shown → Bool := fun _ _ _ _ => false)
    (answers : List UInt8 → Option Answer := fun _ => none) : Host Reflex where
  beacon
  verify
  answers
  read := readThought
  seed p b := digest "SSQ/AGENT/SEED/v1" [key me, key T.digest, p.bytes, key b]
  think := Reflex.think
  digest := Mind.digest

/-! ## A run, which the Rust makes too -/

namespace Kat

/-- A policy specialized to its public words: the owner's first hidden word and five, and a look in the table at the first hole. -/
def policyTables : List (List Dsig.Compiler.WRegion.Word64) := [[3#64, 9#64]]
def policyVk : Dsig.Compiler.FutamuraWordMembrane.ResidualCircuitVk :=
  { numHiddenState := 1, numHoles := 1, residualOutputs := [.binOp .add64 (.hiddenState 0) (.const64 5#64), .lutLookup 0 (.hole 0)], gateCount := 1, lutCount := 1 }
/-- The key that the terms admit promises under. -/
def gateVk : Digest := residualMosaicVkDigest policyTables policyVk
/-- Asset 7 has a reserve of 120 and a cap of 1,000 an epoch; no other asset but lamports is spent. -/
def terms : Terms :=
  { least := 5000, reserve := 1_000_000, epochCap := 500_000, epochSlots := 100, bounty := 10_000, room := 8, words := 8, lapse := 50, delay := 20
    assetCaps := [⟨7#64, 120, 1000⟩], soonVks := [gateVk] }
def alice : Key := 0xa11ce#400
def bob : Key := 0xb0b#400
def me : Key := 0xa9e47#400
def later : Mind Reflex := .reflex [⟨some 1, 256, 1000, [.pay .sender (.lit 7)]⟩]
/-- A promise under the key in the terms, and one under a key that is not there (`Soonvar.Kat.sampleHeader`). -/
def stranger : PanZk.Bushel.Soonvar.SoonPortHeader := PanZk.Bushel.Soonvar.Kat.sampleHeader
def promise : PanZk.Bushel.Soonvar.SoonPortHeader := { stranger with constraintBookVk := gateVk }
/-- Pays back what a letter asks for, up to 9 times, half of the time; writes to Bob; promises; wakes itself, and then takes another mind. The last rule pays out asset 7:
600 to the sender, 600 more to Bob, one of asset 8, and what the letter's second word says with 100 more. -/
def mind : Mind Reflex := .reflex
  [⟨some 1, 128, 9, [.pay .sender (.word 1), .wake 3]⟩, ⟨some 1, 256, 9, [.write (.lit bob) [4, 5] (.lit 6000)]⟩,
    ⟨some 2, 256, 1, [.send (.lit bob) (.lit 400_000), .soon promise, .soon stranger]⟩,
    ⟨none, 256, 1, [.become later.digest, .pay (.lit alice) (.lit 300_000)]⟩,
    ⟨some 3, 256, 9, [.payVec .sender [(7#64, .lit 600)], .payVec (.lit bob) [(7#64, .lit 600)], .payVec (.lit bob) [(8#64, .lit 1)],
      .payVec (.lit bob) [(7#64, .word 1), (7#64, .lit 100)]]⟩]
def beacons (t : Nat) : Option Digest := if t < 200 then some (BitVec.ofNat 400 (12000 + t)) else none

def moves : List (Nat × Move Reflex) :=
  [(1, .fund 3_000_000), (2, .mail ⟨alice, [1, 70_000], 5000⟩), (2, .mail ⟨bob, [1, 60_000], 9000⟩), (3, .mail ⟨bob, [2], 5000⟩), (3, .cut), (4, .fund 1), (5, .crank none), (6, .collect 0),
    (9, .cut), (11, .crank none), (31, .adopt later), (120, .lapse 0)]

def runs (H : Host Reflex) (s : Agent Reflex) (ms : List (Nat × Move Reflex)) : List (Agent Reflex) :=
  ms.foldl (fun l (slot, m) => match l.getLast? with
    | none => l
    | some s => match step H terms slot s m with
      | some t => l ++ [t]
      | none => l) [s]

def states : List (Agent Reflex) := runs (host terms me beacons) { mind } moves

-- Every move is made. The first letter's draw pays Alice and the second's does not; the wakeup's payment is over the epoch's cap, and its change of mind is done.
#guard states.length == 13
#guard states.getLast?.map (fun s => (s.held, s.treasury, s.memory, s.spent, s.mind == later, s.dues.map (·.lamports))) == some (2920001, 2520001, [1, 1, 1, 1], 486000, true, [400000])
/-- The first eight bytes of each state's commitment. -/
def firsts (l : List (Agent Reflex)) : List Nat := l.map fun s => num ((key s.commitment).take 8)
def commitments : List Nat :=
  [8710041778485480405, 2014366778518855054, 15420458139529685799, 16000400510432404634, 3411680579036992577, 5710364244368431309, 11045401854353982516,
    14669834958267897874, 8760930509934669470, 1698526884150728137, 9011742768995408440, 7698001577813242839, 3633587634641947753]
#guard firsts states == commitments
#guard num ((key terms.digest).take 8) == 6953253260858767776
#guard num ((key { terms with asks := some ⟨1000, 16, 4, 1, 8⟩ : Terms }.digest).take 8) == 18323204086381683024
#guard num ((key gateVk).take 8) == 2088683463576640530
#guard (futamuraSoonGate policyTables [policyVk] promise, futamuraSoonGate policyTables [policyVk] stranger, futamuraSoonGate [] [policyVk] promise) == (true, false, false)

/-- What the episode that is under way comes to for a reflex. -/
def episodeOf (H : Host Reflex) (s : Agent Reflex) : Option Outcome :=
  s.cut.bind fun c => (H.beacon (c.slot + 1)).bind fun b => (H.thought (s.asks c) (H.seed (s.asks c) b) none).map (outcome terms (s.asks c))

-- The first episode makes the promise under the key in the terms, and not the stranger's.
#guard (states[6]?.bind (episodeOf (host terms me beacons))).map (fun o => o.soons.map (·.soonId)) == some [42#64]

/-! A brain's. What it gives is written here, and the receiver takes the proof `[1]` for it and the receipt `[2]`. -/

def request : Digest := 0xca11#400
def brain : Digest := 0xb4a17#400
/-- Two words of memory; the letter is paid 400,000 of what it asks and then 200,000, which is over the cap; and a call is asked for with 50,000. -/
def gives : List (BitVec 64) :=
  let act := fun (n : Nat) (k : Key) (amount : Nat) => BitVec.ofNat 64 n :: Brain.ofKey k ++ [BitVec.ofNat 64 amount, 0]
  [2, 11, 12] ++ List.replicate 6 0 ++ act 1 alice 400_000 ++ act 1 alice 200_000 ++ act 7 request 50_000 ++ List.replicate 50 0
/-- The keeper, whose key is 50 bytes of 7. -/
def keeper : Key := BitVec.ofNat 400 (num (List.replicate 50 7))
def proves (d : Digest) (_ : Prompt Reflex) (_ : Digest) (x : Shown) : Bool := d == brain && x.proof == [1]
def proved : Host Reflex := host terms me beacons proves fun r => if r == [2] then some ⟨request, ⟨0, 1⟩, keeper, [3, 7]⟩ else none

def brainMoves : List (Nat × Move Reflex) :=
  [(1, .fund 3_000_000), (2, .mail ⟨alice, [1, 3_000_000, 0x656d20796170], 5000⟩), (3, .cut), (5, .crank (some ⟨gives, [1]⟩)), (6, .fulfil keeper [2]), (7, .cut), (58, .pass), (59, .collect 0)]

def brainStates : List (Agent Reflex) := runs proved { mind := .vk brain } brainMoves

#guard brainStates.length == 9
-- The payment over the cap is not made. The call's money is the keeper's but for the answer's fee, which goes to the treasury when nobody proves the episode that would read it.
#guard brainStates.getLast?.map (fun s => (s.held, s.treasury, s.memory, s.spent, s.episode, s.dues)) == some (2555000, 2555000, [11, 12], 450000, 2, [])
#guard (inWords (({ mind := .vk brain, memory := [5] } : Agent Reflex).asks ⟨3, [⟨alice, [1, 2], 5000⟩], false, 5000, 7, 8, [], [], 0⟩) bob).map (fun l => (l.length, l.foldl (fun h x => (h * 31 + x.toNat) % 2 ^ 64) 0)) == some (224, 10782233073417586279)
def brainCommitments : List Nat :=
  [14728500411291221409, 3963342862860318955, 14039740066321070013, 14927620741963608020, 945027380999116532, 12497554850727073292, 2090489074261511490,
    6397604434025079592, 17730166211583432079]
#guard firsts brainStates == brainCommitments

/-! And one that asks for the same call twice in each of two episodes. The receipt `[n]` is of the call number `n`, two to an episode. -/

/-- Two calls with 50,000 for each. -/
def gives2 : List (BitVec 64) :=
  let act := BitVec.ofNat 64 7 :: Brain.ofKey request ++ [50_000, 0]
  [2, 11, 12] ++ List.replicate 6 0 ++ act ++ act ++ List.replicate 60 0
def answered : Host Reflex := host terms me beacons proves fun r => match r with
  | [n] => some ⟨request, ⟨n.toNat / 2, n.toNat % 2⟩, keeper, [n.toNat, 1, 2, 3, 4, 5, 6, 7, 8]⟩
  | _ => none
def crank2 : Move Reflex := .crank (some ⟨gives2, [1]⟩)
def callMoves : List (Nat × Move Reflex) :=
  [(1, .fund 3_000_000), (2, .mail ⟨alice, [1], 5000⟩), (3, .cut), (5, crank2), (6, .fulfil keeper [1]), (6, .fulfil keeper [0]), (7, .cut), (9, crank2), (10, .fulfil keeper [3]), (10, .fulfil keeper [2])]
def callStates : List (Agent Reflex) := runs answered { mind := .vk brain } callMoves

-- The later call's receipt comes first, and both are taken. What the answer has over eight words is left out.
#guard callStates.length == 11
#guard callStates.getLast?.map (fun s => (s.held, s.dues, s.inbox.map fun l => (l.sender == request, l.words, l.fee))) ==
  some (2_810_000, [], [(true, [3, 1, 2, 3, 4, 5, 6, 7], 5000), (true, [2, 1, 2, 3, 4, 5, 6, 7], 5000)])
-- No receipt is taken again, not when the agent waits for the same call under other numbers; and nobody but the keeper whom it names is paid for it.
#guard [0, 1].all fun n => [5, 6, 7, 8].all fun i => (callStates[i]?.bind fun s => step answered terms 9 s (.fulfil keeper [n])).isNone || (i == 5 && n == 0)
#guard callStates[8]?.map (fun s => (s.dues.map (·.way), (step answered terms 10 s (.fulfil keeper [2])).isSome, (step answered terms 10 s (.fulfil bob [2])).isSome)) ==
  some ([.call ⟨1, 0⟩, .call ⟨1, 1⟩], true, false)
def callCommitments : List Nat :=
  [14728500411291221409, 3963342862860318955, 17676001034057764111, 7133646485373621135, 7211085783543912033, 766624625659712097, 11987680421520726510,
    17030232049009223438, 574058101572139794, 5071031566408431984, 1807981841818854734]
#guard firsts callStates == callCommitments

/-! Another asset. Two letters ask for asset 7 in one epoch, whose cap is 1,000. -/

def assetMoves : List (Nat × Move Reflex) :=
  [(1, .fund 3_000_000), (1, .fundVec [(7#64, 5000)]), (2, .mail ⟨alice, [3, 250], 5000⟩), (3, .cut), (5, .crank none), (6, .collectAsset 0), (7, .mail ⟨alice, [3, 50], 5000⟩), (8, .cut),
    (10, .crank none), (70, .lapseAsset 0)]
def assetStates : List (Agent Reflex) := runs (host terms me beacons) { mind } assetMoves

#guard assetStates.length == 11
-- The first letter: 600 for Alice; 600 more would be over the cap; asset 8 has no cap; 250 and 100 are within it.
#guard assetStates[5]?.map (fun s => (s.assetVaults.map fun v => (v.asset, v.treasury, v.spent), s.assetDues.map (·.deltas))) ==
  some ([(7#64, 4050, 950)], [[(7#64, 600)], [(7#64, 250), (7#64, 100)]])
-- The second letter: 50 would be within the cap and the 100 after it not, so neither is paid. What Bob did not collect goes back, and lamports are not touched.
#guard assetStates.getLast?.map (fun s => (s.assetVaults.map fun v => (v.asset, v.treasury, v.spent), s.assetDues.length, s.memory, s.treasury, s.spent)) ==
  some ([(7#64, 4400, 950)], 0, [0, 0, 0, 0, 2], 3_000_000, 0)
-- Lamports are no other asset, an asset is funded with something, and one that the terms do not name is not taken.
#guard [[(0#64, 5)], [(7#64, 0)], [(8#64, 5)], []].all fun ds => (step (host terms me beacons) terms 1 { mind } (.fundVec ds)).isNone
def assetCommitments : List Nat :=
  [8710041778485480405, 2014366778518855054, 5763291993002807244, 14220466950444252316, 5885123109903274890, 5424298593505912775, 7848398710656295395,
    7797673691888881576, 8358309721353179371, 2770674086614321664, 5799005780292784607]
#guard firsts assetStates == assetCommitments

/-! A brain's thought whose acts take more than one place: a letter of three words, a promise, and a payment of asset 7 in two parts. -/

def brainPromise : PanZk.Bushel.Soonvar.SoonPortHeader := { promise with soonId := 77#64, mode := .arg }
def gives3 : List (BitVec 64) :=
  let place := fun (n : Nat) (k : Key) (a b : Nat) => BitVec.ofNat 64 n :: Brain.ofKey k ++ [BitVec.ofNat 64 a, BitVec.ofNat 64 b]
  let more := fun (ws : List (BitVec 64)) => (8#64 :: ws ++ List.replicate 9 0#64).take 10
  let h := brainPromise
  List.replicate 9 0#64 ++ place 3 bob 6000 3 ++ more [41#64, 42#64, 43#64] ++ place 6 gateVk 77 0 ++
    more [h.openEra, h.expiryEra, h.fullMembraneRoot.1, h.fullMembraneRoot.2.1, h.fullMembraneRoot.2.2.1, h.fullMembraneRoot.2.2.2, h.stapledValueDigest.1, h.stapledValueDigest.2.1,
      h.stapledValueDigest.2.2.1] ++
    more [h.stapledValueDigest.2.2.2, h.latticeBoundDigest.1, h.latticeBoundDigest.2.1, h.latticeBoundDigest.2.2.1, h.latticeBoundDigest.2.2.2] ++
    place 9 alice 2 0 ++ more [7#64, 300#64, 7#64, 200#64] ++ List.replicate 10 0#64

#guard gives3.length == 89
#guard (readThought gives3).acts == [.write bob [41, 42, 43] 6000, .soon brainPromise, .payVec alice [(7#64, 300), (7#64, 200)]]
-- A place that goes on from nothing is no act, and a promise without both of its further places is none.
#guard (readThought (gives3.drop 10 ++ List.replicate 10 0#64)).acts == [.soon brainPromise, .payVec alice [(7#64, 300), (7#64, 200)]]
#guard (readThought (gives3.take 49 ++ List.replicate 40 0#64)).acts == [.write bob [41, 42, 43] 6000]

def brain3Moves : List (Nat × Move Reflex) :=
  [(1, .fund 3_000_000), (1, .fundVec [(7#64, 5000)]), (2, .mail ⟨alice, [1], 5000⟩), (3, .cut), (5, .crank (some ⟨gives3, [1]⟩))]
def brain3States : List (Agent Reflex) := runs proved { mind := .vk brain } brain3Moves

#guard brain3States.length == 6
#guard brain3States.getLast?.map (fun s => (s.dues, s.assetDues, s.assetVaults.map fun v => (v.asset, v.treasury, v.spent), s.treasury, s.spent)) ==
  some ([⟨bob, 6000, .letter [41, 42, 43], 53⟩], [⟨alice, [(7#64, 300), (7#64, 200)], 53⟩], [(7#64, 4500, 500)], 2_994_000, 6000)
def brain3Commitments : List Nat :=
  [14728500411291221409, 3963342862860318955, 15191162383234649067, 11438123305852807159, 14261909600366135310, 6944566939852053091]
#guard firsts brain3States == brain3Commitments

end Kat

#assert_std_axioms spend_debits_epoch_grant admits_eq_spend64

end PanZk.Zkvm.SolanaSquared.Sovereign
