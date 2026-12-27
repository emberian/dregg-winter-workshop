-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Authmesh.Decision
import PanZk.Bushel.GuardedWallet
import PanZk.Zkvm.SovereignMind
import PanZk.Zkvm.SolanaSquaredBook.Commit

/-!
# The minds that every receiver runs itself, the digests of an agent, and its beacon

`Reflex` is a mind small enough to be in the agent's state: rules, each for the letters whose first word is its tag, or for the agent's own wakeups. A rule may fire so many times in the agent's life, which it counts
in the memory, and by so many chances of 256, which it draws from the episode's seed. The luck is of the letter's place, so what one letter gets does not hang on the others' words.

The receivers' `spend64`, which is linked from Lean, is `SpendOk` (`admits_eq_spend64`), and what it admits is a charge on Authmesh's meter on the agent's own grant (`spend_debits_epoch_grant`).

`Agent.dg` is what a commitment is, and `Terms.Draws` the draw of a slot under an agent's terms: `draws_unique` says that a slot has one. `host` is what is around such an agent in a ledger.
`panzk_ledger::solana_squared::agent` (re-exported via `panzk_zkvm::solana_squared::agent`) is being updated in the matching Rust follow-up cut; until that lands, the Rust crate still holds the former digests and rule. The
`#guard`s at the end are mirrored in its tests: a run of two letters, an episode with a payment, a letter, a promise and a change of mind in it, and then a brain's episodes, one of them a call that is answered and one
that nobody proves, and then calls that are answered in another order than they were asked, digest by digest; then payments of another asset under its own cap and reserve, and a brain's thought whose acts take
more than one place.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign

open PanZk.Zkvm.SolanaSquared.Book (Word Dg Comp Asked chain ChainIn Path Broken block_inj nar wide w64)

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

/-- The luck of the thing at place `i`, one of 256: a byte of a digest of the seed and the place. -/
def draw (H : Comp) (seed : Digest) (i : Nat) : Nat := (H (nar seed) ⟨0x2f5447412f515353#64, 7#64, w64 i, 0#64⟩).a.toNat % 256

def fired (memory : List Nat) (j : Nat) : Nat := memory[j]?.getD 0

def Rule.fires (memory : List Nat) (l : Option Letter) (luck : Nat) (j : Nat) (r : Rule) : Bool :=
  r.tag == (l.map fun l => l.words[0]?.getD 0) && fired memory j < r.times && luck < r.odds

/-- One more in the count of rule `j`. -/
def count (memory : List Nat) (j : Nat) : List Nat :=
  (memory ++ List.replicate (j + 1 - memory.length) 0).set j (fired memory j + 1)

/-- The first rule that is for the thing at place `i` and fires. -/
def Reflex.meets (H : Comp) (r : Reflex) (seed : Digest) (memory : List Nat) (i : Nat) (l : Option Letter) : List Nat × List Act :=
  match r.zipIdx.find? fun (x, j) => x.fires memory l (draw H seed i) j with
  | none => (memory, [])
  | some (x, j) => (count memory j, x.does.filterMap (·.act l))

def Reflex.all (H : Comp) (r : Reflex) (seed : Digest) : List Nat → List (Option Letter × Nat) → List Nat × List Act
  | memory, [] => (memory, [])
  | memory, (l, i) :: rest =>
    let (m, as) := r.meets H seed memory i l
    let (m', bs) := r.all H seed m rest
    (m', as ++ bs)

/-- The letters in their order, and then the wakeup. -/
def Cut.met (c : Cut) : List (Option Letter × Nat) := (c.letters.map some ++ if c.woke then [none] else []).zipIdx

def Reflex.think (H : Comp) (r : Reflex) (p : Prompt Reflex) (seed : Digest) : Thought :=
  let (memory, acts) := r.all H seed p.memory p.cut.met
  ⟨memory, acts⟩

/-! ## Digests

An agent is committed by the step ledger's compression of two blocks of four words, field by field, so that a proof of one move opens what the move reads and nothing else
(`SovereignBook`). A list is the hash chain of its entries, so an entry is added by one hash. The numbers of letters and of payments, and the letters' fees, are written beside the
chains: whoever knows the agent knows them, and a proof has them without the lists. -/

/-- Four numbers as a block. -/
def numD (a b c d : Nat) : Dg := ⟨w64 a, w64 b, w64 c, w64 d⟩

/-- What of a key of 50 bytes is over 256 bits. It is zero for an account of the step ledger. -/
def hi (k : Digest) : Dg := ⟨k.extractLsb' 256 64, k.extractLsb' 320 64, (k.extractLsb' 384 16).setWidth 64, 0#64⟩

/-- The same with a number in the fourth word. -/
def hiN (k : Digest) (n : Nat) : Dg := { hi k with d := w64 n }

/-- `"SSQ/AGT/"` with a number: the first word of the first block of what is digested here. -/
def tagD (n a b : Nat) : Dg := ⟨0x2f5447412f515353#64, w64 n, w64 a, w64 b⟩

/-- The four words of a 256-bit digest. -/
def hashDg (h : PanZk.Bushel.Hash256) : Dg := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

section
variable (H : Comp)

def wordsD (ws : List Nat) : Dg := chain H (ws.map (numD · 0 0 0))

/-- Amounts of assets: the asset and the amount of each. -/
def amountsD (l : List (Asset × Nat)) : Dg := chain H (l.map fun x => numD x.1.toNat x.2 0 0)

/-- Zero for two empty lists. -/
def pairD (a b : Dg) : Dg := if a = Dg.zero ∧ b = Dg.zero then Dg.zero else H a b

def Letter.blocks (l : Letter) : List Dg := [nar l.sender, hiN l.sender l.fee, wordsD H l.words]
def Letter.dg (l : Letter) : Dg := chain H (l.blocks H)
def lettersD (l : List Letter) : Dg := chain H (l.map (Letter.dg H))

def Way.tag : Way → Nat
  | .here => 0
  | .above => 1
  | .letter _ => 2
  | .call _ => 3

def Way.more : Way → Dg
  | .here | .above => Dg.zero
  | .letter ws => wordsD H ws
  | .call a => numD a.episode a.place 1 0

def Due.blocks (d : Due) : List Dg := [numD d.way.tag d.lamports d.last 0, nar d.to, hi d.to, d.way.more H]
def Due.dg (d : Due) : Dg := chain H (d.blocks H)
def duesD (l : List Due) : Dg := chain H (l.map (Due.dg H))

def Cut.blocks (c : Cut) : List Dg :=
  [numD c.slot c.woke.toNat c.reward c.budget, numD c.places c.assetPlaces 0 0, lettersD H c.letters, pairD H (amountsD H c.assetSpent) (amountsD H c.assetBudgets)]
def cutD : Option Cut → Dg
  | none => Dg.zero
  | some c => chain H (c.blocks H)

/-- A promise's header. -/
def promiseD (h : PanZk.Bushel.Soonvar.SoonPortHeader) : Dg :=
  chain H [numD h.soonId.toNat h.mode.tag.toNat h.openEra.toNat h.expiryEra.toNat, nar h.constraintBookVk, hi h.constraintBookVk, hashDg h.fullMembraneRoot, hashDg h.stapledValueDigest,
    hashDg h.latticeBoundDigest]

def Amount.tag : Amount → Nat
  | .lit _ => 0
  | .word _ => 1
def Amount.num : Amount → Nat
  | .lit n | .word n => n
/-- `0` is whoever wrote. -/
def Whom.tag : Whom → Nat
  | .sender => 0
  | .lit _ => 1
def Whom.key : Whom → Key
  | .sender => 0#400
  | .lit k => k

/-- What a rule does, as four blocks: its number, whom it is to, which amount; the key; and what the key does not hold. The numbers of the first four are `Way.tag`'s. -/
def Does.blocks : Does → List Dg
  | .pay to n => [numD 0 to.tag n.tag n.num, nar to.key, hi to.key, Dg.zero]
  | .send to n => [numD 1 to.tag n.tag n.num, nar to.key, hi to.key, Dg.zero]
  | .write to ws n => [numD 2 to.tag n.tag n.num, nar to.key, hi to.key, wordsD H ws]
  | .ask d n => [numD 3 1 n.tag n.num, nar d, hi d, Dg.zero]
  | .wake k => [numD 4 1 0 k, Dg.zero, Dg.zero, Dg.zero]
  | .become d => [numD 5 1 0 0, nar d, hi d, Dg.zero]
  | .soon h => [numD 6 1 0 0, Dg.zero, Dg.zero, promiseD H h]
  | .payVec to ds => [numD 7 to.tag 0 0, nar to.key, hi to.key, chain H (ds.map fun x => numD x.1.toNat x.2.tag x.2.num 0)]
def Does.dg (d : Does) : Dg := chain H (d.blocks H)
def doesD (l : List Does) : Dg := chain H (l.map (Does.dg H))

def Rule.head (r : Rule) : Dg := numD r.tag.isSome.toNat (r.tag.getD 0) r.odds r.times
def Rule.dg (r : Rule) : Dg := chain H [r.head, doesD H r.does]

/-- The first block of a reflex's digest. -/
def reflexTag : Dg := tagD 1 0 0
def Mind.dg : Mind Reflex → Dg
  | .reflex r => chain H (reflexTag :: r.map (Rule.dg H))
  | .vk d => chain H [tagD 2 0 0, nar d, hi d]
def Mind.digest (m : Mind Reflex) : Digest := wide (m.dg H)

/-- The mind that an agent chose, and from which slot on it can be put in. -/
def nextD : Option (Digest × Nat) → Dg
  | none => Dg.zero
  | some (d, n) => H (nar d) (hiN d n)

def wakeD : Option Nat → Dg
  | none => Dg.zero
  | some n => numD 1 n 0 0

def assetsD (vs : List AssetVault) (ds : List AssetDue) : Dg :=
  pairD H (chain H (vs.map fun v => numD v.asset.toNat v.treasury v.spent 0)) (chain H (ds.map fun d => chain H [nar d.to, hiN d.to d.last, amountsD H d.deltas]))

/-- The ten blocks of an agent. -/
def Agent.blocks (s : Agent Reflex) : List Dg :=
  [numD s.treasury s.epoch s.spent s.episode, numD s.inbox.length (fees s.inbox) s.dues.length 0, wakeD s.wakeAt, s.mind.dg H, wordsD H s.memory, lettersD H s.inbox, cutD H s.cut, duesD H s.dues,
    nextD H s.next, assetsD H s.assetVaults s.assetDues]
def agentTag : Dg := tagD 3 0 0
def Agent.dg (s : Agent Reflex) : Dg := chain H (agentTag :: s.blocks H)
def Agent.commitment (s : Agent Reflex) : Digest := wide (s.dg H)

def BrainAsks.dg (a : BrainAsks) : Dg := chain H [numD a.reward a.mul a.and a.shifted, numD a.shout 0 0 0]

/-- The seven blocks of an agent's terms. The last three are zero for terms that name no other asset, no key of promises and no price for a brain. -/
def Terms.blocks (T : Terms) : List Dg :=
  [numD T.least T.reserve T.epochCap T.epochSlots, numD T.bounty T.room T.words T.lapse, numD T.delay T.depth 0 0, chain H (T.roots.map nar),
    chain H (T.assetCaps.map fun c => numD c.asset.toNat c.reserve c.epochCap 0), chain H (T.soonVks.map fun d => H (nar d) (hi d)), (T.asks.map (BrainAsks.dg H)).getD Dg.zero]
def termsTag : Dg := tagD 4 0 0
def Terms.dg (T : Terms) : Dg := chain H (termsTag :: T.blocks H)
/-- What the account's key names the terms by. -/
def Terms.digest (T : Terms) : Digest := wide (T.dg H)

/-! ## The beacon -/

/-- The leaf of the secret `x` for a slot in the tree number `j` of a beacon. -/
def beaconBlock (slot j : Nat) : Dg := tagD 5 slot j

/-- The secrets `xs` open `slot` under the roots from number `j` on, by blocks that were asked. -/
def OpensFrom (Q : Asked) (depth slot : Nat) : Nat → List Dg → List Dg → Prop
  | _, [], [] => True
  | j, r :: rs, x :: xs => Q x (beaconBlock slot j) ∧ (∃ sibs : List Dg, sibs.length = depth ∧ Path H Q sibs slot (H x (beaconBlock slot j)) r) ∧ OpensFrom Q depth slot (j + 1) rs xs
  | _, _, _ => False

/-- **The draw of a slot under an agent's terms**: the digest of the secrets that open the slot under all the terms' roots. Terms that name no root have none. -/
def Terms.Draws (Q : Asked) (T : Terms) (slot : Nat) (d : Digest) : Prop :=
  T.roots ≠ [] ∧ ∃ xs, OpensFrom H Q T.depth slot 0 (T.roots.map nar) xs ∧ ChainIn H Q Dg.zero xs ∧ d = wide (chain H xs)

/-- The first block of a seed, with the agent's episode and what it spent. -/
def seedTag (p : Prompt Reflex) : Dg := tagD 6 p.episode p.spent
/-- The seed of an episode: of the account, its terms, the prompt and the draw. -/
def seedD (me terms : Dg) (p : Prompt Reflex) (draw : Dg) : Dg := chain H [seedTag p, me, terms, p.mind.dg H, wordsD H p.memory, cutD H (some p.cut), draw]

end

/-- What is around the agent at `me` in a ledger, where the slots' draws under its terms are `beacon` (`Terms.Draws`), for a receiver that checks brains' proofs with `verify` and reads receipts with `answers`
(`SovereignCall.reads`). -/
def host (H : Comp) (T : Terms) (me : Key) (beacon : Nat → Option Digest) (verify : Digest → Prompt Reflex → Digest → Shown → Bool := fun _ _ _ _ => false)
    (answers : List UInt8 → Option Answer := fun _ => none) : Host Reflex where
  beacon
  verify
  answers
  read := readThought
  seed p b := wide (seedD H (nar me) (T.dg H) p (nar b))
  think := Reflex.think H
  digest := Mind.digest H

/-- **One draw a slot**: whoever opens a slot under these roots opens it with the same secrets, or two blocks that were hashed have one digest (`Book.Broken`). -/
theorem opens_unique {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q) {depth slot : Nat} : ∀ {rs xs ys : List Dg} {j : Nat},
    OpensFrom H Q depth slot j rs xs → OpensFrom H Q depth slot j rs ys → xs = ys
  | [], [], [], _, _, _ => rfl
  | r :: rs, x :: xs, y :: ys, j, ⟨qx, ⟨s, ls, ps⟩, hx⟩, ⟨qy, ⟨t, lt, pt⟩, hy⟩ => by
    have climb : ∀ {s t : List Dg} {i : Nat} {v w r : Dg}, s.length = t.length → Path H Q s i v r → Path H Q t i w r → v = w := by
      intro s
      induction s with
      | nil =>
        intro t i v w r l hv hw
        obtain rfl := List.eq_nil_of_length_eq_zero l.symm
        exact hv.2.trans hw.2.symm
      | cons a s ih =>
        intro t i v w r l hv hw
        obtain _ | ⟨b, t⟩ := t
        · cases l
        simp only [Path] at hv hw
        by_cases m : i % 2 = 1
        · rw [ite_eq_left m] at hv hw
          exact (block_inj nb hv.1 hw.1 (ih (Nat.succ.inj l) hv.2 hw.2)).2
        · rw [ite_eq_right m] at hv hw
          exact (block_inj nb hv.1 hw.1 (ih (Nat.succ.inj l) hv.2 hw.2)).1
    obtain ⟨rfl, _⟩ := block_inj nb qx qy (climb (ls.trans lt.symm) ps pt)
    rw [opens_unique nb hx hy]

theorem draws_unique {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q) {T : Terms} {slot : Nat} {d e : Digest} (hd : T.Draws H Q slot d) (he : T.Draws H Q slot e) : d = e := by
  obtain ⟨_, xs, ox, _, rfl⟩ := hd
  obtain ⟨_, ys, oy, _, rfl⟩ := he
  rw [opens_unique nb ox oy]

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
/-- The ledger's compression, by its bytes (`dsig_solana_wire::ledger_run::compress`). -/
def H : Comp := fun x y =>
  let b := Dsig.Emit.turboShake256List ((x.words ++ y.words).flatMap fun w => PanZk.Bushel.PqSmartWallet.le 8 w.toNat) 0x1f 32
  let word := fun (i : Nat) => BitVec.ofNat 64 (((b.drop (8 * i)).take 8).foldr (fun x n => x.toNat + 256 * n) 0)
  ⟨word 0, word 1, word 2, word 3⟩
def later : Mind Reflex := .reflex [⟨some 1, 256, 1000, [.pay .sender (.lit 7)]⟩]
/-- A promise under the key in the terms, and one under a key that is not there (`Soonvar.Kat.sampleHeader`). -/
def stranger : PanZk.Bushel.Soonvar.SoonPortHeader := PanZk.Bushel.Soonvar.Kat.sampleHeader
def promise : PanZk.Bushel.Soonvar.SoonPortHeader := { stranger with constraintBookVk := gateVk }
/-- Pays back what a letter asks for, up to 9 times, half of the time; writes to Bob; promises; wakes itself, and then takes another mind. The last rule pays out asset 7:
600 to the sender, 600 more to Bob, one of asset 8, and what the letter's second word says with 100 more. -/
def mind : Mind Reflex := .reflex
  [⟨some 1, 128, 9, [.pay .sender (.word 1), .wake 3]⟩, ⟨some 1, 256, 9, [.write (.lit bob) [4, 5] (.lit 6000)]⟩,
    ⟨some 2, 256, 1, [.send (.lit bob) (.lit 400_000), .soon promise, .soon stranger]⟩,
    ⟨none, 256, 1, [.become (later.digest H), .pay (.lit alice) (.lit 300_000)]⟩,
    ⟨some 3, 256, 9, [.payVec .sender [(7#64, .lit 600)], .payVec (.lit bob) [(7#64, .lit 600)], .payVec (.lit bob) [(8#64, .lit 1)],
      .payVec (.lit bob) [(7#64, .word 1), (7#64, .lit 100)]]⟩]
def beacons (t : Nat) : Option Digest := if t < 200 then some (BitVec.ofNat 400 (3000 + t)) else none

def moves : List (Nat × Move Reflex) :=
  [(1, .fund 3_000_000), (2, .mail ⟨alice, [1, 70_000], 5000⟩), (2, .mail ⟨bob, [1, 60_000], 9000⟩), (3, .mail ⟨bob, [2], 5000⟩), (3, .cut), (4, .fund 1), (5, .crank none), (6, .collect 0),
    (9, .cut), (11, .crank none), (31, .adopt later), (120, .lapse 0)]

def runs (H : Host Reflex) (s : Agent Reflex) (ms : List (Nat × Move Reflex)) : List (Agent Reflex) :=
  ms.foldl (fun l (slot, m) => match l.getLast? with
    | none => l
    | some s => match step H terms slot s m with
      | some t => l ++ [t]
      | none => l) [s]

/-- The agent that the runs begin with has a count for each of its five rules. -/
def born : Agent Reflex := { mind, memory := List.replicate 5 0 }

def states : List (Agent Reflex) := runs (host H terms me beacons) born moves

-- Every move is made. The first letter's draw pays Alice and the second's does not; the wakeup's payment is over the epoch's cap, and its change of mind is done.
#guard states.length == 13
#guard states.getLast?.map (fun s => (s.held, s.treasury, s.memory, s.spent, s.mind == later, s.dues.map (·.lamports))) == some (2920001, 2520001, [1, 1, 1, 1, 0], 486000, true, [400000])
/-- The first eight bytes of each state's commitment. -/
def firsts (l : List (Agent Reflex)) : List Nat := l.map fun s => (nar (s.commitment H)).a.toNat
def commitments : List Nat :=
  [14113798659646716713, 4208391444103151074, 7547577571357949625, 2617206579664649911, 8650994429094363266, 3999626516286757427, 12941419202606135484,
    6307012250337977548, 17858984892477547601, 12992097343463128475, 4815347485096069684, 14401760144686195453, 4076310472489020435]
#guard firsts states == commitments
#guard (nar (terms.digest H)).a.toNat == 17800669330781432027
#guard (nar ({ terms with asks := some ⟨1000, 16, 4, 1, 8⟩ : Terms }.digest H)).a.toNat == 8774742107812792628
#guard (nar gateVk).a.toNat == 2088683463576640530
#guard (futamuraSoonGate policyTables [policyVk] promise, futamuraSoonGate policyTables [policyVk] stranger, futamuraSoonGate [] [policyVk] promise) == (true, false, false)

/-- What the episode that is under way comes to for a reflex. -/
def episodeOf (H : Host Reflex) (s : Agent Reflex) : Option Outcome :=
  s.cut.bind fun c => (H.beacon (c.slot + 1)).bind fun b => (H.thought (s.asks c) (H.seed (s.asks c) b) none).map (outcome terms (s.asks c))

-- The first episode makes the promise under the key in the terms, and not the stranger's.
#guard (states[6]?.bind (episodeOf (host H terms me beacons))).map (fun o => o.soons.map (·.soonId)) == some [42#64]

/-! A brain's. What it gives is written here, and the receiver takes the proof `[1]` for it and the receipt `[2]`. -/

def request : Digest := 0xca11#400
def brain : Digest := 0xb4a17#400
/-- Two words of memory; the letter is paid 400,000 of what it asks and then 200,000, which is over the cap; and a call is asked for with 50,000. -/
def gives : List (BitVec 64) :=
  let act := fun (n : Nat) (k : Key) (amount : Nat) => BitVec.ofNat 64 n :: Brain.ofKey k ++ [BitVec.ofNat 64 amount, 0]
  [2, 11, 12] ++ List.replicate 6 0 ++ act 1 alice 400_000 ++ act 1 alice 200_000 ++ act 7 request 50_000 ++ List.replicate 50 0
/-- The keeper, whose key is 50 bytes of 7. -/
def keeper : Key := BitVec.ofNat 400 ((List.replicate 50 7).foldl (fun n b => 256 * n + b) 0)
def proves (d : Digest) (_ : Prompt Reflex) (_ : Digest) (x : Shown) : Bool := d == brain && x.proof == [1]
def proved : Host Reflex := host H terms me beacons proves fun r => if r == [2] then some ⟨request, ⟨0, 1⟩, keeper, [3, 7]⟩ else none

def brainMoves : List (Nat × Move Reflex) :=
  [(1, .fund 3_000_000), (2, .mail ⟨alice, [1, 3_000_000, 0x656d20796170], 5000⟩), (3, .cut), (5, .crank (some ⟨gives, [1]⟩)), (6, .fulfil keeper [2]), (7, .cut), (58, .pass), (59, .collect 0)]

def brainStates : List (Agent Reflex) := runs proved { mind := .vk brain } brainMoves

#guard brainStates.length == 9
-- The payment over the cap is not made. The call's money is the keeper's but for the answer's fee, which goes to the treasury when nobody proves the episode that would read it.
#guard brainStates.getLast?.map (fun s => (s.held, s.treasury, s.memory, s.spent, s.episode, s.dues)) == some (2555000, 2555000, [11, 12], 450000, 2, [])
#guard (inWords (({ mind := .vk brain, memory := [5] } : Agent Reflex).asks ⟨3, [⟨alice, [1, 2], 5000⟩], false, 5000, 7, 8, [], [], 0⟩) bob).map (fun l => (l.length, l.foldl (fun h x => (h * 31 + x.toNat) % 2 ^ 64) 0)) == some (224, 10782233073417586279)
def brainCommitments : List Nat :=
  [13975633665547380144, 6449412999267993741, 477316212627866716, 3021611513991506505, 4872567675111406172, 15380754588010842506, 14906135489750124061,
    1732930017736055382, 7113827373726168041]
#guard firsts brainStates == brainCommitments

/-! And one that asks for the same call twice in each of two episodes. The receipt `[n]` is of the call number `n`, two to an episode. -/

/-- Two calls with 50,000 for each. -/
def gives2 : List (BitVec 64) :=
  let act := BitVec.ofNat 64 7 :: Brain.ofKey request ++ [50_000, 0]
  [2, 11, 12] ++ List.replicate 6 0 ++ act ++ act ++ List.replicate 60 0
def answered : Host Reflex := host H terms me beacons proves fun r => match r with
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
  [13975633665547380144, 6449412999267993741, 1608294799411718367, 11631282771432111987, 14311870211898153384, 14266509326703355892, 11555734621300490330,
    14154595443366509589, 17081585449090465166, 16228113435962462696, 9501654970198123260]
#guard firsts callStates == callCommitments

/-! Another asset. Two letters ask for asset 7 in one epoch, whose cap is 1,000. -/

def assetMoves : List (Nat × Move Reflex) :=
  [(1, .fund 3_000_000), (1, .fundVec [(7#64, 5000)]), (2, .mail ⟨alice, [3, 250], 5000⟩), (3, .cut), (5, .crank none), (6, .collectAsset 0), (7, .mail ⟨alice, [3, 50], 5000⟩), (8, .cut),
    (10, .crank none), (70, .lapseAsset 0)]
def assetStates : List (Agent Reflex) := runs (host H terms me beacons) born assetMoves

#guard assetStates.length == 11
-- The first letter: 600 for Alice; 600 more would be over the cap; asset 8 has no cap; 250 and 100 are within it.
#guard assetStates[5]?.map (fun s => (s.assetVaults.map fun v => (v.asset, v.treasury, v.spent), s.assetDues.map (·.deltas))) ==
  some ([(7#64, 4050, 950)], [[(7#64, 600)], [(7#64, 250), (7#64, 100)]])
-- The second letter: 50 would be within the cap and the 100 after it not, so neither is paid. What Bob did not collect goes back, and lamports are not touched.
#guard assetStates.getLast?.map (fun s => (s.assetVaults.map fun v => (v.asset, v.treasury, v.spent), s.assetDues.length, s.memory, s.treasury, s.spent)) ==
  some ([(7#64, 4400, 950)], 0, [0, 0, 0, 0, 2], 3_000_000, 0)
-- Lamports are no other asset, an asset is funded with something, and one that the terms do not name is not taken.
#guard [[(0#64, 5)], [(7#64, 0)], [(8#64, 5)], []].all fun ds => (step (host H terms me beacons) terms 1 { mind } (.fundVec ds)).isNone
def assetCommitments : List Nat :=
  [14113798659646716713, 4208391444103151074, 3454451204943467951, 18338755843789500851, 11820881047574407900, 3478664432489648269, 9026967525275662012,
    1695209430380541860, 11979469780587662638, 1497827377435676784, 1482278295490283799]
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
  [13975633665547380144, 6449412999267993741, 3975859084190415115, 1947120576786258567, 8350297236478007442, 3113834083918269940]
#guard firsts brain3States == brain3Commitments

end Kat

#assert_std_axioms spend_debits_epoch_grant admits_eq_spend64 opens_unique draws_unique

end PanZk.Zkvm.SolanaSquared.Sovereign
