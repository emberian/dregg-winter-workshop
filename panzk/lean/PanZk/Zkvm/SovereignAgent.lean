-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import PanZk.Bushel.Soonvar
import Dsig.Compiler.FutamuraWordMembrane
import PanZk.ToolCall.Episode
import PanZk.Zkvm.SolanaSquaredShown
import PanZk.Zkvm.SovereignSpend

/-!
# An agent of SolanaSquared that nobody has the key of, and that anybody can run

The agent is a `VkAccount` whose key is its `Terms`. No secret goes with it: a leg of the account is one `Move`, which every receiver makes itself (`step`), and no consent to another key is ever accepted
(`keyless`). Its commitment is of an `Agent`: the mind, the memory, the letters that wait, its money and what it owes.

**An episode** takes three slots, and none of its steps asks who does it.

1. `mail`: a letter, with a fee for whoever runs the episode that answers it. The fee is never the agent's money.
2. `cut`: the letters that wait become a `Cut`. What the episode may read and spend is in it: the letters, the budget, the places for payments, the epoch's meter. Whatever others do afterwards changes none of it.
3. `crank`: from the second slot after the cut, anybody makes the episode. Its seed is of the cut and of the draw of **the first** slot after it (`Host.beacon (c.slot + 1)`). A rule that took any later
   slot would let whoever cranks pick one, and with it the outcome.

`episode_output_unique`: so there is one outcome of a cut, whoever cranks, whenever, and whatever anybody did in between. Two keepers who race make the same one, and there is nothing to lease, to dispute or to
slash.

**A mind is one of two things** (`Mind`). A `reflex` is run by every receiver, and its episode can be made by anybody once the draw is there (`crank_never_waits_for_anybody`). A `vk` is the key of a brain that no receiver
runs: whoever cranks shows the words that it gave (`Shown`) and a proof that they are what the brain gives on this prompt and this seed. The proof is of a function (`Host.Thinks`), so the keeper who makes it has
no choice either. If nobody makes the episode within `Terms.lapse` slots of the cut, because its draw or its proof did not come, anybody closes it (`Move.pass`, `withheld_draw_never_blocks`): nothing is done, and the fee
that waited goes to the treasury.

**The mind is not trusted**, of either kind. What the acts of an episode may spend is checked act by act (`admitted`, `SpendOk`), after the thought and outside it. So `reserve_never_touched` and `epoch_cap` hold of every mind, a new one included, and a change of mind has nothing to prove about them. It is the agent's own act, and waits for
`Terms.delay` slots in sight of everybody (`a_mind_is_its_own_choice`).

**Payments are left to be collected** (`Due`). An account of this ledger takes part in no transaction without its key's word, so an episode that paid others at once would wait for them. What nobody collects
goes back to the treasury (`Move.lapse`).

**What is outside the ledger is asked for with money** (`Act.ask`). The agent has no key of any service. It names a request by its digest and sets lamports aside; whoever has access makes the call and shows the
receipt (`Move.fulfil`), is paid, and the answer is a letter to the agent, from the request. `a_call_is_paid_on_a_receipt`: that money goes nowhere else, and back when nobody answers.

Each call has a number of its own (`Ask`): the episode that asked for it and the place among that episode's acts. No agent has two calls of one number (`Good.apart`). A receipt is of one number (`Answer`), so it
pays once (`receipt_pays_once`), however often the agent asks for the same request, and it asks nothing of the order in which calls are answered (`fulfil_iff`, `fulfil_commutes_out_of_order`).
The keeper and service agree on a 32-byte context before the request. It binds the agent, offer number, request digest and keeper (`SovereignCall.askContext`).
The service signs this context and the request and response roots of its own TLS session. The host checks that signature and a WitnessedCall proof over the same roots.
`SovereignCall.readOrigin` models these two checks as parameters of the receiver. `SovereignCall.origin_pays_once` covers a second proof for the same context.

**What is assumed.** `Host.beacon` is a function: a slot has one draw. The draws are of the agent's own terms (`SovereignReflex`, `Terms.Draws`, `draws_unique`): each root that the terms name is of a tree with a secret for
every slot. They are fixed when the trees are made, so nobody grinds them. Whoever has the secrets under all roots knows every draw beforehand, and can choose letters and the slot of a cut by it. Whoever alone has those
under one root can keep a slot's to itself after it has seen the others', and with it that one episode from being made: it is passed over then, and everybody sees which secret is missing. This costs it nothing else. That a receiver runs `step` is `FloorSound` for `agentFloor`, as for any key.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign

set_option autoImplicit false

/-- Per-asset reserve floor and epoch cap for non-native `DeltaVec` sub-assets (`asset ≠ native`). -/
structure AssetCap where
  asset : Asset
  reserve : Nat
  epochCap : Nat
  deriving DecidableEq, Repr

/-- Per-asset free treasury balance and current-epoch spend for non-native `DeltaVec` sub-assets. -/
structure AssetVault where
  asset : Asset
  treasury : Nat
  spent : Nat
  deriving DecidableEq, Repr

/-- One non-native asset waiting to be collected or lapsed. Its entries add up. -/
structure AssetDue where
  to : Key
  deltas : List (Asset × Nat)
  last : Nat
  deriving DecidableEq, Repr

/-- What an agent pays for a brain that takes the same public words for less: lamports for each unit of weight saved, and what a product, an AND row, a shifted term and a table read weigh. -/
structure BrainAsks where
  reward : Nat
  mul : Nat
  and : Nat
  shifted : Nat
  shout : Nat
  deriving DecidableEq, Repr

/-- What an agent is for good: the account's key is the digest of this. -/
structure Terms where
  /-- The least fee of a letter. -/
  least : Nat
  /-- Lamports of the treasury that no act takes. -/
  reserve : Nat
  /-- What the agent may spend in an epoch, and the slots of one. -/
  epochCap : Nat
  epochSlots : Nat
  /-- What it pays for an episode that no letter pays for. -/
  bounty : Nat
  /-- Letters that wait, and payments that nobody has collected, at most. -/
  room : Nat
  /-- Words of a letter, and of the memory, at most. -/
  words : Nat
  /-- Slots after its cut in which a payment can be collected before it may go back. -/
  lapse : Nat
  /-- Slots from an episode's cut until the mind that it chose can be put in. -/
  delay : Nat
  /-- Non-native `DeltaVec` sub-asset reserve floors and epoch caps (`asset ≠ native`). -/
  assetCaps : List AssetCap := []
  /-- Admitted `1st Futamura` residual `SLBC` membrane VKs (`SoonPortHeader.constraintBookVk`). -/
  soonVks : List Digest := []
  /-- What it pays for a cheaper brain, if it pays for one (`PanZk.ZkLean.AutonomousBountyLoop.Upgrades`). -/
  asks : Option BrainAsks := none
  /-- The beacon of its episodes: the roots of trees that have a secret for each slot below `2 ^ depth` (`SovereignReflex`, `Opens`). -/
  depth : Nat := 0
  roots : List Digest := []
  deriving DecidableEq, Repr

/-- Look up `(epochCap, reserve)` for asset `a` (`(0, 0)` when `a ≠ native` is unconfigured, refusing spends). -/
def Terms.boundsAt (T : Terms) (a : Asset) : Nat × Nat :=
  if a = native then (T.epochCap, T.reserve)
  else match T.assetCaps.find? (·.asset == a) with
    | some c => (c.epochCap, c.reserve)
    | none => (0, 0)

def Terms.epochCapAt (T : Terms) (a : Asset) : Nat := (T.boundsAt a).1
def Terms.reserveAt (T : Terms) (a : Asset) : Nat := (T.boundsAt a).2

private def le8Bytes (n : Nat) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat ((n / 256 ^ i) % 256)

private def numBytes : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * numBytes bs

private def frameBytes (b : List UInt8) : List UInt8 :=
  le8Bytes b.length ++ b

/-- Canonical Mosaic VK digest (`TurboSHAKE256("SSQMOSVK1" || mosaicSubcubeDesc || gbfStructureRoot)`),
matching `digest50 "SSQMOSVK1" [mosaicSubcubeDesc, gbfStructureRoot]`. -/
def mosaicVkDigest (mosaicSubcubeDesc gbfStructureRoot : List UInt8) : Digest :=
  let pre := frameBytes "SSQMOSVK1".toUTF8.data.toList ++
    frameBytes mosaicSubcubeDesc ++ frameBytes gbfStructureRoot
  BitVec.ofNat 400 (numBytes (Dsig.Emit.turboShake256List pre 0x1f 50))

private def encodeMembraneExprBytes : Dsig.Compiler.FutamuraWordMembrane.MembraneExpr → List UInt8
  | .pubStatic i => le8Bytes 0 ++ le8Bytes i
  | .hiddenState i => le8Bytes 1 ++ le8Bytes i
  | .hole i => le8Bytes 2 ++ le8Bytes i
  | .const64 v => le8Bytes 3 ++ le8Bytes v.toNat
  | .binOp op a b =>
    let tag := match op with
      | .add64 => 10 | .sub64 => 11 | .mul64 => 12 | .and64 => 13
      | .or64 => 14 | .xor64 => 15 | .ltu64 => 16 | .eq64 => 17
    le8Bytes tag ++ encodeMembraneExprBytes a ++ encodeMembraneExprBytes b
  | .shiftOp op a k =>
    let tag := match op with | .shl64 => 20 | .lsr64 => 21
    le8Bytes tag ++ le8Bytes k ++ encodeMembraneExprBytes a
  | .gamma c t f =>
    le8Bytes 30 ++ encodeMembraneExprBytes c ++ encodeMembraneExprBytes t ++ encodeMembraneExprBytes f
  | .lutLookup tid i =>
    le8Bytes 40 ++ le8Bytes tid ++ encodeMembraneExprBytes i

private def tablesBytes (tables : List (List Dsig.Compiler.WRegion.Word64)) : List UInt8 :=
  le8Bytes tables.length ++ tables.flatMap fun t => le8Bytes t.length ++ t.flatMap fun w => le8Bytes w.toNat

/-- Canonical `"SSQMOSVK1"` VK digest of a `1st Futamura` specialized `ResidualCircuitVk` and the lookup tables it was
specialized against. The tables are in the structure root: the outputs of a key read them (`lutLookup`), so the same
outputs over other tables are another key. -/
def residualMosaicVkDigest (tables : List (List Dsig.Compiler.WRegion.Word64))
    (vk : Dsig.Compiler.FutamuraWordMembrane.ResidualCircuitVk) : Digest :=
  let subcubeDesc := [vk.numHiddenState, vk.numHoles, vk.gateCount, vk.lutCount].flatMap le8Bytes
  let gbfRoot := tablesBytes tables ++ le8Bytes vk.residualOutputs.length ++
    vk.residualOutputs.flatMap encodeMembraneExprBytes
  mosaicVkDigest subcubeDesc gbfRoot

/-- Gate a `SoonPortHeader` against a list of `1st Futamura` residual `SLBC` membrane VKs under `"SSQMOSVK1"`: its
constraint book is the digest of one of them. An agent whose `Terms.soonVks` are these digests admits a `soon` act
exactly when this holds (`admits_soon_eq_gate`). -/
def futamuraSoonGate (tables : List (List Dsig.Compiler.WRegion.Word64))
    (vks : List Dsig.Compiler.FutamuraWordMembrane.ResidualCircuitVk)
    (hdr : PanZk.Bushel.Soonvar.SoonPortHeader) : Bool :=
  (vks.map (residualMosaicVkDigest tables)).contains hdr.constraintBookVk

/-- By `FutamuraWordMembrane.residualVk_two_owners`, pinning one owner's residual `SLBC` VK in
`Terms.soonVks` (or `futamuraSoonGate`) admits `SoonPortHeader` promises for any second owner's
private state under the same public policy specialization without leaking hidden owner words, while
evaluating to that second owner's true policy outputs. -/
theorem futamuraSoonGate_two_owners
    (H : List UInt8 → Dsig.Digest50)
    (tables : List (List Dsig.Compiler.WRegion.Word64))
    (spec : Dsig.Compiler.FutamuraWordMembrane.BushelMembraneSpec)
    (pub owner₁ owner₂ holes : List Dsig.Compiler.WRegion.Word64)
    (salt₁ salt₂ : Vector Dsig.Compiler.WRegion.Word64 4)
    (vks : List Dsig.Compiler.FutamuraWordMembrane.ResidualCircuitVk)
    (hdr : PanZk.Bushel.Soonvar.SoonPortHeader)
    (hMem : (Dsig.Compiler.FutamuraWordMembrane.captureBushelMembrane H tables spec pub owner₁ salt₁).vkResidual ∈ vks)
    (hHdr : hdr.constraintBookVk =
      residualMosaicVkDigest tables (Dsig.Compiler.FutamuraWordMembrane.captureBushelMembrane H tables spec pub owner₂ salt₂).vkResidual) :
    futamuraSoonGate tables vks hdr = true ∧
    Dsig.Compiler.FutamuraWordMembrane.evalMembraneOutputs tables [] owner₂ holes
      (Dsig.Compiler.FutamuraWordMembrane.captureBushelMembrane H tables spec pub owner₁ salt₁).vkResidual.residualOutputs =
      Dsig.Compiler.FutamuraWordMembrane.evalMembraneOutputs tables pub owner₂ holes spec.outputs := by
  have hVkEq :
      (Dsig.Compiler.FutamuraWordMembrane.captureBushelMembrane H tables spec pub owner₁ salt₁).vkResidual =
      (Dsig.Compiler.FutamuraWordMembrane.captureBushelMembrane H tables spec pub owner₂ salt₂).vkResidual := rfl
  have hTwo := (Dsig.Compiler.FutamuraWordMembrane.residualVk_two_owners tables spec pub owner₁ owner₂ holes).1.2
  refine ⟨?_, hTwo⟩
  unfold futamuraSoonGate
  rw [List.contains_iff_mem]
  exact List.mem_map.2 ⟨_, hMem, by rw [hVkEq, hHdr]⟩

/-- A mind: one that every receiver runs, or the key of a brain, whose thoughts are shown with a proof. -/
inductive Mind (R : Type) where
  | reflex (r : R)
  | vk (brain : Digest)
  deriving DecidableEq, Repr

structure Letter where
  sender : Key
  words : List Nat
  fee : Nat
  deriving DecidableEq, Repr

/-- What a thought asks for. -/
inductive Act where
  /-- Lamports to an account of the ledger, and to an address of L1. -/
  | pay (to : Key) (n : Nat)
  | send (to : Key) (n : Nat)
  /-- A letter to another agent, with its fee. -/
  | write (to : Key) (words : List Nat) (fee : Nat)
  /-- Wake up so many slots after the cut. -/
  | wake (after : Nat)
  /-- Take the mind with this digest. -/
  | become (mind : Digest)
  /-- A `Soonvar` promise header gated by `Terms.soonVks` (`FutamuraWordMembrane` residual `SLBC` VK). -/
  | soon (hdr : PanZk.Bushel.Soonvar.SoonPortHeader)
  /-- Lamports for whoever shows a receipt of the call `request`. -/
  | ask (request : Digest) (n : Nat)
  /-- Multi-asset `DeltaVec` payment of non-native sub-assets (`asset ≠ native`). -/
  | payVec (to : Key) (deltas : List (Asset × Nat))
  deriving DecidableEq, Repr

/-- What comes of thinking: the memory after, and the acts. -/
structure Thought where
  memory : List Nat
  acts : List Act
  deriving DecidableEq, Repr

/-- What a keeper shows of a brain's thought: the words that it gave, and the proof. -/
structure Shown where
  words : List (BitVec 64)
  proof : List UInt8
  deriving DecidableEq, Repr

/-- The number of a call: the episode that asked for it, and its place among that episode's acts. -/
structure Ask where
  episode : Nat
  place : Nat
  deriving DecidableEq, Repr

/-- What a receipt says: the call with the digest `request` was made for this number, by whom, and what the answer was. -/
structure Answer where
  request : Digest
  ask : Ask
  keeper : Key
  words : List Nat
  deriving DecidableEq, Repr

/-- How a payment leaves the account. -/
inductive Way where
  | here
  | above
  | letter (words : List Nat)
  /-- For a receipt of the call that `Due.to` is the digest of, made for this number. -/
  | call (ask : Ask)
  deriving DecidableEq, Repr

/-- A payment that waits to be collected. -/
structure Due where
  to : Key
  lamports : Nat
  way : Way
  /-- After this slot it may go back. -/
  last : Nat
  deriving DecidableEq, Repr

/-- All that an episode reads beside the mind and the memory, as it was when the letters were cut off. -/
structure Cut where
  slot : Nat
  letters : List Letter
  /-- It is also the wakeup that the agent asked for. -/
  woke : Bool
  /-- What whoever makes the episode gets. It is set aside. -/
  reward : Nat
  budget : Nat
  places : Nat
  /-- Frozen non-native asset spend meters, budgets, and remaining `AssetDue` places at the cut. -/
  assetSpent : List (Asset × Nat) := []
  assetBudgets : List (Asset × Nat) := []
  assetPlaces : Nat := 0
  deriving DecidableEq, Repr

variable {M : Type}

structure Agent (M : Type) where
  mind : Mind M
  memory : List Nat := []
  /-- Episodes made. -/
  episode : Nat := 0
  inbox : List Letter := []
  cut : Option Cut := none
  treasury : Nat := 0
  /-- The epoch of the last cut, and what was spent in it. -/
  epoch : Nat := 0
  spent : Nat := 0
  wakeAt : Option Nat := none
  dues : List Due := []
  /-- The mind it chose, and from which slot on it can be put in. -/
  next : Option (Digest × Nat) := none
  /-- Non-native `DeltaVec` sub-asset vaults and pending `AssetDue`s. -/
  assetVaults : List AssetVault := []
  assetDues : List AssetDue := []
  deriving DecidableEq, Repr

/-- Non-native sub-asset helpers on association lists and `Agent`. -/
def assocGet (xs : List (Asset × Nat)) (a : Asset) : Nat :=
  match xs.find? (·.1 == a) with
  | some (_, v) => v
  | none => 0

def assocSet (xs : List (Asset × Nat)) (a : Asset) (v : Nat) : List (Asset × Nat) :=
  match xs with
  | [] => [(a, v)]
  | (k, old) :: rest => if k == a then (a, v) :: rest else (k, old) :: assocSet rest a v

def vaultGet (vs : List AssetVault) (a : Asset) : Nat × Nat :=
  match vs.find? (·.asset == a) with
  | some v => (v.treasury, v.spent)
  | none => (0, 0)

def vaultSet (vs : List AssetVault) (a : Asset) (tr sp : Nat) : List AssetVault :=
  match vs with
  | [] => [⟨a, tr, sp⟩]
  | v :: rest => if v.asset == a then ⟨a, tr, sp⟩ :: rest else v :: vaultSet rest a tr sp

def deltaSumAt (deltas : List (Asset × Nat)) (a : Asset) : Nat :=
  ((deltas.filter (·.1 == a)).map (·.2)).sum

def assetOwedAt (dues : List AssetDue) (a : Asset) : Nat :=
  (dues.map fun d => deltaSumAt d.deltas a).sum

def Agent.treasuryAt (s : Agent M) (a : Asset) : Nat :=
  if a = native then s.treasury else (vaultGet s.assetVaults a).1

def Agent.spentAt (s : Agent M) (a : Asset) : Nat :=
  if a = native then s.spent else (vaultGet s.assetVaults a).2

def resetVaultEpoch (sameEpoch : Bool) (vs : List AssetVault) : List AssetVault :=
  if sameEpoch then vs else vs.map fun v => { v with spent := 0 }

def fundVaults : List AssetVault → List (Asset × Nat) → List AssetVault
  | vs, [] => vs
  | vs, (a, n) :: rest =>
    let (tr, sp) := vaultGet vs a
    fundVaults (vaultSet vs a (tr + n) sp) rest

def debitVaults : List AssetVault → List (Asset × Nat) → List AssetVault
  | vs, [] => vs
  | vs, (a, n) :: rest =>
    let (tr, sp) := vaultGet vs a
    debitVaults (vaultSet vs a (tr - n) (sp + n)) rest

/-- What an episode is asked: its seed is of all of this. -/
structure Prompt (M : Type) where
  episode : Nat
  mind : Mind M
  memory : List Nat
  spent : Nat
  cut : Cut

/-- What is around an agent. -/
structure Host (M : Type) where
  /-- The draw of the ledger's slot `t`. -/
  beacon : Nat → Option Digest
  seed : Prompt M → Digest → Digest
  /-- A reflex on a prompt and its seed. -/
  think : M → Prompt M → Digest → Thought
  /-- Whether this is a proof that the brain with this key gives these words on the prompt and its seed. -/
  verify : Digest → Prompt M → Digest → Shown → Bool
  /-- The thought that a brain's words are. -/
  read : List (BitVec 64) → Thought
  /-- What a receipt says, if it is one of a call that this agent asked for. -/
  answers : List UInt8 → Option Answer
  digest : Mind M → Digest

/-- The thought that a receiver takes. It runs a reflex itself, and of a brain it checks what is shown. -/
def Host.thought (H : Host M) (p : Prompt M) (seed : Digest) (shown : Option Shown) : Option Thought :=
  match p.mind, shown with
  | .reflex r, none => some (H.think r p seed)
  | .vk d, some x => if H.verify d p seed x = true then some (H.read x.words) else none
  | _, _ => none

inductive Move (M : Type) where
  | mail (l : Letter)
  | fund (n : Nat)
  | cut
  /-- With what is shown of a brain's thought; of a reflex there is nothing to show. -/
  | crank (shown : Option Shown)
  /-- Nobody proved the episode in time. -/
  | pass
  /-- The payment at this place leaves. -/
  | collect (i : Nat)
  /-- `keeper` shows a receipt of a call, and has what was set aside for it. -/
  | fulfil (keeper : Key) (receipt : List UInt8)
  | lapse (i : Nat)
  | adopt (m : Mind M)
  /-- Fund non-native multi-asset `DeltaVec` balances (`a ≠ native`), of assets that the terms name: no other is ever spent, and an agent has a vault for each of those
  and no more. -/
  | fundVec (deltas : List (Asset × Nat))
  /-- Collect or lapse one non-native asset payment. -/
  | collectAsset (i : Nat)
  | lapseAsset (i : Nat)

/-! ## The meter -/

/-- Transactional per-asset `SpendOk` fold over a multi-asset `DeltaVec` outflow `deltas`. -/
def trySpendAssetDeltas (T : Terms) :
    List (Asset × Nat) → List (Asset × Nat) → List (Asset × Nat) →
      Option (List (Asset × Nat) × List (Asset × Nat))
  | sp, bg, [] => some (sp, bg)
  | sp, bg, (a, n) :: rest =>
    let (cap, res) := T.boundsAt a
    let sA := assocGet sp a
    let bA := assocGet bg a
    if a != native && decide (0 < n ∧ SpendOk sA n cap bA res) then
      trySpendAssetDeltas T (assocSet sp a (sA + n)) (assocSet bg a (bA - n)) rest
    else none

/-- What is left of an episode's means. -/
structure Purse where
  spent : Nat
  budget : Nat
  places : Nat
  assetSpent : List (Asset × Nat) := []
  assetBudget : List (Asset × Nat) := []
  assetPlaces : Nat := 0

def Act.cost : Act → Option Nat
  | .pay _ n | .send _ n | .write _ _ n | .ask _ n => some n
  | .wake _ | .become _ | .soon _ | .payVec _ _ => none

/-- One Step amount per asset, in the order in which the assets first occur. -/
def assetTotals (ds : List (Asset × Nat)) : List (Asset × Nat) :=
  (ds.map Prod.fst).eraseDups.map fun a => (a, deltaSumAt ds a)

def Purse.admits (T : Terms) (p : Purse) (a : Act) : Bool :=
  match a with
  | .soon hdr => T.soonVks.contains hdr.constraintBookVk
  | .payVec _ deltas =>
    let totals := assetTotals deltas
    !deltas.isEmpty && decide (totals.length ≤ p.assetPlaces) && totals.all (fun d => decide (d.2 < 2 ^ 62)) &&
      (trySpendAssetDeltas T p.assetSpent p.assetBudget deltas).isSome
  | _ =>
    match a.cost with
    | none => true
    | some n => decide (0 < n ∧ SpendOk p.spent n T.epochCap p.budget T.reserve ∧ 0 < p.places)

def Purse.after (T : Terms) (p : Purse) (a : Act) : Purse :=
  match a with
  | .payVec _ deltas =>
    match trySpendAssetDeltas T p.assetSpent p.assetBudget deltas with
    | some (sp', bg') =>
      { p with assetSpent := sp', assetBudget := bg', assetPlaces := p.assetPlaces - (assetTotals deltas).length }
    | none => p
  | _ =>
    match a.cost with
    | none => p
    | some n => { p with spent := p.spent + n, budget := p.budget - n, places := p.places - 1 }

/-- The acts that are done, in order. One that is not admitted spends nothing, and the next sees the same purse. -/
def admitted (T : Terms) : Purse → List Act → List Act
  | _, [] => []
  | p, a :: as => if p.admits T a then a :: admitted T (p.after T a) as else admitted T p as

def paid (as : List Act) : Nat := (as.map fun a => a.cost.getD 0).sum

def paidAssets (as : List Act) : List (Asset × Nat) :=
  as.flatMap fun
    | .payVec _ ds => ds
    | _ => []

def assetDuesOf (last : Nat) (as : List Act) : List AssetDue :=
  as.flatMap fun
    | .payVec to ds =>
      match assetTotals ds with
      | [_] => [⟨to, ds, last⟩] -- retain the existing encoding for a single asset
      | totals => totals.map fun d => ⟨to, [d], last⟩
    | _ => []

/-- The number of places charged by admission is exactly the number appended at the crank. -/
theorem payVec_places (last : Nat) (to : Key) (ds : List (Asset × Nat)) :
    (assetDuesOf last [.payVec to ds]).length = (assetTotals ds).length := by
  simp only [assetDuesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  split <;> simp_all

/-- For a multi-asset act, each asset named gets its own collectable total with the same
beneficiary and deadline. Repeating an asset does not create a separate payment. -/
theorem payVec_collectable (last : Nat) (to : Key) (ds : List (Asset × Nat))
    (multi : 2 ≤ (assetTotals ds).length) (a : Asset) (mem : a ∈ ds.map Prod.fst) :
    (⟨to, [(a, deltaSumAt ds a)], last⟩ : AssetDue) ∈ assetDuesOf last [.payVec to ds] := by
  have total : (a, deltaSumAt ds a) ∈ assetTotals ds :=
    List.mem_map.mpr ⟨a, List.mem_eraseDups.mpr mem, rfl⟩
  simp only [assetDuesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  split
  · rename_i _ one
    simp [one] at multi
  · exact List.mem_map.mpr ⟨_, total, rfl⟩

#guard (assetDuesOf 53 [.payVec 1#400 [(9#64, 10), (7#64, 20), (9#64, 3), (8#64, 5)]]).map (·.deltas) ==
  [[(9#64, 13)], [(7#64, 20)], [(8#64, 5)]]

def dueOf (last : Nat) (ask : Ask) : Act → Option Due
  | .pay to n => some ⟨to, n, .here, last⟩
  | .send to n => some ⟨to, n, .above, last⟩
  | .write to ws n => some ⟨to, n, .letter ws, last⟩
  | .ask request n => some ⟨request, n, .call ask, last⟩
  | .wake _ | .become _ | .soon _ | .payVec _ _ => none

/-- The payments of an episode's acts, the first of which has the place `k`. -/
def duesOf (last episode : Nat) : Nat → List Act → List Due
  | _, [] => []
  | k, a :: as => (dueOf last ⟨episode, k⟩ a).toList ++ duesOf last episode (k + 1) as

/-- The number of the call that a payment is for. -/
def Due.ask (d : Due) : Option Ask := match d.way with | .call a => some a | _ => none

/-- Whether a payment is for the call that was answered. -/
def Due.isFor (a : Answer) (d : Due) : Bool := decide (d.to = a.request ∧ d.way = .call a.ask)

/-! ## The moves -/

def fees (l : List Letter) : Nat := (l.map (·.fee)).sum
def owed (l : List Due) : Nat := (l.map (·.lamports)).sum

/-- All that the account must hold for the agent to be what it says. -/
def Agent.held (s : Agent M) : Nat := s.treasury + fees s.inbox + ((s.cut.map (·.reward)).getD 0) + owed s.dues

/-- The numbers of the calls that wait. -/
def Agent.calls (s : Agent M) : List Ask := s.dues.filterMap Due.ask

/-- The payment that waits for this answer. -/
def Agent.owes (s : Agent M) (a : Answer) : Option Due := s.dues.find? (·.isFor a)

def Agent.asks (s : Agent M) (c : Cut) : Prompt M := ⟨s.episode, s.mind, s.memory, s.spent, c⟩

/-- Wakeups are no further off than this. -/
def horizon : Nat := 2 ^ 32

/-- What an episode comes to. -/
structure Outcome where
  memory : List Nat
  acts : List Act

def Purse.ofPrompt (p : Prompt M) : Purse :=
  ⟨p.spent, p.cut.budget, p.cut.places, p.cut.assetSpent, p.cut.assetBudgets, p.cut.assetPlaces⟩

def outcome (T : Terms) (p : Prompt M) (t : Thought) : Outcome :=
  ⟨t.memory.take T.words, admitted T (Purse.ofPrompt p) t.acts⟩

def Outcome.wakes (o : Outcome) (c : Cut) : Option Nat :=
  (o.acts.filterMap fun | .wake k => some (c.slot + min k horizon) | _ => none).getLast?

def Outcome.becomes (o : Outcome) : Option Digest :=
  (o.acts.filterMap fun | .become d => some d | _ => none).getLast?

/-- Admitted `SoonPortHeader` promises emitted by an episode. -/
def Outcome.soons (o : Outcome) : List PanZk.Bushel.Soonvar.SoonPortHeader :=
  o.acts.filterMap fun | .soon hdr => some hdr | _ => none

/-- The agent after the episode of the cut `c` with this outcome. -/
def Agent.finish (T : Terms) (s : Agent M) (c : Cut) (o : Outcome) : Agent M :=
  { s with
    memory := o.memory, episode := s.episode + 1, cut := none, treasury := s.treasury - paid o.acts, spent := s.spent + paid o.acts
    wakeAt := (o.wakes c).orElse fun _ => if c.woke then none else s.wakeAt
    dues := s.dues ++ duesOf (c.slot + T.lapse) s.episode 0 o.acts
    next := (o.becomes.map (·, c.slot + T.delay)).orElse fun _ => s.next
    assetVaults := debitVaults s.assetVaults (paidAssets o.acts)
    assetDues := s.assetDues ++ assetDuesOf (c.slot + T.lapse) o.acts }

def Agent.due (s : Agent M) (slot : Nat) : Bool := (s.wakeAt.map fun w => decide (w ≤ slot)).getD false

/-- What of this epoch's cap is used at `slot`. -/
def Agent.used (T : Terms) (s : Agent M) (slot : Nat) : Nat := if slot / T.epochSlots = s.epoch then s.spent else 0

/-- Whether `slot` still has a beacon draw at `slot + 1` (`slot + 1 < 2 ^ T.depth` whenever a beacon depth is configured). -/
def Terms.withinBeacon (T : Terms) (slot : Nat) : Prop := T.depth = 0 ∨ slot + 1 < 2 ^ T.depth

instance (T : Terms) (slot : Nat) : Decidable (T.withinBeacon slot) :=
  inferInstanceAs (Decidable (T.depth = 0 ∨ slot + 1 < 2 ^ T.depth))

def Agent.cutOff (T : Terms) (s : Agent M) (slot : Nat) : Option (Agent M) :=
  let places := T.room - s.dues.length
  let aPlaces := T.room - s.assetDues.length
  let vaults := resetVaultEpoch (slot / T.epochSlots == s.epoch) s.assetVaults
  let aSpent := vaults.map fun v => (v.asset, v.spent)
  let aBudgets := vaults.map fun v => (v.asset, v.treasury)
  if s.cut.isSome ∨ ¬ T.withinBeacon slot then none
  else if s.inbox ≠ [] then
    some { s with inbox := [], epoch := slot / T.epochSlots, spent := s.used T slot, assetVaults := vaults,
                  cut := some ⟨slot, s.inbox, s.due slot, fees s.inbox, s.treasury, places, aSpent, aBudgets, aPlaces⟩ }
  else if s.due slot = true ∧ 0 < T.bounty ∧ SpendOk (s.used T slot) T.bounty T.epochCap s.treasury T.reserve then
    some { s with treasury := s.treasury - T.bounty, epoch := slot / T.epochSlots, spent := s.used T slot + T.bounty, assetVaults := vaults,
                  cut := some ⟨slot, [], true, T.bounty, s.treasury - T.bounty, places, aSpent, aBudgets, aPlaces⟩ }
  else none

/-- Whether an episode of the cut `c` can still be made: for `Terms.lapse` slots, whatever the mind is. Whoever has the beacon's secrets may keep one to itself, and a brain may have nobody who runs it. -/
def Agent.open_ (T : Terms) (_ : Agent M) (c : Cut) (slot : Nat) : Bool := decide (slot ≤ c.slot + T.lapse)

/-- The agent after a cut whose episode nobody proved. -/
def Agent.passed (s : Agent M) (c : Cut) : Agent M :=
  { s with episode := s.episode + 1, cut := none, treasury := s.treasury + c.reward, wakeAt := if c.woke then none else s.wakeAt }

/-- What of a call's payment comes back as the fee of its answer. -/
def Terms.reply (T : Terms) (n : Nat) : Nat := min T.least n

/-- **The agent's rule**, for a leg in the ledger's slot `slot`. -/
def step (H : Host M) (T : Terms) (slot : Nat) (s : Agent M) : Move M → Option (Agent M)
  | .mail l => if T.least ≤ l.fee ∧ l.words.length ≤ T.words ∧ s.inbox.length < T.room ∧ T.withinBeacon slot then some { s with inbox := s.inbox ++ [l] } else none
  | .fund n => some { s with treasury := s.treasury + n }
  | .cut => s.cutOff T slot
  | .crank shown =>
    match s.cut with
    | none => none
    | some c =>
      if c.slot + 2 ≤ slot ∧ s.open_ T c slot = true then
        (H.beacon (c.slot + 1)).bind fun b => (H.thought (s.asks c) (H.seed (s.asks c) b) shown).map fun t => s.finish T c (outcome T (s.asks c) t)
      else none
  | .pass =>
    match s.cut with
    | none => none
    | some c => if s.open_ T c slot = false then some (s.passed c) else none
  | .collect i => (s.dues[i]?).bind fun d => if d.ask.isSome then none else some { s with dues := s.dues.eraseIdx i }
  | .fulfil keeper receipt => (H.answers receipt).bind fun a => (s.owes a).bind fun d =>
      if a.keeper = keeper ∧ s.inbox.length < T.room then
        some { s with dues := s.dues.erase d, inbox := s.inbox ++ [⟨d.to, a.words.take T.words, T.reply d.lamports⟩] }
      else none
  | .lapse i => (s.dues[i]?).bind fun d => if d.last < slot then some { s with dues := s.dues.eraseIdx i, treasury := s.treasury + d.lamports } else none
  | .adopt m =>
    match s.next, s.cut with
    | some (d, from_), none => if H.digest m = d ∧ from_ ≤ slot then some { s with mind := m, next := none } else none
    | _, _ => none
  | .fundVec deltas =>
    if !deltas.isEmpty && deltas.all (fun (a, n) => a != native && decide (0 < n) && T.assetCaps.any (·.asset == a)) then
      some { s with assetVaults := fundVaults s.assetVaults deltas }
    else none
  | .collectAsset i =>
    (s.assetDues[i]?).map fun _ => { s with assetDues := s.assetDues.eraseIdx i }
  | .lapseAsset i =>
    (s.assetDues[i]?).bind fun d =>
      if d.last < slot then
        some { s with assetDues := s.assetDues.eraseIdx i, assetVaults := fundVaults s.assetVaults d.deltas }
      else none

/-- What the account gains in native lamports by a move. -/
def Move.gain (H : Host M) (T : Terms) (s : Agent M) : Move M → Int
  | .mail l => l.fee
  | .fund n => n
  | .crank _ => -((s.cut.map (·.reward)).getD 0 : Nat)
  | .collect i => -((s.dues[i]?.map (·.lamports)).getD 0 : Nat)
  | .fulfil _ r => -((((H.answers r).bind s.owes).map fun d => d.lamports - T.reply d.lamports).getD 0 : Nat)
  | _ => 0

/-- Multi-asset `DeltaVec` net gain at asset `a` for a move. -/
def Move.gainAt (H : Host M) (T : Terms) (s : Agent M) (m : Move M) (a : Asset) : Int :=
  if a = native then m.gain H T s
  else match m with
    | .fundVec deltas => (deltaSumAt deltas a : Int)
    | .collectAsset i => -(((s.assetDues[i]?.map fun d => deltaSumAt d.deltas a).getD 0 : Nat) : Int)
    | _ => 0

/-- What is true of an agent from its first state on (`Good.genesis`). -/
structure Good (T : Terms) (s : Agent M) : Prop where
  cap : s.spent ≤ T.epochCap
  dues : s.dues.length ≤ T.room
  inbox : s.inbox.length ≤ T.room
  cut : ∀ c, s.cut = some c → c.budget ≤ s.treasury ∧ s.dues.length + c.places ≤ T.room
  /-- The calls that wait were asked for in episodes that are made, so the next one's numbers are new. -/
  made : ∀ a ∈ s.calls, a.episode < s.episode
  /-- No two calls that wait have one number. -/
  apart : s.calls.Nodup

theorem Good.genesis (T : Terms) (m : Mind M) : Good T { mind := m : Agent M } :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ h => (nomatch h), fun _ h => (nomatch h), List.nodup_nil⟩

/-! ## What the meter keeps, of any acts -/

theorem owed_append (a b : List Due) : owed (a ++ b) = owed a + owed b := by simp [owed]
theorem fees_append (a b : List Letter) : fees (a ++ b) = fees a + fees b := by simp [fees]

theorem owed_duesOf (last e : Nat) : ∀ (as : List Act) (k : Nat), owed (duesOf last e k as) = paid as
  | [], _ => rfl
  | a :: as, k => by
    have ih := owed_duesOf last e as (k + 1)
    rw [duesOf, owed_append, ih]
    cases a <;> simp [owed, paid, dueOf, Act.cost]

theorem Purse.after_none_fields (T : Terms) (p : Purse) (a : Act) (h : a.cost = none) :
    (p.after T a).spent = p.spent ∧ (p.after T a).budget = p.budget ∧ (p.after T a).places = p.places := by
  cases a with
  | payVec to ds =>
    simp only [Purse.after]
    cases trySpendAssetDeltas T p.assetSpent p.assetBudget ds <;> simp
  | _ => simp [Purse.after, h]

theorem Purse.admits_of_cost_some (T : Terms) (p : Purse) (a : Act) (n : Nat) (h : a.cost = some n) :
    p.admits T a = decide (0 < n ∧ SpendOk p.spent n T.epochCap p.budget T.reserve ∧ 0 < p.places) ∧
      p.after T a = { p with spent := p.spent + n, budget := p.budget - n, places := p.places - 1 } := by
  cases a <;> simp [Act.cost] at h <;> subst h <;> simp [Purse.admits, Purse.after, Act.cost]

/-- Of a purse and any acts: what those that are done cost was there, above the reserve and within the epoch's cap, and there are places for all of their payments. -/
theorem admitted_fits (T : Terms) (last e : Nat) : ∀ (as : List Act) (p : Purse) (k : Nat),
    paid (admitted T p as) ≤ p.budget ∧ min p.budget T.reserve ≤ p.budget - paid (admitted T p as) ∧
      p.spent + paid (admitted T p as) ≤ max p.spent T.epochCap ∧ (duesOf last e k (admitted T p as)).length ≤ p.places
  | [], p, k => by simp [admitted, paid, duesOf]; omega
  | a :: as, p, k => by
    unfold admitted
    split
    · rename_i ok
      cases h : a.cost with
      | none =>
        have ih := admitted_fits T last e as (p.after T a) (k + 1)
        obtain ⟨hs, hb, hp⟩ := Purse.after_none_fields T p a h
        rw [hs, hb, hp] at ih
        have d : dueOf last ⟨e, k⟩ a = none := by cases a <;> simp_all [Act.cost, dueOf]
        simpa [paid, h, d, duesOf] using ih
      | some n =>
        obtain ⟨hadm, haft⟩ := Purse.admits_of_cost_some T p a n h
        rw [hadm] at ok
        have ok : 0 < n ∧ SpendOk p.spent n T.epochCap p.budget T.reserve ∧ 0 < p.places := of_decide_eq_true ok
        unfold SpendOk at ok
        have d : ∃ x, dueOf last ⟨e, k⟩ a = some x := by cases a <;> simp_all [Act.cost, dueOf]
        obtain ⟨x, d⟩ := d
        obtain ⟨p', hp'⟩ : ∃ p', p' = p.after T a := ⟨_, rfl⟩
        have hs : p'.spent = p.spent + n := by rw [hp', haft]
        have hb : p'.budget = p.budget - n := by rw [hp', haft]
        have hpl : p'.places = p.places - 1 := by rw [hp', haft]
        rw [← hp']
        have ih := admitted_fits T last e as p' (k + 1)
        have c : paid (a :: admitted T p' as) = n + paid (admitted T p' as) := by
          simp [paid, h]
        rw [c]
        simp only [duesOf, d, Option.toList_some, List.singleton_append, List.length_cons]
        rw [hs, hb, hpl] at ih
        omega
    · exact admitted_fits T last e as p k

/-! ## What every move keeps -/

theorem owed_eraseIdx : ∀ (l : List Due) (i : Nat) (d : Due), l[i]? = some d → owed (l.eraseIdx i) + d.lamports = owed l
  | [], _, _, h => by simp at h
  | x :: l, 0, d, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; simp [owed]; omega
  | x :: l, i + 1, d, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := owed_eraseIdx l i d h
    simp only [owed] at ih
    simp only [List.eraseIdx_cons_succ, owed, List.map_cons, List.sum_cons]
    omega

theorem owed_erase {l : List Due} {d : Due} (h : d ∈ l) : owed (l.erase d) + d.lamports = owed l := by
  have e : owed l = owed (d :: l.erase d) := by
    unfold owed; exact ((List.perm_cons_erase h).map _).sum_nat
  rw [e]; simp only [owed, List.map_cons, List.sum_cons]; omega

/-- The payment that waits for an answer is for that call, and is there. -/
theorem owes_some {s : Agent M} {a : Answer} {d : Due} (h : s.owes a = some d) : d ∈ s.dues ∧ d.to = a.request ∧ d.way = .call a.ask := by
  have := List.find?_some h
  simp only [Due.isFor, decide_eq_true_eq] at this
  exact ⟨List.mem_of_find?_eq_some h, this⟩

/-- An episode's calls have its number, and the places from the first act's on. -/
theorem calls_duesOf (last e : Nat) : ∀ (as : List Act) (k : Nat), (∀ a ∈ (duesOf last e k as).filterMap Due.ask, a.episode = e ∧ k ≤ a.place) ∧ ((duesOf last e k as).filterMap Due.ask).Nodup
  | [], _ => ⟨fun _ h => (nomatch h), List.nodup_nil⟩
  | a :: as, k => by
    obtain ⟨m, n⟩ := calls_duesOf last e as (k + 1)
    have old : ∀ a ∈ (duesOf last e (k + 1) as).filterMap Due.ask, a.episode = e ∧ k ≤ a.place := fun a h => ⟨(m a h).1, Nat.le_of_succ_le (m a h).2⟩
    have new : (⟨e, k⟩ : Ask) ∉ (duesOf last e (k + 1) as).filterMap Due.ask := fun h => Nat.not_succ_le_self k (m _ h).2
    cases a
    case ask r n' =>
      have eq : (duesOf last e k (.ask r n' :: as)).filterMap Due.ask = ⟨e, k⟩ :: (duesOf last e (k + 1) as).filterMap Due.ask := rfl
      rw [eq]
      exact ⟨fun a h => (List.mem_cons.1 h).elim (fun h => h ▸ ⟨rfl, Nat.le_refl _⟩) (old a), List.nodup_cons.2 ⟨new, n⟩⟩
    all_goals exact ⟨old, n⟩

/-- What an episode that was made says. -/
theorem crank_some {H : Host M} {T : Terms} {slot : Nat} {s t : Agent M} {x : Option Shown} (h : step H T slot s (.crank x) = some t) :
    ∃ c b th, s.cut = some c ∧ c.slot + 2 ≤ slot ∧ s.open_ T c slot = true ∧ H.beacon (c.slot + 1) = some b ∧ H.thought (s.asks c) (H.seed (s.asks c) b) x = some th ∧
      t = s.finish T c (outcome T (s.asks c) th) := by
  simp only [step] at h
  split at h
  · cases h
  rename_i c e
  split at h
  · rename_i ok
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨th, ht, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨c, b, th, e, ok.1, ok.2, hb, ht, rfl⟩
  · cases h

theorem pass_some {H : Host M} {T : Terms} {slot : Nat} {s t : Agent M} (h : step H T slot s .pass = some t) :
    ∃ c, s.cut = some c ∧ s.open_ T c slot = false ∧ t = s.passed c := by
  simp only [step] at h
  split at h
  · cases h
  rename_i c e
  split at h
  · rename_i late; exact ⟨c, e, late, (Option.some.inj h).symm⟩
  · cases h

theorem collect_some {H : Host M} {T : Terms} {slot i : Nat} {s t : Agent M} (h : step H T slot s (.collect i) = some t) :
    ∃ d, s.dues[i]? = some d ∧ d.ask = none ∧ t = { s with dues := s.dues.eraseIdx i } := by
  obtain ⟨d, e, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h
  · rename_i no; exact ⟨d, e, by simpa using no, (Option.some.inj h).symm⟩

theorem fulfil_some {H : Host M} {T : Terms} {slot : Nat} {k : Key} {r : List UInt8} {s t : Agent M} (h : step H T slot s (.fulfil k r) = some t) :
    ∃ a d, H.answers r = some a ∧ s.owes a = some d ∧ a.keeper = k ∧ s.inbox.length < T.room ∧
      t = { s with dues := s.dues.erase d, inbox := s.inbox ++ [⟨d.to, a.words.take T.words, T.reply d.lamports⟩] } := by
  obtain ⟨a, e, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨d, o, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · rename_i ok; exact ⟨a, d, e, o, ok.1, ok.2, (Option.some.inj h).symm⟩
  · cases h

theorem Agent.finish_good {T : Terms} {s : Agent M} {c : Cut} (g : Good T s) (e : s.cut = some c) (t : Thought) :
    Good T (s.finish T c (outcome T (s.asks c) t)) := by
  obtain ⟨_, _, u, l⟩ := admitted_fits T (c.slot + T.lapse) s.episode t.acts (Purse.ofPrompt (s.asks c)) 0
  have := g.cap
  obtain ⟨_, room⟩ := g.cut c e
  obtain ⟨m, n⟩ := calls_duesOf (c.slot + T.lapse) s.episode (outcome T (s.asks c) t).acts 0
  have calls : (s.finish T c (outcome T (s.asks c) t)).calls = s.calls ++ (duesOf (c.slot + T.lapse) s.episode 0 (outcome T (s.asks c) t).acts).filterMap Due.ask := List.filterMap_append ..
  refine ⟨?_, ?_, g.inbox, fun _ h => (nomatch h), ?_, ?_⟩
  · simp only [Agent.finish, outcome, Purse.ofPrompt, Agent.asks] at u ⊢; omega
  · simp only [Agent.finish, outcome, Purse.ofPrompt, Agent.asks, List.length_append] at l ⊢; omega
  · intro a h
    rw [calls] at h
    show a.episode < s.episode + 1
    rcases List.mem_append.1 h with h | h
    · exact Nat.lt_succ_of_lt (g.made a h)
    · rw [(m a h).1]; exact Nat.lt_succ_self _
  · rw [calls]
    refine List.nodup_append.2 ⟨g.apart, n, fun a h b k => ?_⟩
    rintro rfl
    exact Nat.ne_of_lt (g.made a h) (m a k).1

theorem Good.used {T : Terms} {s : Agent M} (g : Good T s) (slot : Nat) : s.used T slot ≤ T.epochCap := by
  have := g.cap
  unfold Agent.used; split <;> omega

theorem step_good {H : Host M} {T : Terms} {slot : Nat} {s t : Agent M} {m : Move M} (g : Good T s) (h : step H T slot s m = some t) : Good T t := by
  cases m with
  | mail l =>
    simp only [step] at h
    split at h
    · rename_i ok
      obtain rfl := Option.some.inj h
      exact ⟨g.cap, g.dues, by simp only [List.length_append, List.length_singleton]; omega, g.cut, g.made, g.apart⟩
    · cases h
  | fund n =>
    obtain rfl := Option.some.inj h
    exact ⟨g.cap, g.dues, g.inbox, fun c e => ⟨Nat.le_trans (g.cut c e).1 (Nat.le_add_right ..), (g.cut c e).2⟩, g.made, g.apart⟩
  | cut =>
    have used := g.used slot
    have dues := g.dues
    simp only [step, Agent.cutOff] at h
    split at h
    · cases h
    split at h
    · obtain rfl := Option.some.inj h
      refine ⟨used, g.dues, Nat.zero_le _, fun c e => ?_, g.made, g.apart⟩
      obtain rfl := Option.some.inj e
      exact ⟨Nat.le_refl _, by dsimp only; omega⟩
    split at h
    · rename_i ok
      obtain rfl := Option.some.inj h
      refine ⟨ok.2.2.1, g.dues, g.inbox, fun c e => ?_, g.made, g.apart⟩
      obtain rfl := Option.some.inj e
      exact ⟨Nat.le_refl _, by dsimp only; omega⟩
    · cases h
  | crank x =>
    obtain ⟨c, b, th, e, _, _, _, _, rfl⟩ := crank_some h
    exact Agent.finish_good g e th
  | pass =>
    obtain ⟨c, e, _, rfl⟩ := pass_some h
    exact ⟨g.cap, g.dues, g.inbox, fun _ h => (nomatch h), fun a h => Nat.lt_succ_of_lt (g.made a h), g.apart⟩
  | fulfil k r =>
    obtain ⟨a, d, _, _, _, ok, rfl⟩ := fulfil_some h
    have sub : (s.dues.erase d).Sublist s.dues := List.erase_sublist
    exact ⟨g.cap, Nat.le_trans sub.length_le g.dues, by simp only [List.length_append, List.length_singleton]; omega,
      fun c e => ⟨(g.cut c e).1, Nat.le_trans (Nat.add_le_add_right sub.length_le _) (g.cut c e).2⟩, fun a h => g.made a ((sub.filterMap _).subset h), (sub.filterMap _).nodup g.apart⟩
  | collect i =>
    obtain ⟨d, _, _, rfl⟩ := collect_some h
    have sub : (s.dues.eraseIdx i).Sublist s.dues := List.eraseIdx_sublist ..
    have le := sub.length_le
    exact ⟨g.cap, Nat.le_trans le g.dues, g.inbox, fun c e => ⟨(g.cut c e).1, Nat.le_trans (Nat.add_le_add_right le _) (g.cut c e).2⟩, fun a h => g.made a ((sub.filterMap _).subset h), (sub.filterMap _).nodup g.apart⟩
  | lapse i =>
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain rfl := Option.some.inj h
      have sub : (s.dues.eraseIdx i).Sublist s.dues := List.eraseIdx_sublist ..
      have le := sub.length_le
      exact ⟨g.cap, Nat.le_trans le g.dues, g.inbox,
        fun c e => ⟨Nat.le_trans (g.cut c e).1 (Nat.le_add_right ..), Nat.le_trans (Nat.add_le_add_right le _) (g.cut c e).2⟩, fun a h => g.made a ((sub.filterMap _).subset h), (sub.filterMap _).nodup g.apart⟩
    · cases h
  | adopt m =>
    simp only [step] at h
    split at h
    · split at h
      · obtain rfl := Option.some.inj h
        exact ⟨g.cap, g.dues, g.inbox, g.cut, g.made, g.apart⟩
      · cases h
    · cases h
  | fundVec deltas =>
    simp only [step] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨g.cap, g.dues, g.inbox, g.cut, g.made, g.apart⟩
    · cases h
  | collectAsset i =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨g.cap, g.dues, g.inbox, g.cut, g.made, g.apart⟩
  | lapseAsset i =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨g.cap, g.dues, g.inbox, g.cut, g.made, g.apart⟩
    · cases h

/-- What a move does to the calls that wait: those that are there after it were there, or are the present episode's; and no episode comes twice. -/
theorem step_calls {H : Host M} {T : Terms} {slot : Nat} {s t : Agent M} {m : Move M} (h : step H T slot s m = some t) :
    s.episode ≤ t.episode ∧ ∀ a ∈ t.calls, a ∈ s.calls ∨ (a.episode = s.episode ∧ s.episode < t.episode) := by
  have fewer : ∀ {l : List Due}, l.Sublist s.dues → ∀ a ∈ l.filterMap Due.ask, a ∈ s.calls ∨ (a.episode = s.episode ∧ s.episode < s.episode) :=
    fun sub a h => .inl ((sub.filterMap _).subset h)
  cases m with
  | mail l =>
    simp only [step] at h
    split at h
    · obtain rfl := Option.some.inj h; exact ⟨Nat.le_refl _, fewer (List.Sublist.refl _)⟩
    · cases h
  | fund n => obtain rfl := Option.some.inj h; exact ⟨Nat.le_refl _, fewer (List.Sublist.refl _)⟩
  | cut =>
    simp only [step, Agent.cutOff] at h
    split at h
    · cases h
    split at h
    · obtain rfl := Option.some.inj h; exact ⟨Nat.le_refl _, fewer (List.Sublist.refl _)⟩
    split at h
    · obtain rfl := Option.some.inj h; exact ⟨Nat.le_refl _, fewer (List.Sublist.refl _)⟩
    · cases h
  | crank x =>
    obtain ⟨c, b, th, _, _, _, _, _, rfl⟩ := crank_some h
    refine ⟨Nat.le_succ _, fun a h => ?_⟩
    have h : a ∈ s.calls ++ (duesOf (c.slot + T.lapse) s.episode 0 (outcome T (s.asks c) th).acts).filterMap Due.ask := (List.filterMap_append ..) ▸ h
    rcases List.mem_append.1 h with h | h
    · exact .inl h
    · exact .inr ⟨((calls_duesOf _ _ _ _).1 a h).1, Nat.lt_succ_self _⟩
  | pass => obtain ⟨c, _, _, rfl⟩ := pass_some h; exact ⟨Nat.le_succ _, fun a h => .inl h⟩
  | fulfil k r => obtain ⟨a, d, _, _, _, _, rfl⟩ := fulfil_some h; exact ⟨Nat.le_refl _, fewer List.erase_sublist⟩
  | collect i => obtain ⟨d, _, _, rfl⟩ := collect_some h; exact ⟨Nat.le_refl _, fewer (List.eraseIdx_sublist ..)⟩
  | lapse i =>
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain rfl := Option.some.inj h; exact ⟨Nat.le_refl _, fewer (List.eraseIdx_sublist ..)⟩
    · cases h
  | adopt m =>
    simp only [step] at h
    split at h
    · split at h
      · obtain rfl := Option.some.inj h; exact ⟨Nat.le_refl _, fewer (List.Sublist.refl _)⟩
      · cases h
    · cases h
  | fundVec deltas =>
    simp only [step] at h
    split at h
    · obtain rfl := Option.some.inj h; exact ⟨Nat.le_refl _, fewer (List.Sublist.refl _)⟩
    · cases h
  | collectAsset i =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨Nat.le_refl _, fewer (List.Sublist.refl _)⟩
  | lapseAsset i =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain rfl := Option.some.inj h; exact ⟨Nat.le_refl _, fewer (List.Sublist.refl _)⟩
    · cases h

/-- **Lamports are neither made nor lost**: what the agent must hold changes by what the leg moves. -/
theorem step_held {H : Host M} {T : Terms} {slot : Nat} {s t : Agent M} {m : Move M} (g : Good T s) (h : step H T slot s m = some t) :
    (t.held : Int) = s.held + m.gain H T s := by
  cases m with
  | mail l =>
    simp only [step] at h
    split at h
    · obtain rfl := Option.some.inj h
      have one : fees [l] = l.fee := by simp [fees]
      have := fees_append s.inbox [l]
      simp only [Agent.held, Move.gain]; omega
    · cases h
  | fund n => obtain rfl := Option.some.inj h; simp only [Agent.held, Move.gain]; omega
  | cut =>
    simp only [step, Agent.cutOff] at h
    split at h
    · cases h
    rename_i no
    have none_ : s.cut = none := by cases e : s.cut <;> simp_all
    split at h
    · obtain rfl := Option.some.inj h
      simp only [Agent.held, none_, Move.gain, fees, List.map_nil, List.sum_nil, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]; omega
    split at h
    · rename_i ok
      have := ok.2.2.2.1
      obtain rfl := Option.some.inj h
      simp only [Agent.held, none_, Move.gain, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]; omega
    · cases h
  | crank x =>
    obtain ⟨c, b, th, e, _, _, _, _, rfl⟩ := crank_some h
    have le := (admitted_fits T 0 0 th.acts (Purse.ofPrompt (s.asks c)) 0).1
    have := (g.cut c e).1
    simp only [Agent.held, Agent.finish, outcome, Purse.ofPrompt, Agent.asks, owed_append, owed_duesOf, Move.gain, e, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none] at le ⊢
    omega
  | pass =>
    obtain ⟨c, e, _, rfl⟩ := pass_some h
    simp only [Agent.held, Agent.passed, Move.gain, e, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]; omega
  | fulfil k r =>
    obtain ⟨a, d, e, o, _, _, rfl⟩ := fulfil_some h
    have := owed_erase (owes_some o).1
    have one : fees [⟨d.to, a.words.take T.words, T.reply d.lamports⟩] = T.reply d.lamports := by simp [fees]
    have le : T.reply d.lamports ≤ d.lamports := Nat.min_le_right ..
    simp only [Agent.held, Move.gain, e, Option.bind_some, o, Option.map_some, Option.getD_some, fees_append, one]; omega
  | collect i =>
    obtain ⟨d, e, _, rfl⟩ := collect_some h
    have := owed_eraseIdx s.dues i d e
    simp only [Agent.held, Move.gain, e, Option.map_some, Option.getD_some]; omega
  | lapse i =>
    obtain ⟨d, e, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain rfl := Option.some.inj h
      have := owed_eraseIdx s.dues i d e
      simp only [Agent.held, Move.gain]; omega
    · cases h
  | adopt m =>
    simp only [step] at h
    split at h
    · split at h
      · obtain rfl := Option.some.inj h; simp only [Agent.held, Move.gain]; omega
      · cases h
    · cases h
  | fundVec deltas =>
    simp only [step] at h
    split at h
    · obtain rfl := Option.some.inj h; simp only [Agent.held, Move.gain]; omega
    · cases h
  | collectAsset i =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Agent.held, Move.gain]; omega
  | lapseAsset i =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain rfl := Option.some.inj h; simp only [Agent.held, Move.gain]; omega
    · cases h

/-- **A letter is paid for by whoever sends it.** It adds its fee and leaves the treasury as it was; and whoever makes the episode of a cut with letters gets the letters' fees. -/
theorem mail_never_drains_treasury {H : Host M} {T : Terms} {slot : Nat} {s t : Agent M} :
    (∀ l, step H T slot s (.mail l) = some t → t.treasury = s.treasury ∧ T.least ≤ l.fee) ∧
      (s.inbox ≠ [] → s.cutOff T slot = some t → t.treasury = s.treasury ∧ ∃ c, t.cut = some c ∧ c.letters = s.inbox ∧ c.reward = fees s.inbox) := by
  constructor
  · intro l h
    simp only [step] at h
    split at h
    · rename_i ok; obtain rfl := Option.some.inj h; exact ⟨rfl, ok.1⟩
    · cases h
  · intro ne h
    simp only [Agent.cutOff] at h
    split at h
    · cases h
    · obtain rfl := Option.some.inj h
      exact ⟨rfl, _, rfl, rfl, rfl⟩

/-! ## Any run, of any mind -/

/-- One move after another, each in some slot. -/
inductive Run (H : Host M) (T : Terms) : Agent M → Agent M → Prop where
  | nil (s : Agent M) : Run H T s s
  | cons {s t u : Agent M} {slot : Nat} {m : Move M} (one : step H T slot s m = some t) (rest : Run H T t u) : Run H T s u

theorem Run.append {H : Host M} {T : Terms} {s t u : Agent M} (a : Run H T s t) (b : Run H T t u) : Run H T s u := by
  induction a with
  | nil => exact b
  | cons one _ ih => exact .cons one (ih b)

theorem Run.good {H : Host M} {T : Terms} {s t : Agent M} (r : Run H T s t) (g : Good T s) : Good T t := by
  induction r with
  | nil => exact g
  | cons one _ ih => exact ih (step_good g one)

theorem step_reserve {H : Host M} {T : Terms} {slot : Nat} {s t : Agent M} {m : Move M} (g : Good T s) (h : step H T slot s m = some t) :
    min s.treasury T.reserve ≤ t.treasury := by
  cases m with
  | mail l => rw [(mail_never_drains_treasury.1 l h).1]; omega
  | fund n => obtain rfl := Option.some.inj h; dsimp only; omega
  | cut =>
    simp only [step, Agent.cutOff] at h
    split at h
    · cases h
    split at h
    · obtain rfl := Option.some.inj h; dsimp only; omega
    split at h
    · rename_i ok; have := ok.2.2.2.2; obtain rfl := Option.some.inj h; dsimp only; omega
    · cases h
  | crank x =>
    obtain ⟨c, b, th, e, _, _, _, _, rfl⟩ := crank_some h
    have fits := admitted_fits T 0 0 th.acts (Purse.ofPrompt (s.asks c)) 0
    have := (g.cut c e).1
    simp only [Agent.finish, outcome, Purse.ofPrompt, Agent.asks] at fits ⊢
    omega
  | pass => obtain ⟨c, _, _, rfl⟩ := pass_some h; simp only [Agent.passed]; omega
  | fulfil k r => obtain ⟨a, d, _, _, _, _, rfl⟩ := fulfil_some h; dsimp only; omega
  | collect i => obtain ⟨d, _, _, rfl⟩ := collect_some h; dsimp only; omega
  | lapse i =>
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain rfl := Option.some.inj h; dsimp only; omega
    · cases h
  | adopt m =>
    simp only [step] at h
    split at h
    · split at h
      · obtain rfl := Option.some.inj h; dsimp only; omega
      · cases h
    · cases h
  | fundVec deltas =>
    simp only [step] at h
    split at h
    · obtain rfl := Option.some.inj h; dsimp only; omega
    · cases h
  | collectAsset i =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    dsimp only; omega
  | lapseAsset i =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain rfl := Option.some.inj h; dsimp only; omega
    · cases h

/-- **The reserve is kept**, over any moves of anybody and whatever the mind is or becomes, a brain that nobody but its keeper has seen included: a treasury that has it does not fall below it, and one that has less does not fall. -/
theorem reserve_never_touched {H : Host M} {T : Terms} {s t : Agent M} (r : Run H T s t) (g : Good T s) : min s.treasury T.reserve ≤ t.treasury := by
  induction r with
  | nil => omega
  | cons one _ ih => have := step_reserve g one; have := ih (step_good g one); omega

/-- **The epoch's cap**: what an agent has spent since its epoch began, wakeups that it paid for included, is within it, and a treasury falls by nothing else. -/
theorem epoch_cap {H : Host M} {T : Terms} {slot : Nat} {s t : Agent M} {m : Move M} (g : Good T s) (h : step H T slot s m = some t) :
    t.spent ≤ T.epochCap ∧ (t.treasury < s.treasury →
      ((∃ x, m = .crank x) ∧ t.epoch = s.epoch ∧ s.treasury - t.treasury = t.spent - s.spent) ∨
      (m = .cut ∧ t.epoch = slot / T.epochSlots ∧ s.treasury - t.treasury = t.spent - s.used T slot)) := by
  refine ⟨(step_good g h).cap, fun fell => ?_⟩
  cases m with
  | mail l => rw [(mail_never_drains_treasury.1 l h).1] at fell; omega
  | fund n => obtain rfl := Option.some.inj h; dsimp only at fell; omega
  | cut =>
    simp only [step, Agent.cutOff] at h
    split at h
    · cases h
    split at h
    · obtain rfl := Option.some.inj h; exact absurd fell (Nat.lt_irrefl _)
    split at h
    · rename_i ok; have := ok.2.2.2.1; obtain rfl := Option.some.inj h; exact .inr ⟨rfl, rfl, by dsimp only; omega⟩
    · cases h
  | crank x =>
    obtain ⟨c, b, th, e, _, _, _, _, rfl⟩ := crank_some h
    have fits := (admitted_fits T 0 0 th.acts (Purse.ofPrompt (s.asks c)) 0).1
    have := (g.cut c e).1
    refine .inl ⟨⟨x, rfl⟩, rfl, ?_⟩
    simp only [Agent.finish, outcome, Purse.ofPrompt, Agent.asks] at fits ⊢
    omega
  | pass => obtain ⟨c, _, _, rfl⟩ := pass_some h; simp only [Agent.passed] at fell; omega
  | fulfil k r => obtain ⟨a, d, _, _, _, _, rfl⟩ := fulfil_some h; exact absurd fell (Nat.lt_irrefl _)
  | collect i => obtain ⟨d, _, _, rfl⟩ := collect_some h; exact absurd fell (Nat.lt_irrefl _)
  | lapse i =>
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain rfl := Option.some.inj h; dsimp only at fell; omega
    · cases h
  | adopt m =>
    simp only [step] at h
    split at h
    · split at h
      · obtain rfl := Option.some.inj h; exact absurd fell (Nat.lt_irrefl _)
      · cases h
    · cases h
  | fundVec deltas =>
    simp only [step] at h
    split at h
    · obtain rfl := Option.some.inj h; exact absurd fell (Nat.lt_irrefl _)
    · cases h
  | collectAsset i =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact absurd fell (Nat.lt_irrefl _)
  | lapseAsset i =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain rfl := Option.some.inj h; exact absurd fell (Nat.lt_irrefl _)
    · cases h

/-! ## One cut, one outcome -/

/-- What anybody did while a cut waits: any moves but those that end it. -/
inductive Meanwhile (H : Host M) (T : Terms) : Agent M → Agent M → Prop where
  | nil (s : Agent M) : Meanwhile H T s s
  | cons {s t u : Agent M} {slot : Nat} {m : Move M} (other : (∀ x, m ≠ .crank x) ∧ m ≠ .pass) (one : step H T slot s m = some t) (rest : Meanwhile H T t u) : Meanwhile H T s u

/-- A cut stays as it is until its episode is made, with all that the episode reads. Nobody makes another one in its place. -/
theorem Meanwhile.keeps {H : Host M} {T : Terms} {s t : Agent M} (r : Meanwhile H T s t) {c : Cut} (e : s.cut = some c) :
    t.cut = some c ∧ t.asks c = s.asks c ∧ t.wakeAt = s.wakeAt ∧ t.next = s.next ∧ t.epoch = s.epoch := by
  induction r with
  | nil => exact ⟨e, rfl, rfl, rfl, rfl⟩
  | @cons s t u slot m other one _ ih =>
    have same : t.cut = some c ∧ t.asks c = s.asks c ∧ t.wakeAt = s.wakeAt ∧ t.next = s.next ∧ t.epoch = s.epoch := by
      cases m with
      | mail l =>
        simp only [step] at one
        split at one
        · obtain rfl := Option.some.inj one; exact ⟨e, rfl, rfl, rfl, rfl⟩
        · cases one
      | fund n => obtain rfl := Option.some.inj one; exact ⟨e, rfl, rfl, rfl, rfl⟩
      | cut => simp [step, Agent.cutOff, e] at one
      | crank x => exact absurd rfl (other.1 x)
      | pass => exact absurd rfl other.2
      | fulfil k r => obtain ⟨a, d, _, _, _, _, rfl⟩ := fulfil_some one; exact ⟨e, rfl, rfl, rfl, rfl⟩
      | collect i => obtain ⟨d, _, _, rfl⟩ := collect_some one; exact ⟨e, rfl, rfl, rfl, rfl⟩
      | lapse i =>
        obtain ⟨d, _, one⟩ := Option.bind_eq_some_iff.1 one
        split at one
        · obtain rfl := Option.some.inj one; exact ⟨e, rfl, rfl, rfl, rfl⟩
        · cases one
      | adopt m => simp [step, e] at one
      | fundVec deltas =>
        simp only [step] at one
        split at one
        · obtain rfl := Option.some.inj one; exact ⟨e, rfl, rfl, rfl, rfl⟩
        · cases one
      | collectAsset i =>
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 one
        exact ⟨e, rfl, rfl, rfl, rfl⟩
      | lapseAsset i =>
        obtain ⟨_, _, one⟩ := Option.bind_eq_some_iff.1 one
        split at one
        · obtain rfl := Option.some.inj one; exact ⟨e, rfl, rfl, rfl, rfl⟩
        · cases one
    obtain ⟨a, b, w, n, p⟩ := ih same.1
    exact ⟨a, b.trans same.2.1, w.trans same.2.2.1, n.trans same.2.2.2.1, p.trans same.2.2.2.2⟩

/-- **What the proofs of a brain say**: each of `xs` that is accepted under `d` for this prompt and seed is of the words that `f` gives there. It is what the soundness of the proof system at these
proofs and the circuit's theorem come to (`SovereignMind.circuit_thinks`). Of every proof there could be it is false: a succinct system accepts some of other words, which nobody finds. -/
def Host.Thinks (H : Host M) (d : Digest) (f : Prompt M → Digest → Option (List (BitVec 64))) (p : Prompt M) (seed : Digest) (xs : List (Option Shown)) : Prop :=
  ∀ x, some x ∈ xs → H.verify d p seed x = true → f p seed = some x.words

/-- The mind of the prompt has the thought `f` on it, by what was shown: any reflex, and a brain whose accepted proofs among `xs` say so. -/
def Host.OneThought (H : Host M) (f : Prompt M → Digest → Option (List (BitVec 64))) (p : Prompt M) (seed : Digest) (xs : List (Option Shown)) : Prop :=
  match p.mind with
  | .reflex _ => True
  | .vk d => H.Thinks d f p seed xs

theorem Host.OneThought.eq {H : Host M} {f : Prompt M → Digest → Option (List (BitVec 64))} {p : Prompt M} {seed : Digest} {x y : Option Shown} (one : H.OneThought f p seed [x, y]) {t u : Thought}
    (ht : H.thought p seed x = some t) (hu : H.thought p seed y = some u) : t = u := by
  unfold Host.thought at ht hu
  cases e : p.mind with
  | reflex r => rw [e] at ht hu; cases x <;> cases y <;> simp_all
  | vk d =>
    rw [e] at ht hu
    have hf : H.Thinks d f p seed [x, y] := by unfold Host.OneThought at one; rw [e] at one; exact one
    cases x with
    | none => cases ht
    | some x =>
      cases y with
      | none => cases hu
      | some y =>
        dsimp only at ht hu
        split at ht
        · rename_i vx
          split at hu
          · rename_i vy
            have same := (hf x List.mem_cons_self vx).symm.trans (hf y (List.mem_cons_of_mem _ List.mem_cons_self) vy)
            rw [← Option.some.inj ht, ← Option.some.inj hu, Option.some.inj same]
          · cases hu
        · cases ht

/-- **One cut has one outcome.** `s` is the agent when its letters were cut off. Two keepers make the episode, each after whatever anybody did in the meantime (`u` and `v`), in a slot of their choice, and each with a
proof of its own if the mind is a brain. Both have the outcome that `s` and the first draw after the cut determine: the same memory, the same acts, the same payments, the same next mind, for the same reward. -/
theorem episode_output_unique {H : Host M} {T : Terms} {s u v t w : Agent M} {c : Cut} {i j : Nat} {x y : Option Shown} {f : Prompt M → Digest → Option (List (BitVec 64))}
    (one : ∀ d, H.beacon (c.slot + 1) = some d → H.OneThought f (s.asks c) (H.seed (s.asks c) d) [x, y]) (cut : s.cut = some c)
    (a : Meanwhile H T s u) (b : Meanwhile H T s v) (hu : step H T i u (.crank x) = some t) (hv : step H T j v (.crank y) = some w) :
    ∃ d th, H.beacon (c.slot + 1) = some d ∧ H.thought (s.asks c) (H.seed (s.asks c) d) x = some th ∧ H.thought (s.asks c) (H.seed (s.asks c) d) y = some th ∧
      let o := outcome T (s.asks c) th
      t = u.finish T c o ∧ w = v.finish T c o ∧
      (t.mind, t.memory, t.episode, t.epoch, t.spent, t.wakeAt, t.next) = (w.mind, w.memory, w.episode, w.epoch, w.spent, w.wakeAt, w.next) ∧
      (∃ new, t.dues = u.dues ++ new ∧ w.dues = v.dues ++ new) ∧ (Move.crank x).gain H T u = (Move.crank y).gain H T v := by
  obtain ⟨cu, au, wu, nu, pu⟩ := a.keeps cut
  obtain ⟨cv, av, wv, nv, pv⟩ := b.keeps cut
  obtain ⟨c', d, th, e, _, _, hd, ht, rfl⟩ := crank_some hu
  obtain rfl := Option.some.inj (cu.symm.trans e)
  obtain ⟨c'', d', th', e', _, _, hd', ht', rfl⟩ := crank_some hv
  obtain rfl := Option.some.inj (cv.symm.trans e')
  obtain rfl := Option.some.inj (hd.symm.trans hd')
  rw [au] at ht ⊢
  rw [av] at ht' ⊢
  obtain rfl := Host.OneThought.eq (p := s.asks c) (one d hd) ht ht'
  have p := au.trans av.symm
  simp only [Agent.asks, Prompt.mk.injEq] at p
  refine ⟨d, th, hd, ht, ht', rfl, rfl, ?_, ⟨_, rfl, by rw [p.1]; rfl⟩, by simp only [Move.gain, cu, cv]⟩
  simp only [Agent.finish, p.1, p.2.1, p.2.2.2.1, pu, pv, wu, wv, nu, nv]

/-- **No keeper has to be waited for.** A cut of an agent with a reflex, whose draw is there, can be cranked by anybody from the second slot after it on, for `Terms.lapse` slots, whatever the reflex is and the letters say. -/
theorem crank_never_waits_for_anybody {H : Host M} {T : Terms} {s : Agent M} {c : Cut} {b : Digest} {slot : Nat} {r : M} (mind : s.mind = .reflex r) (cut : s.cut = some c)
    (beacon : H.beacon (c.slot + 1) = some b) (later : c.slot + 2 ≤ slot) (intime : slot ≤ c.slot + T.lapse) :
    step H T slot s (.crank none) = some (s.finish T c (outcome T (s.asks c) (H.think r (s.asks c) (H.seed (s.asks c) b)))) := by
  simp [step, cut, beacon, later, intime, Agent.open_, Host.thought, Agent.asks, mind]

/-- **A draw that never comes stops no agent.** After `Terms.lapse` slots anybody passes over the cut, whatever the mind is: nothing is done, nobody is paid, and what was set aside for the keeper is the agent's. -/
theorem withheld_draw_never_blocks {H : Host M} {T : Terms} {s : Agent M} {c : Cut} {slot : Nat} (cut : s.cut = some c) (late : c.slot + T.lapse < slot) :
    step H T slot s .pass = some (s.passed c) ∧ ∀ x, step H T slot s (.crank x) = none := by
  have no : ¬ slot ≤ c.slot + T.lapse := by omega
  simp [step, cut, Agent.open_, no]

/-- And one with a brain, by whoever has a proof, in time; and then by anybody without one. So a brain that nobody runs, or that fails on some letter, keeps no agent from its next letters. -/
theorem brain_never_blocks {H : Host M} {T : Terms} {s : Agent M} {c : Cut} {b d : Digest} (mind : s.mind = .vk d) (cut : s.cut = some c) (beacon : H.beacon (c.slot + 1) = some b) :
    (∀ slot x, c.slot + 2 ≤ slot → slot ≤ c.slot + T.lapse → H.verify d (s.asks c) (H.seed (s.asks c) b) x = true →
      step H T slot s (.crank (some x)) = some (s.finish T c (outcome T (s.asks c) (H.read x.words)))) ∧
    (∀ slot, c.slot + T.lapse < slot → step H T slot s .pass = some (s.passed c)) := by
  constructor
  · intro slot x h1 h2 h3
    have m : (s.asks c).mind = .vk d := mind
    simp [step, cut, beacon, h1, h2, Agent.open_, Host.thought, m, h3]
  · intro slot h
    simp [step, cut, Agent.open_, h]

/-- A cut is passed over only after the time in which its episode could be made, so no keeper who has a proof is passed by. Nothing is done by it, and nobody is paid. -/
theorem pass_is_after_every_crank {H : Host M} {T : Terms} {s u v t w : Agent M} {c : Cut} {i j : Nat} {x : Option Shown} (cut : s.cut = some c) (a : Meanwhile H T s u) (b : Meanwhile H T s v)
    (hu : step H T i u (.crank x) = some t) (hv : step H T j v .pass = some w) : i < j ∧ w = v.passed c ∧ Move.pass.gain H T v = 0 := by
  obtain ⟨cu, _⟩ := a.keeps cut
  obtain ⟨cv, _⟩ := b.keeps cut
  obtain ⟨c', _, _, e, _, h1, _⟩ := crank_some hu
  obtain rfl := Option.some.inj (cu.symm.trans e)
  obtain ⟨c'', e', h2, rfl⟩ := pass_some hv
  obtain rfl := Option.some.inj (cv.symm.trans e')
  refine ⟨?_, rfl, rfl⟩
  have h1 : i ≤ c.slot + T.lapse := of_decide_eq_true h1
  have h2 : ¬ j ≤ c.slot + T.lapse := of_decide_eq_false h2
  omega

/-- And a letter that waits can always be cut off for an episode, unless one is under way or the beacon has reached its last slot (after which no letter is taken and no cut is made, so treasury and waiting fees cannot leave through later episodes; creators must choose a beacon depth long enough for the agent's life). -/
theorem letters_can_be_sealed {T : Terms} {s : Agent M} (slot : Nat) (free : s.cut = none) (wb : T.withinBeacon slot) (some_ : s.inbox ≠ []) : (s.cutOff T slot).isSome := by
  simp [Agent.cutOff, free, wb, some_]

/-- **An agent's mind is its own choice**: another one is put in only if an episode chose it, and no mind is chosen but by an episode's acts, `Terms.delay` slots after whose cut it can be put in at the earliest. -/
theorem a_mind_is_its_own_choice {H : Host M} {T : Terms} {slot : Nat} {s t : Agent M} {m : Move M} (h : step H T slot s m = some t) :
    (t.mind = s.mind ∨ ∃ from_, s.next = some (H.digest t.mind, from_) ∧ from_ ≤ slot) ∧
    (t.next = s.next ∨ t.next = none ∨ ∃ c b x th d, s.cut = some c ∧ H.beacon (c.slot + 1) = some b ∧ m = .crank x ∧
      H.thought (s.asks c) (H.seed (s.asks c) b) x = some th ∧ .become d ∈ (outcome T (s.asks c) th).acts ∧ t.next = some (d, c.slot + T.delay)) := by
  cases m with
  | mail l =>
    simp only [step] at h
    split at h
    · obtain rfl := Option.some.inj h; exact ⟨.inl rfl, .inl rfl⟩
    · cases h
  | fund n => obtain rfl := Option.some.inj h; exact ⟨.inl rfl, .inl rfl⟩
  | cut =>
    simp only [step, Agent.cutOff] at h
    split at h
    · cases h
    split at h
    · obtain rfl := Option.some.inj h; exact ⟨.inl rfl, .inl rfl⟩
    split at h
    · obtain rfl := Option.some.inj h; exact ⟨.inl rfl, .inl rfl⟩
    · cases h
  | crank x =>
    obtain ⟨c, b, th, e, _, _, hb, ht, rfl⟩ := crank_some h
    refine ⟨.inl rfl, ?_⟩
    cases k : (outcome T (s.asks c) th).becomes with
    | none => exact .inl (by simp [Agent.finish, k])
    | some d =>
      refine .inr (.inr ⟨c, b, x, th, d, e, hb, rfl, ht, ?_, by simp [Agent.finish, k]⟩)
      obtain ⟨a, ha, is⟩ := List.mem_filterMap.1 (List.mem_of_getLast? k)
      cases a <;> simp_all
  | pass => obtain ⟨c, _, _, rfl⟩ := pass_some h; exact ⟨.inl rfl, .inl rfl⟩
  | fulfil k r => obtain ⟨a, d, _, _, _, _, rfl⟩ := fulfil_some h; exact ⟨.inl rfl, .inl rfl⟩
  | collect i => obtain ⟨d, _, _, rfl⟩ := collect_some h; exact ⟨.inl rfl, .inl rfl⟩
  | lapse i =>
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain rfl := Option.some.inj h; exact ⟨.inl rfl, .inl rfl⟩
    · cases h
  | adopt m =>
    simp only [step] at h
    split at h
    · rename_i d from_ hn _
      split at h
      · rename_i ok; obtain rfl := Option.some.inj h; exact ⟨.inr ⟨from_, by rw [hn, ok.1], ok.2⟩, .inr (.inl rfl)⟩
      · cases h
    · cases h
  | fundVec deltas =>
    simp only [step] at h
    split at h
    · obtain rfl := Option.some.inj h; exact ⟨.inl rfl, .inl rfl⟩
    · cases h
  | collectAsset i =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨.inl rfl, .inl rfl⟩
  | lapseAsset i =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain rfl := Option.some.inj h; exact ⟨.inl rfl, .inl rfl⟩
    · cases h

/-! ## What it asks of the world outside -/

theorem mem_or_eraseIdx {α : Type} : ∀ {l : List α} {i : Nat} {x e : α}, x ∈ l → l[i]? = some e → x = e ∨ x ∈ l.eraseIdx i
  | y :: l, 0, x, e, h, he => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he
    subst he
    simpa using h
  | y :: l, i + 1, x, e, h, he => by
    simp only [List.getElem?_cons_succ] at he
    rcases List.mem_cons.1 h with rfl | h
    · exact .inr (by simp)
    · rcases mem_or_eraseIdx h he with h | h
      · exact .inl h
      · exact .inr (by simp [h])

/-- **What is set aside for a call is paid for a receipt of that call and for nothing else.** Whatever anybody does, it stays; or the keeper whom a receipt names shows it, a receipt of the call made for this very number,
and the answer waits as a letter from the call; or its time is over and it is in the treasury again. -/
theorem a_call_is_paid_on_a_receipt {H : Host M} {T : Terms} {slot : Nat} {s t : Agent M} {m : Move M} (h : step H T slot s m = some t) {d : Due} (at_ : d ∈ s.dues) {ask : Ask} (call : d.way = .call ask) :
    d ∈ t.dues ∨
    (∃ receipt a, m = .fulfil a.keeper receipt ∧ H.answers receipt = some a ∧ a.request = d.to ∧ a.ask = ask ∧ ⟨d.to, a.words.take T.words, T.reply d.lamports⟩ ∈ t.inbox ∧
      m.gain H T s = -((d.lamports - T.reply d.lamports : Nat) : Int)) ∨
    (∃ i, m = .lapse i ∧ d.last < slot ∧ t.treasury = s.treasury + d.lamports) := by
  cases m with
  | mail l =>
    simp only [step] at h
    split at h
    · obtain rfl := Option.some.inj h; exact .inl at_
    · cases h
  | fund n => obtain rfl := Option.some.inj h; exact .inl at_
  | cut =>
    simp only [step, Agent.cutOff] at h
    split at h
    · cases h
    split at h
    · obtain rfl := Option.some.inj h; exact .inl at_
    split at h
    · obtain rfl := Option.some.inj h; exact .inl at_
    · cases h
  | crank x => obtain ⟨c, b, th, _, _, _, _, _, rfl⟩ := crank_some h; exact .inl (List.mem_append_left _ at_)
  | pass => obtain ⟨c, _, _, rfl⟩ := pass_some h; exact .inl at_
  | collect i =>
    obtain ⟨e, he, no, rfl⟩ := collect_some h
    rcases mem_or_eraseIdx at_ he with rfl | k
    · simp [Due.ask, call] at no
    · exact .inl k
  | fulfil k r =>
    obtain ⟨a, e, ha, o, rfl, _, rfl⟩ := fulfil_some h
    by_cases same : d = e
    · subst same
      obtain ⟨_, to, way⟩ := owes_some o
      exact .inr (.inl ⟨r, a, rfl, ha, to.symm, Way.call.inj (way.symm.trans call), by simp, by simp [Move.gain, ha, o]⟩)
    · exact .inl ((List.mem_erase_of_ne same).2 at_)
  | lapse i =>
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i late
      obtain rfl := Option.some.inj h
      rcases mem_or_eraseIdx at_ he with rfl | k
      · exact .inr (.inr ⟨i, rfl, late, rfl⟩)
      · exact .inl k
    · cases h
  | adopt m =>
    simp only [step] at h
    split at h
    · split at h
      · obtain rfl := Option.some.inj h; exact .inl at_
      · cases h
    · cases h
  | fundVec deltas =>
    simp only [step] at h
    split at h
    · obtain rfl := Option.some.inj h; exact .inl at_
    · cases h
  | collectAsset i =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inl at_
  | lapseAsset i =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain rfl := Option.some.inj h; exact .inl at_
    · cases h

/-- **When a receipt is taken**: while a payment waits for the call and the number that it is of, its keeper shows it, and there is room for the letter. Nothing else matters: not which other calls were answered, nor when
any of them was made. -/
theorem fulfil_iff {H : Host M} {T : Terms} {slot : Nat} {s : Agent M} {k : Key} {r : List UInt8} :
    (step H T slot s (.fulfil k r)).isSome ↔
      ∃ a, H.answers r = some a ∧ a.keeper = k ∧ (∃ d ∈ s.dues, d.to = a.request ∧ d.way = .call a.ask) ∧ s.inbox.length < T.room := by
  constructor
  · intro h
    obtain ⟨t, h⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨a, d, ha, o, hk, room, _⟩ := fulfil_some h
    exact ⟨a, ha, hk, ⟨d, owes_some o⟩, room⟩
  · rintro ⟨a, ha, hk, ⟨d, at_, for_⟩, room⟩
    have there : (s.owes a).isSome := List.find?_isSome.2 ⟨d, at_, by simpa [Due.isFor] using for_⟩
    obtain ⟨e, o⟩ := Option.isSome_iff_exists.1 there
    simp [step, ha, o, hk, room]

/-- A payment for one call is found just as well when another call's is gone. -/
theorem owes_erase {s : Agent M} {a b : Answer} {d : Due} (two : a.ask ≠ b.ask) (gone : d.way = .call b.ask) : (s.dues.erase d).find? (·.isFor a) = s.owes a := by
  have no : d.isFor a = false := by
    simp only [Due.isFor, gone, decide_eq_false_iff_not, not_and]
    exact fun _ h => two (Way.call.inj h).symm
  unfold Agent.owes
  induction s.dues with
  | nil => rfl
  | cons x l ih =>
    by_cases e : x = d
    · subst e; simp [no]
    · rw [List.erase_cons_tail (by simpa using e), List.find?_cons, List.find?_cons, ih]

/-- **Calls are answered in any order.** Two receipts of two calls, each of which the agent takes now, whoever made which call first: it takes both, one after the other, either way round and in whatever slots. The two ways
end in one agent but for the order in which the two answers wait, and each keeper is paid the same. (With room for one letter only, the second waits for the next cut: `fulfil_iff`.) -/
theorem fulfil_commutes_out_of_order {H : Host M} {T : Terms} {s t u : Agent M} {i j i' j' : Nat} {k l : Key} {r q : List UInt8} {a b : Answer} (hr : H.answers r = some a) (hq : H.answers q = some b)
    (two : a.ask ≠ b.ask) (first : step H T i s (.fulfil k r) = some t) (second : step H T j s (.fulfil l q) = some u) (room : s.inbox.length + 1 < T.room) :
    ∃ v w x y, t.inbox = s.inbox ++ [x] ∧ u.inbox = s.inbox ++ [y] ∧
      step H T j' t (.fulfil l q) = some v ∧ step H T i' u (.fulfil k r) = some w ∧
      v.inbox = s.inbox ++ [x, y] ∧ w = { v with inbox := s.inbox ++ [y, x] } ∧
      (Move.fulfil l q).gain H T t = (Move.fulfil l q).gain H T s ∧ (Move.fulfil k r).gain H T u = (Move.fulfil k r).gain H T s := by
  obtain ⟨a', d, ha, od, hk, _, rfl⟩ := fulfil_some first
  obtain rfl := Option.some.inj (hr.symm.trans ha)
  obtain ⟨b', e, hb, oe, hl, _, rfl⟩ := fulfil_some second
  obtain rfl := Option.some.inj (hq.symm.trans hb)
  generalize hx : (⟨d.to, a.words.take T.words, T.reply d.lamports⟩ : Letter) = x
  generalize hy : (⟨e.to, b.words.take T.words, T.reply e.lamports⟩ : Letter) = y
  have he : ({ s with dues := s.dues.erase d, inbox := s.inbox ++ [x] } : Agent M).owes b = some e := (owes_erase two.symm (owes_some od).2.2).trans oe
  have hd : ({ s with dues := s.dues.erase e, inbox := s.inbox ++ [y] } : Agent M).owes a = some d := (owes_erase two (owes_some oe).2.2).trans od
  refine ⟨{ s with dues := (s.dues.erase d).erase e, inbox := (s.inbox ++ [x]) ++ [y] }, { s with dues := (s.dues.erase e).erase d, inbox := (s.inbox ++ [y]) ++ [x] }, x, y, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [step, hq, Option.bind_some, he, hl, true_and, List.length_append, List.length_singleton, room, ite_true, hy]
  · simp only [step, hr, Option.bind_some, hd, hk, true_and, List.length_append, List.length_singleton, room, ite_true, hx]
  · simp
  · rw [List.erase_comm]; simp
  · simp only [Move.gain, hq, Option.bind_some, he, oe]
  · simp only [Move.gain, hr, Option.bind_some, hd, od]

/-- A call is over when no payment waits for its number and its episode is made. -/
def Agent.Over (s : Agent M) (a : Ask) : Prop := a ∉ s.calls ∧ a.episode < s.episode

theorem Run.over {H : Host M} {T : Terms} {s t : Agent M} (run : Run H T s t) {a : Ask} (o : s.Over a) : t.Over a := by
  induction run with
  | nil => exact o
  | cons one _ ih =>
    obtain ⟨le, calls⟩ := step_calls one
    exact ih ⟨fun h => (calls a h).elim o.1 fun e => Nat.ne_of_lt o.2 e.1, Nat.lt_of_lt_of_le o.2 le⟩

/-- **A call is paid for once**: after one receipt paid, no receipt of that number pays, whatever happens in between. -/
theorem a_call_is_paid_once {H : Host M} {T : Terms} {s t u : Agent M} {i j : Nat} {k l : Key} {r q : List UInt8} {a b : Answer} (g : Good T s) (hr : H.answers r = some a) (hq : H.answers q = some b)
    (same : b.ask = a.ask) (first : step H T i s (.fulfil k r) = some t) (run : Run H T t u) : step H T j u (.fulfil l q) = none := by
  obtain ⟨a', d, ha, o, _, _, rfl⟩ := fulfil_some first
  obtain rfl := Option.some.inj (hr.symm.trans ha)
  obtain ⟨at_, _, way⟩ := owes_some o
  have ask : d.ask = some a.ask := by simp [Due.ask, way]
  have over : ({ s with dues := s.dues.erase d, inbox := s.inbox ++ [⟨d.to, a.words.take T.words, T.reply d.lamports⟩] } : Agent M).Over a.ask := by
    refine ⟨fun h => ?_, g.made _ (List.mem_filterMap.2 ⟨d, at_, ask⟩)⟩
    have p : (s.calls).Perm (a.ask :: (s.dues.erase d).filterMap Due.ask) := by
      have := (List.perm_cons_erase at_).filterMap Due.ask
      rwa [List.filterMap_cons, ask] at this
    exact (List.nodup_cons.1 (p.nodup_iff.1 g.apart)).1 h
  cases e : step H T j u (.fulfil l q) with
  | none => rfl
  | some v =>
    obtain ⟨b', x, hb, o', _⟩ := fulfil_some e
    obtain rfl := Option.some.inj (hq.symm.trans hb)
    obtain ⟨at', _, way'⟩ := owes_some o'
    exact absurd (List.mem_filterMap.2 ⟨x, at', by simp [Due.ask, way', same]⟩) (run.over over).1

/-- **A receipt pays once.** After somebody was paid for one, nobody is paid for it again, whatever happens in between and however often the agent asks for the same request. -/
theorem receipt_pays_once {H : Host M} {T : Terms} {s t u : Agent M} {i j : Nat} {k l : Key} {r : List UInt8} (g : Good T s) (first : step H T i s (.fulfil k r) = some t) (run : Run H T t u) :
    step H T j u (.fulfil l r) = none := by
  obtain ⟨a, _, ha, _⟩ := fulfil_some first
  exact a_call_is_paid_once g ha ha rfl first run

/-! ## Its `Soonvar` promises & sealed episodes -/

/-- Every admitted `SoonPortHeader` in an episode carries a residual `SLBC` VK whitelisted in `Terms.soonVks`. -/
theorem admitted_soons_whitelisted (T : Terms) : ∀ (p : Purse) (as : List Act) (hdr : PanZk.Bushel.Soonvar.SoonPortHeader),
    .soon hdr ∈ admitted T p as → hdr.constraintBookVk ∈ T.soonVks
  | _, [], _, h => by simp [admitted] at h
  | p, a :: as, hdr, h => by
    unfold admitted at h
    split at h
    · rename_i ok
      rcases List.mem_cons.1 h with rfl | hrest
      · simp only [Purse.admits, List.contains_iff_mem] at ok
        exact ok
      · exact admitted_soons_whitelisted T (p.after T a) as hdr hrest
    · exact admitted_soons_whitelisted T p as hdr h

/-- **The terms' keys are the gate.** With the digests of `vks` over `tables` as `Terms.soonVks`, a `soon` act is admitted
exactly when `futamuraSoonGate` takes its header, whatever the purse. -/
theorem admits_soon_eq_gate (T : Terms) (p : Purse) (tables : List (List Dsig.Compiler.WRegion.Word64))
    (vks : List Dsig.Compiler.FutamuraWordMembrane.ResidualCircuitVk) (hdr : PanZk.Bushel.Soonvar.SoonPortHeader)
    (h : T.soonVks = vks.map (residualMosaicVkDigest tables)) :
    p.admits T (.soon hdr) = futamuraSoonGate tables vks hdr := by
  show T.soonVks.contains hdr.constraintBookVk = _
  rw [h]
  rfl

open PanZk.ToolCall PanZk.WitnessedCall in
/-- The episode as `PanZk.ToolCall` has it: the thought's intents are the `soonId`s of its admitted
`SoonPortHeader` promises, and the mail is the cut's. -/
def soonEpisode (H : Host M) (T : Terms) (who : PanZk.Bushel.PrincipalId) (canonical : Prompt M → Bytes) (bytes : Digest → Bytes) (meter : UInt64) (p : Prompt M) (beacon : Digest) (t : Thought) :
    PanZk.ToolCall.Episode where
  agent := who
  canonical := canonical p
  seed := bytes (H.seed p beacon)
  thought := (outcome T p t).acts.filterMap fun | .soon hdr => some hdr.soonId.toNat | _ => none
  mail := p.cut.letters.map (·.words)
  epoch := BitVec.ofNat 64 (p.cut.slot / T.epochSlots)
  start := meter
  era := BitVec.ofNat 64 (p.cut.slot / T.epochSlots)

open PanZk.ToolCall PanZk.WitnessedCall in
/-- **Whoever carries an agent's `Soonvar` calls out of the ledger chooses none of them.** Two carriers, who made or saw the episode of one cut on different runs, and each have a sealed run of its calls, have the same calls with the
same authorizations, and the same ones refused for the same reasons. -/
theorem carriers_choose_nothing {H : Host M} {T : Terms} {s u v : Agent M} {c : Cut} {b : Digest} {q q' : Option Shown} {t t' : Thought} {f : Prompt M → Digest → Option (List (BitVec 64))}
    (one : H.OneThought f (s.asks c) (H.seed (s.asks c) b) [q, q']) (cut : s.cut = some c) (x : Meanwhile H T s u) (y : Meanwhile H T s v)
    (ht : H.thought (u.asks c) (H.seed (u.asks c) b) q = some t) (ht' : H.thought (v.asks c) (H.seed (v.asks c) b) q' = some t')
    {who : PanZk.Bushel.PrincipalId} {canonical : Prompt M → Bytes} {bytes : Digest → Bytes} {meter : UInt64} {plan : ToolPlan} {P P' : PanZk.WitnessedCall.Primitives} {j j' : List CallRecord}
    {k k' : List PanZk.WitnessedCall.Run.Carry} (h : SealedEpisode P plan (soonEpisode H T who canonical bytes meter (u.asks c) b t) j k)
    (h' : SealedEpisode P' plan (soonEpisode H T who canonical bytes meter (v.asks c) b t') j' k') :
    j.map CallRecord.auth = j'.map CallRecord.auth ∧
      ∀ (n : Nat) (r r' : CallRecord), j[n]? = some r → j'[n]? = some r' → r.spends = r'.spends ∧ ∀ w, r.outcome = .refused w ↔ r'.outcome = .refused w := by
  rw [(x.keeps cut).2.1] at h ht
  rw [(y.keeps cut).2.1] at h' ht'
  obtain rfl := Host.OneThought.eq (p := s.asks c) one ht ht'
  exact sealedEpisode_determined h h'

/-! ## Asset vaults and their outstanding payments -/

theorem assocGet_set (xs : List (Asset × Nat)) (a b : Asset) (n : Nat) :
    assocGet (assocSet xs b n) a = if b = a then n else assocGet xs a := by
  induction xs with
  | nil => by_cases e : b = a <;> simp [assocSet, assocGet, e]
  | cons x xs ih =>
    obtain ⟨c, k⟩ := x
    by_cases e : c = b
    · subst c; by_cases h : b = a <;> simp [assocSet, assocGet, h]
    · by_cases h : c = a
      · subst c; simp [assocSet, assocGet, e, Ne.symm e]
      · simpa [assocSet, assocGet, e, h] using ih

theorem vaultGet_set (vs : List AssetVault) (a b : Asset) (tr sp : Nat) :
    vaultGet (vaultSet vs b tr sp) a = if b = a then (tr, sp) else vaultGet vs a := by
  induction vs with
  | nil => by_cases e : b = a <;> simp [vaultSet, vaultGet, e]
  | cons v vs ih =>
    by_cases e : v.asset = b
    · subst b; by_cases h : v.asset = a <;> simp [vaultSet, vaultGet, h]
    · by_cases h : v.asset = a
      · subst a; simp [vaultSet, vaultGet, e, Ne.symm e]
      · simpa [vaultSet, vaultGet, e, h] using ih

theorem vaultGet_fund (vs : List AssetVault) (ds : List (Asset × Nat)) (a : Asset) :
    vaultGet (fundVaults vs ds) a = ((vaultGet vs a).1 + deltaSumAt ds a, (vaultGet vs a).2) := by
  induction ds generalizing vs with
  | nil => simp [fundVaults, deltaSumAt]
  | cons x ds ih =>
    obtain ⟨b, n⟩ := x
    by_cases h : b = a <;> simp [fundVaults, ih, vaultGet_set, h, deltaSumAt, Nat.add_assoc]

theorem vaultGet_debit (vs : List AssetVault) (ds : List (Asset × Nat)) (a : Asset) :
    vaultGet (debitVaults vs ds) a =
      ((vaultGet vs a).1 - deltaSumAt ds a, (vaultGet vs a).2 + deltaSumAt ds a) := by
  induction ds generalizing vs with
  | nil => simp [debitVaults, deltaSumAt]
  | cons x ds ih =>
    obtain ⟨b, n⟩ := x
    by_cases h : b = a <;> simp [debitVaults, ih, vaultGet_set, h, deltaSumAt, Nat.add_assoc, Nat.sub_sub]

theorem vaultGet_reset (vs : List AssetVault) (same : Bool) (a : Asset) :
    vaultGet (resetVaultEpoch same vs) a = ((vaultGet vs a).1, if same then (vaultGet vs a).2 else 0) := by
  cases same
  · induction vs with
    | nil => rfl
    | cons v vs ih =>
      by_cases h : v.asset = a
      · simp [resetVaultEpoch, vaultGet, h]
      · simpa [resetVaultEpoch, vaultGet, h] using ih
  · rfl

theorem vault_snapshot (vs : List AssetVault) (a : Asset) :
    assocGet (vs.map fun v => (v.asset, v.treasury)) a = (vaultGet vs a).1 ∧
    assocGet (vs.map fun v => (v.asset, v.spent)) a = (vaultGet vs a).2 := by
  induction vs with
  | nil => exact ⟨rfl, rfl⟩
  | cons v vs ih =>
    by_cases h : v.asset = a
    · simp [assocGet, vaultGet, h]
    · simpa [assocGet, vaultGet, h] using ih

theorem deltaSumAt_append (ds es : List (Asset × Nat)) (a : Asset) :
    deltaSumAt (ds ++ es) a = deltaSumAt ds a + deltaSumAt es a := by simp [deltaSumAt]

theorem assetOwedAt_append (ds es : List AssetDue) (a : Asset) :
    assetOwedAt (ds ++ es) a = assetOwedAt ds a + assetOwedAt es a := by simp [assetOwedAt]

theorem assetOwedAt_erase (a : Asset) : ∀ (ds : List AssetDue) (i : Nat) (d : AssetDue), ds[i]? = some d →
    assetOwedAt (ds.eraseIdx i) a + deltaSumAt d.deltas a = assetOwedAt ds a
  | [], _, _, h => by simp at h
  | d :: ds, 0, x, h => by
    obtain rfl := Option.some.inj h
    simp [assetOwedAt, Nat.add_comm]
  | d :: ds, i + 1, x, h => by
    have ih := assetOwedAt_erase a ds i x h
    simp only [assetOwedAt, List.eraseIdx_cons_succ, List.map_cons, List.sum_cons] at *
    omega

theorem uniqueAssets (xs : List Asset) : xs.eraseDups.Nodup := by
  match xs with
  | [] => exact List.nodup_nil
  | a :: xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun h => ?_, uniqueAssets _⟩
    have := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
    simp at this
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem assetTotals_owed (ds : List (Asset × Nat)) (a : Asset) (to : Key) (last : Nat) :
    assetOwedAt ((assetTotals ds).map fun d => ⟨to, [d], last⟩) a = deltaSumAt ds a := by
  have total : ∀ xs : List Asset, xs.Nodup →
      assetOwedAt (xs.map fun b => ⟨to, [(b, deltaSumAt ds b)], last⟩) a =
        if a ∈ xs then deltaSumAt ds a else 0 := by
    intro xs nodup
    induction xs with
    | nil => simp [assetOwedAt]
    | cons b xs ih =>
      obtain ⟨absent, nd⟩ := List.nodup_cons.1 nodup
      specialize ih nd
      simp only [List.map_cons, assetOwedAt, List.sum_cons] at ih ⊢
      rw [ih]
      by_cases h : a = b
      · subst b; simp [deltaSumAt, absent]
      · simp [deltaSumAt, h, Ne.symm h]
  unfold assetTotals
  simp only [List.map_map, Function.comp_def]
  rw [total _ (uniqueAssets _)]
  split
  · rfl
  · rename_i absent
    have none_ : ds.filter (·.1 == a) = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro d hd
      obtain ⟨mem, eq⟩ := List.mem_filter.1 hd
      exact absent (List.mem_eraseDups.2 (List.mem_map.2 ⟨d, mem, eq_of_beq eq⟩))
    simp [deltaSumAt, none_]

theorem assetDuesOf_paid (last : Nat) (as : List Act) (a : Asset) :
    assetOwedAt (assetDuesOf last as) a = deltaSumAt (paidAssets as) a := by
  induction as with
  | nil => rfl
  | cons act as ih =>
    simp only [assetDuesOf, paidAssets, List.flatMap_cons, assetOwedAt_append, deltaSumAt_append] at ih ⊢
    rw [ih]
    cases act
    case payVec to ds =>
      simp only
      split
      · simp [assetOwedAt]
      · rw [assetTotals_owed]
    all_goals rfl

/-- If an asset transfer is admitted, the meter has counted all its entries, including repeated assets. -/
theorem trySpend_meter (T : Terms) (a : Asset) {sp bg sp' bg' : List (Asset × Nat)} {ds : List (Asset × Nat)}
    (h : trySpendAssetDeltas T sp bg ds = some (sp', bg')) :
    let n := deltaSumAt ds a
    assocGet bg' a + n = assocGet bg a ∧ min (assocGet bg a) (T.reserveAt a) ≤ assocGet bg' a ∧
      assocGet sp' a = assocGet sp a + n ∧ assocGet sp' a ≤ max (assocGet sp a) (T.epochCapAt a) := by
  induction ds generalizing sp bg with
  | nil =>
    cases h
    simp [deltaSumAt]; omega
  | cons d ds ih =>
    obtain ⟨b, n⟩ := d
    simp only [trySpendAssetDeltas] at h
    split at h
    · rename_i ok
      simp only [Bool.and_eq_true] at ok
      have spend := of_decide_eq_true ok.2
      unfold SpendOk at spend
      have r := ih h
      by_cases e : b = a
      · subst b
        simp only [assocGet_set, ite_true, Terms.reserveAt, Terms.epochCapAt, deltaSumAt, List.filter_cons, beq_self_eq_true,
          List.map_cons, List.sum_cons] at r ⊢
        omega
      · simpa [assocGet_set, e, deltaSumAt] using r
    · cases h

theorem admitted_assets (T : Terms) (a : Asset) (as : List Act) (p : Purse) :
    let n := deltaSumAt (paidAssets (admitted T p as)) a
    n ≤ assocGet p.assetBudget a ∧ min (assocGet p.assetBudget a) (T.reserveAt a) ≤ assocGet p.assetBudget a - n ∧
      assocGet p.assetSpent a + n ≤ max (assocGet p.assetSpent a) (T.epochCapAt a) := by
  induction as generalizing p with
  | nil => simp [admitted, paidAssets, deltaSumAt]; omega
  | cons act as ih =>
    rw [admitted]
    split
    · rename_i ok
      have r := ih (p.after T act)
      cases act
      case payVec to ds =>
        simp only [Purse.admits, Bool.and_eq_true] at ok
        obtain ⟨⟨sp, bg⟩, e⟩ := Option.isSome_iff_exists.1 ok.2
        have m := trySpend_meter T a e
        simp only [Purse.after, e, paidAssets, List.flatMap_cons, deltaSumAt_append] at r ⊢
        omega
      all_goals simpa [paidAssets, Purse.after, Act.cost] using r
    · exact ih p

/-- At a cut the agent snapshots the purses. Funding and lapsed payments can increase
the live treasury while it waits. No other episode can consume that snapshot. -/
def AssetSafe (T : Terms) (s : Agent M) (a : Asset) : Prop :=
  (vaultGet s.assetVaults a).2 ≤ T.epochCapAt a ∧
    ∀ c, s.cut = some c → assocGet c.assetBudgets a ≤ (vaultGet s.assetVaults a).1 ∧
      assocGet c.assetSpent a = (vaultGet s.assetVaults a).2

def AssetsSafe (T : Terms) (s : Agent M) : Prop := ∀ a, a ≠ native → AssetSafe T s a

theorem AssetsSafe.genesis (T : Terms) (m : Mind M) : AssetsSafe T { mind := m : Agent M } :=
  fun _ _ => ⟨Nat.zero_le _, fun _ h => nomatch h⟩

/-- Native obligations include mail and the outstanding keeper reward. Each other
asset is held either in its treasury or for the recipients of uncollected payments. -/
def Agent.heldAt (s : Agent M) (a : Asset) : Nat :=
  if a = native then s.held else (vaultGet s.assetVaults a).1 + assetOwedAt s.assetDues a

theorem step_asset {H : Host M} {T : Terms} {slot : Nat} {s t : Agent M} {m : Move M} {a : Asset}
    (ne : a ≠ native) (g : AssetSafe T s a) (h : step H T slot s m = some t) :
    AssetSafe T t a ∧ min (s.treasuryAt a) (T.reserveAt a) ≤ t.treasuryAt a ∧
    (t.heldAt a : Int) = s.heldAt a + m.gainAt H T s a := by
  obtain ⟨cap, cut⟩ := g
  simp only [AssetSafe, Agent.treasuryAt, Agent.heldAt, Move.gainAt, ite_eq_right ne]
  cases m with
  | crank x =>
    obtain ⟨c, b, th, e, _, _, _, _, rfl⟩ := crank_some h
    obtain ⟨budget, spent⟩ := cut c e
    have fit := admitted_assets T a th.acts (Purse.ofPrompt (s.asks c))
    simp only [Purse.ofPrompt, Agent.asks, spent] at fit
    simp only [Agent.finish, vaultGet_debit, assetOwedAt_append, assetDuesOf_paid, outcome, Purse.ofPrompt, Agent.asks]
    refine ⟨⟨?_, fun _ h => nomatch h⟩, ?_, ?_⟩ <;> omega
  | cut =>
    simp only [step, Agent.cutOff] at h
    split at h
    · cases h
    have snap := vault_snapshot (resetVaultEpoch (slot / T.epochSlots == s.epoch) s.assetVaults) a
    rw [vaultGet_reset] at snap
    split at h
    · obtain rfl := Option.some.inj h
      simp only [vaultGet_reset]
      refine ⟨⟨?_, fun c e => ?_⟩, Nat.min_le_left .., by simp⟩
      · split <;> omega
      · obtain rfl := Option.some.inj e; exact ⟨Nat.le_of_eq snap.1, snap.2⟩
    split at h
    · obtain rfl := Option.some.inj h
      simp only [vaultGet_reset]
      refine ⟨⟨?_, fun c e => ?_⟩, Nat.min_le_left .., by simp⟩
      · split <;> omega
      · obtain rfl := Option.some.inj e; exact ⟨Nat.le_of_eq snap.1, snap.2⟩
    · cases h
  | fundVec ds =>
    simp only [step] at h
    split at h
    · obtain rfl := Option.some.inj h
      simp only [vaultGet_fund]
      exact ⟨⟨cap, fun c e => ⟨Nat.le_trans (cut c e).1 (Nat.le_add_right ..), (cut c e).2⟩⟩, by omega, by omega⟩
    · cases h
  | collectAsset i =>
    obtain ⟨d, e, rfl⟩ := Option.map_eq_some_iff.1 h
    have := assetOwedAt_erase a s.assetDues i d e
    refine ⟨⟨cap, cut⟩, Nat.min_le_left .., ?_⟩
    simp only [e, Option.map_some, Option.getD_some]
    omega
  | lapseAsset i =>
    obtain ⟨d, e, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain rfl := Option.some.inj h
      have := assetOwedAt_erase a s.assetDues i d e
      simp only [vaultGet_fund]
      exact ⟨⟨cap, fun c e => ⟨Nat.le_trans (cut c e).1 (Nat.le_add_right ..), (cut c e).2⟩⟩, by omega, by omega⟩
    · cases h
  | pass =>
    obtain ⟨_, _, _, rfl⟩ := pass_some h
    exact ⟨⟨cap, fun _ e => nomatch e⟩, Nat.min_le_left .., Int.add_zero _ |>.symm⟩
  | collect i =>
    obtain ⟨_, _, _, rfl⟩ := collect_some h
    exact ⟨⟨cap, cut⟩, Nat.min_le_left .., Int.add_zero _ |>.symm⟩
  | fulfil k r =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := fulfil_some h
    exact ⟨⟨cap, cut⟩, Nat.min_le_left .., Int.add_zero _ |>.symm⟩
  | lapse i =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨⟨cap, cut⟩, Nat.min_le_left .., Int.add_zero _ |>.symm⟩
    · cases h
  | mail _ | fund _ | adopt _ =>
    simp only [step] at h
    repeat' split at h
    all_goals cases h <;> exact ⟨⟨cap, cut⟩, Nat.min_le_left .., Int.add_zero _ |>.symm⟩

theorem Run.assets {H : Host M} {T : Terms} {s t : Agent M} (run : Run H T s t) (g : AssetsSafe T s) :
    AssetsSafe T t ∧ ∀ a, a ≠ native → min (s.treasuryAt a) (T.reserveAt a) ≤ t.treasuryAt a := by
  induction run with
  | nil => exact ⟨g, fun _ _ => Nat.min_le_left ..⟩
  | cons h _ ih =>
    obtain ⟨safe, res⟩ := ih (fun a ne => (step_asset ne (g a ne) h).1)
    refine ⟨safe, fun a ne => ?_⟩
    have := (step_asset ne (g a ne) h).2.1
    have := res a ne
    omega

/-- Every non-native purse reached from a fresh agent satisfies the snapshot
and cap checks, including between a cut and its crank. -/
theorem Run.assetSafe {H : Host M} {T : Terms} {mind : Mind M} {s : Agent M}
    (r : Run H T { mind } s) {a : Asset} (ne : a ≠ native) : AssetSafe T s a :=
  (r.assets (AssetsSafe.genesis T mind)).1 a ne

/-- Each admitted payment has a new due to the specified recipient, for the
total of every occurrence of that asset in the payment. Old dues cannot
supply the witness. -/
theorem finish_payVec {s : Agent M} {T : Terms} {c : Cut} {t : Thought}
    {to : Key} {ds : List (Asset × Nat)} {a : Asset}
    (paid : Act.payVec to ds ∈ (outcome T (s.asks c) t).acts) (named : a ∈ ds.map Prod.fst) :
    ∃ d ∈ (s.finish T c (outcome T (s.asks c) t)).assetDues.drop s.assetDues.length,
      d.to = to ∧ d.last = c.slot + T.lapse ∧ deltaSumAt d.deltas a = deltaSumAt ds a := by
  have total : (a, deltaSumAt ds a) ∈ assetTotals ds :=
    List.mem_map.mpr ⟨a, List.mem_eraseDups.mpr named, rfl⟩
  simp only [Agent.finish, List.drop_left, assetDuesOf]
  let last := c.slot + T.lapse
  by_cases one : ∃ x, assetTotals ds = [x]
  · obtain ⟨x, e⟩ := one
    refine ⟨⟨to, ds, last⟩, List.mem_flatMap.mpr ⟨_, paid, ?_⟩, rfl, rfl, rfl⟩
    simp [e, last]
  · refine ⟨⟨to, [(a, deltaSumAt ds a)], last⟩, List.mem_flatMap.mpr ⟨_, paid, ?_⟩, rfl, rfl, by simp [deltaSumAt]⟩
    simp only
    split
    · rename_i x e
      exact absurd ⟨x, e⟩ one
    · exact List.mem_map.mpr ⟨_, total, rfl⟩

/-! ## In the ledger -/

variable {P : Type}

/-- What a leg under these terms is allowed to be, `read` giving the agent that a commitment is of: a move, and what it moves across every asset `a` in `DeltaVec`. -/
def agentFloor (H : Host M) (T : Terms) (read : Digest → Agent M) (st : LegStatement) : Prop :=
  ∃ m, step H T st.slot (read st.before) m = some (read st.after) ∧
    ∀ a, net (ofDeltas st.deltas) a = m.gainAt H T (read st.before) a

/-- What the account holds beyond what the agent must have. -/
def surplus (read : Digest → Agent M) (v : VkAccount) : Int := net v.port native - (read v.commitment).held

def surplusAt (read : Digest → Agent M) (v : VkAccount) (a : Asset) : Int :=
  net v.port a - (read v.commitment).heldAt a

theorem surplusAt_native (read : Digest → Agent M) (v : VkAccount) :
    surplusAt read v native = surplus read v := by simp [surplusAt, Agent.heldAt, surplus]

/-- Every asset entering or leaving a leg changes the corresponding total obligations
by exactly that amount, including when a payment is split across several dues. -/
theorem step_heldAt {H : Host M} {T : Terms} {slot : Nat} {s t : Agent M} {m : Move M}
    (g : Good T s) (assets : AssetsSafe T s) (one : step H T slot s m = some t) (a : Asset) :
    (t.heldAt a : Int) = s.heldAt a + m.gainAt H T s a := by
  by_cases e : a = native
  · subst a; simpa [Agent.heldAt, Move.gainAt] using step_held g one
  · exact (step_asset e (assets a e) one).2.2

theorem AllAllowed.run {allows : Floors} {f : Digest} {H : Host M} {T : Terms} {read : Digest → Agent M} (floor : allows f = agentFloor H T read) {tx : Digest} {slot : Nat}
    {v w : VkAccount} (h : AllAllowed (P := P) allows f tx slot v w) (g : Good T (read v.commitment))
    (assets : AssetsSafe T (read v.commitment)) :
    Run H T (read v.commitment) (read w.commitment) ∧ ∀ a, surplusAt read w a = surplusAt read v a := by
  induction h with
  | same v => exact ⟨.nil _, fun _ => rfl⟩
  | leg l ok _ ih =>
    rw [floor] at ok
    obtain ⟨m, one, moved⟩ := ok
    simp only [VkAccount.states] at one moved
    obtain ⟨run, same⟩ := ih (step_good g one) (fun a ne => (step_asset ne (assets a ne) one).1)
    refine ⟨.cons one run, fun a => (same a).trans ?_⟩
    show net (adjust _ (ofDeltas l.deltas)) a - ((read l.commitment).heldAt a : Int) = _
    rw [net_adjust, moved, step_heldAt g assets one a]
    unfold surplusAt; omega

/-- **What a batch does to an agent is a run of it**, whoever sent the actions: from a state whose floored accounts refine their floors, the account is there after any accepted batch, under the same floor, its agent
went from what it was to what it is by its own moves, and it holds at least as much beyond what the agent must have as before. -/
theorem agent_over_batch {cfg : Config} {be : Backend P} {allows : Floors} (sound : FloorSound be allows) {k : Key} {f : Digest} {H : Host M} {T : Terms} {read : Digest → Agent M}
    (floor : allows f = agentFloor H T read) :
    ∀ (acts : List (Action P)) {s s' : L2State}, applyAll cfg be s acts = some s' → Floored be allows s → ∀ {v : VkAccount}, get k s.accounts = some (.vk v) → v.floor = some f →
      Good T (read v.commitment) → AssetsSafe T (read v.commitment) →
        ∃ w, get k s'.accounts = some (.vk w) ∧ w.floor = some f ∧ Run H T (read v.commitment) (read w.commitment) ∧
          ∀ a, surplusAt read v a ≤ surplusAt read w a
  | [], s, s', h, _, v, g, ef, _, _ => by
    obtain rfl := (Option.some.inj h).symm
    exact ⟨v, g, ef, .nil _, fun _ => Int.le_refl _⟩
  | a :: acts, s, s', h, fl, v, g, ef, good, assets => by
    simp only [applyAll] at h
    split at h
    · cases h
    rename_i s₁ e
    have one : applyAll cfg be s [a] = some s₁ := by simp only [applyAll, e]
    obtain ⟨fl₁, ⟨u, gu, eu, _⟩, each⟩ := solanaSquared_upgrade_preserves_floor sound [a] one fl g ef
    obtain ⟨m, m', x, y, r1, r2, g1, g2, how⟩ := each [] a [] rfl
    obtain rfl := Option.some.inj r1
    obtain rfl := Option.some.inj (e.symm.trans r2)
    obtain rfl := Account.vk.inj (Option.some.inj (g.symm.trans g1))
    obtain rfl := Account.vk.inj (Option.some.inj (gu.symm.trans g2))
    have first : Run H T (read v.commitment) (read u.commitment) ∧ ∀ a, surplusAt read v a ≤ surplusAt read u a := by
      rcases how with ⟨tx, slot, all⟩ | ⟨e1, e2⟩ | ⟨d, _, _, rfl⟩
      · obtain ⟨r, q⟩ := AllAllowed.run floor all good assets
        exact ⟨r, fun a => Int.le_of_eq (q a).symm⟩
      · exact ⟨by rw [e1]; exact .nil _, fun _ => by unfold surplusAt; rw [e1, e2]; exact Int.le_refl _⟩
      · refine ⟨.nil _, fun a => ?_⟩
        show net v.port a - _ ≤ net (bump _ _ v.port) a - ((read v.commitment).heldAt a : Int)
        rw [net_bump]; split <;> omega
    obtain ⟨w, gw, ew, run, more⟩ := agent_over_batch sound floor acts h fl₁ gu eu (first.1.good good) (first.1.assets assets).1
    exact ⟨w, gw, ew, first.1.append run, fun a => Int.le_trans (first.2 a) (more a)⟩

/-- An agent that owes 100 of an asset and has none of it is covered in lamports, and not in that asset: what `agent_keeps` asks and gives
of every asset is more than the same of lamports alone. -/
#tooth tooth_covered_in_lamports_owes_an_asset :
    let s : Agent Unit := { mind := .vk 1#400, assetDues := [⟨2#400, [(7#64, 100)], 9⟩] }
    let v : VkAccount := ⟨1#400, none, 5#400, [], 0⟩
    surplusAt (fun _ => s) v native = 0 ∧ surplusAt (fun _ => s) v 7#64 = -100 ∧
      surplusAt (fun _ => s) { v with port := [(7#64, 100)] } 7#64 = 0 := by
  decide +kernel

/-- **What holds of an agent after any batch**, if the proofs that the batch shows are true: its account covers all that it owes and has, its reserve is there if it was, and the epoch's spending is within its cap. -/
theorem agent_keeps {cfg : Config} {be : Backend P} {allows : Floors} {acts : List (Action P)} {s s' : L2State} (sound : FloorSound (be.shownAll cfg s acts) allows)
    {k : Key} {f : Digest} {H : Host M} {T : Terms} {read : Digest → Agent M} (floor : allows f = agentFloor H T read)
    (run : applyAll cfg be s acts = some s') (fl : Floored (be.shownAll cfg s acts) allows s) {v : VkAccount}
    (at_ : get k s.accounts = some (.vk v)) (ef : v.floor = some f) (good : Good T (read v.commitment))
    (assets : AssetsSafe T (read v.commitment)) (covered : ∀ a, 0 ≤ surplusAt read v a) :
    ∃ w, get k s'.accounts = some (.vk w) ∧ w.floor = some f ∧ Good T (read w.commitment) ∧ AssetsSafe T (read w.commitment) ∧
      ∀ a, 0 ≤ surplusAt read w a ∧ surplusAt read v a ≤ surplusAt read w a ∧
        min ((read v.commitment).treasuryAt a) (T.reserveAt a) ≤ (read w.commitment).treasuryAt a ∧
        (read w.commitment).spentAt a ≤ T.epochCapAt a := by
  obtain ⟨w, gw, fw, r, le⟩ := agent_over_batch sound floor acts (applyAll_shown.trans run) fl at_ ef good assets
  obtain ⟨safe, res⟩ := r.assets assets
  refine ⟨w, gw, fw, r.good good, safe, fun a => ⟨Int.le_trans (covered a) (le a), le a, ?_⟩⟩
  by_cases e : a = native
  · subst a
    simpa only [Agent.treasuryAt, Agent.spentAt, Terms.reserveAt, Terms.epochCapAt, Terms.boundsAt, ite_true] using
      And.intro (reserve_never_touched r good) (r.good good).cap
  · exact ⟨res a e, by simpa only [Agent.spentAt, ite_eq_right e] using (safe a e).1⟩

/-- **Nobody has its key**: where no consent to replace the key is ever accepted, as none is of `Terms`, the account at `k` stays under it over any batch. -/
theorem keyless {cfg : Config} {be : Backend P} {k : Key} {vk : Digest} (none_ : ∀ tx j n next p, be.handover vk tx j n next p = false) :
    ∀ (acts : List (Action P)) {s s' : L2State}, applyAll cfg be s acts = some s' → ∀ {v : VkAccount}, get k s.accounts = some (.vk v) → v.vk = vk →
      ∃ w, get k s'.accounts = some (.vk w) ∧ w.vk = vk
  | [], s, s', h, v, g, e => by
    obtain rfl := (Option.some.inj h).symm
    exact ⟨v, g, e⟩
  | a :: acts, s, s', h, v, g, e => by
    simp only [applyAll] at h
    split at h
    · cases h
    rename_i s₁ one
    obtain ⟨u, gu, _, how⟩ := vkAccount_needs_its_key one g
    have same : u.vk = vk := by
      rcases how with rfl | ⟨_, _, up⟩ | ⟨_, _, _, _, _, up⟩ | ⟨_, _, _, rfl⟩
      · exact e
      · exact up.vk_eq.trans e
      · have := up.handover; rw [e, none_] at this; cases this
      · exact e
    exact keyless none_ acts h gu same

#assert_std_axioms Run.assetSafe finish_payVec
#assert_std_axioms assocGet_set vaultGet_set vaultGet_fund vaultGet_debit vaultGet_reset vault_snapshot deltaSumAt_append assetOwedAt_append
  assetOwedAt_erase uniqueAssets assetTotals_owed assetDuesOf_paid trySpend_meter admitted_assets AssetsSafe.genesis step_asset Run.assets
  surplusAt_native step_heldAt tooth_covered_in_lamports_owes_an_asset
#assert_std_axioms payVec_places payVec_collectable owed_append fees_append owed_duesOf Purse.after_none_fields Purse.admits_of_cost_some
  owed_eraseIdx owed_erase owes_some calls_duesOf crank_some pass_some collect_some fulfil_some Agent.finish_good Good.used
  Run.append step_reserve Meanwhile.keeps mem_or_eraseIdx owes_erase Run.over AllAllowed.run
  futamuraSoonGate_two_owners admitted_soons_whitelisted admits_soon_eq_gate admitted_fits Good.genesis step_good step_calls Run.good step_held mail_never_drains_treasury reserve_never_touched epoch_cap Host.OneThought.eq episode_output_unique
  crank_never_waits_for_anybody withheld_draw_never_blocks brain_never_blocks pass_is_after_every_crank a_call_is_paid_on_a_receipt fulfil_iff
  fulfil_commutes_out_of_order a_call_is_paid_once receipt_pays_once letters_can_be_sealed a_mind_is_its_own_choice carriers_choose_nothing agent_over_batch agent_keeps keyless

end PanZk.Zkvm.SolanaSquared.Sovereign
