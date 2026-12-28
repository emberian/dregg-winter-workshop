-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredClosing
import PanZk.Zkvm.SolanaSquaredSbpfStuckBatch
import PanZk.Zkvm.SbpfChipletSound.Runs
import PanZk.Zkvm.SolanaSquaredFoldSound
import PanZk.Zkvm.SolanaSquaredBook.SignedOrders
import PanZk.Zkvm.SolanaSquaredBook.ChildSettles
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgramWords
import PanZk.Zkvm.SolanaSquaredBook.ClosedSound
import PanZk.Zkvm.SolanaSquaredBook.SignedRightsSound

/-!
# What a batch closed with the proofs of its claims states

`SolanaSquaredClosing.closingBook` verifies the proof of a batch or of a fold of batches, and the proofs of some of the claims it leaves.

* `closingBook_run`: what an accepted run of the emitted book establishes (`ClosingRun`): its child was checked as a fold checks one, and every claim of the child had its lane, in
  order (`Walk`): it is left, and is in the digest the run states; or a proof shows it (`ByProof`); or it is one of a stretch of claims that two proofs show, the legs of orders and that of the
  market that filled them (`Traded`), or by one, the legs and the cells of a transaction of bearer rights (`Righted`).
* `ShownLeg`: the claim is a leg of an account whose key names the shapes of a program's proofs (`provenKey`); the one verifier returned on a part of the heap whose descriptor has one of
  those names (`Checked`; `checked_proof`: so the part holds the streams of a proof of that shape, or other words of its descriptor's name, which are given); and that proof's
  statement is of a run from the leg's commitment before to the one after, on the key's terms, that gained what the leg moves (`Gains`).
* `Below`: the claim is the leg of the account of a ledger inside this one, and the one verifier returned on a proof under the same keys of what that ledger did, which leaves nothing to be claimed. What the lane
  compares of the two is `LegFits`, what L1 compares when it is shown such a proof itself.
* `closing_is_closed`: with the child's statement that of a run of the step book, the closing's is that of a step whose claims are shown but for those it leaves (`ClosedBy`).
* `closing_settles`: who compares the outputs with a deposit list, an exit list and the claims it checked itself has a batch of the kernel, under any verifiers that take what the
  proofs say. What a tree of batches, folds and closings says, and that it settles alone when it leaves nothing, is in `SolanaSquaredClosingTree`.
* `provenKey_is_not_one` (`SolanaSquaredClosingVenue`): nobody signs for an account whose key names programs.

What is taken as given of a proof is what the soundness of its proof system gives (`Says`): that a checked part of the heap of the name `n` states what is so.
The other statements hold unless two blocks that were hashed collide (`Broken`).
-/

namespace PanZk.Zkvm.SolanaSquared.Closing

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.TransparentRun (heapStream Streams)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentMachine (IsMachine has_of machineBook ids describes nameOf readBy Child IsProof)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

/-! ## The lanes of claims, as values -/

/-- The claims of a list that are left, those with `false`. -/
def kept : List (Dg × Bool) → List Dg
  | [] => []
  | (_, true) :: l => kept l
  | (y, false) :: l => y :: kept l

/-- From the chain `acc` to the chain `target` by claims of which each is shown (`By`) or left, `out` being the chain `left` with those left. -/
def Walked (H : Comp) (Q : Asked) (By : Dg → Prop) (acc target left out : Dg) : Prop :=
  ∃ l : List (Dg × Bool), (∀ y, (y, true) ∈ l → By y) ∧ ChainIn H Q acc (l.map (·.1)) ∧ chainFrom H acc (l.map (·.1)) = target ∧
    ChainIn H Q left (kept l) ∧ out = chainFrom H left (kept l)

/-- A list of claim marks respects `Pair`: every discharged claim `(y, true)` is either justified by
`Single y` or immediately followed in the list by a kept companion `(y₁, false)` with `Pair y y₁`. -/
def PairedMarks (Single : Dg → Prop) (Pair : Dg → Dg → Prop) (l : List (Dg × Bool)) : Prop :=
  ∀ y, (y, true) ∈ l → Single y ∨ ∃ y₁ pre post, Pair y y₁ ∧ l = pre ++ (y, true) :: (y₁, false) :: post

/-- The same as the run has it: a stretch of claims may be known by its two ends alone (`Some`), as a proof's statement has it,
or a discharged claim may be paired with the claim immediately after it (`Pair`), which stays in `left`. -/
inductive Walk (H : Comp) (Q : Asked) (By : Dg → Prop) (Pair : Dg → Dg → Prop) (Some_ : Dg → Dg → Prop) (target : Dg) : Dg → Dg → Dg → Prop
  | done (left : Dg) : Walk H Q By Pair Some_ target target left left
  | leave {acc left out y : Dg} (qa : Q acc y) (ql : Q left y) (h : Walk H Q By Pair Some_ target (H acc y) (H left y) out) : Walk H Q By Pair Some_ target acc left out
  | show {acc left out y : Dg} (qa : Q acc y) (hy : By y) (h : Walk H Q By Pair Some_ target (H acc y) left out) : Walk H Q By Pair Some_ target acc left out
  | pair {acc left out y₀ y₁ : Dg} (qa₀ : Q acc y₀) (qa₁ : Q (H acc y₀) y₁) (ql₁ : Q left y₁) (hp : Pair y₀ y₁)
      (h : Walk H Q By Pair Some_ target (H (H acc y₀) y₁) (H left y₁) out) : Walk H Q By Pair Some_ target acc left out
  | stretch {acc acc' left out : Dg} (hs : Some_ acc acc') (h : Walk H Q By Pair Some_ target acc' left out) : Walk H Q By Pair Some_ target acc left out

/-- A walk yields a list of marked claims where every paired discharge `(y₀, true)` is immediately followed by its kept companion `(y₁, false)`. -/
theorem Walk.walked_full {By Single By' : Dg → Prop} {Pair : Dg → Dg → Prop} {Some_ : Dg → Dg → Prop}
    (oneS : ∀ y, By y → Single y) (one : ∀ y, Single y → By' y) (pair_ : ∀ y₀ y₁, Pair y₀ y₁ → By' y₀)
    (some_ : ∀ x x', Some_ x x' → ∃ m : List Dg, ChainIn H Q x m ∧ chainFrom H x m = x' ∧ ∀ y ∈ m, Single y)
    {target acc left out : Dg} (h : Walk H Q By Pair Some_ target acc left out) :
    ∃ l : List (Dg × Bool), (∀ y, (y, true) ∈ l → By' y) ∧ PairedMarks Single Pair l ∧
      ChainIn H Q acc (l.map (·.1)) ∧ chainFrom H acc (l.map (·.1)) = target ∧
      ChainIn H Q left (kept l) ∧ out = chainFrom H left (kept l) := by
  induction h with
  | done left =>
    exact ⟨[], fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, trivial, rfl, trivial, rfl⟩
  | @leave acc left out y qa ql _ ih =>
    obtain ⟨l, by_, pm, hc, e, hk, o⟩ := ih
    refine ⟨(y, false) :: l, fun z m => ?_, fun z m => ?_, ⟨qa, hc⟩, e, ⟨ql, hk⟩, o⟩
    · rcases List.mem_cons.1 m with m | m
      · cases m
      · exact by_ z m
    · rcases List.mem_cons.1 m with m | m
      · cases m
      · rcases pm z m with hs | ⟨y₁, pre, post, hp, rfl⟩
        · exact .inl hs
        · exact .inr ⟨y₁, (y, false) :: pre, post, hp, rfl⟩
  | @«show» acc left out y qa hy _ ih =>
    obtain ⟨l, by_, pm, hc, e, hk, o⟩ := ih
    refine ⟨(y, true) :: l, fun z m => ?_, fun z m => ?_, ⟨qa, hc⟩, e, hk, o⟩
    · rcases List.mem_cons.1 m with m | m
      · cases m; exact one _ (oneS _ hy)
      · exact by_ z m
    · rcases List.mem_cons.1 m with m | m
      · cases m; exact .inl (oneS _ hy)
      · rcases pm z m with hs | ⟨y₁, pre, post, hp, rfl⟩
        · exact .inl hs
        · exact .inr ⟨y₁, (y, true) :: pre, post, hp, rfl⟩
  | @pair acc left out y₀ y₁ qa₀ qa₁ ql₁ hp _ ih =>
    obtain ⟨l, by_, pm, hc, e, hk, o⟩ := ih
    refine ⟨(y₀, true) :: (y₁, false) :: l, fun z m => ?_, fun z m => ?_, ⟨qa₀, qa₁, hc⟩, e, ⟨ql₁, hk⟩, o⟩
    · rcases List.mem_cons.1 m with m | m
      · cases m; exact pair_ _ _ hp
      · rcases List.mem_cons.1 m with m | m
        · cases m
        · exact by_ z m
    · rcases List.mem_cons.1 m with m | m
      · cases m; exact .inr ⟨y₁, [], l, hp, rfl⟩
      · rcases List.mem_cons.1 m with m | m
        · cases m
        · rcases pm z m with hs | ⟨y₂, pre, post, hp', rfl⟩
          · exact .inl hs
          · exact .inr ⟨y₂, (y₀, true) :: (y₁, false) :: pre, post, hp', rfl⟩
  | @stretch acc acc' left out hs _ ih =>
    obtain ⟨l, by_, pm, hc, e, hk, o⟩ := ih
    obtain ⟨m, mc, me, all⟩ := some_ _ _ hs
    have fst : (m.map fun y => (y, true)).map (·.1) = m := by rw [List.map_map]; exact List.map_id m
    have none_ : ∀ m : List Dg, kept ((m.map fun y => (y, true)) ++ l) = kept l := by
      intro m
      induction m with
      | nil => rfl
      | cons y m ih => exact ih
    refine ⟨(m.map fun y => (y, true)) ++ l, fun z h => ?_, fun z h => ?_, ?_, ?_, by rw [none_]; exact hk, by rw [none_]; exact o⟩
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨y, hy, e⟩ := List.mem_map.1 h
        cases e; exact one _ (all _ hy)
      · exact by_ z h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨y, hy, e⟩ := List.mem_map.1 h
        cases e; exact .inl (all _ hy)
      · rcases pm z h with hs' | ⟨y₁, pre, post, hp, rfl⟩
        · exact .inl hs'
        · exact .inr ⟨y₁, (m.map fun y => (y, true)) ++ pre, post, hp, by rw [List.append_assoc]⟩
    · rw [List.map_append, fst]; exact ChainIn.append.2 ⟨mc, by rw [me]; exact hc⟩
    · rw [List.map_append, fst, chainFrom_append, me]; exact e

/-- A walk is over claims, when each stretch and each paired discharge is of claims that are shown. -/
theorem Walk.walked {By By' : Dg → Prop} {Pair : Dg → Dg → Prop} {Some_ : Dg → Dg → Prop} (one : ∀ y, By y → By' y)
    (pair_ : ∀ y₀ y₁, Pair y₀ y₁ → By' y₀)
    (some_ : ∀ x x', Some_ x x' → ∃ m : List Dg, ChainIn H Q x m ∧ chainFrom H x m = x' ∧ ∀ y ∈ m, By' y) {target acc left out : Dg}
    (h : Walk H Q By Pair Some_ target acc left out) : Walked H Q By' acc target left out := by
  obtain ⟨l, by_, _, hc, e, hk, o⟩ := h.walked_full one (fun _ h => h) pair_ some_
  exact ⟨l, by_, hc, e, hk, o⟩

/-! ## What a proof shows -/

/-- The words of the out record of the part of the heap at `base`: its descriptor's name, then the statement. -/
def outOf (mem : Heap) (base : Word) : Nat → Word := heapStream mem (base + (mem (base + 4#64)).2)

/-- The verifier was called on the part of the heap at `base`, an even cell below `2^32`, and returned, and its out record has the name `name`. -/
structure Checked (CallOk : SRec → Prop) (mem : Heap) (base : Word) (name : Dg) : Prop where
  even : base.getLsbD 0 = false
  low : base.toNat < 2 ^ 32
  call : ∃ f f', CallOk ⟨0#64, 0#64, base, f, (mem (base + 4#64)).2, f', 0#64, []⟩
  name : dgS (outOf mem base) 0 = name

theorem Checked.mono {C C' : SRec → Prop} (h : ∀ c, C c → C' c) {mem : Heap} {base : Word} {name : Dg} (k : Checked C mem base name) :
    Checked C' mem base name :=
  { k with call := let ⟨f, f', c⟩ := k.call; ⟨f, f', h _ c⟩ }

/-- The statement in the out record `S` is of a run from `before` to `after` on the arguments `terms`, whose second and third outputs are `d0` and `d1`. -/
structure Gains (S : Nat → Word) (before after terms : Dg) (d0 d1 : Word) : Prop where
  before : dgS S (nameWords + preAt) = before
  after : dgS S (nameWords + settledAt) = after
  terms : dgS S (nameWords + instAt) = terms
  lamports : S (nameWords + (outsAt + 1)) = d0
  amount : S (nameWords + (outsAt + 2)) = d1

/-- The key of an account whose legs proofs show, of the kind `kind`: `provenKey` for `18` and `boundKey` for `23`. -/
def kindKey (kind : Word) (H : Comp) (names terms : Dg) (a : Word) : Dg := chainFrom H ⟨kind, a, 0#64, 0#64⟩ (provenBlocks names terms)

/-- **The claim `y` is shown by a proof**, whose out record is `S`: it is the leg of the account `key` in the transaction `tx`, for the instance `inst`, that moves the asset `a`, of the count `nonce` and in the slot `slot`; the account's
key is of the kind `kind` and of a list of names; a part of the heap was checked whose name is in the list; and that proof's statement is of a run that makes the leg. -/
def ShownLeg (H : Comp) (Q : Asked) (CallOk : SRec → Prop) (mem : Heap) (kind : Word) (inst y tx key : Dg) (a nonce slot : Word) (S : Nat → Word) : Prop :=
  ∃ (com : Dg) (d0 d1 : Word) (before : Dg) (l : List Dg) (terms : Dg) (base : Word) (name : Dg),
    y = chain H (legOf tx key com d0 a d1 before (kindKey kind H (chain H l) terms a) inst nonce slot) ∧
    ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before (kindKey kind H (chain H l) terms a) inst nonce slot) ∧
    ChainIn H Q ⟨kind, a, 0#64, 0#64⟩ (provenBlocks (chain H l) terms) ∧ ChainIn H Q Dg.zero l ∧
    name ∈ l ∧ Checked CallOk mem base name ∧ S = outOf mem base ∧ Gains S before com terms d0 d1

/-- The statement in the out record `S` is of a run that was told the transaction `tx`, the count `nonce`, the slot `slot`, the account `key` and the instance `inst`. -/
structure Where (S : Nat → Word) (tx key inst : Dg) (nonce slot : Word) : Prop where
  tx : dgS S (nameWords + (outsAt + 3)) = tx
  nonce : S (nameWords + (outsAt + 7)) = nonce
  slot : S (nameWords + (outsAt + 8)) = slot
  key : dgS S (nameWords + (outsAt + 9)) = key
  inst : dgS S (nameWords + (outsAt + 13)) = inst

/-- Outputs 17..22 of a paired-bound program: the companion account `peer` and the native lamports `paid` it must receive. -/
structure Paired (S : Nat → Word) (peer : Dg) (paid : Word) : Prop where
  peer : dgS S (nameWords + (outsAt + 17)) = peer
  paid : S (nameWords + (outsAt + 21)) = paid

/-- A leg under a `pairedKey` (`24#64`) whose proof states `Where` and `Paired`, paired with the immediately following
companion claim `y₁` of `peer` receiving `+paid` native lamports and no other asset in the same transaction, instance and slot. -/
def PairedWith (H : Comp) (Q : Asked) (CallOk : SRec → Prop) (mem : Heap) (inst y₀ y₁ : Dg) : Prop :=
  ∃ (tx key peer com₁ before₁ vk₁ : Dg) (a nonce slot paid nonce₁ : Word) (S : Nat → Word),
    ShownLeg H Q CallOk mem 24#64 inst y₀ tx key a nonce slot S ∧
    Where S tx key inst nonce slot ∧
    Paired S peer paid ∧
    y₁ = chain H (legOf tx peer com₁ paid 0#64 0#64 before₁ vk₁ inst nonce₁ slot) ∧
    ChainIn H Q Dg.zero (legOf tx peer com₁ paid 0#64 0#64 before₁ vk₁ inst nonce₁ slot)

/-- A leg that a program's proof shows: under a `provenKey`, or under a `boundKey` by a proof that says where the leg is. -/
def ByProof (H : Comp) (Q : Asked) (CallOk : SRec → Prop) (mem : Heap) (inst y : Dg) : Prop :=
  (∃ tx key a nonce slot S, ShownLeg H Q CallOk mem 18#64 inst y tx key a nonce slot S) ∨
    ∃ tx key a nonce slot S, ShownLeg H Q CallOk mem 23#64 inst y tx key a nonce slot S ∧ Where S tx key inst nonce slot

/-- The statement in the out record `S` is of the orders' book: for the instance `inst`, from the chain `acc` to `mid`, with `count` orders of the transaction `tx` on the account `market` and
its asset `a`, of the digest `slips`. -/
structure OrdersOf (S : Nat → Word) (inst acc mid : Dg) (count : Word) (tx market : Dg) (a : Word) (slips : Dg) : Prop where
  acc : dgS S (nameWords + preAt) = acc
  mid : dgS S (nameWords + settledAt) = mid
  inst : dgS S (nameWords + instAt) = inst
  count : S (nameWords + outsAt) = count
  tx : dgS S (nameWords + (outsAt + 1)) = tx
  market : dgS S (nameWords + (outsAt + 5)) = market
  asset : S (nameWords + (outsAt + 9)) = a
  slips : dgS S (nameWords + (outsAt + 10)) = slips

/-- **Claims from the chain `acc` to `acc'` that two proofs show**: the legs of orders, by a proof of the orders' book, whose name is the third of the keys; and after them the leg
of the market, by a proof that its key names, which has as many orders, of the same digest. -/
def Traded (H : Comp) (Q : Asked) (CallOk : SRec → Prop) (mem : Heap) (inst keys acc acc' : Dg) : Prop :=
  ∃ (ns : List Dg) (name : Dg) (base : Word) (mid y tx key : Dg) (a nonce slot count : Word) (slips : Dg) (S : Nat → Word),
    chain H ns = keys ∧ ChainIn H Q Dg.zero ns ∧ ns[ordersKey]? = some name ∧ Checked CallOk mem base name ∧ OrdersOf (outOf mem base) inst acc mid count tx key a slips ∧
    ShownLeg H Q CallOk mem 18#64 inst y tx key a nonce slot S ∧ S (nameWords + outsAt) = count ∧ dgS S (nameWords + (outsAt + 3)) = slips ∧ Q mid y ∧ acc' = H mid y

/-- The statement in the out record `S` is for the instance `inst`, from the chain `acc` to `acc'`. -/
structure StretchOf (S : Nat → Word) (inst acc acc' : Dg) : Prop where
  acc : dgS S (nameWords + preAt) = acc
  inst : dgS S (nameWords + instAt) = inst
  next : dgS S (nameWords + settledAt) = acc'

/-- **Claims from the chain `acc` to `acc'` that a proof of the rights' book shows**, whose name is the fourth of the keys. -/
def Righted (H : Comp) (Q : Asked) (CallOk : SRec → Prop) (mem : Heap) (inst keys acc acc' : Dg) : Prop :=
  ∃ (ns : List Dg) (name : Dg) (base : Word), chain H ns = keys ∧ ChainIn H Q Dg.zero ns ∧ ns[rightsKey]? = some name ∧ Checked CallOk mem base name ∧ StretchOf (outOf mem base) inst acc acc'

/-- The first root in the statement of the proof that this one closes, where the entry has it: cell `0` says which part of the heap that is (`CheckedBatch.first`). -/
def firstRoot (mem : Heap) : Dg := dgS (outOf mem (mem 0#64).1) (nameWords + preAt)

/-- A single checked execution descriptor consumed a nonempty stretch (slots 6 or 7). The state in which it looked for deployed programs is the one that the closed proof begins with. -/
def Executed (H : Comp) (Q : Asked) (C : SRec → Prop) (mem : Heap) (inst keys acc post : Dg) : Prop :=
  ∃ (ns : List Dg) (name : Dg) (base : Word) (j : Nat) (count : Word),
    chain H ns = keys ∧ ChainIn H Q Dg.zero ns ∧ 5 < j ∧ j < 8 ∧ ns[j]? = some name ∧ Checked C mem base name ∧
    dgS (outOf mem base) (nameWords + preAt) = acc ∧ dgS (outOf mem base) (nameWords + instAt) = inst ∧
    dgS (outOf mem base) (nameWords + settledAt) = post ∧ outOf mem base (nameWords + outsAt) = count ∧
    0 < count.toNat ∧ count.toNat < 65 ∧ dgS (outOf mem base) (nameWords + (outsAt + 1)) = firstRoot mem

/-- Claims from the chain `acc` to `acc'` that are shown together. -/
def Stretch (H : Comp) (Q : Asked) (CallOk : SRec → Prop) (mem : Heap) (inst keys acc acc' : Dg) : Prop :=
  Traded H Q CallOk mem inst keys acc acc' ∨ Righted H Q CallOk mem inst keys acc acc' ∨ Executed H Q CallOk mem inst keys acc acc'

/-- A record of a list of blocks is one of them. -/
theorem mem_blocksAt (mem : Heap) : ∀ (n j : Nat) (p : Word), j < n → recAt mem (p + BitVec.ofNat 64 (2 * j)) ∈ blocksAt mem p n
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, p, _ => by
    show recAt mem (p + 0#64) ∈ recAt mem p :: _
    rw [BitVec.add_zero]; exact List.mem_cons_self
  | n + 1, j + 1, p, h => by
    refine List.mem_cons_of_mem _ ?_
    have e : p + BitVec.ofNat 64 (2 * (j + 1)) = p + 2#64 + BitVec.ofNat 64 (2 * j) := by
      rw [BitVec.add_assoc, show 2 * (j + 1) = 2 + 2 * j by omega, BitVec.ofNat_add]
    rw [e]
    exact mem_blocksAt mem n j (p + 2#64) (by omega)

/-- The record number `j` of a list of blocks. -/
theorem blocksAt_get (mem : Heap) : ∀ (n j : Nat) (p : Word), j < n → (blocksAt mem p n)[j]? = some (recAt mem (p + BitVec.ofNat 64 (2 * j)))
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, p, _ => by
    show some (recAt mem p) = some (recAt mem (p + 0#64))
    rw [BitVec.add_zero]
  | n + 1, j + 1, p, h => by
    show (blocksAt mem (p + 2#64) n)[j]? = _
    rw [blocksAt_get mem n j (p + 2#64) (by omega), BitVec.add_assoc, show 2 * (j + 1) = 2 + 2 * j by omega, BitVec.ofNat_add]

theorem twice (j : Word) : j + j = BitVec.ofNat 64 (2 * j.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ## What the proof of a ledger inside this one shows -/

/-- The words of the statement of a part of the heap from where a batch's outputs are, its key having the number `j`. -/
def tailOf (mem : Heap) (base j : Word) : Nat → Word := heapStream mem (base + (mem (base + 4#64)).2 + if j.toNat < ordersKey then 2#64 else 0#64)

/-- The part of the heap at `base` was checked, and is of a span of batches under the keys `l`, which hash to `keys`: its name is the one with the number `j`, not the orders'; and if it takes in proofs itself, its keys
are the same. -/
structure SpanChecked (H : Comp) (Q : Asked) (CallOk : SRec → Prop) (mem : Heap) (keys : Dg) (l : List Dg) (base j : Word) : Prop where
  names : chain H l = keys
  asked : ChainIn H Q Dg.zero l
  even : base.getLsbD 0 = false
  low : base.toNat < 2 ^ 32
  call : ∃ f f', CallOk ⟨0#64, 0#64, base, f, (mem (base + 4#64)).2, f', 0#64, []⟩
  name : l[j.toNat]? = some (dgS (outOf mem base) 0)
  span : j.toNat < 6
  batch : j ≠ BitVec.ofNat 64 ordersKey ∧ j ≠ BitVec.ofNat 64 rightsKey
  same : j.toNat < ordersKey → dgS (outOf mem base) (nameWords + keysAt) = keys

theorem SpanChecked.mono {C C' : SRec → Prop} (h : ∀ c, C c → C' c) {mem : Heap} {keys : Dg} {l : List Dg} {base j : Word} (k : SpanChecked H Q C mem keys l base j) :
    SpanChecked H Q C' mem keys l base j :=
  { k with call := let ⟨f, f', c⟩ := k.call; ⟨f, f', h _ c⟩ }

/-- What that part states, with the entries `ds` and the exits `es` that were told of its digests. It counts under the keys. -/
def saidAt (mem : Heap) (keys : Dg) (base j : Word) (ds es : List Crossing) : Said :=
  ⟨keys, dgS (outOf mem base) (nameWords + instAt), dgS (outOf mem base) (nameWords + preAt), dgS (outOf mem base) (nameWords + settledAt), tailOf mem base j (nameWords + outsAt),
    dgS (tailOf mem base j) (nameWords + (outsAt + 1)), ds, es⟩

/-- The blocks of `ledgerKey` after its first. -/
def ledgerBlocks (program keys : Dg) : List Dg := [program, keys] ++ List.replicate keyDepth provenTail

/-- The key of a ledger's account by its code, which here is the hash of the keys. -/
def ledgerVk (H : Comp) (program : Dg) (code : List Dg) : Dg := ledgerKey H program (code.headD Dg.zero)

/-- **The claim `y` is the leg of a ledger inside this one, by a proof of what that ledger did.** The proof is under this one's own keys (`SpanChecked`), and leaves nothing to be claimed; the entries `ds` and the exits `es`
are those that it states; and the leg `g` is the one that they make (`LegFits`), of the account whose key names the keys. The blocks that were hashed are given for what is owed (`ups_are_paid`). -/
structure Below (H : Comp) (Q : Asked) (CallOk : SRec → Prop) (mem : Heap) (inst keys y : Dg) (g : ChildLeg) (program : Dg) (ds es : List Crossing) (l : List Dg) (base j : Word) : Prop where
  checked : SpanChecked H Q CallOk mem keys l base j
  nothing : (saidAt mem keys base j ds es).claims = Dg.zero
  entered : dgS (tailOf mem base j) (nameWords + (outsAt + 5)) = chain H (inBlocks ds) ∧ ChainIn H Q Dg.zero (inBlocks ds)
  exited : dgS (tailOf mem base j) (nameWords + (outsAt + 9)) = chain H (outBlocks es) ∧ ChainIn H Q Dg.zero (outBlocks es)
  code : g.code = [keys]
  fits : LegFits H id inst g (saidAt mem keys base j ds es)
  named : ChainIn H Q Dg.zero (childOf inst g.key)
  key : ChainIn H Q ledgerHead (ledgerBlocks program keys)
  ups : OwedIn H Q (es.filter fun x => !x.lands)
  salt : Q (settleSalt H ds es g.number) (owed H (es.filter fun x => !x.lands))
  tx : ChainIn H Q Dg.zero (H (settleSalt H ds es g.number) (owed H (es.filter fun x => !x.lands)) :: g.touched)
  leg : y = chain H (g.blocks H (ledgerVk H program) inst (saidAt mem keys base j ds es))
  asked : ChainIn H Q Dg.zero (g.blocks H (ledgerVk H program) inst (saidAt mem keys base j ds es))

/-- A claim that one proof shows: a program's, or a ledger's. -/
def ByOne (H : Comp) (Q : Asked) (CallOk : SRec → Prop) (mem : Heap) (inst keys y : Dg) : Prop :=
  ByProof H Q CallOk mem inst y ∨ ∃ g program ds es l base j, Below H Q CallOk mem inst keys y g program ds es l base j

/-- What the lanes of entries establish, from the digest and the lamports they carry. -/
def Entered (H : Comp) (Q : Asked) : RegionContract := fun mem _ _ cs ret => (cs.getD 4 0#64).toNat < lim →
  ∃ l : List Crossing, (∀ x ∈ l, x.kind = kValue) ∧ ChainIn H Q (dgAt cs 0) (inBlocks l) ∧ recAt mem (mem ret).1 = chainFrom H (dgAt cs 0) (inBlocks l) ∧
    ((mem ret).2.toNat : Int) = (cs.getD 4 0#64).toNat + total' l ∧ (mem ret).2.toNat < lim

/-- What the lanes of exits establish: what is owed is of those that go on up, and the others are for the one account, if they may land. -/
def Exited (H : Comp) (Q : Asked) : RegionContract := fun mem _ _ cs ret => (cs.getD 4 0#64).toNat < lim →
  ∃ l : List Crossing, (∀ x ∈ l, x.kind = kValue) ∧ ChainIn H Q (dgAt cs 0) (outBlocks l) ∧ recAt mem (mem ret).1 = chainFrom H (dgAt cs 0) (outBlocks l) ∧
    ((mem ret).2.toNat : Int) = (cs.getD 4 0#64).toNat + total' l ∧ (mem ret).2.toNat < lim ∧
    dgAt cs 5 = owed H (l.filter fun x => !x.lands) ∧ OwedIn H Q (l.filter fun x => !x.lands) ∧
    ∀ x ∈ l, x.lands = true → cs.getD 13 0#64 ≠ 0#64 ∧ x.to = dgAt cs 9

/-! ## The contracts -/

/-- The chain's lanes hash blocks; a lane of a claim walks the claims from there on; nothing is asked of another region. `D` is what is known of every call. -/
def closingContracts (H : Comp) (Q : Asked) (book : SemBook) (D : Heap → SRec → Prop) : BookContracts book := fun k =>
  if k = chainId then Chained H Q
  else if k = enteredId then Entered H Q
  else if k = exitedId then Exited H Q
  else if k < chainId then fun _ _ _ _ _ => True
  else fun mem _ _ cs ret => Walk H Q (ByOne H Q (D mem) mem (dgAt cs 12) (dgAt cs 16)) (PairedWith H Q (D mem) mem (dgAt cs 12)) (Stretch H Q (D mem) mem (dgAt cs 12) (dgAt cs 16)) (dgAt cs 4) (dgAt cs 0) (dgAt cs 8) (recAt mem ret)

theorem contracts_low {book : SemBook} {D : Heap → SRec → Prop} {k : Nat} (h : k < chainId) : closingContracts H Q book D k = fun _ _ _ _ _ => True := by
  unfold closingContracts
  have h' : k < 10 := h
  rw [ite_eq_right (by omega), ite_eq_right (show k ≠ enteredId from fun e => by have : k = 11 := e; omega), ite_eq_right (show k ≠ exitedId from fun e => by have : k = 12 := e; omega), ite_eq_left h]

theorem contracts_chain {book : SemBook} {D : Heap → SRec → Prop} : closingContracts H Q book D chainId = Chained H Q := by
  unfold closingContracts
  rw [ite_eq_left rfl]

theorem contracts_entered {book : SemBook} {D : Heap → SRec → Prop} : closingContracts H Q book D enteredId = Entered H Q := rfl

theorem contracts_exited {book : SemBook} {D : Heap → SRec → Prop} : closingContracts H Q book D exitedId = Exited H Q := rfl

theorem contracts_lane {book : SemBook} {D : Heap → SRec → Prop} {k : Nat} (h : exitedId < k) : closingContracts H Q book D k = fun mem _ _ cs ret =>
    Walk H Q (ByOne H Q (D mem) mem (dgAt cs 12) (dgAt cs 16)) (PairedWith H Q (D mem) mem (dgAt cs 12)) (Stretch H Q (D mem) mem (dgAt cs 12) (dgAt cs 16)) (dgAt cs 4) (dgAt cs 0) (dgAt cs 8) (recAt mem ret) := by
  have h' : 12 < k := h
  unfold closingContracts
  rw [ite_eq_right (show k ≠ chainId from fun e => by have : k = 10 := e; omega), ite_eq_right (show k ≠ enteredId from fun e => by have : k = 11 := e; omega),
    ite_eq_right (show k ≠ exitedId from fun e => by have : k = 12 := e; omega), ite_eq_right (show ¬ k < chainId from fun e => by have : k < 10 := e; omega)]

/-- What is known of a call in a run of `book`: it derives, and it meets its region's contract. -/
def Known (H : Comp) (Q : Asked) (book : SemBook) (sponge : SpongeRel) (mem : Heap) (c : SRec) : Prop :=
  BookSem book mem sponge c ∧ ContractCallOk (closingContracts H Q book fun m => BookSem book m sponge) mem c

theorem Known.chained {book : SemBook} {mem : Heap} (c : SRec) (h : Known H Q book sponge mem c) (hr : c.region = BitVec.ofNat 64 chainId) (hs : c.status = 0#64) :
    Chained H Q mem c.arg0 c.arg1 c.carry c.ret := by
  have h := h.2 hs
  rw [hr] at h
  exact h

theorem Known.entered {book : SemBook} {mem : Heap} (c : SRec) (h : Known H Q book sponge mem c) (hr : c.region = BitVec.ofNat 64 enteredId) (hs : c.status = 0#64) :
    Entered H Q mem c.arg0 c.arg1 c.carry c.ret := by
  have h := h.2 hs
  rw [hr] at h
  exact h

theorem Known.exited {book : SemBook} {mem : Heap} (c : SRec) (h : Known H Q book sponge mem c) (hr : c.region = BitVec.ofNat 64 exitedId) (hs : c.status = 0#64) :
    Exited H Q mem c.arg0 c.arg1 c.carry c.ret := by
  have h := h.2 hs
  rw [hr] at h
  exact h

/-- **By induction on a run's calls**: a contract that every region of a book meets, when each of its calls derives and meets its own, is met by every
record that derives. (`prove_sembook_all_records`, whose regions are not told that their calls derive.) -/
theorem records_meet (book : SemBook) (hIds : ∀ src ∈ book.srcs, src.regionId < 2 ^ 64) (C : BookContracts book) (mem : Heap)
    (hR : ∀ src ∈ book.srcs, ∀ (a0 a1 fuelIn : Word) (cs : List Word) (rs : List Reply), cs.length = src.ncarry →
      (evalSrc src a0 a1 fuelIn cs rs).status = 0#64 →
      (∀ qr ∈ (evalSrc src a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge (fun c => BookSem book mem sponge c ∧ ContractCallOk C mem c) qr) →
      C src.regionId mem a0 a1 cs (evalSrc src a0 a1 fuelIn cs rs).ret)
    (rec : SRec) (hsem : BookSem book mem sponge rec) : ContractCallOk C mem rec := by
  induction hsem with
  | mk r calls hruns hcalls ih =>
    intro hok
    obtain ⟨src, hsrc, hreg, hclen, rs, hret, _, hst, hfilt, hlogOk⟩ := hruns
    have hToNat : r.region.toNat = src.regionId := by
      rw [← hreg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hIds src hsrc)]
    rw [hToNat, ← hret]
    refine hR src hsrc r.arg0 r.arg1 r.fuelIn r.carry rs hclen (hst.trans hok) fun qr hqr => ⟨hlogOk qr hqr, fun c hcr => ?_⟩
    have m : c ∈ calls := by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hcr⟩
    exact ⟨hcalls c m, ih c m⟩

/-- A region meets its contract when its program does, by the rules of `SemBookWP`, over calls of which `K` is known. -/
theorem meets_of_bwp {α : SemTy} {K : SRec → Prop} {mem : Heap} {P : Word → Word → List Word → Word → Prop} (id : Nat) (name : String) (cost ncarry : Nat) (prog : SemM (W α))
    (h : ∀ (a0 a1 : Word) (cs : List Word), cs.length = ncarry → ∀ (V : Nat → Word) (es₁ : ESt), V 0 = a0 → V 1 = a1 → (∀ i < ncarry, V (2 + i) = cs.getD i 0#64) →
      SemBWP mem sponge K V ⟨2 + ncarry⟩ true (3 + ncarry) es₁ prog (fun r _ _ => P a0 a1 cs (V r.id)))
    (a0 a1 fuelIn : Word) (cs : List Word) (rs : List Reply) (hcs : cs.length = (SemM.regionC id name cost ncarry prog).ncarry)
    (hst : (evalSrc (SemM.regionC id name cost ncarry prog) a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc (SemM.regionC id name cost ncarry prog) a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge K qr) :
    P a0 a1 cs (evalSrc (SemM.regionC id name cost ncarry prog) a0 a1 fuelIn cs rs).ret := by
  obtain ⟨hsrc, _, _, _⟩ := semRegionC_no_slots id name cost ncarry prog
  have hnc : (SemM.regionC id name cost ncarry prog).ncarry = ncarry := by rw [hsrc]
  rw [hnc] at hcs
  exact (SemM.evalSrcC_wp id name cost ncarry prog a0 a1 fuelIn cs hcs rs (fun ret log => (∀ qr ∈ log, EnvLogOk mem sponge K qr) → P a0 a1 cs ret)
    (fun V es₁ h0 h1 hvc _ => ⟨fun hlen₁ hgLt hgBit hAgF hStF hLogF => (h a0 a1 cs hcs V es₁ h0 h1 hvc).hold hlen₁ hgLt hgBit hAgF hStF hLogF⟩) hst).2 hlog

/-! ## The lanes -/

section Lanes

variable {book : SemBook} {mem : Heap} {V : Nat → Word} {g : W .mask}

/-- What a lane of a claim establishes of the claims from it on, by the words it carries. -/
def Rest_ (H : Comp) (Q : Asked) (book : SemBook) (sponge : SpongeRel) (mem : Heap) (inst keys target acc left out : Dg) : Prop :=
  Walk H Q (ByOne H Q (BookSem book mem sponge) mem inst keys) (PairedWith H Q (BookSem book mem sponge) mem inst) (Stretch H Q (BookSem book mem sponge) mem inst keys) target acc left out

/-- The call of the next claim's lane walks the rest. -/
theorem nextM_bwp {n : Nat} {es : ESt} {p : W .u64} {acc target left inst keys : DW} (hp : p.id < n) (ha : acc.Lt n) (ht : target.Lt n) (hl : left.Lt n) (hi : inst.Lt n)
    (hg : keys.Lt n) :
    SemBWP mem sponge (Known H Q book sponge mem) V g true n es (nextM p acc target left inst keys) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      Rest_ H Q book sponge mem (inst.v V) (keys.v V) (target.v V) (acc.v V) (left.v V) (recAt mem (V o.id))) := by
  obtain ⟨_, _, _, _⟩ := ha
  obtain ⟨_, _, _, _⟩ := ht
  obtain ⟨_, _, _, _⟩ := hl
  obtain ⟨_, _, _, _⟩ := hi
  obtain ⟨_, _, _, _⟩ := hg
  unfold nextM
  bstep t h1
  bstep b h2
  bstep u h3
  bstep q h4
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).weaken ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro o _ _ _ ⟨_, _, h5, _⟩
  have h5 := (h5 rfl).2 rfl
  have gt : exitedId < (V t.1.id).toNat := by rw [h2] at h3; exact h3
  dsimp only at h5
  rw [contracts_lane gt] at h5
  exact ⟨by omega, by omega, h5⟩

/-- What a lane of a claim has to give, by its carried wires. -/
def Lane_ (H : Comp) (Q : Asked) (book : SemBook) (sponge : SpongeRel) (mem : Heap) (V : Nat → Word) (r : Word) : Prop :=
  Rest_ H Q book sponge mem ((dwAt 14).v V) ((dwAt 18).v V) ((dwAt 6).v V) ((dwAt 2).v V) ((dwAt 10).v V) (recAt mem r)

/-- **A claim that is left.** -/
theorem left_bwp (hs : IsComp H Q sponge) {es : ESt} :
    SemBWP mem sponge (Known H Q book sponge mem) V ⟨22⟩ true 23 es leftProg (fun o _ _ => Lane_ H Q book sponge mem V (V o.id)) := by
  unfold leftProg
  bstep p h1
  bfrag readD_bwp (by wlt) with y h2
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc h3
  bfrag hashD_bwp hs (by dlt) (by dlt) with left h4
  bstep q h5
  refine (nextM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_, _, w⟩
  rw [h3.1, h4.1] at w
  exact .leave h3.2 h4.2 w

/-- The list of names hashes to `names`, and the result is one of them. -/
theorem namedM_bwp {n : Nat} {es : ESt} {names z : DW} {j first count : W .u64} (hz : z.Lt n) (hd : names.Lt n) (hj : j.id < n) (hf : first.id < n) (hc : count.id < n)
    (z0 : z.v V = Dg.zero) :
    SemBWP mem sponge (Known H Q book sponge mem) V g true n es (namedM names z j first count) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      chain H (blocksAt mem (V first.id) (V count.id).toNat) = names.v V ∧ ChainIn H Q Dg.zero (blocksAt mem (V first.id) (V count.id).toNat) ∧
      (blocksAt mem (V first.id) (V count.id).toNat)[(V j.id).toNat]? = some (o.v V)) := by
  obtain ⟨_, _, _, _⟩ := hz
  obtain ⟨_, _, _, _⟩ := hd
  unfold namedM
  bstep u1 h1
  bstep k h2
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).step ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro r _ _ _ ⟨_, _, h3, _⟩
  have h3 := Known.chained _ (h3 rfl) h2 rfl
  bstep e h4
  bfrag readD_bwp (by wlt) with x h5
  refine SemBWP.step (sameD_bwp (by dlt) ⟨by omega, by omega, by omega, by omega⟩) ?_
  intro _ _ _ _ ⟨_, h6⟩
  have h6 := h6 rfl
  bstep t h7
  bstep c h8
  refine (readD_bwp (by wlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, h9⟩
  obtain ⟨⟨c1, c2, _⟩, _⟩ := items_of_chained h3 (cur := z.v V) z0 rfl (d := names.v V) (by rw [← h6, h5, h4.1]; rfl) rfl
  refine ⟨by omega, ho, c1, c2, ?_⟩
  have e : V c.id = V first.id + BitVec.ofNat 64 (2 * (V j.id).toNat) := by rw [h8, h7, twice]
  rw [h9 rfl]
  show _ = some (recAt mem (V c.id))
  rw [e]
  exact blocksAt_get mem _ _ _ h1

/-- **A part of the heap that a lane takes in was checked**, and has one of the names. -/
theorem takenM_bwp {n : Nat} {es : ESt} {p : W .u64} {names z : DW} (hp : p.id < n) (hd : names.Lt n) (hz : z.Lt n) (z0 : z.v V = Dg.zero) :
    SemBWP mem sponge (Known H Q book sponge mem) V g true n es (takenM p names z) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      ∃ (l : List Dg) (base : Word) (name : Dg), chain H l = names.v V ∧ ChainIn H Q Dg.zero l ∧ l[(mem (V p.id)).2.toNat]? = some name ∧ Checked (BookSem book mem sponge) mem base name ∧
        heapStream mem (V o.id) = outOf mem base) := by
  unfold takenM
  bstep b h1
  bstep q h2
  bstep f h3
  bfrag namedM_bwp (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) z0 with want hw
  refine SemBWP.step (childM_bwp (by wlt)) ?_
  intro o _ _ _ ⟨_, _, ev, lt, call, ho⟩
  bfrag fourM_bwp (by omega) _ _ with name j1
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e1⟩
  have e1 := e1 rfl
  obtain ⟨c1, c2, m⟩ := hw
  rw [h1.2] at m
  have hS : heapStream mem (V o.id) = outOf mem (V b.1.id) := by rw [ho]; rfl
  rw [hS] at j1
  refine .pure fun _ _ _ => ⟨by omega, by omega, _, V b.1.id, want.v V, c1, c2, m, ⟨ev, lt, ?_, j1.symm.trans e1⟩, hS⟩
  obtain ⟨f₁, f₂, c⟩ := call
  exact ⟨f₁, f₂, c.1⟩

structure LegW.Lt (l : LegW) (n : Nat) : Prop where
  y : l.y.Lt n
  tx : l.tx.Lt n
  key : l.key.Lt n
  asset : l.asset.id < n
  nonce : l.nonce.id < n
  slot : l.slot.id < n
  out : l.out.id < n

set_option maxHeartbeats 4000000 in
/-- **A leg that a proof shows.** -/
theorem legM_bwp (hs : IsComp H Q sponge) (kind : Word) {n : Nat} {es : ESt} {p : W .u64} {inst : DW} (hp : p.id < n) (hi : inst.Lt n) :
    SemBWP mem sponge (Known H Q book sponge mem) V g true n es (legM kind p inst) (fun l n' _ => n ≤ n' ∧ l.Lt n' ∧
      ShownLeg H Q (BookSem book mem sponge) mem kind (inst.v V) (l.y.v V) (l.tx.v V) (l.key.v V) (V l.asset.id) (V l.nonce.id) (V l.slot.id) (heapStream mem (V l.out.id))) := by
  unfold legM
  dsimp only
  bstep zero h0
  bstep one h1
  bfrag readD_bwp (by wlt) with tx i1
  rename_i htx
  bstep p₁ i2
  bfrag readD_bwp (by wlt) with key i3
  rename_i hkey
  bstep p₂ i4
  bfrag readD_bwp (by wlt) with com i5
  bstep p₃ i6
  bstep x i7
  bstep p₄ i8
  bstep w i9
  bstep p₅ i10
  bfrag readD_bwp (by wlt) with before i11
  bstep p₆ i12
  bstep u i13
  bstep p₇ i14
  bfrag readD_bwp (by wlt) with names i15
  bstep p₈ i16
  bfrag readD_bwp (by wlt) with terms i17
  bstep head i22
  bstep tail i23
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  refine SemBWP.step (chainM_bwp hs _ (by dlt) (List.forall_mem_append.2 ⟨by dall, fun y hy => by
    rw [List.eq_of_mem_replicate hy]; exact ⟨by wlt, by wlt, by wlt, by wlt⟩⟩)) ?_
  intro vk _ _ _ ⟨_, _, hvk⟩
  have hvk := hvk rfl
  bfrag chainM_bwp hs _ (by dlt) (by dall) with y hy
  rename_i hyl
  bstep p₉ i18
  refine SemBWP.step (takenM_bwp (by wlt) (by dlt) (by dlt) vz) ?_
  intro o _ _ _ ⟨_, _, l, base, name, c1, c2, m, chk, hS⟩
  refine SemBWP.step (fourM_bwp (by omega) nameWords preAt) ?_
  intro pre _ _ _ ⟨_, _, j2⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e2⟩
  have e2 := e2 rfl
  refine SemBWP.step (fourM_bwp (by omega) nameWords settledAt) ?_
  intro post _ _ _ ⟨_, _, j3⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e3⟩
  have e3 := e3 rfl
  refine SemBWP.step (fourM_bwp (by omega) nameWords instAt) ?_
  intro args _ _ _ ⟨_, _, j4⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e4⟩
  have e4 := e4 rfl
  bfrag wordM_bwp (by omega) _ with g0 j5
  bstep u5 e5
  bfrag wordM_bwp (by omega) _ with g1 j6
  bstep u6 e6
  have headv : DW.v V ⟨head, x.2, zero, zero⟩ = ⟨kind, V x.2.id, 0#64, 0#64⟩ := by simp only [DW.v, i22, h0]
  have tailv : DW.v V ⟨tail, zero, zero, zero⟩ = provenTail := by simp only [DW.v, i23, h0]; rfl
  rw [List.map_append, List.map_replicate, tailv, headv] at hvk
  simp only [List.map_cons, List.map_nil] at hvk
  rw [← c1] at hvk
  have ek : vk.v V = kindKey kind H (chain H l) (terms.v V) (V x.2.id) := hvk.1
  simp only [List.map_cons, List.map_nil, vz, dwv, h0, h1] at hy
  have ey : y.v V = chain H (legOf (tx.v V) (key.v V) (com.v V) (V x.1.id) (V x.2.id) (V w.1.id) (before.v V) (vk.v V) (inst.v V)
      (V u.1.id) (V u.2.id)) := hy.1
  have hq : ChainIn H Q Dg.zero (legOf (tx.v V) (key.v V) (com.v V) (V x.1.id) (V x.2.id) (V w.1.id) (before.v V) (vk.v V) (inst.v V)
      (V u.1.id) (V u.2.id)) := hy.2
  rw [ek] at ey hq
  exact .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt, by dlt, by wlt, by wlt, by wlt, by wlt⟩, com.v V, V x.1.id, V w.1.id, before.v V, l, terms.v V, base, name, ey, hq, hvk.2, c2, List.mem_of_getElem? m, chk, hS,
    ⟨j2.symm.trans e2, j3.symm.trans e3, j4.symm.trans e4, j5.symm.trans e5, j6.symm.trans e6⟩⟩

/-- **The lane of a leg that a proof shows.** -/
theorem proved_bwp (hs : IsComp H Q sponge) {es : ESt} :
    SemBWP mem sponge (Known H Q book sponge mem) V ⟨22⟩ true 23 es provedProg (fun o _ _ => Lane_ H Q book sponge mem V (V o.id)) := by
  unfold provedProg
  bstep p h1
  refine SemBWP.step (legM_bwp hs _ (by wlt) (by dlt)) ?_
  intro l _ _ _ ⟨_, ⟨_, _, _, _, _, _, _⟩, h2⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc h3
  bstep q h4
  refine (nextM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_, _, w⟩
  rw [h3.1] at w
  exact .show h3.2 (.inl (.inl ⟨_, _, _, _, _, _, h2⟩)) w

set_option maxHeartbeats 1000000 in
/-- **The lane of a leg that a proof shows which says where it is.** -/
theorem bound_bwp (hs : IsComp H Q sponge) {es : ESt} :
    SemBWP mem sponge (Known H Q book sponge mem) V ⟨22⟩ true 23 es boundProg (fun o _ _ => Lane_ H Q book sponge mem V (V o.id)) := by
  unfold boundProg
  bstep p h1
  refine SemBWP.step (legM_bwp hs _ (by wlt) (by dlt)) ?_
  intro l _ _ _ ⟨_, ⟨_, _, _, _, _, _, _⟩, h2⟩
  refine SemBWP.step (fourM_bwp (by omega) nameWords (outsAt + 3)) ?_
  intro tx _ _ _ ⟨_, _, j1⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e1⟩
  have e1 := e1 rfl
  bfrag wordM_bwp (by omega) _ with nonce j5
  bstep u5 e5
  bfrag wordM_bwp (by omega) _ with slot j4
  bstep u e4
  refine SemBWP.step (fourM_bwp (by omega) nameWords (outsAt + 9)) ?_
  intro key _ _ _ ⟨_, _, j2⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e2⟩
  have e2 := e2 rfl
  refine SemBWP.step (fourM_bwp (by omega) nameWords (outsAt + 13)) ?_
  intro inst _ _ _ ⟨_, _, j3⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e3⟩
  have e3 := e3 rfl
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc h3
  bstep q h4
  refine (nextM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_, _, w⟩
  rw [h3.1] at w
  exact .show h3.2 (.inl (.inr ⟨_, _, _, _, _, _, h2, ⟨j1.symm.trans e1, j5.symm.trans e5, j4.symm.trans e4, j2.symm.trans e2, j3.symm.trans e3⟩⟩)) w

set_option maxHeartbeats 2000000 in
/-- **The lane of orders and the market that filled them.** -/
theorem traded_bwp (hs : IsComp H Q sponge) {es : ESt} :
    SemBWP mem sponge (Known H Q book sponge mem) V ⟨22⟩ true 23 es tradedProg (fun o _ _ => Lane_ H Q book sponge mem V (V o.id)) := by
  unfold tradedProg
  bstep p h1
  bstep zero h0
  bstep which w1
  bstep orders w2
  bstep u0 w3
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  refine SemBWP.step (takenM_bwp (by wlt) (by dlt) (by dlt) vz) ?_
  intro o _ _ _ ⟨_, _, ns, base, name, c1, c2, m, chk, hS⟩
  have m : ns[ordersKey]? = some name := by
    have e : (mem (V p.id)).2 = BitVec.ofNat 64 ordersKey := w1.2.symm.trans (w3.trans w2)
    rw [e] at m; exact m
  refine SemBWP.step (fourM_bwp (by omega) nameWords preAt) ?_
  intro pre _ _ _ ⟨_, _, j1⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e1⟩
  have e1 := e1 rfl
  refine SemBWP.step (fourM_bwp (by omega) nameWords instAt) ?_
  intro args _ _ _ ⟨_, _, j2⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e2⟩
  have e2 := e2 rfl
  refine SemBWP.step (fourM_bwp (by omega) nameWords settledAt) ?_
  intro mid _ _ _ ⟨_, hmid, j3⟩
  bfrag wordM_bwp (by omega) _ with count j4
  refine SemBWP.step (fourM_bwp (by omega) nameWords (outsAt + 1)) ?_
  intro tx _ _ _ ⟨_, htx, j5⟩
  refine SemBWP.step (fourM_bwp (by omega) nameWords (outsAt + 5)) ?_
  intro market _ _ _ ⟨_, hmarket, j6⟩
  bfrag wordM_bwp (by omega) _ with asset j7
  refine SemBWP.step (fourM_bwp (by omega) nameWords (outsAt + 10)) ?_
  intro slips _ _ _ ⟨_, hslips, j8⟩
  bstep p₁ h2
  refine SemBWP.step (legM_bwp hs _ (by wlt) (by dlt)) ?_
  intro l _ _ _ ⟨_, ⟨_, _, _, _, _, _, _⟩, h3⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e3⟩
  have e3 := e3 rfl
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e4⟩
  have e4 := e4 rfl
  bstep u5 e5
  bfrag wordM_bwp (by omega) _ with count' j9
  bstep u6 e6
  refine SemBWP.step (fourM_bwp (by omega) nameWords (outsAt + 3)) ?_
  intro slips' _ _ _ ⟨_, _, j10⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e7⟩
  have e7 := e7 rfl
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc h4
  bstep q h5
  refine (nextM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro r _ _ _ ⟨_, _, walk⟩
  rw [hS] at j1 j2 j3 j4 j5 j6 j7 j8
  refine .stretch (.inl ⟨ns, name, base, mid.v V, l.y.v V, l.tx.v V, l.key.v V, V l.asset.id, V l.nonce.id, V l.slot.id, V count.id, slips.v V, heapStream mem (V l.out.id), c1, c2, m, chk,
    ⟨j1.symm.trans e1, j3.symm, j2.symm.trans e2, j4.symm, j5.symm.trans e3.symm, j6.symm.trans e4.symm, j7.symm.trans e5.symm, j8.symm⟩, h3, j9.symm.trans e6, j10.symm.trans e7, h4.2, h4.1⟩) walk

set_option maxHeartbeats 1000000 in
/-- **The lane of a transaction of rights**, retaining the explicit `Righted` stretch alongside the remaining `Walk`. -/
theorem rights_bwp_righted {es : ESt} :
    SemBWP mem sponge (Known H Q book sponge mem) V ⟨22⟩ true 23 es rightsProg (fun o _ _ =>
      ∃ acc', Righted H Q (BookSem book mem sponge) mem (DW.v V (dwAt 14)) (DW.v V (dwAt 18)) (DW.v V (dwAt 2)) acc' ∧
        Walk H Q (ByOne H Q (BookSem book mem sponge) mem (DW.v V (dwAt 14)) (DW.v V (dwAt 18))) (PairedWith H Q (BookSem book mem sponge) mem (DW.v V (dwAt 14)))
          (Stretch H Q (BookSem book mem sponge) mem (DW.v V (dwAt 14)) (DW.v V (dwAt 18)))
          (DW.v V (dwAt 6)) acc' (DW.v V (dwAt 10)) (recAt mem (V o.id))) := by
  unfold rightsProg
  bstep p h1
  bstep zero h0
  bstep which w1
  bstep rights w2
  bstep u0 w3
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  refine SemBWP.step (takenM_bwp (by wlt) (by dlt) (by dlt) vz) ?_
  intro o _ _ _ ⟨_, _, ns, base, name, c1, c2, m, chk, hS⟩
  have m : ns[rightsKey]? = some name := by
    have e : (mem (V p.id)).2 = BitVec.ofNat 64 rightsKey := w1.2.symm.trans (w3.trans w2)
    rw [e] at m; exact m
  refine SemBWP.step (fourM_bwp (by omega) nameWords preAt) ?_
  intro pre _ _ _ ⟨_, _, j1⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e1⟩
  have e1 := e1 rfl
  refine SemBWP.step (fourM_bwp (by omega) nameWords instAt) ?_
  intro args _ _ _ ⟨_, _, j2⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e2⟩
  have e2 := e2 rfl
  refine SemBWP.step (fourM_bwp (by omega) nameWords settledAt) ?_
  intro acc _ _ _ ⟨_, _, j3⟩
  bstep q h5
  refine (nextM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro r _ _ _ ⟨_, _, walk⟩
  rw [hS] at j1 j2 j3
  exact ⟨acc.v V, ⟨ns, name, base, c1, c2, m, chk, ⟨j1.symm.trans e1, j2.symm.trans e2, j3.symm⟩⟩, walk⟩

/-- **The lane of a transaction of rights.** -/
theorem rights_bwp {es : ESt} :
    SemBWP mem sponge (Known H Q book sponge mem) V ⟨22⟩ true 23 es rightsProg (fun o _ _ => Lane_ H Q book sponge mem V (V o.id)) :=
  rights_bwp_righted.weaken fun _ _ _ _ ⟨_, hr, walk⟩ => .stretch (.inr (.inl hr)) walk

set_option maxHeartbeats 2500000 in
/-- **The paired lane**: closes a `pairedKey` (`24#64`) leg while checking and leaving its companion leg in `left`. -/
theorem paired_bwp_paired (hs : IsComp H Q sponge) {es : ESt} :
    SemBWP mem sponge (Known H Q book sponge mem) V ⟨22⟩ true 23 es pairedProg (fun o _ _ =>
      ∃ y₀ y₁, Q (DW.v V (dwAt 2)) y₀ ∧ Q (H (DW.v V (dwAt 2)) y₀) y₁ ∧ Q (DW.v V (dwAt 10)) y₁ ∧
        PairedWith H Q (BookSem book mem sponge) mem (DW.v V (dwAt 14)) y₀ y₁ ∧
        Rest_ H Q book sponge mem (DW.v V (dwAt 14)) (DW.v V (dwAt 18)) (DW.v V (dwAt 6)) (H (H (DW.v V (dwAt 2)) y₀) y₁) (H (DW.v V (dwAt 10)) y₁) (recAt mem (V o.id))) := by
  unfold pairedProg
  bstep p h1
  bstep zero h0
  bstep one hone
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  refine SemBWP.step (legM_bwp hs _ (by wlt) (by dlt)) ?_
  intro l _ _ _ ⟨_, ⟨_, _, _, _, _, _, _⟩, h2⟩
  refine SemBWP.step (fourM_bwp (by omega) nameWords (outsAt + 3)) ?_
  intro tx _ _ _ ⟨_, _, j1⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e1⟩
  have e1 := e1 rfl
  bfrag wordM_bwp (by omega) _ with nonce j5
  bstep u5 e5
  bfrag wordM_bwp (by omega) _ with slot j4
  bstep u4 e4
  refine SemBWP.step (fourM_bwp (by omega) nameWords (outsAt + 9)) ?_
  intro key _ _ _ ⟨_, _, j2⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e2⟩
  have e2 := e2 rfl
  refine SemBWP.step (fourM_bwp (by omega) nameWords (outsAt + 13)) ?_
  intro inst _ _ _ ⟨_, _, j3⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e3⟩
  have e3 := e3 rfl
  refine SemBWP.step (fourM_bwp (by omega) nameWords (outsAt + 17)) ?_
  intro peer _ _ _ ⟨_, _, j6⟩
  bfrag wordM_bwp (by omega) _ with paid j7
  bstep p₁ k1
  bfrag readD_bwp (by wlt) with com₁ k2
  bstep p₂ k3
  bfrag readD_bwp (by wlt) with before₁ k4
  bstep p₃ k5
  bfrag readD_bwp (by wlt) with vk₁ k6
  bstep p₄ k7
  bstep meta₁ k8
  bfrag chainM_bwp hs _ (by dlt) (by dall) with y₁ hy₁
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc₁ hacc₁
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc₂ hacc₂
  bfrag hashD_bwp hs (by dlt) (by dlt) with left₁ hleft₁
  bstep q hq
  refine (nextM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_, _, w⟩
  rw [hacc₂.1, hacc₁.1, hleft₁.1] at w
  simp only [List.map_cons, List.map_nil, vz, dwv, h0, hone] at hy₁
  exact ⟨l.y.v V, y₁.v V, hacc₁.2, hacc₁.1 ▸ hacc₂.2, hleft₁.2,
    ⟨l.tx.v V, l.key.v V, peer.v V, com₁.v V, before₁.v V, vk₁.v V, V l.asset.id, V l.nonce.id, V l.slot.id, V paid.id, V meta₁.1.id, heapStream mem (V l.out.id),
      h2, ⟨j1.symm.trans e1, j5.symm.trans e5, j4.symm.trans e4, j2.symm.trans e2, j3.symm.trans e3⟩, ⟨j6.symm, j7.symm⟩, hy₁.1, hy₁.2⟩, w⟩

theorem paired_bwp (hs : IsComp H Q sponge) {es : ESt} :
    SemBWP mem sponge (Known H Q book sponge mem) V ⟨22⟩ true 23 es pairedProg (fun o _ _ => Lane_ H Q book sponge mem V (V o.id)) :=
  (paired_bwp_paired hs).weaken fun _ _ _ _ ⟨_, _, q₀, q₁, q₂, hp, walk⟩ => .pair q₀ q₁ q₂ hp walk

theorem firstRootM_bwp {n : Nat} {es : ESt} {CallOk : SRec → Prop} :
    SemBWP mem sponge CallOk V g true n es firstRootM (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ o.v V = firstRoot mem) := by
  unfold firstRootM
  bstep zero h0
  bstep bd h1
  bstep h h2
  bstep hd h3
  bstep o h4
  refine (fourM_bwp (by omega) nameWords preAt).weaken ?_
  intro r _ _ _ ⟨_, lt, e⟩
  have b : V bd.1.id = (mem 0#64).1 := by rw [h1.1]; show (mem (V zero.id)).1 = _; rw [h0]
  have c : V hd.2.id = (mem ((mem 0#64).1 + 4#64)).2 := by rw [h3.2]; show (mem (V h.id)).2 = _; rw [h2, b]
  exact ⟨by omega, lt, by rw [e, h4, b, c]; rfl⟩

set_option maxHeartbeats 2000000 in
/-- **The lane of an execution-evidence stretch**, retaining the explicit `Executed` stretch alongside the remaining `Walk`. -/
theorem executed_bwp_executed {es : ESt} :
    SemBWP mem sponge (Known H Q book sponge mem) V ⟨22⟩ true 23 es (sbpfEvidenceProg takenM nextM)
      (fun o _ _ =>
        ∃ post, Executed H Q (BookSem book mem sponge) mem (DW.v V (dwAt 14)) (DW.v V (dwAt 18)) (DW.v V (dwAt 2)) post ∧
          Walk H Q (ByOne H Q (BookSem book mem sponge) mem (DW.v V (dwAt 14)) (DW.v V (dwAt 18))) (PairedWith H Q (BookSem book mem sponge) mem (DW.v V (dwAt 14)))
            (Stretch H Q (BookSem book mem sponge) mem (DW.v V (dwAt 14)) (DW.v V (dwAt 18)))
            (DW.v V (dwAt 6)) post (DW.v V (dwAt 10)) (recAt mem (V o.id))) := by
  unfold sbpfEvidenceProg
  bstep p h1
  bstep zero h0
  bstep which w1
  bstep lo elo
  bstep hi ehi
  bstep u1 low
  bstep u2 high
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  refine SemBWP.step (takenM_bwp (by wlt) (by dlt) (by dlt) vz) ?_
  intro o _ _ _ ⟨_, _, ns, base, name, c1, c2, m, chk, hS⟩
  refine SemBWP.step (fourM_bwp (by omega) nameWords preAt) ?_
  intro pre _ _ _ ⟨_, _, j1⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e1⟩
  refine SemBWP.step (fourM_bwp (by omega) nameWords instAt) ?_
  intro args _ _ _ ⟨_, _, j2⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e2⟩
  refine SemBWP.step (fourM_bwp (by omega) nameWords settledAt) ?_
  intro post _ _ _ ⟨_, _, j3⟩
  bfrag wordM_bwp (by omega) _ with count j4
  bstep top etop
  bstep u3 pos
  bstep u4 bound
  refine SemBWP.step (fourM_bwp (by omega) nameWords (outsAt + 1)) ?_
  intro state _ _ _ ⟨_, _, j5⟩
  refine SemBWP.step firstRootM_bwp ?_
  intro first _ _ _ ⟨_, _, hf⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e5⟩
  bstep q h5
  refine (nextM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro r _ _ _ ⟨_, _, walk⟩
  rw [hS] at j1 j2 j3 j4 j5
  rw [elo, w1.2] at low
  rw [ehi, w1.2] at high
  rw [h0] at pos
  rw [etop] at bound
  exact ⟨post.v V, ⟨ns, name, base, _, V count.id, c1, c2, low, high, m, chk,
    j1.symm.trans (e1 rfl), j2.symm.trans (e2 rfl), j3.symm, j4.symm, pos, bound, j5.symm.trans ((e5 rfl).trans hf)⟩, walk⟩

theorem executed_bwp {es : ESt} :
    SemBWP mem sponge (Known H Q book sponge mem) V ⟨22⟩ true 23 es (sbpfEvidenceProg takenM nextM)
      (fun o _ _ => Lane_ H Q book sponge mem V (V o.id)) :=
  executed_bwp_executed.weaken fun _ _ _ _ ⟨_, he, walk⟩ => .stretch (.inr (.inr he)) walk

/-- A leg's amount, of two sums that are amounts. -/
theorem toInt_sub {a b : Word} (ha : a.toNat < lim) (hb : b.toNat < lim) : (a - b).toInt = (a.toNat : Int) - b.toNat := by
  have : lim = 2 ^ 62 := rfl
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]
  split <;> omega

theorem toNat_add_small {a b : Word} (ha : a.toNat < lim) (hb : b.toNat < lim) : (a + b).toNat = a.toNat + b.toNat := by
  have : lim = 2 ^ 62 := rfl
  rw [BitVec.toNat_add]; omega

theorem total_cons {x : Crossing} (h : x.kind = kValue) (l : List Crossing) : total' (x :: l) = x.n.toNat + total' l := by
  rw [← Crossing.lamports_of (x := x) (by rw [h]; decide)]; rfl

/-- **The lanes of entries.** -/
theorem entered_bwp (hs : IsComp H Q sponge) {a0 a1 : Word} {cs : List Word} {es : ESt} (hv : ∀ i < 5, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Known H Q book sponge mem) V ⟨7⟩ true 8 es enteredProg (fun o _ _ => Entered H Q mem a0 a1 cs (V o.id)) := by
  have hd : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
  have hc : V 6 = cs.getD 4 0#64 := hv 4 (by decide)
  clear hv
  unfold Entered
  rw [← hd, ← hc]
  unfold enteredProg
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro s _ _ _ ⟨_, _, _, _, h3⟩
  have h3 : V s.id = V 6 := by assumption
  bstep zero h4
  bstep one h5
  bstep self h6
  bstep more h7
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bfrag readD_bwp (by wlt) with to i1
  rename_i lto
  bstep p₁ i2
  bfrag readD_bwp (by wlt) with data i3
  rename_i ldata
  bstep p₂ i4
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro x _ _ _ ⟨_, ⟨_, _, _, _⟩, i5⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, i6⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, i7⟩
  refine SemBWP.step (chainM_bwp hs _ (by dlt) (by dall)) ?_
  intro e _ _ _ ⟨_, ⟨_, _, _, _⟩, i8⟩
  bstep s' i9
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, i10⟩
  bstep p' i11
  bstep n' i12
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega
  intro next _ _ _ ⟨_, _, i13, _⟩
  bstep last h8
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  bfrag allocD_bwp (by dlt) with q j1
  refine (bwp_consAllocW (by wlt) (by wlt)).weaken ?_
  intro c _ _ _ ⟨_, _, j2, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, h9⟩ small
  rw [h7, maskOf_getLsbD_zero] at h9
  rw [h9]
  by_cases z : V n.id = 0#64
  · have on : (V last.id).getLsbD 0 = true := by rw [h8, h7, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z]
    have t : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
    have c' := j2 t
    simp only [z, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    refine ⟨[], fun _ m => absurd m List.not_mem_nil, trivial, by rw [c']; exact j1 t, ?_, ?_⟩
    · rw [c']; show ((V s.id).toNat : Int) = _; rw [h3]; exact (Int.add_zero _).symm
    · rw [c']; show (V s.id).toNat < _; rw [h3]; exact small
  · have on : (V more.id).getLsbD 0 = true := by rw [h7, maskOf_getLsbD_zero]; simp [z]
    have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
    simp only [ne_eq, z, not_false_eq_true, decide_true, ite_true]
    have rest := (i13 t).entered _ h6 rfl
    have x6 := i6 t
    obtain ⟨x8, y8⟩ := i8 t
    have xs : (V s'.id).toNat = (V 6).toNat + (V x.b.id).toNat := by rw [i9, h3]; exact toNat_add_small small (i7 t)
    obtain ⟨l, kinds, qs, out, sum, few⟩ := rest (i10 t)
    let X : Crossing := ⟨to.v V, V x.b.id, kValue, data.v V⟩
    have bl : [to.v V, data.v V, x.v V] = X.blocks 1#64 := by
      rw [x6]; show [_, _, (⟨V one.id, V x.b.id, V zero.id, V zero.id⟩ : Dg)] = _; rw [h4, h5]; rfl
    simp only [List.map_cons, List.map_nil, bl] at x8 y8
    have cons : inBlocks (X :: l) = X.blocks 1#64 ++ inBlocks l := rfl
    change ChainIn H Q (e.v V) (inBlocks l) at qs
    change _ = chainFrom H (e.v V) (inBlocks l) at out
    change _ = ((V s'.id).toNat : Int) + total' l at sum
    rw [x8] at qs out
    refine ⟨X :: l, List.forall_mem_cons.2 ⟨rfl, kinds⟩, by rw [cons]; exact ChainIn.append.2 ⟨y8, qs⟩, by rw [cons, chainFrom_append]; exact out, ?_, few⟩
    rw [sum, xs, total_cons (x := X) rfl]; show _ = _ + (((V x.b.id).toNat : Int) + _); omega

set_option maxHeartbeats 1000000 in
/-- **The lanes of exits.** -/
theorem exited_bwp (hs : IsComp H Q sponge) {a0 a1 : Word} {cs : List Word} {es : ESt} (hv : ∀ i < 14, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge (Known H Q book sponge mem) V ⟨16⟩ true 17 es exitedProg (fun o _ _ => Exited H Q mem a0 a1 cs (V o.id)) := by
  have hd : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
  have hu : DW.v V (dwAt 7) = dgAt cs 5 := Dg.ext (hv 5 (by decide)) (hv 6 (by decide)) (hv 7 (by decide)) (hv 8 (by decide))
  have hh : DW.v V (dwAt 11) = dgAt cs 9 := Dg.ext (hv 9 (by decide)) (hv 10 (by decide)) (hv 11 (by decide)) (hv 12 (by decide))
  have hc : V 6 = cs.getD 4 0#64 := hv 4 (by decide)
  have hm : V 15 = cs.getD 13 0#64 := hv 13 (by decide)
  clear hv
  unfold Exited
  rw [← hd, ← hc, ← hu, ← hh, ← hm]
  unfold exitedProg
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro s _ _ _ ⟨_, _, _, _, h3⟩
  have h3 : V s.id = V 6 := by assumption
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro may _ _ _ ⟨_, _, _, _, h3'⟩
  have h3' : V may.id = V 15 := by assumption
  bstep zero h4
  bstep one h5
  bstep two h5'
  bstep eight h5''
  bstep landing_ h5'''
  bstep self h6
  bstep more h7
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bfrag readD_bwp (by wlt) with to i1
  rename_i lto
  bstep p₁ i2
  bfrag readD_bwp (by wlt) with data i3
  rename_i ldata
  bstep p₂ i4
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro x _ _ _ ⟨_, ⟨_, _, _, _⟩, i5⟩
  bstep p₃ i4'
  bfrag readD_bwp (by wlt) with rest i5'
  rename_i lrest
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, i6⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, i7⟩
  refine SemBWP.step (eqD_bwp (by dlt) (by dlt)) ?_
  intro lands _ _ _ ⟨_, _, k1⟩
  refine SemBWP.step (eqD_bwp (by dlt) (by dlt)) ?_
  intro there _ _ _ ⟨_, _, k2⟩
  bstep m k3
  bstep good k4
  bstep goes k5
  bstep ok k6
  refine (SemBWP.of_semWP (wp_requireW (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, k7⟩
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro w₁ _ _ _ ⟨_, _, k8⟩
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro w₂ _ _ _ ⟨_, _, k9⟩
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro w₃ _ _ _ ⟨_, _, k10⟩
  refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
  intro was _ _ _ ⟨_, _, k11⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, k12⟩
  refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
  intro nx _ _ _ ⟨_, ⟨_, _, _, _⟩, k13⟩
  refine SemBWP.step (chainM_bwp hs _ (by dlt) (by dall)) ?_
  intro e _ _ _ ⟨_, ⟨_, _, _, _⟩, i8⟩
  bstep s' i9
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, i10⟩
  bstep p' i11
  bstep n' i12
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro next _ _ _ ⟨_, _, i13, _⟩
  bstep last h8
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, j0⟩
  bfrag allocD_bwp (by dlt) with q j1
  refine (bwp_consAllocW (by wlt) (by wlt)).weaken ?_
  intro c _ _ _ ⟨_, _, j2, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, h9⟩ small
  rw [h7, maskOf_getLsbD_zero] at h9
  rw [h9]
  by_cases z : V n.id = 0#64
  · have on : (V last.id).getLsbD 0 = true := by rw [h8, h7, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z]
    have t : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
    have c' := j2 t
    simp only [z, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    refine ⟨[], fun _ m => absurd m List.not_mem_nil, trivial, by rw [c']; exact j1 t, ?_, ?_, (j0 t).trans (dw0 h4), trivial, fun _ m => absurd m List.not_mem_nil⟩
    · rw [c']; show ((V s.id).toNat : Int) = _; rw [h3]; exact (Int.add_zero _).symm
    · rw [c']; show (V s.id).toNat < _; rw [h3]; exact small
  · have on : (V more.id).getLsbD 0 = true := by rw [h7, maskOf_getLsbD_zero]; simp [z]
    have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
    simp only [ne_eq, z, not_false_eq_true, decide_true, ite_true]
    have more_ := (i13 t).exited _ h6 rfl
    have x6 := i6 t
    obtain ⟨x8, y8⟩ := i8 t
    obtain ⟨u1, v1⟩ := k8 t
    obtain ⟨u2, v2⟩ := k9 t
    obtain ⟨u3, v3⟩ := k10 t
    have x12 := k12 t
    have xs : (V s'.id).toNat = (V 6).toNat + (V x.b.id).toNat := by rw [i9, h3]; exact toNat_add_small small (i7 t)
    obtain ⟨l, kinds, qs, out, sum, few, ow, oin, home⟩ := more_ (i10 t)
    let X : Crossing := ⟨to.v V, V x.b.id, kValue, data.v V⟩
    have bl : [to.v V, data.v V, x.v V] = X.blocks 2#64 := by
      rw [x6]; show [_, _, (⟨V two.id, V x.b.id, V zero.id, V zero.id⟩ : Dg)] = _; rw [h4, h5']; rfl
    simp only [List.map_cons, List.map_nil, bl] at x8 y8
    have cons : outBlocks (X :: l) = X.blocks 2#64 ++ outBlocks l := rfl
    change ChainIn H Q (e.v V) (outBlocks l) at qs
    change _ = chainFrom H (e.v V) (outBlocks l) at out
    change _ = ((V s'.id).toNat : Int) + total' l at sum
    change nx.v V = _ at ow
    change ∀ x ∈ l, x.lands = true → V may.id ≠ 0#64 ∧ x.to = DW.v V (dwAt 11) at home
    rw [h3'] at home
    rw [x8] at qs out
    have land : DW.v V ⟨landing_, zero, zero, zero⟩ = Book.landing := by simp only [DW.v, h4, h5''']; rfl
    rw [land] at k1
    have lx : (V lands.id).getLsbD 0 = X.lands := k1
    have eightv : DW.v V ⟨eight, x.b, zero, zero⟩ = ⟨8#64, X.n, X.kind, 0#64⟩ := by simp only [DW.v, h4, h5'']; rfl
    rw [eightv] at u1 v1
    rw [lx] at k11 k13
    refine ⟨X :: l, List.forall_mem_cons.2 ⟨rfl, kinds⟩, by rw [cons]; exact ChainIn.append.2 ⟨y8, qs⟩, by rw [cons, chainFrom_append]; exact out, ?_, few, ?_⟩
    · rw [sum, xs, total_cons (x := X) rfl]; show _ = _ + (((V x.b.id).toNat : Int) + _); omega
    by_cases hl : X.lands = true
    · rw [hl] at k13
      have k13 : nx.v V = DW.v V (dwAt 7) := k13
      have none_ : (X :: l).filter (fun x => !x.lands) = l.filter fun x => !x.lands := by rw [List.filter_cons]; simp [hl]
      rw [none_]
      refine ⟨k13.symm.trans ow, oin, List.forall_mem_cons.2 ⟨fun _ => ?_, home⟩⟩
      have k7 := k7 t
      rw [k6, k5, BitVec.getLsbD_or, BitVec.getLsbD_not, lx, hl, k4, BitVec.getLsbD_and, k2, k3, maskOf_getLsbD_zero, h3'] at k7
      simp only [Nat.zero_lt_succ, decide_true, Bool.not_true, Bool.and_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at k7
      exact ⟨k7.2, k7.1⟩
    · have hl' : X.lands = false := by simpa using hl
      rw [hl'] at k11 k13
      have k11 : was.v V = w₃.v V := k11
      have k13 : nx.v V = rest.v V := k13
      have some_ : (X :: l).filter (fun x => !x.lands) = X :: l.filter fun x => !x.lands := by rw [List.filter_cons]; simp [hl']
      rw [some_]
      rw [u1] at u2 v2
      rw [u2] at u3 v3
      rw [← k13, ow] at u3 v1 v2 v3
      exact ⟨x12.symm.trans (k11.trans u3), ⟨v1, v2, v3, oin⟩, List.forall_mem_cons.2 ⟨fun h => absurd h hl, home⟩⟩

/-- **The proof of a span**: a part of the heap was checked that is one, and its statement is the result. -/
theorem spanM_bwp {n : Nat} {es : ESt} {p : W .u64} {keys z : DW} (hp : p.id < n) (hk : keys.Lt n) (hz : z.Lt n) (z0 : z.v V = Dg.zero) :
    SemBWP mem sponge (Known H Q book sponge mem) V g true n es (spanM p keys z) (fun o n' _ => n ≤ n' ∧
      (o.pre.Lt n' ∧ o.post.Lt n' ∧ o.inst.Lt n' ∧ o.acts.id < n' ∧ o.claims.Lt n' ∧ o.deposits.Lt n' ∧ o.exits.Lt n') ∧
      ∃ l base j, SpanChecked H Q (BookSem book mem sponge) mem (keys.v V) l base j ∧ StatedAt V (outOf mem base) (tailOf mem base j) o) := by
  unfold spanM
  bstep b h1
  bstep q h2
  bstep l h3
  bfrag namedM_bwp (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) z0 with want hw
  refine SemBWP.step (childM_bwp (by wlt)) ?_
  intro o _ _ _ ⟨_, _, ev, lt, call, ho⟩
  refine SemBWP.step (keyM_bwp (by omega) (by wlt) (by wlt) (by wlt) (by dlt)) ?_
  intro q' _ _ _ ⟨_, _, num, spn, nam, bat, own, hq⟩
  refine (statementM_bwp (by omega) (by omega)).weaken ?_
  intro st _ _ _ ⟨_, lts, sat⟩
  obtain ⟨c1, c2, _⟩ := hw
  have hS : heapStream mem (V o.id) = outOf mem (V b.1.id) := by rw [ho]; rfl
  have hT : heapStream mem (V q'.id) = tailOf mem (V b.1.id) (V b.2.id) := by rw [hq, ho]; rfl
  rw [hS] at nam own sat
  rw [hT] at sat
  refine ⟨by omega, lts, _, V b.1.id, V b.2.id, ⟨c1, c2, ev, lt, ?_, ?_, spn, bat, own⟩, sat⟩
  · obtain ⟨f₁, f₂, c⟩ := call
    exact ⟨f₁, f₂, c.1⟩
  · rw [nam, twice]
    exact blocksAt_get mem _ _ _ num

theorem two_of {mem : Heap} {p n : Word} (h : n = 2#64) : blocksAt mem p n.toNat = [recAt mem p, recAt mem (p + 2#64)] := by subst h; rfl

theorem place_two {p i j : Word} (h : i.toNat < (2#64 : Word).toNat) (e : j = p + (i + i)) : (i = 0#64 ∧ j = p) ∨ (i = 1#64 ∧ j = p + 2#64) := by
  have : i.toNat = 0 ∨ i.toNat = 1 := by have : (2#64 : Word).toNat = 2 := rfl; omega
  rcases this with h | h
  · obtain rfl : i = 0#64 := BitVec.eq_of_toNat_eq h
    exact .inl ⟨rfl, e.trans (BitVec.add_zero p)⟩
  · obtain rfl : i = 1#64 := BitVec.eq_of_toNat_eq h
    exact .inr ⟨rfl, e⟩

set_option maxHeartbeats 4000000 in
/-- **The lane of a ledger inside this one.** -/
theorem below_bwp (hs : IsComp H Q sponge) {es : ESt} :
    SemBWP mem sponge (Known H Q book sponge mem) V ⟨22⟩ true 23 es belowProg (fun o _ _ => Lane_ H Q book sponge mem V (V o.id)) := by
  unfold belowProg
  bstep p h1
  bstep zero h0
  bstep one h2
  bstep two h3
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  refine SemBWP.step (spanM_bwp (by wlt) (by dlt) (by dlt) vz) ?_
  intro st _ _ _ ⟨_, ⟨l1, l2, l3, l4, l5, l6, l7⟩, l, base, j, chk, sat⟩
  bstep p₁ a1
  bfrag readD_bwp (by wlt) with program a2
  rename_i lprogram
  bstep p₂ a3
  bfrag readD_bwp (by wlt) with key a4
  rename_i lkey
  bstep p₃ a5
  bstep u a6
  bstep p₄ a7
  bstep w a8
  bstep p₅ a9
  bstep t a10
  bstep p₆ a11
  bstep h a12
  bstep p₇ a13
  bstep ds a14
  bstep p₈ a15
  bstep xs a16
  bstep p₉ a17
  bfrag readD_bwp (by wlt) with up a18
  rename_i lup
  bstep c13 b1
  bfrag chainM_bwp hs _ (by dlt) (by dall) with name b2
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, b3⟩
  have b3 := b3 rfl
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, b4⟩
  have b4 := b4 rfl
  bstep u1 c1
  bstep i₂ c2
  bstep a c3
  bfrag readD_bwp (by wlt) with own c4
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, c5⟩
  have c5 := c5 rfl
  bstep u2 c6
  bstep h₂ c7
  bstep b c8
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro home _ _ _ ⟨_, lhome, c9⟩
  have c9 := c9 rfl
  refine SemBWP.step (eqD_bwp (by dlt) (by dlt)) ?_
  intro same _ _ _ ⟨_, _, c10⟩
  bstep other c11
  bstep pair c12
  bstep may₀ c13'
  bstep may c14
  bstep k₁ d1
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).step ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  intro r₁ _ _ _ ⟨_, _, d2, _⟩
  have d2 := (d2 rfl).entered _ d1 rfl
  bstep e₁ d3
  bfrag readD_bwp (by wlt) with d₁ d4
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, d5⟩
  have d5 := d5 rfl
  bstep k₂ f1
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).step ?_
  · obtain ⟨_, _, _, _⟩ := lup
    obtain ⟨_, _, _, _⟩ := lhome
    intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro r₂ _ _ _ ⟨_, _, f2, _⟩
  have f2 := (f2 rfl).exited _ f1 rfl
  bstep e₂ f3
  bfrag readD_bwp (by wlt) with d₂ f4
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, f5⟩
  have f5 := f5 rfl
  bstep gain f6
  bstep c16 g1
  bfrag chainM_bwp hs _ (by dlt) (by dall) with salt g2
  bfrag hashD_bwp hs (by dlt) (by dlt) with head g3
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro start _ _ _ ⟨_, lstart, g4⟩
  have g4 := g4 rfl
  bstep k₃ g5
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).step ?_
  · obtain ⟨_, _, _, _⟩ := lstart
    intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro r₃ _ _ _ ⟨_, _, g6, _⟩
  have g6 := (g6 rfl).chained _ g5 rfl
  bstep e₃ g7
  bfrag readD_bwp (by wlt) with tx g8
  bstep c20 g9
  bstep c19 g10
  refine SemBWP.step (chainM_bwp hs _ (by dlt) (List.forall_mem_append.2 ⟨by dall, fun y hy => by
    rw [List.eq_of_mem_replicate hy]; exact ⟨by wlt, by wlt, by wlt, by wlt⟩⟩)) ?_
  intro vk _ _ _ ⟨_, _, g11⟩
  have g11 := g11 rfl
  bfrag chainM_bwp hs _ (by dlt) (by dall) with y g12
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc g13
  bstep q g14
  refine (nextM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_, _, walk⟩
  rw [g13.1] at walk
  refine .show g13.2 (.inr ?_) walk
  -- What was taken in and paid.
  have zw : ∀ c : List (W .u64), dgAt (([zero, zero, zero, zero] ++ c).map fun x => V x.id) 0 = Dg.zero := fun c => vz
  have small : (0#64 : Word).toNat < lim := by decide
  obtain ⟨din, kd, qd, od, sd, fd⟩ := d2 (by show (V zero.id).toNat < lim; rw [h0]; exact small)
  obtain ⟨xout, kx, qx, ox, sx, fx, ow, oin, lands⟩ := f2 (by show (V zero.id).toNat < lim; rw [h0]; exact small)
  change ChainIn H Q (DW.v V ⟨zero, zero, zero, zero⟩) _ at qd qx
  change _ = chainFrom H (DW.v V ⟨zero, zero, zero, zero⟩) _ at od ox
  change _ = ((V zero.id).toNat : Int) + _ at sd sx
  change up.v V = _ at ow
  change ∀ x ∈ xout, x.lands = true → V may.id ≠ 0#64 ∧ x.to = home.v V at lands
  rw [vz] at qd qx od ox
  have zi : ((V zero.id).toNat : Int) = 0 := by rw [h0]; rfl
  rw [zi, Int.zero_add] at sd sx
  have dep : st.deposits.v V = chain H (inBlocks din) := by rw [← d5, d4, d3.1]; exact od
  have exi : st.exits.v V = chain H (outBlocks xout) := by rw [← f5, f4, f3.1]; exact ox
  -- The transaction.
  simp only [List.map_cons, List.map_nil, vz, dwv, h0, h2, b1, g1] at b2 g2 g12
  have c13v : DW.v V ⟨c13, zero, zero, zero⟩ = ⟨13#64, 0#64, 0#64, 0#64⟩ := by simp only [DW.v, b1, h0]
  have esalt : salt.v V = settleSalt H din xout (V u.1.id) := by rw [g2.1, dep, exi]; rfl
  rw [esalt, ow] at g3
  rw [g3.1, vz] at g4
  let touched : List Dg := blocksAt mem (V t.1.id) (V t.2.id).toNat
  obtain ⟨t1, _, t3, _⟩ := g6
  change _ = chainFrom H (start.v V) touched at t1
  change ChainIn H Q (start.v V) touched at t3
  have etx : tx.v V = chainFrom H (start.v V) touched := by rw [g8, g7.1]; exact t1
  let g' : ChildLeg := ⟨key.v V, [DW.v V (dwAt 18)], V u.1.id, touched, V u.2.id, V w.1.id, V gain.id⟩
  let S := saidAt mem (DW.v V (dwAt 18)) base j din xout
  have etx' : tx.v V = g'.tx H S := by rw [etx, g4.1]; rfl
  -- The account's key.
  have headv : DW.v V ⟨c20, zero, zero, zero⟩ = ledgerHead := by simp only [DW.v, g9, h0]; rfl
  have tailv : DW.v V ⟨c19, zero, zero, zero⟩ = provenTail := by simp only [DW.v, g10, h0]; rfl
  rw [List.map_append, List.map_replicate, tailv, headv] at g11
  simp only [List.map_cons, List.map_nil] at g11
  have evk : vk.v V = ledgerVk H (program.v V) g'.code := g11.1
  rw [etx', evk, sat.post, sat.pre] at g12
  have own' : recAt mem (V a.id) = key.v V := c4.symm.trans c5
  have ha : V a.id = V t.1.id + (V w.2.id + V w.2.id) := by rw [c3, c2]
  have hb : V b.id = V t.1.id + (V h.1.id + V h.1.id) := by rw [c8, c7]
  have mine : key.v V ∈ touched := by
    refine List.mem_of_getElem? (i := (V w.2.id).toNat) ?_
    show (blocksAt mem _ _)[_]? = _
    rw [blocksAt_get mem _ _ _ c1, ← twice, ← ha, own']
  have gn : (V gain.id).toInt = total' din - total' xout := by
    have e1 : V e₁.2.id = (mem (V r₁.id)).2 := d3.2
    have e2 : V e₂.2.id = (mem (V r₂.id)).2 := f3.2
    rw [f6, e1, e2, toInt_sub fd fx, sd, sx]
  refine ⟨g', program.v V, din, xout, l, base, j, chk, ?_, ⟨?_, qd⟩, ⟨?_, qx⟩, rfl, ⟨List.mem_singleton.2 rfl, ?_, ?_, gn, mine, ?_⟩, ?_, g11.2, oin, g3.2, ⟨g4.2, ?_⟩, g12.1, g12.2⟩
  · exact sat.claims.symm.trans (b4.trans vz)
  · exact sat.deposits.symm.trans dep
  · exact sat.exits.symm.trans exi
  · exact sat.inst.symm.trans (b3.trans b2.1)
  · intro x m
    rcases List.mem_append.1 m with m | m
    · exact kd x m
    · exact kx x m
  · by_cases none_ : xout.filter Crossing.lands = []
    · exact .inl none_
    · refine .inr ⟨home.v V, ?_⟩
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ none_
      obtain ⟨hx, lx⟩ := List.mem_filter.1 hx
      obtain ⟨ok, _⟩ := lands x hx lx
      have on : (V may₀.id).getLsbD 0 = true := by
        cases e : (V may₀.id).getLsbD 0 with
        | true => rfl
        | false => rw [c14, e] at ok; exact absurd h0 ok
      rw [c13', BitVec.getLsbD_and, c12, maskOf_getLsbD_zero, c11, BitVec.getLsbD_not, c10, h3] at on
      simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at on
      obtain ⟨n2, ne⟩ := on
      have tw : touched = [recAt mem (V t.1.id), recAt mem (V t.1.id + 2#64)] := two_of n2
      rw [n2] at c1 c6
      refine ⟨ne, ?_, fun x m => (lands x (List.mem_filter.1 m).1 (List.mem_filter.1 m).2).2⟩
      show touched = _ ∨ touched = _
      rw [tw]
      rcases place_two c1 ha with ⟨_, pa⟩ | ⟨_, pa⟩ <;> rcases place_two c6 hb with ⟨_, pb⟩ | ⟨_, pb⟩ <;> rw [pa] at own' <;> rw [pb] at c9
      · exact absurd (c9.trans own') ne
      · rw [own', ← c9]; exact .inl rfl
      · rw [own', ← c9]; exact .inr rfl
      · exact absurd (c9.trans own') ne
  · exact b2.2
  · rw [g4.1] at t3; exact t3

/-- **The last lane**: the chain is where it has to end. -/
theorem done_bwp {es : ESt} : SemBWP mem sponge (Known H Q book sponge mem) V ⟨22⟩ true 23 es doneProg (fun o _ _ => Lane_ H Q book sponge mem V (V o.id)) := by
  unfold doneProg
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e⟩
  have e := e rfl
  bfrag allocD_bwp (by dlt) with l h
  refine .pure fun _ _ _ => ?_
  show Walk H Q _ _ _ _ _ _ (recAt mem (V l.id))
  rw [h, e]
  exact .done _

end Lanes

/-! ## The entry -/

/-- What a run of the entry establishes, from the root `pre`, for the instance `inst` and the keys that hash to `keys`, when it returns `ret`: `keys` is the hash of the names the heap has;
the child was checked as a fold checks its first; it starts at `pre`; each of its claims is shown, or left; and the result has the child's root and outputs, with the digest `left` of the claims left. -/
structure ClosingRun (H : Comp) (Q : Asked) (CallOk : SRec → Prop) (mem : Heap) (pre inst keys : Dg) (ret : Word) (left : Dg) : Prop where
  named : chain H (blocksAt mem (keysFirst mem 1) (keysCount mem 1).toNat) = keys ∧
    ChainIn H Q Dg.zero (blocksAt mem (keysFirst mem 1) (keysCount mem 1).toNat)
  kid : KidChecked CallOk mem inst keys (keysFirst mem 1) (keysCount mem 1) 0
  starts : (kidAt mem 0).pre = pre
  walked : Walk H Q (ByOne H Q CallOk mem inst keys) (PairedWith H Q CallOk mem inst) (Stretch H Q CallOk mem inst keys) (kidAt mem 0).claims Dg.zero Dg.zero left
  post : recAt mem (mem ret).1 = (kidAt mem 0).post
  outs : (List.range 13).map (spineWord mem (mem ret).2) = (⟨left, (kidAt mem 0).deposits, (kidAt mem 0).exits, (kidAt mem 0).acts⟩ : Ac).words

set_option maxHeartbeats 2000000 in
/-- **What a run of the entry establishes.** Carried are the root before (words 2 to 5), the instance (6 to 9) and, unless it is fixed, the hash of the keys (10 to 13). -/
theorem closingProg_bwp {book : SemBook} {mem : Heap} {V : Nat → Word} {es : ESt} (fixed : Option Dg) :
    SemBWP mem sponge (Known H Q book sponge mem) V ⟨2 + Fold.carried fixed⟩ true (3 + Fold.carried fixed) es (closingProgOf fixed) (fun r _ _ =>
      ∃ left, ClosingRun H Q (BookSem book mem sponge) mem ((dwAt 2).v V) ((dwAt 6).v V) (fixed.getD ((dwAt 10).v V)) (V r.id) left) := by
  have hc : 8 ≤ Fold.carried fixed := by unfold Fold.carried; split <;> decide
  have hch : ∀ c, Known H Q book sponge mem c → c.region = BitVec.ofNat 64 chainId → c.status = 0#64 → Chained H Q mem c.arg0 c.arg1 c.carry c.ret :=
    fun c h => h.chained c
  unfold closingProgOf
  dsimp only [W.fromConsPtr, W.fromHashPtr, W.toConsPtr]
  refine SemBWP.step (keysM_bwp fixed (by omega)) ?_
  intro keys _ _ _ ⟨_, lk, hkeys⟩
  rw [← hkeys]
  bstep zero h0
  bstep bound hb
  have zv : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  refine SemBWP.step (itemsM_bwp (by dlt) (by dlt) (by dlt) chainId _) ?_
  intro kz _ _ _ ⟨_, _, f1, r1, g1, cs1, call1, z1, c1, d1, o1⟩
  obtain ⟨⟨kk1, kk2, _⟩, _⟩ := items_of_chained (hch _ call1 rfl rfl) (z1.trans zv) c1 d1 o1
  bstep kc hkc
  bstep kl hkl
  bstep bd hbd
  refine SemBWP.step (childM_bwp (by omega)) ?_
  intro p _ _ _ ⟨_, _, ev, lt, call, hp⟩
  refine SemBWP.step (keyM_bwp (by omega) (by omega) (by omega) (by omega) (by dlt)) ?_
  intro q _ _ _ ⟨_, _, num, spn, nam, bat, own, hq⟩
  refine SemBWP.step (statementM_bwp (by omega) (by omega)) ?_
  intro st _ _ _ ⟨_, ⟨l1, l2, l3, l4, l5, l6, l7⟩, sat⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e1⟩
  have e1 := e1 rfl
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e2⟩
  have e2 := e2 rfl
  bstep u3 e3
  bstep cc hcc
  bstep cl hcl
  bfrag nextM_bwp (by omega) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) with r walk
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro left _ _ _ ⟨_, ⟨_, _, _, _⟩, hleft⟩
  have hleft : left.v V = recAt mem (V r.id) := hleft rfl
  have hfirst : V kl.1.id = keysFirst mem 1 := by rw [hkl.1]; show (mem (V kc.id)).1 = _; rw [hkc]; rfl
  have hcount : V kl.2.id = keysCount mem 1 := by rw [hkl.2]; show (mem (V kc.id)).2 = _; rw [hkc]; rfl
  have hbase : V bd.1.id = kidBase mem 0 := by rw [hbd.1]; show (mem (V zero.id)).1 = _; rw [h0]; rfl
  have hkey : V bd.2.id = kidKey mem 0 := by rw [hbd.2]; show (mem (V zero.id)).2 = _; rw [h0]; rfl
  have hP : V p.id = kidBase mem 0 + kidOut mem 0 := by rw [hp, hbase]; rfl
  have hS : heapStream mem (V p.id) = kidStream mem 0 := by rw [hP]; rfl
  have hT : heapStream mem (V q.id) = kidTail mem 0 := by rw [hq, hP, hkey]; rfl
  rw [hS, hT] at sat
  rw [hbase] at ev lt call
  rw [hkey, hcount] at num
  rw [hkey] at spn
  rw [hS, hkey, hfirst] at nam
  rw [hkey] at bat
  rw [hS, hkey] at own
  rw [hb, sat.acts] at e3
  have e3 : (kidTail mem 0 (nameWords + outsAt)).toNat < actsBound := e3
  obtain ⟨_, _, _, _⟩ := l6
  obtain ⟨_, _, _, _⟩ := l7
  bfrag allocD_bwp (by dlt) with post h4
  bstep s12 e12
  bstep s11 e11
  bstep s10 e10
  bstep s9 e9
  bstep s8 e8
  bstep s7 e7
  bstep s6 e6
  bstep s5 e5
  bstep s4 e4
  bstep s3 e3'
  bstep s2 e2'
  bstep s1 e1'
  bstep s0 e0
  bstep ret er
  refine .pure fun _ _ _ => ⟨left.v V, ⟨kk1, kk2⟩, ⟨ev, lt, ?_, num, spn, nam, bat, own, sat.inst.symm.trans e2, e3⟩, sat.pre.symm.trans e1, ?_, ?_, ?_⟩
  · obtain ⟨f₁, f₂, c⟩ := call
    exact ⟨f₁, f₂, c.1⟩
  · rw [zv, sat.claims] at walk
    rw [hleft]; exact walk
  · rw [er]; exact h4.trans sat.post
  · have d : (kidAt mem 0).deposits = st.deposits.v V := sat.deposits.symm
    have x : (kidAt mem 0).exits = st.exits.v V := sat.exits.symm
    have n : (kidAt mem 0).acts = V st.acts.id := sat.acts.symm
    rw [er, d, x, n]
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, e0, e1', e2', e3', e4, e5, e6, e7, e8,
      e9, e10, e11, e12, h0]
    rfl

/-! ## The book -/

theorem regionC_id {α : SemTy} (id : Nat) (name : String) (cost ncarry : Nat) (prog : SemM (W α)) : (SemM.regionC id name cost ncarry prog).regionId = id := by
  obtain ⟨e, _, _, _⟩ := semRegionC_no_slots id name cost ncarry prog
  rw [e]

theorem entrySrc_id {fixed : Option Dg} : (entrySrcOf fixed).regionId = entryId := regionC_id ..
theorem chainSrc_id : chainSrc.regionId = chainId := regionC_id ..

theorem closingBook_ids {fixed : Option Dg} : (closingBookOf fixed).srcs.map (·.regionId) = List.range 22 := by
  show (machineBook.srcs ++ _).map (·.regionId) = _
  rw [List.map_append, ids]
  simp only [List.map_cons, List.map_nil, entrySrc_id, chainSrc_id, show enteredSrc.regionId = enteredId from regionC_id ..,
    show exitedSrc.regionId = exitedId from regionC_id .., show belowSrc.regionId = belowId from regionC_id .., show leftSrc.regionId = leftId from regionC_id .., show provedSrc.regionId = provedId from regionC_id ..,
    show doneSrc.regionId = doneId from regionC_id .., show tradedSrc.regionId = tradedId from regionC_id .., show boundSrc.regionId = boundId from regionC_id ..,
    show rightsSrc.regionId = rightsId from regionC_id .., show executedSrc.regionId = rSbpfEvidence from regionC_id ..,
    show pairedSrc.regionId = pairedId from regionC_id ..]
  rfl

/-- The verifier in this book is the one verifier. -/
theorem closingBook_is {fixed : Option Dg} : IsMachine (closingBookOf fixed) := by
  have key := has_of (closingBookOf fixed) 22 (by decide) closingBook_ids
  exact ⟨key 0 _ rfl, key 1 _ rfl, key 2 _ rfl, key 3 _ rfl, key 4 _ rfl, key 5 _ rfl, key 6 _ rfl, key 7 _ rfl, key 8 _ rfl⟩

theorem closingBook_small {fixed : Option Dg} : ∀ src ∈ (closingBookOf fixed).srcs, src.regionId < 2 ^ 64 := fun s hm => by
  have := List.mem_map_of_mem (f := (·.regionId)) hm
  rw [closingBook_ids, List.mem_range] at this
  exact Nat.lt_trans this (by decide)

/-- A region of the book is one of the verifier's nine or of the thirteen here. -/
theorem closingBook_cases {fixed : Option Dg} {src : SemSrc} (h : src ∈ (closingBookOf fixed).srcs) :
    src.regionId < entryId ∨ src = (entrySrcOf fixed) ∨ src = chainSrc ∨ src = enteredSrc ∨ src = exitedSrc ∨ src = leftSrc ∨ src = provedSrc ∨ src = doneSrc ∨
      src = tradedSrc ∨ src = belowSrc ∨ src = boundSrc ∨ src = rightsSrc ∨ src = executedSrc ∨ src = pairedSrc := by
  rcases List.mem_append.1 (show src ∈ machineBook.srcs ++ _ from h) with m | m
  · have := List.mem_map_of_mem (f := (·.regionId)) m
    rw [ids] at this
    refine .inl ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    unfold entryId; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    exact .inr m

/-- A lane of a claim meets its contract when its program does over its carried wires. -/
theorem lane_meets {fixed : Option Dg} {mem : Heap} {id : Nat} (hid : exitedId < id) (name : String) (prog : SemM (W .u64))
    (h : ∀ (V : Nat → Word) (es : ESt), SemBWP mem sponge (Known H Q (closingBookOf fixed) sponge mem) V ⟨22⟩ true 23 es prog (fun o _ _ => Lane_ H Q (closingBookOf fixed) sponge mem V (V o.id)))
    (a0 a1 fuelIn : Word) (cs : List Word) (rs : List Reply) (hcs : cs.length = (SemM.regionC id name 1 20 prog).ncarry)
    (hst : (evalSrc (SemM.regionC id name 1 20 prog) a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc (SemM.regionC id name 1 20 prog) a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge (Known H Q (closingBookOf fixed) sponge mem) qr) :
    closingContracts H Q (closingBookOf fixed) (fun m => BookSem (closingBookOf fixed) m sponge) (SemM.regionC id name 1 20 prog).regionId mem a0 a1 cs
      (evalSrc (SemM.regionC id name 1 20 prog) a0 a1 fuelIn cs rs).ret := by
  have own : closingContracts H Q (closingBookOf fixed) (fun m => BookSem (closingBookOf fixed) m sponge) id = fun mem _ _ cs ret =>
      Rest_ H Q (closingBookOf fixed) sponge mem (dgAt cs 12) (dgAt cs 16) (dgAt cs 4) (dgAt cs 0) (dgAt cs 8) (recAt mem ret) := by
    rw [contracts_lane hid]
    rfl
  rw [regionC_id, own]
  refine meets_of_bwp (P := fun _ _ cs ret => Rest_ H Q (closingBookOf fixed) sponge mem (dgAt cs 12) (dgAt cs 16) (dgAt cs 4) (dgAt cs 0) (dgAt cs 8) (recAt mem ret)) id name 1 20 prog
    (fun a0 a1 cs _ V es₁ _ _ hv => ?_) a0 a1 fuelIn cs rs hcs hst hlog
  have at_ : ∀ j (_ : j + 3 < 20), DW.v V (dwAt (2 + j)) = dgAt cs j := fun j hj => Dg.ext (hv j (by omega)) (hv (j + 1) (by omega)) (hv (j + 2) (by omega)) (hv (j + 3) (by omega))
  rw [← at_ 0 (by decide), ← at_ 4 (by decide), ← at_ 8 (by decide), ← at_ 12 (by decide), ← at_ 16 (by decide)]
  exact h V es₁

/-- **Every record that derives in the book meets its region's contract.** -/
theorem closingBook_known (hs : IsComp H Q sponge) {fixed : Option Dg} (mem : Heap) (r : SRec) (hder : BookSem (closingBookOf fixed) mem sponge r) :
    Known H Q (closingBookOf fixed) sponge mem r := by
  refine ⟨hder, records_meet _ (closingBook_small) _ mem (fun src hsrc a0 a1 fuelIn cs rs hcs hst hlog => ?_) r hder⟩
  rcases closingBook_cases hsrc with low | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [contracts_low (Nat.lt_of_lt_of_le low (by decide))]; trivial
  · rw [entrySrc_id, contracts_low (by decide)]; trivial
  · have c := chain_region (chain := chainId) hs (closingBookOf fixed) (by decide) mem a0 a1 fuelIn cs rs hcs hst fun qr m => ⟨(hlog qr m).1, fun c e st => by
      have h := ((hlog qr m).2 c e).2 st
      unfold foldContracts
      split
      · rename_i q
        rw [q, contracts_chain] at h; exact h
      · trivial⟩
    have own : foldContracts H Q (closingBookOf fixed) chainId chainId = Chained H Q := by unfold foldContracts; rw [ite_eq_left rfl]
    rw [regionC_id, own] at c
    rw [chainSrc_id, contracts_chain]
    exact c
  · have e : enteredSrc.regionId = enteredId := regionC_id ..
    rw [e, contracts_entered]
    exact meets_of_bwp (P := Entered H Q mem) enteredId _ 1 5 enteredProg (fun _ _ _ _ _ _ _ _ hv => entered_bwp hs hv) a0 a1 fuelIn cs rs hcs hst hlog
  · have e : exitedSrc.regionId = exitedId := regionC_id ..
    rw [e, contracts_exited]
    exact meets_of_bwp (P := Exited H Q mem) exitedId _ 1 14 exitedProg (fun _ _ _ _ _ _ _ _ hv => exited_bwp hs hv) a0 a1 fuelIn cs rs hcs hst hlog
  · exact lane_meets (id := leftId) (by decide) "ssq_claim_left" leftProg (fun _ _ => left_bwp hs) a0 a1 fuelIn cs rs hcs hst hlog
  · exact lane_meets (id := provedId) (by decide) "ssq_claim_proved" provedProg (fun _ _ => proved_bwp hs) a0 a1 fuelIn cs rs hcs hst hlog
  · exact lane_meets (id := doneId) (by decide) "ssq_claims_done" doneProg (fun _ _ => done_bwp) a0 a1 fuelIn cs rs hcs hst hlog
  · exact lane_meets (id := tradedId) (by decide) "ssq_claims_traded" tradedProg (fun _ _ => traded_bwp hs) a0 a1 fuelIn cs rs hcs hst hlog
  · exact lane_meets (id := belowId) (by decide) "ssq_claim_below" belowProg (fun _ _ => below_bwp hs) a0 a1 fuelIn cs rs hcs hst hlog
  · exact lane_meets (id := boundId) (by decide) "ssq_claim_bound" boundProg (fun _ _ => bound_bwp hs) a0 a1 fuelIn cs rs hcs hst hlog
  · exact lane_meets (id := rightsId) (by decide) "ssq_claims_rights" rightsProg (fun _ _ => rights_bwp) a0 a1 fuelIn cs rs hcs hst hlog
  · exact lane_meets (id := rSbpfEvidence) (by decide) "ssq_claims_executed" (sbpfEvidenceProg takenM nextM) (fun _ _ => executed_bwp) a0 a1 fuelIn cs rs hcs hst hlog
  · exact lane_meets (id := pairedId) (by decide) "ssq_claim_paired" pairedProg (fun _ _ => paired_bwp hs) a0 a1 fuelIn cs rs hcs hst hlog

/-- **What a proof of a run of the emitted book says** (`ClosingRun`), for a record of its entry that derives in the book's semantics with status `0`, carrying the
root before, the instance and, unless it is fixed, the hash of the keys. -/
theorem closingBookOf_run (hs : IsComp H Q sponge) (fixed : Option Dg) (mem : Heap) (r : SRec) (hder : BookSem (closingBookOf fixed) mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 entryId) (hst : r.status = 0#64) :
    ∃ left, ClosingRun H Q (BookSem (closingBookOf fixed) mem sponge) mem (dgAt r.carry 0) (dgAt r.carry 4) (keysOf fixed r.carry) r.ret left := by
  cases hder with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid, hclen, rs, hret, _, hstatus, hfilt, hlogOk⟩ := hruns
    have hz : src.regionId = entryId := by
      have e := congrArg BitVec.toNat (hid.trans hreg)
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (closingBook_small src hsrc), Nat.mod_eq_of_lt (by decide)] at e
    have hsrc' : src = (entrySrcOf fixed) := has_of (closingBookOf fixed) 22 (by decide) closingBook_ids entryId (entrySrcOf fixed) rfl src hsrc (by rw [hz])
    subst hsrc'
    have hlog : ∀ qr ∈ (evalSrc (entrySrcOf fixed) r.arg0 r.arg1 r.fuelIn r.carry rs).log, EnvLogOk mem sponge (Known H Q (closingBookOf fixed) sponge mem) qr :=
      fun qr hqr => ⟨hlogOk qr hqr, fun c hc => closingBook_known hs mem c (hcalls c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩))⟩
    have key := meets_of_bwp (P := fun _ _ cs ret => ∃ left, ClosingRun H Q (BookSem (closingBookOf fixed) mem sponge) mem (dgAt cs 0) (dgAt cs 4) (keysOf fixed cs) ret left)
      entryId "ssq_closing" 1 (Fold.carried fixed) (closingProgOf fixed) (fun a0 a1 cs _ V es₁ _ _ hvc => by
        have hd : ∀ j (_ : j + 3 < Fold.carried fixed), DW.v V (dwAt (2 + j)) = dgAt cs j := fun j hj =>
          Dg.ext (hvc j (by omega)) (hvc (j + 1) (by omega)) (hvc (j + 2) (by omega)) (hvc (j + 3) (by omega))
        have hc : 8 ≤ Fold.carried fixed := by unfold Fold.carried; split <;> decide
        have hk : fixed.getD (DW.v V (dwAt 10)) = keysOf fixed cs := by
          cases fixed with
          | none => exact hd 8 (by decide)
          | some d => rfl
        rw [← hd 0 (by omega), ← hd 4 (by omega), ← hk]
        exact closingProg_bwp fixed)
      r.arg0 r.arg1 r.fuelIn r.carry rs hclen (hstatus.trans hst) hlog
    rw [← hret]
    exact key

/-- The same of a closing that another proof takes in, whose keys' hash is carried. -/
theorem closingBook_run (hs : IsComp H Q sponge) (mem : Heap) (r : SRec) (hder : BookSem closingBook mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 entryId) (hst : r.status = 0#64) :
    ∃ left, ClosingRun H Q (BookSem closingBook mem sponge) mem (dgAt r.carry 0) (dgAt r.carry 4) (dgAt r.carry 8) r.ret left :=
  closingBookOf_run hs none mem r hder hreg hst

/-- What the lanes of the claims read as the first root of the closed proof is the root that this proof's own statement begins with. -/
theorem ClosingRun.first {C : SRec → Prop} {mem : Heap} {pre inst keys left : Dg} {r : Word} (run : ClosingRun H Q C mem pre inst keys r left) : firstRoot mem = pre :=
  run.starts

/-- **A checked part of the heap holds a proof of the shape its name names.** Let `D` be the descriptor of a child `c`, and `name` its name. Then either
the run read other words of that name, which are given; or the part holds the streams of a proof of the shape `c`, whose statement is what the run read. -/
theorem checked_proof {fixed : Option Dg} {mem : Heap} {dom : UInt8} {base : Word} {name : Dg}
    (h : Checked (BookSem (closingBookOf fixed) mem (realSponge 12 dom)) mem base name) (D : List Word) (c : Child) (hD : describes D c = true)
    (hname : name = dgS (fun j => (nameOf 12 D).getD j 0#64) 0) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof c S ∧ ∀ j w, c.stated[j]? = some w → outOf mem base (nameWords + j) = S 0 w :=
  called_proof closingBook_is h.even h.low h.call (h.name.trans hname) c hD

/-! ## What it means for the ledger -/

theorem tape_of_run {k : Nat} {c : Cx} {x : Left} {r : Dg} (run : Run H Q k c x r) :
    ∃ rows, Tape H Q rows k c x r := by
  induction run with
  | halt c idle h₁ h₂ => exact ⟨_, .halt c idle h₁ h₂⟩
  | more step _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .more step rest⟩

theorem tape_sound {rows k : Nat} {c : Cx} {x : Left} {r : Dg} (t : Tape H Q rows k c x r) :
    Run H Q k c x r ∧ x.acts ≤ rows := by
  induction t with
  | halt c idle h₁ h₂ => exact ⟨.halt c idle h₁ h₂, Nat.le_refl _⟩
  | @more rows k k' c c' x y r step _ ih =>
    have one : x.acts ≤ 1 := by cases step <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
    exact ⟨.more step ih.1, show x.acts + y.acts ≤ rows + 1 by have := ih.2; omega⟩

/-- Admission of a leaf batch uses a word-sized tape. Each row can end at most one action.
The check concerns the input tape, independently of what its first output word says. -/
def CheckedBatch (H : Comp) (Q : Asked) (inst pre post : Dg) (outs : List Word) : Prop :=
  ∃ (x : Left) (rows : Word) (k : Nat) (c : Cx), c.op = 0#64 ∧ c.inst = inst ∧ ChainIn H Q Dg.zero (accBlocks c) ∧
    ChainIn H Q Dg.zero (topBlocks H c) ∧ chain H (topBlocks H c) = pre ∧ Tape H Q rows.toNat k c x post ∧
    zeroAc.In H Q x ∧ (zeroAc.after H x).words = outs

open PanZk.Zkvm.SbpfChipletSound (Plain CallShrinks CallGood bookSem_fuel call_mem log_calls)

/-- The step book has only paid, lookup-free lanes. -/
theorem step_plain : Plain solanaSquaredStepBook := by
  have ok := solanaSquaredStepBook_anchors_ok
  simp only [checkBookAnchors, Bool.and_eq_true] at ok
  intro s m
  obtain ⟨lo, hi⟩ := checkBookCosts_sound ok.1.1.1.1.1 s m
  exact ⟨lo, hi, List.all_eq_true.mp book_noLook s m⟩

attribute [local irreducible] upgradeProg registerProg in
/-- A tape region adds at most one non-halt row to a child's tape. The signature, climb
and whole-key tree helpers have no tape in their postconditions. -/
theorem step_pays_row (hs : IsComp H Q sponge) {src : SemSrc} (m : src ∈ solanaSquaredStepBook.srcs)
    (h₁ : src.regionId ≠ 1) (h₂ : src.regionId ≠ 2) (b : Option Nat) : PaysRow H Q sponge b src := by
  simp only [solanaSquaredStepBook, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact entry_paid hs b
  · exact False.elim (h₁ (PanZk.Zkvm.SbpfChipletSound.regionC_id 1 "ssq_climb" 9 climbProg).1)
  · exact False.elim (h₂ (PanZk.Zkvm.SbpfChipletSound.regionC_id 2 "ssq_sig" 9 sigProg).1)
  · exact halt_paid hs b
  · exact tick_paid b
  · exact deposit_paid hs b
  · exact begin_paid hs b
  · exact write_paid hs b
  · exact leg_paid hs b
  · exact exit_paid hs b
  · exact finish_paid hs b
  · exact upgrade_paid hs b
  · exact credit_paid hs b
  · exact arrive_paid hs b
  · exact create_paid hs b
  · exact register_paid hs b
  · exact call_paid hs b
  · exact bounce_paid hs b
  · exact tokens_paid hs b
  · exact bring_paid hs b
  · exact send_paid hs b
  · exact draw_paid hs b
  · exact tree_paid b
  · exact nest_paid hs b
  · exact lone_paid hs b

/-- The call log of a successful activation supplies a strictly smaller
fuel budget to each of its callees, even when prior calls updated the fuel. -/
theorem contract_by_fuel {book : SemBook} {mem : Heap} {rec : SRec}
    (plainBook : Plain book) (ids : ∀ s ∈ book.srcs, s.regionId < 2 ^ 64)
    (ordinary : BookContracts book) (budget : Nat → BookContracts book)
    (ordinaryOk : ∀ s ∈ book.srcs, RegionSatisfiesContract book sponge ordinary s)
    (helper : ∀ n k, k = 1 ∨ k = 2 → ordinary k = budget n k)
    (row : ∀ s ∈ book.srcs, s.regionId ≠ 1 → s.regionId ≠ 2 →
      ∀ n, RegionAdvances book sponge (budget n) (budget (n+1)) s)
    (sem : BookSem book mem sponge rec) :
    ∀ n, rec.fuelIn.toNat ≤ n → ContractCallOk (budget n) mem rec := by
  induction sem with
  | mk c calls hr hc ih =>
    intro n hn ok
    have unbounded := prove_sembook_all_records book ids sponge ordinary
      ordinaryOk mem c (.mk c calls hr hc) ok
    obtain ⟨src, m, id, len, rs, ret, _, status, filt, good⟩ := hr
    have id' : c.region.toNat = src.regionId := by rw [← id, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ids src m)]
    rw [id'] at unbounded ⊢
    by_cases one : src.regionId = 1
    · rw [← helper n _ (.inl one)]; exact unbounded
    by_cases two : src.regionId = 2
    · rw [← helper n _ (.inr two)]; exact unbounded
    have shrinks : ∀ q ∈ (evalSrc src c.arg0 c.arg1 c.fuelIn c.carry rs).log, CallShrinks q := fun q hq => by
      match q, hq with
      | (.call k a0 a1 f cs, r), hq => exact bookSem_fuel plainBook (hc _ (filt ▸ call_mem hq))
      | (.read _, _), _ | (.alloc _, _), _ | (.hash _ _, _), _ | (.look .., _), _ | (.peek _, _), _ | (.table _ _, _), _
      | (.block _ _, _), _ | (.twistRd .., _), _ | (.twistWr .., _), _ => trivial
    obtain ⟨lo, hi, plain⟩ := plainBook src m
    obtain ⟨_, pos, smaller⟩ := log_calls lo hi plain (status.trans ok) shrinks
    cases n with
    | zero => omega
    | succ n =>
      rw [← ret]
      refine row src m one two n mem _ _ _ _ _ len (status.trans ok) ?_
      intro q hq
      refine ⟨good q hq, fun child hcall => ih child (filt ▸ List.mem_filterMap.2 ⟨q, hq, hcall⟩) n ?_⟩
      have paid := smaller q hq
      rcases q with ⟨query, r⟩
      cases query <;> simp only [callRec, Option.some.injEq, reduceCtorEq] at hcall
      all_goals try contradiction
      all_goals try exact False.elim paid
      subst child
      simp only [CallGood] at paid
      dsimp only
      omega

attribute [local irreducible] solanaSquaredStepBook in
theorem step_fuel_contract (hs : IsComp H Q sponge) {mem : Heap} {rec : SRec}
    (sem : BookSem solanaSquaredStepBook mem sponge rec) :
    ∀ n, rec.fuelIn.toNat ≤ n → ContractCallOk (stepContractsAt H Q (some n)) mem rec := by
  have wf := solanaSquaredStepBook_anchors_ok
  simp only [checkBookAnchors, Bool.and_eq_true] at wf
  exact contract_by_fuel step_plain (uniqueRegionIds_lt wf.1.1.1.1.2) (stepContracts H Q)
    (fun n => stepContractsAt H Q (some n)) (solanaSquaredStepBook_regions hs)
    (by rintro n k (rfl | rfl) <;> rfl)
    (fun _ m one two n => step_pays_row hs m one two (some n)) sem

attribute [local irreducible] solanaSquaredStepBook in
/-- The accepted entry itself supplies a counted tape. Its public return
words refer to that tape, whose length is bounded by the initial fuel. -/
theorem checkedBatch_of_step_semantics (hs : IsComp H Q sponge) {mem : Heap} {rec : SRec}
    (sem : BookSem solanaSquaredStepBook mem sponge rec) (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    CheckedBatch H Q (dgAt rec.carry 4) (dgAt rec.carry 0) (recAt mem (mem rec.ret).1)
      ((List.range 13).map (spineWord mem (mem rec.ret).2)) := by
  have h := step_fuel_contract hs sem _ (Nat.le_refl _) ok
  rw [entry] at h
  change EntryAt H Q (some rec.fuelIn.toNat) mem (dgAt rec.carry 0) (dgAt rec.carry 4) rec.ret at h
  obtain ⟨k, c, idle, i, acc, top, pre, x, r, ⟨rows, le, tape⟩, hin, out, words⟩ := h
  refine ⟨x, w64 rows, k, c, idle, i, acc, top, pre, ?_, hin, words.symm⟩
  rw [out, w64_toNat (Nat.lt_of_le_of_lt le rec.fuelIn.isLt)]
  exact tape

#assert_std_axioms contract_by_fuel step_plain step_pays_row step_fuel_contract checkedBatch_of_step_semantics

theorem CheckedBatch.opening {inst pre post : Dg} {outs : List Word} (child : CheckedBatch H Q inst pre post outs) :
    ∃ x : Left, BookStep H Q pre inst post x ∧ zeroAc.In H Q x ∧ (zeroAc.after H x).words = outs ∧ x.acts < 2 ^ 64 := by
  obtain ⟨x, rows, k, c, idle, i, acc, top, e, tape, hin, o⟩ := child
  obtain ⟨run, bound⟩ := tape_sound tape
  exact ⟨x, ⟨k, c, idle, i, acc, top, e, run⟩, hin, o, Nat.lt_of_le_of_lt bound rows.isLt⟩

/-- A one-row tape admits a real action and a halt, including both state openings. -/
#tooth tooth_counted_tick : ∀ c : Cx, c.op = 0#64 → c.slot + 1#64 ≠ 0#64 →
    ChainIn H Q Dg.zero (accBlocks c) → ChainIn H Q Dg.zero (topBlocks H c) →
    ChainIn H Q Dg.zero (topBlocks H { c with slot := c.slot + 1#64 }) →
    CheckedBatch H Q c.inst (chain H (topBlocks H c)) (chain H (topBlocks H { c with slot := c.slot + 1#64 }))
      (zeroAc.after H { acts := 1 }).words := by
  intro c idle room acc top post
  exact ⟨{ acts := 1 }, 1#64, 4, c, idle, rfl, acc, top, rfl,
    .more (.tick c idle room) (.halt _ idle acc post), ⟨trivial, trivial, trivial⟩, rfl⟩

/-- The exact sequence of batches carried by a closing. A fold concatenates its children's sequences.
Each mark discharges one claim of this span or leaves it for the receiver. -/
def ClosedAlong (H : Comp) (Q : Asked) (By : Dg → Prop) (inst pre post : Dg) (outs : List Word) (ps : List Part) : Prop :=
  ∃ (x : Left) (l : List (Dg × Bool)), (ps ≠ [] ∧ Linked H Q inst pre ps ∧ lastRoot pre ps = post ∧ total ps = x ∧ x.acts < 2 ^ 64) ∧
    (ChainIn H Q Dg.zero (inBlocks x.deposits) ∧ ChainIn H Q Dg.zero (outBlocks x.exits)) ∧ l.map (·.1) = x.claims ∧ (∀ y, (y, true) ∈ l → By y) ∧
    ChainIn H Q Dg.zero (kept l) ∧ outs = ({ zeroAc.after H x with claims := chain H (kept l) } : Ac).words

/-- The closed statement retains its linked span and the capacity of its aggregate counter. -/
def ClosedBy (H : Comp) (Q : Asked) (By : Dg → Prop) (inst pre post : Dg) (outs : List Word) : Prop :=
  ∃ ps, ClosedAlong H Q By inst pre post outs ps

/-- **A closing states a step whose claims are shown, but for those it leaves**: with the child's statement that of a run of the step book, which the soundness of the
child's proof gives (`Fold.kid_proof` says of which shape it is). Where the child is a fold or a closing itself, see `closing_closed`. `one` and `some_` say what the proofs that show claims are taken to
show (`ByProof.shown`, `Stretch.shown`). -/
theorem closing_is_closed (nb : ¬ Book.Broken H Q) {C : SRec → Prop} {mem : Heap} {pre inst keys left : Dg} {r : Word}
    (run : ClosingRun H Q C mem pre inst keys r left) (child : CheckedBatch H Q inst (kidAt mem 0).pre (kidAt mem 0).post (kidAt mem 0).outs) {By : Dg → Prop}
    (one : ∀ y, ByOne H Q C mem inst keys y → By y)
    (pair_ : ∀ y₀ y₁, PairedWith H Q C mem inst y₀ y₁ → By y₀)
    (some_ : ∀ x x', Stretch H Q C mem inst keys x x' → ∃ m : List Dg, ChainIn H Q x m ∧ chainFrom H x m = x' ∧ ∀ y ∈ m, By y) :
    ClosedBy H Q By inst pre (recAt mem (mem r).1) ((List.range 13).map (spineWord mem (mem r).2)) := by
  obtain ⟨x, step, xin, xo, small⟩ := child.opening
  obtain ⟨o0, o1, o2, o3⟩ := outs_eq xo
  obtain ⟨l, by_, hc, e, hk, o⟩ := run.walked.walked one pair_ some_
  have ec : l.map (·.1) = x.claims := chain_eq nb hc xin.claims (e.trans o1.symm)
  refine ⟨[⟨(kidAt mem 0).post, x⟩], x, l, ⟨by simp, ?_, run.post.symm, Left.add_zero x, small⟩, ⟨xin.deposits, xin.exits⟩, ec, by_, hk, ?_⟩
  · rw [← run.starts]; exact ⟨step, trivial⟩
  · rw [run.outs, ← o0, ← o2, ← o3, o]
    simp [Ac.after, zeroAc, chain]

/-- A claim that is not left was shown. -/
theorem shown_or_kept {l : List (Dg × Bool)} {y : Dg} (h : y ∈ l.map (·.1)) : (y, true) ∈ l ∨ y ∈ kept l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨z, b⟩ := a
    rcases List.mem_cons.1 h with rfl | h
    · cases b
      · exact .inr List.mem_cons_self
      · exact .inl List.mem_cons_self
    · rcases ih h with m | m
      · exact .inl (List.mem_cons_of_mem _ m)
      · cases b
        · exact .inr (List.mem_cons_of_mem _ m)
        · exact .inr m

/-- The three chain comparisons and the count apply to this same span, including the claims discharged by the closing. -/
theorem ClosedAlong.compared {E : Type} {be : Backend E} {By : Dg → Prop} {pre inst post : Dg} (nb : ¬ Book.Broken H Q)
    (takes : ∀ y, By y → Held H Q be inst y) {n : Word} {cl : List Dg} {ds es : List Crossing} (hc : ChainIn H Q Dg.zero cl) (held : ∀ y ∈ cl, Held H Q be inst y)
    (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es)) {ps : List Part}
    (h : ClosedAlong H Q By inst pre post (n :: ((chain H cl).words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))) ps) :
    ps ≠ [] ∧ Linked H Q inst pre ps ∧ lastRoot pre ps = post ∧ (total ps).deposits = ds ∧ (total ps).exits = es ∧
      (total ps).acts < 2 ^ 64 ∧ (total ps).acts = n.toNat ∧ w64 (total ps).acts = n ∧ (∀ y ∈ (total ps).claims, Held H Q be inst y) := by
  obtain ⟨x, l, ⟨ne, lk, last, same, bound⟩, hin, el, by_, hk, outs⟩ := h
  have o := outs.symm
  simp only [Ac.words, List.cons.injEq] at o
  obtain ⟨o₀, o⟩ := o
  obtain ⟨o₁, o⟩ := List.append_inj o rfl
  obtain ⟨o₂, o₃⟩ := List.append_inj o rfl
  have k0 : kept l = cl := chain_eq nb hk hc (dg_of_words o₁)
  have d0 := inBlocks_inj (chain_eq nb hin.1 hd (dg_of_words o₂))
  have e0 := outBlocks_inj (chain_eq nb hin.2 he (dg_of_words o₃))
  have n0 : w64 x.acts = n := by rw [← o₀]; simp [Ac.after, zeroAc]
  have all : ∀ y ∈ x.claims, Held H Q be inst y := fun y m => by
    rcases shown_or_kept (el ▸ m) with m | m
    · exact takes y (by_ y m)
    · exact held y (k0 ▸ m)
  rw [same]
  exact ⟨ne, lk, last, d0, e0, bound, by rw [← n0, w64_toNat bound], n0, all⟩

/-- **A closed batch settles.** Its receiver compares the outputs with `n` actions, the claims `cl` it checked itself, the deposits `ds` it made and the exits `es`
it is asked to pay. Some `n` actions of the kernel then take the state under `pre` to one under `post`, or the blocks are broken. -/
theorem closing_settles {E : Type} [Nonempty E] {cfg : Config} {be : Backend E} (bc : BookCfg H Q cfg) {By : Dg → Prop} {pre inst post : Dg} (sigs : TakesSigs H Q be inst)
    (takes : ∀ y, By y → Held H Q be inst y) {n : Word} {cl : List Dg} {ds es : List Crossing} (hc : ChainIn H Q Dg.zero cl) (held : ∀ y ∈ cl, Held H Q be inst y)
    (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    (h : ClosedBy H Q By inst pre post (n :: ((chain H cl).words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))))
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre) (nd : NextDeposits H Q cfg s.inbox ds) :
    Book.Broken H Q ∨ ∃ (acts : List (Action E)) (s' : L2State), applyAll cfg be s acts = some s' ∧ Good s' ∧ StateIn H Q s' ∧ RootIn H Q s' ∧
      rootOf H s' = post ∧ acts.length < 2 ^ 64 ∧ acts.length = n.toNat ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map fun e => e.pays H := by
  by_cases nb : Book.Broken H Q
  · exact .inl nb
  obtain ⟨ps, along⟩ := h
  obtain ⟨ne, lk, last, d0, e0, bound, count, enc, all⟩ := along.compared nb takes hc held hd he
  have step := span_is_one_run nb lk ne
  rw [last] at step
  refine (step_refines bc sigs step all g w ri e (by rw [d0]; exact nd)).imp id ?_
  rintro ⟨acts, s', run, g', w', r', e', len, ex⟩
  exact ⟨acts, s', run, g', w', r', e', by rw [len]; exact bound, len.trans count, by rw [len, enc], by rw [ex, e0]⟩

/-! ## The verifiers that such a proof stands for

`Says name S`: a proof whose descriptor has the name `name` states the words `S`, and what it states is so. For a venue's book it is that the book took the orders that its
outputs name (`ProofFission.Book.Accepted`), and for the orders' book that they were signed (`OrdersSaid`). -/

/-- A leg under a key that is a program: something is so (`Says`) under one of the key's names whose statement `S` makes the leg. -/
def ProvenBy (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop) (S : Nat → Word) (vk : Dg) (before com : Dg) (d0 a d1 : Word) : Prop :=
  ∃ (l : List Dg) (terms name : Dg), vk = provenKey H (chain H l) terms a ∧ ChainIn H Q (provenHead a) (provenBlocks (chain H l) terms) ∧
    ChainIn H Q Dg.zero l ∧ name ∈ l ∧ Says name S ∧ Gains S before com terms d0 d1

/-- A leg under a key that is a program told where it is: something is so under one of the key's names whose statement `S` makes the leg, and names its transaction, count, slot, account and instance. -/
def BoundBy (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop) (S : Nat → Word) (inst tx vk key before com : Dg) (d0 a d1 nonce slot : Word) : Prop :=
  ∃ (l : List Dg) (terms name : Dg), vk = boundKey H (chain H l) terms a ∧ ChainIn H Q (boundHead a) (provenBlocks (chain H l) terms) ∧
    ChainIn H Q Dg.zero l ∧ name ∈ l ∧ Says name S ∧ Gains S before com terms d0 d1 ∧ Where S tx key inst nonce slot

/-- A leg under a `pairedKey`: shown by `S` with `Gains`, `Where`, and `Paired`, together with an opened companion leg
for `peer` receiving `+paid` native lamports and no other asset in the same transaction, instance and slot. -/
def PairedBy (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop) (S : Nat → Word) (inst tx vk key before com : Dg) (d0 a d1 nonce slot : Word) : Prop :=
  ∃ (l : List Dg) (terms name peer com₁ before₁ vk₁ : Dg) (paid nonce₁ : Word),
    vk = pairedKey H (chain H l) terms a ∧ ChainIn H Q (pairedHead a) (provenBlocks (chain H l) terms) ∧
    ChainIn H Q Dg.zero l ∧ name ∈ l ∧ Says name S ∧ Gains S before com terms d0 d1 ∧ Where S tx key inst nonce slot ∧
    Paired S peer paid ∧ ChainIn H Q Dg.zero (legOf tx peer com₁ paid 0#64 0#64 before₁ vk₁ inst nonce₁ slot)

/-- What the statement `S` of the orders' book says, by its words. -/
def OrdersSay (H : Comp) (Q : Asked) (S : Nat → Word) : Prop :=
  Authorizations H Q (dgS S (nameWords + instAt)) (dgS S (nameWords + preAt)) (dgS S (nameWords + settledAt)) ((List.range 14).map fun i => S (nameWords + (outsAt + i)))

/-- The words of a statement as its out record has them after the name: the root before, the one that the run ends at, what the run is of (`inst`), and the outputs. -/
def statementAt (inst pre post : Dg) (outs : List Word) (i : Nat) : Word :=
  if i < nameWords + settledAt then pre.words.getD (i - (nameWords + preAt)) 0#64
  else if i < nameWords + instAt then post.words.getD (i - (nameWords + settledAt)) 0#64
  else if i < nameWords + outsAt then inst.words.getD (i - (nameWords + instAt)) 0#64
  else outs.getD (i - (nameWords + outsAt)) 0#64

theorem statementAt_outs (inst pre post : Dg) {outs : List Word} {n : Nat} (len : outs.length = n) :
    ((List.range n).map fun i => statementAt inst pre post outs (nameWords + (outsAt + i))) = outs := by
  apply List.ext_getElem (by simp [len])
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_range, statementAt, nameWords, settledAt, instAt, outsAt]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show 4 + (19 + i) - (4 + 19) = i by omega,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]

/-- **What a run of the orders' book ends with is a statement that says its orders were signed** (`ordersBook_semantics`). -/
theorem ordersSay_of_run {sponge : SpongeRel} (hs : IsComp H Q sponge) (mem : Heap) (rec : SRec) (sem : BookSem ordersBook mem sponge rec) (entry : rec.region = 0#64)
    (ok : rec.status = 0#64) :
    OrdersSay H Q (statementAt (dgAt rec.carry 4) (dgAt rec.carry 0) (recAt mem (mem rec.ret).1) ((List.range 14).map (spineWord mem (mem rec.ret).2))) := by
  have said := ordersBook_semantics hs mem rec sem entry ok
  unfold OrdersSay
  rw [statementAt_outs _ _ _ (by simp)]
  exact said

/-- **An order that a market filled**: the leg is of the good order `o` of the account's owner on the account `market`, and is one of the orders `all`; and what a proof states under the key of that
account's leg has all of them, each with what it was paid. So what the owner is paid is what the market's program says. -/
def Ordered (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop) (inst : Dg) (vk key before com : Dg) (d0 a d1 nonce slot : Word) : Prop :=
  ∃ (o : Filled) (all : List Filled) (market : Dg) (S : Nat → Word) (mk mb mc : Dg) (m0 m1 : Word), o ∈ all ∧ o.Good H Q inst market a ∧
    (vk = o.vk ∧ key = o.key ∧ before = o.com ∧ com = o.com ∧ d0 = o.lamports ∧ d1 = o.tokens ∧ nonce = o.nonce ∧ slot = o.slot) ∧
    ProvenBy H Q Says S mk mb mc m0 a m1 ∧ S (nameWords + outsAt) = w64 all.length ∧ dgS S (nameWords + (outsAt + 3)) = chain H (all.flatMap Filled.slips) ∧
    ChainIn H Q Dg.zero (all.flatMap Filled.slips)

/-- A payment is authorized for this exact leg, including the transaction,
and for the whole block containing it. The paired market proof names the
same receipt. Its asset is zero, distinct from all token orders. -/
def Grouped (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop) (inst tx vk key before com : Dg) (d0 a d1 nonce slot : Word) : Prop :=
  ∃ (o : Payment) (all : List Payment) (market anchor receipt : Dg) (S : Nat → Word) (mk mb mc : Dg) (m0 m1 : Word),
    o ∈ all ∧ o.Good H Q inst market anchor receipt (chain H (all.map fun p => chain H (p.leg inst))) ∧
    (vk = o.vk ∧ key = o.key ∧ before = o.com ∧ com = o.com ∧ d0 = o.cash ∧ a = o.asset ∧ d1 = o.amount ∧ nonce = o.nonce ∧ slot = o.slot ∧ tx = o.tx) ∧
    ProvenBy H Q Says S mk mb mc m0 0#64 m1 ∧ S (nameWords + outsAt) = w64 all.length ∧
    dgS S (nameWords + (outsAt + 3)) = receipt ∧ ChainIn H Q Dg.zero (all.map fun p => chain H (p.leg inst))

/-- The permutation that a right's key is made with: that of `TurboSHAKE256`. -/
def rightsPerm : Permutation := keccakPerm 12

/-- What the statement `S` of the rights' book says, by its words. -/
def RightsSay (H : Comp) (Q : Asked) (S : Nat → Word) : Prop :=
  RightsSaid H Q rightsPerm (dgS S (nameWords + instAt)) (dgS S (nameWords + preAt)) (dgS S (nameWords + settledAt)) ((List.range 5).map fun i => S (nameWords + (outsAt + i)))

/-- **What a run of the rights' book ends with is a statement that says its rights moved rightly** (`rightsBook_semantics`). -/
theorem rightsSay_of_run {sponge : SpongeRel} (hs : IsComp H Q sponge) (hp : IsPerm rightsPerm sponge) (mem : Heap) (rec : SRec) (sem : BookSem rightsBook mem sponge rec)
    (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    RightsSay H Q (statementAt (dgAt rec.carry 4) (dgAt rec.carry 0) (recAt mem (mem rec.ret).1) ((List.range 5).map (spineWord mem (mem rec.ret).2))) := by
  have said := rightsBook_semantics hs hp mem rec sem entry ok
  unfold RightsSay
  rw [statementAt_outs _ _ _ (by simp)]
  exact said

/-- A leg of a transaction of rights (`Rights`): of an owner who signed it, of a cell, or of the account that the transaction ends with. -/
def RightLeg (H : Comp) (Q : Asked) (inst tx vk key before com : Dg) (d0 a d1 nonce slot : Word) : Prop :=
  ∃ (os : List RightOwner) (rs : List Row), Rights H Q rightsPerm tx inst slot os rs ∧
    ((∃ o ∈ os, o.signs = true ∧ vk = o.vk ∧ key = o.key ∧ before = o.before ∧ com = o.com ∧ d0 = o.d0 ∧ a = o.a ∧ d1 = o.d1 ∧ nonce = o.nonce) ∨
      (∃ r ∈ rs, vk = rightVk rightsPerm r.home r.kind ∧ key = r.key H rightsPerm (ownerOf os r.who) ∧ before = cellCom (ownerOf os r.who) r.before ∧
        com = cellCom (ownerOf os r.who) r.after ∧ d0 = 0#64 ∧ a = 0#64 ∧ d1 = 0#64 ∧ nonce = r.nonce) ∨
      (vk = rightsKeyOf ∧ key = rightsHome H ∧ before = Dg.zero ∧ com = Dg.zero ∧ d0 = 0#64 ∧ a = 0#64 ∧ d1 = 0#64))

/-- A leg that is shown by any non-paired mode (unbound program, order fill, single-claim bound program, grouped payment, or rights). -/
def NonPairedProven (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop) (inst tx vk key before com : Dg) (d0 a d1 nonce slot : Word) : Prop :=
  (∃ S, ProvenBy H Q Says S vk before com d0 a d1) ∨ Ordered H Q Says inst vk key before com d0 a d1 nonce slot ∨
    (∃ S, BoundBy H Q Says S inst tx vk key before com d0 a d1 nonce slot) ∨ Grouped H Q Says inst tx vk key before com d0 a d1 nonce slot ∨
    RightLeg H Q inst tx vk key before com d0 a d1 nonce slot

/-- A claim `y` shown by a non-paired mode. -/
def NonPairedShown (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop) (inst y : Dg) : Prop :=
  ∃ (tx key com : Dg) (d0 a d1 : Word) (before vk : Dg) (nonce slot : Word), y = chain H (legOf tx key com d0 a d1 before vk inst nonce slot) ∧
    ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before vk inst nonce slot) ∧ NonPairedProven H Q Says inst tx vk key before com d0 a d1 nonce slot

/-- A leg that is shown: by a proof, as an order that a market filled, by a proof that says where it is, in a transaction of rights, or paired with a kept companion leg. -/
def Proven (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop) (inst tx vk key before com : Dg) (d0 a d1 nonce slot : Word) : Prop :=
  (∃ S, ProvenBy H Q Says S vk before com d0 a d1) ∨ Ordered H Q Says inst vk key before com d0 a d1 nonce slot ∨
    (∃ S, BoundBy H Q Says S inst tx vk key before com d0 a d1 nonce slot) ∨ Grouped H Q Says inst tx vk key before com d0 a d1 nonce slot ∨
    RightLeg H Q inst tx vk key before com d0 a d1 nonce slot ∨
    (∃ S, PairedBy H Q Says S inst tx vk key before com d0 a d1 nonce slot)

/-- The claim `y` is a leg that is `Proven`. -/
def Shown_ (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop) (inst y : Dg) : Prop :=
  ∃ (tx key com : Dg) (d0 a d1 : Word) (before vk : Dg) (nonce slot : Word), y = chain H (legOf tx key com d0 a d1 before vk inst nonce slot) ∧
    ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before vk inst nonce slot) ∧ Proven H Q Says inst tx vk key before com d0 a d1 nonce slot

theorem NonPairedShown.toShown {Says : Dg → (Nat → Word) → Prop} {inst y : Dg} (h : NonPairedShown H Q Says inst y) : Shown_ H Q Says inst y := by
  obtain ⟨tx, key, com, d0, a, d1, before, vk, nonce, slot, e, h₁, pr⟩ := h
  exact ⟨tx, key, com, d0, a, d1, before, vk, nonce, slot, e, h₁, pr.imp id (Or.imp id (Or.imp id (Or.imp id .inl)))⟩

theorem ByProof.nonPaired {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap} (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base)) {inst y : Dg}
    (h : ByProof H Q C mem inst y) : NonPairedShown H Q Says inst y := by
  rcases h with ⟨tx, key, a, nonce, slot, S, com, d0, d1, before, l, terms, base, name, e, h₁, h₂, h₃, m, c, rfl, g⟩ |
    ⟨tx, key, a, nonce, slot, S, ⟨com, d0, d1, before, l, terms, base, name, e, h₁, h₂, h₃, m, c, rfl, g⟩, w⟩
  · exact ⟨tx, key, com, d0, a, d1, before, _, nonce, slot, e, h₁, .inl ⟨_, l, terms, name, rfl, h₂, h₃, m, sound base name c, g⟩⟩
  · exact ⟨tx, key, com, d0, a, d1, before, _, nonce, slot, e, h₁, .inr (.inr (.inl ⟨_, l, terms, name, rfl, h₂, h₃, m, sound base name c, g, w⟩))⟩

theorem ByProof.shown {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap} (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base)) {inst y : Dg}
    (h : ByProof H Q C mem inst y) : Shown_ H Q Says inst y := (h.nonPaired sound).toShown

theorem PairedWith.shown {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap} (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base)) {inst y₀ y₁ : Dg}
    (h : PairedWith H Q C mem inst y₀ y₁) : Shown_ H Q Says inst y₀ := by
  obtain ⟨tx, key, peer, com₁, before₁, vk₁, a, nonce, slot, paid, nonce₁, S,
    ⟨com, d0, d1, before, l, terms, base, name, e, h₁, h₂, h₃, m, c, rfl, g⟩, w, pr, _, hq₁⟩ := h
  exact ⟨tx, key, com, d0, a, d1, before, _, nonce, slot, e, h₁,
    .inr (.inr (.inr (.inr (.inr ⟨_, l, terms, name, peer, com₁, before₁, vk₁, paid, nonce₁, rfl, h₂, h₃, m, sound base name c, g, w, pr, hq₁⟩))))⟩

/-- **A stretch of claims that two proofs show is of non-paired legs**: the orders' and the market's. -/
theorem Traded.nonPaired (nb : ¬ Book.Broken H Q) {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap} (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base))
    {ns : List Dg} (hns : ChainIn H Q Dg.zero ns) (signed : ∀ name, ns[ordersKey]? = some name → ∀ S, Says name S → OrdersSay H Q S) {inst x x' : Dg} (h : Traded H Q C mem inst (chain H ns) x x') :
    ∃ m : List Dg, ChainIn H Q x m ∧ chainFrom H x m = x' ∧ ∀ y ∈ m, NonPairedShown H Q Says inst y := by
  obtain ⟨ns', name, base, mid, y, tx, key, a, nonce, slot, count, slips, S, en, hns', m, chk, st, leg, hcount, hslips, q, ex⟩ := h
  obtain rfl : ns' = ns := chain_eq nb hns' hns en
  rcases signed name m _ (sound base name chk) with conventional | payments
  · obtain ⟨tx', market, asset, l, _, _, good, legs, c1, e1, c2, outs⟩ := conventional
    rw [st.inst] at good legs c1 e1
    rw [st.acc] at c1 e1
    rw [st.mid] at e1
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Dg.words, List.cons_append, List.nil_append, List.cons.injEq, and_true] at outs
    obtain ⟨o0, t0, t1, t2, t3, m0, m1, m2, m3, as, s0, s1, s2, s3⟩ := outs
    have etx : tx = tx' := st.tx.symm.trans (Dg.ext t0 t1 t2 t3)
    have ekey : key = market := st.market.symm.trans (Dg.ext m0 m1 m2 m3)
    have ea : a = asset := st.asset.symm.trans as
    have eslips : slips = chain H (l.flatMap Filled.slips) := st.slips.symm.trans (Dg.ext s0 s1 s2 s3)
    have ecount : count = w64 l.length := st.count.symm.trans o0
    subst etx ekey ea
    have by_ : ByProof H Q C mem inst y := .inl ⟨_, _, _, _, _, _, leg⟩
    obtain ⟨com, d0, d1, before, names, terms, base', name', _, _, k₂, k₃, m', c', rfl, g⟩ := leg
    refine ⟨(l.map fun o => chain H (o.leg tx inst a)) ++ [y], ChainIn.append.2 ⟨c1, by rw [← e1]; exact ⟨q, trivial⟩⟩, by rw [chainFrom_append, ← e1]; exact ex.symm, fun z hz => ?_⟩
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hz
      exact ⟨tx, o.key, o.com, o.lamports, a, o.tokens, o.com, o.vk, o.nonce, o.slot, rfl, legs o ho, .inr (.inl ⟨o, l, key, _, _, before, com, d0, d1, ho, good o ho,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨names, terms, name', rfl, k₂, k₃, m', sound base' name' c', g⟩, hcount.trans ecount, hslips.trans eslips, c2⟩)⟩
    · rw [List.mem_singleton.1 hz]
      exact by_.nonPaired sound
  · obtain ⟨tx', market, receipt, l, _, good, legs, c1, e1, c2, outs⟩ := payments
    rw [st.inst] at good legs c1 e1 c2
    rw [st.acc] at c1 e1
    rw [st.mid] at e1
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Dg.words, List.cons_append, List.nil_append, List.cons.injEq, and_true] at outs
    obtain ⟨o0, t0, t1, t2, t3, m0, m1, m2, m3, az, s0, s1, s2, s3⟩ := outs
    have etx : tx = tx' := st.tx.symm.trans (Dg.ext t0 t1 t2 t3)
    have ekey : key = market := st.market.symm.trans (Dg.ext m0 m1 m2 m3)
    have ea : a = 0#64 := st.asset.symm.trans az
    have eslips : slips = receipt := st.slips.symm.trans (Dg.ext s0 s1 s2 s3)
    have ecount : count = w64 l.length := st.count.symm.trans o0
    subst tx' market a
    have by_ : ByProof H Q C mem inst y := .inl ⟨_, _, _, _, _, _, leg⟩
    obtain ⟨com, d0, d1, before, names, terms, base', name', _, _, k₂, k₃, m', c', rfl, g⟩ := leg
    refine ⟨(l.map fun o => chain H (o.leg inst)) ++ [y], ChainIn.append.2 ⟨c1, by rw [← e1]; exact ⟨q, trivial⟩⟩, by rw [chainFrom_append, ← e1]; exact ex.symm, fun z hz => ?_⟩
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hz
      exact ⟨o.tx, o.key, o.com, o.cash, o.asset, o.amount, o.com, o.vk, o.nonce, o.slot, rfl, legs o ho,
        .inr (.inr (.inr (.inl ⟨o, l, key, tx, receipt, _, _, before, com, d0, d1, ho, good o ho,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨names, terms, name', rfl, k₂, k₃, m', sound base' name' c', g⟩,
          hcount.trans ecount, hslips.trans eslips, c2⟩)))⟩
    · rw [List.mem_singleton.1 hz]
      exact by_.nonPaired sound

/-- **A stretch of claims that two proofs show is of legs that are shown**: the orders' and the market's. `signed`: what a proof under the third of the keys `ns` states is that orders were signed. -/
theorem Traded.shown (nb : ¬ Book.Broken H Q) {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap} (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base))
    {ns : List Dg} (hns : ChainIn H Q Dg.zero ns) (signed : ∀ name, ns[ordersKey]? = some name → ∀ S, Says name S → OrdersSay H Q S) {inst x x' : Dg} (h : Traded H Q C mem inst (chain H ns) x x') :
    ∃ m : List Dg, ChainIn H Q x m ∧ chainFrom H x m = x' ∧ ∀ y ∈ m, Shown_ H Q Says inst y := by
  obtain ⟨m, mc, me, all⟩ := h.nonPaired nb sound hns signed
  exact ⟨m, mc, me, fun y hy => (all y hy).toShown⟩

/-- **A stretch of claims that a proof of the rights' book shows is of non-paired legs.** -/
theorem Righted.nonPaired (nb : ¬ Book.Broken H Q) {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap} (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base))
    {ns : List Dg} (hns : ChainIn H Q Dg.zero ns) (righted : ∀ name, ns[rightsKey]? = some name → ∀ S, Says name S → RightsSay H Q S) {inst x x' : Dg} (h : Righted H Q C mem inst (chain H ns) x x') :
    (∃ (tx prior : Dg) (slot : Word) (os : List RightOwner) (rs : List Row), Rights H Q rightsPerm tx inst slot os rs ∧ ChainIn H Q prior (ownClaims H tx inst slot (programsOf os)) ∧
      x = chainFrom H prior (ownClaims H tx inst slot (programsOf os))) ∧
    ∃ m : List Dg, ChainIn H Q x m ∧ chainFrom H x m = x' ∧ ∀ y ∈ m, NonPairedShown H Q Says inst y := by
  obtain ⟨ns', name, base, en, hns', m, chk, st⟩ := h
  obtain rfl : ns' = ns := chain_eq nb hns' hns en
  obtain ⟨tx, prior, slot, count, os, rs, all, c0, e0, c1, e1, last, _⟩ := righted name m _ (sound base name chk)
  rw [st.inst] at all c0 e0 c1 e1 last
  rw [st.acc] at e0 c1 e1
  rw [st.next] at e1
  refine ⟨⟨tx, prior, slot, os, rs, all, c0, e0⟩, _, c1, e1.symm, fun y hy => ?_⟩
  rcases List.mem_append.1 hy with hy | hy
  · rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hy
      obtain ⟨ho, sg⟩ := List.mem_filter.1 ho
      obtain ⟨i, good⟩ := all.owners.of_mem ho
      exact ⟨tx, o.key, o.com, o.d0, o.a, o.d1, o.before, o.vk, o.nonce, slot, rfl, good.leg, .inr (.inr (.inr (.inr ⟨os, rs, all, .inl ⟨o, ho, sg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)))⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
      exact ⟨tx, _, _, _, _, _, _, _, r.nonce, slot, rfl, (all.cells r hr).2.leg, .inr (.inr (.inr (.inr ⟨os, rs, all, .inr (.inl ⟨r, hr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩)))⟩
  · rw [List.mem_singleton.1 hy]
    exact ⟨tx, _, _, _, _, _, _, _, count, slot, rfl, last, .inr (.inr (.inr (.inr ⟨os, rs, all, .inr (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩)))⟩

/-- **A stretch of claims that a proof of the rights' book shows is of legs that are shown**; and the claims before it end with the legs of the owners that are programs, under the keys of programs that know of rights.
`righted`: what a proof under the fourth of the keys `ns` states is so. -/
theorem Righted.shown (nb : ¬ Book.Broken H Q) {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap} (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base))
    {ns : List Dg} (hns : ChainIn H Q Dg.zero ns) (righted : ∀ name, ns[rightsKey]? = some name → ∀ S, Says name S → RightsSay H Q S) {inst x x' : Dg} (h : Righted H Q C mem inst (chain H ns) x x') :
    (∃ (tx prior : Dg) (slot : Word) (os : List RightOwner) (rs : List Row), Rights H Q rightsPerm tx inst slot os rs ∧ ChainIn H Q prior (ownClaims H tx inst slot (programsOf os)) ∧
      x = chainFrom H prior (ownClaims H tx inst slot (programsOf os))) ∧
    ∃ m : List Dg, ChainIn H Q x m ∧ chainFrom H x m = x' ∧ ∀ y ∈ m, Shown_ H Q Says inst y := by
  obtain ⟨h0, m, mc, me, all⟩ := h.nonPaired nb sound hns righted
  exact ⟨h0, m, mc, me, fun y hy => (all y hy).toShown⟩

/-- What each registered execution descriptor at slot 6 or 7 states under `Says`,
parameterized by the per-instance execution backend `ev`.
This is the tree-level premise matching `CustodySbpf.Joined` at every closing node. -/
def Joined {E : Type} (H : Comp) (Q : Asked) (ev : Dg → Backend E)
    (Says : Dg → (Nat → Word) → Prop) (ns : List Dg) : Prop :=
  ∀ (j : Nat) (name : Dg) (S : Nat → Word), 5 < j → j < 8 → ns[j]? = some name → Says name S →
    ∃ ds : List (Discharge E), ExecutionBatch H Q (ev (dgS S (nameWords + instAt)))
      (dgS S (nameWords + instAt)) (dgS S (nameWords + preAt))
      (dgS S (nameWords + settledAt)) (S (nameWords + outsAt)) ds

#tooth joined_of_six_keys : ∀ {E : Type} {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop} {ns : List Dg},
    ns.length ≤ 6 → Joined H Q ev Says ns := by
  intro E ev Says ns hlen j name S lo _ slot _
  rw [List.getElem?_eq_none (by omega)] at slot
  contradiction

/-- What an execution stretch states under `Joined`: 1..64 successful executions or one failed call
connecting `x` to `x'`, each valid under `ev inst`. -/
theorem Executed.shown (nb : ¬ Book.Broken H Q) {C : SRec → Prop} {mem : Heap} {ns : List Dg}
    {E : Type} {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop} {inst x x' : Dg}
    (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base))
    (hns : ChainIn H Q Dg.zero ns) (joined : Joined H Q ev Says ns)
    (h : Executed H Q C mem inst (chain H ns) x x') :
    ∃ m : List Dg, ChainIn H Q x m ∧ chainFrom H x m = x' ∧ ∀ y ∈ m, ExecutionHeld H Q (ev inst) inst y := by
  obtain ⟨names, name, base, j, count, eq, asked, lo, hi, slot, checked, start, ledger, finish, size, _, _, _⟩ := h
  obtain rfl : names = ns := chain_eq nb asked hns eq
  obtain ⟨ds, batch⟩ := joined j name (outOf mem base) lo hi slot (sound base name checked)
  rw [ledger, start, finish, size] at batch
  exact ⟨_, batch.result⟩

/-- What each registered execution descriptor states when the verifiers of evidence are told the state, too: `ev inst root` takes the runs of the programs in the chain's name, and of those that the ledger with this
root has a record of. The child names the root in its outputs. -/
def JoinedAt {E : Type} (H : Comp) (Q : Asked) (ev : Dg → Dg → Backend E) (Says : Dg → (Nat → Word) → Prop) (ns : List Dg) : Prop :=
  ∀ (j : Nat) (name : Dg) (S : Nat → Word), 5 < j → j < 8 → ns[j]? = some name → Says name S →
    ∃ ds : List (Discharge E), ExecutionBatch H Q (ev (dgS S (nameWords + instAt)) (dgS S (nameWords + (outsAt + 1)))) (dgS S (nameWords + instAt)) (dgS S (nameWords + preAt))
      (dgS S (nameWords + settledAt)) (S (nameWords + outsAt)) ds

/-- **Every run that a closing takes is of a program of the chain's name or of one that is on the ledger where the closed proof begins**: the stretch is of claims that are valid for the verifiers that are told the root `pre`
of the closing's own statement. A program that is there stays as it is in every later state (`DeployedPrograms.a_program_stays`), so what is said of `pre` is so at each message. -/
theorem Executed.shown_from_first (nb : ¬ Book.Broken H Q) {C C' : SRec → Prop} {mem : Heap} {ns : List Dg}
    {E : Type} {ev : Dg → Dg → Backend E} {Says : Dg → (Nat → Word) → Prop} {pre inst inst' keys left x x' : Dg} {r : Word}
    (run : ClosingRun H Q C' mem pre inst' keys r left) (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base))
    (hns : ChainIn H Q Dg.zero ns) (joined : JoinedAt H Q ev Says ns) (h : Executed H Q C mem inst (chain H ns) x x') :
    ∃ m : List Dg, ChainIn H Q x m ∧ chainFrom H x m = x' ∧ ∀ y ∈ m, ExecutionHeld H Q (ev inst pre) inst y := by
  obtain ⟨names, name, base, j, count, eq, asked, lo, hi, slot, checked, start, ledger, finish, size, _, _, root⟩ := h
  obtain rfl : names = ns := chain_eq nb asked hns eq
  obtain ⟨ds, batch⟩ := joined j name (outOf mem base) lo hi slot (sound base name checked)
  rw [ledger, start, finish, size, root, run.first] at batch
  exact ⟨_, batch.result⟩

/-- For verifiers `ev inst` that take every run that those told a root take, whatever the root, the descriptors state what `Joined` asks. -/
theorem JoinedAt.joined {E : Type} {ev : Dg → Dg → Backend E} {ev' : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop} {ns : List Dg}
    (more : ∀ inst root tx slot fee items e, Discharge.ok (H := H) (ev inst root) (.evidence tx slot fee items e) = true → Discharge.ok (H := H) (ev' inst) (.evidence tx slot fee items e) = true)
    (stuck : ∀ inst first r d p, (ev inst first).stuck r d p = true → (ev' inst).stuck r d p = true)
    (h : JoinedAt H Q ev Says ns) : Joined H Q ev' Says ns := fun j name S lo hi slot said => by
  obtain ⟨ds, b⟩ := h j name S lo hi slot said
  rcases b with b | ⟨r, k, s, amount, p, size, eq, ok, q, c, last⟩
  · refine ⟨ds, .inl { b with valid := List.all_eq_true.mpr fun d hd => ?_ }⟩
    obtain ⟨tx, sl, fee, items, e, rfl⟩ := b.evidence d hd
    exact more _ _ _ _ _ _ _ (List.all_eq_true.mp b.valid _ hd)
  · exact ⟨ds, .inr ⟨r, k, s, amount, p, size, eq, stuck _ _ _ _ _ ok, q, c, last⟩⟩

/-- Verifiers that are not told the state take only runs of the programs in the chain's name. A descriptor that is right for them is right in every state. -/
theorem Joined.at_any_root {E : Type} {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop} {ns : List Dg} (h : Joined H Q ev Says ns) : JoinedAt H Q (fun inst _ => ev inst) Says ns := h

/-- A stretch of claims is of non-paired legs or valid execution evidence under `ev`. -/
theorem Stretch.nonPaired (nb : ¬ Book.Broken H Q) {E : Type} {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap}
    (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base))
    {ns : List Dg} (hns : ChainIn H Q Dg.zero ns) (signed : ∀ name, ns[ordersKey]? = some name → ∀ S, Says name S → OrdersSay H Q S)
    (righted : ∀ name, ns[rightsKey]? = some name → ∀ S, Says name S → RightsSay H Q S)
    (joined : Joined H Q ev Says ns) {inst x x' : Dg} (h : Stretch H Q C mem inst (chain H ns) x x') :
    ∃ m : List Dg, ChainIn H Q x m ∧ chainFrom H x m = x' ∧ ∀ y ∈ m, NonPairedShown H Q Says inst y ∨ ExecutionHeld H Q (ev inst) inst y := by
  rcases h with h | h | h
  · obtain ⟨m, h₁, h₂, h₃⟩ := h.nonPaired nb sound hns signed
    exact ⟨m, h₁, h₂, fun y hy => .inl (h₃ y hy)⟩
  · obtain ⟨m, h₁, h₂, h₃⟩ := (h.nonPaired nb sound hns righted).2
    exact ⟨m, h₁, h₂, fun y hy => .inl (h₃ y hy)⟩
  · obtain ⟨m, h₁, h₂, h₃⟩ := h.shown nb sound hns joined
    exact ⟨m, h₁, h₂, fun y hy => .inr (h₃ y hy)⟩

/-- A stretch of claims is of legs that are shown or valid execution evidence under `ev`. -/
theorem Stretch.shown (nb : ¬ Book.Broken H Q) {E : Type} {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop} {C : SRec → Prop} {mem : Heap}
    (sound : ∀ base name, Checked C mem base name → Says name (outOf mem base))
    {ns : List Dg} (hns : ChainIn H Q Dg.zero ns) (signed : ∀ name, ns[ordersKey]? = some name → ∀ S, Says name S → OrdersSay H Q S)
    (righted : ∀ name, ns[rightsKey]? = some name → ∀ S, Says name S → RightsSay H Q S)
    (joined : Joined H Q ev Says ns) {inst x x' : Dg} (h : Stretch H Q C mem inst (chain H ns) x x') :
    ∃ m : List Dg, ChainIn H Q x m ∧ chainFrom H x m = x' ∧ ∀ y ∈ m, Shown_ H Q Says inst y ∨ ExecutionHeld H Q (ev inst) inst y := by
  obtain ⟨m, h₁, h₂, h₃⟩ := h.nonPaired nb sound hns signed righted joined
  exact ⟨m, h₁, h₂, fun y hy => (h₃ y hy).imp NonPairedShown.toShown id⟩

/-- The verifiers take a leg that is `Proven`. -/
def TakesProofs {E : Type} (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop) (be : Backend E) (inst : Dg) : Prop :=
  ∀ (tx key com : Dg) (d0 a d1 : Word) (before vk : Dg) (nonce slot : Word), Proven H Q Says inst tx vk key before com d0 a d1 nonce slot →
    ∃ p, be.leg (wide vk) (legSt tx key com d0 a d1 before nonce slot) p = true

/-- A claim that is shown holds, for verifiers that take such legs. -/
theorem Shown_.held {E : Type} {be : Backend E} {Says : Dg → (Nat → Word) → Prop} {inst y : Dg} (takes : TakesProofs H Q Says be inst) (h : Shown_ H Q Says inst y) : Held H Q be inst y := by
  obtain ⟨tx, key, com, d0, a, d1, before, vk, nonce, slot, e, h₁, pr⟩ := h
  obtain ⟨p, ok⟩ := takes tx key com d0 a d1 before vk nonce slot pr
  exact ⟨_, .leg tx key com d0 a d1 before vk nonce slot p ok, h₁, e.symm⟩

open Classical in
/-- **The verifiers a batch closed over every claim stands for**: a leg that the account's key signs with a one-time signature, or that is `Proven`; a change of key that
the present key signs. No evidence of a Solana account's change is good, and no floor. -/
noncomputable def provenBackend (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop) (inst : Dg) : Backend Unit where
  builtin _ _ := false
  bytecode _ _ := false
  ordered _ _ := false
  leg vk st _ := decide (∃ (tx key com : Dg) (d0 a d1 : Word) (before v : Dg) (nonce slot : Word), vk = wide v ∧
    st = legSt tx key com d0 a d1 before nonce slot ∧
      ((∃ ps path, ∃ u : Word, slot.toNat ≤ u.toNat ∧ SigOk H Q v nonce.toNat (chain H (legOf tx key com d0 a d1 before v inst nonce u)) ps path) ∨
      Proven H Q Says inst tx v key before com d0 a d1 nonce slot))
  handover vk u key n next _ := decide (∃ (v k x : Dg) (m : Word) (ps : Sig) (path : List Dg), vk = wide v ∧ key = wide k ∧ next = wide x ∧ n = m.toNat ∧
    u = wide (chain H (handoverOf k x m)) ∧ SigOk H Q v m.toNat (chain H (changeOf H v k x m inst)) ps path)
  floor _ _ _ := false

theorem provenBackend_sigs (Says : Dg → (Nat → Word) → Prop) (inst : Dg) : TakesSigs H Q (provenBackend H Q Says inst) inst where
  leg tx key com d0 a d1 before vk nonce slot u ps path _ still h :=
    ⟨(), by classical exact decide_eq_true ⟨tx, key, com, d0, a, d1, before, vk, nonce, slot, rfl, rfl, .inl ⟨ps, path, u, still, h⟩⟩⟩
  change vk key next n ps path _ _ h := ⟨(), by classical exact decide_eq_true ⟨vk, key, next, n, ps, path, rfl, rfl, rfl, rfl, rfl, h⟩⟩

theorem provenBackend_proofs (Says : Dg → (Nat → Word) → Prop) (inst : Dg) : TakesProofs H Q Says (provenBackend H Q Says inst) inst :=
  fun tx key com d0 a d1 before vk nonce slot h =>
    ⟨(), by classical exact decide_eq_true ⟨tx, key, com, d0, a, d1, before, vk, nonce, slot, rfl, rfl, .inr h⟩⟩

/-- An accepted run of `closingBook`'s rights lane (`rightsId`) establishes both `Righted` and `Stretch`
over the claim chain carried in `r.carry`. -/
theorem rights_lane_righted (hs : IsComp H Q sponge) (mem : Heap) (r : SRec)
    (hder : BookSem closingBook mem sponge r) (hreg : r.region = BitVec.ofNat 64 rightsId) (hst : r.status = 0#64) :
    ∃ acc',
      Righted H Q (BookSem closingBook mem sponge) mem (dgAt r.carry 12) (dgAt r.carry 16) (dgAt r.carry 0) acc' ∧
      Stretch H Q (BookSem closingBook mem sponge) mem (dgAt r.carry 12) (dgAt r.carry 16) (dgAt r.carry 0) acc' := by
  cases hder with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid, hclen, rs, _, _, hstatus, hfilt, hlogOk⟩ := hruns
    have hz : src.regionId = rightsId := by
      have e := congrArg BitVec.toNat (hid.trans hreg)
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (closingBook_small src hsrc), Nat.mod_eq_of_lt (by decide)] at e
    have hsrc' : src = rightsSrc := has_of closingBook 22 (by decide) closingBook_ids rightsId rightsSrc rfl src hsrc (by rw [hz])
    subst hsrc'
    have hlog : ∀ qr ∈ (evalSrc rightsSrc r.arg0 r.arg1 r.fuelIn r.carry rs).log, EnvLogOk mem sponge (Known H Q closingBook sponge mem) qr :=
      fun qr hqr => ⟨hlogOk qr hqr, fun c hc => closingBook_known hs mem c (hcalls c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩))⟩
    obtain ⟨acc', hr⟩ := meets_of_bwp
      (P := fun _ _ cs _ => ∃ acc',
        Righted H Q (BookSem closingBook mem sponge) mem (dgAt cs 12) (dgAt cs 16) (dgAt cs 0) acc')
      rightsId "ssq_claims_rights" 1 20 rightsProg (fun _ _ cs _ V es₁ _ _ hv => by
        have at_ : ∀ j (_ : j + 3 < 20), DW.v V (dwAt (2 + j)) = dgAt cs j := fun j hj =>
          Dg.ext (hv j (by omega)) (hv (j + 1) (by omega)) (hv (j + 2) (by omega)) (hv (j + 3) (by omega))
        rw [← at_ 0 (by decide), ← at_ 12 (by decide), ← at_ 16 (by decide)]
        exact rights_bwp_righted.weaken fun _ _ _ _ ⟨acc', hr, _⟩ => ⟨acc', hr⟩)
      r.arg0 r.arg1 r.fuelIn r.carry rs hclen (hstatus.trans hst) hlog
    exact ⟨acc', hr, .inr (.inl hr)⟩

/-- An accepted run of `closingBook`'s sBPF execution-evidence lane (`rSbpfEvidence`) establishes both
`Executed` and `Stretch` over the claim chain carried in `r.carry`. -/
theorem executed_lane_executed (hs : IsComp H Q sponge) (mem : Heap) (r : SRec)
    (hder : BookSem closingBook mem sponge r) (hreg : r.region = BitVec.ofNat 64 rSbpfEvidence) (hst : r.status = 0#64) :
    ∃ post,
      Executed H Q (BookSem closingBook mem sponge) mem (dgAt r.carry 12) (dgAt r.carry 16) (dgAt r.carry 0) post ∧
      Stretch H Q (BookSem closingBook mem sponge) mem (dgAt r.carry 12) (dgAt r.carry 16) (dgAt r.carry 0) post := by
  cases hder with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid, hclen, rs, _, _, hstatus, hfilt, hlogOk⟩ := hruns
    have hz : src.regionId = rSbpfEvidence := by
      have e := congrArg BitVec.toNat (hid.trans hreg)
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (closingBook_small src hsrc), Nat.mod_eq_of_lt (by decide)] at e
    have hsrc' : src = executedSrc := has_of closingBook 22 (by decide) closingBook_ids rSbpfEvidence executedSrc rfl src hsrc (by rw [hz])
    subst hsrc'
    have hlog : ∀ qr ∈ (evalSrc executedSrc r.arg0 r.arg1 r.fuelIn r.carry rs).log, EnvLogOk mem sponge (Known H Q closingBook sponge mem) qr :=
      fun qr hqr => ⟨hlogOk qr hqr, fun c hc => closingBook_known hs mem c (hcalls c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩))⟩
    obtain ⟨post, he⟩ := meets_of_bwp
      (P := fun _ _ cs _ => ∃ post,
        Executed H Q (BookSem closingBook mem sponge) mem (dgAt cs 12) (dgAt cs 16) (dgAt cs 0) post)
      rSbpfEvidence "ssq_claims_executed" 1 20 (sbpfEvidenceProg takenM nextM) (fun _ _ cs _ V es₁ _ _ hv => by
        have at_ : ∀ j (_ : j + 3 < 20), DW.v V (dwAt (2 + j)) = dgAt cs j := fun j hj =>
          Dg.ext (hv j (by omega)) (hv (j + 1) (by omega)) (hv (j + 2) (by omega)) (hv (j + 3) (by omega))
        rw [← at_ 0 (by decide), ← at_ 12 (by decide), ← at_ 16 (by decide)]
        exact executed_bwp_executed.weaken fun _ _ _ _ ⟨post, he, _⟩ => ⟨post, he⟩)
      r.arg0 r.arg1 r.fuelIn r.carry rs hclen (hstatus.trans hst) hlog
    exact ⟨post, he, .inr (.inr he)⟩

/-- An accepted run of `closingBook`'s paired lane (`pairedId`) establishes `PairedWith` of the two claims after those carried in `r.carry`. -/
theorem paired_lane_paired (hs : IsComp H Q sponge) (mem : Heap) (r : SRec)
    (hder : BookSem closingBook mem sponge r) (hreg : r.region = BitVec.ofNat 64 pairedId) (hst : r.status = 0#64) :
    ∃ y₀ y₁, Q (dgAt r.carry 0) y₀ ∧ Q (H (dgAt r.carry 0) y₀) y₁ ∧ Q (dgAt r.carry 8) y₁ ∧
      PairedWith H Q (BookSem closingBook mem sponge) mem (dgAt r.carry 12) y₀ y₁ := by
  cases hder with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid, hclen, rs, _, _, hstatus, hfilt, hlogOk⟩ := hruns
    have hz : src.regionId = pairedId := by
      have e := congrArg BitVec.toNat (hid.trans hreg)
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (closingBook_small src hsrc), Nat.mod_eq_of_lt (by decide)] at e
    have hsrc' : src = pairedSrc := has_of closingBook 22 (by decide) closingBook_ids pairedId pairedSrc rfl src hsrc (by rw [hz])
    subst hsrc'
    have hlog : ∀ qr ∈ (evalSrc pairedSrc r.arg0 r.arg1 r.fuelIn r.carry rs).log, EnvLogOk mem sponge (Known H Q closingBook sponge mem) qr :=
      fun qr hqr => ⟨hlogOk qr hqr, fun c hc => closingBook_known hs mem c (hcalls c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩))⟩
    exact meets_of_bwp
      (P := fun _ _ cs _ => ∃ y₀ y₁, Q (dgAt cs 0) y₀ ∧ Q (H (dgAt cs 0) y₀) y₁ ∧ Q (dgAt cs 8) y₁ ∧
        PairedWith H Q (BookSem closingBook mem sponge) mem (dgAt cs 12) y₀ y₁)
      pairedId "ssq_claim_paired" 1 20 pairedProg (fun _ _ cs _ V es₁ _ _ hv => by
        have at_ : ∀ j (_ : j + 3 < 20), DW.v V (dwAt (2 + j)) = dgAt cs j := fun j hj =>
          Dg.ext (hv j (by omega)) (hv (j + 1) (by omega)) (hv (j + 2) (by omega)) (hv (j + 3) (by omega))
        rw [← at_ 0 (by decide), ← at_ 8 (by decide), ← at_ 12 (by decide)]
        exact (paired_bwp_paired hs).weaken fun _ _ _ _ ⟨y₀, y₁, q₀, q₁, q₂, hp, _⟩ => ⟨y₀, y₁, q₀, q₁, q₂, hp⟩)
      r.arg0 r.arg1 r.fuelIn r.carry rs hclen (hstatus.trans hst) hlog

#assert_std_axioms Walk.walked mem_blocksAt records_meet meets_of_bwp nextM_bwp left_bwp namedM_bwp takenM_bwp legM_bwp proved_bwp bound_bwp executed_bwp_executed executed_bwp
  executed_lane_executed traded_bwp done_bwp closingProg_bwp closingBook_is closingBook_known closingBookOf_run closingBook_run checked_proof tape_of_run tape_sound CheckedBatch.opening
  closing_is_closed ClosedAlong.compared closing_settles ByProof.shown Traded.shown Righted.shown Stretch.shown joined_of_six_keys Executed.shown rights_bwp_righted rights_bwp
  rights_lane_righted rightsSay_of_run Shown_.held provenBackend_sigs provenBackend_proofs entered_bwp exited_bwp spanM_bwp below_bwp Walk.walked_full paired_bwp PairedWith.shown
  Stretch.nonPaired paired_bwp_paired paired_lane_paired Executed.shown_from_first JoinedAt.joined Joined.at_any_root ClosingRun.first firstRootM_bwp

end PanZk.Zkvm.SolanaSquared.Closing
