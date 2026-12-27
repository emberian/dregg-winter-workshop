-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PartitionMarket
import PanZk.Zkvm.CredentialGate
import PanZk.Pool.NoteLedger

/-!
# Notes of a market's legs, made without saying whose

A split of `solana_squared::partition_market` pays for `m` sets and makes a `DRGPOOL5` note of `m` of each leg. The ledger sees the notes'
commitments, and a proof of `splitCircuit` that commitment `i` is of a note of the leg and the amount of place `i`. Whose the notes are, and their salts,
are in the trace alone. What an order of the market's hall comes to leaves by the same circuit, with amounts of its own.

* `splitCircuit_sound`: a satisfying trace has for each place an owner and a salt that open its commitment, with no tag.
* `accepted_notes`: so the commitments are of the legs and the amounts that the receiver laid.
* `accepted_split`: what an accepted split makes is `oneOfEach K m`, a step of the market's account; `hoard_after_split`: and its hoard is still
  what its notes are worth at every outcome.
* `commitment_names_leg`: whatever opens such a commitment later is of the same market, leg and amount, or two calls of the hash that are named
  collide. So nobody spends as one leg what was made as another.
* `owners_hidden`: over a random hash the public statement says nothing of the owners, to whoever does not have their salts. For any two lists of owners there is a
  bijection of hashes, which changes a hash at the notes of the two lists alone, that turns the statement of the one list into that of the other.

A leg is one block of Keccak, 329 rows of the circuit with those that compare words, and the opening of a proof hardly grows with them. So there is one
proof a split, of `3`, `6`, `12` or `32` places: 991, 1,978, 3,952 and 10,532 rows, in tables of 1,024, 2,048, 4,096 and 16,384. The places past the
market's legs are of notes that everybody knows.
-/

namespace PanZk.Zkvm.SolanaSquared.PartitionMarket.Split

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Pool.PoolSpend (hash32Lo poolDomain TraceCollision)
open PanZk.Pool.Pool5Spend (note5Tag note5Words note5Commit)

set_option autoImplicit false

abbrev Word := BitVec 64

/-! ## The circuit -/

/-- The four words of place `i`. -/
def part {n : Nat} (v : WVec n) (i : Nat) : WVec 4 := ⟨(List.range 4).map fun j => v.words.getD (4 * i + j) ⟨0⟩, by simp⟩

def four (l : List Word) (i : Nat) : List Word := (List.range 4).map fun j => l.getD (4 * i + j) 0#64

theorem part_vals {n : Nat} (v : WVec n) (w : Nat → Word) {i : Nat} (hi : 4 * i + 4 ≤ n) : (part v i).vals w = four (v.vals w) i := by
  simp only [part, four, WVec.vals, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have h : 4 * i + j < v.words.length := by have := List.mem_range.1 hj; rw [v.len_eq]; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem place_val {n : Nat} (v : WVec n) (w : Nat → Word) {i : Nat} (hi : i < n) : (v.words.getD i ⟨0⟩).val w = (v.vals w).getD i 0#64 := by
  have h : i < v.words.length := by rw [v.len_eq]; exact hi
  simp [WVec.vals, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

structure Pub (N : Nat) where
  assets : WVec (4 * N)
  amounts : WVec N
  cms : WVec (4 * N)

def Pub.words {N : Nat} (p : Pub N) (w : Nat → Word) : List Word := p.assets.vals w ++ (p.amounts.vals w ++ p.cms.vals w)

/-- The note of place `i`. -/
def legBody {N : Nat} (p : Pub N) (tag : WVec 4) (i : Nat) (_ : Unit) : SlabM Unit := do
  let owner ← allocPrivVec 4
  let salt ← allocPrivVec 3
  let cm ← turboShake1BlockW note5Tag (part p.assets i ++w (WVec.ofSingle (p.amounts.words.getD i ⟨0⟩) ++w (owner ++w (tag ++w salt)))) poolDomain
  assertEqVec cm (part p.cms i)

def splitBody {N : Nat} (p : Pub N) : SlabM Unit := do
  let tag ← allocPrivVec 4
  assertZeroVec tag
  foldRangeM N () (legBody p tag)

def allocPub (N : Nat) : SlabM (Pub N) := do
  let assets ← allocPubVec (4 * N)
  let amounts ← allocPubVec N
  let cms ← allocPubVec (4 * N)
  return ⟨assets, amounts, cms⟩

def splitM (N : Nat) : SlabM (Pub N) := do
  let p ← allocPub N
  splitBody p
  return p

/-- Public: the asset of each place (4 words), its amount, and its commitment (4). -/
def splitCircuit (N : Nat) : SlabCircuit := SlabM.build (splitM N)

/-- The sizes that are emitted. -/
def sizes : List Nat := [3, 6, 12, 32, 64]

/-! ## What it means -/

/-- Who opens a commitment to a note without a tag. -/
structure Opens (asset : List Word) (amount : Word) (cm : List Word) where
  owner : List Word
  salt : List Word
  ownerLen : owner.length = 4
  saltLen : salt.length = 3
  note : cm = note5Commit asset amount owner (List.replicate 4 0#64) salt

theorem legBody_sound (w : Nat → Word) {N : Nat} (p : Pub N) (tag : WVec 4) (ht : tag.vals w = List.replicate 4 0#64) {i : Nat} (hi : i < N)
    (u : Unit) : SlabSound w (legBody p tag i u) fun _ =>
      Nonempty (Opens (four (p.assets.vals w) i) ((p.amounts.vals w).getD i 0#64) (four (p.cms.vals w) i)) := by
  unfold legBody
  apply (allocPrivVec_sound w 4).step; intro owner _
  apply (allocPrivVec_sound w 3).step; intro salt _
  apply (turboShake1BlockW_sound w _ _ _).step; intro cm hcm
  refine (assertEqVec_sound w _ _).weaken fun _ hn => ?_
  refine ⟨⟨owner.vals w, salt.vals w, owner.vals_length w, salt.vals_length w, ?_⟩⟩
  rw [← part_vals p.cms w (by omega), ← hn, hcm, ← part_vals p.assets w (by omega), ← place_val p.amounts w hi]
  simp only [WVec.vals_append, WVec.vals_ofSingle, ht]
  simp only [note5Commit, note5Words, List.append_assoc]
  rfl

theorem splitBody_sound (w : Nat → Word) {N : Nat} (p : Pub N) : SlabSound w (splitBody p) fun _ =>
    ∀ i < N, Nonempty (Opens (four (p.assets.vals w) i) ((p.amounts.vals w).getD i 0#64) (four (p.cms.vals w) i)) := by
  unfold splitBody
  apply (allocPrivVec_sound w 4).step; intro tag _
  apply (assertZeroVec_sound w tag).step; intro _ ht
  refine foldRangeM_sound N () (legBody p tag)
    (fun n _ => ∀ i < n, Nonempty (Opens (four (p.assets.vals w) i) ((p.amounts.vals w).getD i 0#64) (four (p.cms.vals w) i))) (fun _ h => absurd h (Nat.not_lt_zero _))
    fun n u hn before => (legBody_sound w p tag ht hn u).weaken fun _ this i hi => ?_
  by_cases e : i = n
  · subst e; exact this
  · exact before i (by omega)

theorem legBody_pub {N : Nat} (p : Pub N) (tag : WVec 4) (i : Nat) (u : Unit) (s : SlabSt) :
    ((legBody p tag i u).run s).2.pubIoRev = s.pubIoRev := by simp [legBody]

theorem splitM_sound (w : Nat → Word) (N : Nat) : SlabSoundPub w (splitM N) (fun p => p.words w) fun p =>
    ∀ i < N, Nonempty (Opens (four (p.assets.vals w) i) ((p.amounts.vals w).getD i 0#64) (four (p.cms.vals w) i)) where
  pub_map s := by
    simp [splitM, allocPub, splitBody, allocPubVec, Pub.words, foldRangeM_pubIoRev _ _ _ (legBody_pub _ _)]
  sound := by
    unfold splitM
    apply (show SlabSound w (allocPub N) fun _ => True from ⟨fun _ _ => trivial⟩).step
    intro p _
    apply (splitBody_sound w p).step
    intro _ h
    exact SlabSound.pure w p h

/-- **A satisfying trace opens every place.** Nothing is assumed of the hash. -/
theorem splitCircuit_sound {N : Nat} {assets amounts cms : List Word} (h₁ : assets.length = 4 * N) (h₂ : amounts.length = N) {w : Nat → Word}
    (sat : (splitCircuit N).Sat (assets ++ (amounts ++ cms)) w) : ∀ i < N, Nonempty (Opens (four assets i) (amounts.getD i 0#64) (four cms i)) := by
  obtain ⟨hio, ok⟩ := SlabM.run_sound (splitM_sound w N) sat
  generalize ((splitM N).run SlabSt.empty).1 = p at hio ok
  obtain ⟨e₁, hio⟩ := List.append_inj hio (by simp [h₁])
  obtain ⟨e₂, e₃⟩ := List.append_inj hio (by simp [h₂])
  rw [e₁, e₂, e₃]; exact ok

/-! ## The statement of a market's notes -/

/-- The asset of place `i`, of notes of the legs and amounts `legs`: past them nothing's. -/
def assetOf (scope : List Word) (legs : List (Nat × Word)) (i : Nat) : List Word :=
  match legs[i]? with
  | some x => legAsset scope (BitVec.ofNat 64 x.1)
  | none => List.replicate 4 0#64

def amountOf (legs : List (Nat × Word)) (i : Nat) : Word := (legs[i]?.map (·.2)).getD 0#64

theorem assetOf_length (scope : List Word) (legs : List (Nat × Word)) (i : Nat) : (assetOf scope legs i).length = 4 := by
  unfold assetOf; split <;> rfl

/-- What a receiver lays, for notes of the legs and the amounts `legs` of the market at `scope` with the commitments `cms`. -/
def statement (scope : List Word) (legs : List (Nat × Word)) (N : Nat) (cms : List Word) : List Word :=
  (List.range (4 * N)).map (fun k => (assetOf scope legs (k / 4)).getD (k % 4) 0#64) ++ ((List.range N).map (amountOf legs) ++ cms)

theorem four_of_assets (scope : List Word) (legs : List (Nat × Word)) {N i : Nat} (hi : i < N) :
    four ((List.range (4 * N)).map fun k => (assetOf scope legs (k / 4)).getD (k % 4) 0#64) i = assetOf scope legs i := by
  have len := assetOf_length scope legs i
  have at_ : ∀ j < 4, ((List.range (4 * N)).map fun k => (assetOf scope legs (k / 4)).getD (k % 4) 0#64).getD (4 * i + j) 0#64 =
      (assetOf scope legs i).getD j 0#64 := fun j hj => by
    have e₁ : (4 * i + j) / 4 = i := by omega
    have e₂ : (4 * i + j) % 4 = j := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some, e₁, e₂]
  unfold four
  rw [List.map_congr_left fun j hj => at_ j (List.mem_range.1 hj)]
  generalize assetOf scope legs i = l at len ⊢
  match l, len with
  | [_, _, _, _], _ => rfl

/-- `cm` is a commitment to the note `n` of the market at `scope`. -/
abbrev Made (scope : List Word) (cm : List Word) (n : Note) := Opens (legAsset scope (BitVec.ofNat 64 n.leg)) (BitVec.ofNat 64 n.amount) cm

theorem Runs.snoc {Ω : Type} {R : MarketRule.Seen} {M : Market Ω} {s t u : State Ω} (h : Runs R M s t) (now : Nat) (l : Step R M now t u) :
    Runs R M s u := by
  induction h with
  | refl => exact .step now l (.refl _)
  | step now' h _ ih => exact .step now' h (ih l)

/-- **Accepted commitments are of the legs and amounts that were laid**, whoever they are of. -/
theorem accepted_notes {scope cms : List Word} {legs : List (Nat × Word)} {N : Nat} {w : Nat → Word}
    (sat : (splitCircuit N).Sat (statement scope legs N cms) w) {i : Nat} (hi : i < N) {leg : Nat} {m : Word} (at_ : legs[i]? = some (leg, m)) :
    Nonempty (Made scope (four cms i) ⟨leg, m.toNat⟩) := by
  have := splitCircuit_sound (by simp) (by simp) sat i hi
  rw [four_of_assets scope legs hi, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi] at this
  simp only [Option.map_some, Option.getD_some, assetOf, amountOf, at_] at this
  simpa only [Made, BitVec.ofNat_toNat, BitVec.setWidth_eq] using this

/-- As much of each of `K` legs. -/
def evenly (K : Nat) (m : Word) : List (Nat × Word) := (List.range K).map fun i => (i, m)

/-- **An accepted split is a split**: what is made is one note of `m` of each leg, so it is the market's step. -/
theorem accepted_split {Ω : Type} {R : MarketRule.Seen} {M : Market Ω} {now : Nat} {s : State Ω} (early : s.outcome = none) {N : Nat}
    (room : M.K ≤ N) {scope cms : List Word} {m : Word} {w : Nat → Word} (sat : (splitCircuit N).Sat (statement scope (evenly M.K m) N cms) w) :
    ∃ made : List Note, made.length = M.K ∧ (∀ (i : Nat) (n : Note), made[i]? = some n → n = ⟨i, m.toNat⟩ ∧ Nonempty (Made scope (four cms i) n)) ∧
      Step R M now s ⟨s.notes ++ made, s.sets + m.toNat, s.hoard + m.toNat * M.Q, s.outcome⟩ := by
  refine ⟨oneOfEach M.K m.toNat, by simp [oneOfEach], fun i n hn => ?_, .split s m.toNat early⟩
  have hi : i < M.K := by
    refine Classical.byContradiction fun h => ?_
    rw [List.getElem?_eq_none (by simp [oneOfEach]; omega)] at hn; cases hn
  rw [oneOfEach, List.getElem?_map, List.getElem?_range hi] at hn
  obtain rfl := Option.some.inj hn
  exact ⟨rfl, accepted_notes sat (by omega) (by rw [evenly, List.getElem?_map, List.getElem?_range hi]; rfl)⟩

/-- **The hoard is still the claims** after it, at every outcome, though nobody saw whose notes they are. -/
theorem hoard_after_split {Ω : Type} {R : MarketRule.Seen} {M : Market Ω} {s : State Ω} (run : Runs R M .empty s) (early : s.outcome = none)
    {N : Nat} (room : M.K ≤ N) {scope cms : List Word} {m : Word} {w : Nat → Word}
    (sat : (splitCircuit N).Sat (statement scope (evenly M.K m) N cms) w) :
    ∃ made : List Note, (∀ (i : Nat) (n : Note), made[i]? = some n → Nonempty (Made scope (four cms i) n)) ∧
      ∀ ω, s.hoard + m.toNat * M.Q = claims M ω (s.notes ++ made) := by
  obtain ⟨made, _, opens, step⟩ := accepted_split (R := R) (now := 0) early room sat
  exact ⟨made, fun i n h => (opens i n h).2, fun ω => hoard_is_claims (Runs.snoc run 0 step) ω (.inl early)⟩

/-- **A commitment is of one market, one leg and one amount**, or one of the two pairs of calls that are named collides. -/
theorem commitment_names_leg {scope scope' cm : List Word} (hs : scope.length = 4) (hs' : scope'.length = 4) {n n' : Note}
    (hl : n.leg < 2 ^ 64) (hl' : n'.leg < 2 ^ 64) (ha : n.amount < 2 ^ 64) (ha' : n'.amount < 2 ^ 64) (o : Made scope cm n) (o' : Made scope' cm n') :
    (scope = scope' ∧ n = n') ∨
      TraceCollision [(legTag, scope ++ [BitVec.ofNat 64 n.leg]), (legTag, scope' ++ [BitVec.ofNat 64 n'.leg])] ∨
      TraceCollision [(note5Tag, note5Words (legAsset scope (BitVec.ofNat 64 n.leg)) (BitVec.ofNat 64 n.amount) o.owner (List.replicate 4 0#64) o.salt),
        (note5Tag, note5Words (legAsset scope' (BitVec.ofNat 64 n'.leg)) (BitVec.ofNat 64 n'.amount) o'.owner (List.replicate 4 0#64) o'.salt)] := by
  obtain ⟨owner, salt, ho, hx, e⟩ := o
  obtain ⟨owner', salt', ho', hx', e'⟩ := o'
  let a : PanZk.Pool.NoteLedger.Note := ⟨legAsset scope (BitVec.ofNat 64 n.leg), BitVec.ofNat 64 n.amount, owner, List.replicate 4 0#64, salt⟩
  let b : PanZk.Pool.NoteLedger.Note := ⟨legAsset scope' (BitVec.ofNat 64 n'.leg), BitVec.ofNat 64 n'.amount, owner', List.replicate 4 0#64, salt'⟩
  have sa : a.Shaped := ⟨rfl, ho, by simp [a], hx⟩
  have sb : b.Shaped := ⟨rfl, ho', by simp [b], hx'⟩
  by_cases same : a.block = b.block
  · have ab := PanZk.Pool.NoteLedger.Note.block_inj sa sb same
    have assets : legAsset scope (BitVec.ofNat 64 n.leg) = legAsset scope' (BitVec.ofNat 64 n'.leg) := congrArg (·.asset) ab
    have amounts : BitVec.ofNat 64 n.amount = BitVec.ofNat 64 n'.amount := congrArg (·.amount) ab
    have nat : ∀ {x y : Nat}, x < 2 ^ 64 → y < 2 ^ 64 → BitVec.ofNat 64 x = BitVec.ofNat 64 y → x = y := fun hx hy h => by
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
    rcases leg_asset_names_leg hs hs' assets with ⟨h₁, h₂⟩ | h
    · refine .inl ⟨h₁, ?_⟩
      obtain ⟨leg, amount⟩ := n; obtain ⟨leg', amount'⟩ := n'
      simp only at hl hl' ha ha' h₂ amounts
      rw [nat hl hl' h₂, nat ha ha' amounts]
    · exact .inr (.inl h)
  · have shape : ∀ {x : PanZk.Pool.NoteLedger.Note}, x.Shaped → note5Tag.length + 8 * x.block.length ≤ 135 := fun {x} h => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      simp [PanZk.Pool.NoteLedger.Note.block, note5Words, h₁, h₂, h₃, h₄, note5Tag]
    exact .inr (.inr (.pair (shape sa) (shape sb) same (e.symm.trans e')))

/-! ## What it shows of the owners -/

open PanZk.Pool.PoolSpend (SpongeQuery)
open PanZk.Zkvm.CredentialGate (Oracle realOracle swapAt swapAt_elsewhere swapAt_swapAt)

/-- What the hash is asked for the commitment to the note of place `i`. -/
def asked (scope : List Word) (legs : List (Nat × Word)) (owners salts : Nat → List Word) (i : Nat) : SpongeQuery :=
  (note5Tag, note5Words (assetOf scope legs i) (amountOf legs i) (owners i) (List.replicate 4 0#64) (salts i))

/-- The commitments of `N` places under the hash `H`. -/
def commitments (H : Oracle) (scope : List Word) (legs : List (Nat × Word)) (N : Nat) (owners salts : Nat → List Word) : List Word :=
  (List.range N).flatMap fun i => H (asked scope legs owners salts i)

/-- With the hash of the circuit they are the commitments that `splitCircuit` opens. -/
theorem commitments_real (scope : List Word) (legs : List (Nat × Word)) (N : Nat) (owners salts : Nat → List Word) :
    commitments realOracle scope legs N owners salts =
      (List.range N).flatMap fun i => note5Commit (assetOf scope legs i) (amountOf legs i) (owners i) (List.replicate 4 0#64) (salts i) := rfl

/-- The hash with its values at `x i` and `y i` exchanged, for each `i` below `n`. -/
def exchanges (x y : Nat → SpongeQuery) : Nat → Oracle → Oracle
  | 0, H => H
  | n + 1, H => swapAt (exchanges x y n H) (x n) (y n)

/-- It is a bijection of hashes. -/
theorem exchanges_undone (x y : Nat → SpongeQuery) (n : Nat) : ∃ undo : Oracle → Oracle, ∀ H, undo (exchanges x y n H) = H ∧ exchanges x y n (undo H) = H := by
  induction n with
  | zero => exact ⟨id, fun _ => ⟨rfl, rfl⟩⟩
  | succ n ih =>
    obtain ⟨undo, h⟩ := ih
    exact ⟨fun H => undo (swapAt H (x n) (y n)), fun H => ⟨by simp only [exchanges, swapAt_swapAt, (h H).1], by simp only [exchanges, (h _).2, swapAt_swapAt]⟩⟩

/-- It leaves a hash as it is everywhere else. -/
theorem exchanges_other {x y : Nat → SpongeQuery} {z : SpongeQuery} (H : Oracle) : ∀ n, (∀ i < n, z ≠ x i ∧ z ≠ y i) → exchanges x y n H z = H z
  | 0, _ => rfl
  | n + 1, h => by
    rw [exchanges, swapAt_elsewhere _ _ _ _ (h n (by omega)).1 (h n (by omega)).2]
    exact exchanges_other H n fun i hi => h i (by omega)

theorem exchanges_at {x y : Nat → SpongeQuery} {N : Nat} (hx : ∀ i < N, ∀ j < N, x i = x j → i = j) (hy : ∀ i < N, ∀ j < N, y i = y j → i = j)
    (hxy : ∀ i < N, ∀ j < N, x i ≠ y j) (H : Oracle) : ∀ n ≤ N, ∀ i < n, exchanges x y n H (x i) = H (y i)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, le, i, hi => by
    by_cases e : i = n
    · subst e
      have first : exchanges x y (i + 1) H (x i) = exchanges x y i H (y i) := by simp [exchanges, swapAt]
      rw [first]
      exact exchanges_other H i fun j hj => ⟨fun h => hxy j (by omega) i (by omega) h.symm, fun h => by have := hy i (by omega) j (by omega) h; omega⟩
    · rw [exchanges, swapAt_elsewhere _ _ _ _ (fun h => e (hx i (by omega) n (by omega) h)) (hxy i (by omega) n (by omega))]
      exact exchanges_at hx hy hxy H n (by omega) i (by omega)

/-- Two notes with different salts ask the hash different things. -/
theorem salt_of_asked {scope : List Word} {legs : List (Nat × Word)} {o o' s s' : Nat → List Word} (ho : ∀ i, (o i).length = 4) (ho' : ∀ i, (o' i).length = 4)
    {i j : Nat} (h : asked scope legs o s i = asked scope legs o' s' j) : s i = s' j := by
  have h := (Prod.mk.inj h).2
  unfold note5Words at h
  exact (List.append_inj h (by simp [assetOf_length, ho, ho'])).2

/-- **The statement says nothing of whose the notes are.** Take any two lists of owners, with salts that are all different. Exchange the hash's values at the notes of the one
list with those at the notes of the other: that is a bijection of hashes (`exchanges_undone`), it changes a hash at those notes alone, and it turns the statement of the first
list into that of the second. So with the hash a random function, whoever does not ask it at a note of either list, for want of its salt, sees one distribution whoever the
owners are. What a proof of the statement shows beside it is the proof system's to say. -/
theorem owners_hidden (H : Oracle) (scope : List Word) (legs : List (Nat × Word)) (N : Nat) {owners owners' salts salts' : Nat → List Word}
    (ho : ∀ i, (owners i).length = 4) (ho' : ∀ i, (owners' i).length = 4) (hs : ∀ i < N, ∀ j < N, salts i = salts j → i = j)
    (hs' : ∀ i < N, ∀ j < N, salts' i = salts' j → i = j) (apart : ∀ i < N, ∀ j < N, salts i ≠ salts' j) :
    let other := exchanges (asked scope legs owners salts) (asked scope legs owners' salts') N H
    statement scope legs N (commitments other scope legs N owners salts) = statement scope legs N (commitments H scope legs N owners' salts') ∧
      ∀ q, (∀ i < N, q ≠ asked scope legs owners salts i ∧ q ≠ asked scope legs owners' salts' i) → other q = H q := by
  refine ⟨?_, fun q h => exchanges_other H N h⟩
  have at_ := exchanges_at (x := asked scope legs owners salts) (y := asked scope legs owners' salts') (N := N)
    (fun i hi j hj h => hs i hi j hj (salt_of_asked ho ho h)) (fun i hi j hj h => hs' i hi j hj (salt_of_asked ho' ho' h))
    (fun i hi j hj h => apart i hi j hj (salt_of_asked ho ho' h)) H N (Nat.le_refl N)
  unfold commitments
  congr 1
  rw [List.flatMap_def, List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left fun i hi => at_ i (List.mem_range.1 hi))

#assert_std_axioms splitCircuit_sound accepted_notes accepted_split hoard_after_split commitment_names_leg exchanges_undone owners_hidden

end PanZk.Zkvm.SolanaSquared.PartitionMarket.Split
