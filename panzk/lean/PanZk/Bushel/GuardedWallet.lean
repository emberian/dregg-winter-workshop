-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Emit.TurboShake
import Dsig.Tactics.KernelDecide
import PanZk.Bushel.PqSmartWallet
import PanZk.Zkvm.SolanaSquaredShown

/-!
# A wallet of devices and guardians as an account of SolanaSquared

The machine of `panzk_zkvm::solana_squared::guarded_wallet`, whose bytes are the ones here. The
account's key is a `Policy`: the guardians' schedule commitments, who may post a recovery request,
the recovery formula and its delay. The commitment holds the `State`: the device keyset in force,
the freeze, and one request slot a poster. A leg shows the state before and one `Move`, and its
receiver makes the move itself (`accepts`). Keysets, quorums, formulas and slots are those of
`PqSmartWallet`; the release check is `pqtr_sched::Release::verify`, byte for byte (`releaseOk`).

* `release_sound`: an accepted release shows the seed that the guardian's committed schedule has for
  this very event, or two of the strings hashed collide; `release_one_event`: so one seed serves one event;
* `makes` is the machine without any encoding: who agreed to a move, and the state after it. `accepts` is `makes` between the
  commitments of a leg; the wallets whose devices are in their commitment (`PqQuorumWalletBook`) have commitments of their own;
* `funds_need_quorum`: a leg that moves anything is a spend that a quorum of the devices in force
  signed, on a wallet that is not frozen. A leg of zeros moves nothing (`moving`): the ledger's form of a leg always has a place
  for lamports, and a recovery's has a zero there;
* `finish_needs_guardians`: a keyset is replaced without the devices only by the request that stands in
  its slot, past its delay, under the formula over releases of that request's own lane, and moves nothing;
* `freeze_revokes`: no leg signed before a freeze is accepted after it, or two states collide;
* `guarded_account`: in the kernel, an account under such a key changes by accepted legs and deposits alone.
-/

namespace PanZk.Bushel.GuardedWallet

open Dsig.Emit.MlDsa (chunks keccakF xorBytes stateByte zeroState hexBytes)
open PanZk.Bushel.PqSmartWallet
open PanZk.Zkvm.SolanaSquared (LegStatement VkAccount Updated Backend Config L2State Action)

set_option autoImplicit false

/-! ## Hashes -/

/-- Keccak-256 as Ethereum and `pqtr_core::keccak` have it (domain byte 1). -/
def keccakPad (msg : Bytes) : Bytes :=
  let fill := 136 - 1 - msg.length % 136
  if fill = 0 then msg ++ [0x81] else msg ++ [0x01] ++ List.replicate (fill - 1) 0 ++ [0x80]

def keccak256 (msg : Bytes) : Bytes :=
  (List.range 32).map (stateByte ((chunks 136 (keccakPad msg)).foldl (fun st b => keccakF (xorBytes st b)) zeroState))

#guard keccak256 [] == hexBytes "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"

/-- Little-endian bytes as a number. -/
def num : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * num bs

theorem num_lt : ∀ bs : Bytes, num bs < 256 ^ bs.length
  | [] => by simp [num]
  | b :: bs => by
    have := num_lt bs
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [num, List.length_cons, Nat.pow_succ]
    omega

def word : Nat := 256 ^ 32

/-- The hash of guardians' schedules, its digest a number. -/
def keccakNum (b : Bytes) : Nat := num (keccak256 b)

theorem keccakNum_lt (b : Bytes) : keccakNum b < word := by
  have h : (keccak256 b).length = 32 := by simp [keccak256]
  have := num_lt (keccak256 b)
  rw [h] at this
  exact this

/-- `u64` length, then the bytes. -/
def frame (b : Bytes) : Bytes := le 8 b.length ++ b

/-- `digest50` of the engine. -/
def digest50 (label : String) (parts : List Bytes) : Bytes :=
  Dsig.Emit.turboShake256List (frame label.toUTF8.data.toList ++ parts.flatMap frame) 0x1f 50

/-- Two different strings of `Q` with one hash. -/
def Broken {D : Type} (H : Bytes → D) (Q : List Bytes) : Prop :=
  ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ H x = H y

theorem Broken.mono {D : Type} {H : Bytes → D} {Q R : List Bytes} (h : Broken H Q) (s : ∀ x ∈ Q, x ∈ R) :
    Broken H R :=
  let ⟨x, hx, y, hy, r⟩ := h
  ⟨x, s x hx, y, s y hy, r⟩

theorem same_or_broken {D : Type} {H : Bytes → D} {Q : List Bytes} {x y : Bytes} (hx : x ∈ Q) (hy : y ∈ Q)
    (h : H x = H y) : x = y ∨ Broken H Q :=
  if e : x = y then .inl e else .inr ⟨x, hx, y, hy, e, h⟩

/-! ## A guardian's release of one event (`pqtr-sched`, Construction A) -/

/-- The name of an event (`pqtr_sched::Tag`). -/
structure Tag where
  kind : Nat
  chain : Nat
  epoch : Nat
  lane : Nat
  outcome : Nat
  deriving DecidableEq

def Tag.Fits (t : Tag) : Prop :=
  t.kind < 256 ^ 1 ∧ t.chain < 256 ^ 8 ∧ t.epoch < 256 ^ 8 ∧ t.lane < 256 ^ 8 ∧ t.outcome < 256 ^ 4

instance (t : Tag) : Decidable t.Fits := by unfold Tag.Fits; exact inferInstance

def slotTag : Bytes := [112, 113, 116, 114, 47, 118, 49, 47, 115, 108, 111, 116]
def leafTag : Bytes := [112, 113, 116, 114, 47, 118, 50, 47, 115, 108, 111, 116, 45, 108, 101, 97, 102]
def nodeTag : Bytes := [112, 113, 116, 114, 47, 118, 49, 47, 110, 111, 100, 101]

#guard slotTag == "pqtr/v1/slot".toUTF8.data.toList
#guard leafTag == "pqtr/v2/slot-leaf".toUTF8.data.toList
#guard nodeTag == "pqtr/v1/node".toUTF8.data.toList

def Tag.bytes (t : Tag) : Bytes :=
  le 1 t.kind ++ slotTag ++ le 8 t.chain ++ le 8 t.epoch ++ le 8 t.lane ++ le 4 t.outcome

/-- What a leaf of a schedule hashes. -/
def leafBytes (member : Nat) (t : Tag) (seedHash keyHash : Nat) : Bytes :=
  leafTag ++ le 4 member ++ t.bytes ++ le 32 seedHash ++ le 32 keyHash

def nodeBytes (a b : Nat) : Bytes := nodeTag ++ le 32 a ++ le 32 b

theorem Tag.bytes_length (t : Tag) : t.bytes.length = 41 := by
  simp [Tag.bytes, le_length, slotTag]

theorem Tag.bytes_inj {t u : Tag} (ht : t.Fits) (hu : u.Fits) (h : t.bytes = u.bytes) : t = u := by
  cases t; cases u
  obtain ⟨a1, a2, a3, a4, a5⟩ := ht
  obtain ⟨b1, b2, b3, b4, b5⟩ := hu
  simp only [Tag.bytes] at h
  obtain ⟨h, h5⟩ := List.append_inj' h (by simp [le_length])
  obtain ⟨h, h4⟩ := List.append_inj' h (by simp [le_length])
  obtain ⟨h, h3⟩ := List.append_inj' h (by simp [le_length])
  obtain ⟨h, h2⟩ := List.append_inj' h (by simp [le_length])
  obtain ⟨h1, -⟩ := List.append_inj' h rfl
  simp only [Tag.mk.injEq]
  exact ⟨le_inj _ _ _ a1 b1 h1, le_inj _ _ _ a2 b2 h2, le_inj _ _ _ a3 b3 h3, le_inj _ _ _ a4 b4 h4,
    le_inj _ _ _ a5 b5 h5⟩

theorem leafBytes_inj {m : Nat} {t u : Tag} {s k s' k' : Nat} (ht : t.Fits) (hu : u.Fits) (hs : s < word)
    (hk : k < word) (hs' : s' < word) (hk' : k' < word) (h : leafBytes m t s k = leafBytes m u s' k') :
    t = u ∧ s = s' ∧ k = k' := by
  simp only [leafBytes] at h
  obtain ⟨h, h3⟩ := List.append_inj' h (by simp [le_length])
  obtain ⟨h, h2⟩ := List.append_inj' h (by simp [le_length])
  obtain ⟨-, h1⟩ := List.append_inj' h (by simp [Tag.bytes_length])
  exact ⟨Tag.bytes_inj ht hu h1, le_inj _ _ _ hs hs' h2, le_inj _ _ _ hk hk' h3⟩

theorem nodeBytes_inj {a b c d : Nat} (ha : a < word) (hb : b < word) (hc : c < word) (hd : d < word)
    (h : nodeBytes a b = nodeBytes c d) : a = c ∧ b = d := by
  simp only [nodeBytes] at h
  obtain ⟨h, h2⟩ := List.append_inj' h (by simp [le_length])
  obtain ⟨-, h1⟩ := List.append_inj' h (by simp [le_length])
  exact ⟨le_inj _ _ _ ha hc h1, le_inj _ _ _ hb hd h2⟩

section Tree
variable (H : Bytes → Nat)

/-- The node of `h` at place `i` with its sibling `o`. -/
def join (i h o : Nat) : Bytes := if i % 2 = 0 then nodeBytes h o else nodeBytes o h

/-- `pqtr_core::merkle::Path::verify`: the root that `h` at place `i` of a level of `width` nodes climbs to.
An unpaired last node is its own sibling, and there are as many siblings as levels. -/
def climb : List Nat → Nat → Nat → Nat → Option Nat
  | [], _, width, h => if width ≤ 1 then some h else none
  | o :: os, i, width, h =>
    if width ≤ 1 ∨ (i % 2 = 0 ∧ width ≤ i + 1 ∧ o ≠ h) then none
    else climb os (i / 2) ((width + 1) / 2) (H (join i h o))

def climbed : List Nat → Nat → Nat → List Bytes
  | [], _, _ => []
  | o :: os, i, h => join i h o :: climbed os (i / 2) (H (join i h o))

/-- What the next level hashes. -/
def pairs : List Nat → List Bytes
  | [] => []
  | [a] => [nodeBytes a a]
  | a :: b :: l => nodeBytes a b :: pairs l

/-- `Q` is what a tree with the leaves `l` and the root `r` hashes above them. -/
inductive Tree : List Nat → Nat → List Bytes → Prop where
  | root (r : Nat) : Tree [r] r []
  | level {l : List Nat} {r : Nat} {Q : List Bytes} (many : 1 < l.length) (up : Tree ((pairs l).map H) r Q) :
      Tree l r (pairs l ++ Q)

theorem pairs_length : ∀ l : List Nat, (pairs l).length = (l.length + 1) / 2
  | [] => rfl
  | [_] => by simp [pairs]
  | a :: b :: l => by simp only [pairs, List.length_cons, pairs_length l]; omega

theorem pairs_get : ∀ (l : List Nat) (k : Nat) (x : Bytes), (pairs l)[k]? = some x →
    ∃ a b, l[2 * k]? = some a ∧ (l[2 * k + 1]? = some b ∨ l[2 * k + 1]? = none ∧ b = a) ∧ x = nodeBytes a b
  | [], k, x, h => by simp [pairs] at h
  | [a], 0, x, h => by simp only [pairs, List.getElem?_cons_zero, Option.some.injEq] at h; exact ⟨a, a, rfl, .inr ⟨rfl, rfl⟩, h.symm⟩
  | [a], k + 1, x, h => by simp [pairs] at h
  | a :: b :: l, 0, x, h => by simp only [pairs, List.getElem?_cons_zero, Option.some.injEq] at h; exact ⟨a, b, rfl, .inl rfl, h.symm⟩
  | a :: b :: l, k + 1, x, h => by
    simp only [pairs, List.getElem?_cons_succ] at h
    exact pairs_get l k x h

variable {H}

/-- **A path that climbs to the root starts at the leaf of its place**, or two strings hashed collide. -/
theorem climb_sound (hH : ∀ b, H b < word) {l : List Nat} {r : Nat} {Q : List Bytes} (T : Tree H l r Q) :
    ∀ (os : List Nat) (i h : Nat), i < l.length → (∀ x ∈ l, x < word) → h < word → (∀ x ∈ os, x < word) →
      climb H os i l.length h = some r → l[i]? = some h ∨ Broken H (climbed H os i h ++ Q) := by
  induction T with
  | root r =>
    intro os i h hi _ _ _ hc
    have h0 : i = 0 := by simpa using hi
    subst h0
    cases os with
    | nil => simp only [climb, List.length_singleton, Nat.le_refl, ↓reduceIte, Option.some.injEq] at hc; exact .inl (by simp [hc])
    | cons o os => simp [climb] at hc
  | @level l r Q many up ih =>
    intro os i h hi hl hh hos hc
    cases os with
    | nil => simp only [climb] at hc; rw [ite_eq_right (by omega)] at hc; cases hc
    | cons o os =>
      simp only [climb] at hc
      split at hc
      · cases hc
      rename_i hg
      have hlen : ((pairs l).map H).length = (l.length + 1) / 2 := by rw [List.length_map, pairs_length]
      rw [← hlen] at hc
      have ho : o < word := hos o List.mem_cons_self
      rcases ih os (i / 2) _ (by rw [hlen]; omega)
        (fun x hx => by obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx; exact hH b) (hH _)
        (fun x hx => hos x (List.mem_cons_of_mem _ hx)) hc with e | bad
      · rw [List.getElem?_map] at e
        cases hp : (pairs l)[i / 2]? with
        | none => rw [hp] at e; cases e
        | some x =>
          rw [hp] at e
          have e : H x = H (join i h o) := Option.some.inj e
          have hx : x ∈ climbed H (o :: os) i h ++ (pairs l ++ Q) :=
            List.mem_append_right _ (List.mem_append_left _ (List.mem_of_getElem? hp))
          have hj : join i h o ∈ climbed H (o :: os) i h ++ (pairs l ++ Q) :=
            List.mem_append_left _ List.mem_cons_self
          rcases same_or_broken hx hj e with e | bad
          · obtain ⟨a, b, ha, hb, rfl⟩ := pairs_get l _ x hp
            have wa : a < word := hl a (List.mem_of_getElem? ha)
            have wb : b < word := by
              rcases hb with hb | ⟨_, rfl⟩
              · exact hl b (List.mem_of_getElem? hb)
              · exact wa
            unfold join at e
            split at e
            · rename_i even
              obtain ⟨rfl, -⟩ := nodeBytes_inj wa wb hh ho e
              rw [show 2 * (i / 2) = i by omega] at ha
              exact .inl ha
            · rename_i odd
              obtain ⟨-, rfl⟩ := nodeBytes_inj wa wb ho hh e
              rw [show 2 * (i / 2) + 1 = i by omega] at hb
              rcases hb with hb | ⟨hb, _⟩
              · exact .inl hb
              · exact absurd (List.getElem?_eq_none_iff.1 hb) (by omega)
          · exact .inr bad
      · refine .inr (bad.mono fun x hx => ?_)
        rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ hx)
        · exact List.mem_append_right _ (List.mem_append_right _ hx)

end Tree

/-- The event of a wallet's recovery lane: a predicate of the ledger's own state, with one outcome. -/
def eventOf (g : GuardianRec) (lane : Nat) : Tag := ⟨0, g.chainId, g.epoch, lane, 0⟩

def releaseLeaf (H : Bytes → Nat) (g : GuardianRec) (lane : Nat) (r : Release) : Bytes :=
  leafBytes g.member (eventOf g lane) (H r.seed) r.keyHash

/-- `pqtr_sched::Release::verify` of `r` at the event of `lane`. -/
def releaseOk (H : Bytes → Nat) (g : GuardianRec) (lane : Nat) (r : Release) : Bool :=
  decide (r.member = g.member ∧ (eventOf g lane).Fits ∧ r.seed.length = 64 ∧ r.keyHash < word ∧
    r.index < g.count ∧ ∀ o ∈ r.path, o < word) &&
    decide (climb H r.path r.index g.count (H (releaseLeaf H g lane r)) = some g.root)

/-- The event name used by an accepted release is losslessly encoded by `Tag.bytes`. -/
theorem release_tag_fits {H : Bytes → Nat} {g : GuardianRec} {lane : Nat} {r : Release}
    (h : releaseOk H g lane r = true) : (eventOf g lane).Fits := by
  simp only [releaseOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2.1

/-- What checking a release hashes. -/
def releaseAsks (H : Bytes → Nat) (g : GuardianRec) (lane : Nat) (r : Release) : List Bytes :=
  r.seed :: releaseLeaf H g lane r :: climbed H r.path r.index (H (releaseLeaf H g lane r))

/-- One committed event: its name, the hash of its seed, the hash of its key. -/
structure Entry where
  tag : Tag
  seedHash : Nat
  keyHash : Nat

def Entry.leaf (member : Nat) (e : Entry) : Bytes := leafBytes member e.tag e.seedHash e.keyHash

/-- `g` commits the schedule `es`, hashing `Q`. -/
structure Commits (H : Bytes → Nat) (g : GuardianRec) (es : List Entry) (Q : List Bytes) : Prop where
  count : g.count = es.length
  fits : ∀ e ∈ es, e.tag.Fits ∧ e.seedHash < word ∧ e.keyHash < word
  tree : ∃ Q', Tree H (es.map fun e => H (e.leaf g.member)) g.root Q' ∧ Q = es.map (Entry.leaf g.member) ++ Q'

/-- **An accepted release shows the seed committed for its event**, or two strings hashed collide. -/
theorem release_sound {H : Bytes → Nat} (hH : ∀ b, H b < word) {g : GuardianRec} {es : List Entry} {Q : List Bytes}
    (C : Commits H g es Q) {lane : Nat} {r : Release} (h : releaseOk H g lane r = true) :
    (∃ e ∈ es, e.tag = eventOf g lane ∧ e.seedHash = H r.seed ∧ e.keyHash = r.keyHash) ∨
      Broken H (releaseAsks H g lane r ++ Q) := by
  have fit := release_tag_fits h
  obtain ⟨Q', T, rfl⟩ := C.tree
  simp only [releaseOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, -, -, hk, hi, hp⟩, hc⟩ := h
  have hlen : (es.map fun e => H (e.leaf g.member)).length = g.count := by rw [List.length_map, C.count]
  rw [← hlen] at hi hc
  rcases climb_sound hH T _ _ _ hi (fun x hx => by obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx; exact hH _) (hH _) hp hc with e | bad
  · rw [List.getElem?_map] at e
    cases he : es[r.index]? with
    | none => rw [he] at e; cases e
    | some x =>
      rw [he] at e
      have e : H (x.leaf g.member) = H (releaseLeaf H g lane r) := Option.some.inj e
      have mem := List.mem_of_getElem? he
      rcases same_or_broken (Q := releaseAsks H g lane r ++ (es.map (Entry.leaf g.member) ++ Q'))
        (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem mem)))
        (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) e with e | bad
      · obtain ⟨f1, f2, f3⟩ := C.fits x mem
        obtain ⟨a, b, c⟩ := leafBytes_inj f1 fit f2 f3 (hH _) hk e
        exact .inl ⟨x, mem, a, b, c⟩
      · exact .inr bad
  · refine .inr (bad.mono fun x hx => ?_)
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    · exact List.mem_append_right _ (List.mem_append_right _ hx)

/-- **One seed, one event.** Of a schedule whose seeds have different hashes, one seed is accepted for
one lane only. -/
theorem release_one_event {H : Bytes → Nat} (hH : ∀ b, H b < word) {g : GuardianRec} {es : List Entry} {Q : List Bytes}
    (C : Commits H g es Q) (apart : ∀ e ∈ es, ∀ f ∈ es, e.seedHash = f.seedHash → e.tag = f.tag)
    {lane lane' : Nat} {r r' : Release} (h : releaseOk H g lane r = true) (h' : releaseOk H g lane' r' = true)
    (seed : r.seed = r'.seed) :
    lane = lane' ∨ Broken H (releaseAsks H g lane r ++ (releaseAsks H g lane' r' ++ Q)) := by
  rcases release_sound hH C h with ⟨e, he, te, se, -⟩ | bad
  · rcases release_sound hH C h' with ⟨f, hf, tf, sf, -⟩ | bad
    · have := apart e he f hf (by rw [se, sf, seed])
      rw [te, tf] at this
      exact .inl (congrArg Tag.lane this)
    · exact .inr (bad.mono fun x hx => List.mem_append_right _ hx)
  · refine .inr (bad.mono fun x hx => ?_)
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_append_right _ hx)

/-- Rebuild the schedule bottom up, recording precisely the internal
queries, including the duplicated last child at odd widths. -/
def scheduleTree (H : Bytes → Nat) : Nat → List Nat → Option (Nat × List Bytes)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [r] => some (r, [])
  | fuel + 1, a :: b :: xs =>
    let level := pairs (a :: b :: xs)
    (scheduleTree H fuel (level.map H)).map fun t => (t.1, level ++ t.2)

theorem scheduleTree_sound {H : Bytes → Nat} {fuel : Nat} {xs : List Nat} {r : Nat} {Q : List Bytes}
    (ok : scheduleTree H fuel xs = some (r, Q)) : Tree H xs r Q := by
  induction fuel generalizing xs r Q with
  | zero => cases ok
  | succ fuel ih =>
    match xs with
    | [] => cases ok
    | [x] =>
      simp only [scheduleTree, Option.some.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, rfl⟩ := ok
      exact .root _
    | a :: b :: ys =>
      rw [scheduleTree] at ok
      obtain ⟨⟨z, rest⟩, up, eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      exact .level (by simp) (ih up)

/-- Admit a schedule against an installed record and return its hash log.
The leaf count suffices as fuel since each nonsingleton level shrinks. -/
def checkSchedule (H : Bytes → Nat) (g : GuardianRec) (es : List Entry) : Option (List Bytes) := do
  if g.count = es.length ∧ ∀ e ∈ es, e.tag.Fits ∧ e.seedHash < word ∧ e.keyHash < word then
    let leaves := es.map (Entry.leaf g.member)
    let (r, qs) ← scheduleTree H es.length (leaves.map H)
    if r = g.root then some (leaves ++ qs) else none
  else none

theorem checkSchedule_commits {H : Bytes → Nat} {g : GuardianRec} {es : List Entry} {Q : List Bytes}
    (ok : checkSchedule H g es = some Q) : Commits H g es Q := by
  unfold checkSchedule at ok
  split at ok
  · rename_i checks
    cases e : scheduleTree H es.length ((es.map (Entry.leaf g.member)).map H) with
    | none => simp only [e, Option.bind_eq_bind, Option.bind_none] at ok; cases ok
    | some t =>
      obtain ⟨r, qs⟩ := t
      simp only [e, Option.bind_eq_bind, Option.bind_some] at ok
      split at ok
      · rename_i same
        subst r
        cases ok
        refine ⟨checks.1, checks.2, qs, ?_, rfl⟩
        simpa only [List.map_map, Function.comp_def] using scheduleTree_sound e
      · cases ok
  · cases ok

theorem checked_release {H : Bytes → Nat} (hH : ∀ b, H b < word) {g : GuardianRec}
    {es : List Entry} {Q : List Bytes} {lane : Nat} {r : Release}
    (admit : checkSchedule H g es = some Q) (ok : releaseOk H g lane r = true) :
    (∃ e ∈ es, e.tag = eventOf g lane ∧ e.seedHash = H r.seed ∧ e.keyHash = r.keyHash) ∨
      Broken H (releaseAsks H g lane r ++ Q) :=
  release_sound hH (checkSchedule_commits admit) ok

/-! ## Strings that read back -/

/-- `enc` can be read off the front of a string, for the values `P` allows. The string is of bytes here, and of a ledger's blocks in `PqQuorumWalletBook`. -/
def Reads {A B : Type} (P : A → Prop) (enc : A → List B) : Prop :=
  ∀ a b x y, P a → P b → enc a ++ x = enc b ++ y → a = b ∧ x = y

theorem reads_le (k : Nat) : Reads (· < 256 ^ k) (le k) := fun a b _ _ ha hb h =>
  let ⟨h1, h2⟩ := List.append_inj h (by simp [le_length])
  ⟨le_inj k a b ha hb h1, h2⟩

def encList {A : Type} (enc : A → Bytes) (l : List A) : Bytes := le 8 l.length ++ l.flatMap enc

theorem reads_items {A B : Type} {P : A → Prop} {enc : A → List B} (R : Reads P enc) :
    ∀ (l m : List A) (x y : List B), l.length = m.length → (∀ a ∈ l, P a) → (∀ a ∈ m, P a) →
      l.flatMap enc ++ x = m.flatMap enc ++ y → l = m ∧ x = y
  | [], [], _, _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _, _ => by simp at hl
  | a :: l, b :: m, x, y, hl, ha, hb, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨e, h1⟩ := R a b _ _ (ha a List.mem_cons_self) (hb b List.mem_cons_self) h
    obtain ⟨e', h2⟩ := reads_items R l m x y (by simpa using hl) (fun a q => ha a (List.mem_cons_of_mem _ q))
      (fun a q => hb a (List.mem_cons_of_mem _ q)) h1
    exact ⟨by rw [e, e'], h2⟩

theorem reads_list {A : Type} {P : A → Prop} {enc : A → Bytes} (R : Reads P enc) :
    Reads (fun l => l.length < 256 ^ 8 ∧ ∀ a ∈ l, P a) (encList enc) := fun l m x y hl hm h => by
  simp only [encList, List.append_assoc] at h
  obtain ⟨e, h⟩ := reads_le 8 _ _ _ _ hl.1 hm.1 h
  exact reads_items R l m x y e hl.2 hm.2 h

theorem reads_raw (n : Nat) : Reads (fun b : Bytes => b.length = n) id := fun _ _ _ _ ha hb h =>
  List.append_inj h (ha.trans hb.symm)

/-! ## The machine -/

/-- An account's key. It never changes; the state's keyset does. -/
structure Policy where
  guardians : List GuardianRec
  /-- By their keys' digests, as devices are. -/
  posters : List Bytes
  recovery : Formula
  delay : Nat

structure State where
  /-- Devices by their keys' digests, 50 bytes each. -/
  keyset : Keyset
  keysetEpoch : Nat
  freezeEpoch : Nat
  frozen : Bool
  slots : List Slot
  deriving DecidableEq

def encKeyset (ks : Keyset) : Bytes := le 8 ks.k ++ (le 8 ks.freezeK ++ encList id ks.devices)

def encSlot (x : Slot) : Bytes :=
  le 8 x.count ++ match x.request with
    | none => le 1 0
    | some r => le 1 1 ++ (le 8 r.lane ++ (le 8 r.postedAt ++ encKeyset r.newKeyset))

/-- What a commitment hashes. -/
def State.bytes (s : State) : Bytes :=
  encKeyset s.keyset ++ (le 8 s.keysetEpoch ++ (le 8 s.freezeEpoch ++ (le 1 (if s.frozen then 1 else 0) ++
    encList encSlot s.slots)))

/-- The numbers are of 64 bits, and a device goes by `width` bytes: 50 here, 32 where the wallet is in its account's commitment (`PqQuorumWalletBook`). -/
def KeysetFits (ks : Keyset) (width : Nat := 50) : Prop :=
  ks.k < 256 ^ 8 ∧ ks.freezeK < 256 ^ 8 ∧ ks.devices.length < 256 ^ 8 ∧ ∀ d ∈ ks.devices, d.length = width

instance (ks : Keyset) (width : Nat) : Decidable (KeysetFits ks width) := by unfold KeysetFits; exact inferInstance

def RequestFits (r : Request) (width : Nat := 50) : Prop := r.lane < 256 ^ 8 ∧ r.postedAt < 256 ^ 8 ∧ KeysetFits r.newKeyset width

instance (r : Request) (width : Nat) : Decidable (RequestFits r width) := by unfold RequestFits; exact inferInstance

def SlotFits (x : Slot) (width : Nat := 50) : Prop := x.count < 256 ^ 8 ∧ ∀ r ∈ x.request, RequestFits r width

instance (x : Slot) (width : Nat) : Decidable (SlotFits x width) := by unfold SlotFits; exact inferInstance

def State.Fits (s : State) (width : Nat := 50) : Prop :=
  KeysetFits s.keyset width ∧ s.keysetEpoch < 256 ^ 8 ∧ s.freezeEpoch < 256 ^ 8 ∧ s.slots.length < 256 ^ 8 ∧
    ∀ x ∈ s.slots, SlotFits x width

instance (s : State) (width : Nat) : Decidable (s.Fits width) := by unfold State.Fits; exact inferInstance

theorem reads_keyset : Reads (KeysetFits · 50) encKeyset := fun a b x y ha hb h => by
  cases a; cases b
  simp only [encKeyset, List.append_assoc] at h
  obtain ⟨e1, h⟩ := reads_le 8 _ _ _ _ ha.1 hb.1 h
  obtain ⟨e2, h⟩ := reads_le 8 _ _ _ _ ha.2.1 hb.2.1 h
  obtain ⟨e3, h⟩ := reads_list (reads_raw 50) _ _ _ _ ha.2.2 hb.2.2 h
  simp only at e1 e2 e3
  exact ⟨by rw [e1, e2, e3], h⟩

theorem reads_slot : Reads (SlotFits · 50) encSlot := fun a b x y ha hb h₀ => by
  obtain ⟨c, r⟩ := a
  obtain ⟨d, q⟩ := b
  simp only [encSlot, List.append_assoc] at h₀
  obtain ⟨e, h⟩ := reads_le 8 c d _ _ ha.1 hb.1 h₀
  clear h₀
  subst e
  cases r with
  | none =>
    cases q with
    | none => exact ⟨rfl, (reads_le 1 0 0 _ _ (by decide) (by decide) h).2⟩
    | some q =>
      simp only [List.append_assoc] at h
      exact absurd (reads_le 1 0 1 _ _ (by decide) (by decide) h).1 (by decide)
  | some r =>
    cases q with
    | none =>
      simp only [List.append_assoc] at h
      exact absurd (reads_le 1 1 0 _ _ (by decide) (by decide) h).1 (by decide)
    | some q =>
      obtain ⟨a1, a2, a3⟩ := ha.2 r rfl
      obtain ⟨b1, b2, b3⟩ := hb.2 q rfl
      simp only [List.append_assoc] at h
      obtain ⟨-, h1⟩ := reads_le 1 1 1 _ _ (by decide) (by decide) h
      obtain ⟨e1, h2⟩ := reads_le 8 _ _ _ _ a1 b1 h1
      obtain ⟨e2, h3⟩ := reads_le 8 _ _ _ _ a2 b2 h2
      obtain ⟨e3, h4⟩ := reads_keyset _ _ _ _ a3 b3 h3
      cases r; cases q
      simp only at e1 e2 e3
      exact ⟨by rw [e1, e2, e3], h4⟩

theorem reads_state : Reads (State.Fits · 50) State.bytes := fun a b x y ha hb h => by
  obtain ⟨k, ke, fe, f, sl⟩ := a
  obtain ⟨k', ke', fe', g, sl'⟩ := b
  simp only [State.bytes, List.append_assoc] at h
  obtain ⟨e1, h1⟩ := reads_keyset _ _ _ _ ha.1 hb.1 h
  obtain ⟨e2, h2⟩ := reads_le 8 _ _ _ _ ha.2.1 hb.2.1 h1
  obtain ⟨e3, h3⟩ := reads_le 8 _ _ _ _ ha.2.2.1 hb.2.2.1 h2
  obtain ⟨e4, h4⟩ := reads_le 1 (if f then 1 else 0) (if g then 1 else 0) _ _ (by split <;> decide) (by split <;> decide) h3
  obtain ⟨e5, h5⟩ := reads_list reads_slot _ _ _ _ ha.2.2.2 hb.2.2.2 h4
  have e4 : f = g := by cases f <;> cases g <;> first | rfl | exact absurd e4 (by decide)
  simp only at e1 e2 e3 e5
  exact ⟨by rw [e1, e2, e3, e4, e5], h5⟩

theorem state_bytes_inj {s t : State} (hs : s.Fits) (ht : t.Fits) (h : s.bytes = t.bytes) : s = t :=
  (reads_state s t [] [] hs ht (by rw [h])).1

inductive Move where
  | spend
  | freeze
  | unfreeze
  | rotate (ks : Keyset)
  | cancel
  | post (i : Nat) (ks : Keyset)
  | finish (i : Nat) (rels : List (Nat × Release))

/-- What the machine checks with: signatures (a device's name, the message, the signature), and the guardians' hash. -/
structure Checks where
  sv : Bytes → Bytes → Bytes → Bool
  H : Bytes → Nat

/-- What the receiver of a leg has beside that: the hash of commitments, and what is signed of a leg. -/
structure Ctx extends Checks where
  D : Bytes → Dsig.Digest50
  msg : LegStatement → Bytes

/-- Who signs a move: the devices in force, a poster, or nobody. -/
def signedOk (C : Checks) (P : Policy) (s : State) (m : Bytes) (ap : Approval) : Move → Bool
  | .spend | .unfreeze | .rotate _ | .cancel => quorum C.sv s.keyset m s.keyset.k ap
  | .freeze => quorum C.sv s.keyset m s.keyset.freezeK ap
  | .post i _ =>
    match P.posters[i]? with
    | some pk => quorum C.sv ⟨[pk], 1, 1⟩ m 1 ap
    | none => false
  | .finish _ _ => true

/-- Guardian `i` released the event of `lane`. -/
def releasedAt (C : Checks) (P : Policy) (lane : Nat) (rels : List (Nat × Release)) (i : Nat) : Bool :=
  match P.guardians[i]? with
  | some g => rels.any fun r => r.1 == i && releaseOk C.H g lane r.2
  | none => false

/-- The state after a move at `slot`. -/
def next (C : Checks) (P : Policy) (slot : Nat) (s : State) : Move → Option State
  | .spend => if s.frozen then none else some s
  | .freeze => some { s with freezeEpoch := s.freezeEpoch + 1, frozen := true }
  | .unfreeze => if s.frozen then some { s with frozen := false } else none
  | .rotate ks =>
    if ks.wellFormed then
      some { s with keyset := ks, keysetEpoch := s.keysetEpoch + 1, slots := clearSlots s.slots }
    else none
  | .cancel => some { s with slots := clearSlots s.slots }
  | .post i ks => if ks.wellFormed then some { s with slots := postSlot s.slots i ks slot } else none
  | .finish i rels =>
    match standing s.slots i with
    | some r =>
      if r.postedAt + P.delay ≤ slot ∧
          Formula.eval (releasedAt C P r.lane rels) (slot - r.postedAt) P.recovery = true then
        some { s with keyset := r.newKeyset, keysetEpoch := s.keysetEpoch + 1, slots := clearSlots s.slots }
      else none
    | none => none

def Move.spends : Move → Bool
  | .spend => true
  | _ => false

/-- Whether a leg moves anything. The ledger's form of a leg lists lamports always, also when none move. -/
def moving (ds : DeltaVec) : Bool := ds.any fun x => x.delta != 0#64

/-- **The wallet's step.** At `slot`, a wallet in the state `s` makes the move `m`, `signed` being what is signed of it, and `funds` whether
anything moves: the state after, or nothing where funds move by no spend, or whoever has to sign did not. -/
def makes (C : Checks) (P : Policy) (slot : Nat) (signed : Bytes) (funds : Bool) (s : State) (m : Move) (ap : Approval) : Option State :=
  if (m.spends || !funds) && signedOk C P s signed ap m then next C P slot s m else none

/-- **What the receiver of a leg checks.** -/
def accepts (C : Ctx) (P : Policy) (st : LegStatement) (s : State) (m : Move) (ap : Approval) : Bool :=
  decide (s.Fits ∧ s.slots.length = P.posters.length ∧ C.D s.bytes = st.before) &&
    match makes C.toChecks P st.slot (C.msg st) (moving st.deltas) s m ap with
    | some t => decide (t.Fits ∧ C.D t.bytes = st.after)
    | none => false

section Step
variable {C : Checks} {P : Policy} {slot : Nat} {signed : Bytes} {funds : Bool} {s t : State} {m : Move} {ap : Approval}

theorem makes_some : makes C P slot signed funds s m ap = some t ↔
    (m.spends = true ∨ funds = false) ∧ signedOk C P s signed ap m = true ∧ next C P slot s m = some t := by
  simp only [makes, Option.ite_none_right_eq_some, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', and_assoc]

/-- **What moves is a quorum's to move**: a step that moves anything is a spend, signed by a quorum of the devices in force, of a wallet that
is not frozen, and the state stays as it is. -/
theorem spend_needs_quorum (h : makes C P slot signed funds s m ap = some t) (moves : funds = true) :
    m = .spend ∧ s.frozen = false ∧ quorum C.sv s.keyset signed s.keyset.k ap = true ∧ t = s := by
  obtain ⟨d, g, e⟩ := makes_some.1 h
  have d := d.resolve_right (by simp [moves])
  cases m <;> simp only [Move.spends, Bool.false_eq_true] at d
  simp only [next] at e
  split at e
  · cases e
  · rename_i q; cases e; exact ⟨rfl, by simpa using q, g, rfl⟩

/-- **Who replaces the devices.** A step after which other devices are in force is a rotation their quorum signed; or it finishes the request that
stands in a slot, past its delay, under the formula over releases of that request's own lane, and then it moves nothing and leaves the freeze as
it was. -/
theorem keyset_needs_quorum_or_guardians (h : makes C P slot signed funds s m ap = some t) (other : t.keyset ≠ s.keyset) :
    (∃ ks, m = .rotate ks ∧ quorum C.sv s.keyset signed s.keyset.k ap = true) ∨
      ∃ i rels r, m = .finish i rels ∧ standing s.slots i = some r ∧ r.postedAt + P.delay ≤ slot ∧
        Formula.eval (releasedAt C P r.lane rels) (slot - r.postedAt) P.recovery = true ∧
        t.keyset = r.newKeyset ∧ funds = false ∧ t.frozen = s.frozen ∧ ∀ j, standing t.slots j = none := by
  obtain ⟨d, g, e⟩ := makes_some.1 h
  cases m with
  | rotate ks => exact .inl ⟨ks, rfl, g⟩
  | finish i rels =>
    simp only [next] at e
    split at e
    · rename_i r hr
      split at e
      · rename_i hc
        cases e
        exact .inr ⟨i, rels, r, rfl, hr, hc.1, hc.2, rfl, d.resolve_left (by simp [Move.spends]), rfl,
          standing_clear _⟩
      · cases e
    · cases e
  | spend | unfreeze | post _ _ => simp only [next] at e; split at e <;> cases e; exact absurd rfl other
  | freeze | cancel => cases e; exact absurd rfl other

end Step

section Facts
variable {C : Ctx} {P : Policy} {st : LegStatement} {s : State} {m : Move} {ap : Approval}

theorem accepts_parts (h : accepts C P st s m ap = true) :
    s.Fits ∧ C.D s.bytes = st.before ∧ ∃ t, makes C.toChecks P st.slot (C.msg st) (moving st.deltas) s m ap = some t ∧ t.Fits ∧ C.D t.bytes = st.after := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨f, -, b⟩, n⟩ := h
  split at n
  · rename_i t e
    exact ⟨f, b, t, e, of_decide_eq_true n⟩
  · cases n

/-- **What moves is a quorum's to move**: a leg that moves anything is a spend, signed by a quorum of the
devices in force, of a wallet that is not frozen. -/
theorem funds_need_quorum (h : accepts C P st s m ap = true) (moves : moving st.deltas = true) :
    m = .spend ∧ s.frozen = false ∧ quorum C.sv s.keyset (C.msg st) s.keyset.k ap = true := by
  obtain ⟨-, -, t, e, -⟩ := accepts_parts h
  obtain ⟨a, b, c, -⟩ := spend_needs_quorum e moves
  exact ⟨a, b, c⟩

/-- **Who replaces the devices** (`keyset_needs_quorum_or_guardians`), of a leg. -/
theorem finish_needs_guardians (h : accepts C P st s m ap = true) {t : State}
    (e : next C.toChecks P st.slot s m = some t) (other : t.keyset ≠ s.keyset) :
    (∃ ks, m = .rotate ks ∧ quorum C.sv s.keyset (C.msg st) s.keyset.k ap = true) ∨
      ∃ i rels r, m = .finish i rels ∧ standing s.slots i = some r ∧ r.postedAt + P.delay ≤ st.slot ∧
        Formula.eval (releasedAt C.toChecks P r.lane rels) (st.slot - r.postedAt) P.recovery = true ∧
        t.keyset = r.newKeyset ∧ moving st.deltas = false ∧ t.frozen = s.frozen ∧ ∀ j, standing t.slots j = none := by
  obtain ⟨-, -, t', e', -⟩ := accepts_parts h
  obtain ⟨-, -, n⟩ := makes_some.1 e'
  obtain rfl : t' = t := Option.some.inj (n.symm.trans e)
  exact keyset_needs_quorum_or_guardians e' other

/-- **A recovery can be shown**, by a leg in the ledger's own form, which lists lamports and none of them: when a request stands past its delay and
the releases satisfy the formula, nobody has to sign, and the leg to the state with the requested devices is accepted. -/
theorem a_recovery_can_be_shown {i : Nat} {rels : List (Nat × Release)} {r : Request} (fits : s.Fits) (slots : s.slots.length = P.posters.length)
    (at_ : C.D s.bytes = st.before) (zeros : moving st.deltas = false) (stands : standing s.slots i = some r) (late : r.postedAt + P.delay ≤ st.slot)
    (released : Formula.eval (releasedAt C.toChecks P r.lane rels) (st.slot - r.postedAt) P.recovery = true)
    (then_ : State) (is : then_ = { s with keyset := r.newKeyset, keysetEpoch := s.keysetEpoch + 1, slots := clearSlots s.slots })
    (fits' : then_.Fits) (after : C.D then_.bytes = st.after) : accepts C P st s (.finish i rels) [] = true := by
  have e : makes C.toChecks P st.slot (C.msg st) (moving st.deltas) s (.finish i rels) [] = some then_ :=
    makes_some.2 ⟨.inr zeros, rfl, by simp only [next, stands, late, released, and_self, ite_true, is]⟩
  simp only [accepts, e, fits, slots, at_, fits', after, and_self, decide_true, Bool.and_self]

/-- No move takes the freeze epoch back, and a freeze moves it on. -/
theorem freezeEpoch_grows {slot : Nat} {t : State} (e : next C.toChecks P slot s m = some t) :
    s.freezeEpoch ≤ t.freezeEpoch ∧ (m = .freeze → s.freezeEpoch < t.freezeEpoch) := by
  cases m with
  | finish i rels =>
    simp only [next] at e
    split at e
    · split at e <;> cases e
      exact ⟨Nat.le_refl _, by simp⟩
    · cases e
  | spend | unfreeze | rotate _ | post _ _ =>
    simp only [next] at e; split at e <;> cases e; exact ⟨Nat.le_refl _, by simp⟩
  | freeze => cases e; exact ⟨Nat.le_succ _, fun _ => Nat.lt_succ_self _⟩
  | cancel => cases e; exact ⟨Nat.le_refl _, by simp⟩

/-- **A freeze ends what was signed before it.** One statement is accepted at one state, so a leg accepted
at a state is not accepted at one of a later freeze epoch, or the two states' bytes collide. -/
theorem freeze_revokes {s' : State} {m' : Move} {ap' : Approval} (h : accepts C P st s m ap = true)
    (h' : accepts C P st s' m' ap' = true) (later : s.freezeEpoch < s'.freezeEpoch) :
    Broken C.D [s.bytes, s'.bytes] := by
  obtain ⟨f, b, -⟩ := accepts_parts h
  obtain ⟨f', b', -⟩ := accepts_parts h'
  refine ⟨_, by simp, _, by simp, fun e => ?_, b.trans b'.symm⟩
  rw [state_bytes_inj f f' e] at later
  exact Nat.lt_irrefl _ later

/-- What others post is in nobody's way. -/
theorem post_leaves_others {slot i j : Nat} {ks : Keyset} {t : State} (e : next C.toChecks P slot s (.post j ks) = some t)
    (h : j ≠ i) : standing t.slots i = standing s.slots i ∧ t.keyset = s.keyset := by
  simp only [next] at e
  split at e <;> cases e
  exact ⟨standing_post_other h _ _, rfl⟩

end Facts

/-! ## An account's key is one policy -/

mutual
def encFormula : Formula → Bytes
  | .guardian i => le 1 0 ++ le 8 i
  | .after t => le 1 1 ++ le 8 t
  | .thr k cs => le 1 2 ++ (le 8 k ++ (le 8 cs.length ++ encFormulas cs))

def encFormulas : List Formula → Bytes
  | [] => []
  | c :: cs => encFormula c ++ encFormulas cs
end

mutual
def FormulaFits : Formula → Prop
  | .guardian i => i < 256 ^ 8
  | .after t => t < 256 ^ 8
  | .thr k cs => k < 256 ^ 8 ∧ cs.length < 256 ^ 8 ∧ FormulasFit cs

def FormulasFit : List Formula → Prop
  | [] => True
  | c :: cs => FormulaFits c ∧ FormulasFit cs
end

mutual
theorem reads_formula : ∀ (f g : Formula) (x y : Bytes), FormulaFits f → FormulaFits g →
    encFormula f ++ x = encFormula g ++ y → f = g ∧ x = y
  | .guardian i, .guardian j, x, y, hf, hg, h => by
    simp only [encFormula, List.append_assoc] at h
    obtain ⟨e, h2⟩ := reads_le 8 i j _ _ hf hg (reads_le 1 0 0 _ _ (by decide) (by decide) h).2
    exact ⟨by rw [e], h2⟩
  | .after i, .after j, x, y, hf, hg, h => by
    simp only [encFormula, List.append_assoc] at h
    obtain ⟨e, h2⟩ := reads_le 8 i j _ _ hf hg (reads_le 1 1 1 _ _ (by decide) (by decide) h).2
    exact ⟨by rw [e], h2⟩
  | .thr k cs, .thr l ds, x, y, hf, hg, h => by
    simp only [encFormula, List.append_assoc] at h
    obtain ⟨e, h2⟩ := reads_le 8 k l _ _ hf.1 hg.1 (reads_le 1 2 2 _ _ (by decide) (by decide) h).2
    obtain ⟨en, h3⟩ := reads_le 8 _ _ _ _ hf.2.1 hg.2.1 h2
    obtain ⟨ec, h4⟩ := reads_formulas cs ds x y en hf.2.2 hg.2.2 h3
    exact ⟨by rw [e, ec], h4⟩
  | .guardian _, .after _, _, _, _, _, h | .after _, .guardian _, _, _, _, _, h
  | .guardian _, .thr _ _, _, _, _, _, h | .thr _ _, .guardian _, _, _, _, _, h
  | .after _, .thr _ _, _, _, _, _, h | .thr _ _, .after _, _, _, _, _, h => by
    simp only [encFormula, List.append_assoc] at h
    exact absurd (reads_le 1 _ _ _ _ (by decide) (by decide) h).1 (by decide)

theorem reads_formulas : ∀ (l m : List Formula) (x y : Bytes), l.length = m.length → FormulasFit l → FormulasFit m →
    encFormulas l ++ x = encFormulas m ++ y → l = m ∧ x = y
  | [], [], _, _, _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _, _ => by simp at hl
  | a :: l, b :: m, x, y, hl, ha, hb, h => by
    simp only [encFormulas, List.append_assoc] at h
    obtain ⟨e, h1⟩ := reads_formula a b _ _ ha.1 hb.1 h
    obtain ⟨e', h2⟩ := reads_formulas l m x y (by simpa using hl) ha.2 hb.2 h1
    exact ⟨by rw [e, e'], h2⟩
end

def encGuardian (g : GuardianRec) : Bytes :=
  le 4 g.member ++ (le 8 g.chainId ++ (le 8 g.epoch ++ (le 4 g.count ++ le 32 g.root)))

def GuardianFits (g : GuardianRec) : Prop :=
  g.member < 256 ^ 4 ∧ g.chainId < 256 ^ 8 ∧ g.epoch < 256 ^ 8 ∧ g.count < 256 ^ 4 ∧ g.root < 256 ^ 32

/-- What an account's key hashes. -/
def Policy.bytes (P : Policy) : Bytes :=
  encList encGuardian P.guardians ++ (encList id P.posters ++ (encFormula P.recovery ++ le 8 P.delay))

def Policy.Fits (P : Policy) (width : Nat := 50) : Prop :=
  (P.guardians.length < 256 ^ 8 ∧ ∀ g ∈ P.guardians, GuardianFits g) ∧
    (P.posters.length < 256 ^ 8 ∧ ∀ d ∈ P.posters, d.length = width) ∧ FormulaFits P.recovery ∧ P.delay < 256 ^ 8

theorem reads_guardian : Reads GuardianFits encGuardian := fun a b x y ha hb h => by
  cases a; cases b
  simp only [encGuardian, List.append_assoc] at h
  obtain ⟨e1, h1⟩ := reads_le 4 _ _ _ _ ha.1 hb.1 h
  obtain ⟨e2, h2⟩ := reads_le 8 _ _ _ _ ha.2.1 hb.2.1 h1
  obtain ⟨e3, h3⟩ := reads_le 8 _ _ _ _ ha.2.2.1 hb.2.2.1 h2
  obtain ⟨e4, h4⟩ := reads_le 4 _ _ _ _ ha.2.2.2.1 hb.2.2.2.1 h3
  obtain ⟨e5, h5⟩ := reads_le 32 _ _ _ _ ha.2.2.2.2 hb.2.2.2.2 h4
  simp only at e1 e2 e3 e4 e5
  exact ⟨by rw [e1, e2, e3, e4, e5], h5⟩

/-- Two policies with one key collide in the hash. -/
theorem policy_of_key {D : Bytes → Dsig.Digest50} {P Q : Policy} (hP : P.Fits) (hQ : Q.Fits) (h : D P.bytes = D Q.bytes) :
    P = Q ∨ Broken D [P.bytes, Q.bytes] := by
  rcases same_or_broken (Q := [P.bytes, Q.bytes]) (by simp) (by simp) h with e | bad
  · refine .inl ?_
    cases P; cases Q
    simp only [Policy.bytes] at e
    obtain ⟨e1, h1⟩ := reads_list reads_guardian _ _ _ _ hP.1 hQ.1 e
    obtain ⟨e2, h2⟩ := reads_list (reads_raw 50) _ _ _ _ hP.2.1 hQ.2.1 h1
    obtain ⟨e3, h3⟩ := reads_formula _ _ _ _ hP.2.2.1 hQ.2.2.1 h2
    have e4 := le_inj 8 _ _ hP.2.2.2 hQ.2.2.2 h3
    simp only at e1 e2 e3 e4
    rw [e1, e2, e3, e4]
  · exact .inr bad

/-- Reject a field if reading its emitted bytes changes the value. -/
def exactLE (width n : Nat) : Bool := num (le width n) == n

theorem lt_of_exactLE {width n : Nat} (h : exactLE width n = true) : n < 256 ^ width := by
  have e : num (le width n) = n := beq_iff_eq.mp h
  have b := num_lt (le width n)
  rwa [e, le_length] at b

mutual
def Formula.encodable : Formula → Bool
  | .guardian i | .after i => exactLE 8 i
  | .thr k cs => exactLE 8 k && exactLE 8 cs.length && encodableList cs

def encodableList : List Formula → Bool
  | [] => true
  | f :: fs => Formula.encodable f && encodableList fs
end

mutual
theorem formula_fits_of_encodable : ∀ f, Formula.encodable f = true → FormulaFits f
  | .guardian _, h | .after _, h => lt_of_exactLE h
  | .thr k cs, h => by
    simp only [Formula.encodable, Bool.and_eq_true] at h
    exact ⟨lt_of_exactLE h.1.1, lt_of_exactLE h.1.2, formulas_fit_of_encodable cs h.2⟩

theorem formulas_fit_of_encodable : ∀ fs, encodableList fs = true → FormulasFit fs
  | [], _ => trivial
  | f :: fs, h => by
    simp only [encodableList, Bool.and_eq_true] at h
    exact ⟨formula_fits_of_encodable f h.1, formulas_fit_of_encodable fs h.2⟩
end

/-- Key admission for the 50-byte poster format. Check the length prefixes as well as the
fields, since posters are concatenated without individual delimiters. -/
def Policy.key? (D : Bytes → Dsig.Digest50) (P : Policy) : Option Dsig.Digest50 :=
  let guards := P.guardians.all fun g =>
    exactLE 4 g.member && exactLE 8 g.chainId && exactLE 8 g.epoch && exactLE 4 g.count && exactLE 32 g.root
  if exactLE 8 P.guardians.length && guards && exactLE 8 P.posters.length &&
      P.posters.all (fun d => d.length == 50) && Formula.encodable P.recovery && exactLE 8 P.delay
  then some (D P.bytes) else none

theorem Policy.key?_spec {D : Bytes → Dsig.Digest50} {P : Policy} {key : Dsig.Digest50}
    (h : P.key? D = some key) : P.Fits ∧ D P.bytes = key := by
  unfold Policy.key? at h
  dsimp only at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨ng, gs⟩, np⟩, ps⟩, recov⟩, delay⟩ := ok
    refine ⟨⟨⟨lt_of_exactLE ng, ?_⟩, ⟨lt_of_exactLE np, ps⟩,
      formula_fits_of_encodable _ recov, lt_of_exactLE delay⟩, Option.some.inj h⟩
    intro g hg
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := gs g hg
    exact ⟨lt_of_exactLE a, lt_of_exactLE b, lt_of_exactLE c, lt_of_exactLE d, lt_of_exactLE e⟩
  · cases h

theorem policy_of_admitted_key {D : Bytes → Dsig.Digest50} {P Q : Policy} {key : Dsig.Digest50}
    (p : P.key? D = some key) (q : Q.key? D = some key) : P = Q ∨ Broken D [P.bytes, Q.bytes] := by
  obtain ⟨hp, ep⟩ := Policy.key?_spec p
  obtain ⟨hq, eq⟩ := Policy.key?_spec q
  exact policy_of_key hp hq (ep.trans eq.symm)

/-! ## In the kernel -/

/-- The backend checks legs under the key `K` as `A` says, and gives such an account no other key. The theorems ask it of the proofs that the
action shows (`Backend.shown`). -/
structure Keyed {Pf : Type} (be : Backend Pf) (K : Zkvm.SolanaSquared.Digest) (A : LegStatement → Prop) : Prop where
  leg : ∀ st p, be.leg K st p = true → A st
  handover : ∀ tx k n vk p, be.handover K tx k n vk p = false

/-- The account after a leg that states `st`. -/
def afterLeg (v : VkAccount) (st : LegStatement) : VkAccount :=
  { v with commitment := st.after, nonce := st.nonce + 1,
           port := Zkvm.SolanaSquared.adjust v.port (Zkvm.SolanaSquared.ofDeltas st.deltas) }

/-- Legs `A` allows, one after another, each of the account as the one before left it. -/
inductive Legs (A : LegStatement → Prop) (tx : Zkvm.SolanaSquared.Digest) (slot : Nat) (k : Zkvm.SolanaSquared.Key) :
    VkAccount → VkAccount → Prop where
  | same (v : VkAccount) : Legs A tx slot k v v
  | leg {v w : VkAccount} (st : LegStatement)
      (own : st.tx = tx ∧ st.key = k ∧ v.nonce ≤ st.nonce ∧ st.slot = slot ∧ st.before = v.commitment) (ok : A st)
      (rest : Legs A tx slot k (afterLeg v st) w) : Legs A tx slot k v w

theorem legs_of_updated {Pf : Type} {be : Backend Pf} {K : Zkvm.SolanaSquared.Digest} {A : LegStatement → Prop} (G : Keyed be K A)
    {tx : Zkvm.SolanaSquared.Digest} {slot : Nat} {k : Zkvm.SolanaSquared.Key} {v w : VkAccount}
    (u : Updated be tx slot k v w) (hv : v.vk = K) : Legs A tx slot k v w := by
  induction u with
  | same v => exact .same v
  | leg g key ok _ ih =>
    rw [hv] at ok
    exact .leg _ ⟨rfl, key, Nat.le_add_right _ _, rfl, rfl⟩ (G.leg _ _ ok) (ih hv)

/-- **An account under such a key changes by legs `A` allows and by deposits alone**, whatever the batch does. -/
theorem keyed_account {Pf : Type} {cfg : Config} {be : Backend Pf} {K : Zkvm.SolanaSquared.Digest} {A : LegStatement → Prop}
    {s s' : L2State} {act : Action Pf} (G : Keyed (be.shown cfg s act) K A) (h : Zkvm.SolanaSquared.apply cfg be s act = some s')
    {k : Zkvm.SolanaSquared.Key} {v : VkAccount} (g : Zkvm.SolanaSquared.get k s.accounts = some (.vk v)) (hv : v.vk = K) :
    ∃ w, Zkvm.SolanaSquared.get k s'.accounts = some (.vk w) ∧
      ((∃ tx, Legs A tx s.slot k v w) ∨
        ∃ d, cfg.deposits[s.inbox]? = some d ∧ d.to = k ∧ w = { v with port := Zkvm.SolanaSquared.bump d.asset d.amount v.port }) := by
  obtain ⟨w, gw, -, r⟩ := Zkvm.SolanaSquared.vkAccount_needs_its_key (Zkvm.SolanaSquared.apply_shown.trans h) g
  refine ⟨w, gw, ?_⟩
  rcases r with rfl | ⟨e, -, u⟩ | ⟨vk, _, auth, p, -, u⟩ | d
  · exact .inl ⟨0, .same _⟩
  · exact .inl ⟨e.tx, legs_of_updated G u hv⟩
  · have := u.handover
    rw [hv, G.handover] at this
    cases this
  · exact .inr d

/-- `keyed_account` for a wallet. -/
theorem guarded_account {Pf : Type} {cfg : Config} {be : Backend Pf} {K : Zkvm.SolanaSquared.Digest} {C : Ctx} {P : Policy}
    {s s' : L2State} {act : Action Pf} (G : Keyed (be.shown cfg s act) K fun st => ∃ s m ap, accepts C P st s m ap = true)
    (h : Zkvm.SolanaSquared.apply cfg be s act = some s')
    {k : Zkvm.SolanaSquared.Key} {v : VkAccount} (g : Zkvm.SolanaSquared.get k s.accounts = some (.vk v)) (hv : v.vk = K) :
    ∃ w, Zkvm.SolanaSquared.get k s'.accounts = some (.vk w) ∧
      ((∃ tx, Legs (fun st => ∃ s m ap, accepts C P st s m ap = true) tx s.slot k v w) ∨
        ∃ d, cfg.deposits[s.inbox]? = some d ∧ d.to = k ∧ w = { v with port := Zkvm.SolanaSquared.bump d.asset d.amount v.port }) :=
  keyed_account G h g hv

/-! ## The bytes of Rust

`tests/solana_squared_guarded_wallet.rs` (`bytes_are_leans`) has these strings: the schedule of twelve lanes that
`pqtr_sched::Master` commits as member 3, its release of lane 1, and a wallet under it. -/

section Vectors

private def rustG : GuardianRec := ⟨3, 0xA8, 1, 12, num (hexBytes "6067bf2780ca982eb62812242196f49273bd2ad872a03ef4619d591d1d6b4306")⟩

private def rustR : Release :=
  ⟨3, hexBytes "e254db4b3e0487006b7a584408bb46ecdcd5a1a0a8c9469ca2f445d922aecf96070f440d2b4759c71eb714240eca424d0411dbe2d5f6bc709ce7a7a4cc2e4e47",
    num (hexBytes "a51b17571fba19a4691e2c2f2ed704cb6fb03d3fdc177b84f8585400b48ef7b0"), 1,
    [num (hexBytes "1135d020de23e9720ec86feb875eca19e02e96df036a855fa42d569eae70d497"),
     num (hexBytes "aa2d39ecfa0563e0ba9f1c490afd3a0262f0b7ffd308f8972142af140a38a0fc"),
     num (hexBytes "b51e3113c990e5b181f4ef87b0e55347af086b343e463cb6a2dede063074e63c"),
     num (hexBytes "0a545ab1529ece845b516e7e8c731d35f619001375e9945171ea9eb983692eef")]⟩

private def rustP : Policy :=
  ⟨[rustG], [List.replicate 50 7, List.replicate 50 8], .thr 1 [.guardian 0, .after 9], 4⟩

private def rustS : State :=
  ⟨⟨[List.replicate 50 1, List.replicate 50 2], 2, 1⟩, 0, 0, false, List.replicate 2 ⟨0, none⟩⟩

private def rustC : Checks := ⟨fun _ _ _ => false, keccakNum⟩

private def rustAsked : Option State := next rustC rustP 5 rustS (.post 1 ⟨[List.replicate 50 4], 1, 1⟩)

#guard releaseOk keccakNum rustG 1 rustR
#guard !releaseOk keccakNum rustG 2 rustR
#guard !releaseOk keccakNum rustG 1 { rustR with seed := rustR.seed.set 0 0 }
#guard digest50 "solana-squared.vk.guarded-wallet/v1" [rustP.bytes] ==
  hexBytes "04e67f8eed4c56b8e9bea72a1a117dd70094ea45c8e89a52b006f9ca8ef027f10fe3f01aa8083fd3b56027aed334ac8a3e3e"
#guard digest50 "solana-squared.guarded-wallet/v1" [rustS.bytes] ==
  hexBytes "18d4bfba2f82e776638f89366b4d8add036ec1aade76b5acff59cdb7761420f1b7d294416b54d9bf9db9d1b7936d37c67166"
#guard rustAsked.map (fun s => digest50 "solana-squared.guarded-wallet/v1" [s.bytes]) ==
  some (hexBytes "65f45141f7845df6c0678d1f293182a96a03b40cab43047a217ff8bc35d45aa19bfbb6f2e81a661056f18291fc88401bbe25")
#guard (rustAsked.bind fun s => next rustC rustP 9 s (.finish 1 [(0, rustR)])).map (·.keyset) ==
  some ⟨[List.replicate 50 4], 1, 1⟩

end Vectors

/-! ## Teeth -/

/-- A hash without security, so that only the machine's own checks decide. -/
def toyH (b : Bytes) : Nat := num b % 1000003

def toySeed (i lane : Nat) : Bytes := UInt8.ofNat i :: UInt8.ofNat lane :: List.replicate 62 0

def toyLeaf (i lane : Nat) : Nat := toyH (leafBytes i ⟨0, 1, 1, lane, 0⟩ (toyH (toySeed i lane)) 5)

/-- Guardian `i` commits the events of lanes 0 and 1. -/
def toyG (i : Nat) : GuardianRec := ⟨i, 1, 1, 2, toyH (nodeBytes (toyLeaf i 0) (toyLeaf i 1))⟩

def toyRel (i lane : Nat) : Nat × Release := (i, ⟨i, toySeed i lane, 5, lane, [toyLeaf i (1 - lane)]⟩)

def d50 (n : Nat) : Bytes := UInt8.ofNat n :: List.replicate 49 0

def toyP : Policy := ⟨[toyG 0, toyG 1, toyG 2], [d50 10, d50 11], .thr 2 [.guardian 0, .guardian 1, .guardian 2], 100⟩

def toyC : Checks := ⟨fun _ _ _ => true, toyH⟩

def toyCtx : Ctx := ⟨toyC, fun _ => 0#400, fun _ => []⟩

/-- Poster 1 asked at slot 5 for device 4: lane 1. -/
def asked : State := ⟨⟨[d50 1, d50 2], 2, 1⟩, 0, 0, false, [⟨0, none⟩, ⟨1, some ⟨1, ⟨[d50 4], 1, 1⟩, 5⟩⟩]⟩

theorem recovery_works : (next toyC toyP 105 asked (.finish 1 [toyRel 0 1, toyRel 2 1])).map (·.keyset) =
    some ⟨[d50 4], 1, 1⟩ := by kernel_decide

/-- The leg that ends that recovery, with the zero lamports that the ledger lists: it is taken. With one lamport it is not, and neither is a spend that nobody signed. -/
def toyLeg (n : BitVec 64) : LegStatement := ⟨0#400, 0#400, 0, 105, 0#400, 0#400, [⟨Zkvm.SolanaSquared.native, n⟩]⟩

#tooth tooth_a_recovery_lists_zero : accepts toyCtx toyP (toyLeg 0#64) asked (.finish 1 [toyRel 0 1, toyRel 2 1]) [] = true ∧
    accepts toyCtx toyP (toyLeg 1#64) asked (.finish 1 [toyRel 0 1, toyRel 2 1]) [] = false ∧
    accepts toyCtx toyP (toyLeg 1#64) asked .spend [] = false := by kernel_decide

/-- One guardian of two, or one given twice, is no quorum. -/
#tooth tooth_subquorum : (next toyC toyP 105 asked (.finish 1 [toyRel 0 1])).isNone = true ∧
    (next toyC toyP 105 asked (.finish 1 [toyRel 0 1, toyRel 0 1])).isNone = true := by kernel_decide

/-- True releases of another event, or relabelled as this one's, are none of this one. -/
#tooth tooth_wrong_event : (next toyC toyP 105 asked (.finish 1 [toyRel 0 0, toyRel 2 0])).isNone = true ∧
    (next toyC toyP 105 asked (.finish 1 [(0, { (toyRel 0 0).2 with index := 1 }), toyRel 2 1])).isNone = true := by kernel_decide

/-- Before the delay is over the releases do nothing, and after a cancellation neither. -/
#tooth tooth_early_or_cancelled : (next toyC toyP 104 asked (.finish 1 [toyRel 0 1, toyRel 2 1])).isNone = true ∧
    ((next toyC toyP 105 asked .cancel).bind fun s => next toyC toyP 105 s (.finish 1 [toyRel 0 1, toyRel 2 1])).isNone = true := by
  kernel_decide

/-- After the poster asks again its request has another lane, and the old releases are stale. -/
#tooth tooth_stale_lane : ((next toyC toyP 6 asked (.post 1 ⟨[d50 9], 1, 1⟩)).bind fun s =>
    next toyC toyP 200 s (.finish 1 [toyRel 0 1, toyRel 2 1])).isNone = true := by kernel_decide

#assert_std_axioms keccakNum_lt climb_sound release_sound release_one_event state_bytes_inj policy_of_key spend_needs_quorum keyset_needs_quorum_or_guardians
  funds_need_quorum finish_needs_guardians a_recovery_can_be_shown tooth_a_recovery_lists_zero freezeEpoch_grows freeze_revokes post_leaves_others keyed_account guarded_account recovery_works
  tooth_subquorum tooth_wrong_event tooth_early_or_cancelled tooth_stale_lane

end PanZk.Bushel.GuardedWallet
