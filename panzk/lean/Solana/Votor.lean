-- SPDX-License-Identifier: AGPL-3.0-or-later
import Std
import PanZk.Solana.Account

/-! Votor fast and two-round certificates after warmup. Schedule rows
are the receiver's complete eligible set after protocol filtering and
proof-of-possession checks. The byte boundaries are external: the BLS
reader takes exactly the selected keys and message, the footer reader
opens the certified block, and replay authenticates scheduled changes. -/
namespace Solana.Votor
set_option autoImplicit false

/-- Output of a checked target block's own footer. Digest fields and
compressed keys use unsigned big-endian integers at fixed byte widths. -/
structure Target where
  network : Nat
  version : Nat
  slot : Nat
  block : Nat
  bank : Nat
  last : Nat
  nanos : Nat
  deriving DecidableEq, Repr

structure Voter where
  vote : Nat
  node : Nat
  key : Nat
  stake : Nat
  deriving DecidableEq, Repr

structure Schedule where
  network : Nat
  version : Nat
  width : Nat
  epoch : Nat
  anchor : Nat
  voters : List Voter
  deriving DecidableEq, Repr

/-- Decoded Base2 bitmap, one bit per named rank position, LSB first.
Keys enter a BLS sum once each, never multiplied by their stake. -/
structure Aggregate where
  bits : List Bool
  signature : Nat
  deriving DecidableEq, Repr

structure Certificate where
  slot : Nat
  block : Nat
  notar : Aggregate
  finalize : Option Aggregate
  deriving DecidableEq, Repr

/-- The aggregate signatures a certificate shows: its notarization's, and its finalization's if it
has one. -/
def Certificate.signatures (c : Certificate) : List Nat :=
  c.notar.signature :: c.finalize.toList.map (·.signature)

structure Footer where
  target : Target
  proof : Nat
  deriving DecidableEq, Repr

inductive Vote where
  | notarize (slot block version : Nat)
  | finalize (slot version : Nat)
  deriving DecidableEq, Repr

structure Checks where
  bls : Vote → List Nat → Nat → Bool
  opens : Target → Nat → Bool
  transition : Schedule → Schedule → Bool

open PanZk.Solana (leBytes leBytes_length leBytes_injective)

/-- Agave VotePayloadToSign. A finalize message has no BlockId.
The network and enrollment are external because the final two bytes
are only a shred version. A BlockId is the big-endian reading of its bytes. -/
def Vote.payload : Vote → Option (List UInt8)
  | .notarize s b v =>
    if s < 256^8 ∧ b < 256^32 ∧ v < 256^2 then
      some (1 :: (leBytes 8 s ++ ((leBytes 32 b).reverse ++ leBytes 2 v)))
    else none
  | .finalize s v =>
    if s < 256^8 ∧ v < 256^2 then some (2 :: (leBytes 8 s ++ leBytes 2 v))
    else none

theorem Vote.payload_injective {x y : Vote} {wire : List UInt8}
    (hx : x.payload = some wire) (hy : y.payload = some wire) : x = y := by
  cases x <;> cases y <;> simp only [payload] at hx hy <;>
    split at hx <;> try contradiction
  all_goals split at hy <;> try contradiction
  all_goals
    have eq := Option.some.inj (hx.trans hy.symm)
    simp only [List.cons.injEq] at eq
  · rename_i s b v t c w h k
    obtain ⟨hs, rest⟩ := List.append_inj eq.2 (by simp)
    obtain ⟨hb, hv⟩ := List.append_inj rest (by simp)
    have sEq := leBytes_injective 8 _ _ h.1 k.1 hs
    have bEq := leBytes_injective 32 _ _ h.2.1 k.2.1 (by simpa using congrArg List.reverse hb)
    have vEq := leBytes_injective 2 _ _ h.2.2 k.2.2 hv
    rw [sEq,bEq,vEq]
  · exact False.elim (by have := eq.1; contradiction)
  · exact False.elim (by have := eq.1; contradiction)
  · rename_i s v t w h k
    obtain ⟨hs, hv⟩ := List.append_inj eq.2 (by simp)
    rw [leBytes_injective 8 _ _ h.1 k.1 hs, leBytes_injective 2 _ _ h.2 k.2 hv]

/-- Use the actual wire message as input to the registered verifier. -/
def onWire (reader : List UInt8 → List Nat → Nat → Bool) (m : Vote)
    (keys : List Nat) (signature : Nat) : Bool :=
  (m.payload.map fun bytes => reader bytes keys signature).getD false


/- Agave's order on already filtered, registered, positive rows. The key
integer is the big-endian reading of the 48 compressed bytes. -/
def before (a b : Voter) : Bool :=
  decide (a.stake > b.stake ∨ (a.stake = b.stake ∧ a.key ≤ b.key))

def ranks (s : Schedule) := s.voters.mergeSort before

def weight (vs : List Voter) := (vs.map Voter.stake).sum

def wellFormed (s : Schedule) : Bool :=
  decide (0 < s.width ∧ s.version < 65536 ∧ 0 < s.voters.length ∧
    s.voters.length ≤ 2000 ∧ (s.voters.map Voter.vote).Nodup ∧
    (s.voters.map Voter.node).Nodup ∧ (s.voters.map Voter.key).Nodup ∧
    0 < weight s.voters ∧ weight s.voters < 2^64) &&
  s.voters.all (fun v => decide (0 < v.stake))

theorem ordered (s : Schedule) :
    (ranks s).Pairwise (fun a b => a.stake > b.stake ∨
      (a.stake = b.stake ∧ a.key ≤ b.key)) := by
  have trans : ∀ a b c, before a b = true → before b c = true → before a c = true := by
    intro a b c
    simp only [before, decide_eq_true_eq]
    omega
  have total : ∀ a b, (before a b || before b a) = true := by
    intro a b
    simp only [before, Bool.or_eq_true, decide_eq_true_eq]
    omega
  simpa only [before, decide_eq_true_eq, ranks] using
    List.pairwise_mergeSort trans total s.voters

private theorem weight_perm {a b : List Voter} (h : a.Perm b) : weight a = weight b := by
  unfold weight
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem same_denominator (s : Schedule) : weight (ranks s) = weight s.voters :=
  weight_perm (List.mergeSort_perm _ _)

/-- Base2 missing suffix bits are false. Overlong bitmaps are rejected
before calling the signature checker. -/
def select : List Voter → List Bool → List Voter
  | v :: vs, b :: bs => if b then v :: select vs bs else select vs bs
  | _, _ => []

theorem onlyRanks (vs : List Voter) (bs : List Bool) : (select vs bs).Sublist vs := by
  induction vs generalizing bs with
  | nil => cases bs <;> simp [select]
  | cons v vs ih =>
    cases bs with
    | nil => simp [select]
    | cons b bs =>
      cases b
      · exact (ih bs).cons v
      · exact (ih bs).cons_cons v

theorem unique_keys {s : Schedule} (ok : wellFormed s = true) (bits : List Bool) :
    ((select (ranks s) bits).map Voter.key).Nodup := by
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq] at ok
  apply List.Nodup.sublist ((onlyRanks _ bits).map Voter.key)
  exact ((List.mergeSort_perm s.voters before).map Voter.key).nodup_iff.mpr ok.1.2.2.2.2.2.2.1

def threshold (vs : List Voter) (bits : List Bool) (fifths : Nat) : Bool :=
  decide (bits.length ≤ vs.length ∧ 0 < weight vs ∧
    fifths * weight vs ≤ 5 * weight (select vs bits))

def votes (h : Checks) (vs : List Voter) (msg : Vote) (a : Aggregate) (fraction : Nat) : Bool :=
  threshold vs a.bits fraction && h.bls msg ((select vs a.bits).map Voter.key) a.signature

def quorum (h : Checks) (s : Schedule) (c : Certificate) : Bool :=
  let vs := ranks s
  votes h vs (.notarize c.slot c.block s.version) c.notar (if c.finalize.isSome then 3 else 4) &&
    match c.finalize with
    | none => true
    | some f => votes h vs (.finalize c.slot s.version) f 3

def matchesTarget (s : Schedule) (c : Certificate) (t : Target) : Bool :=
  decide (s.epoch = c.slot / s.width ∧ s.network = t.network ∧ s.version = t.version ∧
    t.slot = c.slot ∧ t.block = c.block)

def verify (h : Checks) (s : Schedule) (c : Certificate) (f : Footer) : Option Target :=
  if wellFormed s && matchesTarget s c f.target && quorum h s c &&
      h.opens f.target f.proof then some f.target else none

/-- Advance only when the host authenticates the new schedule against the
prior state. In particular, inclusion of its signers in a valid aggregate
cannot install a table. -/
def advance (h : Checks) (a b : Schedule) : Bool :=
  decide (b.network = a.network ∧ b.version = a.version ∧ b.width = a.width ∧
    b.epoch = a.epoch + 1) && wellFormed b && h.transition a b

def follow (h : Checks) : Schedule → List Schedule → Option Schedule
  | a, [] => some a
  | a, b :: bs => if advance h a b then follow h b bs else none

def receive (h : Checks) (initial : Schedule) (changes : List Schedule)
    (c : Certificate) (f : Footer) : Option Target := do
  if !(wellFormed initial) then none
  let s ← follow h initial changes
  verify h s c f

/-! ### Stronger checks receive less

`receive` uses its three checks only as conditions to pass, so replacing each by one that implies it
can only remove receipts: what a receiver that checks proofs of the BLS circuits receives, the
receiver that computes `blsVerify` receives too, and what a receiver that is handed one opening
receives, the receiver that asks only for some opening receives too. -/

theorem follow_mono {h h' : Checks}
    (transition : ∀ a b, h.transition a b = true → h'.transition a b = true) :
    ∀ (a : Schedule) (l : List Schedule) {s : Schedule},
      follow h a l = some s → follow h' a l = some s
  | _, [], _, e => e
  | a, b :: bs, s, e => by
    simp only [follow] at e ⊢
    split at e
    · next adv =>
      have adv' : advance h' a b = true := by
        simp only [advance, Bool.and_eq_true] at adv ⊢
        exact ⟨adv.1, transition _ _ adv.2⟩
      simp only [adv', ite_true]
      exact follow_mono transition b bs e
    · exact nomatch e

theorem votes_mono {h h' : Checks}
    (bls : ∀ v keys sig, h.bls v keys sig = true → h'.bls v keys sig = true)
    {vs : List Voter} {msg : Vote} {a : Aggregate} {fraction : Nat}
    (ok : votes h vs msg a fraction = true) : votes h' vs msg a fraction = true := by
  simp only [votes, Bool.and_eq_true] at ok ⊢
  exact ⟨ok.1, bls _ _ _ ok.2⟩

theorem quorum_mono {h h' : Checks}
    (bls : ∀ v keys sig, h.bls v keys sig = true → h'.bls v keys sig = true)
    {s : Schedule} {c : Certificate} (ok : quorum h s c = true) : quorum h' s c = true := by
  simp only [quorum, Bool.and_eq_true] at ok ⊢
  refine ⟨votes_mono bls ok.1, ?_⟩
  have fin := ok.2
  cases hf : c.finalize with
  | none => rfl
  | some f =>
    simp only [hf] at fin ⊢
    exact votes_mono bls fin

theorem receive_mono {h h' : Checks}
    (bls : ∀ v keys sig, h.bls v keys sig = true → h'.bls v keys sig = true)
    (opens : ∀ t proof, h.opens t proof = true → h'.opens t proof = true)
    (transition : ∀ a b, h.transition a b = true → h'.transition a b = true)
    {initial : Schedule} {changes : List Schedule} {c : Certificate} {f : Footer} {t : Target}
    (r : receive h initial changes c f = some t) : receive h' initial changes c f = some t := by
  unfold receive at r ⊢
  cases hw : wellFormed initial <;> cases hs : follow h initial changes <;>
    simp [hw, hs, verify] at r
  obtain ⟨⟨⟨wf, q⟩, o⟩, rt⟩ := r
  subst rt
  simp [follow_mono transition _ _ hs, verify, wf.1, wf.2, quorum_mono bls q, opens _ _ o]


/- Any two notarizations accepted against this very same ranked table
share honest stake under the Votor fault budget. No independence of
rounds or equal weights is presumed. -/
theorem weight_mono {a b : List Voter} (sub : a.Sublist b) :
    weight a ≤ weight b := by
  induction sub with
  | slnil => exact Nat.le_refl 0
  | cons _ _ ih => simp only [weight, List.map_cons, List.sum_cons] at *; omega
  | cons_cons _ _ ih => simp only [weight, List.map_cons, List.sum_cons] at *; omega

/-- Agave compares fractions. The fork computes a whole number of fifths
using UInt64. Bound the intermediate product as well as the denominator
before treating that operation as the same test. This implication assumes
the actual signature has already verified on exactly these selected keys. -/
theorem fork_fifths (vs : List Voter) (bits : List Bool) (minimum : UInt64)
    (length : bits.length ≤ vs.length) (nonzero : 0 < weight vs)
    (fits : 5 * weight vs < 2^64) :
    threshold vs bits minimum.toNat = true ↔
      minimum ≤ (5 : UInt64) * UInt64.ofNat (weight (select vs bits)) /
        UInt64.ofNat (weight vs) := by
  have le := weight_mono (onlyRanks vs bits)
  have x : weight (select vs bits) < 2^64 := by omega
  have y : weight vs < 2^64 := by omega
  have z : 5 * weight (select vs bits) < 2^64 := by omega
  rw [threshold, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_div,
    UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt x, Nat.mod_eq_of_lt y, show (5 : UInt64).toNat = 5 from rfl,
    Nat.mod_eq_of_lt z, Nat.le_div_iff_mul_le nonzero]
  simp [length, nonzero]

/-- If every voter two selections share is faulty, their weights together are at most the
table's plus the faulty weight. -/
theorem cover (bad : Voter → Bool) (vs : List Voter) (p q : List Bool)
    (no : ∀ v ∈ select vs p, v ∈ select vs q → bad v = true) :
    weight (select vs p) + weight (select vs q) ≤ weight vs + weight (vs.filter bad) := by
  induction vs generalizing p q with
  | nil => cases p <;> cases q <;> simp [select, weight]
  | cons v vs ih =>
    have l := weight_mono (onlyRanks (v :: vs) p)
    have r := weight_mono (onlyRanks (v :: vs) q)
    cases p with
    | nil => simp only [select, show weight [] = 0 from rfl]; omega
    | cons a p =>
      cases q with
      | nil => simp only [select, show weight [] = 0 from rfl] at l ⊢; omega
      | cons b q =>
        have tail : ∀ w ∈ select vs p, w ∈ select vs q → bad w = true := by
          intro w hp hq
          apply no
          · cases a <;> simp [select, hp]
          · cases b <;> simp [select, hq]
        have bound := ih p q tail
        have head : a = true → b = true → bad v = true := by
          intro ha hb
          apply no <;> simp [select, ha, hb]
        clear l r no tail ih
        cases a <;> cases b <;> cases hv : bad v <;>
          simp [hv, select, weight] at head bound ⊢ <;> omega

theorem honest_intersection (bad : Voter → Bool) (vs : List Voter) (p q : List Bool)
    (faults : 5 * weight (vs.filter bad) < weight vs)
    (left : 3 * weight vs ≤ 5 * weight (select vs p))
    (right : 3 * weight vs ≤ 5 * weight (select vs q)) :
    ∃ v ∈ select vs p, v ∈ select vs q ∧ bad v = false := by
  apply Classical.byContradiction
  intro denied
  have bound := cover bad vs p q (by
    intro v hp hq
    cases hv : bad v
    · exact False.elim (denied ⟨v, hp, hq, hv⟩)
    · rfl)
  omega

/-- The strict fault bound of `honest_intersection` cannot be relaxed to
`≤`: with bad stake exactly one fifth, two three-fifths selections can
share only bad voters. -/
theorem at_limit :
    ∃ (vs : List Voter) (p q : List Bool) (bad : Voter → Bool),
      5 * weight (vs.filter bad) = weight vs ∧
      3 * weight vs ≤ 5 * weight (select vs p) ∧
      3 * weight vs ≤ 5 * weight (select vs q) ∧
      ∀ v ∈ select vs p, v ∈ select vs q → bad v = true :=
  ⟨[⟨1, 1, 1, 40⟩, ⟨2, 2, 2, 40⟩, ⟨3, 3, 3, 20⟩], [true,false,true], [false,true,true],
    fun v => v.key == 3, by decide⟩

theorem notarized {h : Checks} {s : Schedule} {c : Certificate}
    (ok : quorum h s c = true) :
    3 * weight (ranks s) ≤ 5 * weight (select (ranks s) c.notar.bits) ∧
    h.bls (.notarize c.slot c.block s.version)
      ((select (ranks s) c.notar.bits).map Voter.key) c.notar.signature = true := by
  simp only [quorum, votes, threshold, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨?_, ok.1.2⟩
  have minimum := ok.1.1.2.2
  split at minimum <;> omega

theorem slow_exact {h : Checks} {s : Schedule} {c : Certificate} {f : Aggregate}
    (slow : c.finalize = some f) :
    quorum h s c = true ↔
    votes h (ranks s) (.notarize c.slot c.block s.version) c.notar 3 = true ∧
    votes h (ranks s) (.finalize c.slot s.version) f 3 = true := by
  simp [quorum, slow]


theorem verify_exact {h : Checks} {s : Schedule} {c : Certificate} {f : Footer} {t : Target} :
    verify h s c f = some t ↔
      wellFormed s = true ∧ matchesTarget s c t = true ∧ quorum h s c = true ∧
      h.opens t f.proof = true ∧ f.target = t := by
  by_cases same : f.target = t
  · simp [verify, same, and_assoc]
  · simp [verify, same]

/-- The checker's cryptographic and voting premise, of the aggregate
signatures `shown`. Honest voters cannot be attributed to notarizations of
two different blocks at one slot in this schedule by two of them. It does
not constrain two different histories' signer sets. It combines BLS
unforgeability (an aggregate shown that passes under keys including an
honest voter's means that voter signed) with Alpenglow's voting rule that
an honest voter notarizes one block per slot. Both are consensus
assumptions about the validator set and the signature scheme, legitimate
under the fault budget the theorems also take; Agave and the
lean-Solana-client check the signatures, and nothing here discharges it.

It is said of the aggregates shown because of every aggregate it would be
false: a BLS aggregate that passes exists for every message and every list
of keys, whether or not their holders signed. -/
def HonestVotes (h : Checks) (s : Schedule) (bad : Voter → Bool) (shown : List Nat) : Prop :=
  ∀ slot x y a b sigA sigB v, sigA ∈ shown → sigB ∈ shown → v ∈ ranks s → bad v = false →
    v.key ∈ a → v.key ∈ b →
    h.bls (.notarize slot x s.version) a sigA = true →
    h.bls (.notarize slot y s.version) b sigB = true → x = y

/-- A successful block opening determines its bank, tick and time: the
footer proof the host checks is binding. It rests on the collision
resistance of the hashes inside `h.opens`, which the host implements. -/
def Binding (h : Checks) : Prop :=
  ∀ a b proofA proofB, h.opens a proofA = true → h.opens b proofB = true →
    a.network = b.network → a.version = b.version → a.slot = b.slot →
    a.block = b.block → a = b

theorem unique_target_given_honest {h : Checks} {s : Schedule} {bad : Voter → Bool}
    {c d : Certificate} {f g : Footer} {x y : Target}
    (left : verify h s c f = some x) (right : verify h s d g = some y)
    (atSlot : x.slot = y.slot)
    (faults : 5 * weight ((ranks s).filter bad) < weight (ranks s))
    (honest : HonestVotes h s bad (c.signatures ++ d.signatures)) (binding : Binding h) : x = y := by
  obtain ⟨_, lx, lq, lo, _⟩ := verify_exact.mp left
  obtain ⟨_, rx, rq, ro, _⟩ := verify_exact.mp right
  simp only [matchesTarget, decide_eq_true_eq] at lx rx
  obtain ⟨lh, ls⟩ := notarized lq
  obtain ⟨rh, rs⟩ := notarized rq
  obtain ⟨v, l, r, good⟩ := honest_intersection bad _ _ _ faults lh rh
  have same := lx.2.2.2.1.symm.trans (atSlot.trans rx.2.2.2.1)
  rw [← same] at rs
  have eq := honest _ _ _ _ _ _ _ v (List.mem_append_left _ (List.mem_cons_self ..))
    (List.mem_append_right _ (List.mem_cons_self ..)) ((onlyRanks _ _).subset l) good
    (List.mem_map_of_mem l) (List.mem_map_of_mem r) ls rs
  exact binding _ _ _ _ lo ro (lx.2.1.symm.trans rx.2.1)
    (lx.2.2.1.symm.trans rx.2.2.1) atSlot (lx.2.2.2.2.trans (eq.trans rx.2.2.2.2.symm))

/-- An externally authenticated transition for every adjacent pair.
The checkpoint itself must be held independently by the receiver. -/
inductive Chain (h : Checks) : Schedule → List Schedule → Schedule → Prop
  | start (a) : Chain h a [] a
  | step {a b rest last} (checked : advance h a b = true)
      (tail : Chain h b rest last) : Chain h a (b :: rest) last

theorem follow_exact {h : Checks} {a b : Schedule} {changes : List Schedule} :
    follow h a changes = some b ↔ Chain h a changes b := by
  induction changes generalizing a with
  | nil =>
    constructor
    · intro found
      have : a = b := Option.some.inj found
      subst b; exact .start a
    · intro c
      cases c; rfl
  | cons first rest ih =>
    constructor
    · intro found
      unfold follow at found
      split at found
      · next passed => exact .step passed (ih.mp found)
      · contradiction
    · intro c
      cases c with
      | step checked tail => simp only [follow, checked, ite_true, ih.mpr tail]

theorem Chain.endpoints {h : Checks} {a b : Schedule} {changes : List Schedule}
    (path : Chain h a changes b) :
    b.network = a.network ∧ b.version = a.version ∧ b.width = a.width ∧
    b.epoch = a.epoch + changes.length := by
  induction path with
  | start => simp
  | step checked _ ih =>
    simp only [advance, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨hn, hv, hw, he⟩, _⟩, _⟩ := checked
    simp only [List.length_cons]
    obtain ⟨n,v,w,e⟩ := ih
    exact ⟨n.trans hn, v.trans hv, w.trans hw, by omega⟩

theorem Chain.authenticated {h : Checks} {a b : Schedule} {changes : List Schedule}
    (path : Chain h a changes b) (valid : Schedule → Prop) (start : valid a)
    (preserves : ∀ x y, valid x → h.transition x y = true → valid y) : valid b := by
  induction path with
  | start => exact start
  | step checked _ ih =>
    have authorized := (Bool.and_eq_true _ _).mp checked
    exact ih (preserves _ _ start authorized.2)


theorem receive_exact {h : Checks} {a : Schedule} {changes : List Schedule}
    {c : Certificate} {f : Footer} {t : Target} :
    receive h a changes c f = some t ↔
      wellFormed a = true ∧ ∃ b, Chain h a changes b ∧ verify h b c f = some t := by
  cases first : wellFormed a <;>
    simp [receive, first, Option.bind_eq_some_iff, follow_exact]

theorem receive_sound {h : Checks} {a : Schedule} {changes : List Schedule}
    {c : Certificate} {f : Footer} {t : Target}
    (ok : receive h a changes c f = some t) :
    t.network = a.network ∧ t.version = a.version ∧ t.slot = c.slot ∧
    t.block = c.block ∧ t.slot / a.width = a.epoch + changes.length ∧
    h.opens t f.proof = true ∧ ∃ b, Chain h a changes b ∧
      wellFormed b = true ∧ b.epoch = t.slot / a.width ∧ quorum h b c = true := by
  obtain ⟨_, b, path, hit⟩ := receive_exact.mp ok
  obtain ⟨wb, mt, q, opened, _⟩ := verify_exact.mp hit
  obtain ⟨net, ver, width, epoch⟩ := path.endpoints
  simp only [matchesTarget, decide_eq_true_eq] at mt
  obtain ⟨selected, n, v, slot, block⟩ := mt
  rw [width, ← slot] at selected
  exact ⟨n.symm.trans net, v.symm.trans ver, slot, block, selected.symm.trans epoch,
    opened, b, path, wb, selected, q⟩

theorem future_needs_transition {h : Checks} {a : Schedule} {changes : List Schedule}
    {c : Certificate} {f : Footer} {t : Target}
    (ok : receive h a changes c f = some t) (future : a.epoch < t.slot / a.width) :
    ∃ b rest, changes = b :: rest ∧ b.epoch = a.epoch + 1 ∧ h.transition a b = true := by
  have exactEpoch := (receive_sound ok).2.2.2.2.1
  obtain ⟨_, _, path, _⟩ := receive_exact.mp ok
  cases path with
  | start => simp at exactEpoch; omega
  | step checked _ =>
    simp only [advance, Bool.and_eq_true, decide_eq_true_eq] at checked
    exact ⟨_, _, rfl, checked.1.1.2.2.2, checked.2⟩

/-- The host's schedule transition is functional: from one schedule, at
most one successor is admitted. The host's authentication of scheduled
changes (`h.transition`) discharges it, by replaying the epoch boundary
against the bank; nothing here does. -/
def Canonical (h : Checks) : Prop :=
  ∀ a b c, advance h a b = true → advance h a c = true → b = c

theorem Chain.unique_given_canonical {h : Checks} {a b d : Schedule} {xs ys : List Schedule}
    (canonical : Canonical h) (p : Chain h a xs b) (q : Chain h a ys d)
    (same : xs.length = ys.length) : b = d := by
  induction p generalizing ys d with
  | start =>
    cases q with
    | start => rfl
    | step => simp at same
  | @step a first rest last valid tail ih =>
    cases q with
    | start => simp at same
    | @step _ other _ _ valid' tail' =>
      have : first = other := canonical _ _ _ valid valid'
      subst other
      exact ih tail' (by simpa using same)

/-- Composed uniqueness for arbitrarily many epoch updates. There is no
cross-epoch signer intersection premise. Every transition instead
requires the independently justified canonical schedule for that epoch. -/
theorem unique_received_given_honest {h : Checks} {a : Schedule} {xs ys : List Schedule}
    {c d : Certificate} {f g : Footer} {x y : Target}
    (left : receive h a xs c f = some x) (right : receive h a ys d g = some y)
    (atSlot : x.slot = y.slot) (canonical : Canonical h) (binding : Binding h)
    (discipline : ∀ b, Chain h a xs b → ∃ bad : Voter → Bool,
      5 * weight ((ranks b).filter bad) < weight (ranks b) ∧
        HonestVotes h b bad (c.signatures ++ d.signatures)) :
    x = y := by
  have lx := (receive_sound left).2.2.2.2.1
  have ly := (receive_sound right).2.2.2.2.1
  rw [atSlot] at lx
  have same : xs.length = ys.length := Nat.add_left_cancel (lx.symm.trans ly)
  obtain ⟨_, b, path, xok⟩ := receive_exact.mp left
  obtain ⟨_, e, path', yok⟩ := receive_exact.mp right
  obtain ⟨bad, faults, honest⟩ := discipline b path
  have : b = e := path.unique_given_canonical canonical path' same
  subst e
  exact unique_target_given_honest xok yok atSlot faults honest binding


/-- Decode the single-bit rank bitmap. The bit count is authoritative.
Ignore unused high bits of the last byte as in the fork's named test. -/
def decodeBitmap (n : Nat) (bytes : List UInt8) : Option (List Bool) :=
  match bytes with
  | 0 :: lo :: hi :: payload =>
    let count := lo.toNat + 256 * hi.toNat
    if count ≤ n ∧ payload.length = (count + 7) / 8 then
      let a := payload.toArray
      some ((List.range count).map fun i =>
        (a[i/8]?.getD 0).toNat.testBit (i % 8))
    else none
  | _ => none

theorem bitmap_exact {n : Nat} {lo hi : UInt8} {payload : List UInt8} {bits : List Bool}
    (ok : decodeBitmap n (0 :: lo :: hi :: payload) = some bits) :
    bits.length = lo.toNat + 256 * hi.toNat ∧ bits.length ≤ n ∧
    payload.length = (bits.length + 7) / 8 ∧
    ∀ i, i < bits.length → i / 8 < payload.length ∧
      bits[i]? = some ((payload[i/8]?.getD 0).toNat.testBit (i % 8)) := by
  unfold decodeBitmap at ok
  simp only at ok
  split at ok
  · next h =>
    have eq := Option.some.inj ok
    subst bits
    simp only [List.length_map, List.length_range, List.getElem?_map,
      List.getElem?_toArray]
    refine ⟨trivial, h.1, h.2, ?_⟩
    intro i hi
    constructor
    · omega
    · rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_range]; rfl
  · contradiction

namespace Fixture

/- Two actual three-voter rank distributions from
consensus/research/epoch/quorum/fixture.json. Key names are ordered by
their first compressed byte (all different). The witness here concerns
weight after enrollment, not a signature or snapshot verification. -/
private def table (e a b c : Nat) : Schedule :=
  ⟨1, 50093, 32, e, e,
    [⟨12,2,0xac,b⟩, ⟨13,3,0x96,c⟩, ⟨11,1,0x95,a⟩]⟩

private def old := table 1 50 30 20
private def current := table 2 49 30 21
private def stale := table 2 50 30 20
private def prior := table 0 50 30 20

theorem ranked_tie :
    let tied := ranks (table 1 60 20 20)
    (select tied [true, true]).map Voter.key = [0x95, 0x96] ∧
    (select tied [true, false, true]).map Voter.key = [0x95, 0xac] ∧
    threshold tied [true, false, true] 4 = true := by
  simp [ranks, table, List.mergeSort, before]
  all_goals decide

theorem threshold_boundary :
    decodeBitmap 3 [0,2,0,3] = some [true, true] ∧
    decodeBitmap 3 [0,3,0,5] = some [true, false, true] ∧
    weight (select (ranks old) [true,true]) = 80 ∧
    weight (select (ranks current) [true,true]) = 79 ∧
    threshold (ranks old) [true,true] 4 = true ∧
    threshold (ranks current) [true,true] 4 = false ∧
    threshold (ranks current) [true,true,true] 4 = true := by
  simp [ranks, old, current, table, List.mergeSort, before]
  all_goals decide

/-- Keep exactly the same verified aggregate under both epoch-2 tables.
External observations here are hypotheses, including the verified opening
and the replayed transition. The actual enrollment binds the weights. -/
theorem stale_table (h : Checks) (proof signature block bank last nanos : Nat)
    (bls : h.bls (.notarize 64 block 50093) [0x95,0xac] signature = true)
    (footer : h.opens ⟨1,50093,64,block,bank,last,nanos⟩ proof = true)
    (first : h.transition prior old = true)
    (second : h.transition old current = true)
    (wrong : h.transition old stale = false) :
    let c : Certificate := ⟨64,block,⟨[true,true],signature⟩,none⟩
    let f : Footer := ⟨⟨1,50093,64,block,bank,last,nanos⟩,proof⟩
    verify h stale c f = some f.target ∧
    follow h prior [old,current] = some current ∧
    receive h prior [old,current] c f = none ∧
    receive h prior [old,stale] c f = none ∧
    receive h prior [old] c f = none := by
  have w₀ : wellFormed prior = true := by decide
  have w₁ : wellFormed old = true := by decide
  have w₂ : wellFormed current = true := by decide
  have w₃ : wellFormed stale = true := by decide
  have s : threshold (ranks stale) [true,true] 4 = true := by
    simp [ranks, stale, table, List.mergeSort, before]; decide
  have keys : (select (ranks stale) [true,true]).map Voter.key = [0x95,0xac] := by
    simp [ranks, stale, table, List.mergeSort, before]; decide
  have no : threshold (ranks current) [true,true] 4 = false := by
    simp [ranks, current, table, List.mergeSort, before]; decide
  have a : advance h prior old = true := by
    simp [advance, first, w₁]; decide
  have b : advance h old current = true := by
    simp [advance, second, w₂]; decide
  have z : advance h old stale = false := by simp [advance, wrong]
  have same : stale.version = 50093 := rfl
  simp [receive, follow, a,b,z,verify, w₀,w₁,w₂,w₃, quorum, votes, no, s, keys, same,
    bls, footer, matchesTarget]
  simp [old, stale, table]

end Fixture
end Solana.Votor
