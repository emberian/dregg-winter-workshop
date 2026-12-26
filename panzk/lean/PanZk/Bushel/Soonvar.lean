import Dsig.Digest50
import Dsig.Emit.TurboShake
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import PanZk.Bushel.Spec
import PanZk.Bushel.PrefixUmem
import PanZk.Bushel.CapTpVatMesh

/-!
# `PanZk.Bushel.Soonvar` — promises with constraints, and standing triggers

A `Soonvar` is a value that another turn will supply, under constraints fixed when it is allocated. `SoonTable`
holds them.

* **The header.** `SoonPortHeader` commits the identifier, the mode, the constraint book, the full membrane root,
  the open and expiry eras, and the digests of a stapled value and of the lattice bound, in one
  `DRGLINK/BUS/v1` port. Two ports with one commitment have equal payloads and salts, or give a collision
  (`soonPortHeader_binding_or_collision`). Both Lean (`SoonPortHeader.payload`) and Rust
  (`panzk_zkvm::soonvar::SoonPortHeader::payload_words`) fold the exact same 24 canonical 64-bit words through
  the 12-round `TurboSHAKE256` one-block sponge `ts12` (`Soonvar.Kat`).
* **Pipelining (`PipelineMode`).** An unresolved `Soonvar` may be an argument of a call or its target; membranes and
  causal dependencies carry over.
* **Constraints.** The kinds are (i) a predicate given by a `SemVmBook`; (ii) a provenance pin; (iii) a causal cone and a window
  `[openEra, expiryEra]`; (iv) a stapled value note; (v) a veiled policy digest; (vi) conservation across
  `Soonvar`s, or a one-of-`K` race; (vii) `@confluent` narrowing of an interval (`IntervalBound.join`, a
  semilattice), which breaks the promise as unsatisfiable when the intersection is empty. `SoonTable.resolve` checks the interval
  itself and breaks the losers of a race. For the other kinds it takes the caller's verdict, `predicateOk`: this
  model does not say how the caller reaches it.
* **Resolution.** A live identifier is not allocated twice, a value must name the exact `(soonId, header)`, every
  dependency must have resolved first (`resolve_requires_dependencies`), and each settles once (`settledIds`). Expiry breaks the `Soonvar`s that depend on an expired one
  (`.upstreamBroken cause`).
* **Triggers.** A `ReactiveTrigger` on an `EventStream` fires for every `seq > cursorSeq`;
  `SlidingReactionBitmap512` refuses replays.
-/

namespace PanZk.Bushel.Soonvar

open PanZk.Bushel
open PanZk.Bushel.PrefixUmem
open PanZk.Bushel.CapTpVatMesh (MembraneId MembraneRegistry mergeMembranes)

set_option autoImplicit false

/-! ## 1. Canonical `DRGLINK/BUS/v1` `SoonPortHeader` & Collision-or-Binding -/

/-- Canonical `DRGLINK/BUS/v1` schema ID for `Soonvar` ports (`"SOONVR01"` LE). -/
def schemaSoonvarPortV1 : BitVec 64 := 0x313052564E4F4F53#64

/-- Domain separator for `SoonPortHeader` payload hashing (`"SOONHDR1"` LE). -/
def domSoonHeader : BitVec 64 := 0x315244484E4F4F53#64

/-- Domain separator for full 256-bit membrane-stack root (`"SOONMEM1"` LE). -/
def domSoonMembraneRoot : BitVec 64 := 0x314D454D4E4F4F53#64

/-- Unique `Soonvar` identifier (monotonically allocated, never overwritten). -/
abbrev SoonId := BitVec 64

/-- Whether a pipelined call uses a `Soonvar` as an argument or as the callee target capability. -/
inductive PipelineMode where
  | arg
  | calleeTarget
  deriving DecidableEq, Repr

def PipelineMode.tag : PipelineMode → BitVec 64
  | .arg => 0#64
  | .calleeTarget => 1#64

/-- Canonical 48-byte-committed `DRGLINK/BUS/v1` `SoonPortHeader` binding every security-relevant
field of a `Soonvar` inside its verified statement (full 256-bit `fullMembraneRoot`, never
64-bit truncated). -/
structure SoonPortHeader where
  soonId : SoonId
  mode : PipelineMode
  constraintBookVk : Digest50
  fullMembraneRoot : Hash256
  openEra : BitVec 64
  expiryEra : BitVec 64
  stapledValueDigest : Hash256
  latticeBoundDigest : Hash256
  deriving DecidableEq, Repr

/-- Split a 50-byte `Digest50` into 7 little-endian 64-bit words. -/
private def d50Words (d : Digest50) : List (BitVec 64) :=
  (List.range 7).map fun k => BitVec.ofNat 64 (d.toNat / (2 ^ (64 * k)))

/-- Sponge-absorb a finite list of 64-bit words 4 words at a time. A tail of one, two or three words is padded with
zeros and its count; a list whose length is a multiple of four gets no closing block. The fold by itself does not
separate lengths: `[w]` and `[w, 0, 0, 1]` give one digest from one accumulator (`Kat`, the unframed guard). It is
private for that reason, and each caller here fixes the length: `SoonPortHeader.payload` always folds 24 words
(`SoonPortHeader.canonicalWords_length`), and `membraneStackRoot` puts the length in the first accumulator. -/
private def spongeFoldWords (H : Sponge64) (acc : Hash256) : List (BitVec 64) → Hash256
  | [] => acc
  | [w0] => H (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, w0, 0#64, 0#64, 1#64)
  | [w0, w1] => H (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, w0, w1, 0#64, 2#64)
  | [w0, w1, w2] => H (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, w0, w1, w2, 3#64)
  | w0 :: w1 :: w2 :: w3 :: rest =>
    spongeFoldWords H (H (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, w0, w1, w2, w3)) rest

/-- Full 256-bit canonical commitment over a transitive `List MembraneId` (zero 64-bit truncation). The length of
the stack is the second word of the first accumulator, so stacks of different lengths start from different
accumulators. The root of the empty stack is that accumulator itself, `(domSoonMembraneRoot, 0, 0, 0)`. -/
def membraneStackRoot (H : Sponge64) (ms : List MembraneId) : Hash256 :=
  spongeFoldWords H (domSoonMembraneRoot, BitVec.ofNat 64 ms.length, 0#64, 0#64)
    (ms.map fun m => BitVec.ofNat 64 m)

/-- The words of a `SoonPortHeader`, every field included. -/
def SoonPortHeader.canonicalWords (hdr : SoonPortHeader) : List (BitVec 64) :=
  [ domSoonHeader, hdr.soonId, hdr.mode.tag, hdr.openEra, hdr.expiryEra
  , hdr.fullMembraneRoot.1, hdr.fullMembraneRoot.2.1, hdr.fullMembraneRoot.2.2.1, hdr.fullMembraneRoot.2.2.2
  , hdr.stapledValueDigest.1, hdr.stapledValueDigest.2.1, hdr.stapledValueDigest.2.2.1, hdr.stapledValueDigest.2.2.2
  , hdr.latticeBoundDigest.1, hdr.latticeBoundDigest.2.1, hdr.latticeBoundDigest.2.2.1, hdr.latticeBoundDigest.2.2.2 ]
  ++ d50Words hdr.constraintBookVk

/-- Every header has 24 canonical words, so `SoonPortHeader.payload` folds exactly six full blocks. -/
theorem SoonPortHeader.canonicalWords_length (hdr : SoonPortHeader) : hdr.canonicalWords.length = 24 := by
  simp [SoonPortHeader.canonicalWords, d50Words]

/-- 256-bit payload of a `SoonPortHeader`: its 24 canonical 64-bit words folded through the one-block sponge `H`,
matching Rust `panzk_zkvm::soonvar::SoonPortHeader::payload_words` word-for-word on `ts12`. -/
def SoonPortHeader.payload (H : Sponge64) (hdr : SoonPortHeader) : Hash256 :=
  spongeFoldWords H (domSoonHeader, schemaSoonvarPortV1, 0#64, 0#64) hdr.canonicalWords

/-- Canonical `DrgLinkPort` (`256b / 384b Digest48 / 400b Digest50`) for a `SoonPortHeader`. -/
def SoonPortHeader.toDrgLinkPort (H : Sponge64) (dir : DrgLinkPortDir)
    (hdr : SoonPortHeader) (salt : Hash256) : DrgLinkPort :=
  DrgLinkPort.mkCanonical H dir schemaSoonvarPortV1 (hdr.payload H) salt

/-- Two `SoonPortHeader`s with the same 48-byte `DRGLINK/BUS/v1` commitment have the same payload and salt, or
two of the sponge blocks hashed for the commitments collide. -/
theorem soonPortHeader_binding_or_collision (H : Sponge64)
    (h₁ h₂ : SoonPortHeader) (s₁ s₂ : Hash256)
    (hEq : (h₁.toDrgLinkPort H .exportPort s₁).commit48 =
           (h₂.toDrgLinkPort H .exportPort s₂).commit48) :
    CollisionAmong H
      (fun b => b ∈ drglinkBusCommit48Blocks H schemaSoonvarPortV1 (h₁.payload H) s₁ ∨
                b ∈ drglinkBusCommit48Blocks H schemaSoonvarPortV1 (h₂.payload H) s₂) ∨
      (h₁.payload H = h₂.payload H ∧ s₁ = s₂) := by
  rcases drglinkBusCommit48_or_collision H
    schemaSoonvarPortV1 schemaSoonvarPortV1 (h₁.payload H) s₁ (h₂.payload H) s₂ hEq with hCol | ⟨_, hp, hs⟩
  · exact Or.inl hCol
  · exact Or.inr ⟨hp, hs⟩

/-! ## 2. `@confluent` Monotonic Lattice Narrowing (`LVar` Interval Semilattice) & 7 Constraint Modes -/

/-- Closed integer interval `[lo, hi]` with top `unbounded` and bottom `empty` (`Unsatisfiable`)
for `@confluent` monotonic `Soonvar` narrowing (`LVar`). -/
inductive IntervalBound where
  | unbounded
  | range (lo hi : Int) (hValid : lo ≤ hi)
  | empty
  deriving DecidableEq, Repr

namespace IntervalBound

/-- Canonical constructor collapsing `hi < lo` directly to `.empty` (`BrokenReason.unsatisfiable`). -/
def mkRange (lo hi : Int) : IntervalBound :=
  if h : lo ≤ hi then .range lo hi h else .empty

/-- Monotonic lattice join `⊔` (intersection of admissible values = union of constraints). -/
def join : IntervalBound → IntervalBound → IntervalBound
  | .unbounded, b => b
  | a, .unbounded => a
  | .empty, _ => .empty
  | _, .empty => .empty
  | .range l1 h1 _, .range l2 h2 _ => mkRange (max l1 l2) (min h1 h2)

/-- Whether an integer value `x` lies inside the narrowed interval. -/
def contains (x : Int) : IntervalBound → Bool
  | .unbounded => true
  | .empty => false
  | .range lo hi _ => decide (lo ≤ x ∧ x ≤ hi)

/-- Whether the interval guarantees every possible resolution satisfies `thr ≤ x`
(enabling early downstream guard firing before full resolution). -/
def triggersLowerGuard (thr : Int) : IntervalBound → Bool
  | .unbounded => false
  | .empty => false
  | .range lo _ _ => decide (thr ≤ lo)

/-- I-Confluence Law 1 (Commutativity): `a ⊔ b = b ⊔ a`. -/
theorem join_comm (a b : IntervalBound) : join a b = join b a := by
  cases a <;> cases b <;> simp [join, mkRange]
  rename_i l1 h1 _ l2 h2 _
  have hmax : max l1 l2 = max l2 l1 := Int.max_comm l1 l2
  have hmin : min h1 h2 = min h2 h1 := Int.min_comm h1 h2
  simp [hmax, hmin]

/-- I-Confluence Law 2 (Idempotence): `a ⊔ a = a`. -/
theorem join_idem (a : IntervalBound) : join a a = a := by
  cases a with
  | unbounded => rfl
  | empty => rfl
  | range l h hle =>
    simp [join, mkRange, hle]

private theorem join_empty_left (x : IntervalBound) : join .empty x = .empty := by
  cases x <;> rfl

private theorem join_empty_right (x : IntervalBound) : join x .empty = .empty := by
  cases x <;> rfl

private theorem join_unbounded_right (x : IntervalBound) : join x .unbounded = x := by
  cases x <;> rfl

/-- I-Confluence Law 3 (Associativity): `(a ⊔ b) ⊔ c = a ⊔ (b ⊔ c)`. -/
theorem join_assoc (a b c : IntervalBound) : join (join a b) c = join a (join b c) := by
  cases a with
  | unbounded => rfl
  | empty => simp [join_empty_left]
  | range l1 h1 hv1 =>
    cases b with
    | unbounded => rfl
    | empty => simp [join_empty_left, join_empty_right]
    | range l2 h2 hv2 =>
        cases c with
        | unbounded =>
          change join (mkRange (max l1 l2) (min h1 h2)) .unbounded = mkRange (max l1 l2) (min h1 h2)
          exact join_unbounded_right _
        | empty =>
          change join (mkRange (max l1 l2) (min h1 h2)) .empty = .empty
          exact join_empty_right _
        | range l3 h3 hv3 =>
          change join (mkRange (max l1 l2) (min h1 h2)) (.range l3 h3 hv3) =
                 join (.range l1 h1 hv1) (mkRange (max l2 l3) (min h2 h3))
          unfold mkRange
          by_cases h12 : max l1 l2 ≤ min h1 h2 <;>
          by_cases h23 : max l2 l3 ≤ min h2 h3
          · simp only [h12, h23, ↓reduceDIte, join, mkRange]
            have hmax : max (max l1 l2) l3 = max l1 (max l2 l3) := Int.max_assoc l1 l2 l3
            have hmin : min (min h1 h2) h3 = min h1 (min h2 h3) := Int.min_assoc h1 h2 h3
            rw [hmax, hmin]
          · simp only [h12, h23, ↓reduceDIte, join, mkRange]
            have hNot : ¬ (max (max l1 l2) l3 ≤ min (min h1 h2) h3) := by omega
            simp only [hNot, ↓reduceDIte]
          · simp only [h12, h23, ↓reduceDIte, join, mkRange]
            have hNot : ¬ (max l1 (max l2 l3) ≤ min h1 (min h2 h3)) := by omega
            simp only [hNot, ↓reduceDIte]
          · simp only [h12, h23, ↓reduceDIte, join]

/-- Early Threshold Guard Monotonicity: once a narrowing step makes `thr ≤ lo`, any further
satisfiable narrowing `a ⊔ b ≠ .empty` preserves `triggersLowerGuard thr = true`. -/
theorem join_preserves_lowerGuard {a b : IntervalBound} {thr : Int}
    (hTrig : a.triggersLowerGuard thr = true) (hSat : join a b ≠ .empty) :
    (join a b).triggersLowerGuard thr = true := by
  cases a with
  | unbounded => simp [triggersLowerGuard] at hTrig
  | empty => simp [triggersLowerGuard] at hTrig
  | range l1 h1 hv1 =>
    cases b with
    | unbounded => simpa [join] using hTrig
    | empty => exact absurd rfl hSat
    | range l2 h2 hv2 =>
      simp only [triggersLowerGuard, decide_eq_true_eq] at hTrig
      unfold join mkRange at hSat ⊢
      split at hSat
      · rename_i hle
        simp only [hle, ↓reduceDIte, triggersLowerGuard, decide_eq_true_eq]
        omega
      · exact absurd rfl hSat

/-- Soundness of Early Guard: if `triggersLowerGuard thr b = true`, every `x` contained in `b`
satisfies `thr ≤ x`. -/
theorem triggersLowerGuard_sound {b : IntervalBound} {thr x : Int}
    (hTrig : b.triggersLowerGuard thr = true) (hIn : b.contains x = true) :
    thr ≤ x := by
  cases b with
  | unbounded => simp [triggersLowerGuard] at hTrig
  | empty => simp [triggersLowerGuard] at hTrig
  | range lo hi _ =>
    simp only [triggersLowerGuard, decide_eq_true_eq] at hTrig
    simp only [contains, decide_eq_true_eq] at hIn
    omega

end IntervalBound

/-- Typed failure reason when a `Soonvar` breaks (monotone terminal state). -/
inductive BrokenReason where
  | expired (atEra : BitVec 64)
  | unsatisfiable
  | membraneRevoked (membraneId : MembraneId)
  | upstreamBroken (causeId : SoonId)
  | raceLost (winnerId : SoonId)
  | constraintRefused
  deriving DecidableEq, Repr

/-- All 7 canonical `Soonvar` constraint modes:
(i) `semVmPredicate`, (ii) `provenancePin`, (iii) `lightconeWindow`, (iv) `stapledPool5Bounty`,
(v) `veiledRabePolicy`, (vi) `crossSoonRace`, (vii) `confluentLattice`. -/
inductive SoonConstraint where
  | semVmPredicate (bookVk : Digest50) (predicateSelector : BitVec 64)
  | provenancePin (bookVk : Digest50) (expectedHolder : PrincipalId)
  | lightconeWindow (causalAncestor : Digest48) (openEra expiryEra : BitVec 64)
  | stapledPool5Bounty (pool5PortCommit48 : Digest48) (bountyAmount : BitVec 64)
  | veiledRabePolicy (policyDigest : Hash256)
  | crossSoonRace (raceGroupId : BitVec 64) (peerSoonIds : List SoonId)
  | confluentLattice (initialBound : IntervalBound) (earlyGuardThreshold : Option Int)
  deriving DecidableEq, Repr

/-- Monotone lifecycle state of a `Soonvar`:
`narrowing` → `resolved` (exactly once) OR `broken` (never un-breaks). -/
inductive SoonState where
  | narrowing (bounds : IntervalBound)
  | resolved (value : Int) (portCommit48 : Digest48)
  | broken (reason : BrokenReason)
  deriving DecidableEq, Repr

/-- One live, resolved, or broken `Soonvar` inside a `Lair`'s `SoonTable`. -/
structure SoonEntry where
  soonId : SoonId
  originLair : Nat
  resolverLair : Nat
  mode : PipelineMode
  header : SoonPortHeader
  membranes : List MembraneId
  dependencies : List SoonId
  constraints : List SoonConstraint
  state : SoonState
  deriving DecidableEq, Repr

/-! ## 3. `SoonTable`: Non-Overwriting Allocation, Exact Correlation, 1-of-K Race & Expiry Cascade -/

/-- Canonical `SoonTable` replacing both `CapTpVat.promises` and `IdealVatWorld.PendingHoleMap`:
- `entries`: active/resolved/broken `Soonvar` entries,
- `settledIds`: permanent exactly-once replay/nullifier set (never cleared on expiry),
- `bucketStride`: `ClockWheel` bucket stride for expiry scheduling. -/
structure SoonTable where
  entries : List SoonEntry
  settledIds : List SoonId
  bucketStride : Nat := 64
  deriving DecidableEq, Repr

namespace SoonTable

def empty (stride : Nat := 64) : SoonTable := ⟨[], [], stride⟩

def lookup (tbl : SoonTable) (sid : SoonId) : Option SoonEntry :=
  tbl.entries.find? fun e => e.soonId == sid

def containsId (tbl : SoonTable) (sid : SoonId) : Bool :=
  tbl.entries.any (fun e => e.soonId == sid) || tbl.settledIds.contains sid

/-- Allocate a fresh `Soonvar`. A `soonId` that is in `entries` or in `settledIds` is refused, so nothing is
overwritten. -/
def allocate (tbl : SoonTable) (reg : MembraneRegistry) (entry : SoonEntry) : Option SoonTable :=
  if tbl.containsId entry.soonId then
    none
  else if !(entry.membranes.all fun m => !reg.revoked m) then
    none
  else if entry.header.soonId != entry.soonId then
    none
  else
    match entry.state with
    | .narrowing .empty =>
      some { tbl with entries := { entry with state := .broken .unsatisfiable } :: tbl.entries }
    | .narrowing _ =>
      some { tbl with entries := entry :: tbl.entries }
    | _ => none

/-- `@confluent` monotonic lattice narrowing on `sid`: computes `cur ⊔ delta`; if the intersection
is empty, immediately transitions `sid` to `.broken .unsatisfiable`. -/
def narrow (tbl : SoonTable) (sid : SoonId) (delta : IntervalBound) : Option SoonTable :=
  match tbl.lookup sid with
  | none => none
  | some e =>
    match e.state with
    | .narrowing cur =>
      let joined := IntervalBound.join cur delta
      let nextState :=
        match joined with
        | .empty => .broken .unsatisfiable
        | other => .narrowing other
      let entries' := tbl.entries.map fun x =>
        if x.soonId == sid then { x with state := nextState } else x
      some { tbl with entries := entries' }
    | _ => none

/-- Mark all peer `Soonvar`s in any `crossSoonRace` constraint of `winner` as `.broken (.raceLost winnerId)`
when `winner` settles (enforcing strict 1-of-K race semantics). -/
private def breakRacePeers (winnerId : SoonId) (cs : List SoonConstraint)
    (entries : List SoonEntry) : List SoonEntry :=
  let peers : List SoonId := cs.flatMap fun
    | .crossSoonRace _ ps => ps.filter (fun p => p != winnerId)
    | _ => []
  entries.map fun e =>
    if peers.contains e.soonId then
      match e.state with
      | .narrowing _ => { e with state := .broken (.raceLost winnerId) }
      | _ => e
    else e

/-- Whether `sid` has an entry that settled with a value. -/
def isResolved (tbl : SoonTable) (sid : SoonId) : Bool :=
  match tbl.lookup sid with
  | some e => match e.state with
    | .resolved _ _ => true
    | _ => false
  | none => false

/-- Resolve `sid`, once:
1. `sid ∉ tbl.settledIds`;
2. `e.header = presentedHeader` (exact `SoonPortHeader` correlation — another `Soonvar` sharing a
   port cannot hijack `sid`);
3. Every membrane in `e.membranes` is live in `reg`;
4. `e.header.openEra ≤ nowEra ≤ e.header.expiryEra` (dual lightcone/ClockWheel window);
5. Every `Soonvar` in `e.dependencies` has resolved;
6. `value` satisfies `curBounds.contains value = true`, and `predicateOk = true`: the caller's verdict on the
   constraints this function does not evaluate (predicate, provenance, ancestor, stapled value, policy, sum);
7. Marks `sid` resolved, inserts `sid` into `settledIds`, and cancels any 1-of-K race losers. -/
def resolve (tbl : SoonTable) (reg : MembraneRegistry) (sid : SoonId)
    (presentedHeader : SoonPortHeader) (nowEra : BitVec 64)
    (value : Int) (portCommit48 : Digest48) (predicateOk : Bool) : Option SoonTable :=
  if tbl.settledIds.contains sid then
    none
  else
    match tbl.lookup sid with
    | none => none
    | some e =>
      match e.state with
      | .narrowing bounds =>
        if e.header == presentedHeader &&
            e.membranes.all (fun m => !reg.revoked m) &&
            decide (e.header.openEra.toNat ≤ nowEra.toNat) &&
            decide (nowEra.toNat ≤ e.header.expiryEra.toNat) &&
            e.dependencies.all tbl.isResolved &&
            bounds.contains value &&
            predicateOk then
          let entries1 := tbl.entries.map fun x =>
            if x.soonId == sid then { x with state := .resolved value portCommit48 } else x
          let entries2 := breakRacePeers sid e.constraints entries1
          some { tbl with entries := entries2, settledIds := sid :: tbl.settledIds }
        else
          none
      | _ => none

/-- Single propagation pass: breaks any unresolved `Soonvar` whose `dependencies` contain an already
broken `SoonId` OR whose `membranes` contain a revoked membrane. -/
def propagateBrokenOnce (reg : MembraneRegistry) (entries : List SoonEntry) : List SoonEntry :=
  let brokenIds := entries.filterMap fun e =>
    match e.state with
    | .broken _ => some e.soonId
    | _ => none
  entries.map fun e =>
    match e.state with
    | .narrowing _ =>
      match e.membranes.find? (fun m => reg.revoked m) with
      | some m => { e with state := .broken (.membraneRevoked m) }
      | none =>
        match e.dependencies.find? (fun dep => brokenIds.contains dep) with
        | some cause => { e with state := .broken (.upstreamBroken cause) }
        | none => e
    | _ => e

/-- Iterate `propagateBrokenOnce` `k` times. -/
def propagateBroken (reg : MembraneRegistry) : Nat → List SoonEntry → List SoonEntry
  | 0, entries => entries
  | k + 1, entries => propagateBroken reg k (propagateBrokenOnce reg entries)

/-- The expiry sweep: every unresolved `Soonvar` with `expiryEra < nowEra` breaks as `.expired nowEra`, and then,
in one pass for each entry, those on a revoked membrane or with a broken dependency break too. What is still open
afterwards is `evict_open`; what had settled stays settled, `evict_settled_refused`. -/
def evictExpiredAndCascade (tbl : SoonTable) (reg : MembraneRegistry) (nowEra : BitVec 64) :
    SoonTable :=
  let expiredPass := tbl.entries.map fun e =>
    match e.state with
    | .narrowing _ =>
      if e.header.expiryEra.toNat < nowEra.toNat then
        { e with state := .broken (.expired nowEra) }
      else e
    | _ => e
  { tbl with entries := propagateBroken reg expiredPass.length expiredPass }

/-- A resolution is accepted only after every dependency has resolved, so a call pipelined on a promise cannot
settle before the promise does, whether or not the expiry cascade has run. -/
theorem resolve_requires_dependencies {tbl tbl' : SoonTable} {reg : MembraneRegistry}
    {sid : SoonId} {hdr : SoonPortHeader} {now : BitVec 64} {v : Int} {c : Digest48} {p : Bool}
    (h : tbl.resolve reg sid hdr now v c p = some tbl') :
    ∃ e, tbl.lookup sid = some e ∧ ∀ dep ∈ e.dependencies, tbl.isResolved dep = true := by
  unfold resolve at h
  split at h
  · cases h
  · cases hl : tbl.lookup sid with
    | none => simp [hl] at h
    | some e =>
      refine ⟨e, rfl, ?_⟩
      simp only [hl] at h
      cases hs : e.state with
      | resolved _ _ => simp [hs] at h
      | broken _ => simp [hs] at h
      | narrowing bounds =>
        simp only [hs] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, List.all_eq_true] at hc
          exact hc.1.1.2
        · cases h

/-- Once `resolve` succeeds on `sid`, every later `resolve` on `sid` is refused. -/
theorem resolve_prevents_second_resolve {tbl tbl' : SoonTable} {reg reg2 : MembraneRegistry}
    {sid : SoonId} {hdr hdr2 : SoonPortHeader} {now now2 : BitVec 64}
    {v v2 : Int} {c c2 : Digest48} {p p2 : Bool}
    (h1 : tbl.resolve reg sid hdr now v c p = some tbl') :
    tbl'.resolve reg2 sid hdr2 now2 v2 c2 p2 = none := by
  unfold resolve at h1
  split at h1
  · cases h1
  · cases hl : tbl.lookup sid with
    | none => simp [hl] at h1
    | some e =>
      simp only [hl] at h1
      cases hs : e.state with
      | resolved _ _ => simp [hs] at h1
      | broken _ => simp [hs] at h1
      | narrowing bounds =>
        simp only [hs] at h1
        split at h1
        · cases h1
          simp [resolve]
        · cases h1

private theorem open_of_propagateOnce {reg : MembraneRegistry} {es : List SoonEntry} {e : SoonEntry}
    {b : IntervalBound} (h : e ∈ propagateBrokenOnce reg es) (hb : e.state = .narrowing b) :
    e ∈ es ∧ ∀ m ∈ e.membranes, reg.revoked m = false := by
  unfold propagateBrokenOnce at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  revert hb
  split
  · split
    · intro hb; cases hb
    · next hm =>
      split
      · intro hb; cases hb
      · exact fun _ => ⟨hx, fun m hmem => by simpa using List.find?_eq_none.1 hm m hmem⟩
  · next hs => exact fun hb => absurd hb (hs _)

private theorem open_of_propagate {reg : MembraneRegistry} {e : SoonEntry} {b : IntervalBound}
    (hb : e.state = .narrowing b) : ∀ (k : Nat) (es : List SoonEntry), e ∈ propagateBroken reg k es →
      e ∈ es ∧ (0 < k → ∀ m ∈ e.membranes, reg.revoked m = false)
  | 0, _, h => ⟨h, fun k => absurd k (Nat.lt_irrefl 0)⟩
  | k + 1, es, h =>
    let ⟨h1, h2⟩ := open_of_propagateOnce (open_of_propagate hb k (propagateBrokenOnce reg es) h).1 hb
    ⟨h1, fun _ => h2⟩

/-- **What the expiry sweep leaves open is in time and on live membranes.** An entry still narrowing after the sweep
at `nowEra` is one the table had, has not expired, and rests on no revoked membrane. -/
theorem evict_open {tbl : SoonTable} {reg : MembraneRegistry} {nowEra : BitVec 64} {e : SoonEntry}
    {b : IntervalBound} (h : e ∈ (tbl.evictExpiredAndCascade reg nowEra).entries) (hb : e.state = .narrowing b) :
    e ∈ tbl.entries ∧ nowEra.toNat ≤ e.header.expiryEra.toNat ∧ ∀ m ∈ e.membranes, reg.revoked m = false := by
  unfold evictExpiredAndCascade at h
  obtain ⟨h1, h2⟩ := open_of_propagate hb _ _ h
  have live := h2 (List.length_pos_of_mem h1)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h1
  cases hs : x.state with
  | resolved _ _ => simp [hs] at hb
  | broken _ => simp [hs] at hb
  | narrowing c =>
    simp only [hs] at hb live ⊢
    split at hb
    · cases hb
    · next late =>
      simp only [late, ↓reduceIte] at live ⊢
      exact ⟨hx, Nat.le_of_not_lt late, live⟩

/-- **A settled identifier settles once, whatever expires.** After any sweep, `resolve` refuses it. -/
theorem evict_settled_refused {tbl : SoonTable} {sid : SoonId} (h : sid ∈ tbl.settledIds)
    (reg reg2 : MembraneRegistry) (nowEra now2 : BitVec 64) (hdr : SoonPortHeader) (v : Int) (c : Digest48) (p : Bool) :
    (tbl.evictExpiredAndCascade reg nowEra).resolve reg2 sid hdr now2 v c p = none := by
  simp [resolve, evictExpiredAndCascade, h]

end SoonTable

/-! ## 4. Standing Multi-Fire Reactivity (`EventStream` + `ReactiveTrigger` + `SlidingReactionBitmap512`) -/

/-- One append-only event published to an `EventStream`. -/
structure StreamEvent where
  streamId : BitVec 64
  seq : Nat
  era : BitVec 64
  payload : Hash256
  deriving DecidableEq, Repr

/-- 512-bit sliding deduplication bitmap tracking reacted sequence numbers `[baseSeq, baseSeq + 512)`. -/
structure SlidingReactionBitmap512 where
  baseSeq : Nat
  bits : BitVec 512
  deriving DecidableEq, Repr

namespace SlidingReactionBitmap512

def empty (baseSeq : Nat := 0) : SlidingReactionBitmap512 := ⟨baseSeq, 0#512⟩

/-- Check whether `seq` has already been reacted to (either `< baseSeq` or bit set in window). -/
def isSeen (bm : SlidingReactionBitmap512) (seq : Nat) : Bool :=
  if seq < bm.baseSeq then
    true
  else if seq < bm.baseSeq + 512 then
    bm.bits.getLsbD (seq - bm.baseSeq)
  else
    false

/-- Record `seq` in the sliding 512-bit window, advancing `baseSeq` if `seq ≥ baseSeq + 512`. -/
def markSeen (bm : SlidingReactionBitmap512) (seq : Nat) : SlidingReactionBitmap512 :=
  if seq < bm.baseSeq then
    bm
  else if seq < bm.baseSeq + 512 then
    let offset := seq - bm.baseSeq
    { bm with bits := bm.bits ||| (1#512 <<< offset) }
  else
    let shift := seq - (bm.baseSeq + 511)
    let shifted := if shift ≥ 512 then 0#512 else bm.bits >>> shift
    { baseSeq := bm.baseSeq + shift, bits := shifted ||| (1#512 <<< 511) }

theorem isSeen_markSeen_in_window (bm : SlidingReactionBitmap512) (seq : Nat)
    (hGe : bm.baseSeq ≤ seq) (hLt : seq < bm.baseSeq + 512) :
    (bm.markSeen seq).isSeen seq = true := by
  have hNotLt : ¬ seq < bm.baseSeq := by omega
  simp only [markSeen, isSeen, hNotLt, ↓reduceIte, hLt, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hSub : seq - bm.baseSeq < 512 := by omega
  simp [hSub]

end SlidingReactionBitmap512

/-- Standing multi-fire reactive trigger bound to an append-only `EventStream`:
fires repeatedly for every matching event `seq > cursorSeq` without dying after 1 shot. -/
structure ReactiveTrigger where
  triggerId : BitVec 64
  streamId : BitVec 64
  cursorSeq : Nat
  bitmap : SlidingReactionBitmap512
  filterVk : Digest50
  handlerOp : BitVec 64
  active : Bool
  fireCount : Nat
  deriving DecidableEq, Repr

namespace ReactiveTrigger

/-- Evaluate a standing trigger on `ev`: fires iff `active`, matching `streamId`, `cursorSeq < ev.seq`,
unseen in `bitmap`, and `filterOk = true`. Keeps `active = true` so subsequent events keep firing. -/
def fireOnEvent (trig : ReactiveTrigger) (ev : StreamEvent) (filterOk : Bool) :
    Option ReactiveTrigger :=
  if trig.active && (ev.streamId == trig.streamId) &&
      decide (trig.cursorSeq < ev.seq) && !(trig.bitmap.isSeen ev.seq) && filterOk then
    some { trig with
      cursorSeq := ev.seq
      bitmap := trig.bitmap.markSeen ev.seq
      fireCount := trig.fireCount + 1 }
  else
    none

/-- Standing Multi-Fire Theorem: firing a trigger strictly advances `cursorSeq` and `fireCount`,
keeps `active = true`, and rejects any replay of `ev` (or any earlier `seq ≤ ev.seq`). -/
theorem fireOnEvent_stays_active_and_blocks_replay {t t' : ReactiveTrigger} {ev : StreamEvent}
    {ok ok2 : Bool} (h : t.fireOnEvent ev ok = some t') :
    t'.active = true ∧
    t'.cursorSeq = ev.seq ∧
    t'.fireCount = t.fireCount + 1 ∧
    t'.fireOnEvent ev ok2 = none := by
  unfold fireOnEvent at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    refine ⟨hc.1.1.1.1, rfl, rfl, ?_⟩
    simp [fireOnEvent]
  · cases h

end ReactiveTrigger

/-! ## 5. Inputs that are refused -/

private def sampleHeader (sid openE expE : BitVec 64) (mode : PipelineMode := .arg) :
    SoonPortHeader where
  soonId := sid
  mode := mode
  constraintBookVk := Dsig.Digest50.zero
  fullMembraneRoot := (10#64, 20#64, 30#64, 40#64)
  openEra := openE
  expiryEra := expE
  stapledValueDigest := (0#64, 0#64, 0#64, 0#64)
  latticeBoundDigest := (0#64, 0#64, 0#64, 0#64)

private def dummyC48 : Digest48 := ⟨(1#64, 2#64, 3#64, 4#64), 5#64, 6#64⟩

/-- Allocating a second `Soonvar` under a live `SoonId` is refused. -/
#tooth tooth_duplicate_soon_id_overwrite_refused :
    let reg := MembraneRegistry.empty
    let e1 : SoonEntry :=
      { soonId := 7#64, originLair := 1, resolverLair := 2, mode := .arg
        header := sampleHeader 7#64 0#64 100#64, membranes := []
        dependencies := [], constraints := [], state := .narrowing .unbounded }
    let e2 : SoonEntry :=
      { e1 with header := sampleHeader 7#64 0#64 999#64 }
    ((SoonTable.empty).allocate reg e1).isSome = true ∧
    ((SoonTable.empty).allocate reg e1 >>= fun tbl1 => tbl1.allocate reg e2) = none := by
  decide

/-- A reply carrying another `SoonPortHeader` (a sibling's, or one with a changed mode or window) is refused by
`SoonTable.resolve`. -/
#tooth tooth_wrong_header_cannot_resolve_soonvar :
    let reg := MembraneRegistry.empty
    let e1 : SoonEntry :=
      { soonId := 7#64, originLair := 1, resolverLair := 2, mode := .calleeTarget
        header := sampleHeader 7#64 0#64 100#64 .calleeTarget, membranes := []
        dependencies := [], constraints := [], state := .narrowing .unbounded }
    let wrongHdr := sampleHeader 8#64 0#64 100#64 .calleeTarget
    ((SoonTable.empty).allocate reg e1).isSome = true ∧
    ((SoonTable.empty).allocate reg e1 >>= fun tbl1 =>
      tbl1.resolve reg 7#64 wrongHdr 10#64 42 dummyC48 true) = none := by
  decide

/-- `@confluent` monotonic lattice narrowing `[10, 50] ⊔ [60, 100]` immediately collapses the
`Soonvar` to `.broken .unsatisfiable`, refusing any subsequent resolution. -/
#tooth tooth_empty_interval_narrowing_breaks_unsatisfiable :
    let reg := MembraneRegistry.empty
    let b1 := IntervalBound.mkRange 10 50
    let b2 := IntervalBound.mkRange 60 100
    let e : SoonEntry :=
      { soonId := 11#64, originLair := 1, resolverLair := 2, mode := .arg
        header := sampleHeader 11#64 0#64 100#64, membranes := []
        dependencies := [], constraints := [.confluentLattice b1 (some 25)]
        state := .narrowing b1 }
    let narrowed := (SoonTable.empty).allocate reg e >>= fun t1 => t1.narrow 11#64 b2
    (narrowed >>= fun t2 => (t2.lookup 11#64).map (·.state)) = some (.broken .unsatisfiable) ∧
    (narrowed >>= fun t2 => t2.resolve reg 11#64 e.header 10#64 30 dummyC48 true) = none := by
  decide

/-- When `p1` (`expiryEra = 20`) expires at `nowEra = 25`, `evictExpiredAndCascade` marks both `p1`
(`.expired 25`) AND its callee-target dependent `p2` (`expiryEra = 500`, `.upstreamBroken 1`)
as broken, blocking resolution of `p2`. -/
#tooth tooth_expiry_cascades_across_pipelined_chain :
    let reg := MembraneRegistry.empty
    let p1 : SoonEntry :=
      { soonId := 1#64, originLair := 1, resolverLair := 2, mode := .arg
        header := sampleHeader 1#64 0#64 20#64, membranes := []
        dependencies := [], constraints := [], state := .narrowing .unbounded }
    let p2 : SoonEntry :=
      { soonId := 2#64, originLair := 1, resolverLair := 3, mode := .calleeTarget
        header := sampleHeader 2#64 0#64 500#64 .calleeTarget, membranes := []
        dependencies := [1#64], constraints := [], state := .narrowing .unbounded }
    let tblOpt := (SoonTable.empty).allocate reg p1 >>= fun t1 => t1.allocate reg p2
    let afterOpt := tblOpt.map fun tbl => tbl.evictExpiredAndCascade reg 25#64
    (afterOpt >>= fun t => (t.lookup 1#64).map (·.state)) = some (.broken (.expired 25#64)) ∧
    (afterOpt >>= fun t => (t.lookup 2#64).map (·.state)) = some (.broken (.upstreamBroken 1#64)) ∧
    (afterOpt >>= fun t => t.resolve reg 2#64 p2.header 25#64 99 dummyC48 true) = none := by
  decide

set_option exponentiation.threshold 512 in
/-- `p2` depends on `p1`. While `p1` is open `p2` cannot resolve; after `p1` resolves it can. -/
#tooth tooth_unresolved_dependency_blocks_resolution :
    let reg := MembraneRegistry.empty
    let p1 : SoonEntry :=
      { soonId := 1#64, originLair := 1, resolverLair := 2, mode := .arg
        header := sampleHeader 1#64 0#64 100#64, membranes := []
        dependencies := [], constraints := [], state := .narrowing .unbounded }
    let p2 : SoonEntry :=
      { soonId := 2#64, originLair := 1, resolverLair := 3, mode := .calleeTarget
        header := sampleHeader 2#64 0#64 100#64 .calleeTarget, membranes := []
        dependencies := [1#64], constraints := [], state := .narrowing .unbounded }
    let tblOpt := (SoonTable.empty).allocate reg p1 >>= fun t1 => t1.allocate reg p2
    let after := tblOpt >>= fun t => t.resolve reg 1#64 p1.header 10#64 5 dummyC48 true
    tblOpt.isSome = true ∧
    (tblOpt >>= fun t => t.resolve reg 2#64 p2.header 10#64 7 dummyC48 true) = none ∧
    (after >>= fun t => t.resolve reg 2#64 p2.header 10#64 7 dummyC48 true).isSome = true := by
  decide

set_option exponentiation.threshold 512 in
/-- Revoking membrane `55`, which `p` carries, refuses its resolution. -/
#tooth tooth_revoked_membrane_blocks_soonvar_resolution :
    let reg0 := MembraneRegistry.empty
    let p : SoonEntry :=
      { soonId := 3#64, originLair := 1, resolverLair := 2, mode := .arg
        header := sampleHeader 3#64 0#64 100#64, membranes := [55]
        dependencies := [], constraints := [], state := .narrowing .unbounded }
    let regRev := CapTpVatMesh.revokeMembrane reg0 55
    ((SoonTable.empty).allocate reg0 p).isSome = true ∧
    ((SoonTable.empty).allocate reg0 p >>= fun tbl =>
      tbl.resolve regRev 3#64 p.header 10#64 7 dummyC48 true) = none := by
  decide

/-- A standing `ReactiveTrigger` fires on `seq = 1` and `seq = 2` (staying active), then refuses replay of `seq = 1` or `seq = 2`. -/
#tooth tooth_standing_trigger_multifire_and_replay_refusal :
    let trig0 : ReactiveTrigger :=
      { triggerId := 1#64, streamId := 99#64, cursorSeq := 0
        bitmap := SlidingReactionBitmap512.empty 0
        filterVk := Dsig.Digest50.zero, handlerOp := 1#64, active := true, fireCount := 0 }
    let ev1 : StreamEvent := ⟨99#64, 1, 10#64, (1#64, 0#64, 0#64, 0#64)⟩
    let ev2 : StreamEvent := ⟨99#64, 2, 11#64, (2#64, 0#64, 0#64, 0#64)⟩
    let t2Opt := trig0.fireOnEvent ev1 true >>= fun t1 => t1.fireOnEvent ev2 true
    t2Opt.map (fun t => (t.active, t.fireCount)) = some (true, 2) ∧
    (t2Opt >>= fun t2 => t2.fireOnEvent ev1 true) = none ∧
    (t2Opt >>= fun t2 => t2.fireOnEvent ev2 true) = none := by
  intro trig0 ev1 ev2 t2Opt
  have h1 : trig0.fireOnEvent ev1 true =
      some { trig0 with cursorSeq := 1, bitmap := trig0.bitmap.markSeen 1, fireCount := 1 } := by
    simp [trig0, ev1, ReactiveTrigger.fireOnEvent, SlidingReactionBitmap512.empty,
      SlidingReactionBitmap512.isSeen]
  have hUnseen2 : (trig0.bitmap.markSeen 1).isSeen 2 = false := by
    simp [trig0, SlidingReactionBitmap512.empty, SlidingReactionBitmap512.markSeen,
      SlidingReactionBitmap512.isSeen]
  have h2 : ({ trig0 with cursorSeq := 1, bitmap := trig0.bitmap.markSeen 1, fireCount := 1 } : ReactiveTrigger).fireOnEvent
      ev2 true =
      some { trig0 with cursorSeq := 2, bitmap := (trig0.bitmap.markSeen 1).markSeen 2, fireCount := 2 } := by
    simp [trig0, ev2, ReactiveTrigger.fireOnEvent, hUnseen2]
  have ht2 : t2Opt = some { trig0 with cursorSeq := 2, bitmap := (trig0.bitmap.markSeen 1).markSeen 2, fireCount := 2 } := by
    simp [t2Opt, h1, h2]
  rw [ht2]
  refine ⟨rfl, ?_, ?_⟩
  · simp [ev1, ReactiveTrigger.fireOnEvent]
  · simp [ev2, ReactiveTrigger.fireOnEvent]

/-! ## 5. Cross-Checked `TurboSHAKE256` (`ts12`) Known-Answer Test (`Soonvar.Kat`) -/

namespace Kat

/-- One-block 12-round `TurboSHAKE256` (`0x1F` domain byte) matching `panzk_zkvm::ts12`. -/
def ts12 : Sponge64 := fun (a, b, c, d, e, f, g, h) =>
  let st := Dsig.Emit.keccakP12
    { a00 := ⟨a⟩, a01 := ⟨b⟩, a02 := ⟨c⟩, a03 := ⟨d⟩, a04 := ⟨e⟩, a05 := ⟨f⟩, a06 := ⟨g⟩, a07 := ⟨h⟩
      a08 := 0x1F, a16 := 0x8000000000000000 }
  (st.a00.toBitVec, st.a01.toBitVec, st.a02.toBitVec, st.a03.toBitVec)

/-- 50-byte digest whose byte `i` is `i` (`0..49`), in little-endian integer encoding. -/
def vkSeq50 : Digest50 :=
  BitVec.ofNat 400 ((List.range 50).foldl (fun acc i => acc + i * (2 ^ (8 * i))) 0)

def memRoot3 : Hash256 := membraneStackRoot ts12 [11, 22, 33]

def sampleHeader : SoonPortHeader :=
  { soonId := 42#64
  , mode := .calleeTarget
  , constraintBookVk := vkSeq50
  , fullMembraneRoot := memRoot3
  , openEra := 100#64
  , expiryEra := 500#64
  , stapledValueDigest := (0x101#64, 0x102#64, 0x103#64, 0x104#64)
  , latticeBoundDigest := (0x201#64, 0x202#64, 0x203#64, 0x204#64) }

#guard memRoot3 ==
  (0xe3d7fff509d00e8d#64, 0xa54aca9e39ac7f64#64, 0xb60066a91b9abcc8#64, 0xc9cc700fdd5f38ef#64)

#guard sampleHeader.canonicalWords.length == 24

/-! Membrane stacks of lengths `0` to `4`, the same vectors as `soonvar.rs`
(`membrane_stack_roots_of_lengths_zero_to_four_match_lean_kat`): the empty stack, each of the three padded tails,
and one full block. -/

#guard membraneStackRoot ts12 [] == (domSoonMembraneRoot, 0#64, 0#64, 0#64)

#guard membraneStackRoot ts12 [11] ==
  (0xf7a1f9747aa27269#64, 0x77b7c84e0806aab6#64, 0x8b81163d84d5496c#64, 0xe83d53e4c7fd505d#64)

#guard membraneStackRoot ts12 [11, 22] ==
  (0xb85a251f36c38670#64, 0x16b08796c728afce#64, 0x0f4db52d8c31fcc3#64, 0xf086bcd7dbbd58ae#64)

#guard membraneStackRoot ts12 [11, 22, 33, 44] ==
  (0x4c0f06ee58c2b893#64, 0x78d4af3d51ded812#64, 0xd2c0cb07e36d5fcb#64, 0x6bdd85cc7915912c#64)

-- The fold without a length in the accumulator takes `[7]` and `[7, 0, 0, 1]` to one digest.
#guard spongeFoldWords ts12 (domSoonMembraneRoot, 0#64, 0#64, 0#64) [7#64] ==
  spongeFoldWords ts12 (domSoonMembraneRoot, 0#64, 0#64, 0#64) [7#64, 0#64, 0#64, 1#64]

-- With the length in the accumulator the same two stacks have different roots.
#guard membraneStackRoot ts12 [7] != membraneStackRoot ts12 [7, 0, 0, 1]

#guard sampleHeader.payload ts12 ==
  (0x0f09a46408d4d0cb#64, 0xa71a7ecca27aa232#64, 0x3c0b3294e2555c1f#64, 0xa106e1ec3cc07a6d#64)

end Kat

end PanZk.Bushel.Soonvar

#assert_std_axioms
  PanZk.Bushel.Soonvar.soonPortHeader_binding_or_collision
  PanZk.Bushel.Soonvar.SoonPortHeader.canonicalWords_length
  PanZk.Bushel.Soonvar.IntervalBound.join_comm
  PanZk.Bushel.Soonvar.IntervalBound.join_idem
  PanZk.Bushel.Soonvar.IntervalBound.join_assoc
  PanZk.Bushel.Soonvar.IntervalBound.join_preserves_lowerGuard
  PanZk.Bushel.Soonvar.IntervalBound.triggersLowerGuard_sound
  PanZk.Bushel.Soonvar.SoonTable.resolve_requires_dependencies
  PanZk.Bushel.Soonvar.SoonTable.resolve_prevents_second_resolve
  PanZk.Bushel.Soonvar.SoonTable.evict_open
  PanZk.Bushel.Soonvar.SoonTable.evict_settled_refused
  PanZk.Bushel.Soonvar.SlidingReactionBitmap512.isSeen_markSeen_in_window
  PanZk.Bushel.Soonvar.ReactiveTrigger.fireOnEvent_stays_active_and_blocks_replay
  PanZk.Bushel.Soonvar.tooth_duplicate_soon_id_overwrite_refused
  PanZk.Bushel.Soonvar.tooth_wrong_header_cannot_resolve_soonvar
  PanZk.Bushel.Soonvar.tooth_empty_interval_narrowing_breaks_unsatisfiable
  PanZk.Bushel.Soonvar.tooth_expiry_cascades_across_pipelined_chain
  PanZk.Bushel.Soonvar.tooth_unresolved_dependency_blocks_resolution
  PanZk.Bushel.Soonvar.tooth_revoked_membrane_blocks_soonvar_resolution
  PanZk.Bushel.Soonvar.tooth_standing_trigger_multifire_and_replay_refusal
