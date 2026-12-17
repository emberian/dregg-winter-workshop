-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Finality.Core
import Dreggference.Finality.Quorum
import Dreggference.Finality.History

/-!
Two independent readers may accept different subsequences of updates.
Compare their *finalized projections*, ignoring local observation time.

There are two different electorates here. The 512-position sync committee
authenticates an attested header. Its aggregate is not a finality vote.
The source/target electorate below has an explicit honest-overlap premise
for dangerous pairs of links. Numerical sync thresholds say nothing about
that premise, especially when the stake distribution has changed.

We work inside one registered lane and trust horizon. A checkpoint epoch
is distinct from the slot of its block (skipped slots can repeat a block).
No injectivity of hashes outside the authenticated openings is needed.
-/

namespace Dreggference.Finality.Fork

set_option autoImplicit false

structure Point where
  slot : Nat
  beacon : Nat
  block : Nat
  deriving DecidableEq, Repr

def point (h : Head) : Point := ⟨h.slot, h.beacon, h.block⟩

def opened (v : Vote) : Point := ⟨v.finalized, v.beacon, v.block⟩

structure Checkpoint where
  epoch : Nat
  tip : Point
  deriving DecidableEq, Repr

namespace Stake

/-! A sufficient numerical condition for the source/target overlap
premise below. Enumerate the union of registered validator identities
once and give absent validators zero weight on that side. Weights can
change. Only minimum stake held on both sides by an honest identity
contributes to the common mass. Nothing here measures sync positions. -/

abbrev Weights := Nat → Nat
abbrev Mask := Nat → Bool

def mass (ids : List Nat) (w : Weights) := (ids.map w).sum

def support (w : Weights) (mask : Mask) : Weights :=
  fun k => if mask k then w k else 0

def shared (u v : Weights) (good : Mask) : Weights :=
  support (fun k => min (u k) (v k)) good

private theorem separate (ids : List Nat) (u v : Weights) (good a b : Mask)
    (disjoint : ∀ k ∈ ids, good k = true → a k = true → b k = true → False) :
    mass ids (support u a) + mass ids (support v b) + mass ids (shared u v good)
      ≤ mass ids u + mass ids v := by
  induction ids with
  | nil => simp [mass]
  | cons k ks ih =>
    have tail := ih (fun i hi => disjoint i (List.mem_cons_of_mem _ hi))
    have localBound : support u a k + support v b k + shared u v good k ≤ u k + v k := by
      have no := disjoint k (by simp)
      unfold shared support
      cases x : good k <;> cases y : a k <;> cases z : b k <;>
        simp [x,y,z] at no ⊢ <;> omega
    simp only [mass, List.map_cons, List.sum_cons] at tail ⊢
    omega

/-- A bridge to `Consensus.overlap` for any two certificates whose
registered electorates satisfy the shared stake bound. Equal electorates
with strictly less than one third bad stake satisfy the bound. A complete
key replacement does not, even with unanimous support on both sides. -/
theorem common_signer {ids : List Nat} {u v : Weights} {good a b : Mask}
    (left : 2 * mass ids u ≤ 3 * mass ids (support u a))
    (right : 2 * mass ids v ≤ 3 * mass ids (support v b))
    (enough : mass ids u + mass ids v < 3 * mass ids (shared u v good)) :
    ∃ k ∈ ids, good k = true ∧ a k = true ∧ b k = true := by
  by_cases hit : ∃ k ∈ ids, good k = true ∧ a k = true ∧ b k = true
  · exact hit
  have limit := separate ids u v good a b fun k hk g l r => hit ⟨k,hk,g,l,r⟩
  omega

/-- A registered aggregate must attribute every indicated signature to
its validator's actual source and target. Enrollment, weights, total
coverage and the honest stake bound remain assumptions. -/
theorem overlap {ids : List Nat} {u v : Weights} {good a b : Mask}
    {honest : Nat → Prop} {votes : Nat → Checkpoint → Checkpoint → Prop}
    {s t p q : Checkpoint}
    (left : 2 * mass ids u ≤ 3 * mass ids (support u a))
    (right : 2 * mass ids v ≤ 3 * mass ids (support v b))
    (enough : mass ids u + mass ids v < 3 * mass ids (shared u v good))
    (actual : ∀ k ∈ ids, good k = true → honest k)
    (first : ∀ k ∈ ids, a k = true → votes k s t)
    (second : ∀ k ∈ ids, b k = true → votes k p q) :
    ∃ k, honest k ∧ votes k s t ∧ votes k p q := by
  obtain ⟨k, hk, g, l, r⟩ := common_signer left right enough
  exact ⟨k, actual k hk g, first k hk l, second k hk r⟩

end Stake

/-- Casper FFG's accountable-safety setting for one lane and trust horizon.
`link` is a supermajority link between checkpoints and `votes k s t` the
actual participation of registered validator `k` in it. A valid link
attests an ancestor; a strict block extension advances slot.

`overlap`, `noDouble` and `noSurround` are the consensus safety
assumption: any double-target or strictly nested pair of links shares an
honest validator, and honest validators neither vote twice for one target
epoch nor surround a vote. This is the assumption under which Ethereum
finality is safe, and a legitimate one; no receiver can check it. It holds
when, over the horizon, the validators that equivocate hold less than a
third of the stake on both sides of every such pair (`Stake.overlap` is the
counting step). Nothing in this repository instantiates `Consensus`: every
theorem taking one is safety relative to that assumption, as for any
Ethereum light client. -/
structure Consensus where
  base : Checkpoint
  ancestor : Point → Point → Prop
  refl : ∀ x, ancestor x x
  trans : ∀ {x y z}, ancestor x y → ancestor y z → ancestor x z
  strict : ∀ {x y}, ancestor x y → x = y ∨ x.slot < y.slot
  link : Checkpoint → Checkpoint → Prop
  advances : ∀ {s t}, link s t → s.epoch < t.epoch
  extendsTip : ∀ {s t}, link s t → ancestor s.tip t.tip
  votes : Nat → Checkpoint → Checkpoint → Prop
  honest : Nat → Prop
  overlap : ∀ {s t p q}, link s t → link p q →
    (t.epoch = q.epoch ∨ (s.epoch < p.epoch ∧ q.epoch < t.epoch)) →
    ∃ k, honest k ∧ votes k s t ∧ votes k p q
  noDouble : ∀ {k s t p q}, honest k → votes k s t → votes k p q →
    t.epoch = q.epoch → t = q
  noSurround : ∀ {k s t p q}, honest k → votes k s t → votes k p q →
    s.epoch < p.epoch → q.epoch < t.epoch → False

inductive Justified (c : Consensus) : Checkpoint → Prop where
  | anchor : Justified c c.base
  | advance {s t} : Justified c s → c.link s t → Justified c t

/-- A justified source and a finalizing link. For a link spanning more
than one epoch, supply justified descendants at the intervening epochs.
For a direct child this extra premise is vacuous. -/
structure Final (c : Consensus) (s : Checkpoint) : Prop where
  justified : Justified c s
  outgoing : ∃ t, c.link s t ∧
    ∀ i, s.epoch < i → i < t.epoch →
      ∃ m, Justified c m ∧ m.epoch = i ∧ c.ancestor s.tip m.tip

variable {c : Consensus} {s t p q : Checkpoint}

theorem child_final (js : Justified c s) (st : c.link s t)
    (succ : t.epoch = s.epoch + 1) : Final c s :=
  ⟨js, t, st, fun _ _ _ => by omega⟩

theorem Justified.floor (j : Justified c s) : c.base.epoch ≤ s.epoch := by
  induction j with
  | anchor => exact Nat.le_refl _
  | advance _ link ih => exact Nat.le_trans ih (Nat.le_of_lt (c.advances link))

theorem link_target (st : c.link s t) (pq : c.link p q)
    (same : t.epoch = q.epoch) : t = q := by
  obtain ⟨_, good, first, second⟩ := c.overlap st pq (.inl same)
  exact c.noDouble good first second same

theorem justified_target (jt : Justified c t) (jq : Justified c q)
    (same : t.epoch = q.epoch) : t = q := by
  have ft := jt.floor
  have fq := jq.floor
  cases jt with
  | anchor =>
    cases jq with
    | anchor => rfl
    | advance prev link =>
      have := prev.floor
      have := c.advances link
      omega
  | advance prev link =>
    cases jq with
    | anchor =>
      have := prev.floor
      have := c.advances link
      omega
    | advance _ other => exact link_target link other same

/-- Descend the later justification. The first link jumping over the
finalized source either meets a justified intermediate target, meets the
finalizing target, or surrounds the finalizing link. -/
theorem final_before (fs : Final c s) (jq : Justified c q)
    (le : s.epoch ≤ q.epoch) : c.ancestor s.tip q.tip := by
  induction jq with
  | anchor =>
    have eq := justified_target fs.justified (.anchor) (Nat.le_antisymm le fs.justified.floor)
    rw [eq]
    exact c.refl _
  | @advance p q jp pq ih =>
    by_cases same : s.epoch = q.epoch
    · rw [justified_target fs.justified (.advance jp pq) same]
      exact c.refl _
    by_cases past : s.epoch ≤ p.epoch
    · exact c.trans (ih past) (c.extendsTip pq)
    obtain ⟨t, st, between⟩ := fs.outgoing
    by_cases target : q.epoch = t.epoch
    · rw [link_target pq st target]
      exact c.extendsTip st
    by_cases earlier : q.epoch < t.epoch
    · obtain ⟨m, jm, he, desc⟩ := between q.epoch (by omega) earlier
      rw [justified_target (.advance jp pq) jm he.symm]
      exact desc
    obtain ⟨_, good, outer, inner⟩ := c.overlap pq st (.inr ⟨by omega, by omega⟩)
    exact False.elim (c.noSurround good outer inner (by omega) (by omega))

def Settled (c : Consensus) (x : Point) : Prop := ∃ t, Final c t ∧ t.tip = x

theorem comparable {x y : Point} (a : Settled c x) (b : Settled c y) :
    c.ancestor x y ∨ c.ancestor y x := by
  obtain ⟨s, fs, rfl⟩ := a
  obtain ⟨t, ft, rfl⟩ := b
  rcases Nat.le_total s.epoch t.epoch with l | r
  · exact .inl (final_before fs ft.justified l)
  · exact .inr (final_before ft fs.justified r)

/-- One receiver domain. Roster IDs are scoped by this registry. A key can
occupy several positions, each charged to the period's fault budget.
Honest sync signers attest valid headers for their own signing duty.
They need not attest the same root at different duties.

`budget` and `honestHeader` are the sync committee assumption: in each
registered period fewer than 342 of the 512 positions are faulty, and a
position that is not faulty signs only valid headers for its own duty. It
is an assumption about the committee's honesty that every Ethereum light
client makes, discharged by no proof here. -/
structure Registry (c : Consensus) where
  lane : Nat
  registered : Nat → Nat → Prop
  active : Point → Nat
  roster : Nat → Quorum.Committee Nat
  bad : Nat → Nat → Bool
  budget : ∀ {period id}, registered period id →
    Quorum.count (Quorum.faults (roster id) (bad period)) < 342
  signedRoot : Nat → Nat → Nat → Prop
  validHeader : Nat → Nat → Nat → Prop
  honestHeader : ∀ {k id duty root}, registered (duty / 8192) id →
    bad (duty / 8192) k = false → signedRoot duty k root → validHeader id duty root

/-- Two adapters may use different verification procedures. Each must show
these facts about its own accepted inputs. Branch soundness must establish
actual finality evidence for *the opened point*, including the execution
block, and identify that point's committee within the signing period.
The registered successor is obtained only from the authenticated next
committee branch. Neither a supplied count nor a new key's own signature
can instantiate these obligations. -/
structure Checks {c : Consensus} (r : Registry c) (auth : Authority) : Prop where
  current : ∀ {h id}, h.lane = r.lane → auth.current h id → r.active (point h) = id
  aggregate : ∀ {id v}, auth.signed r.lane id v →
    ∃ m, Quorum.count m = v.count ∧
      Quorum.Signed (r.roster id) (r.signedRoot v.signature) m v.root
  branch : ∀ {id v}, r.validHeader id v.signature v.root → auth.opens v →
    v.finalized / 8192 = v.signature / 8192 →
    Settled c (opened v) ∧ r.active (opened v) = id
  next : ∀ {id v successor}, r.validHeader id v.signature v.root → auth.opens v →
    auth.next v successor → r.registered (v.signature / 8192 + 1) successor

/-- The receiver independently enrolls a finalized head and its active
committee. Honest participation in later headers is derived, not an input
to the induction. -/
structure Enrolled {c : Consensus} (r : Registry c) (h : Head) : Prop where
  lane : h.lane = r.lane
  settled : Settled c (point h)
  registered : r.registered (h.slot / 8192) (r.active (point h))

variable {c : Consensus} {r : Registry c} {auth : Authority} {a b d : Head}

/-- Extract an honest participant of this particular aggregate. No
intersection with the committee of any other duty is required. -/
theorem header_valid (checks : Checks r auth) {id period previous : Nat} {v : Vote}
    (lane : a.lane = r.lane) (reg : r.registered period id)
    (order : Ordered auth.clock a previous period v) (signature : auth.signed a.lane id v) :
    r.validHeader id v.signature v.root := by
  rw [lane] at signature
  obtain ⟨m, count, supported⟩ := checks.aggregate signature
  obtain ⟨_,_,_,_,_,_,duty,_,_,threshold,_,_⟩ := order
  have registration : r.registered (v.signature / 8192) id := duty.symm ▸ reg
  have enough : Quorum.quorum m = true := (Quorum.quorum_iff m).mpr (by omega)
  obtain ⟨_, _, honest, signed⟩ :=
    Quorum.honest_support (r.budget registration) enough supported
  exact r.honestHeader registration honest signed

private theorem install (checks : Checks r auth) {id period previous : Nat} {v : Vote}
    (lane : a.lane = r.lane) (reg : r.registered period id)
    (order : Ordered auth.clock a previous period v)
    (hdr : r.validHeader id v.signature v.root) (opening : auth.opens v) :
    Enrolled r (a.install v) := by
  obtain ⟨_,_,_,_,_,_,duty,_,fin,_,_,_⟩ := order
  obtain ⟨settled, same⟩ := checks.branch hdr opening (fin.trans duty.symm)
  refine ⟨lane, settled, ?_⟩
  change r.registered (v.finalized / 8192) (r.active (opened v))
  rw [fin, same]
  exact reg

theorem step_enrolled (checks : Checks r auth) (prior : Enrolled r a)
    (step : Step auth a b) : Enrolled r b := by
  have active := prior.registered
  cases step with
  | direct selected order signature opening =>
    rw [checks.current prior.lane selected] at active
    exact install checks prior.lane active order
      (header_valid checks prior.lane active order signature) opening
  | rotate selected order signature opening rotation later successor leaf =>
    rw [checks.current prior.lane selected] at active
    have hdr := header_valid checks prior.lane active order signature
    have new := checks.next hdr opening rotation
    rw [order.2.2.2.2.2.2.1] at new
    exact install checks prior.lane new later
      (header_valid checks prior.lane new later successor) leaf

theorem chain_enrolled (checks : Checks r auth) (prior : Enrolled r a)
    (chain : Chain auth a b) : Enrolled r b := by
  induction chain with
  | refl => exact prior
  | snoc _ step ih => exact step_enrolled checks ih step

/-- Re-observation changes only the local clock. Freshness, weak
subjectivity and continued validity of the registry's assumptions are
external. The relation allows arbitrarily many successive observation
windows without rewriting Core.Ordered's clock checks. -/
inductive Journey {c : Consensus} (r : Registry c) (anchor : Head) : Head → Prop where
  | start : Journey r anchor anchor
  | resume {prior next : Head} {auth : Authority} (previous : Journey r anchor prior)
      (observed : Nat) (checks : Checks r auth)
      (updates : Chain auth {prior with observed := observed} next) :
      Journey r anchor next

theorem journey_enrolled (prior : Enrolled r a) (path : Journey r a b) :
    Enrolled r b := by
  induction path with
  | start => exact prior
  | @resume prior _ _ _ observed checks updates ih =>
    exact chain_enrolled (a := {prior with observed := observed}) checks
      ⟨ih.lane, ih.settled, ih.registered⟩ updates

theorem consistent {a' : Head} (left : Enrolled r a) (right : Enrolled r a')
    (first : Journey r a b) (second : Journey r a' d)
    (order : b.slot ≤ d.slot) : c.ancestor (point b) (point d) := by
  have x := journey_enrolled left first
  have y := journey_enrolled right second
  rcases comparable x.settled y.settled with fwd | rev
  · exact fwd
  rcases c.strict rev with eq | impossible
  · rw [eq]; exact c.refl _
  · exact False.elim (Nat.not_lt_of_ge order impossible)

/-- Endpoints with equal finalized slots agree on lane, finalized beacon
and execution block. The clocks may disagree. The two anchors and every
batch of updates may have been read by different adapters. -/
theorem same_slot {a' : Head} (left : Enrolled r a) (right : Enrolled r a')
    (first : Journey r a b) (second : Journey r a' d)
    (same : b.slot = d.slot) :
    b.lane = d.lane ∧ b.beacon = d.beacon ∧ b.block = d.block := by
  have lane := (journey_enrolled left first).lane.trans (journey_enrolled right second).lane.symm
  rcases c.strict (consistent left right first second (Nat.le_of_eq same)) with eq | lt
  · exact ⟨lane, congrArg Point.beacon eq, congrArg Point.block eq⟩
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq same.symm) lt)

theorem chains_agree_given_checks {a' : Head} {other : Authority} (left : Enrolled r a)
    (right : Enrolled r a') (one : Checks r auth) (two : Checks r other)
    (first : Chain auth a b) (second : Chain other a' d) (same : b.slot = d.slot) :
    b.lane = d.lane ∧ b.beacon = d.beacon ∧ b.block = d.block :=
  same_slot left right (.resume .start a.observed one first)
    (.resume .start a'.observed two second) same

section Execution

open History

variable {reader : Reader} {scope : Scope} {ps qs : List Page}
  {x y : Raw} {h g : Header} {a' : Head}

/-- No cross-head bridge is needed when the finalized beacon slots agree.
Pages may use different boundaries. Binding is local to the two walks. -/
theorem same_target (left : Enrolled r a) (right : Enrolled r a')
    (first : Journey r a b) (second : Journey r a' d) (same : b.slot = d.slot)
    (read₁ : verify reader scope b ps x = some h)
    (read₂ : verify reader scope d qs y = some g)
    (height : h.height = g.height)
    (bind : Binds reader (ps.flatten ++ [x]) (qs.flatten ++ [y])) :
    ps.flatten = qs.flatten ∧ x = y ∧ h = g := by
  have eq := (same_slot left right first second same).2.2
  unfold verify start at read₂
  rw [← eq] at read₂
  exact unique_target read₁ read₂ height bind

/-- Different beacon slots can also give byte-identical historical reads.
The additional premise projects authenticated beacon ancestry to a concrete
execution path ending at the older block. This cannot follow from slot
arithmetic alone. The bridge need not fit one on-chain query's 64-link
budget. Collision binding is restricted to the supplied walks plus that
bridge, where the sender of the two queries may be different. -/
theorem later_target (left : Enrolled r a) (right : Enrolled r a')
    (first : Journey r a b) (second : Journey r a' d) (le : b.slot ≤ d.slot)
    (read₁ : verify reader scope b ps x = some h)
    (read₂ : verify reader scope d qs y = some g)
    (height : h.height = g.height)
    (execution : c.ancestor (point b) (point d) →
      ∀ raw older, Auth reader b.block raw older → ∃ bridge tip,
        History.Chain reader d.block bridge tip raw older ∧
        Binds reader (bridge ++ ps.flatten ++ [x]) (qs.flatten ++ [y])) :
    ∃ bridge, bridge ++ ps.flatten = qs.flatten ∧ x = y ∧ h = g := by
  obtain ⟨_, _, _, _, walk₁, _⟩ := verify_sound read₁
  obtain ⟨_, _, _, _, walk₂, _⟩ := verify_sound read₂
  obtain ⟨raw, _, auth₁⟩ := walk₁.first
  obtain ⟨bridge, _, leg, bind⟩ :=
    execution (consistent left right first second le) raw _ auth₁
  exact ⟨bridge, (leg.trans (by rw [auth₁.2.1]; exact walk₁)).unique walk₂ height bind⟩

end Execution

end Dreggference.Finality.Fork
