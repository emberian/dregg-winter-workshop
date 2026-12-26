-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Arx.KeyFile
import Dsig.Verifier.FlatCHidEnd
import Dsig.Verifier.FlatCBatchedRows
import Dsig.Tooth

/-!
# What a hiding proof of a guest's run establishes

The bank opening discharges the optional single query of the fold. The other
opening is the reduced claim at the table committed for the claim batch.
The two openings have separate hypotheses. The per-operation clauses,
including the shape of the fold arena, are in `FlatCHidEnd.OpsSound`, stated of
any operations `X`; Rust's are `Supplied.extern`.

After removing the masks, `replay` identifies the transparent environment at
the sampled challenges with a split game. Its receivers take the prefix and
the batch strategy takes that prefix before seeing its own challenges.
`HidingPlan` records this layout and the mapping of the key's words into
the logical table. The caller supplies the plan's coverage of public words,
rows and call instances by the receivers' relations. The relations can fail.
In that case the proof derives the count for the particular failing run,
including the cost of batching, and puts these very challenges in that event.

This is an interactive count for a fixed table. The opening's own error,
binding the table and converting the challenges to Fiat-Shamir are separate.
-/

namespace RvLift.Arx

open RvLift RvLift.Isa Dsig
open Dsig.Compiler.SlabKey (Rels Key Recomputed)
open Dsig.Verifier.FlatCHidModel (HFlatEnv)
open Dsig.Verifier.FlatCHidEnd (HFArena Supplied OpsSound Opened FoldMiss ProductMiss accepts_clear batched)
open Dsig.Verifier.FlatCSound Dsig.Verifier.FlatCModel
open Dsig.Piop.Twist (tuples mle)

set_option autoImplicit false

/-- A layout of the four supported receiver kinds and the trailing claim batch.
The challenge space must give a strict bound for each run. -/
structure HidingPlan (F : Dsig.BinField.ChallengeField) [DecidableEq F.E] where
  pins : Dsig.Compiler.ArxPinned.Pinned F
  game : Game F.E
  words : Dsig.Verifier.FlatC.wordsOk (MTk (game.E [])) = true
  ending : (game.E []).w 0 = 1
  challenges : List F.E
  distinct : challenges.Nodup
  N : Nat
  beforeRun : Nat → Nat
  during : Nat → Nat
  afterRun : Nat → Nat
  budget : ∀ j, j < game.nRuns → beforeRun j + during j + afterRun j = N
  laid : ∀ j, j < game.nRuns → Laid pins game (beforeRun j) (during j) j
  cw : UInt64 → UInt64
  strategy : List F.E → List F.E → Nat → List F.E
  K : Nat
  fits : K < 2^64
  claims : ∀ p, p ∈ tuples challenges N → ((runs (game.E p)).flatMap (·.claims)).length ≤ K
  strict : ∀ j hj, (laid j hj).err + (K - 1 + 2 * (cw 2).toNat) < challenges.length
  table : List Bool → F.E
  bits : Nat → Bool
  logical : tabOf (cw 1).toNat ((Dsig.Verifier.ClaimBatchCSound.decode cw).logical table) =
    bitsTab bits
  index : Nat → Nat

namespace HidingPlan

variable {F : Dsig.BinField.ChallengeField} [DecidableEq F.E] (P : HidingPlan F)

/-- All parts of the key use one assignment of words from the opened table. -/
def assignment (bits : Nat → Bool) (i : Nat) : Word := wordsOf bits (P.index i)

def Good (bits : Nat → Bool) : Prop := ∀ j hj, (P.laid j hj).Rel bits

/-- The plan builder's layout obligations, independent of verifier acceptance.
The proof of coverage must work for every possible logical table, including
tables that differ from the one actually opened. Public words are separately
pinned to the values of the assignment read from the opened table. -/
structure Covers (R : Rels) (k : Key) (io : List Word) : Prop where
  width : io.length = k.base.pubIoWords.length
  pins : ∀ i (hi : i < io.length) (hk : i < k.base.pubIoWords.length),
    P.assignment P.bits k.base.pubIoWords[i] = io[i]
  andRows : ∀ t, P.Good t → ∀ r ∈ k.base.allAndRows, r.Sat (P.assignment t)
  mulRows : ∀ t, P.Good t → ∀ r ∈ k.base.mulRows, r.Sat (P.assignment t)
  lookups : ∀ t, P.Good t → ∀ r ∈ k.base.allShoutReads, r.Sat k.base.shoutTables (P.assignment t)
  calls : ∀ t, P.Good t → ∀ block ∈ k.calls, ∀ f ∈ block.families, ∀ r, r < f.count →
    R block.tag block.params ((f.inWords r).map (P.assignment t)) ((f.outWords r).map (P.assignment t))

theorem proves {R : Rels} {k : Key} {io : List Word} (hc : P.Covers R k io) (h : P.Good P.bits) :
    k.proves R io :=
  ⟨P.assignment P.bits, ⟨hc.width, hc.pins, hc.andRows _ h, hc.mulRows _ h, hc.lookups _ h⟩, hc.calls _ h⟩

def size : Nat := P.N + (1 + (P.cw 2).toNat)

def splitGame : Game F.E := splitBatch P.game P.N P.cw P.strategy

def committed : Nat → F.E := tabOf (P.cw 2).toNat P.table

/-- A reduced claim contains the correct value at the point actually sent to the opening. -/
def Opens (r : Option (List F.E × F.E)) : Prop :=
  ∃ point : List F.E, point.length = (P.cw 2).toNat ∧ r = some (point, mle P.committed point)

/-- An accepted challenge tuple in a set of bounded size for a failing receiver. -/
def ReceiverMiss (c : List F.E) : Prop :=
  let accepted := (tuples P.challenges P.size).filter (redAccTrue P.splitGame P.committed)
  c ∈ accepted ∧ ∃ j hj, ¬ (P.laid j hj).Rel P.bits ∧
    accepted.length * P.challenges.length ≤
      ((P.laid j hj).err + (P.K - 1 + 2 * (P.cw 2).toNat)) * P.challenges.length ^ P.size

theorem counted (c : List F.E) (hc : c ∈ tuples P.challenges P.size)
    (ha : redAccTrue P.splitGame P.committed c = true) (h : ¬ P.Good P.bits) : P.ReceiverMiss c := by
  unfold Good at h
  obtain ⟨j, hj, bad⟩ := show ∃ j hj, ¬ (P.laid j hj).Rel P.bits from
    Classical.byContradiction fun hn => h fun j hj =>
      Classical.byContradiction fun hbad => hn ⟨j, hj, hbad⟩
  refine ⟨List.mem_filter.mpr ⟨hc, ha⟩, j, hj, bad, ?_⟩
  have eq := P.budget j hj
  have lim := splitBatch_sound (P.laid j hj) (P.afterRun j) P.cw P.strategy P.words P.ending hj
    P.bits P.challenges P.distinct bad P.table P.logical P.K P.fits (by rw [eq]; exact P.claims)
  rw [eq] at lim
  exact lim

/-- The counted event cannot be the entire challenge space. -/
#tooth receiverMiss_proper :
    ∀ c, P.ReceiverMiss c →
      ∃ x ∈ tuples P.challenges P.size, redAccTrue P.splitGame P.committed x = false := by
  rintro c ⟨_, j, hj, _, bound⟩
  apply Classical.byContradiction
  intro no
  have full : (tuples P.challenges P.size).filter (redAccTrue P.splitGame P.committed) =
      tuples P.challenges P.size :=
    List.filter_eq_self.mpr fun x hx => by
      cases he : redAccTrue P.splitGame P.committed x with
      | true => rfl
      | false => exact False.elim (no ⟨x,hx,he⟩)
  rw [full, Dsig.Spine.length_tuples_eq, Nat.mul_comm] at bound
  have lt := P.strict j hj
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (by omega)))) bound

/-- Changing the value at a fixed point invalidates the reduced opening. -/
#tooth wrong_reduced_opening :
    ∀ x v, v ≠ mle P.committed x → ¬ P.Opens (some (x, v)) := by
  rintro x v ne ⟨y, _, h⟩
  obtain ⟨rfl, he⟩ := Prod.mk.inj (Option.some.inj h)
  exact ne he

/-- Build the layout from adjacent challenge offsets. The tail budget is
computed from the final offset. A single upper bound for all receivers
suffices for every strict inequality. -/
def ofCuts (pins : Dsig.Compiler.ArxPinned.Pinned F) (G : Game F.E)
    (hw : Dsig.Verifier.FlatC.wordsOk (MTk (G.E [])) = true) (hend : (G.E []).w 0 = 1)
    (S : List F.E) (hS : S.Nodup) (cuts : Nat → Nat)
    (sorted : ∀ i j, i ≤ j → cuts i ≤ cuts j)
    (layout : ∀ j, j < G.nRuns → Laid pins G (cuts j) (cuts (j+1) - cuts j) j)
    (cw : UInt64 → UInt64) (strategy : List F.E → List F.E → Nat → List F.E)
    (K X : Nat) (hK : K < 2^64)
    (hcount : ∀ p, p ∈ tuples S (cuts G.nRuns) → ((runs (G.E p)).flatMap (·.claims)).length ≤ K)
    (hmax : ∀ j hj, (layout j hj).err ≤ X)
    (hstrict : X + (K - 1 + 2 * (cw 2).toNat) < S.length)
    (table : List Bool → F.E) (bits : Nat → Bool)
    (hbits : tabOf (cw 1).toNat ((Dsig.Verifier.ClaimBatchCSound.decode cw).logical table) =
      bitsTab bits) (index : Nat → Nat) : HidingPlan F where
  pins := pins
  game := G
  words := hw
  ending := hend
  challenges := S
  distinct := hS
  N := cuts G.nRuns
  beforeRun := cuts
  during := fun j => cuts (j+1) - cuts j
  afterRun := fun j => cuts G.nRuns - cuts (j+1)
  budget j hj := by
    have lo := sorted j (j+1) (Nat.le_succ _)
    have hi := sorted (j+1) G.nRuns hj
    omega
  laid := layout
  cw := cw
  strategy := strategy
  K := K
  fits := hK
  claims := hcount
  strict j hj := Nat.lt_of_le_of_lt (Nat.add_le_add_right (hmax j hj) _) hstrict
  table := table
  bits := bits
  logical := hbits
  index := index

/-- Construct coverage from a per-gate and per-call mapping. Each obligation
identifies a particular receiver whose relation enforces it. -/
theorem covers_of_owners {R : Rels} {k : Key} {io : List Word}
    (hpub : k.base.pubIoWords.map (P.assignment P.bits) = io)
    (ha : ∀ r ∈ k.base.allAndRows, ∃ j hj, ∀ t, (P.laid j hj).Rel t → r.Sat (P.assignment t))
    (hm : ∀ r ∈ k.base.mulRows, ∃ j hj, ∀ t, (P.laid j hj).Rel t → r.Sat (P.assignment t))
    (hl : ∀ r ∈ k.base.allShoutReads, ∃ j hj, ∀ t,
      (P.laid j hj).Rel t → r.Sat k.base.shoutTables (P.assignment t))
    (hc : ∀ block ∈ k.calls, ∀ f ∈ block.families, ∀ r, r < f.count → ∃ j hj, ∀ t,
      (P.laid j hj).Rel t →
        R block.tag block.params ((f.inWords r).map (P.assignment t)) ((f.outWords r).map (P.assignment t))) :
    P.Covers R k io := by
  subst io
  refine ⟨List.length_map .., fun i _ _ => ?_, fun t h r hr => ?_, fun t h r hr => ?_,
    fun t h r hr => ?_, fun t h b hb f hf r hr => ?_⟩
  · rw [List.getElem_map]
  · obtain ⟨j, hj, applyRow⟩ := ha r hr
    exact applyRow t (h j hj)
  · obtain ⟨j, hj, applyRow⟩ := hm r hr
    exact applyRow t (h j hj)
  · obtain ⟨j, hj, applyRow⟩ := hl r hr
    exact applyRow t (h j hj)
  · obtain ⟨j, hj, applyCall⟩ := hc b hb f hf r hr
    exact applyCall t (h j hj)

/-- Read a Spine opening at the committed dimension as a reduced claim
of the compiled verifier. -/
theorem opens_of_spine {r : Option (List F.E × F.E)} {point : List F.E} {v : F.E}
    (hr : r = some (point,v)) (hlen : point.length = (P.cw 2).toNat)
    (h : Dsig.Category.mle point P.table = v) : P.Opens r := by
  rw [Dsig.Spine.ClaimBatch.mle_eq_twist, hlen] at h
  exact ⟨point, hlen, hr.trans (congrArg (fun y => some (point,y)) h.symm)⟩

/-- Acceptance with a true reduced opening above every per-run bound
forces all the receivers' semantic relations on the logical table. -/
theorem good_of_excess
    (hexcess : ∀ j hj, ((P.laid j hj).err + (P.K - 1 + 2 * (P.cw 2).toNat)) *
      P.challenges.length ^ P.size <
      ((tuples P.challenges P.size).filter (redAccTrue P.splitGame P.committed)).length *
        P.challenges.length) : P.Good P.bits := by
  intro j hj
  apply Classical.byContradiction
  intro bad
  have eq := P.budget j hj
  have lim := splitBatch_sound (P.laid j hj) (P.afterRun j) P.cw P.strategy P.words P.ending hj
    P.bits P.challenges P.distinct bad P.table P.logical P.K P.fits (by rw [eq]; exact P.claims)
  rw [eq] at lim
  exact Nat.not_le_of_lt (hexcess j hj) lim

#assert_std_axioms ofCuts covers_of_owners opens_of_spine good_of_excess

end HidingPlan

/-- A checked guest proof with the two openings yields halting, a key collision,
a counted receiver event or one of the two explicit hiding events. -/
theorem hiding_received {R : Rels} (hR : ArxRel R) (hC : ArxComplete R) {F : Dsig.BinField.ChallengeField}
    [DecidableEq F.E] {node : Nat → F.E} (hn : Nodes F node) (hM : ∀ e, MemAccepted F node R e)
    {Hk : Key → Digest50} {g : Guest} {id : Digest50} (hreg : Recomputed (rvCanon hR hC hn hM) Hk g id)
    {X : Supplied} {cx : UInt64} {E : HFlatEnv F.E} {A : HFArena F.E} (hs : OpsSound X cx E A) (hok : A.ok = true)
    (b : Nat → F.E) (hb : Opened A b)
    {io : List Word} {k : Key} (hk : Hk k = id)
    (P : HidingPlan F) (hp : P.Covers R k io) (c : List F.E) (hc : c ∈ tuples P.challenges P.size)
    (replay : P.splitGame.E c = batched E b) (hopen : P.Opens A.reduced) :
    (P.ReceiverMiss c ∨ Dsig.CollisionIn Hk (k :: g.key.toList) ∨ g.Halts io) ∨
      FoldMiss E A b ∨ ProductMiss E b := by
  refine (accepts_clear hs hok b hb).imp_left fun h => registered_received hR hC hn hM hreg ?_
  by_cases good : P.Good P.bits
  · exact .inr ⟨hk, P.proves hp good⟩
  refine .inl (P.counted c hc ?_ good)
  obtain ⟨point, _, he⟩ := hopen
  unfold redAccTrue
  rw [replay, h.transparent.ok, ← h.transparent.reduced, he]
  simp

#assert_std_axioms HidingPlan.proves HidingPlan.counted HidingPlan.receiverMiss_proper
  HidingPlan.wrong_reduced_opening hiding_received

end RvLift.Arx
