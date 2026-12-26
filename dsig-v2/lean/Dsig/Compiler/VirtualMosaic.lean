-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabPiopSound
import Dsig.Compiler.SlabCall
import Dsig.Piop.BinaryRouter
import Dsig.Piop.MosaicGbf2Acc
import Dsig.Tooth

/-!
# Aligned virtual witness segments

Coordinates are low bit, word, then lane. The public partition is of the logical columns.
Only direct segments get slots in the commitment, and those slots also include the lanes.
The owner tables are the ones extracted by the corresponding argument, fixed before the
terminal point. A correct segment split alone says nothing about satisfaction. We use the
row and wiring relations of the slab lowering and count the exceptional points at which
two different witnesses agree.
-/

namespace Dsig.Compiler.VirtualMosaic

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.Twist.Shared Dsig.Piop.MosaicGbf2Acc
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabPiopSound Dsig.BinField
open CommRingOps LawfulCommRing

inductive Owner where
  | direct (slot : MosaicSubcubeSlot)
  | twist | shout | router | padding
  deriving DecidableEq, Repr

structure Segment where
  col : MosaicSubcubeSlot
  owner : Owner
  deriving DecidableEq, Repr

def Segment.hit (s : Segment) (c : Nat) : Bool :=
  decide (c / 2 ^ s.col.logSize = s.col.prefixIdx)

structure Layout where
  colVars : Nat
  instVars : Nat
  segments : List Segment
  packed : MosaicSubcubeDesc

structure Layout.Valid (l : Layout) : Prop where
  packed : l.packed.valid = true
  slots : ∀ s ∈ l.segments, 6 ≤ s.col.logSize ∧ s.col.validIn l.colVars = true
  partition : ∀ c, c < 2 ^ l.colVars → (l.segments.filter (·.hit c)).length = 1
  direct : ∀ s ∈ l.segments, ∀ d, s.owner = .direct d →
    d ∈ l.packed.slots ∧ d.tableId = s.col.tableId ∧ d.logSize = s.col.logSize + l.instVars
  unique : (l.segments.map (·.col.tableId)).Nodup

/-- The committed bits and the extracted auxiliary tables by logical table ID. -/
structure Tables where
  G : Nat → Bool
  twist : Nat → Nat → Bool
  shout : Nat → Nat → Bool
  router : Nat → Nat → Bool

def Tables.bits (t : Tables) (s : Segment) : Nat → Bool :=
  match s.owner with
  | .direct d => fun i => t.G (d.baseOffset + i)
  | .twist => t.twist s.col.tableId
  | .shout => t.shout s.col.tableId
  | .router => t.router s.col.tableId
  | .padding => fun _ => false

def piece (t : Tables) (s : Segment) (j c : Nat) : Bool :=
  s.hit c && t.bits s (c % 2 ^ s.col.logSize + 2 ^ s.col.logSize * j)

def joined (t : Tables) (ss : List Segment) (j c : Nat) : Bool :=
  ss.any fun s => piece t s j c

def witness (l : Layout) (t : Tables) (j : Nat) : Nat → BitVec 64 :=
  Router.wordAt (joined t l.segments j)

variable {E : Type} [LawfulField E]

def splitValue (cols : List E) (v : Segment → E) : List Segment → E
  | [] => zero
  | s :: ss => add (mul (eqTab (cols.drop s.col.logSize) s.col.prefixIdx) (v s)) (splitValue cols v ss)

def localPoint (cols inst : List E) (s : Segment) := cols.take s.col.logSize ++ inst

def segmentValue (t : Tables) (cols inst : List E) (s : Segment) :=
  Router.tableAt (t.bits s) (localPoint cols inst s)

private theorem piece_eval (t : Tables) (s : Segment) (cols inst : List E)
    (hv : s.col.validIn cols.length = true) :
    mle (fun j => mle (fun c => bitVal (piece t s j c)) cols) inst =
      mul (eqTab (cols.drop s.col.logSize) s.col.prefixIdx) (segmentValue t cols inst s) := by
  obtain ⟨hle, _, hb⟩ := of_decide_eq_true hv
  have hl : (cols.take s.col.logSize).length = s.col.logSize := by simp [hle]
  have hp : s.col.prefixIdx < 2 ^ (cols.drop s.col.logSize).length := by
    apply Nat.div_lt_of_lt_mul
    rw [List.length_drop, ← Nat.pow_add, Nat.add_sub_of_le hle]
    have := Nat.two_pow_pos s.col.logSize
    omega
  unfold segmentValue Router.tableAt localPoint
  rw [mle_append, hl, ← mle_scale]
  congr 1
  funext j
  conv => lhs; rw [← List.take_append_drop s.col.logSize cols, mle_append, hl]
  rw [← mle_ind _ _ hp, ← mle_scale_right]
  refine mle_congr _ (fun a _ => ?_)
  rw [← mle_scale]
  refine mle_congr _ (fun u hu => ?_)
  rw [hl] at hu
  unfold piece Segment.hit
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hu, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, bitVal_mul]

private theorem joined_cons (t : Tables) (ss : List Segment) (s : Segment) (j c : Nat)
    (hp : ((s :: ss).filter (·.hit c)).length ≤ 1) :
    (bitVal (joined t (s :: ss) j c) : E) =
      add (bitVal (piece t s j c)) (bitVal (joined t ss j c)) := by
  rw [joined, List.any_cons]
  by_cases h : s.hit c = true
  · have hn : joined t ss j c = false := by
      apply Bool.eq_false_iff.mpr
      intro ha
      obtain ⟨x, hx, he⟩ := List.any_eq_true.mp ha
      simp [h] at hp
      simp [piece, hp x hx] at he
    unfold joined at hn
    rw [joined, hn, Bool.or_false, show (bitVal false : E) = zero from rfl, add_zero]
  · have he : piece t s j c = false := by simp [piece, h]
    rw [he, Bool.false_or, show (bitVal false : E) = zero from rfl, zero_add]; rfl

/-- The exact split for heterogeneous aligned segments. This also permits omitted zero holes. -/
theorem virtual_subcube_claim_split_exact (t : Tables) (ss : List Segment) (cols inst : List E)
    (hv : ∀ s ∈ ss, s.col.validIn cols.length = true)
    (hp : ∀ c, c < 2 ^ cols.length → (ss.filter (·.hit c)).length ≤ 1) :
    mle (fun j => mle (fun c => bitVal (joined t ss j c)) cols) inst =
      splitValue cols (segmentValue t cols inst) ss := by
  induction ss with
  | nil =>
    simp only [joined, List.any_nil, splitValue, show (bitVal false : E) = zero from rfl, mle_const]
  | cons s ss ih =>
    have he : ∀ j, mle (fun c => (bitVal (joined t (s :: ss) j c) : E)) cols =
        add (mle (fun c => bitVal (piece t s j c)) cols) (mle (fun c => bitVal (joined t ss j c)) cols) := by
      intro j
      rw [← mle_add]
      exact mle_congr _ fun c hc => joined_cons t ss s j c (hp c hc)
    have hp' : ∀ c, c < 2 ^ cols.length → (ss.filter (·.hit c)).length ≤ 1 := by
      intro c hc
      have h := hp c hc
      rw [List.filter_cons] at h
      split at h <;> simp_all only [List.length_cons] <;> omega
    simp only [he, mle_add, piece_eval t s cols inst (hv s (by simp)),
      ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) hp', splitValue]

/-- Discharged evaluation claims. Only a direct owner opens the packed polynomial. -/
def Discharged (l : Layout) (t : Tables) (cols inst : List E) (v : Segment → E) : Prop :=
  ∀ s ∈ l.segments, v s = match s.owner with
    | .direct d => Router.tableAt t.G (Router.liftPt l.packed.totalVars d.baseOffset (localPoint cols inst s) [])
    | .twist => Router.tableAt (t.twist s.col.tableId) (localPoint cols inst s)
    | .shout => Router.tableAt (t.shout s.col.tableId) (localPoint cols inst s)
    | .router => Router.tableAt (t.router s.col.tableId) (localPoint cols inst s)
    | .padding => zero

/-- Evaluate the logical slices directly. For a packed owner the descriptor's
alignment and capacity justify lifting the point into the global table. -/
theorem segmentValue_discharged (l : Layout) (hl : l.Valid) (t : Tables) (cols inst : List E)
    (hc : cols.length = l.colVars) (hi : inst.length = l.instVars) :
    Discharged l t cols inst (segmentValue t cols inst) := by
  intro s hs
  unfold segmentValue Tables.bits
  cases h : s.owner with
  | direct d =>
    obtain ⟨hm, _, hw⟩ := hl.direct s hs d h
    have hval := hl.packed
    simp only [MosaicSubcubeDesc.valid, Bool.and_eq_true, List.all_eq_true] at hval
    obtain ⟨_, ha, hb⟩ := of_decide_eq_true (hval.1.2 d hm)
    have hle := (of_decide_eq_true (hl.slots s hs).2).1
    rw [← hc] at hle
    have hlen : (localPoint cols inst s).length = d.logSize := by
      simp [localPoint, hle, hi, hw]
    dsimp only
    rw [Router.tableAt_lift _ _ _ _ [] (by rw [hlen]; exact ha) (by rw [hlen]; exact hb)]
    simp [Router.tableAt, mle, foldAll]
  | padding => exact mle_const zero _
  | _ => rfl

/-- A claim is discharged exactly when it agrees with every local evaluation. -/
theorem discharged_iff (l : Layout) (hl : l.Valid) (t : Tables) (cols inst : List E)
    (hc : cols.length = l.colVars) (hi : inst.length = l.instVars) (v : Segment → E) :
    Discharged l t cols inst v ↔ ∀ s ∈ l.segments, segmentValue t cols inst s = v s := by
  have h := segmentValue_discharged l hl t cols inst hc hi
  exact ⟨fun hd s hs => (h s hs).trans (hd s hs).symm,
    fun he s hs => (he s hs).symm.trans (h s hs)⟩

/-- Even a change at just one declared owner invalidates the claim. -/
#tooth changed_segment_rejected :
    ∀ (l : Layout), l.Valid → ∀ (t : Tables) (cols inst : List E),
    cols.length = l.colVars → inst.length = l.instVars →
    ∀ s ∈ l.segments, ∀ z : E, z ≠ segmentValue t cols inst s →
      ¬ Discharged l t cols inst (fun u => if u = s then z else segmentValue t cols inst u) := by
  intro l hl t cols inst hc hi s hs z hz hd
  have h := (discharged_iff l hl t cols inst hc hi _).mp hd s hs
  exact hz (by simpa using h.symm)

theorem discharged_exact (l : Layout) (hl : l.Valid) (t : Tables) (cols inst : List E)
    (hc : cols.length = l.colVars) (hi : inst.length = l.instVars)
    (v : Segment → E) (hd : Discharged l t cols inst v) :
    mle (fun j => mle (fun c => bitVal (joined t l.segments j c)) cols) inst =
      splitValue cols v l.segments := by
  have hv : ∀ s ∈ l.segments, s.col.validIn cols.length = true := fun s hs => hc.symm ▸ (hl.slots s hs).2
  rw [virtual_subcube_claim_split_exact t _ _ _ hv (fun c h => Nat.le_of_eq (hl.partition c (hc ▸ h)))]
  have he := (discharged_iff l hl t cols inst hc hi v).mp hd
  suffices ∀ ss : List Segment, (∀ s ∈ ss, segmentValue t cols inst s = v s) →
      splitValue cols (segmentValue t cols inst) ss = splitValue cols v ss from this _ he
  intro ss
  induction ss with
  | nil => exact fun _ => rfl
  | cons s ss ih =>
    intro h
    rw [splitValue, splitValue, h s (by simp), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

open SlabCall (linWords row_sat_congr mul_sat_congr read_sat_agree)

/-- Satisfaction depends only on declared words, including witness-backed ROMs. -/
private theorem transport (c : SlabCircuit) (hw : c.WF) (pub : List (BitVec 64))
    (a b : Nat → BitVec 64) (ha : c.Sat pub a) (he : ∀ i, i < c.numWords → b i = a i) :
    c.Sat pub b := by
  have lin : ∀ l : SlabLin, l.Bounded c.numWords → ∀ i ∈ linWords l, b i = a i := by
    intro l h i hi
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
    exact he _ (h _ ht)
  obtain ⟨hp, hr, hm, ht, hd⟩ := hw
  obtain ⟨hl, hp', hr', hm', hd'⟩ := ha
  refine ⟨hl, fun i hi hj => (he _ (hp _ (List.getElem_mem hj))).trans (hp' i hi hj), ?_, ?_, ?_⟩
  · intro r h
    apply (row_sat_congr (w' := a) ?_).mpr (hr' r h)
    obtain ⟨x, y, z⟩ := hr r h
    intro i hi
    simp only [SlabCall.rowWords, List.mem_append] at hi
    rcases hi with (h|h)|h
    · exact lin _ x _ h
    · exact lin _ y _ h
    · exact lin _ z _ h
  · intro r h
    apply (mul_sat_congr (w' := a) ?_).mpr (hm' r h)
    obtain ⟨x, y, z, w⟩ := hm r h
    intro i hi
    simp only [SlabCall.mulWords, List.mem_append] at hi
    rcases hi with ((h|h)|h)|h
    · exact lin _ x _ h
    · exact lin _ y _ h
    · exact lin _ z _ h
    · exact lin _ w _ h
  · intro r h
    refine read_sat_agree ?_ ?_ (hd' r h)
    · intro i hi
      rcases List.mem_append.mp hi with h1|h1
      · exact lin _ (hd r h).2.1 i h1
      · obtain ⟨v, hv, hi⟩ := List.mem_flatMap.mp h1
        exact lin _ ((hd r h).2.2 v hv) i hi
    · rintro ⟨ab, tw, src⟩ h i hi
      have hb := (ht _ h).2
      cases src with
      | publicTable => simp [SlabCall.tableWords] at hi
      | witnessSlice off =>
        simp only [SlabCall.tableWords, List.mem_map, List.mem_range] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        apply he
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hb

/-- Table of the slab row extractor, in logical (bit, word, lane) order. -/
def rowBits (p : SlabPlan) (a : Nat → Nat → GF2_64) (j c : Nat) :=
  (slabTrace p (a j) (c / 64)).getLsbD (c % 64)

/-- A single evaluation can hide a difference only at a root of this fixed polynomial. -/
def difference (E : Type) [LawfulField E] (l : Layout) (t : Tables) (p : SlabPlan)
    (a : Nat → Nat → GF2_64) (i : Nat) : E :=
  let j := i / 2 ^ l.colVars
  let c := i % 2 ^ l.colVars
  sub (bitVal (rowBits p a j c)) (bitVal (joined t l.segments j c))

def Collision (l : Layout) (t : Tables) (p : SlabPlan) (a : Nat → Nat → GF2_64) (r : List E) : Prop :=
  (∃ i, i < 2 ^ (l.colVars + l.instVars) ∧ difference E l t p a i ≠ zero) ∧
    mle (difference E l t p a) r = zero

theorem collision_bound [DecidableEq E] (S : List E) (hs : S.Nodup) (l : Layout)
    (t : Tables) (p : SlabPlan) (a : Nat → Nat → GF2_64) :
    ((tuples S (l.colVars + l.instVars)).filter (fun r => Router.holds (Collision l t p a r))).length *
      S.length ≤ (l.colVars + l.instVars) * S.length ^ (l.colVars + l.instVars) := by
  by_cases h : ∃ i, i < 2 ^ (l.colVars + l.instVars) ∧ difference E l t p a i ≠ zero
  · exact count_mono S _ _ _ _ (fun r _ hr => decide_eq_true (Router.holds_iff.mp hr).2)
      (mle_zero_count S hs _ _ h)
  · exact Router.count_none S _ _ _ fun _ _ => Router.holds_false.mpr fun hc => h hc.1

/-- With the lowered row checks discharged, the split binds the extracted slab witness
to the owner tables, outside the counted collision event. This includes every live lane. -/
theorem virtualMosaic_sat_sound (l : Layout) (hl : l.Valid) (t : Tables)
    (c : SlabCircuit) (hw : c.WF) (hspace : 64 * c.numWords ≤ 2 ^ l.colVars)
    (p : SlabPlan) (hp : p.Lowers c) (a : Nat → Nat → GF2_64) (pub : Nat → List (BitVec 64))
    (hrows : ∀ j, j < 2 ^ l.instVars →
      (pub j).length = c.pubIoWords.length ∧ SlabClaimsHold c p (pub j) (a j))
    (cols inst : List E) (hc : cols.length = l.colVars) (hi : inst.length = l.instVars)
    (v : Segment → E) (hd : Discharged l t cols inst v)
    (hsplit : mle (fun j => mle (fun k => bitVal (rowBits p a j k)) cols) inst =
      splitValue cols v l.segments)
    (good : ¬ Collision l t p a (cols ++ inst)) :
    ∀ j, j < 2 ^ l.instVars → c.Sat (pub j) (witness l t j) := by
  have hdif : mle (difference E l t p a) (cols ++ inst) = zero := by
    rw [mle_append, hc]
    have he := hsplit.trans (discharged_exact l hl t cols inst hc hi v hd).symm
    have hz := (LawfulIntegralDomain.sub_eq_zero_iff _ _).mpr he
    rw [← mle_sub] at hz
    rw [← hz]
    congr 1
    funext j
    rw [← mle_sub]
    refine mle_congr _ fun k hk => ?_
    rw [hc] at hk
    unfold difference
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hk, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  intro j hj
  obtain ⟨hlen, hr⟩ := hrows j hj
  refine transport c hw _ _ _ (slabClaimsHold_implies_slabCircuitSat c hw p hp _ hlen _ hr) ?_
  intro w hw'
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [witness, Router.wordAt_getLsbD _ _ _ hb]
  have hk : 64 * w + b < 2 ^ l.colVars := by omega
  have hbound : 64 * w + b + 2 ^ l.colVars * j < 2 ^ (l.colVars + l.instVars) := by
    rw [Nat.pow_add]
    have := Nat.mul_le_mul_left (2 ^ l.colVars) hj
    rw [Nat.mul_succ] at this
    omega
  have he : difference E l t p a (64 * w + b + 2 ^ l.colVars * j) = zero :=
    Classical.byContradiction fun h => good ⟨⟨_, hbound, h⟩, hdif⟩
  unfold difference at he
  simp only [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hk, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, rowBits, show (64 * w + b) / 64 = w by omega,
    show (64 * w + b) % 64 = b by omega] at he
  exact (Router.bitVal_injective (eq_of_sub_eq_zero he)).symm

#assert_std_axioms segmentValue_discharged discharged_iff changed_segment_rejected
#assert_std_axioms virtual_subcube_claim_split_exact discharged_exact collision_bound virtualMosaic_sat_sound

end Dsig.Compiler.VirtualMosaic
