import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import PanZk.Bushel.PrefixUmem
import PanZk.Bushel.CommonsMindModel

/-! # `PanZk.Bushel.IdealVatWorld` — what a distributed actor program means

`Dreggference + BushelCore` is a host-independent semipersistent capability actor system: vats
without trusted hosts. This file gives the meaning of a program in that system and contains no
cryptography: no hash, salt, commitment, ciphertext, proof or signature appears in any state or
rule. `PanZk.Bushel.RefinementContract` says how the in-tree cryptographic objects (`UmemTree`,
`pcmOp`, `pcmCore`, `AuthGrant`, `prefixSpineSlabCircuit`, `SlabExtractorBridge`) realise it.

## The world

* `UmemValueTree`: a vat's prefix-radix memory holding values. `hole` is a region the holder of
  the tree does not have (the hash-free counterpart of `UmemTree.blindSibling`).
* `VatState`: memory, linear budget slices (`SaysSlice`), persistent facts (`SensoryMount`), a
  balance, a status (`running` or `suspended holeId expectedPort expiryEra onTimeoutFallback`), a
  host set, a confluent mailbox prefix and a floor reserve.
* `IdealVatWorld`: an era, the vats, the envelope soup and the pending bonded claims.
* `Behaviors`: the programs. A vat's turn is a function of its own state, the envelope and its
  sensory mounts, so two hosts stepping the same vat on the same envelope get the same result.

## Three lifetimes

1. *Ephemeral*: `TurnYield.scratch` is produced by a turn and never stored
   (`ephemeral_scratch_unobservable`).
2. *Semipersistent*: a local burst (`burstStep`) runs `Behaviors.burst` on the vat's memory and
   either commits all of its `MemOp`s or leaves the world unchanged (`vat_local_abort_refines_id`).
3. *Durable*: an accepted turn replaces the vat state and puts envelopes into the soup.

## Steps (`IdealStep`)

`step_turn`, `step_burst`, `step_confluent`, `step_suspend`, `step_resume`, `step_timeout`,
`step_optimistic_post`, `step_optimistic_finalize`, `step_optimistic_slash`, `step_bounce`,
`step_tick`. Each is the graph of an executable partial function, so traces are checked by
evaluation (`applyAction`, `idealStep_iff`).

## Theorems

`vat_refusal_preserves_state`, `vat_local_abort_refines_id`, `vat_confluent_diamond`,
`vat_suspended_no_permanent_lock`, `vat_value_and_slice_conservation`, `vat_sensory_confinement`,
`vat_floor_exit_reserve_adequacy`, `vat_slash_forfeits_bond_and_cancels_effect`,
`watched_step_is_ideal`, the `CommonsMind` embedding (`commonsMind_postMail_is_confluent_step`,
`commonsMind_any_keeper_steps`), and `#tooth` falsifiers for dropped guards and assumptions.

## What the optimistic rules do and do not promise

A slash is forfeiture and pre-payout rejection: the false claim's effect never pays out and its
author loses a bond of at least the value at risk. It is not restitution: a tenth of the bond
goes to the finder and the rest to the treasury (`finderShare`). And the rules are sound only
while `HonestWatcherWithin` holds; without it a false claim finalises (`UnwatchedStep`). -/

namespace PanZk.Bushel.IdealVat

open PanZk.Bushel
open PanZk.Bushel.PrefixUmem

set_option autoImplicit false

/-! ## 0. Sums over lists -/

/-- `Σ f a` over a list. -/
def sumBy {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: r => f a + sumBy f r

@[simp] theorem sumBy_nil {α : Type} (f : α → Nat) : sumBy f [] = 0 := rfl
@[simp] theorem sumBy_cons {α : Type} (f : α → Nat) (a : α) (r : List α) :
    sumBy f (a :: r) = f a + sumBy f r := rfl

theorem sumBy_append {α : Type} (f : α → Nat) (l1 l2 : List α) :
    sumBy f (l1 ++ l2) = sumBy f l1 + sumBy f l2 := by
  induction l1 with
  | nil => simp
  | cons a r ih => simp only [List.cons_append, sumBy_cons, ih]; omega

theorem sumBy_set {α : Type} (f : α → Nat) :
    ∀ {l : List α} {i : Nat} {old : α} (new : α), l[i]? = some old →
      sumBy f (l.set i new) + f old = sumBy f l + f new
  | [], _, _, _, h => by simp at h
  | a :: r, 0, old, new, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.set_cons_zero, sumBy_cons]; omega
  | a :: r, i + 1, old, new, h => by
    simp only [List.getElem?_cons_succ] at h
    have := sumBy_set f new h
    simp only [List.set_cons_succ, sumBy_cons]; omega

theorem sumBy_erase {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ {l : List α} {a : α}, a ∈ l → sumBy f (l.erase a) + f a = sumBy f l
  | [], _, h => by cases h
  | b :: r, a, h => by
    by_cases hb : b = a
    · subst hb
      simp only [List.erase_cons_head, sumBy_cons]; omega
    · have hr : a ∈ r := by
        cases h with
        | head => exact absurd rfl hb
        | tail _ h' => exact h'
      have := sumBy_erase f hr
      simp only [List.erase_cons, beq_iff_eq, hb, ↓reduceIte, sumBy_cons]; omega

theorem mem_set_cases {α : Type} {P : α → Prop} {l : List α} {i : Nat} {new : α}
    (hl : ∀ a ∈ l, P a) (hn : P new) : ∀ a ∈ l.set i new, P a := by
  intro a ha
  rcases List.mem_or_eq_of_mem_set ha with h | h
  · exact hl a h
  · exact h ▸ hn

/-! ## 1. Value-level prefix-radix memory -/

/-- An atomic region of a vat's memory, holding values. The five kinds are those of
`PrefixUmem.UmemLeaf` with every commitment replaced by what it commits to. -/
inductive ValLeaf where
  /-- Read/write page. -/
  | rw (words : List Nat)
  /-- Read-only table. The only duplicable kind. -/
  | ro (table : List Nat)
  /-- Join-semilattice carrier (a set of stimuli as a bitmask, joined by `|||`). -/
  | joined (carrier : Nat)
  /-- Sparse dictionary. -/
  | sparse (entries : List (Nat × Nat))
  /-- Plaintext of a region that its realisation keeps under `functor`. -/
  | sealed (functor : SealFunctor) (plain : List Nat)
  deriving DecidableEq, Repr

/-- Only read-only tables may be held by more than one party. -/
def ValLeaf.isDuplicable : ValLeaf → Bool
  | .ro _ => true
  | _ => false

/-- A vat's memory. `hole` is a region absent from this view. -/
inductive UmemValueTree where
  | empty
  | leaf (slot : ValLeaf)
  | hole
  | branch (left right : UmemValueTree)
  deriving DecidableEq, Repr

namespace UmemValueTree

def getAtAux : BitPrefix → UmemValueTree → Option UmemValueTree
  | [], t => some t
  | false :: rest, .branch l _ => getAtAux rest l
  | true :: rest, .branch _ r => getAtAux rest r
  | _ :: _, _ => none

/-- The whole subtree at `p`. Never descends into a leaf, a hole or `empty`. -/
abbrev getAt (t : UmemValueTree) (p : BitPrefix) : Option UmemValueTree := getAtAux p t

@[simp] theorem getAt_nil (t : UmemValueTree) : t.getAt [] = some t := rfl
@[simp] theorem getAt_branch_false (l r : UmemValueTree) (rest : BitPrefix) :
    (UmemValueTree.branch l r).getAt (false :: rest) = l.getAt rest := rfl
@[simp] theorem getAt_branch_true (l r : UmemValueTree) (rest : BitPrefix) :
    (UmemValueTree.branch l r).getAt (true :: rest) = r.getAt rest := rfl
@[simp] theorem getAt_empty_cons (b : Bool) (rest : BitPrefix) :
    UmemValueTree.empty.getAt (b :: rest) = none := by cases b <;> rfl
@[simp] theorem getAt_leaf_cons (s : ValLeaf) (b : Bool) (rest : BitPrefix) :
    (UmemValueTree.leaf s).getAt (b :: rest) = none := by cases b <;> rfl
@[simp] theorem getAt_hole_cons (b : Bool) (rest : BitPrefix) :
    UmemValueTree.hole.getAt (b :: rest) = none := by cases b <;> rfl

def setAtAux : BitPrefix → UmemValueTree → UmemValueTree → Option UmemValueTree
  | [], _, sub => some sub
  | false :: rest, .branch l r, sub => (setAtAux rest l sub).map fun l' => .branch l' r
  | true :: rest, .branch l r, sub => (setAtAux rest r sub).map fun r' => .branch l r'
  | _ :: _, _, _ => none

/-- Replace the whole subtree at `p`. -/
abbrev setAt (t : UmemValueTree) (p : BitPrefix) (sub : UmemValueTree) : Option UmemValueTree :=
  setAtAux p t sub

@[simp] theorem setAt_nil (t sub : UmemValueTree) : t.setAt [] sub = some sub := rfl
@[simp] theorem setAt_branch_false (l r sub : UmemValueTree) (rest : BitPrefix) :
    (UmemValueTree.branch l r).setAt (false :: rest) sub =
      (l.setAt rest sub).map fun l' => .branch l' r := rfl
@[simp] theorem setAt_branch_true (l r sub : UmemValueTree) (rest : BitPrefix) :
    (UmemValueTree.branch l r).setAt (true :: rest) sub =
      (r.setAt rest sub).map fun r' => .branch l r' := rfl
@[simp] theorem setAt_empty_cons (b : Bool) (rest : BitPrefix) (sub : UmemValueTree) :
    UmemValueTree.empty.setAt (b :: rest) sub = none := by cases b <;> rfl
@[simp] theorem setAt_leaf_cons (s : ValLeaf) (b : Bool) (rest : BitPrefix) (sub : UmemValueTree) :
    (UmemValueTree.leaf s).setAt (b :: rest) sub = none := by cases b <;> rfl
@[simp] theorem setAt_hole_cons (b : Bool) (rest : BitPrefix) (sub : UmemValueTree) :
    UmemValueTree.hole.setAt (b :: rest) sub = none := by cases b <;> rfl

theorem setAt_isSome_of_getAt (t : UmemValueTree) (p : BitPrefix) (sub : UmemValueTree)
    (h : (t.getAt p).isSome = true) : ∃ t', t.setAt p sub = some t' := by
  induction p generalizing t with
  | nil => exact ⟨sub, rfl⟩
  | cons b rest ih =>
    cases t with
    | empty | leaf _ | hole => simp at h
    | branch l r =>
      cases b with
      | false =>
        obtain ⟨l', hl'⟩ := ih l h
        exact ⟨.branch l' r, by simp [hl']⟩
      | true =>
        obtain ⟨r', hr'⟩ := ih r h
        exact ⟨.branch l r', by simp [hr']⟩

theorem getAt_setAt_same {t t' sub : UmemValueTree} {p : BitPrefix}
    (h : t.setAt p sub = some t') : t'.getAt p = some sub := by
  induction p generalizing t t' with
  | nil =>
    simp only [setAt_nil, Option.some.injEq] at h
    subst h; rfl
  | cons b rest ih =>
    cases t with
    | empty | leaf _ | hole => simp at h
    | branch l r =>
      cases b with
      | false =>
        simp only [setAt_branch_false, Option.map_eq_some_iff] at h
        obtain ⟨l', hl', rfl⟩ := h
        exact ih hl'
      | true =>
        simp only [setAt_branch_true, Option.map_eq_some_iff] at h
        obtain ⟨r', hr', rfl⟩ := h
        exact ih hr'

/-- Writing at `p1` leaves every disjoint prefix untouched. -/
theorem getAt_setAt_disjoint {t t' sub : UmemValueTree} {p1 p2 : BitPrefix}
    (hdis : BitPrefix.Disjoint p1 p2) (hset : t.setAt p1 sub = some t') :
    t'.getAt p2 = t.getAt p2 := by
  induction p1 generalizing p2 t t' with
  | nil => simp [BitPrefix.Disjoint, BitPrefix.disjointB] at hdis
  | cons b1 r1 ih =>
    cases p2 with
    | nil => simp [BitPrefix.Disjoint, BitPrefix.disjointB] at hdis
    | cons b2 r2 =>
      cases t with
      | empty | leaf _ | hole => simp at hset
      | branch l r =>
        cases b1 <;> cases b2
        · simp only [BitPrefix.Disjoint, BitPrefix.disjointB, beq_self_eq_true, ↓reduceIte] at hdis
          simp only [setAt_branch_false, Option.map_eq_some_iff] at hset
          obtain ⟨l', hl', rfl⟩ := hset
          exact ih (p2 := r2) hdis hl'
        · simp only [setAt_branch_false, Option.map_eq_some_iff] at hset
          obtain ⟨l', _, rfl⟩ := hset
          rfl
        · simp only [setAt_branch_true, Option.map_eq_some_iff] at hset
          obtain ⟨r', _, rfl⟩ := hset
          rfl
        · simp only [BitPrefix.Disjoint, BitPrefix.disjointB, beq_self_eq_true, ↓reduceIte] at hdis
          simp only [setAt_branch_true, Option.map_eq_some_iff] at hset
          obtain ⟨r', hr', rfl⟩ := hset
          exact ih (p2 := r2) hdis hr'

/-- A second write at the same prefix forgets the first. -/
theorem setAt_setAt {t t1 a : UmemValueTree} {p : BitPrefix} (b : UmemValueTree)
    (h : t.setAt p a = some t1) : t1.setAt p b = t.setAt p b := by
  induction p generalizing t t1 with
  | nil => rfl
  | cons bit rest ih =>
    cases t with
    | empty | leaf _ | hole => simp at h
    | branch l r =>
      cases bit with
      | false =>
        simp only [setAt_branch_false, Option.map_eq_some_iff] at h
        obtain ⟨l', hl', rfl⟩ := h
        simp only [setAt_branch_false, ih hl']
      | true =>
        simp only [setAt_branch_true, Option.map_eq_some_iff] at h
        obtain ⟨r', hr', rfl⟩ := h
        simp only [setAt_branch_true, ih hr']

end UmemValueTree

open UmemValueTree in
/-- The `!` projection (KeyKOS transitive sensory): read-only tables stay, every exclusive leaf
becomes a `hole`. The value-level counterpart of `UmemPcm.pcmCore`. -/
def sensory : UmemValueTree → UmemValueTree
  | .empty => .empty
  | .hole => .hole
  | .leaf (.ro t) => .leaf (.ro t)
  | .leaf _ => .hole
  | .branch l r => .branch (sensory l) (sensory r)

theorem sensory_idem (t : UmemValueTree) : sensory (sensory t) = sensory t := by
  induction t with
  | empty | hole => rfl
  | leaf s => cases s <;> rfl
  | branch l r ihl ihr => simp [sensory, ihl, ihr]

/-- A sensory view exposes no exclusive leaf at any prefix. -/
theorem sensory_getAt_leaf :
    ∀ (p : BitPrefix) (t : UmemValueTree) (s : ValLeaf),
      (sensory t).getAt p = some (.leaf s) → s.isDuplicable = true
  | [], t, s, h => by
    cases t with
    | empty | hole | branch _ _ => simp [sensory] at h
    | leaf s0 =>
      cases s0 <;> simp [sensory] at h
      subst h; rfl
  | b :: rest, t, s, h => by
    cases t with
    | empty | hole => simp [sensory] at h
    | leaf s0 => cases s0 <;> simp [sensory] at h
    | branch l r =>
      cases b with
      | false => exact sensory_getAt_leaf rest l s (by simpa [sensory] using h)
      | true => exact sensory_getAt_leaf rest r s (by simpa [sensory] using h)

/-- Replacing an exclusive leaf by an exclusive leaf is invisible through `sensory`. -/
theorem sensory_setAt_exclusive :
    ∀ (p : BitPrefix) (t t' : UmemValueTree) (old new : ValLeaf),
      t.getAt p = some (.leaf old) → old.isDuplicable = false → new.isDuplicable = false →
      t.setAt p (.leaf new) = some t' → sensory t' = sensory t
  | [], t, t', old, new, hg, ho, hn, hs => by
    simp only [UmemValueTree.getAt_nil, Option.some.injEq] at hg
    simp only [UmemValueTree.setAt_nil, Option.some.injEq] at hs
    subst hg; subst hs
    cases old <;> cases new <;> simp_all [sensory, ValLeaf.isDuplicable]
  | b :: rest, t, t', old, new, hg, ho, hn, hs => by
    cases t with
    | empty | leaf _ | hole => simp at hg
    | branch l r =>
      cases b with
      | false =>
        simp only [UmemValueTree.setAt_branch_false, Option.map_eq_some_iff] at hs
        obtain ⟨l', hl', rfl⟩ := hs
        simp only [sensory, sensory_setAt_exclusive rest l l' old new hg ho hn hl']
      | true =>
        simp only [UmemValueTree.setAt_branch_true, Option.map_eq_some_iff] at hs
        obtain ⟨r', hr', rfl⟩ := hs
        simp only [sensory, sensory_setAt_exclusive rest r r' old new hg ho hn hr']

/-- Reading a mount at `p` commutes with the projection. -/
theorem sensory_getAt :
    ∀ (p : BitPrefix) (t sub : UmemValueTree),
      t.getAt p = some sub → (sensory t).getAt p = some (sensory sub)
  | [], t, sub, h => by
    simp only [UmemValueTree.getAt_nil, Option.some.injEq] at h
    subst h; rfl
  | b :: rest, t, sub, h => by
    cases t with
    | empty | leaf _ | hole => simp at h
    | branch l r =>
      cases b with
      | false => simpa [sensory] using sensory_getAt rest l sub h
      | true => simpa [sensory] using sensory_getAt rest r sub h

/-! ### Memory operations: the only way durable memory changes -/

/-- One write to one owned exclusive leaf. A turn's and a burst's whole effect on memory is a
list of these. Each realises as one `ReanchoredFPU` (`RefinementContract.realizes_memOp`). -/
inductive MemOp where
  | writeRw (p : BitPrefix) (words : List Nat)
  | joinAt (p : BitPrefix) (x : Nat)
  | putSparse (p : BitPrefix) (key val : Nat)
  | writeSealed (p : BitPrefix) (plain : List Nat)
  deriving DecidableEq, Repr

def MemOp.pfx : MemOp → BitPrefix
  | .writeRw p _ => p
  | .joinAt p _ => p
  | .putSparse p _ _ => p
  | .writeSealed p _ => p

/-- Apply one operation. Refuses unless `p` resolves to an opened leaf of the matching kind. -/
def MemOp.apply : MemOp → UmemValueTree → Option UmemValueTree
  | .writeRw p ws, t =>
    match t.getAt p with
    | some (.leaf (.rw _)) => t.setAt p (.leaf (.rw ws))
    | _ => none
  | .joinAt p x, t =>
    match t.getAt p with
    | some (.leaf (.joined c)) => t.setAt p (.leaf (.joined (c ||| x)))
    | _ => none
  | .putSparse p k v, t =>
    match t.getAt p with
    | some (.leaf (.sparse es)) =>
      t.setAt p (.leaf (.sparse ((k, v) :: es.filter fun e => e.1 != k)))
    | _ => none
  | .writeSealed p plain, t =>
    match t.getAt p with
    | some (.leaf (.sealed f _)) => t.setAt p (.leaf (.sealed f plain))
    | _ => none

/-- Every accepted operation replaces one exclusive leaf at `o.pfx` by another. -/
theorem MemOp.apply_spec {o : MemOp} {t t' : UmemValueTree} (h : o.apply t = some t') :
    ∃ old new : ValLeaf, t.getAt o.pfx = some (.leaf old) ∧ old.isDuplicable = false ∧
      new.isDuplicable = false ∧ t.setAt o.pfx (.leaf new) = some t' := by
  cases o with
  | writeRw p ws =>
    simp only [MemOp.apply] at h
    split at h
    · rename_i hg; exact ⟨_, _, hg, rfl, rfl, h⟩
    · cases h
  | joinAt p x =>
    simp only [MemOp.apply] at h
    split at h
    · rename_i hg; exact ⟨_, _, hg, rfl, rfl, h⟩
    · cases h
  | putSparse p k v =>
    simp only [MemOp.apply] at h
    split at h
    · rename_i hg; exact ⟨_, _, hg, rfl, rfl, h⟩
    · cases h
  | writeSealed p plain =>
    simp only [MemOp.apply] at h
    split at h
    · rename_i hg; exact ⟨_, _, hg, rfl, rfl, h⟩
    · cases h

/-- Run a list of operations; any refusal aborts the whole list. -/
def runOps : List MemOp → UmemValueTree → Option UmemValueTree
  | [], t => some t
  | o :: os, t =>
    match o.apply t with
    | none => none
    | some t1 => runOps os t1

/-- No operation applies to a sensory view. -/
theorem MemOp.apply_sensory_none (o : MemOp) (t : UmemValueTree) : o.apply (sensory t) = none := by
  cases h : o.apply (sensory t) with
  | none => rfl
  | some t' =>
    obtain ⟨old, _, hg, ho, _, _⟩ := MemOp.apply_spec h
    have := sensory_getAt_leaf o.pfx t old hg
    simp [ho] at this

/-- Memory operations never change what a sensory mount shows. -/
theorem runOps_sensory :
    ∀ (ops : List MemOp) (t t' : UmemValueTree), runOps ops t = some t' → sensory t' = sensory t
  | [], t, t', h => by
    simp only [runOps, Option.some.injEq] at h
    subst h; rfl
  | o :: os, t, t', h => by
    simp only [runOps] at h
    cases ho : o.apply t with
    | none => simp [ho] at h
    | some t1 =>
      simp only [ho] at h
      obtain ⟨old, new, hg, hold, hnew, hs⟩ := MemOp.apply_spec ho
      rw [runOps_sensory os t1 t' h, sensory_setAt_exclusive o.pfx t t1 old new hg hold hnew hs]

/-- Operations confined to prefixes disjoint from `pFrame` leave the subtree at `pFrame` as it was. -/
theorem runOps_frame (pFrame : BitPrefix) :
    ∀ (ops : List MemOp) (t t' : UmemValueTree),
      (∀ o ∈ ops, BitPrefix.Disjoint o.pfx pFrame) → runOps ops t = some t' →
      t'.getAt pFrame = t.getAt pFrame
  | [], t, t', _, h => by
    simp only [runOps, Option.some.injEq] at h
    subst h; rfl
  | o :: os, t, t', hd, h => by
    simp only [runOps] at h
    cases ho : o.apply t with
    | none => simp [ho] at h
    | some t1 =>
      simp only [ho] at h
      obtain ⟨_, _, _, _, _, hs⟩ := MemOp.apply_spec ho
      rw [runOps_frame pFrame os t1 t' (fun o' ho' => hd o' (List.mem_cons_of_mem _ ho')) h,
        UmemValueTree.getAt_setAt_disjoint (hd o (List.mem_cons_self ..)) hs]

/-- Two joins at the same prefix commute. -/
theorem joinAt_comm {p : BitPrefix} {x y : Nat} {t t1 t2 : UmemValueTree}
    (h1 : (MemOp.joinAt p x).apply t = some t1) (h2 : (MemOp.joinAt p y).apply t = some t2) :
    ∃ t12, (MemOp.joinAt p y).apply t1 = some t12 ∧ (MemOp.joinAt p x).apply t2 = some t12 := by
  simp only [MemOp.apply] at h1 h2
  split at h1
  · rename_i c hg
    simp only [hg] at h2
    have hg1 := UmemValueTree.getAt_setAt_same h1
    have hg2 := UmemValueTree.getAt_setAt_same h2
    obtain ⟨t12, h12⟩ := UmemValueTree.setAt_isSome_of_getAt t p (.leaf (.joined (c ||| x ||| y)))
      (by simp [hg])
    refine ⟨t12, ?_, ?_⟩
    · simp only [MemOp.apply, hg1]
      rw [UmemValueTree.setAt_setAt _ h1]; exact h12
    · simp only [MemOp.apply, hg2]
      rw [UmemValueTree.setAt_setAt _ h2, Nat.or_assoc, Nat.or_comm y x, ← Nat.or_assoc]
      exact h12
  · cases h1

/-! ## 2. Linear budget slices -/

abbrev VatId := Nat
abbrev Era := Nat

/-- `issuer says [lo, hi)` until `expiry`: a linear slice of the issuer's unit budget. The
value-level counterpart of the slice of an `Authmesh.AuthGrant`. -/
structure SaysSlice where
  issuer : VatId
  lo : Nat
  hi : Nat
  expiry : Era
  deriving DecidableEq, Repr

def SaysSlice.units (s : SaysSlice) : Nat := s.hi - s.lo

/-- Units issued by `i` in a list of slices. -/
def unitsOf (i : VatId) (l : List SaysSlice) : Nat :=
  sumBy (fun s => if s.issuer = i then s.units else 0) l

theorem unitsOf_append (i : VatId) (l1 l2 : List SaysSlice) :
    unitsOf i (l1 ++ l2) = unitsOf i l1 + unitsOf i l2 := sumBy_append _ _ _

theorem unitsOf_eq_zero (i : VatId) :
    ∀ (l : List SaysSlice), i ∉ l.map (·.issuer) → unitsOf i l = 0
  | [], _ => rfl
  | s :: r, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : ¬ s.issuer = i := fun e => h.1 e.symm
    simp only [unitsOf, sumBy_cons, hne, ↓reduceIte, Nat.zero_add]
    exact unitsOf_eq_zero i r h.2

/-- Executable check that two slice lists hold the same units of every issuer. -/
def slicesBalanced (before after : List SaysSlice) : Bool :=
  ((before ++ after).map (·.issuer)).all fun i => unitsOf i before == unitsOf i after

theorem slicesBalanced_sound {before after : List SaysSlice}
    (h : slicesBalanced before after = true) (i : VatId) : unitsOf i before = unitsOf i after := by
  by_cases hi : i ∈ (before ++ after).map (·.issuer)
  · simp only [slicesBalanced, List.all_eq_true, beq_iff_eq] at h
    exact h i hi
  · simp only [List.map_append, List.mem_append, not_or] at hi
    rw [unitsOf_eq_zero i before hi.1, unitsOf_eq_zero i after hi.2]

/-- Merge two slices of one issuer that abut: `[a.lo, a.hi)` then `[a.hi, b.hi)`. -/
def mergeSlices (a b : SaysSlice) : Option SaysSlice :=
  if a.issuer = b.issuer ∧ a.lo ≤ a.hi ∧ b.lo ≤ b.hi ∧ a.hi = b.lo then
    some ⟨a.issuer, a.lo, b.hi, min a.expiry b.expiry⟩
  else none

theorem mergeSlices_units {a b m : SaysSlice} (h : mergeSlices a b = some m) :
    m.issuer = a.issuer ∧ m.issuer = b.issuer ∧ m.units = a.units + b.units := by
  unfold mergeSlices at h
  split at h
  · rename_i hg
    cases h
    exact ⟨rfl, hg.1, by simp only [SaysSlice.units]; omega⟩
  · cases h

/-- Carve `[lo, mid)` off the front of a slice. -/
def carveSlice (s : SaysSlice) (mid : Nat) : Option (SaysSlice × SaysSlice) :=
  if s.lo ≤ mid ∧ mid ≤ s.hi then some ({ s with hi := mid }, { s with lo := mid }) else none

theorem carveSlice_units {s a b : SaysSlice} {mid : Nat} (h : carveSlice s mid = some (a, b)) :
    a.units + b.units = s.units ∧ a.issuer = s.issuer ∧ b.issuer = s.issuer := by
  unfold carveSlice at h
  split at h
  · cases h
    exact ⟨by simp only [SaysSlice.units]; omega, rfl, rfl⟩
  · cases h

/-! ## 3. Vats, envelopes, the world -/

/-- A message in transit. It carries value and linear slices, and returns to `origin` if it is
still undelivered after `expiry` (`step_bounce`). -/
structure Envelope where
  origin : VatId
  dest : VatId
  port : Nat
  payload : Nat
  value : Nat
  slices : List SaysSlice
  expiry : Era
  deriving DecidableEq, Repr

/-- Port `0` is every vat's confluent mailbox. -/
def confluentPort : Nat := 0

/-- What a timed-out pending hole delivers if the awaited reply never comes: a message to itself. -/
structure Fallback where
  port : Nat
  payload : Nat
  deriving DecidableEq, Repr

/-- Identifier of one concurrent pending hole inside a vat's non-blocking `PendingHoleMap`. -/
abbrev HoleId := Nat

/-- Default clock-wheel stride (eras per expiry bucket) for O(1) bucketed `expiryEra` eviction. -/
def defaultExpiryBucketStride : Nat := 64

/-- Clock-wheel bucket index of an `expiryEra` at stride `stride`. -/
def expiryBucket (stride : Nat) (expiryEra : Era) : Nat :=
  expiryEra / stride

/-- One pending awaited reply / reactive continuation hole. Both the deadline (`expiryEra`) and
fallback (`onTimeoutFallback`) are mandatory fields, and holding pending holes NEVER head-of-line
blocks unrelated turns on the vat. -/
structure PendingHole where
  holeId : HoleId
  expectedPort : Nat
  expiryEra : Era
  onTimeoutFallback : Fallback
  deriving DecidableEq, Repr

/-- Clock-wheel bucket index of a pending hole at stride `stride`. -/
def PendingHole.bucket (stride : Nat) (h : PendingHole) : Nat :=
  expiryBucket stride h.expiryEra

/-- Non-blocking map of concurrent pending holes (`HoleId -> PendingHole`). -/
abbrev PendingHoleMap := List (HoleId × PendingHole)

namespace PendingHoleMap

def lookup : PendingHoleMap → HoleId → Option PendingHole
  | [], _ => none
  | (k, v) :: rest, hid => if k = hid then some v else lookup rest hid

def erase : PendingHoleMap → HoleId → PendingHoleMap
  | [], _ => []
  | (k, v) :: rest, hid => if k = hid then erase rest hid else (k, v) :: erase rest hid

def insert (m : PendingHoleMap) (h : PendingHole) : PendingHoleMap :=
  (h.holeId, h) :: erase m h.holeId

/-- Clock-wheel bucket eviction: removes all expired holes (`h.expiryEra < now`) belonging to
bucket `bucketIdx` at stride `stride`, returning `(remaining, evicted)`. -/
def evictBucket (stride bucketIdx : Nat) (now : Era) (m : PendingHoleMap) :
    PendingHoleMap × List PendingHole :=
  let expired := fun e : HoleId × PendingHole =>
    decide (e.2.bucket stride = bucketIdx) && decide (e.2.expiryEra < now)
  (m.filter (fun e => !expired e), (m.filter expired).map Prod.snd)

theorem lookup_insert_same (m : PendingHoleMap) (h : PendingHole) :
    (insert m h).lookup h.holeId = some h := by
  simp [insert, lookup]

theorem lookup_erase_same (m : PendingHoleMap) (hid : HoleId) :
    (erase m hid).lookup hid = none := by
  induction m with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨k, v⟩
    by_cases h : k = hid
    · simp [erase, h, ih]
    · simp [erase, lookup, h, ih]

theorem lookup_erase_other (m : PendingHoleMap) {hid k : HoleId} (hne : k ≠ hid) :
    (erase m hid).lookup k = m.lookup k := by
  induction m with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨ek, v⟩
    by_cases he : ek = hid
    · subst he
      have hne' : ¬ ek = k := Ne.symm hne
      simp [erase, lookup, hne', ih]
    · by_cases hk : ek = k
      · subst hk
        simp [erase, lookup, hne]
      · simp [erase, lookup, he, hk, ih]

theorem lookup_insert_other (m : PendingHoleMap) (h : PendingHole) {k : HoleId}
    (hne : k ≠ h.holeId) :
    (insert m h).lookup k = m.lookup k := by
  have hne' : h.holeId ≠ k := Ne.symm hne
  simp [insert, lookup, hne', lookup_erase_other m hne]

/-- **Clock-wheel O(1) bucket-expiry theorem (`bucket_all_expired_of_lt`):**
Once `now ≥ (bucketIdx + 1) * stride` (`stride > 0`), EVERY hole in `bucketIdx` has strictly
expired (`h.expiryEra < now`). -/
theorem bucket_all_expired_of_lt (stride bucketIdx : Nat) (now : Era) (h : PendingHole)
    (hpos : 0 < stride) (hb : h.bucket stride = bucketIdx)
    (hnow : (bucketIdx + 1) * stride ≤ now) :
    h.expiryEra < now := by
  unfold PendingHole.bucket expiryBucket at hb
  have hdiv : stride * bucketIdx + h.expiryEra % stride = h.expiryEra := by
    rw [← hb]; exact Nat.div_add_mod h.expiryEra stride
  have hmod : h.expiryEra % stride < stride := Nat.mod_lt h.expiryEra hpos
  have hmul : (bucketIdx + 1) * stride = stride * bucketIdx + stride := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  have hlt : h.expiryEra < stride * bucketIdx + stride := by
    rw [← hdiv]
    exact Nat.add_lt_add_left hmod (stride * bucketIdx)
  rw [hmul] at hnow
  exact Nat.lt_of_lt_of_le hlt hnow

/-- Bucket eviction NEVER evicts a hole that has not yet expired (`now ≤ ph.expiryEra`). -/
theorem evictBucket_preserves_live (stride bucketIdx : Nat) (now : Era)
    (m : PendingHoleMap) (e : HoleId × PendingHole)
    (hmem : e ∈ m) (hlive : now ≤ e.2.expiryEra) :
    e ∈ (evictBucket stride bucketIdx now m).1 := by
  simp only [evictBucket, List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  exact ⟨hmem, Or.inr (Nat.not_lt_of_ge hlive)⟩

end PendingHoleMap

/-! ### seL4-Asymmetric `NotifyCap` Reactivity -/

/-- seL4-asymmetric notification capability rights (`{reset, receive, notify}` only;
NEVER confers `call`, `reply`, or `grant`). -/
structure NotifyRights where
  canReset : Bool
  canReceive : Bool
  canNotify : Bool
  deriving DecidableEq, Repr

/-- General capability rights distinguishing notification rights from endpoint call/grant rights. -/
inductive CapRight where
  | reset
  | receive
  | notify
  | call
  | reply
  | grant
  deriving DecidableEq, Repr

/-- Which general `CapRight`s a `NotifyRights` value confers (`call`/`reply`/`grant` = `false`). -/
def NotifyRights.confers (r : NotifyRights) : CapRight → Bool
  | .reset => r.canReset
  | .receive => r.canReceive
  | .notify => r.canNotify
  | .call => false
  | .reply => false
  | .grant => false

/-- Bit-subset attenuation order on `NotifyRights`: `child ≤ parent`. -/
def NotifyRights.le (child parent : NotifyRights) : Bool :=
  (!child.canReset || parent.canReset) &&
  (!child.canReceive || parent.canReceive) &&
  (!child.canNotify || parent.canNotify)

theorem NotifyRights.le_refl (r : NotifyRights) : r.le r = true := by
  cases r; rename_i a b c; cases a <;> cases b <;> cases c <;> rfl

theorem NotifyRights.le_trans {a b c : NotifyRights}
    (h1 : a.le b = true) (h2 : b.le c = true) : a.le c = true := by
  cases a; cases b; cases c
  rename_i a1 a2 a3 b1 b2 b3 c1 c2 c3
  cases a1 <;> cases a2 <;> cases a3 <;>
    cases b1 <;> cases b2 <;> cases b3 <;>
    cases c1 <;> cases c2 <;> cases c3 <;> simp_all [NotifyRights.le]

/-- seL4-asymmetric `NotifyCap`: authorizes depositing `badge` bits masked by `badgeMask` into
`target`'s `@confluent` mailbox (`0` anchor touches) when `rights.canNotify = true`, and NEVER
confers `Call`, `Reply`, or `Grant`. -/
structure NotifyCap where
  target : VatId
  rights : NotifyRights
  badgeMask : BitVec 64
  deriving DecidableEq, Repr

namespace NotifyCap

/-- Attenuation relation on `NotifyCap`: same target, sub-rights, and bit-subset `badgeMask`. -/
def attenuates (child parent : NotifyCap) : Prop :=
  child.target = parent.target ∧
  child.rights.le parent.rights = true ∧
  (child.badgeMask &&& parent.badgeMask = child.badgeMask)

/-- Whether `cap` authorizes signalling `target` with `badge` into its `@confluent` mailbox. -/
def admitsSignal (cap : NotifyCap) (target : VatId) (badge : BitVec 64) : Bool :=
  decide (cap.target = target) && cap.rights.canNotify && decide (badge &&& cap.badgeMask = badge)

theorem attenuates_refl (cap : NotifyCap) : cap.attenuates cap :=
  ⟨rfl, NotifyRights.le_refl _, BitVec.and_self⟩

theorem attenuates_trans {a b c : NotifyCap} (h1 : a.attenuates b) (h2 : b.attenuates c) :
    a.attenuates c :=
  ⟨h1.1.trans h2.1, NotifyRights.le_trans h1.2.1 h2.2.1, by
    have e : a.badgeMask &&& c.badgeMask = (a.badgeMask &&& b.badgeMask) &&& c.badgeMask := by
      rw [h1.2.2]
    rw [e, BitVec.and_assoc, h2.2.2, h1.2.2]⟩

/-- **Attenuation never amplifies (`notifyCap_attenuate_no_amplify`):**
If `child` attenuates `parent`, then every signal `child` admits is admitted by `parent`, and
every `CapRight` `child` confers is conferred by `parent`. -/
theorem notifyCap_attenuate_no_amplify {child parent : NotifyCap} (h : child.attenuates parent) :
    (∀ target badge, child.admitsSignal target badge = true →
      parent.admitsSignal target badge = true) ∧
    (∀ right, child.rights.confers right = true → parent.rights.confers right = true) := by
  obtain ⟨ht, hle, hmask⟩ := h
  constructor
  · intro target badge hadm
    simp only [admitsSignal, Bool.and_eq_true, decide_eq_true_eq] at hadm ⊢
    obtain ⟨⟨hct, hcn⟩, hbm⟩ := hadm
    have hpn : parent.rights.canNotify = true := by
      simp only [NotifyRights.le, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hle
      rcases hle.2 with hn | hp
      · rw [hcn] at hn; cases hn
      · exact hp
    refine ⟨⟨ht.symm.trans hct, hpn⟩, ?_⟩
    calc
      badge &&& parent.badgeMask = (badge &&& child.badgeMask) &&& parent.badgeMask := by rw [hbm]
      _ = badge &&& (child.badgeMask &&& parent.badgeMask) := BitVec.and_assoc _ _ _
      _ = badge &&& child.badgeMask := by rw [hmask]
      _ = badge := hbm
  · intro right hr
    simp only [NotifyRights.le, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hle
    cases right with
    | reset =>
      simp only [NotifyRights.confers] at hr ⊢
      rcases hle.1.1 with h1 | h2
      · rw [hr] at h1; cases h1
      · exact h2
    | receive =>
      simp only [NotifyRights.confers] at hr ⊢
      rcases hle.1.2 with h1 | h2
      · rw [hr] at h1; cases h1
      · exact h2
    | notify =>
      simp only [NotifyRights.confers] at hr ⊢
      rcases hle.2 with h1 | h2
      · rw [hr] at h1; cases h1
      · exact h2
    | call | reply | grant => simp [NotifyRights.confers] at hr

end NotifyCap

/-- **Negative tooth (`tooth_notifyCap_cannot_call_or_grant`):**
1. No `NotifyCap` EVER confers `CapRight.call`, `CapRight.reply`, or `CapRight.grant`, regardless
   of its rights or `badgeMask`.
2. Stripping `canNotify` or clearing a badge bit during attenuation strictly refuses signals on
   that bit. -/
#tooth tooth_notifyCap_cannot_call_or_grant :
    (∀ cap : NotifyCap,
      cap.rights.confers .call = false ∧
      cap.rights.confers .reply = false ∧
      cap.rights.confers .grant = false) ∧
    (∀ (t : VatId),
      let recvOnly : NotifyCap := ⟨t, ⟨true, true, false⟩, BitVec.allOnes 64⟩
      let masked : NotifyCap := ⟨t, ⟨false, false, true⟩, 0x0F#64⟩
      recvOnly.admitsSignal t 1#64 = false ∧ masked.admitsSignal t 0x10#64 = false) := by
  refine ⟨fun cap => ⟨rfl, rfl, rfl⟩, fun t => ?_⟩
  simp [NotifyCap.admitsSignal]

/-- A persistent fact: read-only access to everything immutable under `pfx` in `target`. -/
structure SensoryMount where
  target : VatId
  pfx : BitPrefix
  deriving DecidableEq, Repr

structure VatState where
  mem : UmemValueTree
  /-- Linear: conserved per issuer by every step. -/
  slices : List SaysSlice
  /-- Persistent: never changed by a step. -/
  facts : List SensoryMount
  balance : Nat
  /-- Non-blocking map of concurrent pending holes (`HoleId -> PendingHole`). -/
  pendingHoles : PendingHoleMap
  /-- Who may run this vat's turns. `[]` means anyone. -/
  hosts : List Nat
  /-- Where the confluent mailbox (`ValLeaf.joined`) lives. -/
  mailbox : BitPrefix
  /-- No step takes `balance` below this. -/
  floorReserve : Nat
  deriving DecidableEq, Repr

def VatState.unitsFor (i : VatId) (vs : VatState) : Nat := unitsOf i vs.slices
def Envelope.unitsFor (i : VatId) (e : Envelope) : Nat := unitsOf i e.slices

/-- `worker says[bonded(G, bond, Δt)] stmt`: an unfinalised claim. `payValue` to `payee` is the
effect that waits for the window; `valueAtRisk` is what the worker stands to gain from a false
`stmt`; `finder` is who is paid the finder's share if the claim is refuted (in the deployed
system, the payer of the tab the receipt is billed to). `deadline` is the posting era plus `Δt`. -/
structure PendingClaim where
  worker : VatId
  finder : VatId
  stmt : Nat
  bond : Nat
  valueAtRisk : Nat
  deadline : Era
  payee : VatId
  payPort : Nat
  payValue : Nat
  payTtl : Nat
  deriving DecidableEq, Repr

def PendingClaim.locked (c : PendingClaim) : Nat := c.bond + c.payValue

structure IdealVatWorld where
  era : Era
  vats : List VatState
  soup : List Envelope
  pending : List PendingClaim
  /-- Slashed bonds that no finder is paid. Nothing in the world can spend it. -/
  treasury : Nat
  deriving DecidableEq, Repr

/-- The finder's share of a slashed bond: `SLASH_FINDER_BPS = 1_000` of `10_000`. -/
def finderShare (bond : Nat) : Nat := bond * 1000 / 10000

theorem finderShare_le (bond : Nat) : finderShare bond ≤ bond := by
  unfold finderShare; omega

/-! ### Programs -/

abbrev Refusal := Nat

/-- Everything a turn can see. `mounts` holds the sensory projections of the vat's facts. -/
structure TurnInput where
  self : VatId
  era : Era
  mem : UmemValueTree
  slices : List SaysSlice
  facts : List SensoryMount
  balance : Nat
  /-- `some holeId` when this turn resumes a suspended vat. -/
  hole : Option Nat
  mounts : List UmemValueTree
  env : Envelope

structure OutMsg where
  dest : VatId
  port : Nat
  payload : Nat
  value : Nat
  slices : List SaysSlice
  ttl : Nat
  deriving DecidableEq, Repr

inductive TurnNext where
  | done
  | await (holeId expectedPort ttl : Nat) (fallback : Fallback)
  deriving DecidableEq, Repr

/-- The durable effect a turn asks for. -/
structure TurnEffect where
  ops : List MemOp
  keepSlices : List SaysSlice
  out : List OutMsg
  next : TurnNext

/-- `scratch` is the turn's working state. The semantics never reads it. -/
structure TurnYield where
  scratch : List Nat
  effect : TurnEffect

abbrev Behavior := TurnInput → StepOutcome Refusal TurnYield

/-- The programs of a world, and the truth of the statements bonded claims are about. -/
structure Behaviors where
  turn : VatId → Behavior
  /-- The local multi-step program a vat runs between turns. -/
  burst : VatId → UmemValueTree → List MemOp
  /-- The vat's own policy for bonded speech: no host can stake a vat's balance on a claim the
  vat's program does not make. -/
  mayPost : VatId → VatState → PendingClaim → Bool
  holds : Nat → Bool

/-! ## 4. Step functions -/

def canStep (vs : VatState) (stepper : Nat) : Bool :=
  vs.hosts.isEmpty || vs.hosts.contains stepper

def mountView (w : IdealVatWorld) (m : SensoryMount) : UmemValueTree :=
  match w.vats[m.target]? with
  | some t =>
    match t.mem.getAt m.pfx with
    | some sub => sensory sub
    | none => .hole
  | none => .hole

def mkEnv (v : VatId) (era : Era) (m : OutMsg) : Envelope :=
  ⟨v, m.dest, m.port, m.payload, m.value, m.slices, era + m.ttl⟩

def outSlices (ms : List OutMsg) : List SaysSlice := ms.flatMap (·.slices)

def applyPendingHoles (era : Era) (holes : PendingHoleMap) (resolved : Option HoleId)
    (next : TurnNext) : PendingHoleMap :=
  let base := match resolved with
    | none => holes
    | some hid => holes.erase hid
  match next with
  | .done => base
  | .await h p ttl fb => base.insert ⟨h, p, era + ttl, fb⟩

/-- Check a requested effect against the vat's resources and build the new state. -/
def commitEffect (era : Era) (v : VatId) (vs : VatState) (env : Envelope)
    (resolved : Option HoleId) (eff : TurnEffect) :
    Option (VatState × List Envelope) :=
  match runOps eff.ops vs.mem with
  | none => none
  | some mem' =>
    if sumBy OutMsg.value eff.out + vs.floorReserve ≤ vs.balance + env.value ∧
        slicesBalanced (vs.slices ++ env.slices) (eff.keepSlices ++ outSlices eff.out) = true then
      some ({ vs with
                mem := mem'
                slices := eff.keepSlices
                balance := vs.balance + env.value - sumBy OutMsg.value eff.out
                pendingHoles := applyPendingHoles era vs.pendingHoles resolved eff.next },
            eff.out.map (mkEnv v era))
    else none

/-- The refusal recorded when a program asks for an effect its resources do not cover. -/
def guardRefusal : Refusal := 0

def turnInput (w : IdealVatWorld) (v : VatId) (vs : VatState) (env : Envelope)
    (hole : Option Nat) : TurnInput :=
  ⟨v, w.era, vs.mem, vs.slices, vs.facts, vs.balance, hole, vs.facts.map (mountView w), env⟩

/-- Run vat `v`'s program on `env`. -/
def runTurn (B : Behaviors) (w : IdealVatWorld) (v : VatId) (vs : VatState) (env : Envelope)
    (hole : Option Nat) : StepOutcome Refusal (VatState × List Envelope) :=
  match B.turn v (turnInput w v vs env hole) with
  | .refused r => .refused r
  | .accepted y =>
    match commitEffect w.era v vs env hole y.effect with
    | some res => .accepted res
    | none => .refused guardRefusal

def installTurn (w : IdealVatWorld) (v : VatId) (env : Envelope) (vs' : VatState)
    (outs : List Envelope) : IdealVatWorld :=
  { w with vats := w.vats.set v vs', soup := w.soup.erase env ++ outs }

/-- A non-blocking turn that ends without opening a new hole (`pendingHoles` preserved).
Holding pending holes NEVER blocks unrelated turns on the vat! -/
def turnStep (B : Behaviors) (w : IdealVatWorld) (v stepper : Nat) (env : Envelope) :
    Option IdealVatWorld :=
  match w.vats[v]? with
  | none => none
  | some vs =>
    if canStep vs stepper = true ∧ env ∈ w.soup ∧ env.dest = v ∧
        env.port ≠ confluentPort then
      match runTurn B w v vs env none with
      | .refused _ => some w
      | .accepted (vs', outs) =>
        if vs'.pendingHoles = vs.pendingHoles then some (installTurn w v env vs' outs) else none
    else none

/-- A non-blocking turn that registers a new pending hole into `vs.pendingHoles` while keeping
all existing pending holes intact and keeping the vat live for concurrent turns! -/
def suspendStep (B : Behaviors) (w : IdealVatWorld) (v stepper : Nat) (env : Envelope) :
    Option IdealVatWorld :=
  match w.vats[v]? with
  | none => none
  | some vs =>
    if canStep vs stepper = true ∧ env ∈ w.soup ∧ env.dest = v ∧
        env.port ≠ confluentPort then
      match runTurn B w v vs env none with
      | .refused _ => none
      | .accepted (vs', outs) =>
        if vs'.pendingHoles ≠ vs.pendingHoles then some (installTurn w v env vs' outs) else none
    else none

/-- Resolve a specific pending hole `hid` in `vs.pendingHoles` when its reply arrives no later
than `ph.expiryEra`, removing ONLY `hid` and leaving all sibling pending holes intact. -/
def resumeStep (B : Behaviors) (w : IdealVatWorld) (v stepper : Nat) (hid : HoleId)
    (env : Envelope) : Option IdealVatWorld :=
  match w.vats[v]? with
  | none => none
  | some vs =>
    match vs.pendingHoles.lookup hid with
    | none => none
    | some ph =>
      if canStep vs stepper = true ∧ env ∈ w.soup ∧ env.dest = v ∧
          env.port = ph.expectedPort ∧ w.era ≤ ph.expiryEra then
        match runTurn B w v vs env (some hid) with
        | .refused _ => some w
        | .accepted (vs', outs) => some (installTurn w v env vs' outs)
      else none

/-- Timeout eviction for a single expired pending hole `hid`: removes `hid` from `pendingHoles`
and delivers its fallback without disturbing sibling pending holes. Needs no host or peer. -/
def timeoutStep (w : IdealVatWorld) (v : VatId) (hid : HoleId) : Option IdealVatWorld :=
  match w.vats[v]? with
  | none => none
  | some vs =>
    match vs.pendingHoles.lookup hid with
    | none => none
    | some ph =>
      if ph.expiryEra < w.era then
        some { w with
                vats := w.vats.set v { vs with pendingHoles := vs.pendingHoles.erase hid }
                soup := w.soup ++
                  [⟨v, v, ph.onTimeoutFallback.port, ph.onTimeoutFallback.payload, 0, [], w.era⟩] }
      else none

/-- Clock-wheel bucket eviction step: evicts all expired holes in bucket `bucketIdx` at stride
`stride` in one sweep, enqueuing their zero-value fallback envelopes. Needs no host or peer. -/
def evictBucketStep (w : IdealVatWorld) (v : VatId) (stride bucketIdx : Nat) :
    Option IdealVatWorld :=
  if stride = 0 then none
  else
    match w.vats[v]? with
    | none => none
    | some vs =>
      let (rem, evicted) := vs.pendingHoles.evictBucket stride bucketIdx w.era
      if evicted.isEmpty then none
      else
        let fbs := evicted.map fun ph =>
          ⟨v, v, ph.onTimeoutFallback.port, ph.onTimeoutFallback.payload, 0, [], w.era⟩
        some { w with
                vats := w.vats.set v { vs with pendingHoles := rem }
                soup := w.soup ++ fbs }

/-- A local burst: all of `B.burst`'s operations or none of them. Non-blocking even when
`vs.pendingHoles` is non-empty! -/
def burstStep (B : Behaviors) (w : IdealVatWorld) (v stepper : Nat) : Option IdealVatWorld :=
  match w.vats[v]? with
  | none => none
  | some vs =>
    if canStep vs stepper = true then
      match runOps (B.burst v vs.mem) vs.mem with
      | none => some w
      | some mem' => some { w with vats := w.vats.set v { vs with mem := mem' } }
    else none

def joinMailbox (vs : VatState) (x : Nat) : Option UmemValueTree :=
  (MemOp.joinAt vs.mailbox x).apply vs.mem

/-- Join the payload into the mailbox and add the value. Needs neither empty `pendingHoles` nor a host. -/
def deposit (vs : VatState) (e : Envelope) : Option VatState :=
  (joinMailbox vs e.payload).map fun m => { vs with mem := m, balance := vs.balance + e.value }

/-- seL4-asymmetric `NotifyCap` signal step: deposits `badge` directly into `cap.target`'s
`@confluent` mailbox with `0` anchor touches, `0` value change, and `0` slice change. -/
def notifyStep (w : IdealVatWorld) (cap : NotifyCap) (badge : BitVec 64) :
    Option IdealVatWorld :=
  if cap.admitsSignal cap.target badge = true then
    match w.vats[cap.target]? with
    | none => none
    | some vs =>
      (joinMailbox vs badge.toNat).map fun m =>
        { w with vats := w.vats.set cap.target { vs with mem := m } }
  else none

def confluentStep (w : IdealVatWorld) (e : Envelope) : Option IdealVatWorld :=
  if e ∈ w.soup ∧ e.port = confluentPort ∧ e.slices = [] then
    match w.vats[e.dest]? with
    | none => none
    | some vs =>
      (deposit vs e).map fun vs' =>
        { w with vats := w.vats.set e.dest vs', soup := w.soup.erase e }
  else none

/-- Add value and slices to a vat. -/
def credit (w : IdealVatWorld) (v : VatId) (amt : Nat) (sl : List SaysSlice) :
    Option IdealVatWorld :=
  match w.vats[v]? with
  | none => none
  | some vs =>
    some { w with
            vats := w.vats.set v { vs with balance := vs.balance + amt, slices := vs.slices ++ sl } }

/-- An envelope past its expiry returns what it carries to its origin. -/
def bounceStep (w : IdealVatWorld) (e : Envelope) : Option IdealVatWorld :=
  if e ∈ w.soup ∧ e.expiry < w.era then
    (credit w e.origin e.value e.slices).map fun w1 => { w1 with soup := w1.soup.erase e }
  else none

/-- Post a bonded claim. The bond must cover the value at risk, the vat's own program must make
the claim, and bond plus effect leave the floor reserve intact. -/
def postStep (B : Behaviors) (w : IdealVatWorld) (v stepper : Nat) (c : PendingClaim) :
    Option IdealVatWorld :=
  match w.vats[v]? with
  | none => none
  | some vs =>
    if canStep vs stepper = true ∧ c.worker = v ∧
        B.mayPost v vs c = true ∧ c.valueAtRisk ≤ c.bond ∧ w.era < c.deadline ∧
        c.locked + vs.floorReserve ≤ vs.balance then
      some { w with
              vats := w.vats.set v { vs with balance := vs.balance - c.locked }
              pending := c :: w.pending }
    else none

/-- The window has passed and the statement holds: the bond returns, the effect is released. -/
def finalizeStep (B : Behaviors) (w : IdealVatWorld) (c : PendingClaim) : Option IdealVatWorld :=
  if c ∈ w.pending ∧ c.deadline ≤ w.era ∧ B.holds c.stmt = true then
    (credit w c.worker c.bond []).map fun w1 =>
      { w1 with
          soup := w1.soup ++ [⟨c.worker, c.payee, c.payPort, c.stmt, c.payValue, [], w.era + c.payTtl⟩]
          pending := w1.pending.erase c }
  else none

/-- The statement is false and the window is open. The effect is cancelled before it pays out
(its value returns to the worker) and the worker forfeits the bond: the finder's share to
`c.finder`, the rest to the treasury. Nobody is made whole by this step; what it guarantees is
that the false claim never took effect and cost its author at least `valueAtRisk`. -/
def slashStep (B : Behaviors) (w : IdealVatWorld) (c : PendingClaim) : Option IdealVatWorld :=
  if c ∈ w.pending ∧ w.era < c.deadline ∧ B.holds c.stmt = false then
    match credit w c.finder (finderShare c.bond) [] with
    | none => none
    | some w1 =>
      (credit w1 c.worker c.payValue []).map fun w2 =>
        { w2 with
            pending := w2.pending.erase c
            treasury := w2.treasury + (c.bond - finderShare c.bond) }
  else none

/-- **Outside the ideal world.** The statement is false, the window has passed and nobody
refuted it: the claim finalises exactly as a true one would. `IdealStep` has no such rule. It is
defined here so that the assumption that excludes it has a name (`HonestWatcherWithin`) and the
world without that assumption has a semantics (`UnwatchedStep`). -/
def unrefutedFalseStep (B : Behaviors) (w : IdealVatWorld) (c : PendingClaim) :
    Option IdealVatWorld :=
  if c ∈ w.pending ∧ c.deadline ≤ w.era ∧ B.holds c.stmt = false then
    (credit w c.worker c.bond []).map fun w1 =>
      { w1 with
          soup := w1.soup ++ [⟨c.worker, c.payee, c.payPort, c.stmt, c.payValue, [], w.era + c.payTtl⟩]
          pending := w1.pending.erase c }
  else none

def tick (w : IdealVatWorld) : IdealVatWorld := { w with era := w.era + 1 }

/-! ## 5. The transition relation -/

inductive IdealStep (B : Behaviors) : IdealVatWorld → IdealVatWorld → Prop where
  | step_turn {w w' : IdealVatWorld} (v stepper : Nat) (env : Envelope) :
      turnStep B w v stepper env = some w' → IdealStep B w w'
  | step_burst {w w' : IdealVatWorld} (v stepper : Nat) :
      burstStep B w v stepper = some w' → IdealStep B w w'
  | step_confluent {w w' : IdealVatWorld} (env : Envelope) :
      confluentStep w env = some w' → IdealStep B w w'
  | step_suspend {w w' : IdealVatWorld} (v stepper : Nat) (env : Envelope) :
      suspendStep B w v stepper env = some w' → IdealStep B w w'
  | step_resume {w w' : IdealVatWorld} (v stepper : Nat) (hid : HoleId) (env : Envelope) :
      resumeStep B w v stepper hid env = some w' → IdealStep B w w'
  | step_timeout {w w' : IdealVatWorld} (v : VatId) (hid : HoleId) :
      timeoutStep w v hid = some w' → IdealStep B w w'
  | step_evict_bucket {w w' : IdealVatWorld} (v : VatId) (stride bucketIdx : Nat) :
      evictBucketStep w v stride bucketIdx = some w' → IdealStep B w w'
  | step_notify {w w' : IdealVatWorld} (cap : NotifyCap) (badge : BitVec 64) :
      notifyStep w cap badge = some w' → IdealStep B w w'
  | step_optimistic_post {w w' : IdealVatWorld} (v stepper : Nat) (c : PendingClaim) :
      postStep B w v stepper c = some w' → IdealStep B w w'
  | step_optimistic_finalize {w w' : IdealVatWorld} (c : PendingClaim) :
      finalizeStep B w c = some w' → IdealStep B w w'
  | step_optimistic_slash {w w' : IdealVatWorld} (c : PendingClaim) :
      slashStep B w c = some w' → IdealStep B w w'
  | step_bounce {w w' : IdealVatWorld} (env : Envelope) :
      bounceStep w env = some w' → IdealStep B w w'
  | step_tick (w : IdealVatWorld) : IdealStep B w (tick w)

inductive IdealSteps (B : Behaviors) : IdealVatWorld → IdealVatWorld → Prop where
  | refl (w : IdealVatWorld) : IdealSteps B w w
  | tail {w1 w2 w3 : IdealVatWorld} : IdealSteps B w1 w2 → IdealStep B w2 w3 → IdealSteps B w1 w3

theorem IdealSteps.trans {B : Behaviors} {w1 w2 w3 : IdealVatWorld}
    (h1 : IdealSteps B w1 w2) (h2 : IdealSteps B w2 w3) : IdealSteps B w1 w3 := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact .tail ih hs

/-- The same relation as a labelled, executable step. -/
inductive Action where
  | turn (v stepper : Nat) (env : Envelope)
  | burst (v stepper : Nat)
  | confluent (env : Envelope)
  | suspend (v stepper : Nat) (env : Envelope)
  | resume (v stepper : Nat) (hid : HoleId) (env : Envelope)
  | timeout (v : VatId) (hid : HoleId)
  | evictBucket (v : VatId) (stride bucketIdx : Nat)
  | notify (cap : NotifyCap) (badge : BitVec 64)
  | post (v stepper : Nat) (c : PendingClaim)
  | finalize (c : PendingClaim)
  | slash (c : PendingClaim)
  | bounce (env : Envelope)
  | tick
  deriving DecidableEq, Repr

def applyAction (B : Behaviors) (w : IdealVatWorld) : Action → Option IdealVatWorld
  | .turn v s env => turnStep B w v s env
  | .burst v s => burstStep B w v s
  | .confluent env => confluentStep w env
  | .suspend v s env => suspendStep B w v s env
  | .resume v s hid env => resumeStep B w v s hid env
  | .timeout v hid => timeoutStep w v hid
  | .evictBucket v stride b => evictBucketStep w v stride b
  | .notify cap badge => notifyStep w cap badge
  | .post v s c => postStep B w v s c
  | .finalize c => finalizeStep B w c
  | .slash c => slashStep B w c
  | .bounce env => bounceStep w env
  | .tick => some (tick w)

theorem idealStep_iff (B : Behaviors) (w w' : IdealVatWorld) :
    IdealStep B w w' ↔ ∃ a, applyAction B w a = some w' := by
  constructor
  · intro h
    cases h with
    | step_turn v s env h => exact ⟨.turn v s env, h⟩
    | step_burst v s h => exact ⟨.burst v s, h⟩
    | step_confluent env h => exact ⟨.confluent env, h⟩
    | step_suspend v s env h => exact ⟨.suspend v s env, h⟩
    | step_resume v s hid env h => exact ⟨.resume v s hid env, h⟩
    | step_timeout v hid h => exact ⟨.timeout v hid, h⟩
    | step_evict_bucket v stride b h => exact ⟨.evictBucket v stride b, h⟩
    | step_notify cap badge h => exact ⟨.notify cap badge, h⟩
    | step_optimistic_post v s c h => exact ⟨.post v s c, h⟩
    | step_optimistic_finalize c h => exact ⟨.finalize c, h⟩
    | step_optimistic_slash c h => exact ⟨.slash c, h⟩
    | step_bounce env h => exact ⟨.bounce env, h⟩
    | step_tick => exact ⟨.tick, rfl⟩
  · rintro ⟨a, h⟩
    cases a with
    | turn v s env => exact .step_turn v s env h
    | burst v s => exact .step_burst v s h
    | confluent env => exact .step_confluent env h
    | suspend v s env => exact .step_suspend v s env h
    | resume v s hid env => exact .step_resume v s hid env h
    | timeout v hid => exact .step_timeout v hid h
    | evictBucket v stride b => exact .step_evict_bucket v stride b h
    | notify cap badge => exact .step_notify cap badge h
    | post v s c => exact .step_optimistic_post v s c h
    | finalize c => exact .step_optimistic_finalize c h
    | slash c => exact .step_optimistic_slash c h
    | bounce env => exact .step_bounce env h
    | tick =>
      simp only [applyAction, Option.some.injEq] at h
      subst h; exact .step_tick w

def runActions (B : Behaviors) : List Action → IdealVatWorld → Option IdealVatWorld
  | [], w => some w
  | a :: as, w =>
    match applyAction B w a with
    | none => none
    | some w1 => runActions B as w1

theorem runActions_sound (B : Behaviors) :
    ∀ (as : List Action) (w w' : IdealVatWorld), runActions B as w = some w' → IdealSteps B w w'
  | [], w, w', h => by
    simp only [runActions, Option.some.injEq] at h
    subst h; exact .refl w
  | a :: as, w, w', h => by
    simp only [runActions] at h
    cases ha : applyAction B w a with
    | none => simp [ha] at h
    | some w1 =>
      simp only [ha] at h
      exact IdealSteps.trans (.tail (.refl w) ((idealStep_iff B w w1).mpr ⟨a, ha⟩))
        (runActions_sound B as w1 w' h)

/-! ## 6. Characterising the step functions -/

/-- What an accepted turn guarantees about the new vat state and the envelopes it emits. -/
theorem runTurn_accepted {B : Behaviors} {w : IdealVatWorld} {v : VatId} {vs vs' : VatState}
    {env : Envelope} {hole : Option Nat} {outs : List Envelope}
    (h : runTurn B w v vs env hole = .accepted (vs', outs)) :
    (∃ ops, runOps ops vs.mem = some vs'.mem) ∧
    vs'.balance + sumBy Envelope.value outs = vs.balance + env.value ∧
    (∀ i, vs'.unitsFor i + sumBy (Envelope.unitsFor i) outs = vs.unitsFor i + env.unitsFor i) ∧
    vs'.floorReserve ≤ vs'.balance ∧
    vs'.facts = vs.facts ∧ vs'.hosts = vs.hosts ∧ vs'.mailbox = vs.mailbox ∧
    vs'.floorReserve = vs.floorReserve := by
  unfold runTurn at h
  cases hb : B.turn v (turnInput w v vs env hole) with
  | refused r => simp [hb] at h
  | accepted y =>
    simp only [hb] at h
    cases hc : commitEffect w.era v vs env hole y.effect with
    | none => simp [hc] at h
    | some res =>
      simp only [hc, StepOutcome.accepted.injEq] at h
      subst h
      unfold commitEffect at hc
      cases hr : runOps y.effect.ops vs.mem with
      | none => simp [hr] at hc
      | some mem' =>
        simp only [hr] at hc
        split at hc
        · rename_i hg
          simp only [Option.some.injEq, Prod.mk.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          have hval : ∀ (ms : List OutMsg),
              sumBy Envelope.value (ms.map (mkEnv v w.era)) = sumBy OutMsg.value ms := by
            intro ms
            induction ms with
            | nil => rfl
            | cons m r ih => simp only [List.map_cons, sumBy_cons, ih, mkEnv]
          have hun : ∀ (i : VatId) (ms : List OutMsg),
              sumBy (Envelope.unitsFor i) (ms.map (mkEnv v w.era)) = unitsOf i (outSlices ms) := by
            intro i ms
            induction ms with
            | nil => rfl
            | cons m r ih =>
              simp only [List.map_cons, sumBy_cons, ih, outSlices, List.flatMap_cons,
                unitsOf_append, Envelope.unitsFor, mkEnv]
          refine ⟨⟨_, hr⟩, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
          · simp only [hval]; omega
          · intro i
            have hb := slicesBalanced_sound hg.2 i
            simp only [unitsOf_append] at hb
            simp only [VatState.unitsFor, Envelope.unitsFor, hun]
            omega
          · show vs.floorReserve ≤ vs.balance + env.value - sumBy OutMsg.value y.effect.out
            omega
        · cases hc

/-- The shape shared by `turnStep`, `suspendStep` and `resumeStep`. -/
def TurnLike (B : Behaviors) (w : IdealVatWorld) (v : VatId) (env : Envelope)
    (w' : IdealVatWorld) : Prop :=
  w' = w ∨ ∃ (vs vs' : VatState) (outs : List Envelope) (hole : Option Nat),
    w.vats[v]? = some vs ∧ env ∈ w.soup ∧
    runTurn B w v vs env hole = .accepted (vs', outs) ∧ w' = installTurn w v env vs' outs

theorem turnStep_turnLike {B : Behaviors} {w w' : IdealVatWorld} {v s : Nat} {env : Envelope}
    (h : turnStep B w v s env = some w') : TurnLike B w v env w' := by
  unfold turnStep at h
  cases hv : w.vats[v]? with
  | none => simp [hv] at h
  | some vs =>
    simp only [hv] at h
    split at h
    · rename_i hg
      cases hr : runTurn B w v vs env none with
      | refused r =>
        simp only [hr, Option.some.injEq] at h
        exact .inl h.symm
      | accepted res =>
        obtain ⟨vs', outs⟩ := res
        simp only [hr] at h
        split at h
        · simp only [Option.some.injEq] at h
          exact .inr ⟨vs, vs', outs, none, hv, hg.2.1, hr, h.symm⟩
        · cases h
    · cases h

theorem suspendStep_turnLike {B : Behaviors} {w w' : IdealVatWorld} {v s : Nat} {env : Envelope}
    (h : suspendStep B w v s env = some w') : TurnLike B w v env w' := by
  unfold suspendStep at h
  cases hv : w.vats[v]? with
  | none => simp [hv] at h
  | some vs =>
    simp only [hv] at h
    split at h
    · rename_i hg
      cases hr : runTurn B w v vs env none with
      | refused r => simp [hr] at h
      | accepted res =>
        obtain ⟨vs', outs⟩ := res
        simp only [hr] at h
        split at h
        · simp only [Option.some.injEq] at h
          exact .inr ⟨vs, vs', outs, none, hv, hg.2.1, hr, h.symm⟩
        · cases h
    · cases h

theorem resumeStep_turnLike {B : Behaviors} {w w' : IdealVatWorld} {v s : Nat} {hid : HoleId}
    {env : Envelope} (h : resumeStep B w v s hid env = some w') : TurnLike B w v env w' := by
  unfold resumeStep at h
  cases hv : w.vats[v]? with
  | none => simp [hv] at h
  | some vs =>
    simp only [hv] at h
    cases hlu : vs.pendingHoles.lookup hid with
    | none => simp [hlu] at h
    | some ph =>
      simp only [hlu] at h
      split at h
      · rename_i hg
        cases hr : runTurn B w v vs env (some hid) with
        | refused r =>
          simp only [hr, Option.some.injEq] at h
          exact .inl h.symm
        | accepted res =>
          obtain ⟨vs', outs⟩ := res
          simp only [hr, Option.some.injEq] at h
          exact .inr ⟨vs, vs', outs, some hid, hv, hg.2.1, hr, h.symm⟩
      · cases h

theorem credit_spec {w w' : IdealVatWorld} {v : VatId} {amt : Nat} {sl : List SaysSlice}
    (h : credit w v amt sl = some w') :
    ∃ vs, w.vats[v]? = some vs ∧
      w' = { w with
              vats := w.vats.set v { vs with balance := vs.balance + amt, slices := vs.slices ++ sl } } := by
  unfold credit at h
  cases hv : w.vats[v]? with
  | none => simp [hv] at h
  | some vs =>
    simp only [hv, Option.some.injEq] at h
    exact ⟨vs, rfl, h.symm⟩

/-! ## Attack list

Each attack below is a trace. The ideal world either has no such trace, or has it only outside
an assumption that is named.

1. **Rerolling keeper.** A keeper of a hostless vat reruns a turn hoping for a different thought.
   *Forbidden.* The stepper is not an input of `runTurn`: `commonsMind_any_keeper_steps`. A keeper
   chooses which enabled envelope to deliver and when. For confluent mail the order does not
   matter (`vat_confluent_diamond`). For ordinary turns the order is the keeper's, so a program
   that needs one must read it from its own state (the sealed inbox frontier of
   `CommonsMindModel`), and any sampling randomness must arrive in the envelope or the state:
   `TurnInput` has no other source.
2. **State-withholding host.** Every host of a hosted vat stops. *Admitted, and contained.*
   Turns, bursts and claims of that vat need a host (`withholding_host_blocks_own_steps_only`);
   deposits into it, timeouts of peers waiting on it and bounces of mail sent to it need none
   (`confluentStep`, `timeoutStep`, `bounceStep` take no stepper). The vat's own progress is a
   liveness property under the assumption that some host steps; nobody else's funds wait on it.
3. **Peer vanishes inside a cut.** *Forbidden to lock anything:*
   `vat_suspended_no_permanent_lock`, `envelope_no_permanent_lock`,
   `tooth_without_timeout_the_cut_deadlocks`.
4. **Unrefuted false optimistic claim.** *Not an `IdealStep`.* It is
   `UnwatchedStep.step_optimistic_unrefuted_false`, excluded exactly by `HonestWatcherWithin`
   (`watched_step_is_ideal`); the trace is `tooth_unwatched_false_claim_finalizes`.
5. **Under-bonded claim.** *Forbidden:* `tooth_bond_below_value_at_risk`.
6. **Minting value or budget, mail pump.** *Forbidden:* `vat_value_and_slice_conservation`,
   `tooth_gapped_says_hull_forges_units`.
7. **Writing through a read-only mount.** *Forbidden:* `vat_sensory_confinement`,
   `tooth_bang_leaking_rw_breaks_confinement`.
8. **Fabricated spine tip.** The ideal world has no roots to fabricate. This is an attack on the
   realisation: `RefinementContract.realizes_root_binding` and
   `RefinementContract.zk_prefix_spine_extracts_framed_transition`. -/

/-! ## 7. Value and slice conservation -/

/-- All value in the world: balances, envelopes in transit, bonds and unfinalised effects. -/
def worldValue (w : IdealVatWorld) : Nat :=
  sumBy VatState.balance w.vats + sumBy Envelope.value w.soup +
    sumBy PendingClaim.locked w.pending + w.treasury

/-- All units issued by `i`: held by vats or in transit. -/
def worldUnits (i : VatId) (w : IdealVatWorld) : Nat :=
  sumBy (VatState.unitsFor i) w.vats + sumBy (Envelope.unitsFor i) w.soup

def Conserved (w w' : IdealVatWorld) : Prop :=
  worldValue w' = worldValue w ∧ ∀ i, worldUnits i w' = worldUnits i w

theorem turnLike_conserved {B : Behaviors} {w w' : IdealVatWorld} {v : VatId} {env : Envelope}
    (h : TurnLike B w v env w') : Conserved w w' := by
  rcases h with rfl | ⟨vs, vs', outs, hole, hv, he, hr, rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · obtain ⟨_, hbal, hun, _⟩ := runTurn_accepted hr
    refine ⟨?_, fun i => ?_⟩
    · have h1 := sumBy_set VatState.balance vs' hv
      have h2 := sumBy_erase Envelope.value he
      simp only [worldValue, installTurn, sumBy_append]
      omega
    · have h1 := sumBy_set (VatState.unitsFor i) vs' hv
      have h2 := sumBy_erase (Envelope.unitsFor i) he
      have h3 := hun i
      simp only [worldUnits, installTurn, sumBy_append]
      omega

theorem credit_sums {w w' : IdealVatWorld} {v : VatId} {amt : Nat} {sl : List SaysSlice}
    (h : credit w v amt sl = some w') :
    sumBy VatState.balance w'.vats = sumBy VatState.balance w.vats + amt ∧
    (∀ i, sumBy (VatState.unitsFor i) w'.vats = sumBy (VatState.unitsFor i) w.vats + unitsOf i sl) ∧
    w'.soup = w.soup ∧ w'.pending = w.pending ∧ w'.era = w.era ∧ w'.treasury = w.treasury := by
  obtain ⟨vs, hv, rfl⟩ := credit_spec h
  refine ⟨?_, fun i => ?_, rfl, rfl, rfl, rfl⟩
  · have := sumBy_set VatState.balance
      { vs with balance := vs.balance + amt, slices := vs.slices ++ sl } hv
    simp only at this ⊢
    omega
  · have := sumBy_set (VatState.unitsFor i)
      { vs with balance := vs.balance + amt, slices := vs.slices ++ sl } hv
    simp only [VatState.unitsFor, unitsOf_append] at this ⊢
    omega

theorem unitsOf_nil (i : VatId) : unitsOf i [] = 0 := rfl

/-- **Conservation.** No step creates or destroys value, and no step creates or destroys a unit
of any issuer's budget. -/
theorem vat_value_and_slice_conservation {B : Behaviors} {w w' : IdealVatWorld}
    (h : IdealStep B w w') :
    worldValue w' = worldValue w ∧ ∀ i, worldUnits i w' = worldUnits i w := by
  cases h with
  | step_turn v s env h => exact turnLike_conserved (turnStep_turnLike h)
  | step_suspend v s env h => exact turnLike_conserved (suspendStep_turnLike h)
  | step_resume v s hid env h => exact turnLike_conserved (resumeStep_turnLike h)
  | step_tick => exact ⟨rfl, fun _ => rfl⟩
  | step_burst v s h =>
    unfold burstStep at h
    cases hv : w.vats[v]? with
    | none => simp [hv] at h
    | some vs =>
      simp only [hv] at h
      split at h
      · cases hr : runOps (B.burst v vs.mem) vs.mem with
        | none =>
          simp only [hr, Option.some.injEq] at h
          subst h; exact ⟨rfl, fun _ => rfl⟩
        | some mem' =>
          simp only [hr, Option.some.injEq] at h
          subst h
          refine ⟨?_, fun i => ?_⟩
          · have := sumBy_set VatState.balance { vs with mem := mem' } hv
            simp only [worldValue] at this ⊢
            omega
          · have := sumBy_set (VatState.unitsFor i) { vs with mem := mem' } hv
            simp only [worldUnits, VatState.unitsFor] at this ⊢
            omega
      · cases h
  | step_confluent e h =>
    unfold confluentStep at h
    split at h
    · rename_i hg
      cases hv : w.vats[e.dest]? with
      | none => simp [hv] at h
      | some vs =>
        simp only [hv, Option.map_eq_some_iff] at h
        obtain ⟨vs', hd, rfl⟩ := h
        simp only [deposit, Option.map_eq_some_iff] at hd
        obtain ⟨m, _, rfl⟩ := hd
        refine ⟨?_, fun i => ?_⟩
        · have h1 := sumBy_set VatState.balance
            { vs with mem := m, balance := vs.balance + e.value } hv
          have h2 := sumBy_erase Envelope.value hg.1
          simp only [worldValue] at h1 ⊢
          omega
        · have h1 := sumBy_set (VatState.unitsFor i)
            { vs with mem := m, balance := vs.balance + e.value } hv
          have h2 := sumBy_erase (Envelope.unitsFor i) hg.1
          have h3 : e.unitsFor i = 0 := by simp [Envelope.unitsFor, hg.2.2, unitsOf_nil]
          simp only [worldUnits, VatState.unitsFor] at h1 ⊢
          omega
    · cases h
  | step_timeout v hid h =>
    unfold timeoutStep at h
    cases hv : w.vats[v]? with
    | none => simp [hv] at h
    | some vs =>
      simp only [hv] at h
      cases hlu : vs.pendingHoles.lookup hid with
      | none => simp [hlu] at h
      | some ph =>
        simp only [hlu] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          refine ⟨?_, fun i => ?_⟩
          · have := sumBy_set VatState.balance
              { vs with pendingHoles := vs.pendingHoles.erase hid } hv
            simp only [worldValue, sumBy_append, sumBy_cons, sumBy_nil] at this ⊢
            omega
          · have := sumBy_set (VatState.unitsFor i)
              { vs with pendingHoles := vs.pendingHoles.erase hid } hv
            simp only [worldUnits, sumBy_append, sumBy_cons, sumBy_nil, VatState.unitsFor,
              Envelope.unitsFor, unitsOf_nil] at this ⊢
            omega
        · cases h
  | step_evict_bucket v stride b h =>
    unfold evictBucketStep at h
    split at h
    · cases h
    · cases hv : w.vats[v]? with
      | none => simp [hv] at h
      | some vs =>
        simp only [hv] at h
        split at h
        · cases h
        · simp only [Option.some.injEq] at h
          subst h
          have hzeroVal : ∀ (ls : List PendingHole),
              sumBy Envelope.value (ls.map fun ph =>
                ⟨v, v, ph.onTimeoutFallback.port, ph.onTimeoutFallback.payload, 0, [], w.era⟩) = 0 := by
            intro ls; induction ls with
            | nil => rfl
            | cons _ r ih => simp [ih]
          have hzeroUn : ∀ (i : VatId) (ls : List PendingHole),
              sumBy (Envelope.unitsFor i) (ls.map fun ph =>
                ⟨v, v, ph.onTimeoutFallback.port, ph.onTimeoutFallback.payload, 0, [], w.era⟩) = 0 := by
            intro i ls; induction ls with
            | nil => rfl
            | cons _ r ih => simp [Envelope.unitsFor, unitsOf_nil, ih]
          refine ⟨?_, fun i => ?_⟩
          · have := sumBy_set VatState.balance
              { vs with pendingHoles := (vs.pendingHoles.evictBucket stride b w.era).1 } hv
            simp only [worldValue, sumBy_append, hzeroVal] at this ⊢
            omega
          · have := sumBy_set (VatState.unitsFor i)
              { vs with pendingHoles := (vs.pendingHoles.evictBucket stride b w.era).1 } hv
            simp only [worldUnits, sumBy_append, hzeroUn, VatState.unitsFor] at this ⊢
            omega
  | step_notify cap badge h =>
    unfold notifyStep at h
    split at h
    · cases hv : w.vats[cap.target]? with
      | none => simp [hv] at h
      | some vs =>
        simp only [hv, Option.map_eq_some_iff] at h
        obtain ⟨m, _, rfl⟩ := h
        refine ⟨?_, fun i => ?_⟩
        · have := sumBy_set VatState.balance { vs with mem := m } hv
          simp only [worldValue] at this ⊢
          omega
        · have := sumBy_set (VatState.unitsFor i) { vs with mem := m } hv
          simp only [worldUnits, VatState.unitsFor] at this ⊢
          omega
    · cases h
  | step_optimistic_post v s c h =>
    unfold postStep at h
    cases hv : w.vats[v]? with
    | none => simp [hv] at h
    | some vs =>
      simp only [hv] at h
      split at h
      · rename_i hg
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨?_, fun i => ?_⟩
        · have := sumBy_set VatState.balance { vs with balance := vs.balance - c.locked } hv
          have hle := hg.2.2.2.2.2
          simp only [worldValue, sumBy_cons] at this ⊢
          omega
        · have := sumBy_set (VatState.unitsFor i) { vs with balance := vs.balance - c.locked } hv
          simp only [worldUnits, VatState.unitsFor] at this ⊢
          omega
      · cases h
  | step_optimistic_finalize c h =>
    unfold finalizeStep at h
    split at h
    · rename_i hg
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨w1, hc, rfl⟩ := h
      obtain ⟨hb, hu, hs, hp, _, ht⟩ := credit_sums hc
      refine ⟨?_, fun i => ?_⟩
      · have h2 := sumBy_erase PendingClaim.locked hg.1
        simp only [worldValue, sumBy_append, sumBy_cons, sumBy_nil, hb, hs, hp, ht,
          PendingClaim.locked] at h2 ⊢
        omega
      · have := hu i
        simp only [worldUnits, sumBy_append, sumBy_cons, sumBy_nil, hs, Envelope.unitsFor,
          unitsOf_nil] at this ⊢
        omega
    · cases h
  | step_optimistic_slash c h =>
    unfold slashStep at h
    split at h
    · rename_i hg
      cases hc1 : credit w c.finder (finderShare c.bond) [] with
      | none => simp [hc1] at h
      | some w1 =>
        simp only [hc1, Option.map_eq_some_iff] at h
        obtain ⟨w2, hc2, rfl⟩ := h
        obtain ⟨hb1, hu1, hs1, hp1, _, ht1⟩ := credit_sums hc1
        obtain ⟨hb2, hu2, hs2, hp2, _, ht2⟩ := credit_sums hc2
        refine ⟨?_, fun i => ?_⟩
        · have h2 := sumBy_erase PendingClaim.locked hg.1
          have h3 := finderShare_le c.bond
          simp only [worldValue, hb2, hb1, hs2, hs1, hp2, hp1, ht2, ht1,
            PendingClaim.locked] at h2 ⊢
          omega
        · have h1 := hu1 i
          have h2 := hu2 i
          simp only [worldUnits, hs2, hs1, unitsOf_nil] at h1 h2 ⊢
          omega
    · cases h
  | step_bounce e h =>
    unfold bounceStep at h
    split at h
    · rename_i hg
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨w1, hc, rfl⟩ := h
      obtain ⟨hb, hu, hs, hp, _, ht⟩ := credit_sums hc
      refine ⟨?_, fun i => ?_⟩
      · have h2 := sumBy_erase Envelope.value hg.1
        simp only [worldValue, hb, hs, hp, ht] at h2 ⊢
        omega
      · have h1 := hu i
        have h2 := sumBy_erase (Envelope.unitsFor i) hg.1
        simp only [worldUnits, hs, Envelope.unitsFor] at h1 h2 ⊢
        omega
    · cases h

theorem idealSteps_conserved {B : Behaviors} {w w' : IdealVatWorld} (h : IdealSteps B w w') :
    worldValue w' = worldValue w ∧ ∀ i, worldUnits i w' = worldUnits i w := by
  induction h with
  | refl => exact ⟨rfl, fun _ => rfl⟩
  | tail _ hs ih =>
    obtain ⟨hv, hu⟩ := vat_value_and_slice_conservation hs
    exact ⟨hv.trans ih.1, fun i => (hu i).trans (ih.2 i)⟩

/-! ## 8. Refusal, abort, ephemeral state -/

/-- **A refused turn changes nothing.** Not the vat, not the soup, not any other vat. -/
theorem vat_refusal_preserves_state {B : Behaviors} {w w' : IdealVatWorld} {v s : Nat}
    {env : Envelope} {vs : VatState} {r : Refusal}
    (hv : w.vats[v]? = some vs) (href : runTurn B w v vs env none = .refused r)
    (h : turnStep B w v s env = some w') : w' = w := by
  unfold turnStep at h
  simp only [hv, href] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- The same for a refused resume: the vat keeps all pending holes untouched. -/
theorem vat_refusal_preserves_pendingHoles {B : Behaviors} {w w' : IdealVatWorld} {v s : Nat}
    {hid : HoleId} {env : Envelope} {vs : VatState} {r : Refusal} {ph : PendingHole}
    (hv : w.vats[v]? = some vs) (hlu : vs.pendingHoles.lookup hid = some ph)
    (href : runTurn B w v vs env (some hid) = .refused r)
    (h : resumeStep B w v s hid env = some w') : w' = w := by
  unfold resumeStep at h
  simp only [hv, hlu, href] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- **An aborted burst is the identity.** If any operation of the burst refuses, the step is
`w → w`. -/
theorem vat_local_abort_refines_id {B : Behaviors} {w w' : IdealVatWorld} {v s : Nat}
    {vs : VatState} (hv : w.vats[v]? = some vs)
    (habort : runOps (B.burst v vs.mem) vs.mem = none)
    (h : burstStep B w v s = some w') : w' = w := by
  unfold burstStep at h
  simp only [hv, habort] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- A committed burst touches only the bursting vat's memory. -/
theorem burst_commit_only_memory {B : Behaviors} {w w' : IdealVatWorld} {v s : Nat}
    {vs : VatState} {mem' : UmemValueTree} (hv : w.vats[v]? = some vs)
    (hrun : runOps (B.burst v vs.mem) vs.mem = some mem')
    (h : burstStep B w v s = some w') :
    w' = { w with vats := w.vats.set v { vs with mem := mem' } } := by
  unfold burstStep at h
  simp only [hv, hrun] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- **Ephemeral state is unobservable.** Two programs that differ only in `scratch` take the
same turns. -/
theorem ephemeral_scratch_unobservable (B B' : Behaviors) (w : IdealVatWorld) (v : VatId)
    (vs : VatState) (env : Envelope) (hole : Option Nat)
    (hsame : ∀ inp, (B.turn v inp = B'.turn v inp) ∨
      ∃ y y', B.turn v inp = .accepted y ∧ B'.turn v inp = .accepted y' ∧ y.effect = y'.effect) :
    runTurn B w v vs env hole = runTurn B' w v vs env hole := by
  unfold runTurn
  rcases hsame (turnInput w v vs env hole) with h | ⟨y, y', h1, h2, he⟩
  · rw [h]
  · rw [h1, h2]; simp only [he]

/-! ## 9. Confluent mail commutes -/

theorem deposit_comm {vs a b : VatState} {e1 e2 : Envelope}
    (h1 : deposit vs e1 = some a) (h2 : deposit vs e2 = some b) :
    ∃ c, deposit a e2 = some c ∧ deposit b e1 = some c := by
  simp only [deposit, Option.map_eq_some_iff] at h1 h2
  obtain ⟨m1, hm1, rfl⟩ := h1
  obtain ⟨m2, hm2, rfl⟩ := h2
  obtain ⟨m12, h12, h21⟩ := joinAt_comm hm1 hm2
  refine ⟨{ vs with mem := m12, balance := vs.balance + e1.value + e2.value }, ?_, ?_⟩
  · simp only [deposit, joinMailbox, h12, Option.map_some]
  · simp only [deposit, joinMailbox, h21, Option.map_some, Option.some.injEq,
      VatState.mk.injEq, true_and, and_true]
    omega

theorem confluentStep_spec {w w' : IdealVatWorld} {e : Envelope}
    (h : confluentStep w e = some w') :
    e ∈ w.soup ∧ e.port = confluentPort ∧ e.slices = [] ∧
    ∃ vs vs', w.vats[e.dest]? = some vs ∧ deposit vs e = some vs' ∧
      w' = { w with vats := w.vats.set e.dest vs', soup := w.soup.erase e } := by
  unfold confluentStep at h
  split at h
  · rename_i hg
    cases hv : w.vats[e.dest]? with
    | none => simp [hv] at h
    | some vs =>
      simp only [hv, Option.map_eq_some_iff] at h
      obtain ⟨vs', hd, rfl⟩ := h
      exact ⟨hg.1, hg.2.1, hg.2.2, vs, vs', rfl, hd, rfl⟩
  · cases h

theorem confluentStep_of {w : IdealVatWorld} {e : Envelope} {vs vs' : VatState}
    (he : e ∈ w.soup) (hp : e.port = confluentPort) (hs : e.slices = [])
    (hv : w.vats[e.dest]? = some vs) (hd : deposit vs e = some vs') :
    confluentStep w e =
      some { w with vats := w.vats.set e.dest vs', soup := w.soup.erase e } := by
  simp [confluentStep, he, hp, hs, hv, hd]

theorem getElem?_set_self_of {α : Type} {l : List α} {i : Nat} {old : α} (new : α)
    (h : l[i]? = some old) : (l.set i new)[i]? = some new := by
  have hlt : i < l.length := (List.getElem?_eq_some_iff.mp h).1
  simp [hlt]

/-- **Diamond.** Two different confluent deliveries from the same world can be taken in either
order and reach the same world. They need no ordering between them: not when they go to
different vats, and not when they go to the same mailbox. -/
theorem vat_confluent_diamond {w w1 w2 : IdealVatWorld} {e1 e2 : Envelope}
    (h1 : confluentStep w e1 = some w1) (h2 : confluentStep w e2 = some w2)
    (hdistinct : e2 ∈ w.soup.erase e1) :
    ∃ w', confluentStep w1 e2 = some w' ∧ confluentStep w2 e1 = some w' := by
  obtain ⟨he1, hp1, hs1, vs1, a, hv1, hd1, rfl⟩ := confluentStep_spec h1
  obtain ⟨he2, hp2, hs2, vs2, b, hv2, hd2, rfl⟩ := confluentStep_spec h2
  have hdistinct' : e1 ∈ w.soup.erase e2 := by
    by_cases heq : e1 = e2
    · subst heq; exact hdistinct
    · exact (List.mem_erase_of_ne heq).mpr he1
  by_cases hdest : e1.dest = e2.dest
  · -- the same mailbox
    have hvs : vs1 = vs2 := by
      rw [hdest] at hv1; exact Option.some.inj (hv1.symm.trans hv2)
    subst hvs
    obtain ⟨c, hc1, hc2⟩ := deposit_comm hd1 hd2
    refine ⟨{ w with vats := w.vats.set e1.dest c, soup := (w.soup.erase e1).erase e2 }, ?_, ?_⟩
    · rw [confluentStep_of (vs := a) (vs' := c) hdistinct hp2 hs2
        (by rw [← hdest]; exact getElem?_set_self_of a hv1) hc1]
      simp only [← hdest, List.set_set]
    · rw [confluentStep_of (vs := b) (vs' := c) hdistinct' hp1 hs1
        (by rw [hdest]; exact getElem?_set_self_of b hv2) hc2]
      simp only [hdest, List.set_set, List.erase_comm e2 e1]
  · -- two vats
    refine ⟨{ w with vats := (w.vats.set e1.dest a).set e2.dest b,
                     soup := (w.soup.erase e1).erase e2 }, ?_, ?_⟩
    · rw [confluentStep_of (vs := vs2) (vs' := b) hdistinct hp2 hs2
        (by simp only [List.getElem?_set_ne hdest]; exact hv2) hd2]
    · rw [confluentStep_of (vs := vs1) (vs' := a) hdistinct' hp1 hs1
        (by simp only [List.getElem?_set_ne (Ne.symm hdest)]; exact hv1) hd1]
      simp only [List.set_comm _ _ (Ne.symm hdest), List.erase_comm e2 e1]

/-- Confluent mail reaches any vat regardless of its `pendingHoles`. -/
theorem confluent_ignores_pendingHoles (vs : VatState) (e : Envelope) (hm : PendingHoleMap) :
    (deposit { vs with pendingHoles := hm } e).map (·.balance) = (deposit vs e).map (·.balance) := by
  simp only [deposit, joinMailbox, Option.map_map]
  cases (MemOp.joinAt vs.mailbox e.payload).apply vs.mem <;> rfl

/-- **seL4 `NotifyCap` signal diamond & zero-anchor law (`notifyStep_zero_anchor_and_diamond`):**
1. Any two `NotifyCap` deposits commute (whether to the same vat's `@confluent` mailbox or two
   distinct vats), never touch any ordering anchor, never require `pendingHoles = []`, and
   never alter balances or slices. -/
theorem notifyStep_diamond {w w1 w2 : IdealVatWorld} {c1 c2 : NotifyCap} {b1 b2 : BitVec 64}
    (h1 : notifyStep w c1 b1 = some w1) (h2 : notifyStep w c2 b2 = some w2) :
    ∃ w', notifyStep w1 c2 b2 = some w' ∧ notifyStep w2 c1 b1 = some w' := by
  unfold notifyStep at h1 h2
  split at h1
  · rename_i ha1
    split at h2
    · rename_i ha2
      cases hv1 : w.vats[c1.target]? with
      | none => simp [hv1] at h1
      | some vs1 =>
        cases hv2 : w.vats[c2.target]? with
        | none => simp [hv2] at h2
        | some vs2 =>
          simp only [hv1, Option.map_eq_some_iff] at h1
          simp only [hv2, Option.map_eq_some_iff] at h2
          obtain ⟨m1, hm1, rfl⟩ := h1
          obtain ⟨m2, hm2, rfl⟩ := h2
          by_cases ht : c1.target = c2.target
          · have hvs : vs1 = vs2 := by
              rw [ht] at hv1; exact Option.some.inj (hv1.symm.trans hv2)
            subst hvs
            obtain ⟨m12, h12, h21⟩ := joinAt_comm hm1 hm2
            refine ⟨{ w with vats := w.vats.set c1.target { vs1 with mem := m12 } }, ?_, ?_⟩
            · simp only [notifyStep, ha2, ↓reduceIte]
              simp only [← ht, getElem?_set_self_of _ hv1, joinMailbox, h12, Option.map_some, List.set_set]
            · simp only [notifyStep, ha1, ↓reduceIte]
              simp only [ht, getElem?_set_self_of _ hv2, joinMailbox, h21, Option.map_some, List.set_set]
          · refine ⟨{ w with vats := (w.vats.set c1.target { vs1 with mem := m1 }).set c2.target { vs2 with mem := m2 } }, ?_, ?_⟩
            · simp only [notifyStep, ha2, ↓reduceIte, List.getElem?_set_ne ht, hv2, hm2,
                Option.map_some]
            · simp only [notifyStep, ha1, ↓reduceIte, List.getElem?_set_ne (Ne.symm ht), hv1, hm1,
                Option.map_some, List.set_comm _ _ (Ne.symm ht)]
    · cases h2
  · cases h1

/-! ## 10. Non-blocking pending holes & no permanent lock -/

theorem ticks_reach (B : Behaviors) (w : IdealVatWorld) :
    ∀ n : Nat, IdealSteps B w { w with era := w.era + n }
  | 0 => .refl w
  | n + 1 => .tail (ticks_reach B w n) (.step_tick _)

/-- **A pending hole cannot lock its slot for good (`vat_hole_no_permanent_lock`):**
Whatever the rest of the world does or fails to do, time passing and `step_timeout` evict `hid`
from `pendingHoles` (preserving all sibling holes!) and deliver its fallback. -/
theorem vat_hole_no_permanent_lock (B : Behaviors) (w : IdealVatWorld) (v : VatId)
    (vs : VatState) (hid : HoleId) (ph : PendingHole)
    (hv : w.vats[v]? = some vs) (hlu : vs.pendingHoles.lookup hid = some ph) :
    ∃ w', IdealSteps B w w' ∧
      w'.vats[v]? = some { vs with pendingHoles := vs.pendingHoles.erase hid } ∧
      ⟨v, v, ph.onTimeoutFallback.port, ph.onTimeoutFallback.payload, 0, [], w'.era⟩ ∈ w'.soup := by
  refine ⟨{ w with
              era := w.era + (ph.expiryEra + 1)
              vats := w.vats.set v { vs with pendingHoles := vs.pendingHoles.erase hid }
              soup := w.soup ++
                [⟨v, v, ph.onTimeoutFallback.port, ph.onTimeoutFallback.payload, 0, [], w.era + (ph.expiryEra + 1)⟩] },
    .tail (ticks_reach B w (ph.expiryEra + 1)) (.step_timeout v hid ?_), getElem?_set_self_of _ hv, by simp⟩
  have hlt : ph.expiryEra < w.era + (ph.expiryEra + 1) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ _)
  simp [timeoutStep, hv, hlu, hlt]

/-- **Non-blocking concurrent execution (`vat_nonblocking_with_pending_holes`):**
Having pending holes in `vs.pendingHoles` NEVER blocks an unrelated `turnStep`: if `runTurn`
accepts an unrelated envelope while keeping `vs'.pendingHoles = vs.pendingHoles`, `turnStep`
succeeds immediately even while `vs.pendingHoles` is non-empty! -/
theorem vat_nonblocking_with_pending_holes (B : Behaviors) (w : IdealVatWorld) (v stepper : Nat)
    (vs vs' : VatState) (env : Envelope) (outs : List Envelope)
    (hv : w.vats[v]? = some vs) (hstep : canStep vs stepper = true)
    (henv : env ∈ w.soup) (hdest : env.dest = v) (hport : env.port ≠ confluentPort)
    (hrun : runTurn B w v vs env none = .accepted (vs', outs))
    (hkeep : vs'.pendingHoles = vs.pendingHoles) :
    turnStep B w v stepper env = some (installTurn w v env vs' outs) := by
  simp [turnStep, hv, hstep, henv, hdest, hport, hrun, hkeep]

/-- Resume and timeout for the SAME `hid` are never both enabled: each hole resolves one way. -/
theorem resume_timeout_exclusive {B : Behaviors} {w w1 w2 : IdealVatWorld} {v s : Nat}
    {hid : HoleId} {env : Envelope}
    (hr : resumeStep B w v s hid env = some w1) (ht : timeoutStep w v hid = some w2) :
    False := by
  unfold resumeStep at hr
  unfold timeoutStep at ht
  cases hv : w.vats[v]? with
  | none => simp [hv] at hr
  | some vs =>
    simp only [hv] at hr ht
    cases hlu : vs.pendingHoles.lookup hid with
    | none => simp [hlu] at hr
    | some ph =>
      simp only [hlu] at hr ht
      split at hr
      · rename_i hg
        split at ht
        · rename_i hlt
          exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hg.2.2.2.2 hlt)
        · cases ht
      · cases hr

/-- An undelivered envelope cannot be locked for good either: after its expiry it bounces. -/
theorem envelope_no_permanent_lock (B : Behaviors) (w : IdealVatWorld) (e : Envelope)
    (vs : VatState) (he : e ∈ w.soup) (hv : w.vats[e.origin]? = some vs) :
    ∃ w', IdealSteps B w w' ∧
      w'.vats[e.origin]? =
        some { vs with balance := vs.balance + e.value, slices := vs.slices ++ e.slices } := by
  refine ⟨{ w with
              era := w.era + (e.expiry + 1)
              vats := w.vats.set e.origin
                { vs with balance := vs.balance + e.value, slices := vs.slices ++ e.slices }
              soup := w.soup.erase e },
    .tail (ticks_reach B w (e.expiry + 1)) (.step_bounce e ?_), getElem?_set_self_of _ hv⟩
  have hlt : e.expiry < w.era + (e.expiry + 1) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ _)
  simp [bounceStep, credit, he, hv, hlt]

/-! ## 11. Reserve and bond adequacy -/

structure WorldInv (w : IdealVatWorld) : Prop where
  /-- Every vat holds at least its floor reserve. -/
  reserve : ∀ vs ∈ w.vats, vs.floorReserve ≤ vs.balance
  /-- Every pending claim's bond covers its value at risk. -/
  adequate : ∀ c ∈ w.pending, c.valueAtRisk ≤ c.bond

theorem credit_reserve {w w' : IdealVatWorld} {v : VatId} {amt : Nat} {sl : List SaysSlice}
    (h : credit w v amt sl = some w') (hr : ∀ vs ∈ w.vats, vs.floorReserve ≤ vs.balance) :
    ∀ vs ∈ w'.vats, vs.floorReserve ≤ vs.balance := by
  obtain ⟨vs, hv, rfl⟩ := credit_spec h
  have := hr vs (List.mem_of_getElem? hv)
  exact mem_set_cases hr (by show vs.floorReserve ≤ vs.balance + amt; omega)

theorem idealStep_preserves_inv {B : Behaviors} {w w' : IdealVatWorld}
    (hi : WorldInv w) (h : IdealStep B w w') : WorldInv w' := by
  have turnLike : ∀ {v : VatId} {env : Envelope}, TurnLike B w v env w' → WorldInv w' := by
    intro v env ht
    rcases ht with rfl | ⟨vs, vs', outs, hole, _, _, hr, rfl⟩
    · exact hi
    · obtain ⟨_, _, _, hres, _⟩ := runTurn_accepted hr
      exact ⟨mem_set_cases hi.reserve hres, hi.adequate⟩
  cases h with
  | step_turn v s env h => exact turnLike (turnStep_turnLike h)
  | step_suspend v s env h => exact turnLike (suspendStep_turnLike h)
  | step_resume v s hid env h => exact turnLike (resumeStep_turnLike h)
  | step_tick => exact ⟨hi.reserve, hi.adequate⟩
  | step_burst v s h =>
    unfold burstStep at h
    cases hv : w.vats[v]? with
    | none => simp [hv] at h
    | some vs =>
      simp only [hv] at h
      split at h
      · cases hr : runOps (B.burst v vs.mem) vs.mem with
        | none =>
          simp only [hr, Option.some.injEq] at h
          subst h; exact hi
        | some mem' =>
          simp only [hr, Option.some.injEq] at h
          subst h
          exact ⟨mem_set_cases hi.reserve (hi.reserve vs (List.mem_of_getElem? hv)), hi.adequate⟩
      · cases h
  | step_confluent e h =>
    obtain ⟨_, _, _, vs, vs', hv, hd, rfl⟩ := confluentStep_spec h
    simp only [deposit, Option.map_eq_some_iff] at hd
    obtain ⟨m, _, rfl⟩ := hd
    have := hi.reserve vs (List.mem_of_getElem? hv)
    exact ⟨mem_set_cases hi.reserve (by show vs.floorReserve ≤ vs.balance + e.value; omega),
      hi.adequate⟩
  | step_timeout v hid h =>
    unfold timeoutStep at h
    cases hv : w.vats[v]? with
    | none => simp [hv] at h
    | some vs =>
      simp only [hv] at h
      cases hlu : vs.pendingHoles.lookup hid with
      | none => simp [hlu] at h
      | some ph =>
        simp only [hlu] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          exact ⟨mem_set_cases hi.reserve (hi.reserve vs (List.mem_of_getElem? hv)), hi.adequate⟩
        · cases h
  | step_evict_bucket v stride b h =>
    unfold evictBucketStep at h
    split at h
    · cases h
    · cases hv : w.vats[v]? with
      | none => simp [hv] at h
      | some vs =>
        simp only [hv] at h
        split at h
        · cases h
        · simp only [Option.some.injEq] at h
          subst h
          exact ⟨mem_set_cases hi.reserve (hi.reserve vs (List.mem_of_getElem? hv)), hi.adequate⟩
  | step_notify cap badge h =>
    unfold notifyStep at h
    split at h
    · cases hv : w.vats[cap.target]? with
      | none => simp [hv] at h
      | some vs =>
        simp only [hv, Option.map_eq_some_iff] at h
        obtain ⟨m, _, rfl⟩ := h
        exact ⟨mem_set_cases hi.reserve (hi.reserve vs (List.mem_of_getElem? hv)), hi.adequate⟩
    · cases h
  | step_optimistic_post v s c h =>
    unfold postStep at h
    cases hv : w.vats[v]? with
    | none => simp [hv] at h
    | some vs =>
      simp only [hv] at h
      split at h
      · rename_i hg
        simp only [Option.some.injEq] at h
        subst h
        have hle := hg.2.2.2.2.2
        refine ⟨mem_set_cases hi.reserve
          (by show vs.floorReserve ≤ vs.balance - c.locked; omega), ?_⟩
        intro c' hc'
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact hg.2.2.2.1
        · exact hi.adequate c' hc'
      · cases h
  | step_optimistic_finalize c h =>
    unfold finalizeStep at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨w1, hc, rfl⟩ := h
      obtain ⟨_, _, _, hp, _⟩ := credit_sums hc
      refine ⟨credit_reserve (w' := w1) hc hi.reserve, fun c' hc' => hi.adequate c' ?_⟩
      exact hp ▸ List.mem_of_mem_erase hc'
    · cases h
  | step_optimistic_slash c h =>
    unfold slashStep at h
    split at h
    · cases hc1 : credit w c.finder (finderShare c.bond) [] with
      | none => simp [hc1] at h
      | some w1 =>
        simp only [hc1, Option.map_eq_some_iff] at h
        obtain ⟨w2, hc2, rfl⟩ := h
        obtain ⟨_, _, _, hp1, _⟩ := credit_sums hc1
        obtain ⟨_, _, _, hp2, _⟩ := credit_sums hc2
        refine ⟨credit_reserve (w' := w2) hc2 (credit_reserve hc1 hi.reserve),
          fun c' hc' => hi.adequate c' ?_⟩
        have := List.mem_of_mem_erase hc'
        rw [hp2, hp1] at this
        exact this
    · cases h
  | step_bounce e h =>
    unfold bounceStep at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨w1, hc, rfl⟩ := h
      obtain ⟨_, _, _, hp, _⟩ := credit_sums hc
      exact ⟨credit_reserve (w' := w1) hc hi.reserve, fun c' hc' => hi.adequate c' (hp ▸ hc')⟩
    · cases h

theorem idealSteps_preserve_inv {B : Behaviors} {w w' : IdealVatWorld}
    (hi : WorldInv w) (h : IdealSteps B w w') : WorldInv w' := by
  induction h with
  | refl => exact hi
  | tail _ hs ih => exact idealStep_preserves_inv ih hs

/-- **Floor-exit reserve adequacy.** In every world reachable from one that respects its
reserves, every vat still holds its floor reserve; and whatever a vat keeps at `pFloor` is
untouched by any list of memory operations confined to prefixes disjoint from `pFloor`. So an
exit that pays out the reserve and reads only the floor subtree is always available, whatever
the vat's program did everywhere else. -/
theorem vat_floor_exit_reserve_adequacy {B : Behaviors} {w w' : IdealVatWorld}
    (hi : WorldInv w) (h : IdealSteps B w w') :
    (∀ vs ∈ w'.vats, vs.floorReserve ≤ vs.balance) ∧
    ∀ (pFloor : BitPrefix) (ops : List MemOp) (t t' : UmemValueTree),
      (∀ o ∈ ops, BitPrefix.Disjoint o.pfx pFloor) → runOps ops t = some t' →
      t'.getAt pFloor = t.getAt pFloor :=
  ⟨(idealSteps_preserve_inv hi h).reserve, fun pFloor ops t t' => runOps_frame pFloor ops t t'⟩

/-- **A slash is forfeiture and pre-payout rejection, not restitution.** In a world satisfying
`WorldInv`, slashing a claim
* releases nothing into the soup: the effect never pays out;
* returns to the vats only the cancelled effect's own value and the finder's share;
* sends the rest of the bond to the treasury;
* so costs the worker the whole bond, which is at least the claim's `valueAtRisk`.

The finder's share is a tenth of the bond. No party is paid `valueAtRisk`. -/
theorem vat_slash_forfeits_bond_and_cancels_effect {B : Behaviors} {w w' : IdealVatWorld}
    {c : PendingClaim} (hi : WorldInv w) (h : slashStep B w c = some w') :
    w'.soup = w.soup ∧
    sumBy VatState.balance w'.vats =
      sumBy VatState.balance w.vats + finderShare c.bond + c.payValue ∧
    w'.treasury = w.treasury + (c.bond - finderShare c.bond) ∧
    c.valueAtRisk ≤ c.bond ∧ finderShare c.bond ≤ c.bond / 10 := by
  unfold slashStep at h
  split at h
  · rename_i hg
    cases hc1 : credit w c.finder (finderShare c.bond) [] with
    | none => simp [hc1] at h
    | some w1 =>
      simp only [hc1, Option.map_eq_some_iff] at h
      obtain ⟨w2, hc2, rfl⟩ := h
      obtain ⟨hb1, _, hs1, _, _, ht1⟩ := credit_sums hc1
      obtain ⟨hb2, _, hs2, _, _, ht2⟩ := credit_sums hc2
      refine ⟨hs2.trans hs1, by rw [hb2, hb1], ?_, hi.adequate c hg.1, ?_⟩
      · show w2.treasury + (c.bond - finderShare c.bond) = _
        rw [ht2, ht1]
      · unfold finderShare; omega
  · cases h

/-! ### The optimistic rule without its assumption -/

/-- `IdealStep` plus the one outcome it excludes. -/
inductive UnwatchedStep (B : Behaviors) : IdealVatWorld → IdealVatWorld → Prop where
  | ideal {w w' : IdealVatWorld} : IdealStep B w w' → UnwatchedStep B w w'
  | step_optimistic_unrefuted_false {w w' : IdealVatWorld} (c : PendingClaim) :
      unrefutedFalseStep B w c = some w' → UnwatchedStep B w w'

/-- **The assumption behind every optimistic guarantee.** No false claim has outlived its window:
some honest watcher who could see the claim's data refuted it in time. In the realisation this
is two assumptions, `HonestWatcherWithin` and `DataAvailable` (`RefinementContract.RealSystem`):
a watcher that cannot fetch the data cannot refute. -/
def HonestWatcherWithin (B : Behaviors) (w : IdealVatWorld) : Prop :=
  ∀ c ∈ w.pending, B.holds c.stmt = false → w.era < c.deadline

theorem unrefuted_false_needs_absent_watcher {B : Behaviors} {w : IdealVatWorld}
    (hw : HonestWatcherWithin B w) (c : PendingClaim) : unrefutedFalseStep B w c = none := by
  unfold unrefutedFalseStep
  split
  · rename_i hg
    exact absurd (hw c hg.1 hg.2.2) (Nat.not_lt_of_le hg.2.1)
  · rfl

/-- **Under the watcher assumption the unwatched world is the ideal world.** Every safety theorem
of this file about optimistic claims is a theorem about `IdealStep`, and so holds of a deployed
system exactly as far as `HonestWatcherWithin` does. -/
theorem watched_step_is_ideal {B : Behaviors} {w w' : IdealVatWorld}
    (hw : HonestWatcherWithin B w) (h : UnwatchedStep B w w') : IdealStep B w w' := by
  cases h with
  | ideal h => exact h
  | step_optimistic_unrefuted_false c h =>
    rw [unrefuted_false_needs_absent_watcher hw c] at h
    cases h

/-- Inside the window the watcher can always act: nothing but the existence of the two vats is
needed for a slash. -/
theorem slash_enabled_in_window {B : Behaviors} {w : IdealVatWorld} {c : PendingClaim}
    {vf vw : VatState} (hc : c ∈ w.pending) (hwin : w.era < c.deadline)
    (hfalse : B.holds c.stmt = false) (hf : w.vats[c.finder]? = some vf)
    (hwk : w.vats[c.worker]? = some vw) : ∃ w', slashStep B w c = some w' := by
  have hlen : c.worker < (w.vats.set c.finder
      { vf with balance := vf.balance + finderShare c.bond, slices := vf.slices ++ [] }).length := by
    rw [List.length_set]; exact (List.getElem?_eq_some_iff.mp hwk).1
  obtain ⟨vw', hvw'⟩ : ∃ vw', (w.vats.set c.finder
      { vf with balance := vf.balance + finderShare c.bond, slices := vf.slices ++ [] })[c.worker]?
      = some vw' := ⟨_, List.getElem?_eq_getElem hlen⟩
  have hsome : (slashStep B w c).isSome = true := by
    simp only [slashStep, hc, hwin, hfalse, and_self, ↓reduceIte, credit, hf, hvw',
      Option.map_some, Option.isSome_some]
  exact Option.isSome_iff_exists.mp hsome

/-! ## 12. Sensory confinement -/

theorem turnLike_frame {B : Behaviors} {w w' : IdealVatWorld} {v : VatId} {env : Envelope}
    (h : TurnLike B w v env w') (u : VatId) (hu : u ≠ v) : w'.vats[u]? = w.vats[u]? := by
  rcases h with rfl | ⟨vs, vs', outs, hole, _, _, _, rfl⟩
  · rfl
  · exact List.getElem?_set_ne (Ne.symm hu)

theorem sensory_getAt_none :
    ∀ (p : BitPrefix) (t : UmemValueTree), t.getAt p = none → (sensory t).getAt p = none
  | [], t, h => by simp at h
  | b :: rest, t, h => by
    cases t with
    | empty | hole => simp [sensory]
    | leaf s => cases s <;> simp [sensory]
    | branch l r =>
      cases b with
      | false => simpa [sensory] using sensory_getAt_none rest l h
      | true => simpa [sensory] using sensory_getAt_none rest r h

/-- What a mount shows is a function of the target's sensory projection alone. -/
theorem mount_eq_of_sensory (t : UmemValueTree) (p : BitPrefix) :
    (match t.getAt p with
      | some sub => sensory sub
      | none => UmemValueTree.hole) = ((sensory t).getAt p).getD .hole := by
  cases h : t.getAt p with
  | none => simp [sensory_getAt_none p t h]
  | some sub => simp [sensory_getAt p t sub h]

theorem mountView_is_sensory (w : IdealVatWorld) (m : SensoryMount) :
    ∃ t, mountView w m = sensory t := by
  unfold mountView
  cases hv : w.vats[m.target]? with
  | none => exact ⟨.hole, rfl⟩
  | some vt =>
    cases hg : vt.mem.getAt m.pfx with
    | none => exact ⟨.hole, by simp only [hg]; rfl⟩
    | some sub => exact ⟨sub, by simp only [hg]⟩

/-- A turn's outcome depends on other vats only through the vat's sensory mounts. -/
theorem runTurn_depends_only_on_mounts (B : Behaviors) (w1 w2 : IdealVatWorld) (v : VatId)
    (vs : VatState) (env : Envelope) (hole : Option Nat) (hera : w1.era = w2.era)
    (hm : ∀ m ∈ vs.facts, mountView w1 m = mountView w2 m) :
    runTurn B w1 v vs env hole = runTurn B w2 v vs env hole := by
  have hin : turnInput w1 v vs env hole = turnInput w2 v vs env hole := by
    simp only [turnInput, hera, List.map_congr_left hm]
  unfold runTurn
  rw [hin, hera]

/-- **Sensory confinement.** For a vat `v` holding `!` mounts:
1. a turn, suspension or resumption of `v` changes no other vat;
2. no memory operation applies to anything `v` sees through a mount;
3. no sequence of memory operations by a mounted vat changes what `v` sees through the mount, so
   by `runTurn_depends_only_on_mounts` the exclusive state of the mounted vat cannot influence
   `v` at all. -/
theorem vat_sensory_confinement (B : Behaviors) (w : IdealVatWorld) :
    (∀ (v s : Nat) (hid : HoleId) (env : Envelope) (w' : IdealVatWorld),
      (turnStep B w v s env = some w' ∨ suspendStep B w v s env = some w' ∨
        resumeStep B w v s hid env = some w') →
      ∀ u, u ≠ v → w'.vats[u]? = w.vats[u]?) ∧
    (∀ (m : SensoryMount) (o : MemOp), o.apply (mountView w m) = none) ∧
    (∀ (u : VatId) (vsu : VatState) (ops : List MemOp) (mem' : UmemValueTree) (m : SensoryMount),
      w.vats[u]? = some vsu → runOps ops vsu.mem = some mem' →
      mountView { w with vats := w.vats.set u { vsu with mem := mem' } } m = mountView w m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v s hid env w' h u hu
    rcases h with h | h | h
    · exact turnLike_frame (turnStep_turnLike h) u hu
    · exact turnLike_frame (suspendStep_turnLike h) u hu
    · exact turnLike_frame (resumeStep_turnLike h) u hu
  · intro m o
    obtain ⟨t, ht⟩ := mountView_is_sensory w m
    rw [ht]; exact MemOp.apply_sensory_none o t
  · intro u vsu ops mem' m hu hr
    unfold mountView
    by_cases hmu : m.target = u
    · subst hmu
      simp only [getElem?_set_self_of _ hu, hu]
      rw [mount_eq_of_sensory, mount_eq_of_sensory, runOps_sensory ops vsu.mem mem' hr]
    · simp only [List.getElem?_set_ne (Ne.symm hmu)]

/-! ## 13. `CommonsMind`, `PrivateInfer`, `Keygate`, `SensorySubVat` are ordinary vats

None of them has a rule of its own. Each is a `VatState` and a `Behavior`:

* `CommonsMind` is a vat with `hosts = []`. Its `postMail` is `step_confluent`
  (`commonsMind_postMail_is_confluent_step`), any keeper's turn is the same turn
  (`commonsMind_any_keeper_steps`), and `CommonsMindModel.CMInv` gives its floor reserve
  (`commonsMind_reserve`).
* `PrivateInfer` keeps weights and prompts in `ValLeaf.sealed` leaves and speaks through
  `step_optimistic_post`.
* `Keygate` keeps a key in a `sealed (mpcThreshold t cohort)` leaf and refuses requests that
  carry no budget slice.
* `SensorySubVat` holds a `SensoryMount` and a carved slice.

`Demo` below runs all four in one world. -/

section CommonsMind

open CommonsMindModel

/-- A `CommonsMind` state as a vat: mailbox at `[false]`, cortex at `[true]`, no host. -/
def cmVat (P : CMParams) (s : CMState) : VatState where
  mem := .branch (.leaf (.joined s.inboxMask))
    (.leaf (.rw [s.cortexHash, s.episodeSeq, s.constitutionId]))
  slices := []
  facts := []
  balance := s.vaultFree + s.mailGasEscrow
  pendingHoles := []
  hosts := []
  mailbox := [false]
  floorReserve := P.floorReserve

def cmWorld (P : CMParams) (s : CMState) (soup : List Envelope) : IdealVatWorld :=
  ⟨s.epoch, [cmVat P s], soup, [], 0⟩

/-- External mail for stimulus `stimId`, escrowing `gas`. -/
def cmMail (stimId gas : Nat) : Envelope := ⟨0, 0, confluentPort, 1 <<< stimId, gas, [], 0⟩

/-- **`postMail` is `step_confluent`.** Every accepted `CommonsMindModel.cmStep … (.postMail …)`
is one confluent delivery to the vat `cmVat`: the stimulus bit is joined into the mailbox and the
escrowed gas is the envelope's value. -/
theorem commonsMind_postMail_is_confluent_step (P : CMParams) (s s' : CMState)
    (stimId gasPaid : Nat) (h : cmStep P s (.postMail stimId gasPaid) = .accepted s') :
    confluentStep
        (cmWorld P s [cmMail stimId (s'.mailGasEscrow - s.mailGasEscrow)])
        (cmMail stimId (s'.mailGasEscrow - s.mailGasEscrow)) =
      some (cmWorld P s' []) := by
  simp only [cmStep] at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [StepOutcome.accepted.injEq] at h
      subst h
      by_cases hin : bitSet s.inboxMask stimId = true
      · simp [confluentStep, deposit, joinMailbox, MemOp.apply, cmWorld, cmVat, cmMail,
          confluentPort, setBit, hin]
      · simp [confluentStep, deposit, joinMailbox, MemOp.apply, cmWorld, cmVat, cmMail,
          confluentPort, setBit, hin]
        omega

/-- **Any keeper can step a hostless vat, and it does not matter which.** -/
theorem commonsMind_any_keeper_steps (B : Behaviors) (w : IdealVatWorld) (v : VatId)
    (vs : VatState) (hid : HoleId) (env : Envelope) (k1 k2 : Nat)
    (hv : w.vats[v]? = some vs) (hhost : vs.hosts = []) :
    turnStep B w v k1 env = turnStep B w v k2 env ∧
    suspendStep B w v k1 env = suspendStep B w v k2 env ∧
    resumeStep B w v k1 hid env = resumeStep B w v k2 hid env := by
  simp [turnStep, suspendStep, resumeStep, hv, canStep, hhost]

/-- `CMInv` gives the vat-world reserve invariant for the `CommonsMind` vat. -/
theorem commonsMind_reserve (P : CMParams) (s : CMState) (soup : List Envelope)
    (hinv : CMInv P s) : WorldInv (cmWorld P s soup) := by
  refine ⟨?_, by simp [cmWorld]⟩
  intro vs hvs
  simp only [cmWorld, List.mem_singleton] at hvs
  subst hvs
  have := hinv.2.2.1
  show P.floorReserve ≤ s.vaultFree + s.mailGasEscrow
  omega

end CommonsMind

/-! ## 14. Falsifiers: what each guard is for -/

/-- **Bond below value at risk.** `postStep` refuses any claim whose bond is below its value at
risk. Without that guard the world `underWorld` would be reachable, where a refuted lie costs
its author `3` against a gain of `10` had it gone unrefuted: lying would pay in expectation. -/
def underClaim : PendingClaim := ⟨1, 0, 3, 3, 10, 5, 0, 0, 0, 0⟩
def underVat (bal : Nat) : VatState := ⟨.empty, [], [], bal, [], [], [], 0⟩
def underWorld : IdealVatWorld := ⟨0, [underVat 0, underVat 0], [], [underClaim], 0⟩
def lyingB : Behaviors := ⟨fun _ _ => .refused 0, fun _ _ => [], fun _ _ _ => true, fun _ => false⟩

#tooth tooth_bond_below_value_at_risk :
    (∀ (B : Behaviors) (w : IdealVatWorld) (v s : Nat) (c : PendingClaim),
      c.bond < c.valueAtRisk → postStep B w v s c = none) ∧
    slashStep lyingB underWorld underClaim = some ⟨0, [underVat 0, underVat 0], [], [], 3⟩ ∧
    underClaim.bond < underClaim.valueAtRisk ∧ ¬ WorldInv underWorld := by
  refine ⟨?_, by decide, by decide, fun hi => ?_⟩
  · intro B w v s c hlt
    unfold postStep
    split
    · rfl
    · split
      · rename_i hg
        exact absurd hg.2.2.2.1 (Nat.not_le_of_lt hlt)
      · rfl
  · have := hi.adequate underClaim (by simp [underWorld])
    simp [underClaim] at this

/-- A false claim whose window closed at era `5`, seen at era `9`. -/
def lateClaim : PendingClaim := ⟨1, 0, 3, 10, 10, 5, 0, 7, 4, 1⟩
def lateWorld : IdealVatWorld := ⟨9, [underVat 0, underVat 0], [], [lateClaim], 0⟩

/-- **No watcher.** Once the window has passed, the ideal rules can neither slash nor finalise a
false claim. In the unwatched world it finalises: the liar gets the bond back and the effect is
released. `HonestWatcherWithin` fails in exactly this world. -/
#tooth tooth_unwatched_false_claim_finalizes :
    slashStep lyingB lateWorld lateClaim = none ∧
    finalizeStep lyingB lateWorld lateClaim = none ∧
    unrefutedFalseStep lyingB lateWorld lateClaim =
      some ⟨9, [underVat 0, underVat 10], [⟨1, 0, 7, 3, 4, [], 10⟩], [], 0⟩ ∧
    ¬ HonestWatcherWithin lyingB lateWorld := by
  refine ⟨by decide, by decide, by decide, fun h => ?_⟩
  have hlt := h lateClaim (by simp [lateWorld]) rfl
  exact absurd hlt (by decide)

/-- A slash does not make anyone whole: the finder's share of any positive bond is strictly less
than the bond, and is zero for bonds below ten units. -/
#tooth tooth_slash_is_not_restitution :
    (∀ bond, 0 < bond → finderShare bond < bond) ∧ finderShare 9 = 0 ∧ finderShare 100 = 10 := by
  refine ⟨fun bond h => ?_, by decide, by decide⟩
  unfold finderShare; omega

/-- **A withholding host stops its own vat and nothing else.** A stepper that is not a host can
take no turn, burst or claim for the vat. The steps that move other parties' value into or out
of reach of that vat (`confluentStep`, `timeoutStep`, `bounceStep`) take no stepper at all. -/
theorem withholding_host_blocks_own_steps_only (B : Behaviors) (w : IdealVatWorld) (v : VatId)
    (vs : VatState) (stepper : Nat) (env : Envelope) (hv : w.vats[v]? = some vs)
    (hno : canStep vs stepper = false) :
    turnStep B w v stepper env = none ∧ suspendStep B w v stepper env = none ∧
    burstStep B w v stepper = none ∧ ∀ c, postStep B w v stepper c = none := by
  simp [turnStep, suspendStep, burstStep, postStep, hv, hno]

/-- A vat holding one pending hole `7` (expiry era `3`) and `100` balance, with no envelopes in flight. -/
def stuckHole : PendingHole := ⟨7, 2, 3, ⟨9, 0⟩⟩
def stuckVat : VatState := ⟨.leaf (.rw [1]), [], [], 100, [(7, stuckHole)], [], [], 0⟩
def stuckAt (n : Era) : IdealVatWorld := ⟨n, [stuckVat], [], [], 0⟩

/-- **Timeout / bucket eviction clears unanswered holes (`tooth_without_timeout_the_cut_deadlocks`):**
With no peer reply in `soup`, the unanswered hole `7` is evicted only by `timeoutStep` or
`evictBucketStep` after era `3`, delivering its fallback `⟨9, 0⟩` without locking unrelated turns! -/
#tooth tooth_without_timeout_the_cut_deadlocks :
    timeoutStep (stuckAt 3) 0 7 = none ∧
    timeoutStep (stuckAt 4) 0 7 =
      some ⟨4, [{ stuckVat with pendingHoles := [] }], [⟨0, 0, 9, 0, 0, [], 4⟩], [], 0⟩ ∧
    evictBucketStep (stuckAt 4) 0 defaultExpiryBucketStride 0 =
      some ⟨4, [{ stuckVat with pendingHoles := [] }], [⟨0, 0, 9, 0, 0, [], 4⟩], [], 0⟩ := by
  decide

def leakParent (x : Nat) : UmemValueTree := .branch (.leaf (.rw [x])) (.leaf (.ro [7]))

/-- **`!` leaking a mutable handle.** If a mount handed over the raw subtree instead of its
`sensory` projection, the holder could write the parent's page, and two parents that differ only
in mutable state would be told apart. Through `sensory` neither is possible. -/
#tooth tooth_bang_leaking_rw_breaks_confinement :
    (MemOp.writeRw [false] [9]).apply (leakParent 1) = some (leakParent 9) ∧
    (MemOp.writeRw [false] [9]).apply (sensory (leakParent 1)) = none ∧
    leakParent 1 ≠ leakParent 2 ∧
    sensory (leakParent 1) = sensory (leakParent 2) := by decide

/-- The convex hull of two slices: what merging would be without the adjacency guard. -/
def hullMerge (a b : SaysSlice) : SaysSlice :=
  ⟨a.issuer, min a.lo b.lo, max a.hi b.hi, min a.expiry b.expiry⟩

/-- **Gapped `Says` hull.** Two slices with a gap between them do not merge, and their hull
would hold strictly more units than the two together: the gap would be minted. -/
#tooth tooth_gapped_says_hull_forges_units :
    ∀ (a b : SaysSlice), a.lo ≤ a.hi → b.lo ≤ b.hi → a.hi < b.lo →
      mergeSlices a b = none ∧ a.units + b.units < (hullMerge a b).units := by
  intro a b ha hb hgap
  constructor
  · unfold mergeSlices
    split
    · rename_i hg
      exact absurd hg.2.2.2 (Nat.ne_of_lt hgap)
    · rfl
  · simp only [hullMerge, SaysSlice.units]
    omega

/-! ## 15. One world, four vats, every rule -/

namespace Demo

def cmId : VatId := 0
def piId : VatId := 1
def kgId : VatId := 2
def subId : VatId := 3

/-- `CommonsMind`: a wake-up asks `PrivateInfer`, pays `5` and suspends on hole `7`. -/
def cmBehavior : Behavior := fun inp =>
  match inp.hole, inp.env.port with
  | none, 1 =>
    .accepted ⟨[inp.env.payload],
      ⟨[.writeRw [true] [inp.env.payload]], inp.slices ++ inp.env.slices,
        [⟨piId, 1, inp.env.payload, 5, [], 10⟩], .await 7 2 3 ⟨9, 0⟩⟩⟩
  | some _, 2 =>
    .accepted ⟨[], ⟨[.writeRw [true] [inp.env.payload]], inp.slices ++ inp.env.slices, [], .done⟩⟩
  | none, 9 =>
    .accepted ⟨[], ⟨[.writeRw [true] [0]], inp.slices ++ inp.env.slices, [], .done⟩⟩
  | _, _ => .refused 1

/-- `PrivateInfer`: computes on its sealed leaf and replies to the sender. -/
def piBehavior : Behavior := fun inp =>
  match inp.env.port with
  | 1 =>
    .accepted ⟨[inp.env.payload, 2],
      ⟨[.writeSealed [false] [inp.env.payload * 2]], inp.slices ++ inp.env.slices,
        [⟨inp.env.origin, 2, inp.env.payload * 2, 0, [], 10⟩], .done⟩⟩
  | _ => .refused 1

/-- `Keygate`: signs only requests that carry a budget slice. -/
def kgBehavior : Behavior := fun inp =>
  match inp.env.port, inp.env.slices with
  | 1, _ :: _ =>
    .accepted ⟨[], ⟨[], inp.slices ++ inp.env.slices,
      [⟨inp.env.origin, 3, inp.env.payload + 1000, 0, [], 10⟩], .done⟩⟩
  | _, _ => .refused 2

/-- `SensorySubVat`: sums the table it sees through its mount. -/
def subBehavior : Behavior := fun inp =>
  match inp.env.port, inp.mounts with
  | 1, [.leaf (.ro tbl)] =>
    .accepted ⟨tbl, ⟨[.writeRw [] [tbl.foldl (· + ·) 0]], inp.slices ++ inp.env.slices, [], .done⟩⟩
  | _, _ => .refused 3

def B : Behaviors where
  turn v := if v = cmId then cmBehavior else if v = piId then piBehavior
    else if v = kgId then kgBehavior else subBehavior
  burst v _ := if v = cmId then [.writeRw [true] [77]] else if v = kgId then [.writeRw [] [1]] else []
  mayPost v _ _ := v == piId
  holds stmt := stmt % 2 == 0

def mail0 : Envelope := ⟨subId, cmId, 0, 4, 3, [], 100⟩
def mail1 : Envelope := ⟨subId, cmId, 0, 8, 1, [], 100⟩
def badMsg : Envelope := ⟨subId, cmId, 5, 0, 0, [], 2⟩
def wake1 : Envelope := ⟨subId, cmId, 1, 21, 0, [], 100⟩
def wake2 : Envelope := ⟨subId, cmId, 1, 33, 0, [], 100⟩
def kgBad : Envelope := ⟨subId, kgId, 1, 5, 0, [], 1⟩
def kgReq : Envelope := ⟨subId, kgId, 1, 5, 0, [⟨kgId, 0, 10, 50⟩], 100⟩
def subRead : Envelope := ⟨cmId, subId, 1, 0, 0, [], 100⟩

def w0 : IdealVatWorld where
  era := 0
  vats :=
    [ ⟨.branch (.leaf (.joined 0)) (.leaf (.rw [0])), [], [], 100, [], [], [false], 20⟩,
      ⟨.branch (.leaf (.sealed (.fheGraded 1#64 3) [42])) (.leaf (.ro [1, 2, 3])), [], [], 50,
        [], [11], [], 0⟩,
      ⟨.leaf (.sealed (.mpcThreshold 2 [1#64, 2#64, 3#64]) [99]), [], [], 0, [], [12], [], 0⟩,
      ⟨.leaf (.rw [0]), [], [⟨piId, [true]⟩], 0, [], [13], [], 0⟩ ]
  soup := [mail0, mail1, badMsg, wake1, wake2, kgBad, kgReq, subRead]
  pending := []
  treasury := 0

def cmNotifyCap : NotifyCap := ⟨cmId, ⟨false, false, true⟩, 0xFF#64⟩

def claimTrue (era : Era) : PendingClaim := ⟨piId, cmId, 2, 10, 10, era + 2, cmId, 0, 4, 50⟩
def claimFalse (era : Era) : PendingClaim := ⟨piId, cmId, 3, 10, 8, era + 2, cmId, 0, 4, 50⟩

def findEnv (w : IdealVatWorld) (dest port : Nat) : Option Envelope :=
  w.soup.find? fun e => e.dest == dest && e.port == port

structure Trace where
  mail : IdealVatWorld
  refused : IdealVatWorld
  suspended : IdealVatWorld
  mailWhileSuspended : IdealVatWorld
  notifiedWhilePending : IdealVatWorld
  inferred : IdealVatWorld
  resumed : IdealVatWorld
  burst : IdealVatWorld
  burstAborted : IdealVatWorld
  keygateRefused : IdealVatWorld
  keygateSigned : IdealVatWorld
  sensoryRead : IdealVatWorld
  posted : IdealVatWorld
  slashed : IdealVatWorld
  finalized : IdealVatWorld
  peerVanished : IdealVatWorld
  timedOut : IdealVatWorld
  fallbackRan : IdealVatWorld
  bounced : IdealVatWorld

def trace : Option Trace := do
  let w1 ← applyAction B w0 (.confluent mail0)
  let w2 ← applyAction B w1 (.turn cmId 555 badMsg)
  let w3 ← applyAction B w2 (.suspend cmId 777 wake1)
  let w4 ← applyAction B w3 (.confluent mail1)
  let w4n ← applyAction B w4 (.notify cmNotifyCap 0x10#64)
  let req ← findEnv w4n piId 1
  let w5 ← applyAction B w4n (.turn piId 11 req)
  let reply ← findEnv w5 cmId 2
  let w6 ← applyAction B w5 (.resume cmId 1 7 reply)
  let w7 ← applyAction B w6 (.burst cmId 2)
  let w8 ← applyAction B w7 (.burst kgId 12)
  let w9 ← applyAction B w8 (.turn kgId 12 kgBad)
  let w10 ← applyAction B w9 (.turn kgId 12 kgReq)
  let w11 ← applyAction B w10 (.turn subId 13 subRead)
  let w12 ← runActions B [.post piId 11 (claimTrue w11.era), .post piId 11 (claimFalse w11.era)] w11
  let w13 ← applyAction B w12 (.slash (claimFalse w11.era))
  let w14 ← runActions B [.tick, .tick, .finalize (claimTrue w11.era)] w13
  let w15 ← runActions B [.suspend cmId 3 wake2, .tick, .tick, .tick, .tick] w14
  let w16 ← applyAction B w15 (.timeout cmId 7)
  let fb ← findEnv w16 cmId 9
  let w17 ← applyAction B w16 (.turn cmId 4 fb)
  let w18 ← applyAction B w17 (.bounce kgBad)
  pure ⟨w1, w2, w3, w4, w4n, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18⟩

def check (f : Trace → Bool) : Bool := (trace.map f).getD false

def vatOf (w : IdealVatWorld) (v : VatId) : Option VatState := w.vats[v]?

-- The whole trace runs: every constructor of `IdealStep` fires at least once.
#guard trace.isSome
-- `step_confluent`: the bit is joined and the gas deposited.
#guard check fun t => (vatOf t.mail cmId).map (fun v => (v.mem.getAt [false], v.balance)) ==
  some (some (.leaf (.joined 4)), 103)
-- `step_turn`, refused: the world is the same world.
#guard check fun t => t.refused == t.mail
-- `step_suspend`: hole 7 is registered in `pendingHoles` non-blockingly!
#guard check fun t => (vatOf t.suspended cmId).map (·.pendingHoles) ==
  some [(7, ⟨7, 2, 3, ⟨9, 0⟩⟩)]
-- `step_confluent` and `step_notify` while hole 7 is pending: mailbox updates with 0 anchor touches!
#guard check fun t => (vatOf t.mailWhileSuspended cmId).map
  (fun v => (v.mem.getAt [false], v.balance, v.pendingHoles)) ==
  some (some (.leaf (.joined 12)), 99, [(7, ⟨7, 2, 3, ⟨9, 0⟩⟩)])
#guard check fun t => (vatOf t.notifiedWhilePending cmId).map
  (fun v => (v.mem.getAt [false], v.balance, v.pendingHoles)) ==
  some (some (.leaf (.joined 28)), 99, [(7, ⟨7, 2, 3, ⟨9, 0⟩⟩)])
-- `PrivateInfer` is paid and its sealed leaf holds the result.
#guard check fun t => (vatOf t.inferred piId).map (fun v => (v.mem.getAt [false], v.balance)) ==
  some (some (.leaf (.sealed (.fheGraded 1#64 3) [42])), 55)
-- `step_resume` removes hole 7 cleanly.
#guard check fun t => (vatOf t.resumed cmId).map (fun v => (v.mem.getAt [true], v.pendingHoles)) ==
  some (some (.leaf (.rw [42])), [])
-- `step_burst`, committed and then aborted.
#guard check fun t => (vatOf t.burst cmId).map (·.mem.getAt [true]) == some (some (.leaf (.rw [77])))
#guard check fun t => t.burstAborted == t.burst
-- `Keygate` refuses a request without a slice and signs one with a slice, keeping the slice.
#guard check fun t => t.keygateRefused == t.burstAborted
#guard check fun t => (vatOf t.keygateSigned kgId).map (·.slices) == some [⟨kgId, 0, 10, 50⟩]
#guard check fun t => (findEnv t.keygateSigned subId 3).map (·.payload) == some 1005
-- `SensorySubVat` reads `PrivateInfer`'s table through its mount.
#guard check fun t => (vatOf t.sensoryRead subId).map (·.mem) == some (.leaf (.rw [6]))
-- `step_optimistic_post` twice, `step_optimistic_slash` of the false claim.
#guard check fun t => t.posted.pending.length == 2
#guard check fun t => (vatOf t.slashed cmId).map (·.balance) == some 100 && t.slashed.treasury == 9
#guard check fun t => t.slashed.pending == [claimTrue t.sensoryRead.era]
-- `step_optimistic_finalize` of the true claim after the window.
#guard check fun t => t.finalized.pending == [] && (vatOf t.finalized piId).map (·.balance) == some 41
-- The peer never answers: `step_timeout` removes hole 7, then the fallback runs.
#guard check fun t => (vatOf t.peerVanished cmId).map (·.pendingHoles) ==
  some [(7, ⟨7, 2, 5, ⟨9, 0⟩⟩)]
#guard check fun t => (vatOf t.timedOut cmId).map (·.pendingHoles) == some []
#guard check fun t => (vatOf t.fallbackRan cmId).map (·.mem.getAt [true]) ==
  some (some (.leaf (.rw [0])))
-- `step_bounce`.
#guard check fun t => !(t.bounced.soup.contains kgBad)
-- Conservation over the whole trace.
#guard check fun t => worldValue t.bounced == worldValue w0 && worldUnits kgId t.bounced == worldUnits kgId w0
#guard worldValue w0 == 154

/-- The first step, checked by the kernel. -/
example : IdealStep B w0 (tick w0) := .step_tick w0

end Demo

end PanZk.Bushel.IdealVat

#assert_std_axioms
  PanZk.Bushel.IdealVat.PendingHoleMap.lookup_insert_same
  PanZk.Bushel.IdealVat.PendingHoleMap.lookup_erase_same
  PanZk.Bushel.IdealVat.PendingHoleMap.lookup_erase_other
  PanZk.Bushel.IdealVat.PendingHoleMap.lookup_insert_other
  PanZk.Bushel.IdealVat.PendingHoleMap.bucket_all_expired_of_lt
  PanZk.Bushel.IdealVat.PendingHoleMap.evictBucket_preserves_live
  PanZk.Bushel.IdealVat.NotifyCap.attenuates_refl
  PanZk.Bushel.IdealVat.NotifyCap.attenuates_trans
  PanZk.Bushel.IdealVat.NotifyCap.notifyCap_attenuate_no_amplify
  PanZk.Bushel.IdealVat.tooth_notifyCap_cannot_call_or_grant
  PanZk.Bushel.IdealVat.notifyStep_diamond
  PanZk.Bushel.IdealVat.vat_nonblocking_with_pending_holes
  PanZk.Bushel.IdealVat.vat_hole_no_permanent_lock
  PanZk.Bushel.IdealVat.resume_timeout_exclusive
  PanZk.Bushel.IdealVat.vat_value_and_slice_conservation
  PanZk.Bushel.IdealVat.tooth_without_timeout_the_cut_deadlocks
