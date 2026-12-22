-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.Root
import Solana.Step
import Solana.Carried
import PanZk.Solana.BankOpen
import Dsig.Tactics.StdAxioms

/-!
# The emitted circuit of one bank with tree openings proves `Root.Step`

`PanZk.Solana.BankOpen.stepCircuit s` hashes each changed image by a BLAKE3 tree opening.
`stepCircuit_step`: every satisfying trace is a `Root.Step` from the parent state its public
words hold to the child state, for the block whose signature count and last blockhash are its
public inner message words and whose table is the root records of the openings it holds
(`recOf`: the change's address, the image length, the opening's output), each record bound by its
opening (`Root.Bound`).

So `Root.chain_binds_images` applies to a chain of these steps against the chain of the
images: up to a SHA-256 collision, a lattice relation between distinct root outputs or a BLAKE3
compression collision, every bank's records are the root records of that bank's images, and
(`Root.bound_opens`) every opening the circuit holds opens the image it stands for.

Every change is seen through its copy's trace (`Shape.view`), so the statements about one change are
those of copy `0` of its group.

## Read sides and the carried tables

Read as `Solana.Carried` tables (`recAt`: the root record a record's words hold, `recRoot`, its lattice
words and its tail), the step's read records are `readRecs` and its added ones `addRecs`. A read side's
removed record is its read record's root (`oldRec`), whose lattice hash the circuit takes from the
record's lattice words.

* `stepCircuit_step`: when the read table is `Carried.Good` (every record bound by an opening and
  holding the lattice hash of its output and its rightmost chunk's chaining value), every
  satisfying trace is a `Root.Step`.
* `stepCircuit_added`: then the added table is `Carried.Good` too: each record is the root record of
  its new side's opening, bound by that opening or, when the new side inherits its rightmost chunk
  (`BankOpen.Change.grafted`), by the opening that takes that chunk from the old side's binding
  opening (`new_bound`, `Carried.good_graft`).
* `read_of_added`: a step's read table is good when each of its records holds, word for word, an added
  record of an earlier step whose added table is good. The words' equality is the seam of a span of
  proofs, checked at a point drawn after every commitment. Which earlier step does not matter, nor in
  what order the records are read: goodness is of each record alone.
-/

namespace Solana.OpenStep

open PanZk.Solana.BankOpen
open PanZk.Solana.BankStep (parentAccA changesBase lamportsOf Increasing laneRaw)
open PanZk.Solana.LatticePack (coordOf)
open PanZk.Solana.BankSlab (Raw serialize le64 bankHash rawOf innerOf)
open PanZk.Solana.Blake3 (Tree chunks Output)
open SignedDifference (DeltaOn)
open Root (Root Bound)

set_option autoImplicit false

abbrev Bytes := List UInt8

/-- A side's root record: the change's address, the image length, the opening's output. -/
def recOf (w : Nat → BitVec 64) (p : Placed) : Option (Nat × Tree) → Option Root
  | none => none
  | some (l, t) => (t.out (chunks l) 0).map fun o => ⟨keyWords w p, l, o⟩

/-- The root record the words of the record at `r` hold: its address bytes, its length, the
output its packed root inputs hold (`recOut`). -/
def recRoot (w : Nat → BitVec 64) (r : RecAt) : Root :=
  ⟨(List.range 32).map fun i => UInt8.ofNat (w (r.head + i)).toNat, (w (recLen r)).toNat, recOut w (recPack r)⟩

/-- The record at `r` as a record of a carried table: its root record, its lattice words and its
tail. -/
def recAt (w : Nat → BitVec 64) (r : RecAt) : Carried.Rec :=
  ⟨recRoot w r, fun i => ⟨readLat w r i.val, PanZk.Solana.LatticePack.laneOf_lt _ _⟩, tailOf w (recTail r)⟩

/-- The read table of `stepCircuit s`: the records its read old sides are. -/
def readRecs (w : Nat → BitVec 64) (s : Shape) : List Carried.Rec :=
  (List.range s.reads).map fun k => recAt w ((readRec s).on k)

/-- The added table of `stepCircuit s`: one record per change with a new side, what later steps may
read. -/
def addRecs (w : Nat → BitVec 64) (s : Shape) : List Carried.Rec :=
  (List.range s.adds).map fun j => recAt w ((addRec s).on j)

/-- The record a change removes: a read side's, or its opened old side's. -/
def oldRec (w : Nat → BitVec 64) (p : Placed) : Option Root :=
  match p.read with
  | some r => some (recRoot w r)
  | none => recOf w p (p.oldSide w)

/-- The records a trace's table removes and adds, each change seen through its copy's trace, in the
order of their addresses. -/
def deltaOf (w : Nat → BitVec 64) (s : Shape) : DeltaOn Root :=
  ⟨s.ordered.filterMap fun y => recOf (s.view w y) y.1.p (y.1.p.newSide (s.view w y)),
   s.ordered.filterMap fun y => oldRec (s.view w y) y.1.p⟩

def blockOf (w : Nat → BitVec 64) (s : Shape) : Root.Block :=
  ⟨UInt64.ofNat (lamportsOf ((innerOf w 0).drop 32)), (innerOf w 0).drop 40, deltaOf w s⟩

def childState (w : Nat → BitVec 64) (s : Shape) : Chain.State :=
  ⟨PanZk.Passkey.digestBytes (PanZk.Solana.BankSlab.digestOf 0 w), laneRaw w (stepAcc s)⟩

/-- Members of a list strictly increasing under `f` are determined by `f`. -/
theorem pairwise_inj {α : Type} (f : α → Bytes) : ∀ (l : List α), l.Pairwise (fun a b => f a < f b) →
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, a, ha, _, _, _ => absurd ha List.not_mem_nil
  | x :: xs, h, a, ha, b, hb, e => by
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · rw [ha, hb]
    · have := hx b hb
      rw [← ha, e] at this
      exact absurd this (List.lt_irrefl _)
    · have := hx a ha
      rw [← hb, ← e] at this
      exact absurd this (List.lt_irrefl _)
    · exact pairwise_inj f xs hxs a ha b hb e

theorem recOf_key {w : Nat → BitVec 64} {p : Placed} {x : Option (Nat × Tree)} {r : Root}
    (h : recOf w p x = some r) : r.key = keyWords w p ∧ ∃ l t, x = some (l, t) ∧ r.len = l ∧
      t.out (chunks l) 0 = some r.out := by
  match x, h with
  | some (l, t), h =>
    simp only [recOf, Option.map_eq_some_iff] at h
    obtain ⟨o, ho, rfl⟩ := h
    exact ⟨rfl, l, t, rfl, rfl, ho⟩

theorem bound_of {w : Nat → BitVec 64} {p : Placed} {l : Nat} {t : Tree} {r : Root} (ok : SideOk w p l t)
    (h : recOf w p (some (l, t)) = some r) : Bound r t := by
  obtain ⟨hk, l', t', e, hl, ho⟩ := recOf_key h
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  cases r with
  | mk key len out =>
  simp only at hk hl ho
  subst hl
  refine ⟨ok.fits, ok.spine, ho, by rw [hk]; simp [keyWords], fun i hi => by rw [hk]; exact ok.key i hi, ?_⟩
  have := ok.len
  unfold PanZk.Solana.BankStep.maxImage at this
  show 32 ≤ len ∧ len < 2 ^ 64
  omega

theorem sum_filterMap_map {α β : Type} (g : α → Option β) (v : β → Int) (l : List α) :
    ((l.filterMap g).map v).sum = (l.map fun a => (g a).elim 0 v).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons]
    cases e : g a with
    | none => simp [e, ih]
    | some b => simp [e, ih]

theorem sum_sub {α : Type} (ps : List α) (f g : α → Int) :
    (ps.map fun p => f p - g p).sum = (ps.map f).sum - (ps.map g).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_new (w : Nat → BitVec 64) (s : Shape) (i : Fin 1024) :
    SignedDifference.sum (deltaOf w s).post (SignedDifference.value Root.L i) =
      (s.ordered.map fun y => latOpt (y.1.p.newSide (s.view w y)) i).sum := by
  rw [SignedDifference.sum, deltaOf, sum_filterMap_map]
  congr 1
  apply List.map_congr_left
  intro y _
  cases e : y.1.p.newSide (s.view w y) with
  | none => simp [recOf, latOpt]
  | some x =>
    obtain ⟨l, t⟩ := x
    cases eo : t.out (chunks l) 0 with
    | none => simp [recOf, latOpt, eo]
    | some o => simp [recOf, latOpt, eo, SignedDifference.value, Root.L]

theorem recRoot_key (w : Nat → BitVec 64) (p : Placed) (r : RecAt) (h : ∀ i, i < 32 → w (r.head + i) = w (p.sb + i)) :
    (recRoot w r).key = keyWords w p := by
  simp only [recRoot, keyWords]
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.1 hi)]

theorem ofNat_toNat_len {l : Nat} (h : l ≤ PanZk.Solana.BankStep.maxImage) : (BitVec.ofNat 64 l).toNat = l := by
  unfold PanZk.Solana.BankStep.maxImage at h
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem oldRec_key {w : Nat → BitVec 64} {p : Placed} (ok : ChangeOk w p) {x : Root} (h : oldRec w p = some x) :
    x.key = keyWords w p := by
  unfold oldRec at h
  split at h
  · next r e =>
    obtain rfl := Option.some.inj h
    exact recRoot_key w p r (ok.read r e).key
  · exact (recOf_key h).1

theorem sum_old (w : Nat → BitVec 64) (s : Shape) (i : Fin 1024)
    (hT : ∀ y ∈ s.ordered, ∀ r, y.1.p.read = some r →
      ((Root.L (recRoot (s.view w y) r) i).val : Int) = readLat (s.view w y) r i.val) :
    SignedDifference.sum (deltaOf w s).pre (SignedDifference.value Root.L i) =
      (s.ordered.map fun y => oldLat (s.view w y) y.1.p i).sum := by
  rw [SignedDifference.sum, deltaOf, sum_filterMap_map]
  congr 1
  apply List.map_congr_left
  intro y hy
  cases e : y.1.p.read with
  | some r =>
    simp only [oldRec, oldLat, e, Option.elim, SignedDifference.value]
    exact hT y hy r e
  | none =>
    simp only [oldRec, oldLat, e]
    cases f : y.1.p.oldSide (s.view w y) with
    | none => simp [recOf, latOpt]
    | some x =>
      obtain ⟨l, t⟩ := x
      cases eo : t.out (chunks l) 0 with
      | none => simp [recOf, latOpt, eo]
      | some o => simp [recOf, latOpt, eo, SignedDifference.value, Root.L]

/-- A record's view reads only its `recordWords` head words and its lattice words, of one trace or of
two. -/
theorem recAt_congr (w w' : Nat → BitVec 64) (r r' : RecAt)
    (h : ∀ i, i < recordWords → w (r.head + i) = w' (r'.head + i))
    (hl : ∀ i, i < latWords → w (r.lat + i) = w' (r'.lat + i)) : recAt w r = recAt w' r' := by
  have hk : ∀ i, i < 32 → w (r.head + i) = w' (r'.head + i) := fun i hi => h i (by unfold recordWords; omega)
  have hn : w (recLen r) = w' (recLen r') := h 32 (by decide)
  have hp : ∀ i, i < 13 → w (recPack r + i) = w' (recPack r' + i) := fun i hi => by
    simpa [recPack, Nat.add_assoc] using h (33 + i) (by unfold recordWords; omega)
  have a : ∀ i : Fin 8, w (recPack r + i.val / 2) = w' (recPack r' + i.val / 2) := fun i => hp _ (by omega)
  have b : ∀ i : Fin 16, w (recPack r + 4 + i.val / 2) = w' (recPack r' + 4 + i.val / 2) := fun i => by
    simpa [Nat.add_assoc] using hp (4 + i.val / 2) (by omega)
  have ro : recOut w (recPack r) = recOut w' (recPack r') := by
    unfold recOut
    simp only [a, b, hp 12 (by decide)]
  have rk : ((List.range 32).map fun i => UInt8.ofNat (w (r.head + i)).toNat) =
      (List.range 32).map fun i => UInt8.ofNat (w' (r'.head + i)).toNat :=
    List.map_congr_left fun i hi => by rw [hk i (List.mem_range.1 hi)]
  have rl : ∀ i : Fin 1024, readLat w r i.val = readLat w' r' i.val := fun i => by
    simp only [readLat]; rw [hl _ (by unfold latWords; omega)]
  have hq : ∀ i : Fin 8, w (recTail r + i.val / 2) = w' (recTail r' + i.val / 2) := fun i => by
    simpa [recTail, Nat.add_assoc] using h (46 + i.val / 2) (by unfold recordWords; omega)
  have tq : tailOf w (recTail r) = tailOf w' (recTail r') := by
    unfold tailOf
    simp only [hq]
  unfold recAt recRoot
  simp only [rk, hn, ro, rl, tq]

theorem recAt_same {w w' : Nat → BitVec 64} {r r' : RecAt} (h : SameRec w w' r r') : recAt w r = recAt w' r' :=
  recAt_congr w w' r r' (fun i hi => h.head i (by unfold recordWords at hi; unfold headWords; omega)) h.lat

/-- A read side's record, as its copy sees it, is a record of the read table. -/
theorem read_mem {s : Shape} (hs : s.Ok) (w : Nat → BitVec 64) {y : Copy} (hy : y ∈ s.ordered) {r : RecAt}
    (e : y.1.p.read = some r) : recAt (s.view w y) r ∈ readRecs w s := by
  obtain ⟨k, hk, same⟩ := copy_read (w := w) ((ordered_perm s hs).mem_iff.1 hy) e
  exact List.mem_map.2 ⟨k, List.mem_range.2 hk, (recAt_same same).symm⟩

/-- A new side's length is an image length the circuit admits. -/
theorem new_len {w : Nat → BitVec 64} {p : Placed} (ok : ChangeOk w p) {l : Nat} {t : Tree}
    (ns : p.newSide w = some (l, t)) : 73 ≤ l ∧ l ≤ PanZk.Solana.BankStep.maxImage := by
  cases g : p.change.grafted l with
  | false => exact (ok.new l t ns g).len
  | true => exact (ok.graft l t ns g).len

/-- **A new side's record is bound.** By the side's own opening when its rightmost chunk is open;
when it is inherited (`BankOpen.Change.grafted`), by the side's opening with the old side's
rightmost chunk grafted in (`Carried.good_graft`), taken from the read record's binding opening
(`g`) or from the opened old side's opening. The binding opening's rightmost chunk has the
chaining value the side's opening gives for it.

Who discharges the hypotheses: `ok` `stepCircuit_sound`; `g` as for `stepCircuit_step`; `mem`
`read_mem`. -/
theorem new_bound {T : List Carried.Rec} (w : Nat → BitVec 64) {p : Placed} (ok : ChangeOk w p) (g : Carried.Good T)
    (mem : ∀ r, p.read = some r → recAt w r ∈ T) {l : Nat} {t : Tree} (ns : p.newSide w = some (l, t)) {o : Output}
    (ho : t.out (chunks l) 0 = some o) :
    ∃ t', Bound ⟨keyWords w p, l, o⟩ t' ∧ ∀ v, t.lastCv (chunks l) 0 = some v → Carried.Tails t' l v := by
  cases hg : p.change.grafted l with
  | false =>
    have side := ok.new l t ns hg
    refine ⟨t, bound_of side (by simp [recOf, ho]), fun v hv multi => ?_⟩
    obtain ⟨c, hc, hv'⟩ := Tree.spine_lastCv l t _ 0 side.spine side.fits
    simp only [Nat.zero_add] at hc hv'
    rw [hv'] at hv
    exact ⟨c, hc, Option.some.inj hv⟩
  | true =>
    have G := ok.graft l t ns hg
    obtain ⟨v, lc, hread, hopen⟩ := G.tail
    obtain ⟨o', ho'⟩ := G.out
    have lcv : t.lastCv (chunks l) 0 = some v := Tree.lastCv_of_lastClosed t _ 0 lc
    have tails : ∀ t', Carried.Tails t' l v → ∀ v', t.lastCv (chunks l) 0 = some v' → Carried.Tails t' l v' := by
      intro t' h v' hv'
      rw [lcv] at hv'
      rw [← Option.some.inj hv']
      exact h
    cases e : p.read with
    | some r =>
      have rd := ok.read r e
      obtain ⟨⟨t₀, b₀, tl₀⟩, _⟩ := g _ (mem r e)
      obtain ⟨l0, hl0, len0, b0⟩ := rd.len
      have ll : l0 = l := Option.some.inj (hl0.symm.trans G.old)
      subst ll
      have rlen : (recAt w r).root.len = l0 := by
        show (w (recLen r)).toNat = l0; rw [len0]; exact ofNat_toNat_len b0.2
      have rtail : (recAt w r).tail = v := (hread r e).symm
      rw [rlen, rtail] at tl₀
      have f := G.fits
      rw [← rlen] at f lc ho tl₀
      obtain ⟨t', bt, tt⟩ := Carried.good_graft b₀ tl₀ (by rw [rlen]; exact G.multi) (by rw [rlen]; exact G.keyLast)
        f lc ho
      rw [rlen] at bt tt
      have key : (recAt w r).root.key = keyWords w p := recRoot_key w p r rd.key
      rw [key] at bt
      exact ⟨t', bt, tails t' tt⟩
    | none =>
      obtain ⟨t₀, os, c, hc, hv⟩ := hopen e
      have side₀ := ok.old l t₀ os
      obtain ⟨o₀, ho₀⟩ := side₀.out
      have b₀ : Bound ⟨keyWords w p, l, o₀⟩ t₀ := bound_of side₀ (by simp [recOf, ho₀])
      obtain ⟨t', bt, tt⟩ := Carried.good_graft (r := ⟨keyWords w p, l, o₀⟩) b₀ (fun _ => ⟨c, hc, hv⟩)
        G.multi G.keyLast G.fits lc ho
      exact ⟨t', bt, tails t' tt⟩

/-- **One bank.** Every trace satisfying the emitted circuit of a shape that checks, whose read table
is good, is a `Root.Step` from its parent state to its child state, for the block of its signature
count, last blockhash and the root records it removes and adds: those of the openings it holds, and
each read old side's record.

Who discharges the hypotheses: `hs`, the shape's check by the key's emitter (`openShapeOk_ok`); `g`,
the `stepCircuit_added` of the earlier steps the records are read from, with the seam that says so
(`read_of_added`); for a circuit that reads nothing, `g` holds outright (`Carried.good_nil`). -/
theorem stepCircuit_step (s : Shape) (hs : s.Ok) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (h : (stepCircuit s).Sat pubIo w) (g : Carried.Good (readRecs w s)) :
    Root.Step (Step.parentState w) (blockOf w s) (childState w s) := by
  obtain ⟨ok, inc, acc, digest⟩ := stepCircuit_sound s hs pubIo w h
  let key := fun y : Copy => keyWords (s.view w y) y.1.p
  have ordered (f : Copy → Option Root) (hf : ∀ y ∈ s.ordered, ∀ x, f y = some x → x.key = key y) :
      (s.ordered.filterMap f).Pairwise (fun a b => a.key < b.key) := by
    rw [List.pairwise_filterMap]
    refine inc.imp_of_mem (fun {a b} ha hb lt => ?_)
    intro x hx y hy
    rw [hf a ha x hx, hf b hb y hy]
    exact lt
  have mem : ∀ y ∈ s.ordered, ∀ r, y.1.p.read = some r → recAt (s.view w y) r ∈ readRecs w s :=
    fun y hy r e => read_mem hs w hy e
  refine ⟨Carried.shape_of_reads (d := deltaOf w s) g
    (ordered _ fun y hy x e => oldRec_key (ok y hy) e)
    (ordered _ fun y _ x e => (recOf_key e).1) ?_ ?_, ?_, ?_, ?_⟩
  · intro x hx hx'
    obtain ⟨p, hp, ex⟩ := List.mem_filterMap.1 hx
    obtain ⟨q, hq, ey⟩ := List.mem_filterMap.1 hx'
    obtain ⟨kx, l, t, sx, lx, ox⟩ := recOf_key ex
    have ky := oldRec_key (ok q hq) ey
    have pq : p = q := pairwise_inj key s.ordered inc p hp q hq (kx.symm.trans ky)
    subst pq
    unfold oldRec at ey
    split at ey
    · next r e =>
      obtain rfl := Option.some.inj ey
      obtain ⟨l0, hl0, len0, b0⟩ := ((ok p hp).read r e).len
      have ll : l = l0 := by
        rw [← lx]; show (s.view w p (recLen r)).toNat = l0; rw [len0]; exact ofNat_toNat_len b0.2
      subst ll
      exact ((ok p hp).read r e).differ l t _ hl0 sx ox rfl
    · obtain ⟨ky, l', t', sy, ly, oy⟩ := recOf_key ey
      have ll : l = l' := lx.symm.trans ly
      subst ll
      exact (ok p hp).differ l t' t sy sx (by rw [oy, ox])
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p, hp, e⟩ := List.mem_filterMap.1 hx
      unfold oldRec at e
      split at e
      · next r er =>
        obtain rfl := Option.some.inj e
        exact .inr ⟨_, mem p hp r er, rfl⟩
      · obtain ⟨_, l, t, sx, _, _⟩ := recOf_key e
        rw [sx] at e
        exact .inl ⟨t, bound_of ((ok p hp).old l t sx) e⟩
    · obtain ⟨p, hp, e⟩ := List.mem_filterMap.1 hx
      obtain ⟨kx, l, t, sx, lx, ox⟩ := recOf_key e
      obtain ⟨t', bt, -⟩ := new_bound _ (ok p hp) g (mem p hp) sx ox
      refine .inl ⟨t', ?_⟩
      cases x with
      | mk key len out =>
      simp only at kx lx
      subst kx lx
      exact bt
  · show ((innerOf w 0).drop 40).length = 32
    rw [List.length_drop, Step.innerOf_length]
  · funext i
    apply Fin.ext
    show coordOf w (stepAcc s) i.val = _
    have so := sum_old w s i fun y hy r e => by
      rw [show recRoot (s.view w y) r = (recAt (s.view w y) r).root from rfl, Carried.read_L g (mem y hy r e)]; rfl
    simp only [Root.advance, blockOf, SignedDifference.advance, SignedDifference.net,
      sum_new, Chain.rawInt, Step.parentState, laneRaw]
    rw [so]
    have a := acc i
    rw [sum_sub] at a
    omega
  · show PanZk.Passkey.digestBytes _ = bankHash ((innerOf w 0).take 32) _ ((innerOf w 0).drop 40) _
    rw [digest, bankHash]
    show _ = PanZk.Passkey.sha256 (PanZk.Passkey.sha256 ((innerOf w 0).take 32 ++
      le64 (UInt64.ofNat (lamportsOf ((innerOf w 0).drop 32))) ++ (innerOf w 0).drop 40) ++
      serialize (laneRaw w (stepAcc s)))
    rw [← Step.inner_split _ (Step.innerOf_length w)]

/-- **The added table is good.** On every trace satisfying the emitted circuit of a shape that checks,
whose read table is good, each added record holds the root record of its new side's opening (the
change's address, the new length, the opening's output), bound by an opening whose rightmost chunk's
chaining value is the record's tail (`new_bound`), and the lattice hash of that output. This is what a
later step's read old sides assume (`stepCircuit_step`'s `g`).

Who discharges the hypotheses: as for `stepCircuit_step`. -/
theorem stepCircuit_added (s : Shape) (hs : s.Ok) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (h : (stepCircuit s).Sat pubIo w) (g : Carried.Good (readRecs w s)) :
    Carried.Good (addRecs w s) := by
  obtain ⟨ok, -, -, -⟩ := stepCircuit_sound s hs pubIo w h
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y, hy, l, nb, pn, same⟩ := copy_added (w := w) (List.mem_range.1 hj)
  rw [← recAt_same same]
  have hy := (ordered_perm s hs).mem_iff.2 hy
  have ok := ok y hy
  have mem : ∀ r, y.1.p.read = some r → recAt (s.view w y) r ∈ readRecs w s := fun r e => read_mem hs w hy e
  generalize s.view w y = v at ok mem
  generalize y.1.p = p at ok mem pn
  have ns : p.newSide v = some (l, (p.side true l nb).tree v) := by
    show sideTree v p true p.new = _
    rw [pn]; rfl
  obtain ⟨sb, len, o, ho, ro, lat, tl⟩ := ok.after l _ ns
  have hl := new_len ok ns
  have root : recRoot v p.arec = ⟨keyWords v p, l, o⟩ := by
    simp only [recRoot, keyWords, sb, len, ro, ofNat_toNat_len hl.2]
  obtain ⟨t', bt, tt⟩ := new_bound v ok g mem ns ho
  refine ⟨⟨t', by rw [show (recAt v _).root = _ from root]; exact bt, ?_⟩, ?_⟩
  · rw [show (recAt v _).root = _ from root]
    exact fun multi => tt _ (tl multi) multi
  funext i
  apply Fin.ext
  show readLat v _ i.val = (Root.L (recAt v p.arec).root i).val
  rw [show (recAt v p.arec).root = _ from root]
  exact lat i

/-- **The seam, on words.** When every read record of a step holds, word for word, an added record of
some step whose added table is good, the step's read table is good: the hypothesis `g` of its
`stepCircuit_step`.

Who discharges the hypothesis: the seam over a span's proofs, which shows the two records equal as
committed words, at a point drawn after every commitment, with `stepCircuit_added` of the earlier
steps (`Solana.BankKey.readings_good`). -/
theorem read_of_added (w' : Nat → BitVec 64) (s' : Shape)
    (h : ∀ k, k < s'.reads → ∃ (w : Nat → BitVec 64) (s : Shape) (j : Nat), j < s.adds ∧ Carried.Good (addRecs w s) ∧
      (∀ i, i < recordWords → w' (((readRec s').on k).head + i) = w (((addRec s).on j).head + i)) ∧
      ∀ i, i < latWords → w' (((readRec s').on k).lat + i) = w (((addRec s).on j).lat + i)) :
    Carried.Good (readRecs w' s') := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  obtain ⟨w, s, j, hj, g, hh, hl⟩ := h k (List.mem_range.1 hk)
  rw [recAt_congr _ _ _ _ hh hl]
  exact g _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)

end Solana.OpenStep

#assert_std_axioms Solana.OpenStep.stepCircuit_step Solana.OpenStep.stepCircuit_added Solana.OpenStep.read_of_added
