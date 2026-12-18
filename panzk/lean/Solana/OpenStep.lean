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

## Read sides and the carried tables

`stepCircuit s prev` holds `prev` PREV records before its AFTER records (`BankOpen` module docs).
Read as `Solana.Carried` tables (`recAt`: the root record a record's words hold, `recRoot`, and its
lattice words), they are `prevRecs` and `afterRecs`. A read side's removed record is its PREV
record's root (`oldRec`), whose lattice hash the circuit takes from the record's lattice words.

* `stepCircuit_step`: when the PREV table is `Carried.Good` (every record bound by an opening and
  holding the lattice hash of its output), every satisfying trace is a `Root.Step`.
* `stepCircuit_after`: on every satisfying trace the AFTER table is `Carried.Good`: each record is
  the root record of its new side's opening, bound by it, with the lattice hash of its output.

So `Carried.Good (prevRecs w prev)` of slot `s + 1` is discharged by `stepCircuit_after` of slot
`s` and a certificate that slot `s + 1`'s PREV region holds slot `s`'s AFTER region (or, with a
carried table, records of `s`'s output table, `Carried.good_step`): the seam between two slot
proofs, a shared cut checked at one point drawn after both commitments (seat `slotfold`).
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

/-- The root record the words of the record from `r` hold: its address bytes, its length, the
output its packed root inputs hold (`recOut`). -/
def recRoot (w : Nat → BitVec 64) (r : Nat) : Root :=
  ⟨(List.range 32).map fun i => UInt8.ofNat (w (r + i)).toNat, (w (recLen r)).toNat, recOut w (recPack r)⟩

/-- The record from `r` as a record of a carried table: its root record and its lattice words. -/
def recAt (w : Nat → BitVec 64) (r : Nat) : Carried.Rec :=
  ⟨recRoot w r, fun i => ⟨readLat w r i.val, PanZk.Solana.LatticePack.laneOf_lt _ _⟩⟩

/-- The PREV table of `stepCircuit s prev`: its `prev` records from `changesBase`. -/
def prevRecs (w : Nat → BitVec 64) (prev : Nat) : List Carried.Rec :=
  (List.range prev).map fun k => recAt w (changesBase + recordWords * k)

/-- The AFTER table of `stepCircuit s prev carry`: one record per change with a new side, in order. -/
def afterRecs (w : Nat → BitVec 64) (s : List Change) (prev : Nat) (carry : List Nat := []) : List Carried.Rec :=
  (List.range (afterCount s)).map fun j => recAt w (afterBase prev carry + recordWords * j)

/-- The CARRY table of `stepCircuit s prev carry`: its copies of PREV records. -/
def carryRecs (w : Nat → BitVec 64) (prev : Nat) (carry : List Nat) : List Carried.Rec :=
  (List.range carry.length).map fun j => recAt w (carryBase prev + recordWords * j)

/-- The output table: the CARRY records, then the AFTER records, one region of the trace from
`carryBase prev`. The next step's PREV table is this region. -/
def outRecs (w : Nat → BitVec 64) (s : List Change) (prev : Nat) (carry : List Nat) : List Carried.Rec :=
  carryRecs w prev carry ++ afterRecs w s prev carry

/-- The record a change removes: a read side's PREV record, or its opened old side's. -/
def oldRec (w : Nat → BitVec 64) (p : Placed) : Option Root :=
  match p.read with
  | some (r, _) => some (recRoot w r)
  | none => recOf w p (p.oldSide w)

/-- The records a trace's table removes and adds. -/
def deltaOf (w : Nat → BitVec 64) (s : List Change) (prev : Nat := 0) (carry : List Nat := []) : DeltaOn Root :=
  ⟨(stepPlace s prev carry).filterMap fun p => recOf w p (p.newSide w),
   (stepPlace s prev carry).filterMap (oldRec w)⟩

def blockOf (w : Nat → BitVec 64) (s : List Change) (prev : Nat := 0) (carry : List Nat := []) : Root.Block :=
  ⟨UInt64.ofNat (lamportsOf ((innerOf w 0).drop 32)), (innerOf w 0).drop 40, deltaOf w s prev carry⟩

def childState (w : Nat → BitVec 64) (s : List Change) (prev : Nat := 0) (carry : List Nat := []) : Chain.State :=
  ⟨PanZk.Passkey.digestBytes (PanZk.Solana.BankSlab.digestOf 0 w), laneRaw w (stepAcc s prev carry)⟩

/-- Elements of a list strictly increasing under `f` are determined by `f`. -/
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

theorem sum_filterMap (w : Nat → BitVec 64) (ps : List Placed) (f : Placed → Option (Nat × Tree))
    (i : Fin 1024) :
    SignedDifference.sum (ps.filterMap fun p => recOf w p (f p)) (SignedDifference.value Root.L i) =
      (ps.map fun p => latOpt (f p) i).sum := by
  rw [SignedDifference.sum, sum_filterMap_map]
  congr 1
  apply List.map_congr_left
  intro p _
  cases e : f p with
  | none => simp [recOf, latOpt]
  | some x =>
    obtain ⟨l, t⟩ := x
    cases eo : t.out (chunks l) 0 with
    | none => simp [recOf, latOpt, eo]
    | some o => simp [recOf, latOpt, eo, SignedDifference.value, Root.L]

theorem recRoot_key (w : Nat → BitVec 64) (p : Placed) (r : Nat) (h : ∀ i, i < 32 → w (r + i) = w (p.sb + i)) :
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
  · next r n e =>
    obtain rfl := Option.some.inj h
    exact recRoot_key w p r (ok.read r n e).key
  · exact (recOf_key h).1

theorem sum_old (w : Nat → BitVec 64) (ps : List Placed) (i : Fin 1024)
    (hT : ∀ p ∈ ps, ∀ r n, p.read = some (r, n) → ((Root.L (recRoot w r) i).val : Int) = readLat w r i.val) :
    SignedDifference.sum (ps.filterMap (oldRec w)) (SignedDifference.value Root.L i) =
      (ps.map fun p => oldLat w p i).sum := by
  rw [SignedDifference.sum, sum_filterMap_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  cases e : p.read with
  | some x =>
    obtain ⟨r, n⟩ := x
    simp only [oldRec, oldLat, e, Option.elim, SignedDifference.value]
    exact hT p hp r n e
  | none =>
    simp only [oldRec, oldLat, e]
    cases f : p.oldSide w with
    | none => simp [recOf, latOpt]
    | some x =>
      obtain ⟨l, t⟩ := x
      cases eo : t.out (chunks l) 0 with
      | none => simp [recOf, latOpt, eo]
      | some o => simp [recOf, latOpt, eo, SignedDifference.value, Root.L]

/-- A read side's record is a record of the PREV table. -/
theorem read_mem {s : List Change} {prev : Nat} {carry : List Nat} (hr : ∀ c ∈ s, ∀ k, c.read = some k → k < prev)
    (w : Nat → BitVec 64) {p : Placed} (hp : p ∈ stepPlace s prev carry) {r n : Nat} (e : p.read = some (r, n)) :
    recAt w r ∈ prevRecs w prev := by
  obtain ⟨hc, hk⟩ := place_read s changesBase _ _ p hp
  obtain ⟨k, ek, rfl⟩ := hk r n e
  exact List.mem_map.2 ⟨k, List.mem_range.2 (hr _ hc k ek), rfl⟩

/-- **One bank.** Every trace satisfying the emitted circuit of a well-formed shape whose read
sides read PREV records, and whose PREV table is good, is a `Root.Step` from its parent state to
its child state, for the block of its signature count, last blockhash and the root records it
removes and adds: those of the openings it holds, and each read side's PREV record.

Who discharges the hypotheses: `hs` and `hr`, the shape's check by the key's emitter; `g`, the
previous slot's `stepCircuit_after` with the seam certificate that this PREV region holds records
of its output table (module docs); for a circuit with no PREV records (`prev = 0`), `g` holds
outright (`Carried.good_nil`). -/
theorem stepCircuit_step (s : List Change) (prev : Nat) {carry : List Nat} (hs : ∀ c ∈ s, c.WF)
    (hr : ∀ c ∈ s, ∀ k, c.read = some k → k < prev) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (h : (stepCircuit s prev carry).Sat pubIo w) (g : Carried.Good (prevRecs w prev)) :
    Root.Step (Step.parentState w) (blockOf w s prev carry) (childState w s prev carry) := by
  obtain ⟨ok, inc, acc, digest⟩ := stepCircuit_sound s prev hs pubIo w h
  let ps := stepPlace s prev carry
  have pw : (ps.map (keyWords w)).Pairwise (· < ·) := Step.pairwise_of_increasing _ inc
  rw [List.pairwise_map] at pw
  have ordered (f : Placed → Option Root) (hf : ∀ p ∈ ps, ∀ x, f p = some x → x.key = keyWords w p) :
      (ps.filterMap f).Pairwise (fun a b => a.key < b.key) := by
    rw [List.pairwise_filterMap]
    refine pw.imp_of_mem (fun {a b} ha hb lt => ?_)
    intro x hx y hy
    rw [hf a ha x hx, hf b hb y hy]
    exact lt
  have readL : ∀ p ∈ ps, ∀ r n, p.read = some (r, n) → Root.L (recAt w r).root = (recAt w r).lat :=
    fun p hp r n e => Carried.read_L g (read_mem hr w hp e)
  refine ⟨Carried.shape_of_reads (d := deltaOf w s prev carry) g
    (ordered (oldRec w) fun p hp x e => oldRec_key (ok p hp) e)
    (ordered (fun p => recOf w p (p.newSide w)) fun p _ x e => (recOf_key e).1) ?_ ?_, ?_, ?_, ?_⟩
  · intro x hx hx'
    obtain ⟨p, hp, ex⟩ := List.mem_filterMap.1 hx
    obtain ⟨q, hq, ey⟩ := List.mem_filterMap.1 hx'
    obtain ⟨kx, l, t, sx, lx, ox⟩ := recOf_key ex
    have ky := oldRec_key (ok q hq) ey
    have pq : p = q := pairwise_inj (keyWords w) ps pw p hp q hq (kx.symm.trans ky)
    subst pq
    unfold oldRec at ey
    split at ey
    · next r n e =>
      obtain rfl := Option.some.inj ey
      obtain ⟨l0, hl0, len0, b0⟩ := ((ok p hp).read r n e).len
      have ll : l = l0 := by
        rw [← lx]; show (w (recLen r)).toNat = l0; rw [len0]; exact ofNat_toNat_len b0.2
      subst ll
      exact ((ok p hp).read r n e).differ l t (recOut w (recPack r)) hl0 sx ox rfl
    · obtain ⟨ky, l', t', sy, ly, oy⟩ := recOf_key ey
      have ll : l = l' := lx.symm.trans ly
      subst ll
      exact (ok p hp).differ l t' t sy sx (by rw [oy, ox])
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p, hp, e⟩ := List.mem_filterMap.1 hx
      unfold oldRec at e
      split at e
      · next r n er =>
        obtain rfl := Option.some.inj e
        exact .inr ⟨recAt w r, read_mem hr w hp er, rfl⟩
      · obtain ⟨_, l, t, sx, _, _⟩ := recOf_key e
        rw [sx] at e
        exact .inl ⟨t, bound_of ((ok p hp).old l t sx) e⟩
    · obtain ⟨p, hp, e⟩ := List.mem_filterMap.1 hx
      obtain ⟨_, l, t, sx, _, _⟩ := recOf_key e
      rw [sx] at e
      exact .inl ⟨t, bound_of ((ok p hp).new l t sx) e⟩
  · show ((innerOf w 0).drop 40).length = 32
    rw [List.length_drop, Step.innerOf_length]
  · funext i
    apply Fin.ext
    show coordOf w (stepAcc s prev carry) i.val = _
    have so := sum_old w (stepPlace s prev carry) i fun p hp r n e => by
      rw [show recRoot w r = (recAt w r).root from rfl, readL p hp r n e]; rfl
    simp only [Root.advance, blockOf, deltaOf, SignedDifference.advance, SignedDifference.net,
      sum_filterMap, Chain.rawInt, Step.parentState, laneRaw]
    rw [so]
    have a := acc i
    rw [sum_sub] at a
    omega
  · show PanZk.Passkey.digestBytes _ = bankHash ((innerOf w 0).take 32) _ ((innerOf w 0).drop 40) _
    rw [digest, bankHash]
    show _ = PanZk.Passkey.sha256 (PanZk.Passkey.sha256 ((innerOf w 0).take 32 ++
      le64 (UInt64.ofNat (lamportsOf ((innerOf w 0).drop 32))) ++ (innerOf w 0).drop 40) ++
      serialize (laneRaw w (stepAcc s prev carry)))
    rw [← Step.inner_split _ (Step.innerOf_length w)]

/-- **The AFTER table is good.** On every trace satisfying the emitted circuit of a well-formed
shape, each record of its AFTER region holds the root record of its new side's opening (the
change's address, the new length, the opening's output), bound by that opening, and the lattice
hash of that output. This is what the next slot's read sides assume of its PREV table
(`stepCircuit_step`'s `g`). -/
theorem stepCircuit_after (s : List Change) (prev : Nat) {carry : List Nat} (hs : ∀ c ∈ s, c.WF) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (h : (stepCircuit s prev carry).Sat pubIo w) : Carried.Good (afterRecs w s prev carry) := by
  obtain ⟨ok, -, -, -⟩ := stepCircuit_sound s prev hs pubIo w h
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  obtain ⟨p, hp, l, nb, pn, pa⟩ := place_arec s changesBase (afterBase prev carry) (bodyBase s prev carry) j
    (List.mem_range.1 hj)
  have ns : p.newSide w = some (l, (p.side l nb).tree w) := by
    show sideTree w p p.new = _
    rw [pn]; rfl
  obtain ⟨sb, len, o, ho, ro, lat⟩ := (ok p hp).after l _ ns
  have side := (ok p hp).new l _ ns
  rw [pa] at sb len ro lat
  have root : recRoot w (afterBase prev carry + recordWords * j) = ⟨keyWords w p, l, o⟩ := by
    simp only [recRoot, keyWords, sb, len, ro, ofNat_toNat_len side.len.2]
  have hrc : recOf w p (some (l, (p.side l nb).tree w)) = some ⟨keyWords w p, l, o⟩ := by
    simp [recOf, ho]
  refine ⟨⟨_, by rw [show (recAt w _).root = _ from root]; exact bound_of side hrc⟩, ?_⟩
  funext i
  apply Fin.ext
  show readLat w _ i.val = (Root.L (recAt w (afterBase prev carry + recordWords * j)).root i).val
  rw [show (recAt w (afterBase prev carry + recordWords * j)).root = _ from root]
  exact lat i

/-- A record's view reads only its `recordWords` words. -/
theorem recAt_congr (w : Nat → BitVec 64) (r r' : Nat) (h : ∀ i, i < recordWords → w (r + i) = w (r' + i)) :
    recAt w r = recAt w r' := by
  have hk : ∀ i, i < 32 → w (r + i) = w (r' + i) := fun i hi => h i (by unfold recordWords; omega)
  have hl : w (recLen r) = w (recLen r') := h 32 (by decide)
  have hp : ∀ i, i < 13 → w (recPack r + i) = w (recPack r' + i) := fun i hi => by
    simpa [recPack, Nat.add_assoc] using h (33 + i) (by unfold recordWords; omega)
  have ht : ∀ i, i < 256 → w (recLat r + i) = w (recLat r' + i) := fun i hi => by
    simpa [recLat, Nat.add_assoc] using h (46 + i) (by unfold recordWords; omega)
  have a : ∀ i : Fin 8, w (recPack r + i.val / 2) = w (recPack r' + i.val / 2) := fun i => hp _ (by omega)
  have b : ∀ i : Fin 16, w (recPack r + 4 + i.val / 2) = w (recPack r' + 4 + i.val / 2) := fun i => by
    simpa [Nat.add_assoc] using hp (4 + i.val / 2) (by omega)
  have ro : recOut w (recPack r) = recOut w (recPack r') := by
    unfold recOut
    simp only [a, b, hp 12 (by decide)]
  have rk : ((List.range 32).map fun i => UInt8.ofNat (w (r + i)).toNat) =
      (List.range 32).map fun i => UInt8.ofNat (w (r' + i)).toNat :=
    List.map_congr_left fun i hi => by rw [hk i (List.mem_range.1 hi)]
  have rl : ∀ i : Fin 1024, readLat w r i.val = readLat w r' i.val := fun i => by
    simp only [readLat]; rw [ht _ (by omega)]
  unfold recAt recRoot
  simp only [rk, hl, ro, rl]

/-- **The output table is good.** When the PREV table is good and `carry` names PREV records, on
every satisfying trace the step's output table is good: each CARRY record is the PREV record it
copies (`BankOpen.stepCircuit_carry`), and the AFTER records are good (`stepCircuit_after`). So
`Carried.Good` passes from a step's PREV table to its output table, which the seam makes the next
step's PREV table.

Who discharges the hypotheses: `hs`, `hc`, the shape's check by the key's emitter; `g` as for
`stepCircuit_step`. -/
theorem stepCircuit_out (s : List Change) (prev : Nat) {carry : List Nat} (hs : ∀ c ∈ s, c.WF)
    (hc : ∀ k ∈ carry, k < prev) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (stepCircuit s prev carry).Sat pubIo w) (g : Carried.Good (prevRecs w prev)) :
    Carried.Good (outRecs w s prev carry) := by
  have cp := stepCircuit_carry s prev pubIo w h
  refine Carried.good_step g (stepCircuit_after s prev hs pubIo w h) fun x hx => ?_
  rcases List.mem_append.1 hx with hx | hx
  · left
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have hj := List.mem_range.1 hj
    have m : carry.getD j 0 ∈ carry := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, List.getElem_mem]
    rw [recAt_congr w _ _ (cp j hj)]
    exact List.mem_map.2 ⟨carry.getD j 0, List.mem_range.2 (hc _ m), rfl⟩
  · exact .inr hx

end Solana.OpenStep

#assert_std_axioms Solana.OpenStep.stepCircuit_step Solana.OpenStep.stepCircuit_after Solana.OpenStep.stepCircuit_out
