import PanZk.Zkvm.SemVmQueryPhase
import Dsig.Tactics.StdAxioms

/-! # The query phase, stage by stage

`BinPcsVerify.queryPhase` rebuilds the opened fibers of every stage after `0` from the folds of the
stage before and the sent symbols (`rebuildGo`), checks every stage's Merkle multi-opening
(`rootFromOpening`, `merkleGo`) and the last stage's folds against the final codeword. The opening's
`sem_vm` program does the same work in other units: a chain of leaf lanes per stage, each lane one
fiber (its query, its rebuilt symbols, its leaf digest in the stage's queue, its fold in the stage's
fold table), and a chain of climb lanes per stage over the queue.

This file states `queryPhase` in those units. A stage's queries `L s` and folds `V s` are lists the
program's tables hold; `LaterOk` says that every stage after `0` rebuilds its fibers and folds as
`rebuildGo` does (`fibersOf`, `foldsOf`), `MerkleLater` that every such stage's opening reaches its
root. `queryPhase_ok_of` reduces `queryPhase … = .ok ()` to stage `0`'s queries, base fibers, folds
and opening, `LaterOk`, `MerkleLater`, and the last stage's folds on the final codeword. -/

namespace PanZk.Zkvm.TransparentQueryModel

open Dsig.Spine.BinPcsVerify
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.BinField (GF2_64)
open Dsig.Piop.CommRingOps (zero)
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)

set_option autoImplicit false

/-- A later stage's fibers: at every position of the queried fibers `nextQ` (`2^k` each), the fold
of the stage before where it queried that position, else the next sent symbol (`fill`). -/
def fibersOf (k : Nat) (nextQ prev : List Nat) (folds ext : List E) : List E :=
  fill (nextQ.flatMap fun q => (List.range (2 ^ k)).map (q * 2 ^ k + ·)) (prev.zip folds) ext

/-- The folds of a stage's fibers, one per query. -/
def foldsOf (tws : Subspaces) (fc : Array (E × E)) (k step : Nat) (qs : List Nat) (fibers : List E) : List E :=
  (qs.zip (chunks (2 ^ k) fibers)).map fun (q, f) => foldFiber tws fc q k step f

/-- **The stages after `0` rebuild as `rebuildGo` does**: stage `s` (fold `k`, fold-round offset
`step`) queries the deduplicated shifts of the stage before's queries, sends no base symbols and as
many symbols as positions its fibers do not get from the stage before, and its folds are those of
its rebuilt fibers. -/
def LaterOk (tws : Subspaces) (fc : Array (E × E)) (pf : Proof) (L : Nat → List Nat) (V : Nat → List E) :
    List Nat → Nat → Nat → Prop
  | [], _, _ => True
  | k :: ks, s, step =>
    L s = dedupSorted ((L (s - 1)).map (· >>> k)) ∧ (pf.openings.getD s default).base = [] ∧
    (pf.openings.getD s default).ext.length = (L s).length * 2 ^ k - (L (s - 1)).length ∧
    V s = foldsOf tws fc k step (L s) (fibersOf k (L s) (L (s - 1)) (V (s - 1)) (pf.openings.getD s default).ext) ∧
    LaterOk tws fc pf L V ks (s + 1) (step + k)

/-- The stages after `0` as `rebuildGo` returns them: each stage's queries and fibers. -/
def stagesOf (pf : Proof) (L : Nat → List Nat) (V : Nat → List E) : List Nat → Nat → List (List Nat × List E)
  | [], _ => []
  | k :: ks, s => (L s, fibersOf k (L s) (L (s - 1)) (V (s - 1)) (pf.openings.getD s default).ext) ::
      stagesOf pf L V ks (s + 1)

/-- **Every stage after `0` reaches its root**: stage `s` of height `d - k` opens its fibers' leaf
digests to the inner root `s - 1`, in the Merkle suite `ms`. -/
def MerkleLater (ms : MerkleSuite) (pf : Proof) : List Nat → Nat → Nat → List (List Nat × List E) → Prop
  | k :: ks, s, d, (qs, fibers) :: rest =>
    rootFromOpening ms s (d - k) ((qs.zip (chunks (2 ^ k) fibers)).map fun (q, f) => (q, hashLeafExt ms s q f))
      (pf.openings.getD s default).sibs = some (pf.roots.getD (s - 1) []) ∧ MerkleLater ms pf ks (s + 1) (d - k) rest
  | _, _, _, _ => True

theorem rebuildGo_ok (tws : Subspaces) (fc : Array (E × E)) (pf : Proof) (L : Nat → List Nat) (V : Nat → List E) :
    ∀ (ks : List Nat) (s step : Nat), 1 ≤ s → LaterOk tws fc pf L V ks s step →
      rebuildGo tws fc pf ks s step (L (s - 1)) (V (s - 1)) =
        .ok (stagesOf pf L V ks s, L (s - 1 + ks.length), V (s - 1 + ks.length))
  | [], s, step, _, _ => by simp [rebuildGo, stagesOf]
  | k :: ks, s, step, hs, ⟨hL, hb, he, hV, hrest⟩ => by
    have ih := rebuildGo_ok tws fc pf L V ks (s + 1) (step + k) (by omega) hrest
    rw [Nat.add_sub_cancel] at ih
    rw [rebuildGo]
    simp only [← hL, hb, List.isEmpty_nil, Bool.not_true, he, bne_self_eq_false, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
    have hf : (List.zip (L s) (chunks (2 ^ k) (fill ((L s).flatMap fun q => (List.range (2 ^ k)).map (q * 2 ^ k + ·))
        ((L (s - 1)).zip (V (s - 1))) (pf.openings.getD s default).ext))).map
        (fun (q, f) => foldFiber tws fc q k step f) = V s := by rw [hV]; rfl
    rw [hf, ih]
    simp only [stagesOf, fibersOf, List.length_cons, show s - 1 + (ks.length + 1) = s + ks.length by omega]

theorem merkleGo_ok (ms : MerkleSuite) (pf : Proof) : ∀ (ks : List Nat) (s d : Nat) (st : List (List Nat × List E)),
    MerkleLater ms pf ks s d st → merkleGo ms pf ks s d st = .ok ()
  | k :: ks, s, d, (qs, fibers) :: rest, ⟨h, hr⟩ => by
    simp only [merkleGo, h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact merkleGo_ok ms pf ks (s + 1) (d - k) rest hr
  | [], _, _, _, _ => by simp [merkleGo]
  | _ :: _, _, _, [], _ => by simp [merkleGo]

/-- **The query phase, stage by stage.** With `L s` and `V s` the queries and folds of stage `s`:
the query phase accepts when the proof has a stage per fold and the fold challenges are
`totalFolds r` pairs, stage `0` queries the sorted, deduplicated indices, sends `2^f0` base symbols
per query and no field symbols, folds its base fibers to `V 0` and opens their leaf digests to the
root, the later stages rebuild (`LaterOk`) and reach their roots (`MerkleLater`), and the last
stage's folds are the final codeword's values at its queries. -/
theorem queryPhase_ok_of (ms : MerkleSuite) (r : Row) (root : Bytes) (pf : Proof) (rFold : List (E × E)) (fin : List E)
    (qIdx : List Nat) (L : Nat → List Nat) (V : Nat → List E)
    (hop : pf.openings.length = r.folds.length) (hrf : rFold.length = totalFolds r)
    (hL0 : L 0 = dedupSorted (qIdx.mergeSort (· ≤ ·)))
    (hb : (pf.openings.headD default).base.length = (L 0).length * 2 ^ r.folds.headD 0)
    (he : (pf.openings.headD default).ext = [])
    (hV0 : V 0 = ((L 0).zip (chunks (2 ^ r.folds.headD 0) (pf.openings.headD default).base)).map fun (q, f) =>
      foldFiber (twBases (d0 r) (wordVars r + 1)) rFold.toArray q (r.folds.headD 0) 0 (f.map ofLimb0))
    (hroot : rootFromOpening ms 0 (d0 r - r.folds.headD 0)
      (((L 0).zip (chunks (2 ^ r.folds.headD 0) (pf.openings.headD default).base)).map fun (q, f) =>
        (q, hashLeafGf ms 0 q f)) (pf.openings.headD default).sibs = some root)
    (hlater : LaterOk (twBases (d0 r) (wordVars r + 1)) rFold.toArray pf L V r.folds.tail 1 (r.folds.headD 0))
    (hmerkle : MerkleLater ms pf r.folds.tail 1 (d0 r - r.folds.headD 0) (stagesOf pf L V r.folds.tail 1))
    (hfin : ((L r.folds.tail.length).zip (V r.folds.tail.length)).all (fun (pos, f) =>
      (finalCodeword r (twBases (d0 r) (wordVars r + 1)) fin).getD pos zero == f) = true) :
    queryPhase ms r root pf rFold fin qIdx = .ok () := by
  have hrb := rebuildGo_ok (twBases (d0 r) (wordVars r + 1)) rFold.toArray pf L V r.folds.tail 1
    (r.folds.headD 0) (Nat.le_refl _) hlater
  simp only [Nat.sub_self, Nat.zero_add] at hrb
  unfold queryPhase
  simp only [hop, hrf, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, ← hL0, hb, he,
    List.isEmpty_nil, Bool.not_true]
  rw [← hV0, hrb]
  simp only [hroot, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, merkleGo_ok ms pf _ _ _ _ hmerkle]
  simp only [hfin, ↓reduceIte]

#assert_std_axioms rebuildGo_ok merkleGo_ok queryPhase_ok_of

end PanZk.Zkvm.TransparentQueryModel
