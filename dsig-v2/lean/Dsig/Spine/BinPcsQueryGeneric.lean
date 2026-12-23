-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.BinPcsCFinalAt
import Dsig.Spine.BinPcsPaths
import Dsig.BinField.ChallengeFieldAlg

/-!
# The query phase of a binary proof over any challenge field

`Dsig.Spine.BinPcsVerify` reads the query phase of `pcs.rs` at `GF(2^320)`. The Rust is generic in the challenge field
(`E: ChallengeField`); here are its folds and its last polynomial over `F : ChallengeField`, and the query phase of the
canopy-path encoding (`verify_canopy_paths`) as `binPcsVerifyAt`'s `baseFoldAccepts`:

* `foldPairG`, `foldFiberG`: `fold_pair` and `fold_fiber`, the fiber's symbols folded round by round at the points of the
  code's table (`BinPcsVerify.twiddle`, `point`);
* `finalAtG`: `final_codeword_at`, the last polynomial's code word at one position, its low coefficients paired at the
  position's point step by step and the high one times the point at the last step;
* `laterFolds`, `queryFoldsOk`: a query's chain of folds, each later fiber's symbol at the query's place the fold of the
  fiber before, and the last fold the last code word's entry at the place;
* `queryPathsOk`, `canopiesOk`, `queryPhaseG`, `baseFoldOfG`: each fiber's leaf climbs its tree to a digest of the canopy
  (`BinPcsPaths.queryOk`), and each canopy is hashed to its root (`BinPcsPaths.canopyRoot`).

At `bin320` the folds and the last code word are those of `BinPcsVerify`: `foldFiberG_bin320` (`foldFiber`) and
`finalAtG_bin320` (`finalCodeword`'s entry, by `BinPcsCFinalAt.fcAt_eq`).
-/

namespace Dsig.Spine.BinPcsQueryGeneric

open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Spine.BinPcsVerify (Subspaces Bytes MerkleSuite twiddle point twBases gfBytes hashLeaf hashLeafGf)
open Dsig.Spine.BinPcsPaths (queryOk canopyRoot)
open Dsig.Emit.Duplex (Permutation)

set_option autoImplicit false

variable {F : ChallengeField}

/-! ## Folds -/

/-- `mul_gf64`: a value times an element of `GF(2^64)`. -/
def mulGF (a : F.E) (s : GF2_64) : F.E := a * ofLimb0 s

/-- `fold_pair`: `lo + (x + α + β y)(lo + hi)`. -/
def foldPairG (lo hi : F.E) (x y : GF2_64) (a b : F.E) : F.E := lo + (ofLimb0 x + a + mulGF b y) * (lo + hi)

/-- One fold of a row at step `st`, its pair `u` at the points of index `j + u`, with the step's coins. -/
def foldRowG (tws : Subspaces) (fc : List (F.E × F.E)) (st j : Nat) (cur : List F.E) : List F.E :=
  (List.range (cur.length / 2)).map fun u =>
    foldPairG (cur.getD (2 * u) 0) (cur.getD (2 * u + 1) 0) (twiddle tws st (j + u)) (point tws (st + 1) (j + u))
      (fc.getD st (0, 0)).1 (fc.getD st (0, 0)).2

def foldFiberGoG (tws : Subspaces) (fc : List (F.E × F.E)) (q k step : Nat) : Nat → Nat → List F.E → List F.E
  | 0, _, cur => cur
  | n + 1, loc, cur => foldFiberGoG tws fc q k step n (loc + 1) (foldRowG tws fc (step + loc) (q <<< (k - 1 - loc)) cur)

/-- `fold_fiber`: the `2^k` symbols of the fiber at index `q` of the stage that starts at step `step`, folded by the
coins `fc` of its steps. -/
def foldFiberG (tws : Subspaces) (fc : List (F.E × F.E)) (q k step : Nat) (fiber : List F.E) : F.E :=
  (foldFiberGoG tws fc q k step k 0 fiber).getD 0 0

/-! ## The last polynomial's code word at a position -/

/-- The low coefficients `c` paired at the points of position `pos` from step `step` on, `n` steps. -/
def fcAtG (tws : Subspaces) : Nat → Nat → Nat → (Nat → F.E) → F.E
  | _, 0, _, c => c 0
  | step, n + 1, pos, c => fcAtG tws (step + 1) n (pos / 2) (fun k => c (2 * k) + mulGF (c (2 * k + 1)) (point tws step pos))

/-- `final_codeword_at`: the entry at position `pos` of the code word of the last polynomial, `2^fv` low coefficients and
the high one, on the domain of step `tf`. -/
def finalAtG (tws : Subspaces) (tf fv : Nat) (fin : List F.E) (pos : Nat) : F.E :=
  fcAtG tws tf fv pos (fun k => fin.getD k 0) + mulGF (fin.getD (2 ^ fv) 0) (point tws (tf + fv) (pos / 2 ^ fv))

/-! ## A query's chain of folds -/

/-- The stages after the first: at a stage of `k` folds, the symbol at the query's place `pos % 2^k` of the fiber at index
`pos / 2^k` is the value `v` the stage before folded to, and the fiber's fold is the next value. The place and value of the
last fold, or none. -/
def laterFolds (tws : Subspaces) (fc : List (F.E × F.E)) : List Nat → Nat → Nat → F.E → List (List F.E) → Option (Nat × F.E)
  | [], _, pos, v, _ => some (pos, v)
  | _ :: _, _, _, _, [] => none
  | k :: ks, step, pos, v, f :: fs =>
    if f.getD (pos % 2 ^ k) 0 = v then laterFolds tws fc ks (step + k) (pos / 2 ^ k) (foldFiberG tws fc (pos / 2 ^ k) k step f) fs
    else none

/-- **A query's folds**: the first stage's fiber at index `q`, of `GF(2^64)` symbols, folds to a value; each later stage's
fiber has it at its place and folds on; the last fold is the last code word's entry at its place. -/
def queryFoldsOk (p : BinPcsShape) (tws : Subspaces) (fc : List (F.E × F.E)) (fin : List F.E) (q : Nat) (base : List GF2_64)
    (fibers : List (List F.E)) : Bool :=
  match laterFolds tws fc p.folds.tail (p.folds.headD 0) q (foldFiberG tws fc q (p.folds.headD 0) 0 (base.map ofLimb0)) fibers with
  | some (pos, v) => decide (finalAtG tws p.totalFolds p.finalVars fin pos = v)
  | none => false

/-! ## The trees in the canopy-path encoding -/

/-- The bytes of a value: its words, little-endian (`hash_field_leaf` of extension symbols). -/
def extBytesG (a : F.E) : Bytes := a.1.flatMap gfBytes

/-- `hash_field_leaf` of extension symbols. -/
def hashLeafExtG [Permutation] (ms : MerkleSuite) (tree idx : Nat) (vals : List F.E) : Bytes :=
  hashLeaf ms tree idx (vals.flatMap extBytesG)

/-- The bits of a stage-`0` index below the index of a fiber of stage `s`: the folds of stages `1` to `s`. -/
def shiftOf (p : BinPcsShape) (s : Nat) : Nat := ((p.folds.drop 1).take s).sum

/-- The height of stage `s`'s tree. -/
def heightOf (p : BinPcsShape) (s : Nat) : Nat := p.d0 - p.folds.headD 0 - shiftOf p s

/-- One query's openings: the first fiber's `GF(2^64)` symbols, each later fiber's symbols (all `2^k` of them, the folded
one at its place), and for each tree the digests next to the way up from the leaf to the canopy. -/
structure QueryOpening (F : ChallengeField) where
  base : List GF2_64
  fibers : List (List F.E)
  paths : List (List Bytes)

/-- What a proof in the canopy-path encoding has for the queries: the roots of the trees after the first, each tree's
canopy, and each query's openings. -/
structure PathsProof (F : ChallengeField) where
  roots : List Bytes
  canopies : List (List Bytes)
  queries : List (QueryOpening F)

/-- **A query's leaves climb to their canopies**: in tree `s`, the leaf of the fiber at index `q / 2^shift s`, with the
digests next to its way up, is the canopy's digest the index's top bits name. -/
def queryPathsOk [Permutation] (ms : MerkleSuite) (p : BinPcsShape) (c : Nat) (canopies : List (List Bytes)) (q : Nat)
    (op : QueryOpening F) : Bool :=
  (List.range p.folds.length).all fun s =>
    let at_ := q / 2 ^ shiftOf p s
    let leaf := if s = 0 then hashLeafGf ms 0 at_ op.base else hashLeafExtG ms s at_ (op.fibers.getD (s - 1) [])
    queryOk ms s (heightOf p s) c (canopies.getD s []) (at_, leaf, op.paths.getD s [])

/-- **The canopies hash to the roots**: tree `0`'s to the commitment's root, tree `s`'s to the proof's root `s - 1`. -/
def canopiesOk [Permutation] (ms : MerkleSuite) (p : BinPcsShape) (c : Nat) (root : Bytes) (pf : PathsProof F) : Bool :=
  pf.canopies.length == p.folds.length && (List.range p.folds.length).all fun s =>
    decide (c ≤ heightOf p s) && (pf.canopies.getD s []).length == 2 ^ c &&
      canopyRoot ms s (heightOf p s - c) c (pf.canopies.getD s []) == (if s = 0 then root else pf.roots.getD (s - 1) [])

/-- **The query phase in the canopy-path encoding** (`verify_canopy_paths`) on the fold coins `rFold`, the last polynomial
`fin` and the drawn stage-`0` fiber indices `qIdx`, with canopies of depth `c`: the canopies hash to the roots, and every
query's leaves climb to them and its folds end at the last code word. -/
def queryPhaseG [Permutation] (ms : MerkleSuite) (p : BinPcsShape) (c : Nat) (root : Bytes) (pf : PathsProof F)
    (rFold : List (F.E × F.E)) (fin : List F.E) (qIdx : List Nat) : Bool :=
  let tws := twBases p.d0 (p.wordVars + 1)
  rFold.length == p.totalFolds && qIdx.length == pf.queries.length && canopiesOk ms p c root pf &&
    (qIdx.zip pf.queries).all fun qo =>
      queryPathsOk ms p c pf.canopies qo.1 qo.2 && queryFoldsOk p tws rFold fin qo.1 qo.2.base qo.2.fibers

/-- The query phase as `binPcsVerifyAt`'s `baseFoldAccepts`. -/
def baseFoldOfG [Permutation] (ms : MerkleSuite) (p : BinPcsShape) (c : Nat) (root : Bytes) (pf : PathsProof F) (_ _ : F.E)
    (rFold : List (F.E × F.E)) (fin : List F.E) (qIdx : List Nat) : Bool :=
  queryPhaseG ms p c root pf rFold fin qIdx

/-! ## At `GF(2^320)` -/

section Bin320

open Dsig.Spine.BinPcsVerify (E mulG foldPair foldFiberGo foldFiber finalCodeword totalFolds fcLayer)
open Dsig.Spine.BinPcsVerifyEval (mulG_eq toArray_getD)
open Dsig.Verifier.BinPcsCFinalAt (fcAtF fcAt_eq)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

theorem array_getD_toList {β : Type} (A : Array β) (u : Nat) (d : β) : A.getD u d = A.toList.getD u d := by
  rw [← toArray_getD, Array.toArray_toList]

theorem foldPairG_bin320 (lo hi : E) (x y : GF2_64) (a b : E) : foldPairG (F := bin320) lo hi x y a b = foldPair lo hi x y a b := by
  show CommRingOps.add lo (CommRingOps.mul (CommRingOps.add (CommRingOps.add (ofLimb0 x) a) (CommRingOps.mul b (ofLimb0 y)))
    (CommRingOps.add lo hi)) = _
  rw [LawfulCommRing.mul_comm b, ← mulG_eq]
  rfl

theorem foldFiberGo_toList (tws : Subspaces) (l : List (E × E)) (q k step : Nat) : ∀ (n loc : Nat) (cur : Array E),
    (foldFiberGo tws l.toArray q k step n loc cur).toList = foldFiberGoG (F := bin320) tws l q k step n loc cur.toList
  | 0, _, _ => rfl
  | n + 1, loc, cur => by
    rw [foldFiberGo, foldFiberGoG, foldFiberGo_toList tws l q k step n (loc + 1)]
    congr 1
    rw [Array.toList_map, List.toList_toArray]
    unfold foldRowG
    rw [Array.length_toList]
    refine List.map_congr_left fun u _ => ?_
    rw [array_getD_toList, array_getD_toList]
    have e : (l.toArray.getD (step + loc) (CommRingOps.zero, CommRingOps.zero)) = l.getD (step + loc) (CommRingOps.zero, CommRingOps.zero) := toArray_getD l _ _
    simp only [Array.getD] at e
    rw [e]
    exact (foldPairG_bin320 _ _ _ _ _ _).symm

/-- **At `GF(2^320)`, `foldFiberG` is `foldFiber`.** -/
theorem foldFiberG_bin320 (tws : Subspaces) (l : List (E × E)) (q k step : Nat) (fiber : List E) :
    foldFiberG (F := bin320) tws l q k step fiber = foldFiber tws l.toArray q k step fiber := by
  unfold foldFiberG foldFiber
  rw [array_getD_toList, foldFiberGo_toList, List.toList_toArray]
  rfl

theorem fcAtF_eq (tws : Subspaces) : ∀ (step n pos : Nat) (c : Nat → E), fcAtF tws step n pos c = fcAtG (F := bin320) tws step n pos c
  | _, 0, _, _ => rfl
  | step, n + 1, pos, c => by
    rw [fcAtF, fcAtG, fcAtF_eq tws (step + 1) n (pos / 2)]
    congr 1
    funext k
    show CommRingOps.add (c (2 * k)) (mulG (c (2 * k + 1)) (point tws step pos)) =
      CommRingOps.add (c (2 * k)) (CommRingOps.mul (c (2 * k + 1)) (ofLimb0 (point tws step pos)))
    rw [mulG_eq, LawfulCommRing.mul_comm]

/-- **At `GF(2^320)`, `finalAtG` is `finalCodeword`'s entry** at every position of its domain, for every last polynomial of
at most `2^finalVars + 1` coefficients. -/
theorem finalAtG_bin320 (r : Row) (hlir : 1 ≤ r.logInvRate) (tws : Subspaces) (fc : List E) (hfc : fc.length ≤ 2 ^ r.finalVars + 1)
    (pos : Nat) (hpos : pos < 2 ^ (r.finalVars + r.logInvRate)) :
    finalAtG (F := bin320) tws (totalFolds r) r.finalVars fc pos = (finalCodeword r tws fc).getD pos CommRingOps.zero := by
  rw [fcAt_eq r hlir tws fc hfc pos hpos, fcAtF_eq, mulG_eq, LawfulCommRing.mul_comm]
  rfl

end Bin320

#assert_std_axioms foldFiberG_bin320 finalAtG_bin320

end Dsig.Spine.BinPcsQueryGeneric
