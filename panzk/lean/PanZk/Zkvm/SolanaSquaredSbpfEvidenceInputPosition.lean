-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputNext

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (vs)
open PanZk.Zkvm.ProofFission.Book (Below)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}

/-- Layout of the two cells describing an interval of input words [start, stop).
A zero size denotes a literal. The high bit of the tail size at bit 32 excludes
those cells from the account comparison. -/
structure Segment where
  start : Word
  stop : Word
  size : Word
  ptr : Word

def segmentAt (mem : Heap) (s : Word) : Segment :=
  ⟨(mem s).1, (mem s).2, (mem (s + 1#64)).1, (mem (s + 1#64)).2⟩

def Segment.words (s : Segment) : List Word := [s.start, s.stop, s.size, s.ptr]

theorem segmentAt_of_heapWords {s : Word} {a : Segment}
    (h : heapWords mem s 2 = a.words) : segmentAt mem s = a := by
  cases a
  simp [heapWords, Segment.words] at h
  simp [segmentAt, h]

def inputMsg (mem : Heap) (p : Word) := (mem (p + 2#64)).1
def inputKeys (mem : Heap) (p : Word) := (mem (p + 3#64)).1
def keyCount (mem : Heap) (msg : Word) := ((mem msg).2 >>> 24) &&& 255#64
def indicesAtSpec (n : Word) := (n <<< 5) + 47#64

def places (mem : Heap) (p : Word) : Word :=
  let msg := inputMsg mem p
  byteAtSpec mem msg (indicesAtSpec (keyCount mem msg) + 0xffffffffffffffff#64)

def placeKey (mem : Heap) (p i : Word) : Word :=
  let msg := inputMsg mem p
  byteAtSpec mem msg (indicesAtSpec (keyCount mem msg) + i)

def keyRecord (mem : Heap) (p a : Word) := mem (inputKeys mem p + (a <<< 2))
def cellsAtKey (mem : Heap) (p a : Word) := (keyRecord mem p a).1
def firstAtKey (mem : Heap) (p a : Word) := (keyRecord mem p a).2
def cellLengths (mem : Heap) (cells : Word) := mem (cells + 10#64)
def roundedWords (len : Word) : Word := (len + 7#64) >>> 3

def cellSpan (mem : Heap) (cells : Word) : Word :=
  let l := cellLengths mem cells
  roundedWords (if l.1.toNat < l.2.toNat then l.2 else l.1) + 11#64

/-- A repeated account occupies only its literal first index. The longer
length selects the number of compared cells. Only the old length advances
the cursor, with 1280 words of growth space and a rent epoch word. -/
def placeSegment (mem : Heap) (p i start : Word) : Segment :=
  let a := placeKey mem p i
  let cells := cellsAtKey mem p a
  let first := firstAtKey mem p a
  if first.toNat < i.toNat then ⟨start, start + 1#64, 0#64, first⟩
  else ⟨start, start + roundedWords (cellLengths mem cells).1 + 1292#64,
    cellSpan mem cells, cells⟩

structure PlaceOk (mem : Heap) (p i start seg : Word) : Prop where
  index : (placeKey mem p i).toNat < (keyCount mem (inputMsg mem p)).toNat
  earlier : (firstAtKey mem p (placeKey mem p i)).toNat ≤ i.toNat
  same : placeKey mem p (firstAtKey mem p (placeKey mem p i)) = placeKey mem p i
  size : (cellLengths mem (cellsAtKey mem p (placeKey mem p i))).1.toNat < 2^23
  segment : segmentAt mem seg = placeSegment mem p i start

/-- A linked sequence of real per-position checks, ending at the returned word. -/
inductive Positions (mem : Heap) (p : Word) : Word → Word → Word → Word → Prop
  | more {i start seg ret} : PlaceOk mem p i start seg →
      (i + 1#64).toNat < (places mem p).toNat →
      Positions mem p (i + 1#64) (placeSegment mem p i start).stop (seg + 2#64) ret →
      Positions mem p i start seg ret
  | last {i start seg} : PlaceOk mem p i start seg →
      ¬ (i + 1#64).toNat < (places mem p).toNat →
      Positions mem p i start seg (placeSegment mem p i start).stop

def PositionOk (mem : Heap) (i p : Word) (cs : List Word) (ret : Word) : Prop :=
  Positions mem p i (cs.getD 0 0#64) (cs.getD 1 0#64) ret

set_option maxHeartbeats 2500000 in
theorem position_bwp (ih : Provides CallOk 32 2 (PositionOk mem)) :
    RegionBWP mem sponge CallOk 2 position (PositionOk mem) := by
  intro V es i p cs _ hi hp hv
  have hs : V 2 = cs.getD 0 0#64 := hv 0 (by decide)
  have hg : V 3 = cs.getD 1 0#64 := hv 1 (by decide)
  unfold position arg0W arg1W carryInW indicesAt atCell k
  simp only [sem_pure_bind, sem_bind_assoc]
  bstep m hm
  bstep msg hmsg
  bstep r hr
  bstep keys hkeys
  bstep head hhead
  bstep high hhigh
  bstep ff hff
  bstep n hn
  bstep nx hnx
  bstep ix hix
  bstep prev hprev
  bfrag bwp_byteAt rfl (by wlt) (by wlt) with nacc hnacc
  bstep here hhere
  bfrag bwp_byteAt rfl (by wlt) (by wlt) with a ha
  bstep ck haLt
  bstep a4 ha4
  bstep recp hrecp
  bstep cell hcell
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hf⟩
  have hf := hf rfl
  bstep there hthere
  bfrag bwp_byteAt rfl (by wlt) (by wlt) with a' ha'
  bstep ck heq
  bstep again hagain
  bstep c10 hc10
  bstep lens hlens
  bstep lim hlim
  bstep ck hlen
  bstep z hz
  bstep cmp hcmp
  bstep longer hlonger
  bstep plus hplus
  bstep most hmost
  bstep short hshort
  bstep add7 hadd7
  bstep words hwords
  bstep sum hsum
  bstep overhead hover
  bstep long hlong
  bstep last hlast
  refine (bwp_cellsM_val rfl 2 (by wlt)).step ?_
  intro l _ _ _ ⟨_, bl, len, vl⟩
  bstep size hsize
  bstep sz hsz
  bstep ptr hptr
  refine (bwp_sameL_eq rfl (below_mono bl (by omega)) ?_ (by simp [len])).step ?_
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> wlt
  intro _ _ _ _ ⟨_, equal⟩
  bstep next hnext
  bstep more hmore
  bstep rid hrid
  bstep seg hseg
  dsimp only [W.toConsPtr] at hmsg hkeys hhead hcell hlens
  have vm : V msg.1.id = inputMsg mem p := by rw [hmsg.1, hm, hp]; rfl
  have vn : V n.id = keyCount mem (inputMsg mem p) := by rw [hn, hhigh, hhead.2, vm, hff]; rfl
  have vx : V ix.id = indicesAtSpec (keyCount mem (inputMsg mem p)) := by rw [hix, hnx, vn]; rfl
  have va : V a.id = placeKey mem p i := by rw [ha, vm, hhere, vx, hi]; rfl
  have vc : V cell.1.id = cellsAtKey mem p (placeKey mem p i) := by
    rw [hcell.1, hrecp, hkeys.1, hr, hp, ha4, va]; rfl
  have vf : V cell.2.id = firstAtKey mem p (placeKey mem p i) := by
    rw [hcell.2, hrecp, hkeys.1, hr, hp, ha4, va]; rfl
  have vid : V nacc.id = places mem p := by rw [hnacc, vm, hprev, vx]; rfl
  have vl0 : V lens.1.id = (cellLengths mem (cellsAtKey mem p (placeKey mem p i))).1 := by
    rw [hlens.1, hc10, vc]; rfl
  have vl1 : V lens.2.id = (cellLengths mem (cellsAtKey mem p (placeKey mem p i))).2 := by
    rw [hlens.2, hc10, vc]; rfl
  have out : V last.id = (placeSegment mem p i (V 2)).stop := by
    simp only [hlast, hagain, maskOf_getLsbD_zero, decide_eq_true_eq, vf, hi, hshort, hlong,
      hover, hsum, hwords, hadd7, vl0]
    unfold placeSegment
    try dsimp only
    split <;> rfl
  have done : PlaceOk mem p i (V 2) (V 3) := by
    refine ⟨by rw [← va, ← vn]; exact haLt, by rw [← vf, ← hi]; exact hf, ?_, ?_, ?_⟩
    · rw [ha', vm, hthere, vx, vf, va] at heq
      exact heq
    · rw [vl0, hlim] at hlen
      exact hlen
    · apply segmentAt_of_heapWords
      rw [vl] at equal
      rw [equal]
      simp only [vs, List.map_cons, List.map_nil, out, hsz, hptr, hsize, hmost, hplus,
        hlonger, hcmp, vl0, vl1, hagain, vf, vc, hi, hz, maskOf_getLsbD_zero, decide_eq_true_eq]
      unfold placeSegment
      try dsimp only
      split <;> rfl
  refine (bwp_inputNext (stop := fun v => v = V last.id) ih (by wlt) (by wlt) (by wlt)
    (by wlt) ?_ hrid rfl ?_).weaken ?_
  · intro w hw
    simp at hw
    rcases hw with rfl | rfl <;> wlt
  · intro _ _ _ _
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, by wlt, fun _ => rfl⟩
  · intro ret _ _ _ h
    unfold PositionOk
    rw [← hs, ← hg]
    simp only [hmore, maskOf_getLsbD_zero, decide_eq_true_eq, vid, hnext, hi, hp, vs,
      List.map_cons, List.map_nil, out, hseg] at h
    split at h
    · exact .more done ‹_› h
    · rw [h]
      exact .last done ‹_›

#assert_std_axioms position_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
