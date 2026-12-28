-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairBook

/-! Parent-region controls for the paid pair. The six child replies and
six hash replies are supplied. Check the entire region-45 query trace,
including the exact arguments, reads, hash preimages and allocations.
The three distinctness rows are replayed separately, with a duplicate
key as a negative control. The other child executions are not checked. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook.EffectsCheck

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

private def d (i : Nat) := [w64 i,0#64,0#64,0#64]

-- Three keys, program 2, tagged instruction positions 141 and 147,
-- tagged EOF 154. The invocation replies each report two changes.
private def heap : Heap := fun p =>
  match p.toNat with
  | 0 => (0x3130444c50515353#64,0x103010001#64)
  | 2 => (0#64,0x200000000#64)
  | 4 => (0#64,0x2a00000000#64)
  | 7 => (42#64,0#64)
  | 8 => (0#64,0x0102020200000000#64)
  | 9 => (0x0100010302000100#64,0x0701#64)
  | 12 => (42#64,0#64)
  | 23 => (600#64,500#64)
  | 33 => (700#64,510#64)
  | 80 => (147#64,2#64)
  | 81 => (154#64,2#64)
  | 82 => (84#64,86#64)
  | 84 => (63#64,0#64)
  | 86 => (17#64,0#64)
  | 88 => (89#64,90#64)
  | 89 => (92#64,94#64)
  | 90 => (0#64,2#64)
  | 92 | 104 => (111#64,0#64)
  | 94 => (68#64,0#64)
  | 96 => (70#64,0#64)
  | 100 => (20#64,0#64)
  | 101 => (700#64,30#64)
  | 102 => (0#64,146#64)
  | 103 => (800#64,900#64)
  | 901 => (1#64,0#64)
  | 902 => (2#64,0#64)
  | _ => (0#64,0#64)

private def reads (m : Heap) (ps : List Nat) : List (Query × Reply) :=
  ps.map fun i => (.read (w64 i),[(m (w64 i)).1,(m (w64 i)).2])

private def hash (l r : List Word) (out : Nat) : Query × Reply :=
  (.hash (l ++ r) 4,d out)

private def trace (m : Heap) (changes : Word) : List (Query × Reply) :=
  reads m (List.range' 100 7 ++ [0,6,7,8,4,5,8,8,4,5,6]) ++
  [(.call 46#64 20#64 141#64 9999#64 [0#64,2#64],[80#64,6000#64,0#64])] ++ reads m [80] ++
  [(.call 46#64 30#64 147#64 6000#64 [0#64,2#64],[81#64,1000#64,0#64])] ++ reads m [81,23,33] ++
  [(.alloc [m 12#64,m 13#64],[12#64]),
   (.call 47#64 0#64 3#64 1000#64
     [600#64,700#64,800#64,12#64,0#64,0#64-2#64,0#64-2#64,0#64],[changes,500#64,0#64]),
   (.call 33#64 0#64 900#64 500#64 ([0#64,3#64] ++ d 0),[0#64,497#64,0#64]),
   (.call 30#64 0#64 154#64 497#64
     (List.replicate 26 0#64 ++ [65536#64,BitVec.allOnes 64]),[82#64,495#64,0#64])] ++
  reads m [82,84,85,86,87] ++
  [hash (d 63) (d 0) 64,hash (d 0) (d 64) 65,hash (d 0) (d 111) 66,hash (d 66) (d 10) 67,
   (.call 31#64 0#64 100#64 495#64 (d 65 ++ d 67 ++ [0#64,0#64,12#64,0#64]),[88#64,0#64,0#64])] ++
  reads m [88,89,90,92,93,94,95] ++
  [hash (d 68) [9#64,5000#64,700#64,0#64] 69,hash (d 501) (d 69) 70,
   (.alloc [m 96#64,m 97#64],[96#64])]

private def replay (m : Heap) (changes : Word) : Option Outcome := do
  let src ← book.srcs.find? (fun s => s.regionId == 45)
  return evalSrc src 100#64 1#64 10000#64 (d 501) ((trace m changes).map Prod.snd)

private def trap (p : Word) (cell : Word × Word) (changes : Word) : Bool :=
  let m := fun i => if i = p then cell else heap i
  (replay m changes).map Outcome.status == some 2#64

#guard replay heap 2#64 == some ⟨96#64,0#64,0#64,trace heap 2#64⟩
-- Loss, physical instead of net count, altered join reply, wrong paid
-- transaction and a dangling next pointer must each cause a trap.
#guard trap 90#64 (1#64,2#64) 2#64
#guard trap 90#64 (0#64,4#64) 2#64
#guard trap 90#64 (0#64,2#64) 1#64
#guard trap 92#64 (112#64,0#64) 2#64
#guard trap 100#64 (20#64,20#64) 2#64

private def sortLog (m : Heap) (j : Nat) : List (Query × Reply) :=
  reads m [900+j,2*j,2*j+1,2*j+2] ++
  if j < 2 then
    [(.call 33#64 (w64 (j+1)) 900#64 (w64 (499-j)) ([0#64,3#64] ++ d (j+1)),[0#64,497#64,0#64])]
  else []

private def sortRow (m : Heap) (j : Nat) : Option Outcome := do
  let src ← book.srcs.find? (fun s => s.regionId == 33)
  return evalSrc src (w64 j) 900#64 (w64 (500-j)) ([0#64,3#64] ++ d j)
    ((sortLog m j).map Prod.snd)

#guard [0,1,2].all fun j => sortRow heap j == some ⟨0#64,497#64,0#64,sortLog heap j⟩
#guard (sortRow (fun i => if i = 2#64 then (0#64,0x100000000#64) else heap i) 1).map
  Outcome.status == some 2#64

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook.EffectsCheck
