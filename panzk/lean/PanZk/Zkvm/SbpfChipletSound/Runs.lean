-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.MemCommon

/-!
# `PanZk.Zkvm.SbpfChipletSound.Runs`: following a chain of calls through a book

`RunsTo b mem sponge r a0 a1 cs ret`: the book has an execution of region `r` on those inputs that
does not trap and returns `ret`. `RunsTo.lane`: what a lane of a region has checked holds, and the
calls it makes are again executions of the book.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.ExecLookup (Derives)

set_option autoImplicit false

/-- An execution of region `r` on `(a0, a1)` and the carried words `cs` that ends without a trap and
returns `ret`. -/
def RunsTo (b : SemBook) (mem : Heap) (sponge : SpongeRel) (r a0 a1 : BitVec 64) (cs : List (BitVec 64))
    (ret : BitVec 64) : Prop :=
  ∃ fi fo : BitVec 64, BookSem b mem sponge ⟨r, a0, a1, fi, ret, fo, 0#64, cs⟩

theorem regionC_id (r : Nat) (name : String) (nc : Nat) (p : SemM (W .u64)) :
    (SemM.regionC r name 1 nc p).regionId = r ∧ (SemM.regionC r name 1 nc p).ncarry = nc := by
  rw [(semRegionC_no_slots r name 1 nc p).1]
  exact ⟨rfl, rfl⟩

/-- `src` is the book's region of its number. -/
def IsRegion (b : SemBook) (src : SemSrc) : Prop :=
  ∀ s ∈ b.srcs, BitVec.ofNat 64 s.regionId = BitVec.ofNat 64 src.regionId → s = src

/-- **One lane.** `hp` is the region's verification condition, in which a call is an execution of
the book. -/
theorem RunsTo.lane {b : SemBook} {mem : Heap} {sponge : SpongeRel} {r : Nat} {name : String} {nc : Nat}
    {p : SemM (W .u64)} {a0 a1 : BitVec 64} {cs : List (BitVec 64)} {ret : BitVec 64} {Q : BitVec 64 → Prop}
    (hb : IsRegion b (SemM.regionC r name 1 nc p))
    (h : RunsTo b mem sponge (BitVec.ofNat 64 r) a0 a1 cs ret)
    (hp : cs.length = nc → ∀ (V : Nat → BitVec 64) (es : ESt), V 0 = a0 → V 1 = a1 →
      (∀ i < nc, V (2 + i) = cs.getD i 0#64) →
      SemBWP mem sponge (BookSem b mem sponge) V ⟨2 + nc⟩ true (3 + nc) es p (fun w _ _ => Q (V w.id))) : Q ret := by
  obtain ⟨fi, fo, h⟩ := h
  cases h with
  | mk _ calls hr hc =>
    obtain ⟨src, hs, hid, hlen, rs, e1, _, e3, e4, e5⟩ := hr
    have hsrc := hb src hs (by rw [(regionC_id r name nc p).1]; exact hid)
    subst hsrc
    replace hlen : cs.length = nc := hlen.trans (regionC_id r name nc p).2
    have key := (SemM.evalSrcC_wp r name 1 nc p a0 a1 fi cs hlen rs
      (fun ret log => (∀ q ∈ log, EnvLogOk mem sponge (BookSem b mem sponge) q) → Q ret)
      (fun V es h0 h1 hcs _ => ⟨fun hl hg hgv hAg hSt hL =>
        (hp hlen V es h0 h1 hcs).hold hl hg hgv hAg hSt hL⟩) e3).2
    replace e1 : _ = ret := e1
    rw [← e1]
    refine key fun q hq => ⟨e5 q hq, fun c hcr => hc c ?_⟩
    rw [← e4]
    exact List.mem_filterMap.2 ⟨q, hq, hcr⟩

/-- A call a lane makes. -/
theorem RunsTo.of_call {b : SemBook} {mem : Heap} {sponge : SpongeRel} {r a0 a1 fi ret fo : BitVec 64}
    {cs : List (BitVec 64)} (h : BookSem b mem sponge ⟨r, a0, a1, fi, ret, fo, 0#64, cs⟩) :
    RunsTo b mem sponge r a0 a1 cs ret := ⟨fi, fo, h⟩

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.RunsTo.lane
