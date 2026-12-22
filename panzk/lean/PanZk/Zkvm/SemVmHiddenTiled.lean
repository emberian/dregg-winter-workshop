-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenSegmentPlan
import PanZk.Zkvm.SemVmHiddenBooks

/-! The geometry selected by the logical pack holds the honest trace.
The layout is computed from the active regions and their lane counts,
the entry variant, arena log size, sponge kind and instance count.
Extra word logarithms reserve trailing segments such as intmul and its mask.
The separation proof needs no limit on total size or assumption on offsets. -/

namespace PanZk.Zkvm.HiddenTiled

open SemVmLinks SemVmRegionsEmit SemVmRegionsEmit.SemReg SemVmRefine
open HiddenLayoutWf HiddenPlacement HiddenBookSound HiddenHonestTable HiddenPack
open HiddenAligned (AHost)
open HiddenPointer (PLay PHost)

set_option autoImplicit false

def geometry (n : Nat) (s : Key → Nat) (logK rounds lh : Nat) : Geom :=
  ⟨n, fun t => s (.region t.regionId), ⟨max 1 logK, s .arena, s .entry, s .entryPtr⟩,
    zkHash rounds lh (s .sponge), fun w t => s (.execPtr w t.regionId),
    fun t => s (.arenaPtr t.regionId), fun t => s (.hashPtr t.regionId),
    fun t j => s (.companion t.regionId j)⟩

def stride (rounds : Nat) := lg (25 * (rounds + 1))

def packPlan (P : Plan) (logK rounds : Nat) (hasSponge : Bool) (extra : List Nat) : Geom :=
  let l := ordered P logK (stride rounds) hasSponge
  geometry (nv (widths l extra)) (selector l extra) logK rounds P.spongeLg

def roundsOf (b : SemBook) : Nat :=
  match b.hashKind with
  | .turboShake12 => 12
  | .keccak256 => 24

/-- The shape supplies the active list, entry variant and sponge height.
The arena size and any multiplier segments are additional Rust shape fields. -/
def tiledGeom (b : SemBook) (sh : Shape) (logK : Nat) (extra : List Nat := []) : Geom :=
  packPlan (plan b sh) logK (roundsOf b) sh.spongePresent extra

def spanOf (a : Seg) := (a.base, a.len)

theorem span_lane (n : Nat) (h : AHost) (f : Nat → Nat → Nat) :
    spanOf (laneSeg n h f) = interval n h.sel (h.wv + h.m) := by
  simp only [spanOf, laneSeg, interval, HiddenAligned.AHost.stride, Nat.add_assoc]

def ptrSpan (n : Nat) (h : PHost) := interval n h.psel (h.pv + h.m)

theorem span_ptr (L : PLay) (ptr : Nat → Nat → Nat → Nat) :
    (ptrSegs L ptr).map spanOf = L.hosts.map (ptrSpan L.nv) := by
  apply List.ext_getElem (by simp [ptrSegs])
  intro i hi hj
  have h : i < L.hosts.length := by simpa using hj
  simp only [ptrSegs, List.getElem_map, List.getElem_range, span_lane]
  simp [PLay.host, List.getD_eq_getElem?_getD, h, PHost.ap, ptrSpan]

theorem span_hosts (n : Nat) (s : Key → Nat) (key : Nat → Key) (ports : CompiledSemRegion → List Port)
    (g : SemGeo) (ts : List Tab) :
    (ts.filterMap fun t => tabHost g (fun a => s (key a.regionId)) t (ports (compile t.1))).map (ptrSpan n) =
      (ptrs (ts.map view) key ports).map (footprint n s) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [ptrs, List.filter_map, List.map_map, Function.comp_def, view] at ih ⊢
    rw [List.filterMap_cons, List.filter_cons]
    cases e : ports (compile t.1) <;> simp [tabHost, mkHost, ptrSpan, footprint, e] at * <;> exact ih

theorem append_eq {a b c d : List (Nat × Nat)} (h : a = b) (k : c = d) : a ++ c = b ++ d := by rw [h,k]

theorem span_aptrs (n : Nat) (s : Key → Nat) (k r lh : Nat) (T : Trace) :
    let G := geometry n s k r lh
    (arenaLay G.sem G.arena G.arenaP T).hosts.map (ptrSpan n) = (aptrs (planOf T)).map (footprint n s) := by
  intro G
  unfold aptrs
  rw [List.map_append]
  unfold arenaLay
  simp only [List.map_append]
  refine append_eq ?_ (span_hosts n s .arenaPtr (·.arenaPorts) G.sem T.tabs)
  change (mkHost 0 (lg T.entryWords) (s .entry) (s .entryPtr) T.entryPorts).toList.map _ =
    (if T.entryPorts.isEmpty then [] else [(Key.entryPtr, lg T.entryPorts.length)]).map _
  cases T.entryPorts <;> rfl

theorem same_empty {L : PLay} {link : Link} {spec : List HSpec} {l : Layout}
    (hosts : L.hosts = spec.filterMap HSpec.pho ∧ link.hosts = spec.filterMap HSpec.lho)
    {n : Nat} {s : Key → Nat} (e : L.hosts.map (ptrSpan n) = l.map (footprint n s)) :
    link.hosts.isEmpty = l.isEmpty := by
  have eq := congrArg List.isEmpty e
  rw [hosts.1, pho_map, List.isEmpty_map, List.isEmpty_map, List.isEmpty_map] at eq
  rw [hosts.2, lho_map, List.isEmpty_map, eq]

theorem active_widths (T : Trace) :
    ((execWidths T).filter fun w => !(execParts T.tabs w).isEmpty) = activeWidths (planOf T).tabs := by
  simp only [execWidths, execParts, activeWidths, planOf, List.flatMap_map, List.filter_map,
    Function.comp_def, view, List.isEmpty_map]
  rfl

/-- Project away the stored functions. Every address range of the actual
writer is exactly the interval addressed by its key. -/
theorem spans (n : Nat) (s : Key → Nat) (k r lh : Nat) (T : Trace) (ws : List Nat) :
    (segments (geometry n s k r lh) ws T).map spanOf =
      (requests (planOf T) k (stride r)).map (footprint n s) := by
  let G := geometry n s k r lh
  have ea := span_aptrs n s k r lh T
  have eh : (hashLay G.sem G.hash G.hashP T).hosts.map (ptrSpan n) =
      (hptrs (planOf T)).map (footprint n s) := span_hosts n s .hashPtr (·.lookupHashPorts) G.sem T.tabs
  have ha := same_empty (arenaSpecs_hosts G T) ea
  have hh := same_empty (hashSpecs_hosts G T) eh
  unfold segments requests
  simp only [List.map_append]
  refine append_eq ?_ (append_eq ?_ (append_eq ?_
    (append_eq ?_ ?_)))
  · simp only [regs, planOf, List.map_map, Function.comp_def, span_lane]
    rfl
  · rw [ha]
    split
    · rfl
    · have hk : max 1 k - 1 = k - 1 := by omega
      simp only [List.map_cons, span_lane, span_ptr]
      rw [show (arenaLay G.sem G.arena G.arenaP T).nv = n from rfl, ea]
      simp only [geometry, entryHost, planOf, footprint, hk, Nat.add_zero]
  · rw [hh]
    split
    · rfl
    · simp only [List.map_cons, recSeg, span_lane, span_ptr]
      rw [show (hashLay G.sem G.hash G.hashP T).nv = n from rfl, eh]
      rfl
  · simp only [List.map_flatMap, List.map_map, Function.comp_def, companions, planOf, List.flatMap_map, recSeg, span_lane]
    rfl
  · rw [List.map_flatMap, eptrs, ← active_widths, List.map_flatMap]
    congr 1
    funext w
    rw [span_ptr]
    exact span_hosts n s (.execPtr w) (execPortsAt w) G.sem T.tabs

theorem packPlan_apart (P : Plan) (ids : (P.tabs.map fun t => t.1.regionId).Nodup)
    (T : Trace) (ht : planOf T = P) (ws : List Nat) (k r : Nat) (hasSponge : Bool) (extra : List Nat) :
    (segments (packPlan P k r hasSponge extra) ws T).Pairwise Apart := by
  let l := ordered P k (stride r) hasSponge
  have perm : l.Perm (reserve P k (stride r) hasSponge ++ requests P k (stride r)) := List.mergeSort_perm _ _
  have symm : ∀ {a b : Key × Nat}, a.1 ≠ b.1 → b.1 ≠ a.1 := fun h => Ne.symm h
  have hu : Distinct l := (perm.pairwise_iff symm).mpr (requested_unique P k _ hasSponge ids)
  have all := pack_apart l extra hu
  have back := ((perm.map (footprint (nv (widths l extra)) (selector l extra))).pairwise_iff
    (R := Separate) (fun h => Or.symm h)).mp all
  rw [List.map_append, List.pairwise_append] at back
  have h : ((segments (packPlan P k r hasSponge extra) ws T).map spanOf).Pairwise Separate := by
    unfold packPlan
    rw [spans, ht]
    exact back.2.1
  rw [List.pairwise_map] at h
  exact h

/-- A well-formed book never assigns the same region ID twice. No
separation, alignment, selector or capacity premises are needed. -/
theorem tiled_apart (b : SemBook) (hb : BookOk b) (sh : Shape) (k : Nat) (extra ws : List Nat)
    (T : Trace) (ht : planOf T = plan b sh) :
    (segments (tiledGeom b sh k extra) ws T).Pairwise Apart :=
  packPlan_apart _ (plan_ids b sh hb) T ht ws k (roundsOf b) sh.spongePresent extra

theorem read_apart (b : SemBook) (hb : BookOk b) (sh : Shape) (k : Nat) (extra ws : List Nat) (W : Nat → Nat) :
    let G := tiledGeom b sh k extra
    (segments G ws (readTrace G b sh W)).Pairwise Apart :=
  tiled_apart b hb sh k extra ws _ (plan_read _ b sh W)

theorem honest_tiled (b : SemBook) (hb : BookOk b) (sh : Shape) (k : Nat) (extra ws : List Nat)
    (T : Trace) (ht : planOf T = plan b sh)
    (hs : ShapeOk (tiledGeom b sh k extra) T) (h : HonestShape (tiledGeom b sh k extra) ws T) :
    let G := tiledGeom b sh k extra
    Placed G (tableOf (segments G ws T)) T ∧ ∀ x, tableOf (segments G ws T) x < 2 ^ 64 :=
  honest_placed _ ws T hs h (tiled_apart b hb sh k extra ws T ht)

open SolanaSquared.Book in
/-- In particular, no premises for the step book, regardless of the
committed words, root, active regions or sponge height. -/
theorem step_apart (sh : Shape) (k : Nat) (W : Nat → Nat) :
    let G := tiledGeom solanaSquaredStepBook sh k
    G.hash = zkHash 12 sh.spongeLg G.hash.sel ∧
    (segments G (zkWords 12) (readTrace G solanaSquaredStepBook sh W)).Pairwise Apart :=
  ⟨rfl, read_apart _ HiddenBooks.solanaSquaredStep_ok sh k [] _ W⟩

#assert_std_axioms append_eq span_lane span_ptr span_hosts span_aptrs same_empty active_widths spans packPlan_apart
  tiled_apart read_apart honest_tiled step_apart

end PanZk.Zkvm.HiddenTiled
