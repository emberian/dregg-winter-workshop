-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.HiddenWordRows
import PanZk.Zkvm.SemVmHiddenSolanaSquared
import PanZk.Zkvm.SemVmHiddenTiled

/-! The step book's build_ragged_regions_co. One entry, the active
tables in book order, then the TurboSHAKE system. No companion tables
(step_lookup). All three checks name the very same run. -/

namespace PanZk.Zkvm.HiddenSpongeProg
open SemVmLinks SemVmRegionsEmit SemVmRegionsEmit.SemReg SemVmRefine SemVmState
open HiddenPlacement HiddenLayoutWf HiddenBookSound HiddenHonestTable HiddenRows
open HiddenRowAlgebra HiddenWordBits HiddenWordRows HiddenSponge SolanaSquared.Book
open Dsig.Crypto.HiddenRun Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
set_option autoImplicit false

def entryRegion (G : Geom) (sh : Shape) : Region :=
  ⟨entryHost G (shapeTrace G solanaSquaredStepBook sh (fun _ => 0)), (stateEntryCircuit stepAbi sh.obl).andRows⟩

def laneRegion (G : Geom) (t : HiddenTiled.Active) : Region :=
  ⟨⟨t.2, wordVars (compile t.1), G.sel t.1, []⟩, (compile t.1).circuit.andRows⟩

def spongeRegion (G : Geom) (sh : Shape) : Region :=
  ⟨recHost G sh.spongeLg G.hash.sel, turboShake12Sponge64Circuit.andRows⟩

def batch (G : Geom) (sh : Shape) : List Region :=
  entryRegion G sh :: (((HiddenTiled.plan solanaSquaredStepBook sh).tabs.map (laneRegion G)) ++ [spongeRegion G sh])

variable {R : Type} [LawfulField R] [DecidableEq R]

/-- There is no independent sponge transcript. This is the batch program
with the sponge as its final region. -/
def spongeProg (node : Nat → R) (G : Geom) (sh : Shape) : VProg R (List R) :=
  wordRowsProg node G.nv (batch G sh)

theorem spongeProg_bound (S : List R) (hS : S.Nodup) (h2 : Char2 R)
    (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 4)
    (G : Geom) (sh : Shape) (W : Nat → Nat) (Q : List R → R → Bool)
    (hq : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e)
    (bad : ¬ SpongeSat G sh W) (msg : Nat → List R → R) :
    Bound Q msg S (spongeProg node G sh) 0 [] [] (wordCoins (batch G sh)) (wordBound (batch G sh)) := by
  apply Classical.byContradiction
  intro hn
  apply bad
  intro j hj
  refine ⟨fun a ha => ?_, fun _ hm => nomatch hm⟩
  exact Classical.byContradiction fun ne => hn (wordRowsProg_bound S hS h2 node h0 h1 hnd G.nv _ W Q hq
    (spongeRegion G sh) (by simp [batch]) j hj a ha ne msg)

theorem lane_mem (G : Geom) (sh : Shape) (W : Nat → Nat) (t : Tab)
    (ht : t ∈ (readTrace G solanaSquaredStepBook sh W).tabs) :
    laneRegion G (HiddenTiled.view t) ∈ batch G sh := by
  unfold batch
  rw [← HiddenTiled.plan_read G _ sh W]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr
    ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,rfl⟩))

theorem lane_word (G : Geom) (sh : Shape) (W : Nat → Nat) (t : Tab)
    (ht : t ∈ (readTrace G solanaSquaredStepBook sh W).tabs) (u : Nat) (hu : u < t.2.length) :
    t.2[u] = words G.nv (laneRegion G (HiddenTiled.view t)).h W u := by
  obtain ⟨src,_,lv,rfl⟩ := mem_readTabs ht
  simp only [readTab,List.getElem_map,List.getElem_range,laneRegion,HiddenTiled.view,List.length_map,
    List.length_range,lg_pow]
  rfl

/-- Every non-wiring row obligation, at the common chain and bound. -/
theorem batch_rows (S : List R) (hS : S.Nodup) (h2 : Char2 R)
    (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 4)
    (G : Geom) (sh : Shape) (W : Nat → Nat) (Q : List R → R → Bool)
    (hq : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e)
    (cs : List (Co R (List R))) (run : IsRun cs (spongeProg node G sh) (wordCoins (batch G sh)))
    {X : Nat} (cap : wordBound (batch G sh) ≤ X) :
    let T := readTrace G solanaSquaredStepBook sh W
    (∀ l ∈ tableLanes T.tabs, WordRuns S Q cs X (compile l.1).circuit l.2) ∧
    (∀ j, j < 2^sh.spongeLg → WordRuns S Q cs X turboShake12Sponge64Circuit (slot G sh W j)) ∧
    WordRuns S Q cs X (stateEntryCircuit stepAbi sh.obl) T.entry := by
  intro T
  have h := rows_checked S hS h2 node h0 h1 hnd G.nv (batch G sh) W Q hq cs run cap
  refine ⟨fun l hl => ?_, fun j hj => ?_, h _ (entryRegion G sh).h List.mem_cons_self 0 (Nat.two_pow_pos _)⟩
  · obtain ⟨t,ht,u,hu,rfl⟩ := mem_tableLanes.mp hl
    change WordRuns S Q cs X (compile t.1).circuit t.2[u]
    rw [lane_word G sh W t ht u hu]
    exact h _ _ (lane_mem G sh W t ht) u (Nat.lt_of_lt_of_le hu (le_two_pow_lg _))
  · intro a ha
    refine of_run run fun bad msg => Bound.mono
      (spongeProg_bound S hS h2 node h0 h1 hnd G sh W Q hq (fun sat => bad ((sat j hj).1 a ha)) msg) cap

/-- The transpose length is determined by the input word count, independently
of the number of rows used for the outer rounds. -/
theorem inner_lengths (G : Geom) (sh : Shape) (abi : sh.stateAbi = some stepAbi)
    (hg : G.hash = zkHash 12 sh.spongeLg G.hash.sel) :
    (batch G sh).map (fun q => q.h.stride) =
      (6 + lg (stateEntryCircuit stepAbi sh.obl).numWords) ::
      (((HiddenTiled.plan solanaSquaredStepBook sh).tabs.map fun t =>
        6 + lg (compile t.1).circuit.numWords) ++ [6 + lg turboShake12Sponge64Circuit.numWords]) := by
  have h : G.hash.stride = lg turboShake12Sponge64Circuit.numWords := by rw [hg]; rfl
  have e : (shapeTrace G solanaSquaredStepBook sh (fun _ => 0)).entryWords =
      (stateEntryCircuit stepAbi sh.obl).numWords := by
    rw [Trace.entryWords,show (shapeTrace G solanaSquaredStepBook sh (fun _ => 0)).stateAbi = some stepAbi from abi]
    rfl
  simp only [batch,List.map_cons,List.map_append,List.map_map,List.map_nil,Function.comp_def,entryRegion,
    entryHost,laneRegion,HiddenAligned.AHost.stride,wordVars,spongeRegion,recHost,h,e]

/-- Direct circuit statement for a bad step-book lane. No enable premise
is needed because Rust checks all rows. The source scan rules out mulRows. -/
theorem lane_sat_bound (S : List R) (hS : S.Nodup) (h2 : Char2 R)
    (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 4)
    (G : Geom) (sh : Shape) (W : Nat → Nat) (Q : List R → R → Bool)
    (hq : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e)
    (l : SemSrc × (Nat → BitVec 64)) (hl : l ∈ tableLanes (readTrace G solanaSquaredStepBook sh W).tabs)
    (bad : ¬ (compile l.1).circuit.Sat l.2) (msg : Nat → List R → R) :
    Bound Q msg S (wordRowsProg node G.nv (batch G sh)) 0 [] []
      (wordCoins (batch G sh)) (wordBound (batch G sh)) := by
  have hm := (justWords_sound l.1 (step_lane_words G sh W l hl)).1
  obtain ⟨t,ht,u,hu,rfl⟩ := mem_tableLanes.mp hl
  apply Classical.byContradiction
  intro hn
  apply bad
  refine ⟨fun a ha => ?_, by rw [hm]; simp⟩
  change a.Sat t.2[u]
  rw [lane_word G sh W t ht u hu]
  exact Classical.byContradiction fun ne => hn (wordRowsProg_bound S hS h2 node h0 h1 hnd G.nv _ W Q hq
    _ (lane_mem G sh W t ht) u (Nat.lt_of_lt_of_le hu (le_two_pow_lg _)) a ha ne msg)

#assert_std_axioms inner_lengths lane_sat_bound spongeProg_bound lane_mem lane_word batch_rows
end PanZk.Zkvm.HiddenSpongeProg
