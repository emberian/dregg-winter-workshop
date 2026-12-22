-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.HiddenStatement
import PanZk.Zkvm.SemVmHiddenTiled

/-! Discharge Wiring.ok for the canonical state-entry layout. -/
namespace PanZk.Zkvm.HiddenStatement

open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemVmRefine SemVmLinks SemVmState
open HiddenBookSound HiddenPlacement HiddenLayoutWf HiddenPointer HiddenPack HiddenTiled
open SolanaSquared.Book
open Dsig.Verifier.WiringSpec (Wiring)
set_option autoImplicit false

theorem host_inside (n : Nat) (h : HiddenAligned.AHost) (fit : h.stride + h.m ≤ n) (w : Nat) :
    hostWord n h w 0 < 2^(n-6) := by
  have i := Nat.mod_lt w (Nat.two_pow_pos h.wv)
  have j := Nat.mod_lt h.sel (Nat.two_pow_pos (n-(h.stride+h.m)))
  have e : n-6 = h.wv + (h.m + (n-(h.stride+h.m))) := by
    unfold HiddenAligned.AHost.stride at *; omega
  rw [hostWord,e,Nat.pow_add, Nat.pow_add, Nat.zero_add]
  have lt := Nat.mul_lt_mul_of_pos_left j (Nat.two_pow_pos h.m)
  have le := Nat.mul_le_mul_left (2^h.wv) lt
  rw [Nat.mul_succ] at le
  omega

theorem width_fits (l : HiddenTiled.Layout) (key : HiddenTiled.Key) (k : Nat) (h : (key,k) ∈ l) :
    6 + k ≤ nv (widths l []) := by
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem (List.mem_append_left _ (List.mem_map.mpr ⟨(key,k),h,rfl⟩) : k ∈ widths l [])
  have hw := le_entryVarsOf _ i hi
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,e] at hw
  exact Nat.add_le_add_left (Nat.le_trans hw (Nat.le_max_right _ _)) _

theorem entry_fits (sh : Shape) (logK : Nat) :
    let G := tiledGeom solanaSquaredStepBook sh logK
    ∀ w, entryAt G sh w < 2^(G.nv - 6) := by
  intro G w
  apply host_inside
  let P := plan solanaSquaredStepBook sh
  let s := stride (roundsOf solanaSquaredStepBook)
  have hm : (HiddenTiled.Key.entry,lg P.entryWords) ∈ ordered P logK s sh.spongePresent := by
    rw [ordered,List.mem_mergeSort]
    unfold reserve requests
    split
    · exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self))
  exact width_fits _ _ _ hm

theorem at_width (n wv lv sel i : Nat) (h : 6 + (wv + lv) ≤ n) :
    hostWord n ⟨lv,wv,sel,[]⟩ i 0 < 2^(n-6) :=
  host_inside n _ (by rw [← Nat.add_assoc] at h; exact h) i

theorem region_fits (sh : Shape) (logK lv : Nat) (root : Root sh lv) :
    let G := tiledGeom solanaSquaredStepBook sh logK
    ∀ w, regionAt G lv w < 2^(G.nv - 6) := by
  intro G w
  let P := plan solanaSquaredStepBook sh
  let s := stride (roundsOf solanaSquaredStepBook)
  have ht : (entrySrc,lv) ∈ P.tabs := by
    obtain ⟨l,hl⟩ := root.active
    change (entrySrc,lv) ∈ (solanaSquaredStepBook.srcs.zip sh.lvs).filterMap (fun p => p.2.map (p.1, ·))
    rw [hl]
    exact List.mem_cons_self
  have hm : (HiddenTiled.Key.region entrySrc.regionId, wordVars (compile entrySrc) + lv) ∈
      ordered P logK s sh.spongePresent :=
    List.mem_mergeSort.mpr (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,ht,rfl⟩)))
  exact at_width G.nv (wordVars (compile entrySrc)) lv (G.sel entrySrc) w (width_fits _ _ _ hm)

open Dsig.Verifier.WiringSpec in
theorem compact_ok (n : Nat) (copies fixes : List (Nat × Nat)) (hn : 6 ≤ n)
    (hc : copies.length = 16) (hf : fixes.length = 33)
    (c : ∀ e ∈ copies, e.1 < 2^(n-6) ∧ e.2 < 2^(n-6))
    (f : ∀ e ∈ fixes, e.1 < 2^(n-6) ∧ e.2 < 2^64) :
    (Wiring.mk n [] [] copies fixes [] [] [] [] [] []).ok := by
  refine ⟨hn,by simp,by simp,c,f,by simp,by simp,by simp,by simp,by simp,by simp,Or.inr ?_⟩
  have u : copies.isEmpty = false := by simp; intro e; simp [e] at hc
  have v : fixes.isEmpty = false := by simp; intro e; simp [e] at hf
  simp only [Wiring.plan,Wiring.legacyFlat,Wiring.items,u,v,hc,hf, List.isEmpty_nil,
    Bool.false_and,Bool.false_eq_true,ite_false,opt,ite_true,pick,List.length_nil,List.range_zero,
    List.filterMap_nil, List.nil_append,List.singleton_append,List.mergeSort_pair]
  kernel_decide

theorem statement_ok (sh : Shape) (logK lv : Nat) (a : Params) (p : Batch) (root : Root sh lv) :
    (statement (tiledGeom solanaSquaredStepBook sh logK) sh lv a p).ok := by
  refine compact_ok _ _ _ (Nat.le_add_right _ _) ?_ ?_ ?_ ?_
  · rw [List.length_map,List.length_zip,← root_length sh.obl,Nat.min_self]
    simp [stateEntryRecord,entryRecord,entryPreRoots,stateEntryArgs,stepAbi]
  · rw [List.length_map]
    change (pins sh a p).length = 33
    simp [pins,headPins,rootPins,stateEntryArgs,stateEntryOuts,Batch.out,stepAbi,Dg.words,
      show List.range 4 = [0,1,2,3] from rfl]
  · intro e he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    exact ⟨entry_fits sh logK _, region_fits sh logK lv root _⟩
  · intro e he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    exact ⟨entry_fits sh logK _, x.2.isLt⟩

#assert_std_axioms host_inside width_fits entry_fits at_width region_fits compact_ok statement_ok
end PanZk.Zkvm.HiddenStatement
