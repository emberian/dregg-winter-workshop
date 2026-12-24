-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineSound

/-! # The emitted book is the verifier

`machineBook_is`: in `machineBook r desc` the regions under the numbers `0` to `7` are the verifier's, when the opening's
are numbered after them (`numbered`, which the emitter decides): the hypothesis `IsMachine` of `machine_sound`. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.SemVmRegionsEmit

set_option autoImplicit false

/-- What the emitter decides of the opening's regions: their numbers are after the verifier's own. -/
def numbered (srcs : List SemSrc) : Bool := srcs.all fun s => decide (8 ≤ s.regionId) && decide (s.regionId < 18446744073709551616)

section Ids

attribute [local irreducible] SP.regionC

theorem id0 : entrySrc.regionId = 0 := TransparentRun.regionC_regionId 0 "verifier" 1 0 _
theorem id1 : digestSrc.regionId = 1 := TransparentRun.regionC_regionId 1 _ _ _ _
theorem id2 : replaySrc.regionId = 2 := TransparentRun.regionC_regionId 2 _ _ _ _
theorem id3 : finishSrc.regionId = 3 := TransparentRun.regionC_regionId 3 _ _ _ _
theorem id4 : segsSrc.regionId = 4 := TransparentRun.regionC_regionId 4 _ _ _ _
theorem id5 : loadsSrc.regionId = 5 := TransparentRun.regionC_regionId 5 _ _ _ _
theorem id6 : gatesSrc.regionId = 6 := TransparentRun.regionC_regionId 6 _ _ _ _
theorem id7 : wordsSrc.regionId = 7 := TransparentRun.regionC_regionId 7 _ _ _ _

end Ids

/-- In a list whose elements have the numbers `0, 1, ..` in order, the one with number `k` is the `k`-th. -/
theorem has_of (own rest : List SemSrc) (b : SemBook) (h : b.srcs = own ++ rest) (hr : numbered rest = true)
    (hown : own.length = 8) (hid : ∀ (i : Nat) (s : SemSrc), own[i]? = some s → s.regionId = i) (k : Nat) (src : SemSrc) (hk : own[k]? = some src) :
    Has b k src := by
  intro s hs he
  have hk8 : k < 8 := hown ▸ (List.getElem?_eq_some_iff.mp hk).1
  have hh := congrArg BitVec.toNat he
  rw [ofNat_small k (by omega)] at hh
  rw [h] at hs
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hs
    have hi8 : i < 8 := hown ▸ (List.getElem?_eq_some_iff.mp hi).1
    rw [hid i s hi, ofNat_small i (by omega)] at hh
    subst hh
    rw [hi] at hk
    exact Option.some.inj hk
  · have := List.all_eq_true.mp hr s hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [ofNat_small _ (by omega)] at hh
    omega

/-- A book of the verifier's regions and others numbered after them is a machine. -/
theorem isMachine (b : SemBook) (rest : List SemSrc) (h : b.srcs = machineSrcs ++ rest) (hr : numbered rest = true) : IsMachine b := by
  have key := has_of machineSrcs rest b h hr rfl (by
    unfold machineSrcs
    generalize e0 : entrySrc = s0; generalize e1 : digestSrc = s1; generalize e2 : replaySrc = s2
    generalize e3 : finishSrc = s3; generalize e4 : segsSrc = s4; generalize e5 : loadsSrc = s5
    generalize e6 : gatesSrc = s6; generalize e7 : wordsSrc = s7
    have h0 := id0; have h1 := id1; have h2 := id2; have h3 := id3; have h4 := id4; have h5 := id5; have h6 := id6; have h7 := id7
    rw [e0] at h0; rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4; rw [e5] at h5; rw [e6] at h6; rw [e7] at h7
    intro i s hs
    match i, hs with
    | 0, hs => cases hs; exact h0
    | 1, hs => cases hs; exact h1
    | 2, hs => cases hs; exact h2
    | 3, hs => cases hs; exact h3
    | 4, hs => cases hs; exact h4
    | 5, hs => cases hs; exact h5
    | 6, hs => cases hs; exact h6
    | 7, hs => cases hs; exact h7
    | i + 8, hs => cases hs)
  exact ⟨key 0 _ rfl, key 1 _ rfl, key 2 _ rfl, key 3 _ rfl, key 4 _ rfl, key 5 _ rfl, key 6 _ rfl, key 7 _ rfl⟩

theorem machineBook_is (r : Dsig.ConcreteSecurity.BinPcsPlan.Row) (desc : List Nat)
    (h : numbered (TransparentOpening.openingBook r desc openingId).srcs = true) : IsMachine (machineBook r desc) :=
  isMachine _ _ rfl h

#assert_std_axioms machineBook_is

end PanZk.Zkvm.TransparentMachine
