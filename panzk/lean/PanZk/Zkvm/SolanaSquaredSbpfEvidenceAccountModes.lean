-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountCount
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountLeaves

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

variable {H : Comp} {Q : Asked} {Program Curve : RegionPost}


theorem lowMask (x : Word) : x &&& 1#64 = maskOf (x.getLsbD 0) &&& 1#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [maskOf_and_val, BitVec.toNat_and, show (1#64).toNat = 1 by rfl, Nat.and_one_is_mod,
    BitVec.getLsbD, Nat.testBit]
  rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;> simp [h]

def accBit (one : Wire) (m : W .mask) (s : UInt8) : SemM Wire := do
  shlW (← andW ⟨m.id⟩ one) s

theorem accBit_bwp {one : Wire} {m : W .mask} (s : UInt8) (bo : one.id < n)
    (bm : m.id < n) (eo : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g gVal n es (accBit one m s)
      (fun w j _ => n ≤ j ∧ w.id < j ∧ V w.id = flagBit ((V m.id).getLsbD 0) s.toNat) := by
  unfold accBit
  bstep x ex
  refine (SemBWP.of_semWP (wp_shlW (by wlt))).weaken ?_
  intro w j _ _ ⟨_,b,_,e⟩
  refine ⟨by omega,b,?_⟩
  rw [e,ex,eo,lowMask]; rfl

def accKind (one : Wire) (came : W .mask) (after : Bool) (h : Holds) (gone : W .mask) : SemM Wire := do
  let x ← (← k after.toNat) ^w (← accBit one came 1)
  let y ← (← accBit one h.token 2) ^w (← accBit one h.mint 3)
  (← x ^w y) ^w (← accBit one gone 4)

theorem accKind_bwp {one : Wire} {came gone : W .mask} (after : Bool) {h : Holds}
    (bo : one.id < n) (bc : came.id < n) (bg : gone.id < n) (bh : h.Bound n)
    (eo : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g gVal n es (accKind one came after h gone)
      (fun w j _ => n ≤ j ∧ w.id < j ∧ V w.id =
        kindBits after ((V came.id).getLsbD 0) (h.val V) ((V gone.id).getLsbD 0)) := by
  obtain ⟨_,_,_,_⟩ := bh
  unfold accKind k
  bstep a ea
  bfrag accBit_bwp 1 (by wlt) (by wlt) eo with c ec
  bone (wp_xorW (by wlt) (by wlt)) with x ex
  bfrag accBit_bwp 2 (by wlt) (by wlt) eo with t et
  bfrag accBit_bwp 3 (by wlt) (by wlt) eo with m em
  bone (wp_xorW (by wlt) (by wlt)) with y ey
  bone (wp_xorW (by wlt) (by wlt)) with z ez
  bfrag accBit_bwp 4 (by wlt) (by wlt) eo with d ed
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).weaken ?_
  intro w j _ _ ⟨_,b,_,e⟩
  exact ⟨by omega,b,by rw [e,ez,ex,ey,ea,ec,et,em,ed]; rfl⟩

theorem Holds.Bound.mono {h : Holds} {j : Nat} (b : h.Bound n) (le : n ≤ j) : h.Bound j :=
  ⟨Nat.lt_of_lt_of_le b.1 le, Nat.lt_of_lt_of_le b.2.1 le,
    Nat.lt_of_lt_of_le b.2.2.1 le, Nat.lt_of_lt_of_le b.2.2.2 le⟩

theorem fieldLength (mem : Heap) (c : Word) (after came : Bool) (h : Holding) :
    dataField mem c (kindBits after came h false) 10 =
      if after then (mem (c + 10#64)).2 else (mem (c + 10#64)).1 := by
  have a : (kindBits after came h false).getLsbD 0 = after ∧
      dataBit (kindBits after came h false) 4 = false := by
    obtain ⟨t,m,_,_⟩ := h
    dsimp only [kindBits]
    cases after <;> cases came <;> cases t <;> cases m <;> decide +kernel
  unfold dataField
  rw [a.1,a.2,BitVec.and_comm,maskOf_and_val]
  rfl

theorem AccountRead.lengths {i p cs v} (rd : AccountRead mem Program i p cs v) :
    v.len = (mem (v.cells + 10#64)).1 ∧ v.len' = (mem (v.cells + 10#64)).2 := by
  unfold AccountView.len AccountView.len'
  rw [rd.b,rd.a]
  exact ⟨rfl,rfl⟩

/-- The longer *raw* column is counted. In the growth case the after call
must have run, and cannot be a closure since a closure may only shrink. -/
theorem countLonger {i p cs v} (rd : AccountRead mem Program i p cs v)
    (access : AccountAccess Curve v) {h h' : Holding} {r c' : Word}
    (before : DataHeadOk mem v.cells (kindBits false v.came h false) [v.mark] r)
    (after : v.changed (mem r).2 = true → ∃ r',
      DataHeadOk mem v.cells (kindBits true v.came h' v.gone) [v.mark] r' ∧ c' = (mem r').2) :
    w64 (differentCells mem v.cells 11) + (if v.len.toNat < v.len'.toNat then c' else (mem r).2) =
      w64 (differentCells mem v.cells v.span) := by
  have bl := access.length
  have gl := access.growth
  unfold AccountView.span
  rw [differentCells_add, MlDsaBook.w64_add]
  split
  · rename_i lt
    have ne : v.len ≠ v.len' := by intro eq; rw [eq] at lt; omega
    have useAfter : v.changed (mem r).2 = true := by simp [AccountView.changed,ne]
    obtain ⟨r',ha,eq⟩ := after useAfter
    have ng : v.gone = false := by
      cases hg : v.gone
      · rfl
      · have := access.closing hg; omega
    rw [ng] at ha
    have len : dataField mem v.cells (kindBits true v.came h' false) 10 = v.len' :=
      (fieldLength ..).trans rd.lengths.2.symm
    rw [eq,ha.count (by rw [len]; omega),len,Nat.max_eq_right (Nat.le_of_lt lt)]; rfl
  · rename_i ge
    have len : dataField mem v.cells (kindBits false v.came h false) 10 = v.len :=
      (fieldLength ..).trans rd.lengths.1.symm
    rw [before.count (by rw [len]; omega),len,Nat.max_eq_left (Nat.le_of_not_lt ge)]; rfl

theorem rentWord_exact {len : Word} (h : len.toNat ≤ 2^23 + 10240) :
    (rentWord (len + 128#64)).toNat = (len.toNat + 128) * 2575 := by
  unfold rentWord
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    BitVec.toNat_ofNat]
  omega

/-- No fee or rent arithmetic wraps under the emitted length and balance checks. -/
theorem AccountAccess.lamports {v : AccountView} (a : AccountAccess Curve v) :
    v.before.toNat = v.lam.toNat + (if v.i = 0#64 then 5000 else 0) ∧
    (rentWord (v.len' + 128#64)).toNat = (v.len'.toNat + 128) * 2575 := by
  constructor
  · have b := a.balance
    unfold AccountView.before AccountView.payer
    simp only [BitVec.toNat_add,decide_eq_true_eq]
    split <;> simp only [feeW, BitVec.toNat_ofNat] <;> omega
  · have bl := a.length
    have gl := a.growth
    exact rentWord_exact (by omega)

theorem AccountAccess.countBound {v : AccountView} (a : AccountAccess Curve v) (mem : Heap) :
    differentCells mem v.cells v.span < 2^21 := by
  have gl := a.growth
  have bl := a.length
  refine Nat.lt_of_le_of_lt (differentCells_le ..) ?_
  unfold AccountView.span
  omega

#assert_std_axioms AccountAccess.lamports AccountAccess.countBound countLonger fieldLength rentWord_exact accKind_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
