-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldScPoint
import Dreggference.Evm.PikkuFoldScFold

/-! The sumcheck table invariant identifies all previously drawn coordinates and protects the weights and gamma rows. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {cd : Bytes} {k n i : Nat} {s : FsTranscript} {F G : Mem}

def pointAddr (j : Nat) := rBase + 64*j
def Points (ps : Array Vec) (F : Mem) :=
  ∀ i, (hi : i < ps.size) → Small ps[i] ∧ pairAt F (pointAddr i) = packK ps[i]

/-- Positions in this region are word aligned. The trace messages may
    already have been reused, but all weights and gamma rows are live. -/
structure Tables (cd : Bytes) (k : Nat) (w g : Vec) (ps : Array Vec) (F : Mem) : Prop where
  pins : Pins cd k F
  hw : draws (traceState cd k) (6*49) = some w
  hg : draws (gammaState cd k) 64 = some g
  sw : w.size = 6*49
  sg : g.size = 64
  vw : Small w
  vg : Small g
  weights : Weights w F
  gamma : StoredGamma g 6 F
  points : Points ps F

structure Sc (cd : Bytes) (k : Nat) (w g : Vec) (n : Nat) (st : RoundState) (F : Mem) : Prop where
  data : Tables cd k w g st.2.2 F
  size : st.2.2.size = n
  path : states cd k g n = some st
  acc : claim F = packK st.2.1
  small : Small st.2.1
  duplex : StateWords st.1 F
  index : reg F 22 = n

variable {w g : Vec} {ps : Array Vec} {st : RoundState}

def Held (n : Nat) (F G : Mem) :=
  (∀ i, i ≤ 16 → reg G i = reg F i) ∧
    ∀ j, lam ≤ 32*j → 32*j < pointAddr n → (32*j < trace ∨ gammaBase ≤ 32*j) → reg G j = reg F j

theorem Tables.move (p : Tables cd k w g ps F) (h : Held ps.size F G) :
    Tables cd k w g ps G := by
  have atWord (q : Nat) (l : lam ≤ q) (hi : q < pointAddr ps.size)
      (area : q < trace ∨ gammaBase ≤ q) (align : q%32 = 0) : val G q = val F q := by
    have eq : 32*(q/32) = q := by omega
    have r := h.2 (q/32) (by omega) (by omega) (by omega)
    rw [reg,reg,eq] at r
    exact r
  have low : trace < pointAddr ps.size := by unfold trace pointAddr rBase; omega
  refine ⟨p.pins.move h.1,p.hw,p.hg,p.sw,p.sg,p.vw,p.vg,?_,?_,?_⟩
  · intro j hj
    obtain ⟨l,u⟩ := wt_bounds (i := j) (by rw [p.sw] at hj;exact hj)
    rw [atWord _ l (by omega) (.inl (by omega)) (by unfold wt lam mu; split <;> omega)]
    exact p.weights j hj
  · intro j hj
    have b : gammaAddr j+64 ≤ pointAddr ps.size := by unfold pointAddr gammaAddr gammaBase rBase;omega
    have l : lam ≤ gammaAddr j := by unfold lam gammaAddr gammaBase; omega
    have l' : gammaBase ≤ gammaAddr j := by unfold gammaAddr; omega
    rw [pairAt,atWord _ l (by omega) (.inr l') (by unfold gammaAddr gammaBase;omega),
      atWord _ (by omega) (by omega) (.inr (by omega)) (by unfold gammaAddr gammaBase;omega)]
    exact p.gamma j hj
  · intro j hj
    have l : gammaBase ≤ pointAddr j := by unfold pointAddr gammaBase rBase; omega
    have b : pointAddr j+64 ≤ pointAddr ps.size := by unfold pointAddr;omega
    have l' : lam ≤ pointAddr j := by unfold lam pointAddr rBase; omega
    refine ⟨(p.points j hj).1,?_⟩
    rw [pairAt,atWord _ l' (by omega) (.inr l) (by unfold pointAddr rBase; omega),
      atWord _ (by omega) (by omega) (.inr (by omega)) (by unfold pointAddr rBase; omega)]
    exact (p.points j hj).2

theorem Tables.points_push (p : Tables cd k w g ps F) (sz : ps.size = n)
    {r : Vec} (sr : Small r) (val : pairAt F (pointAddr n) = packK r) :
    Points (ps.push r) F := by
  intro j hj
  rw [Array.getElem_push]
  split
  · rename_i l; exact p.points j l
  · rename_i l
    rw [Array.size_push] at hj
    have eq : j = n := by omega
    exact ⟨sr,eq.symm ▸ val⟩

theorem Tables.append (p : Tables cd k w g ps F) (sz : ps.size = n)
    (h : Held n F G) {r : Vec} (sr : Small r) (val : pairAt G (pointAddr n) = packK r) :
    Tables cd k w g (ps.push r) G := by
  have q := p.move (sz.symm ▸ h)
  exact ⟨q.pins,q.hw,q.hg,q.sw,q.sg,q.vw,q.vg,q.weights,q.gamma,q.points_push sz sr val⟩

theorem Held.ofFrame (n : Nat) (hn : n ≤ 20) (h : FsFrame F G) : Held n F G := by
  refine ⟨fun _ hi => base_frame h _ (by omega) (by omega) (by omega),?_⟩
  intro j l hi _
  apply val_congr
  intro x hx hx'
  exact h x (.inr (by unfold lam at l; unfold pointAddr rBase at hi; unfold memFsScratch;omega))

theorem Held.ofView (n : Nat) (hn : n ≤ 20) {v : Slots} (h : View v G)
    (eq : ∀ j, j ≤ 16 ∨ (lam ≤ 32*j ∧ 32*j < pointAddr n ∧ (32*j < trace ∨ gammaBase ≤ 32*j)) →
        v j = reg F j) : Held n F G := by
  constructor
  · intro i hi; rw [h _ (.inl (by omega)),eq _ (.inl hi)]
  · intro j l hi a
    have vis : Visible j :=
      .inr (.inr (.inr ⟨l,by unfold pointAddr rBase at hi;unfold memFsScratch;omega⟩))
    rw [h _ vis,eq j (.inr ⟨l,hi,a⟩)]

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.Tables.move
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.Tables.append
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.Held.ofView
