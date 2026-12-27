-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTtRun

/-! Expose the live memory for the six trace terms and identify their sum with the independent expected value. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def finalPi (ps : Array Vec) (seed j : Nat) :=
  asRow (asRows 17 (piValue seed ps)) j

def weightedPi (ps : Array Vec) (w : Vec) (seed t : Nat) :=
  sumK 17 (piTerm (finalPi ps seed) w t)

def traceTerm (ps : Array Vec) (u w g : Vec) (seed t : Nat) :=
  Reference.mul (Reference.mul (gammaK g t) (weightedPi ps w seed t)) (dualTerm u w seed t)

theorem expected_terms (cd : Bytes) (k seed : Nat) (ps : Array Vec) (w g : Vec) :
    expected cd (jlOffset cd k+2176) seed ps w g =
      sumK 6 (traceTerm ps (freshVec cd k) w g seed) := by
  unfold expected traceTerm weightedPi finalPi asRow dualTerm signsFor maskMsg maskDomain
    asRows gammaK piTerm freshVec freshLimb freshOffset
  rfl

def FinalKey (i : Nat) :=
  i < 19 ∨ i = 21 ∨ 178 ≤ i ∧ i < 474 ∨ 486 ≤ i ∧ i < 572 ∨ 622 ≤ i ∧ i < 654 ∨
    990 ≤ i ∧ i < 1054 ∨ 1134 ≤ i ∧ i < 2300
def FinalKeep (F G : Mem) := ∀ i, FinalKey i → reg G i = reg F i

structure TraceRows (ps : Array Vec) (u w g : Vec) (seed : Nat) (F : Mem) : Prop where
  sw : Small w
  sg : Small g
  lambdaRows : LamWords w F
  muRows : ∀ t, t < 6 → ∀ i, i < 32 → reg F (282+32*t+i) = rowWeight w t i
  gamma : ∀ t, t < 6 → AtK F (486+2*t) (gammaK g t)
  pi : PiWords (finalPi ps seed) F
  bits : Digests true seed 32 F
  crt : CoordTables F
  us : Coordinates false u F

variable {F G H : Mem} {ps : Array Vec} {u w g : Vec} {seed : Nat}
variable {k : Nat} {cd : Bytes} {st : RoundState}

theorem FinalKey.term {i : Nat} (h : FinalKey i) : TerminalSlot i := by
  rcases h with h|h|h|h|h|h|h
  · exact .inl (by omega)
  · exact .inl (by omega)
  all_goals exact .inr (.inr (by omega))

theorem FinalKey.dual {i : Nat} (h : FinalKey i) : DualLive i := by
  rcases h with h|h|h|h|h|h|h
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · exact .inr (.inl (by omega))
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

theorem FinalKeep.trans (a : FinalKeep F G) (b : FinalKeep G H) : FinalKeep F H :=
  fun i h => (b i h).trans (a i h)

theorem FinalKeep.tables (h : FinalKeep F G) (s : CoordTables F) : CoordTables G :=
  ⟨s.pow.move (fun _ l r => h _ (by unfold FinalKey;unfold powBase at l;unfold twBase at r;omega)),
    s.tw.move (fun _ l r => h _ (by unfold FinalKey;unfold twBase at l;unfold scaleBase at r;omega)),
    s.sc.move (fun _ l r => h _ (by unfold FinalKey;unfold scaleBase at l r;omega))⟩

theorem FinalKeep.front (h : FinalKeep F G) (s : Coordinates false u F) : Coordinates false u G := by
  intro j hj
  have eq (i : Nat) (l : i < 2) : reg G (coordBase false+2*j+i) = reg F (coordBase false+2*j+i) :=
    h _ (by simp only [FinalKey,coordBase,Bool.false_eq_true,ite_false];omega)
  rw [show reg G (coordBase false+2*j) = reg F (coordBase false+2*j) from eq 0 (by decide),
    eq 1 (by decide)]
  exact s j hj

theorem TraceRows.move (p : TraceRows ps u w g seed F) (h : FinalKeep F G) :
    TraceRows ps u w g seed G := by
  refine ⟨p.sw,p.sg,?_,?_,?_,?_,?_,h.tables p.crt,h.front p.us⟩
  · intro t ht j hj
    exact (h _ (by unfold FinalKey;omega)).trans (p.lambdaRows t ht j hj)
  · intro t ht j hj
    exact (h _ (by unfold FinalKey;omega)).trans (p.muRows t ht j hj)
  · intro t ht
    exact (p.gamma t ht).move (h _ (by unfold FinalKey;omega)) (h _ (by unfold FinalKey;omega))
  · intro j hj
    exact ⟨(p.pi j hj).1,(p.pi j hj).2.move (h _ (by unfold piBase FinalKey;omega))
      (h _ (by unfold piBase FinalKey;omega))⟩
  · intro j hj
    exact (h _ (by simp only [maskBase,ite_true,FinalKey];omega)).trans (p.bits j hj)

theorem lambda_after_tt (s : Sealed cd k w g st F) (r : TtResult F st.2.2 seed G) :
    LamWords w G := by
  intro t ht j hj
  have l := s.data.weights (49*t+j) (by rw [s.data.sw];omega)
  rw [wt_lam t j hj] at l
  rw [r.1 _ (by unfold TtSaved;omega),reg,show 32*(178+17*t+j) = lam+32*(17*t+j) by unfold lam;omega]
  exact l

theorem from_tt (s : Sealed cd k w g st F) (crt : CoordTables F) (a : Coordinates false u F)
    (r : TtResult F st.2.2 seed G) :
    TraceRows st.2.2 u w g seed G := by
  have top : ∀ i, 990 ≤ i → i < 1054 ∨ 1134 ≤ i ∧ i < 2300 → reg G i = reg F i :=
    fun i l b => r.1 i (.inr (.inr (.inr (b.imp_left fun h => ⟨l,h⟩))))
  refine ⟨s.data.vw,s.data.vg,lambda_after_tt s r,?_,?_,?_,r.2.2,?_,?_⟩
  · intro t ht j hj
    have l := s.data.weights (49*t+17+j) (by rw [s.data.sw];omega)
    rw [wt_mu t j hj] at l
    rw [r.1 _ (by unfold TtSaved;omega),reg,show 32*(282+32*t+j) = mu+32*(32*t+j) by unfold mu;omega]
    exact l
  · intro t ht
    rw [AtK,r.1 _ (by unfold TtSaved;omega),r.1 _ (by unfold TtSaved;omega),reg,reg,
      show 32*(486+2*t) = gammaAddr t by unfold gammaAddr gammaBase;omega,
      show 32*(486+2*t+1) = gammaAddr t+32 by unfold gammaAddr gammaBase;omega]
    exact s.data.gamma t ht
  · intro j hj
    rw [finalPi,asRow_eq _ _ _ hj]
    exact r.2.1 _ hj
  · exact ⟨crt.pow.move (fun _ l b => top _ (by unfold powBase at l;omega)
        (by unfold powBase at l;unfold twBase at b;omega)),
      crt.tw.move (fun _ l b => top _ (by unfold twBase at l;omega)
        (by unfold twBase at l;unfold scaleBase at b;omega)),
      crt.sc.move (fun _ l b => top _ (by unfold scaleBase at l;omega)
        (by unfold scaleBase at l b;omega))⟩
  · intro j hj
    have t (i : Nat) (l : i < 2) : reg G (990+2*j+i) = reg F (990+2*j+i) :=
      top _ (by omega) (.inl (by omega))
    exact AtK.move (a := coords false u j) (i := 990+2*j) (F := F) (a _ hj)
      (t 0 (by decide)) (t 1 (by decide))

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.expected_terms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.TraceRows.move
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.from_tt
