-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldCoordMap
import Dreggference.Evm.PikkuFoldWordSteps

/-! An OR write updates precisely one SWAR lane. Reassemble each half-word from the inverse permutation. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def dst (d : Bool) (m r : Nat) := 8*(2*m+r%2) + turn d (coordK m r)
def coordBase (d : Bool) := if d then 1054 else 990
def lane (x i : Nat) := (x >>> (64*i))%2^64
def cell (F : Mem) (p j : Nat) := lane (reg F (p+j/4)) (j%4)
def merge (x i y : Nat) := x ||| ((y <<< (64*i))%2^256)
def insertLane (F : Mem) (p j y : Nat) :=
  put F (p+j/4) (merge (reg F (p+j/4)) (j%4) y)

def CoordFill (d : Bool) (a : Vec) (r m : Nat) (F : Mem) :=
  ∀ u, u < 16 → ∀ v, v < 16 →
    cell F (coordBase d) (dst d u v) =
      if v < r ∨ v = r ∧ u < m then entry d a u v else 0

def Coordinates (d : Bool) (a : Vec) (F : Mem) :=
  ∀ j, j < 32 → (reg F (coordBase d+2*j),reg F (coordBase d+2*j+1)) = packK (coords d a j)

variable {F : Mem} {d : Bool} {a : Vec} {m r u v x i j y : Nat}

theorem dst_lt (d : Bool) {m : Nat} (hm : m < 16) (r : Nat) : dst d m r < 256 := by
  have := turn_lt d (show coordK m r < 8 from Nat.mod_lt _ (by decide))
  unfold dst;omega

theorem dst_inj (hm : m < 16) (hr : r < 16) (hu : u < 16) (hv : v < 16)
    (h : dst d m r = dst d u v) : m = u ∧ r = v := by
  have := turn_lt d (show coordK m r < 8 from Nat.mod_lt _ (by decide))
  have := turn_lt d (show coordK u v < 8 from Nat.mod_lt _ (by decide))
  unfold dst at h
  have me : m = u := by omega
  subst u
  have p : rowFor d m (r%2) (turn d (coordK m r)) = r := (permutation d ⟨m,hm⟩).1 ⟨_,hr⟩
  rw [show r%2 = v%2 by omega,show turn d (coordK m r) = turn d (coordK m v) by omega] at p
  exact ⟨rfl,p.symm.trans ((permutation d ⟨m,hm⟩).1 ⟨_,hv⟩)⟩

theorem lane_merge (_hi : i < 4) (hj : j < 4) (hy : y < 2^64) (x : Nat) :
    lane (merge x i y) j = lane x j ||| (if j = i then y else 0) := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [lane,merge,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases hb : b < 64
  · have w : 64*j+b < 256 := by omega
    rw [decide_eq_true hb, decide_eq_true w]
    rcases Nat.lt_trichotomy j i with lt|eq|gt
    · simp [Nat.ne_of_lt lt, show ¬ 64*i ≤ 64*j+b by omega]
    · subst j;simp
    · have l : y < 2^(64*j+b-64*i) := Nat.lt_of_lt_of_le hy
        (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.ne_of_gt gt,Nat.testBit_lt_two_pow l]
  · have l : y < 2^b := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega))
    split <;> simp [hb,Nat.testBit_lt_two_pow l]

theorem cell_insert (F : Mem) (p i j : Nat) (hy : y < 2^64) :
    cell (insertLane F p i y) p j = cell F p j ||| (if j = i then y else 0) := by
  unfold cell insertLane
  by_cases h : j/4 = i/4
  · have l : merge (reg F (p+i/4)) (i%4) y < 2^256 :=
      Nat.or_lt_two_pow (reg_lt _ _) (Nat.mod_lt _ (by decide))
    rw [h,same _ _ l,lane_merge (by omega) (by omega) hy]
    split <;> split <;> first | rfl | omega
  · rw [other _ _ (by omega),ite_eq_right (by omega),Nat.or_zero]

theorem CoordFill.next (p : CoordFill d a r m F) (hm : m < 16) (hr : r < 16) :
    CoordFill d a r (m+1) (insertLane F (coordBase d) (dst d m r) (entry d a m r)) := by
  intro u hu v hv
  rw [cell_insert _ _ _ _ (Nat.lt_trans (entry_lt d a m r) (by decide)),p u hu v hv]
  by_cases eq : dst d u v = dst d m r
  · obtain ⟨rfl,rfl⟩ := dst_inj hu hv hm hr eq
    simp
  · rw [ite_eq_right eq,Nat.or_zero]
    have ne : u ≠ m ∨ v ≠ r := by
      by_cases h : u = m
      · subst u;exact .inr (fun l => eq (by rw [l]))
      · exact .inl h
    split <;> split <;> first | rfl | omega

theorem lanes_eq {x y : Nat} (hx : x < 2^256) (hy : y < 2^256)
    (h : ∀ i, i < 4 → lane x i = lane y i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 256
  · have t := congrArg (fun k : Nat => k.testBit (b%64)) (h (b/64) (by omega))
    simpa only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      decide_eq_true (show b%64 < 64 by omega),Bool.true_and,Nat.div_add_mod] using t
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ b))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ b)))]

theorem CoordFill.finish (p : CoordFill d a 16 0 F) : Coordinates d a F := by
  intro j hj
  have h (i : Nat) (hi : i < 8) : cell F (coordBase d) (8*j+i) = get (coords d a j) i := by
    let r := rowFor d (j/2) (j%2) i
    have hm : j/2 < 16 := by omega
    obtain ⟨ki,rt,hr⟩ : turn d (coordK (j/2) r) = i ∧ r%2 = j%2 ∧ r < 16 :=
      (permutation d ⟨j/2,hm⟩).2 ⟨_,by omega⟩ ⟨i,hi⟩
    have t := p _ hm _ hr
    rw [ite_eq_left (Or.inl hr),← direct_entry d a hm hr,dst,ki,rt,Nat.div_add_mod] at t
    exact t
  have each (k : Nat) (hk : k < 2) :
      reg F (coordBase d+2*j+k) = half (coords d a j) (4*k) := by
    refine lanes_eq (reg_lt _ _) (Nat.lt_of_le_of_lt (half_bound (coords_small _ _ _) _) (by decide)) ?_
    intro i hi
    have hi' := h (4*k+i) (by omega)
    unfold cell at hi'
    rw [show coordBase d + (8*j+(4*k+i))/4 = coordBase d+2*j+k by omega,
        show (8*j+(4*k+i))%4 = i by omega] at hi'
    rw [hi',lane,← Nat.and_two_pow_sub_one_eq_mod]
    exact (take_lane (coords_small _ _ _) (4*k) i hi).symm
  exact Prod.ext (each 0 (by decide)) (each 1 (by decide))

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.cell_insert
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.CoordFill.next
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.CoordFill.finish
