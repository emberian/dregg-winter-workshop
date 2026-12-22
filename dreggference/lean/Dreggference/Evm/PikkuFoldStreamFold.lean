-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldStreamFq

/-! Field draw fold and little-endian packing into two four-lane words. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 750000


def record (st : Vec × Nat) (hit : Nat × Nat) : Vec × Nat := (st.1.push hit.1, hit.2)
def collect (s : FsTranscript) (i n : Nat) :=
  (List.range n).foldlM (fun st _ => record st <$> picked s st.2) (#[],i)

theorem collect_zero (s : FsTranscript) (i : Nat) : collect s i 0 = some (#[],i) := rfl

theorem collect_step {s : FsTranscript} {i n j x u : Nat} {a : Vec}
    (h : collect s i n = some (a,j)) (p : picked s j = some (x,u)) :
    collect s i (n+1) = some (a.push x,u) := by
  unfold collect at *
  rw [List.range_succ,List.foldlM_append,h]
  simp [p,record]

theorem collect_draws (s : FsTranscript) (n : Nat) :
    draws s n = Prod.fst <$> collect s 0 n := by
  let f := fun (_ : Nat) (st : Vec × Nat) => picked s st.2
  let g := fun (_ : Nat) (st : Vec × Nat) => record st
  have h := List.forIn_yield_eq_foldlM (l := List.range n) f g (#[],0)
  have eq : ([:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]
  let body := fun (_ : Nat) (st : Vec × Nat) => do
    let (x,next) ← picked s st.2
    pure (ForInStep.yield (st.1.push x,next))
  have mapBody : body = (fun j st => (fun r => ForInStep.yield (g j st r)) <$> f j st) := by
    funext i st
    unfold body f
    cases picked s st.2 with
    | none => rfl
    | some p => cases p; rfl
  change (do
    let st ← forIn [:n] (#[],0) body
    pure st.1) = _
  rw [mapBody,Std.Legacy.Range.forIn_eq_forIn_range',eq,
      show ([:n] : Std.Legacy.Range).start = 0 by rfl,
      show ([:n] : Std.Legacy.Range).step = 1 by rfl, ← List.range_eq_range',h]
  change (collect s 0 n >>= fun st => some st.1) = _
  cases collect s 0 n <;> rfl

/-- The packed representation of a partially filled vector has zero padding. -/
def Small (a : Vec) := ∀ i : Nat, get a i < pkfQ49

theorem empty_small : Small #[] := by
  intro i
  simp [get,pkfQ49]

theorem small_push {a : Vec} (h : Small a) {x : Nat} (hx : x < pkfQ49) : Small (a.push x) := by
  intro i
  unfold get
  rw [Array.getElem?_push]
  split
  · exact hx
  · exact h _

theorem pack_mono {a b c d A B C D : Nat} (h0 : a ≤ A) (h1 : b ≤ B) (h2 : c ≤ C)
    (h3 : d ≤ D) : swarPack4 a b c d ≤ swarPack4 A B C D := by
  have sh {m n : Nat} (k : Nat) (h : m ≤ n) : m <<< k ≤ n <<< k := by
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
    exact Nat.mul_le_mul_right _ h
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 (sh 64 h1)) (sh 128 h2)) (sh 192 h3)

theorem pack_lt {a : Vec} (h : Small a) (j : Nat) :
    swarPack4 (get a j) (get a (j+1)) (get a (j+2)) (get a (j+3)) < 2^256 :=
  Nat.lt_of_le_of_lt (pack_mono (Nat.le_of_lt (h _)) (Nat.le_of_lt (h _))
    (Nat.le_of_lt (h _)) (Nat.le_of_lt (h _))) (by decide)

theorem empty_slot {a : Vec} {j : Nat} (h : a.size ≤ j) : get a j = 0 := by
  simp [get,Array.getElem?_eq_none h]

theorem next_slot {a : Vec} {x j : Nat} (h : a.size = j) :
    get (a.push x) j = x := by
  unfold get
  rw [Array.getElem?_push,ite_eq_left h.symm]; rfl

theorem push_other {a : Vec} {x j : Nat} (h : a.size ≠ j) :
    get (a.push x) j = get a j := by simp [get,Array.getElem?_push,Ne.symm h]

def half (a : Vec) (j : Nat) :=
  swarPack4 (get a j) (get a (j+1)) (get a (j+2)) (get a (j+3))

theorem half_skip {a : Vec} (x j : Nat) (h : a.size < j ∨ j+4 ≤ a.size) :
    half (a.push x) j = half a j := by
  unfold half
  rw [push_other (by omega),push_other (by omega),push_other (by omega),push_other (by omega)]

theorem half_insert {a : Vec} {x i j : Nat} (ha : Small a) (hx : x < pkfQ49)
    (hi : i < 4) (hs : a.size = j+i) :
    half (a.push x) j = half a j ||| ((x <<< (64*i))%2^256) := by
  have lt (n : Nat) : get a n < 2^49 := Nat.lt_trans (ha n) (by decide)
  have h0 := lt j
  have h1 := lt (j+1)
  have h2 := lt (j+2)
  have h3 := lt (j+3)
  have hx49 : x < 2^49 := Nat.lt_trans hx (by decide)
  have hz : ∀ k, i ≤ k → get a (j+k) = 0 := fun _ h => empty_slot (by omega)
  have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have prev : half a j < 2^(64*i) := by
    rcases cases4 with rfl | rfl | rfl | rfl
    · exact Nat.lt_of_le_of_lt (pack_mono (Nat.le_of_eq (hz 0 (by decide)))
        (Nat.le_of_eq (hz 1 (by decide))) (Nat.le_of_eq (hz 2 (by decide)))
        (Nat.le_of_eq (hz 3 (by decide)))) (by decide)
    · exact Nat.lt_of_le_of_lt (pack_mono (Nat.le_of_lt h0)
        (Nat.le_of_eq (hz 1 (by decide))) (Nat.le_of_eq (hz 2 (by decide)))
        (Nat.le_of_eq (hz 3 (by decide)))) (by decide)
    · exact Nat.lt_of_le_of_lt (pack_mono (Nat.le_of_lt h0)
        (Nat.le_of_lt h1) (Nat.le_of_eq (hz 2 (by decide)))
        (Nat.le_of_eq (hz 3 (by decide)))) (by decide)
    · exact Nat.lt_of_le_of_lt (pack_mono (Nat.le_of_lt h0)
        (Nat.le_of_lt h1) (Nat.le_of_lt h2) (Nat.le_of_eq (hz 3 (by decide)))) (by decide)
  have xlt : x <<< (64*i) < 2^256 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hx49)
      (Nat.pow_le_pow_right (by decide) (by omega : 64*i ≤ 192))) (by decide)
  rw [Nat.mod_eq_of_lt xlt,Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt prev]
  unfold half swarPack4
  rcases cases4 with rfl|rfl|rfl|rfl
  · rw [next_slot (show a.size = j from hs),push_other (by omega),push_other (by omega),push_other (by omega),
      empty_slot (show a.size ≤ j by omega)]
    simp [Nat.add_assoc]
  · rw [push_other (by omega),next_slot hs,push_other (by omega),push_other (by omega),hz 1 (by decide)]
    simp only [Nat.shiftLeft_eq]; omega
  · rw [push_other (by omega),push_other (by omega),next_slot hs,push_other (by omega),hz 2 (by decide)]
    simp only [Nat.shiftLeft_eq]; omega
  · rw [push_other (by omega),push_other (by omega),push_other (by omega),next_slot hs,hz 3 (by decide)]
    simp only [Nat.shiftLeft_eq]; omega

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.collect_draws
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.half_insert
