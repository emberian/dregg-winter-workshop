-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldSampleLoop

/-! The sign of item k comes from bit k of the little-endian digest. Each assignment preserves every other item. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


def signCode := [
  setVar 36 (eAnd (eShr (getVar 35) (eSub (pushNat 248)
    (eShl (eShr (getVar 28) (pushNat 3)) (pushNat 3)))) (pushNat 0xff)),
  setVar 37 (eAnd (eShr (getVar 36) (eAnd (getVar 28) (pushNat 7))) (pushNat 1)),
  setVar 38 (eMload (eAdd (pushNat memChalItems) (eShl (getVar 28) (pushNat 5)))),
  mstore (eAdd (pushNat memChalItems) (eShl (getVar 28) (pushNat 5)))
    (eAdd (getVar 38) (eShl (eIsZero (getVar 37)) (pushNat 8))),
  advance]

def signLoop := whileDo (eLt (getVar 28) (pushNat 80)) (seqList signCode)
def signedPos (s t : Nat) (a : Vec) (i : Nat) :=
  get a i + (if (hashLE (tagSigns s t)).testBit i then 0 else 256)

structure Stage (s t : Nat) (a : Vec) (i : Nat) (F : Mem) : Prop where
  index : reg F 28 = i
  hash : reg F 35 = digest (tagSigns s t)
  small : ∀ j, j < 80 → get a j < 256
  roots : Roots F
  items : ∀ j, j < 80 → val F (addr j) = if j < i then signedPos s t a j else get a j

def Signing (s t : Nat) (F : Mem) := ∃ a n i, path s t 80 = some (a,n) ∧ i ≤ 80 ∧ Stage s t a i F
def Complete (s t : Nat) (F : Mem) := ∃ xs, sample s t = some xs ∧ TableAndItems F xs

variable {s t i : Nat} {a : Vec} {F G : Mem}

theorem Stage.write (h : Stage s t a i F) {j : Nat} (x : Nat) (hj : 36 ≤ j ∧ j < 48) :
    Stage s t a i (put F j x) := by
  have hi : High F (put F j x) := high_put _ _ hj.2
  exact ⟨(other _ _ (by omega)).trans h.index,(other _ _ (by omega)).trans h.hash,h.small,
    h.roots.high hi,fun k hk => (hi.val_eq _ (by unfold permBase addr memChalItems; omega)).trans (h.items k hk)⟩

theorem pos_lt (h : Stage s t a i F) (hi : i < 80) : signedPos s t a i < 2^256 := by
  have := h.small _ hi
  unfold signedPos; split <;> omega

theorem signed_addr (h : Stage s t a i F) (hi : i < 80) :
    addr i = wadd memChalItems ((reg F 28 <<< 5)%2^256) := by
  rw [h.index,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),
      wadd_small (by unfold memChalItems; omega),addr]; omega

theorem advance_stage (h : Stage s t a i F) (hi : i < 80) :
    Stage s t a (i+1) (put (store F (addr i) (signedPos s t a i)) 28 (i+1)) := by
  let G := store F (addr i) (signedPos s t a i)
  have high : High G (put G 28 (i+1)) := high_put _ _ (by decide)
  refine ⟨same _ _ (by omega), (other _ _ (by decide)).trans
    ((reg_store _ _ (by unfold addr memChalItems; omega)).trans h.hash),
    h.small,(h.roots.store hi _).high high,?_⟩
  intro j hj
  rw [high.val_eq _ (by unfold permBase addr memChalItems; omega)]
  unfold G store
  by_cases e : j = i
  · subst j; rw [val_word _ _ (pos_lt h hi),ite_eq_left (by omega)]
  · rw [val_upd_apart _ _ (word_length _) (by unfold addr; omega),h.items j hj]
    split <;> split <;> first | rfl | omega

theorem sign_run (e : Env) (h : Stage s t a i F) (hi : i < 80) :
    From e F (Stage s t a (i+1)) (seqList signCode) := by
  let m := tagSigns s t
  let x := octet (digest m) (i/8)
  let y := signBit (digest m) i
  let A := put F 36 x
  let B := put A 37 y
  let C := put B 38 (get a i)
  let D := store C (addr i) (signedPos s t a i)
  have ha : Stage s t a i A := h.write _ (by decide)
  have hb : Stage s t a i B := ha.write _ (by decide)
  have hc : Stage s t a i C := hb.write _ (by decide)
  have a36 : reg A 36 = x := same _ _ (Nat.lt_trans (octet_lt _ _) (by decide))
  have sy : y = if (hashLE m).testBit i then 1 else 0 := sign_eq _ _ hi
  have cy : reg C 37 = y := (other _ _ (by decide)).trans (same _ _ (by rw [sy]; split <;> decide))
  have cx : reg C 38 = get a i := same _ _ (Nat.lt_trans (h.small _ hi) (by decide))
  unfold signCode
  refine hoare_cons (assign e F (by decide) x ?_) ?_
  · have sh : 248-8*(i/8) = (2^256+248-((reg F 28 >>> 3 <<< 3)%2^256))%2^256 := by
      rw [h.index,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]; omega
    unfold x m octet
    rw [sh,← h.hash]; rfl
  refine hoare_cons (assign e A (by decide) y ?_) ?_
  · have eq : i%8 = reg A 28 &&& 7 := by
      rw [ha.index,show (7:Nat) = 2^3-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    change _ = some (A,[(x >>> (i%8)) &&& 1])
    rw [← a36,eq]; rfl
  refine hoare_cons (assign e B (by decide) (get a i) ?_) ?_
  · have v := hb.items i hi
    rw [ite_eq_right (Nat.lt_irrefl i)] at v
    rw [← v,signed_addr hb hi]; rfl
  refine hoare_cons (exactStep (G := D) ?_) ?_
  · have p : signedPos s t a i = wadd (reg C 38) ((wz (reg C 37) <<< 8)%2^256) := by
      rw [cy,cx,sy]
      have := h.small i hi
      change get a i + (if (hashLE m).testBit i then 0 else 256) = _
      cases (hashLE m).testBit i <;> simp [wadd,wz,Nat.shiftLeft_eq] <;> omega
    unfold D store
    rw [signed_addr hc hi,p]; rfl
  refine doneWith (assign e D (by decide) (i+1) ?_) (advance_stage hc hi)
  have eq : i+1 = wadd (reg D 28) 1 := by
    unfold D
    rw [reg_store _ _ (by unfold addr memChalItems; omega),hc.index,wadd_small (by omega)]
  rw [eq]; rfl

theorem Stage.signed_table (h : Stage s t a 80 F) :
    TableAndItems F (signed s t a) := by
  refine ⟨h.roots,?_⟩
  intro j hj
  change val F (addr j) = _
  rw [h.items j hj,ite_eq_left hj,signed,tab_get _ _ _ hj]
  rfl

theorem sign_loop (e : Env) (s t : Nat) : Exec e (Signing s t) (Complete s t) signLoop := by
  refine loop (fun f => wlt (reg f 28) 80) (fun _ _ => rfl) ?_ ?_
  · apply C80.start
    intro f ⟨⟨a,n,i,p,_,h⟩,hc⟩
    rw [wlt_eq,ite01_ne_zero,h.index] at hc
    exact hoare_weaken (fun _ l => l) (imply fun _ u => ⟨a,n,i+1,p,hc,u⟩)
      (fun _ l => l) (sign_run e h hc)
  · intro f h hc
    obtain ⟨a,n,i,p,hi,h⟩ := h
    rw [wlt_eq,ite01_eq_zero,h.index] at hc
    have eq : i = 80 := by omega
    subst i
    exact ⟨signed s t a,finish_path _ _ (a,n) p,h.signed_table⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.C80

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.sign_loop
