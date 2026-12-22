-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldCoordRules
import Dreggference.Evm.PikkuFoldWideLanes

/-! Function 3 reduces four independent sums of at most 32 canonical field elements, including EVM wrap bounds. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def foldHigh (x : Nat) :=
  wadd (x &&& swarMask49_4) (wmul ((x >>> 49) &&& swarMask15_4) pkfQ49C)
def reducedWord (x : Nat) := normalize (foldHigh x)
def reduceOp (s : EvmStmt) := seqList [setVar 40 s,.callFn 3]

variable {F G : Mem} {a b c d : Nat}

theorem wide_bound (ha : a < 32*pkfQ49) (hb : b < 32*pkfQ49)
    (hc : c < 32*pkfQ49) (hd : d < 32*pkfQ49) :
    swarPack4 a b c d < 2^256 :=
  Nat.lt_of_le_of_lt (pack_mono (Nat.le_of_lt ha) (Nat.le_of_lt hb) (Nat.le_of_lt hc)
    (Nat.le_of_lt hd)) (by decide)

theorem high_fit (x : Nat) (hx : x < 32*pkfQ49) :
    x % (1 <<< 49) + (x / (1 <<< 49)) * pkfQ49C < 2 * pkfQ49 := by
  rw [show pkfQ49 = 562949953418401 by decide] at hx ⊢
  rw [show (1 <<< 49 : Nat) = 562949953421312 by decide,show pkfQ49C = 2911 by decide]
  omega

theorem reduce_correct (ha : a < 32*pkfQ49) (hb : b < 32*pkfQ49)
    (hc : c < 32*pkfQ49) (hd : d < 32*pkfQ49) :
    reducedWord (swarPack4 a b c d) =
      swarPack4 (a%pkfQ49) (b%pkfQ49) (c%pkfQ49) (d%pkfQ49) := by
  rw [← swar_reduce4_32sum_exact _ _ _ _ ha hb hc hd]
  let s := swarPack4 a b c d
  have lo : s &&& swarMask49_4 ≤ swarMask49_4 := Nat.and_le_right
  have hi : (s >>> 49) &&& swarMask15_4 ≤ swarMask15_4 := Nat.and_le_right
  have prod := Nat.mul_le_mul_right pkfQ49C hi
  have safe : swarMask49_4 + swarMask15_4*pkfQ49C < 2^256 := by decide
  unfold reducedWord foldHigh swarReduce4Spec
  dsimp only
  rw [wmul_small (Nat.lt_of_le_of_lt prod (by omega)),
    wadd_small (Nat.lt_of_le_of_lt (Nat.add_le_add lo prod) safe)]
  have h (x : Nat) (hx : x < 32*pkfQ49) : x < 1 <<< 64 :=
    Nat.lt_trans hx (by decide)
  let f := fun i : Nat => if i=0 then a else if i=1 then b else if i=2 then c else d
  have fits : Fits64 f := by
    intro i _
    unfold f
    split
    · exact h _ ha
    split
    · exact h _ hb
    split
    · exact h _ hc
    · exact h _ hd
  have high : (swarPack4 a b c d >>> 49) &&& swarMask15_4 =
      swarPack4 (a / (1 <<< 49)) (b / (1 <<< 49)) (c / (1 <<< 49)) (d / (1 <<< 49)) :=
    by simpa [widePack,f] using wide_high fits
  have mask (x : Nat) : x &&& pkfQ49Mask = x % (1 <<< 49) :=
    by rw [show pkfQ49Mask = 2^49-1 by decide,show (1 <<< 49 : Nat) = 2^49 by decide,Nat.and_two_pow_sub_one_eq_mod]
  unfold swarMask49_4
  rw [pack4_land_rep4 _ _ _ _ _ (h _ ha) (h _ hb) (h _ hc) (h _ hd)
      (by decide : pkfQ49Mask < 1 <<< 64),
    high,mask a,mask b,mask c,mask d,wide_mul,swarPack4_add]
  exact normalize_eq (high_fit a ha) (high_fit b hb) (high_fit c hc) (high_fit d hd)

def foldHighOp := eAdd (eAnd (getVar 40) (pushNat swarMask49_4))
  (eMul (eAnd (eShr (getVar 40) (pushNat 49)) (pushNat swarMask15_4)) (pushNat pkfQ49C))

theorem reduce_body (e : Env) (F : Mem) :
    From e F (fun G => AddFrame F G ∧ reg G 43 = reducedWord (reg F 40)) pkfFnReduce4.body := by
  let z := foldHigh (reg F 40)
  have hz : z < 2^256 := Nat.mod_lt _ (by decide)
  let A := put F 43 z
  have a : reg A 43 = z := same _ _ hz
  have hf : flags z < 2^256 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide : swarBit49_4 < 2^256)
  let B := put A 44 (flags z)
  have l : reg B 43 = z := (other _ _ (by decide : 43 ≠ 44)).trans a
  have r : reg B 44 = flags z := same _ _ hf
  change From e F _ (seqList [setVar 43 foldHighOp,flagOp,wrapOp])
  refine hoare_cons (assign e F (by decide) z rfl) ?_
  refine hoare_cons (assign e A (by decide) (flags z) ?_) ?_
  · rw [← a];rfl
  refine doneWith (assign e B (by decide) (normalize z) ?_) ?_
  · rw [normalize,← r,← l];rfl
  exact ⟨(((AddFrame.refl F).tmp _ (by decide : 40 ≤ 43 ∧ 43 < 45)).tmp _
    (by decide : 40 ≤ 44 ∧ 44 < 45)).tmp _ (by decide),
    same _ _ (show normalize z < 2^256 from Nat.mod_lt _ (by decide))⟩

theorem reduce_call (e : Env) (hr : 3 < e.rank) (ha : a < 32*pkfQ49) (hb : b < 32*pkfQ49)
    (hc : c < 32*pkfQ49) (hd : d < 32*pkfQ49) {s : EvmStmt}
    (inWord : Pushes e.ctx.calldata F s (swarPack4 a b c d)) :
    From e F (fun G => AddFrame F G ∧ reg G 43 =
      swarPack4 (a%pkfQ49) (b%pkfQ49) (c%pkfQ49) (d%pkfQ49)) (reduceOp s) := by
  let A := put F 40 (swarPack4 a b c d)
  have k : AddFrame F A := (AddFrame.refl F).tmp _ (by decide)
  refine hoare_cons (assignP e 40 (by decide) inWord) ?_
  refine invoke e (fn := pkfFnReduce4) hr rfl ?_
  intro dep
  refine hoare_weaken (fun _ t => t) (imply ?_) (fun _ t => t) (reduce_body _ A)
  rintro G ⟨g,v⟩
  exact ⟨k.trans g,v.trans ((congrArg reducedWord (same F 40 (wide_bound ha hb hc hd))).trans
    (reduce_correct ha hb hc hd))⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.reduce_correct
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.reduce_call
