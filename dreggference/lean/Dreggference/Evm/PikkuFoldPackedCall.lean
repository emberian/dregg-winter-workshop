-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldPackedRead

/-! A framed unpack call. Only registers 42..47 may change, and success yields the independent canonical K8. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


def Clean (F G : Mem) := ∀ j, j < 32*42 ∨ 0x600 ≤ j → G j = F j

variable {F G H : Mem} {p j : Nat} {s : FsTranscript} {i : Nat}

theorem Clean.refl (F : Mem) : Clean F F := fun _ _ => rfl

theorem Clean.low (h : Clean F G) (i : Nat) (hi : i < 42) :
    reg G i = reg F i := val_congr (fun _ _ _ => h _ (.inl (by omega)))

theorem Clean.high (h : Clean F G) (a : Nat) (ha : 0x600 ≤ a) :
    val G a = val F a := val_congr (fun _ _ _ => h _ (.inr (by omega)))

theorem Clean.trans (h : Clean F G) (q : Clean G H) : Clean F H :=
  fun j hj => (q j hj).trans (h j hj)

theorem Clean.tmp (h : Clean F G) (x : Nat) (hi : 42 ≤ i ∧ i < 48) :
    Clean F (put G i x) := by
  intro j hj
  rw [put,upd_apart _ _ _ (by rw [word_length]; omega),h j hj]

def unpackPart (j : Nat) : EvmStmt :=
  let lane (i : Nat) := eAnd (eShr (getVar 43) (pushNat (4*j+49*i))) (pushNat pkfQ49Mask)
  seqList [setVar 42 (eCalldataLoad (eAdd (getVar 32) (pushNat (24*j)))),.callFn 10,
    setVar (46+j) (ePack4 (lane 0) (lane 1) (lane 2) (lane 3))]

def fillHalf (cd : Bytes) (F : Mem) (p j : Nat) :=
  put (put (put F 42 (cdw cd (p+24*j))) 43 (window cd p j)) (46+j)
    (lanes (window cd p j) j)

theorem half_clean (cd : Bytes) (F : Mem) (p j : Nat) (hj : j < 2) :
    Clean F (fillHalf cd F p j) :=
  (((Clean.refl F).tmp (i := 42) _ (by decide)).tmp (i := 43) _ (by decide)).tmp _ (by omega)

theorem half_run (e : Env) (hr : 10 < e.rank) (hp : p+24 < 2^256) (h : reg F 32 = p)
    (hj : j < 2) : Step e F (fillHalf e.ctx.calldata F p j) (unpackPart j) := by
  let x := cdw e.ctx.calldata (p+24*j)
  let A := put F 42 x
  let B := put A 43 (bswap256 x)
  have e42 : reg A 42 = x := same _ _ (cdw_lt _ _)
  have e43 : reg B 43 = bswap256 x := same _ _ (bswap256_lt _)
  have q : j = 0 ∨ j = 1 := by omega
  unfold unpackPart
  refine hoare_cons (assign e F (by decide) x ?_) ?_
  · unfold x
    rw [← wadd_small (show p+24*j < 2^256 by omega),← h]
    rcases q with rfl|rfl <;> rfl
  refine hoare_cons (M := Line e.w B []) ?_ ?_
  · refine hoare_callFn (fn := pkfFnBswap256) (accepts_haltOk _) hr rfl ?_
    intro d
    let inner : Env := ⟨e.ctx,e.w,d,10⟩
    unfold pkfFnBswap256
    dsimp only
    refine assign inner A (by decide) _ ?_
    change _ = some (A,[bswap256 x])
    rw [← e42]; rfl
  · refine assign e B (by omega) (lanes (bswap256 x) j) ?_
    rw [← e43,lanes_eq]
    rcases q with rfl|rfl <;> rfl

def unpackTest :=
  let carries (j : Nat) := eAdd (getVar j) (pushNat swarC49_4)
  setVar 45 (eIsZero (eAnd (eOr (carries 46) (carries 47)) (pushNat swarBit49_4)))

def Decoded (cd : Bytes) (p : Nat) (F G : Mem) :=
  Clean F G ∧ (reg G 46,reg G 47) = packK (readK cd p) ∧
    (reg G 45 ≠ 0 → Small (readK cd p))

theorem unpack_run (e : Env) (hr : 11 < e.rank) (hp : p+24 < 2^256) (h : reg F 32 = p) :
    From e F (Decoded e.ctx.calldata p F) (.callFn 11) := by
  let cd := e.ctx.calldata
  let A := fillHalf cd F p 0
  let B := fillHalf cd A p 1
  have a := half_clean cd F p 0 (by decide)
  have b := half_clean cd A p 1 (by decide)
  have l : reg B 46 = lanes (window cd p 0) 0 := by
    unfold B A fillHalf
    rw [other _ _ (by decide),other _ _ (by decide),other _ _ (by decide),same _ _ (lanes_lt _ _)]
  have r : reg B 47 = lanes (window cd p 1) 1 := same _ _ (lanes_lt _ _)
  let test := wz ((wadd (reg B 46) swarC49_4 ||| wadd (reg B 47) swarC49_4) &&& swarBit49_4)
  have ht : test < 2^256 := by unfold test wz; split <;> decide
  refine invoke e (fn := pkfFnUnpackK8) hr rfl fun d => ?_
  let inner : Env := ⟨e.ctx,e.w,d,11⟩
  change From inner F _ (seqList [unpackPart 0,unpackPart 1,unpackTest])
  refine hoare_cons (half_run inner (by decide : 10 < 11) hp h (by decide)) ?_
  refine hoare_cons (half_run inner (by decide : 10 < 11) hp ((a.low 32 (by decide)).trans h) (by decide)) ?_
  refine doneWith (assign inner B (by decide) test rfl) ?_
  refine ⟨(a.trans b).tmp _ (by decide),?_,?_⟩
  · rw [other _ _ (by decide : 46 ≠ 45),other _ _ (by decide : 47 ≠ 45),l,r,
      window_packed _ _ _ (by decide),window_packed _ _ _ (by decide)]
    rfl
  · rw [same _ _ ht]
    unfold test
    rw [l,r,wz_eq,ite01_ne_zero,carries_exact]
    exact canonical_small

theorem checked_unpack (e : Env) (hr : 11 < e.rank) (hp : p+24 < 2^256) (h : reg F 32 = p) :
    From e F (fun g => Clean F g ∧ (reg g 46,reg g 47) = packK (readK e.ctx.calldata p) ∧
      Small (readK e.ctx.calldata p)) (seqList [.callFn 11,whenDo (eIsZero (getVar 45)) pkfReturnFalse]) := by
  refine hoare_seq (unpack_run e hr hp h) ?_
  apply C80.start
  intro g ⟨k,words,check⟩
  refine hoare_seq (M := Branch (Line e.w g []) (Holds e fun m =>
      Clean F m ∧ (reg m 46,reg m 47) = packK (readK e.ctx.calldata p) ∧
        Small (readK e.ctx.calldata p)))
    (hoare_weaken (fun _ l => l) (fun _ l => branch_line (fun _ _ q => q)
      (fun z _ q => ⟨g,⟨k,words,check ((ite01_eq_zero _).mp z)⟩,q⟩) l)
      (fun _ l => l) (prun_sound (accepts_haltOk _) (eIsZero (getVar 45)) (F := g) (st := []) (σ := (g,[wz (reg g 45)])) rfl)) ?_
  exact hoare_if (accepts_haltOk _) (stable _ _) (returnFalse_spec (rejects_accepts _) _) (hoare_skip fun _ l => l)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.checked_unpack
