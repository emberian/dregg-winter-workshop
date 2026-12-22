-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldMulReduce

/-! Packed K8 calls, including argument stores, scratch preservation and scalar products. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {cd : Bytes} {F G H : Mem} {a b : Vec} {j i x : Nat}

theorem MulFrame.low (h : MulFrame F G) (j : Nat) (hj : j < 32) :
    reg G j = reg F j := val_congr fun _ _ _ => h _ (.inl (by omega))
theorem MulFrame.data (h : MulFrame F G) (p : Nat) (hp : lam ≤ p) : val G p = val F p :=
  val_congr fun _ _ _ => h _ (.inr (.inr (by unfold lam at hp;unfold atMul scratchBase;omega)))
theorem MulFrame.trans (h : MulFrame F G) (k : MulFrame G H) : MulFrame F H :=
  fun j hj => (k j hj).trans (h j hj)

def InputsKept (F G : Mem) := ∀ j, j < 32*32 ∨ 32*36 ≤ j → G j = F j
theorem InputsKept.refl (F : Mem) : InputsKept F F := fun _ _ => rfl
theorem InputsKept.tmp (h : InputsKept F G) (x : Nat) (hi : 32 ≤ i ∧ i < 36) :
    InputsKept F (put G i x) := by
  intro j hj
  rw [put,upd_apart _ _ _ (by rw [word_length]; omega),h j hj]
theorem InputsKept.low (h : InputsKept F G) (i : Nat) (hi : i < 32 ∨ i ≥ 36) :
    reg G i = reg F i := val_congr fun _ _ _ => h _ (by omega)
theorem InputsKept.data (h : InputsKept F G) (p : Nat) (hp : 0x600 ≤ p) :
    val G p = val F p := val_congr fun _ _ _ => h _ (.inr (by omega))
theorem InputsKept.weak (h : InputsKept F G) : MulFrame F G := by
  intro j hj
  unfold atMul scratchBase at hj
  exact h _ (by omega)

def scalarCode (i j : Nat) :=
  eMulModOp (extract (getVar i) j) (getVar 34) (pushNat pkfQ49)

theorem scalar_prod (ha : Small a) (h : reg F i = half a j) (hx : reg F 34 = x)
    (hi : i < 48) (hj : j+4 ≤ 8) (r : Nat) (hr : r < 4) :
    Pushes cd F (scalarCode i r) (get (scale a x) (j+r)) := by
  have eq : Pushes cd F (getVar i) (half a j) := h ▸ getAt i hi
  rw [scale,tab_get _ _ _ (by omega)]
  exact mulModPush (extract_push ha eq r hr) (hx ▸ getAt 34 (by decide))

def scalars (i : Nat) :=
  ePack4 (scalarCode i 0) (scalarCode i 1) (scalarCode i 2) (scalarCode i 3)
theorem scalar_half (ha : Small a) (h : reg F i = half a j) (hx : reg F 34 = x)
    (hi : i < 48) (hj : j+4 ≤ 8) :
    Pushes cd F (scalars i) (half (scale a x) j) :=
  pack_push (scale_small a x) j (scalar_prod ha h hx hi hj 0 (by decide))
    (scalar_prod ha h hx hi hj 1 (by decide)) (scalar_prod ha h hx hi hj 2 (by decide))
    (scalar_prod ha h hx hi hj 3 (by decide))

def Output (F : Mem) (a : Vec) (G : Mem) :=
  MulFrame F G ∧ (reg G 46,reg G 47) = packK a

theorem scale_call (e : Env) (hr : 4 < e.rank) (ha : Small a)
    (hl : reg F 32 = half a 0) (hh : reg F 33 = half a 4) (hx : reg F 34 = x) :
    From e F (Output F (scale a x)) (.callFn 4) := by
  let v := scale a x
  let A := put F 46 (half v 0)
  have av : reg A 33 = half a 4 := (other _ _ (by decide)).trans hh
  have ax : reg A 34 = x := (other _ _ (by decide)).trans hx
  refine invoke e (fn := pkfFnMulBaseK8) hr rfl fun d => ?_
  let inner : Env := ⟨e.ctx,e.w,d,4⟩
  change From inner F _ (seqList [setVar 46 (scalars 32),setVar 47 (scalars 33)])
  refine hoare_seq (assign inner F (by decide) _ (scalar_half ha hl hx (by decide) (by decide) [])) ?_
  refine doneWith (assign inner A (by decide) _ (scalar_half ha av ax (by decide) (by decide) [])) ?_
  have small := scale_small a x
  refine ⟨?_,Prod.ext ((other _ _ (by decide)).trans (same _ _ (pack_lt small 0)))
    (same _ _ (pack_lt small 4))⟩
  intro j hj
  unfold atMul scratchBase at hj
  unfold A put
  rw [upd_apart _ _ _ (by rw [word_length];omega),upd_apart _ _ _ (by rw [word_length];omega)]

def CallArg (e : Env) (F : Mem) (src : EvmStmt) (x : Nat) :=
  ∀ G, InputsKept F G → prun e.ctx.calldata src (G,[]) = some (G,[x])

def mulArgs (l r u v : EvmStmt) :=
  seqList [setVar 32 l,setVar 33 r,setVar 34 u,setVar 35 v,.callFn 5]

theorem mul_args (e : Env) (hr : 5 < e.rank) (ha : Small a) (hb : Small b)
    {l r u v : EvmStmt}
    (al : CallArg e F l (half a 0)) (ah : CallArg e F r (half a 4))
    (bl : CallArg e F u (half b 0)) (bh : CallArg e F v (half b 4)) :
    From e F (Output F (Reference.mul a b)) (mulArgs l r u v) := by
  let A := put F 32 (half a 0)
  let B := put A 33 (half a 4)
  let C := put B 34 (half b 0)
  let D := put C 35 (half b 4)
  have fa : InputsKept F A := (InputsKept.refl _).tmp _ (by decide)
  have fb : InputsKept F B := fa.tmp _ (by decide)
  have fc : InputsKept F C := fb.tmp _ (by decide)
  have fd : InputsKept F D := fc.tmp _ (by decide)
  have p : Args D a b := by
    unfold D C B A
    constructor
    · rw [other _ _ (by decide),other _ _ (by decide),other _ _ (by decide)]
      exact same _ _ (pack_lt ha 0)
    · rw [other _ _ (by decide),other _ _ (by decide)]
      exact same _ _ (pack_lt ha 4)
    · rw [other _ _ (by decide)];exact same _ _ (pack_lt hb 0)
    · exact same _ _ (pack_lt hb 4)
  unfold mulArgs
  refine hoare_cons (assign e F (by decide) _ (al _ (.refl _))) ?_
  refine hoare_cons (assign e A (by decide) _ (ah _ fa)) ?_
  refine hoare_cons (assign e B (by decide) _ (bl _ fb)) ?_
  refine hoare_cons (assign e C (by decide) _ (bh _ fc)) ?_
  exact hoare_weaken (fun _ h => h) (imply fun _ q => ⟨fd.weak.trans q.1,q.2⟩)
    (fun _ h => h) (mul_call e hr ha hb p)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.mul_args
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale_call
