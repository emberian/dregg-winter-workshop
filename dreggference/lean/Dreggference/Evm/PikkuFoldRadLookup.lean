-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldRadMask
import Dreggference.Evm.PikkuFoldCoordRules

/-! Build the 16-entry Rademacher lookup table and prove every emitted indexed access against the original signed word expression. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


abbrev lutSlot : Nat := 654
def lutWrite (i : Nat) :=
  mstore (pushNat (0x51c0+32*i)) (eAdd (getVar 26) (eMul (getVar 27) (pushNat (nibMask i))))
def lutOps := [setVar 26 (eMul (getVar 24) (pushNat (nibMask 15))),
    setVar 27 (eSub (getVar 25) (getVar 24))] ++ (List.range 16).map lutWrite
def lutSelect (i : Nat) :=
  let off := nibOffset i
  let shifted := if off ≥ 5 then eShr (getVar 24) (pushNat (off-5))
                 else eShl (getVar 24) (pushNat (5-off))
  eMload (eAdd (pushNat 0x51c0) (eAnd shifted (pushNat 480)))

def Lookup (x y n : Nat) (F : Mem) :=
  ∀ i, i < n → reg F (lutSlot+i) = nibValue x y i

def LutKeep (F G : Mem) :=
  ∀ i, i ≠ 26 → i ≠ 27 → (i < lutSlot ∨ lutSlot+16 ≤ i) → reg G i = reg F i

structure LutState (F : Mem) (x y n : Nat) (G : Mem) : Prop where
  frame : LutKeep F G
  pos : reg G 26 = wmul x (nibMask 15)
  diff : reg G 27 = wsub y x
  data : Lookup x y n G

variable {F G : Mem} {n i j x y z : Nat}

theorem mapped_steps (e : Env) (I : Nat → Mem → Prop) (op : Nat → EvmStmt) (n : Nat)
    (step : ∀ i, i < n → Exec e (I i) (I (i+1)) (op i)) :
    Exec e (I 0) (I n) (seqList ((List.range n).map op)) := by
  induction n with
  | zero => exact hoare_skip (fun _ p => p)
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_cons,List.map_nil]
    exact chain (xs := (List.range n).map op) (y := op n) (ys := [])
      (ih (fun i h => step i (by omega))) (step n (by omega))

theorem mask_fit : ∀ i : Fin 16, nibMask i.val < 2^256 := by decide +kernel

theorem lut_step (e : Env) (hi : i < 16) :
    Exec e (LutState F x y i) (LutState F x y (i+1)) (lutWrite i) := by
  apply C80.start
  intro G p
  have t := (regPush (cd := e.ctx.calldata) p.pos (by decide)).add
    (product (regPush p.diff (by decide)) (constPush _ (show nibMask i < 2^256 from mask_fit ⟨i,hi⟩)))
  refine doneWith (storeAt e (constPush (0x51c0+32*i) (by omega)) (i := lutSlot+i)
    (by unfold lutSlot;omega) t) ?_
  refine ⟨fun k a b c => (other _ _ (by omega)).trans (p.frame k a b c),
    (other _ _ (by unfold lutSlot;omega)).trans p.pos,
    (other _ _ (by unfold lutSlot;omega)).trans p.diff,?_⟩
  intro k hk
  by_cases eq : k = i
  · subst k
    exact same _ _ (Nat.mod_lt _ (by decide : 0 < 2^256))
  · exact (other _ _ (by omega)).trans (p.data _ (by omega))

theorem lut_start (F : Mem) (x y : Nat) :
    LutState F x y 0 (put (put F 26 (wmul x (nibMask 15))) 27 (wsub y x)) :=
  ⟨fun i l r _ => (other _ _ r).trans (other _ _ l),
   (other _ _ (by decide : 26 ≠ 27)).trans (same _ _ (Nat.mod_lt _ (by decide : 0 < 2^256))),
   same _ _ (Nat.mod_lt _ (by decide : 0 < 2^256)),fun _ h => by omega⟩

theorem lut_run (e : Env) (a : reg F 24 = x) (b : reg F 25 = y) :
    From e F (LutState F x y 16) (seqList lutOps) := by
  let A := put F 26 (wmul x (nibMask 15))
  have l : reg A 24 = x := (other _ _ (by decide : 24 ≠ 26)).trans a
  have r : reg A 25 = y := (other _ _ (by decide : 25 ≠ 26)).trans b
  refine hoare_cons (assignP e 26 (by decide)
    (product (regPush a (by decide)) (constPush _ (by decide : nibMask 15 < 2^256)))) ?_
  refine hoare_cons (assign e A (by decide : 27 < 48) (wsub y x) ?_) ?_
  · rw [← l,← r];rfl
  have init := lut_start F x y
  exact enter init (mapped_steps e (LutState F x y) lutWrite 16 (fun _ h => lut_step e h))

theorem lut_read {cd : Bytes} (p : Lookup x y 16 F) (m : reg F 24 = z) (hi : i < 64) :
    Pushes cd F (lutSelect i) (nibValue x y (nibCode z i)) := by
  have l : nibCode z i < 16 := Nat.mod_lt _ (by decide)
  have off : nibOffset i ≤ 252 := by unfold nibOffset;omega
  rw [← p _ l]
  have pos := regPush (cd := cd) m (by decide)
  let a := if nibOffset i ≥ 5 then eShr (getVar 24) (pushNat (nibOffset i-5))
           else eShl (getVar 24) (pushNat (5-nibOffset i))
  have addr : Pushes cd F (eAnd a (pushNat 480)) (nibAddr z i) := by
    unfold a nibAddr
    dsimp only
    split
    · exact andPush (rightPush pos _ (by omega)) (constPush _ (by decide))
    · exact andPush (leftPush pos _ (by omega)) (constPush _ (by decide))
  rw [nib_addr] at addr
  exact loadAt (plusPush (constPush 0x51c0 (by decide)) addr (by omega)) (by unfold lutSlot;omega)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.mapped_steps
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.lut_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.lut_read
