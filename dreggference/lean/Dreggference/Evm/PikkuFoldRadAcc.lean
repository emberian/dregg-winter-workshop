-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldRadBytes
import Dreggference.Evm.PikkuFoldMaskLoop
import Dreggference.Evm.PikkuFoldRadLookup
import Dreggference.Evm.PikkuFoldTermSums
import Dreggference.Evm.PikkuFoldCoordGather

/-! Each unrolled nibble accumulator reads its designated four signs and advances one packed sum without carry. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def radWrite (i : Nat) :=
  let dst := pushNat (0x73c0+32*i)
  mstore dst (eAdd (eMload dst) (lutSelect i))
def radAccOps := (List.range 64).map radWrite
def loadBits := setVar 24 (eMload (eAdd (pushNat 0x4dc0) (eShl (getVar 23) (pushNat 5))))
def radCode := seqList (lutOps ++ (loadBits :: radAccOps))

def RadKeep (base F : Mem) :=
  ∀ i, (i < 23 ∨ 28 ≤ i) → (i < lutSlot ∨ lutSlot+16 ≤ i) →
    (i < hSlot ∨ hSlot+64 ≤ i) → reg F i = reg base i

def RadSums (w : Vec) (t seed j n : Nat) (F : Mem) :=
  ∀ i, i < 64 → reg F (hSlot+i) =
    rawRows (if i < n then j+1 else j) (signedWeight w t seed) (4*i)

structure RadAccum (base : Mem) (w : Vec) (t seed j n : Nat) (F : Mem) : Prop where
  keep : RadKeep base F
  pos : reg F 23 = j
  bits : reg F 24 = digest (maskMsg true seed j)
  lut : Lookup (rowWeight w t j) (negWeight (rowWeight w t j)) 16 F
  rows : RadSums w t seed j n F

variable {base F G : Mem} {w : Vec} {j t seed n : Nat}

theorem RadKeep.refl (F : Mem) : RadKeep F F := fun _ _ _ _ => rfl
theorem RadKeep.trans (p : RadKeep base F) (q : RadKeep F G) :
    RadKeep base G := fun i l b c => (q i l b c).trans (p i l b c)
theorem RadKeep.scratch (p : RadKeep base F) {i : Nat} (x : Nat) (hi : 23 ≤ i ∧ i < 28) :
    RadKeep base (put F i x) := fun k l b c => (other _ _ (by omega)).trans (p k l b c)

theorem RadSums.move (p : RadSums w t seed j n F)
    (h : ∀ i, hSlot ≤ i → i < hSlot+64 → reg G i = reg F i) :
    RadSums w t seed j n G :=
  fun _ l => (h _ (by omega) (by omega)).trans (p _ l)

theorem rad_write (e : Env) (hw : Small w) (hj : j < 32) (hn : n < 64) :
    Exec e (RadAccum base w t seed j n) (RadAccum base w t seed j (n+1)) (radWrite n) := by
  apply C80.start
  intro F p
  have l := p.rows _ hn
  rw [ite_eq_right (Nat.lt_irrefl _)] at l
  have x := loadAt (cd := e.ctx.calldata) (F := F) (constPush (0x73c0+32*n) (by omega))
    (i := hSlot+n) (by unfold hSlot;omega)
  rw [l] at x
  have y := lut_read (cd := e.ctx.calldata) p.lut p.bits hn
  rw [rad_value hw hj hn] at y
  have add := x.add y
  have step := raw_add (f := signedWeight w t seed) hj (fun i _ => signed_small hw t seed i) (4*n)
  unfold rawPack at step
  rw [step] at add
  refine doneWith (storeAt e (constPush (0x73c0+32*n) (by omega))
    (i := hSlot+n) (by unfold hSlot;omega) add) ?_
  refine ⟨fun i a b c => (other _ _ (by omega)).trans (p.keep i a b c),
    (other _ _ (by unfold hSlot;omega)).trans p.pos,
    (other _ _ (by unfold hSlot;omega)).trans p.bits,
    fun i l => (other _ _ (by unfold lutSlot hSlot;omega)).trans (p.lut i l),?_⟩
  intro i hi
  by_cases eq : i = n
  · subst i
    rw [ite_eq_left (by omega)]
    exact same _ _ (raw_fit hj (fun k _ => signed_small hw t seed k) _)
  · rw [other _ _ (by omega),p.rows i hi]
    rw [show (if i < n then j+1 else j) = (if i < n+1 then j+1 else j) by split <;> split <;> omega]

theorem rad_accumulate (e : Env) (hw : Small w) (hj : j < 32) :
    Exec e (RadAccum base w t seed j 0) (RadAccum base w t seed j 64) (seqList radAccOps) :=
  mapped_steps e (RadAccum base w t seed j) radWrite 64 (fun _ h => rad_write e hw hj h)

theorem LutState.load_digest {x y : Nat} (p : LutState F x y 16 G) (word : Nat) :
    Lookup x y 16 (put G 24 word) :=
  fun i l => (other _ _ (by unfold lutSlot;omega)).trans (p.data _ l)

theorem rad_code (e : Env) (hw : Small w) (hj : j < 32) (q : reg F 23 = j)
    (x : reg F 24 = rowWeight w t j) (y : reg F 25 = negWeight (rowWeight w t j))
    (bits : Digests true seed 32 F) (sums : RadSums w t seed j 0 F) :
    From e F (RadAccum F w t seed j 64) radCode := by
  refine chain (xs := lutOps) (y := loadBits) (ys := radAccOps) (lut_run e x y) ?_
  apply C80.start
  intro G p
  have ix : reg G 23 = j := (p.frame _ (by decide) (by decide) (by decide)).trans q
  have b : reg G (622+j) = digest (maskMsg true seed j) :=
    (p.frame _ (by omega) (by omega) (.inl (by unfold lutSlot;omega))).trans (bits j hj)
  have r := loadAt (cd := e.ctx.calldata)
    (plusPush (constPush 0x4dc0 (by decide)) (timesPow (regPush ix (by decide)) 5 (by decide)
      (by omega)) (by omega)) (i := 622+j) (by omega)
  rw [b] at r
  refine hoare_cons (assignP e 24 (by decide) r) ?_
  have k : RadKeep F G := fun i a l _ => p.frame i (by omega) (by omega) l
  refine enter ?_ (rad_accumulate e hw hj)
  exact ⟨k.scratch _ (by decide),(other _ _ (by decide)).trans ix,same _ _ (digest_lt _),
    p.load_digest _,
    sums.move fun i l _ => (other _ _ (by unfold hSlot at l;omega)).trans
      (p.frame i (by unfold hSlot at l;omega) (by unfold hSlot at l;omega)
        (.inr (by unfold lutSlot;unfold hSlot at l;omega)))⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rad_write
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rad_code
