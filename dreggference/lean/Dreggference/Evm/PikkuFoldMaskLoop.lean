-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldMaskPacket

/-! All mask digests and initial ring values at the end of each domain-separated hash loop. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


abbrev piBase : Nat := 538
def maskCount (h : Bool) := if h then 32 else 17
def maskSeedOps (h : Bool) := if h then [] else [
  mstore (eAdd (pushNat 0x4340) (eShl (getVar 22) (pushNat 6))) (pushNat 1),
  mstore (eAdd (pushNat 0x4360) (eShl (getVar 22) (pushNat 6))) (pushNat 0)]
def bump22 := setVar 22 (eAdd (getVar 22) (pushNat 1))
def maskStep (h : Bool) := seqList ((maskPrefix h ++ [maskWrite h]) ++ (maskSeedOps h ++ [bump22]))
def maskOps (h : Bool) := [setVar 22 (pushNat 0),
  whileDo (eLt (getVar 22) (pushNat (maskCount h))) (maskStep h)]

def MaskFrame (F : Mem) (h : Bool) (G : Mem) :=
  ∀ i, i ≠ 22 → (i < 48 ∨ 50 ≤ i) → (i < maskBase h ∨ maskBase h+maskCount h ≤ i) →
    (h = true ∨ i < piBase ∨ piBase+34 ≤ i) → reg G i = reg F i

def Digests (h : Bool) (seed n : Nat) (F : Mem) :=
  ∀ i, i < n → reg F (maskBase h+i) = digest (maskMsg h seed i)
def PiOnes (n : Nat) (F : Mem) :=
  ∀ i, i < n → reg F (piBase+2*i) = 1 ∧ reg F (piBase+2*i+1) = 0

structure MaskState (base : Mem) (h : Bool) (seed n : Nat) (F : Mem) : Prop where
  kept : MaskFrame base h F
  rows : Digests h seed n F
  ones : h = false → PiOnes n F

variable {base F G : Mem} {h : Bool} {seed n : Nat}

theorem mask_bounds (h : Bool) : 604 ≤ maskBase h ∧ maskCount h ≤ 32 := by cases h <;> decide

theorem MaskState.bump (p : MaskState base h seed n F) (x : Nat) :
    MaskState base h seed n (put F 22 x) := by
  have := mask_bounds h
  refine ⟨fun i a b c d => (other _ _ a).trans (p.kept i a b c d),
    fun i hi => (other _ _ (by omega)).trans (p.rows _ hi),?_⟩
  intro e i hi
  rw [other _ _ (by unfold piBase;omega),other _ _ (by unfold piBase;omega)]
  exact p.ones e _ hi

theorem MaskState.after_hash (p : MaskState base h seed n F) (hn : n < maskCount h)
    (k : ∀ i, (i < 48 ∨ 50 ≤ i) → i ≠ maskBase h+n → reg G i = reg F i) :
    MaskFrame base h G :=
  fun i a b c d => (k i b (by omega)).trans (p.kept i a b c d)

theorem mask_finish_step (e : Env) (hn : n < maskCount h) (p : MaskState base h seed n F)
    (idx : reg F 22 = n)
    (hash : reg G (maskBase h+n) = digest (maskMsg h seed n))
    (k : ∀ i, (i < 48 ∨ 50 ≤ i) → i ≠ maskBase h+n → reg G i = reg F i) :
    From e G (fun H => reg H 22 = n+1 ∧ MaskState base h seed (n+1) H)
      (seqList (maskSeedOps h ++ [bump22])) := by
  have lim := mask_bounds h
  have q := (k 22 (.inl (by decide)) (by omega)).trans idx
  have f := p.after_hash hn k
  have dg : Digests h seed (n+1) G := by
    intro i hi
    by_cases eq : i = n
    · subst i;exact hash
    · exact (k _ (.inr (by omega)) (by omega)).trans (p.rows _ (by omega))
  cases h
  · change n < 17 at hn
    let A := put G (piBase+2*n) 1
    let B := put A (piBase+2*n+1) 0
    have m : reg A 22 = n := (other _ _ (by unfold piBase;omega)).trans q
    have l : reg B 22 = n := (other _ _ (by unfold piBase;omega)).trans m
    have k' (i : Nat) (hi : i < piBase ∨ piBase+34 ≤ i) : reg B i = reg G i :=
      (other _ _ (by omega)).trans (other _ _ (by omega))
    have pr : MaskState base false seed (n+1) B := by
      refine ⟨fun i a b c d => (k' i (d.resolve_left (by decide))).trans (f i a b c d),
        fun i hi => (k' _ (.inr (by unfold piBase;omega))).trans (dg _ hi),?_⟩
      intro _ i hi
      by_cases eq : i = n
      · subst i
        exact ⟨(other _ _ (by omega)).trans (same _ _ (by decide)),same _ _ (by decide)⟩
      · have w (j : Nat) (hj : piBase ≤ j ∧ j < piBase+2*n) : reg B j = reg F j := by
          unfold piBase at hj
          exact (other _ _ (by unfold piBase;omega)).trans
            ((other _ _ (by unfold piBase;omega)).trans (k _ (.inr (by omega)) (by omega)))
        rw [w _ (by omega),w _ (by omega)]
        exact p.ones rfl _ (by omega)
    refine hoare_cons (storeAt e (plusPush (constPush 0x4340 (by decide))
      (timesPow (regPush q (by decide)) 6 (by decide) (by omega)) (by omega))
      (i := piBase+2*n) (by unfold piBase;omega) (constPush 1 (by decide))) ?_
    refine hoare_cons (storeAt e (plusPush (constPush 0x4360 (by decide))
      (timesPow (regPush m (by decide)) 6 (by decide) (by omega)) (by omega))
      (i := piBase+2*n+1) (by unfold piBase;omega) (constPush 0 (by decide))) ?_
    exact doneWith (assignP e 22 (by decide)
      (plusPush (regPush l (by decide)) (constPush 1 (by decide)) (by omega)))
        ⟨same _ _ (by omega),pr.bump _⟩
  · have pr : MaskState base true seed (n+1) G := ⟨f,dg,fun z => by contradiction⟩
    exact doneWith (assignP e 22 (by decide)
      (plusPush (regPush q (by decide)) (constPush 1 (by decide)) (by omega)))
        ⟨same _ _ (by omega),pr.bump _⟩

theorem mask_step (e : Env) (s : reg base 16 = seed) (hn : n < maskCount h)
    (idx : reg F 22 = n) (p : MaskState base h seed n F) :
    From e F (fun H => reg H 22 = n+1 ∧ MaskState base h seed (n+1) H) (maskStep h) := by
  have := mask_bounds h
  have l := (p.kept 16 (by decide) (.inl (by decide)) (.inl (by omega)) (.inr (.inl (by decide)))).trans s
  have r := mask_run e h l idx (by omega)
  cases h
  · refine chain (xs := maskPrefix false ++ [maskWrite false])
      (y := mstore (eAdd (pushNat 0x4340) (eShl (getVar 22) (pushNat 6))) (pushNat 1))
      (ys := (maskSeedOps false).tail ++ [bump22]) r ?_
    exact C80.start (fun _ q => mask_finish_step e hn p idx q.1 q.2)
  · refine chain (xs := maskPrefix true ++ [maskWrite true]) (y := bump22) (ys := []) r ?_
    exact C80.start (fun _ q => mask_finish_step e hn p idx q.1 q.2)

theorem mask_loop (e : Env) (h : Bool) (s : reg F 16 = seed) :
    From e F (fun G => reg G 22 = maskCount h ∧ MaskState F h seed (maskCount h) G)
      (seqList (maskOps h)) := by
  have init : MaskState F h seed 0 F := ⟨fun _ _ _ _ _ => rfl,fun _ l => by omega,fun _ _ l => by omega⟩
  refine hoare_cons (assignP e 22 (by decide) (F := F) (constPush 0 (by decide))) ?_
  exact counted (MaskState F h seed) 22 (maskCount h) (by decide) (by cases h <;> decide)
    (fun _ l _ idx p => mask_step e s l idx p) (same _ _ (by decide)) (init.bump _)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.mask_step
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.mask_loop
