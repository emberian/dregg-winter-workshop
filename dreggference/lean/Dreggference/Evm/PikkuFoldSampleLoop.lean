-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldSampleSelect

/-! The Fisher–Yates loop. The outer invariant includes the reference fold and the cursor after all accepted and rejected draws. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


def setup := [
  setVar 29 (eSub (pushNat 256) (getVar 28)),
  setVar 30 (eMul (eDiv (pushNat 65535) (getVar 29)) (getVar 29)),
  setVar 31 (pushNat 1),setVar 37 (pushNat 0)]

def permLoop := whileDo (eLt (getVar 28) (pushNat 80))
  (seqList (setup ++ drawLoop :: commitCode))

def Chosen (s t : Nat) (F : Mem) :=
  ∃ a n, Round s t 80 a n F

variable {s t k n : Nat} {a : Vec} {F : Mem}

theorem setup_run (e : Env) (r : Round s t k a n F) (hk : k < 80) :
    From e F (DrawInv F s t k n) (seqList setup) := by
  let A := put F 29 (256-k)
  let B := put A 30 (limit k)
  let C := put B 31 1
  have lim : limit k < 2^256 := by
    have h := Nat.div_mul_le_self 65535 (256-k)
    unfold limit; omega
  have rem : reg A 29 = 256-k := same _ _ (by omega)
  have f : Fixed F s t k B := by
    have high : High F B := (high_put F (256-k) (by decide : 29 < 48)).trans (high_put _ _ (by decide))
    refine ⟨?_,(other _ _ (by decide)).trans rem,same _ _ lim,?_,?_, high⟩
    · unfold B A; rw [other _ _ (by decide),other _ _ (by decide),r.index]
    · unfold B A; rw [other _ _ (by decide),other _ _ (by decide),r.seed]
    · unfold B A; rw [other _ _ (by decide),other _ _ (by decide),r.nonce]
  have c : Cursor s t n C :=
    ((r.cursor.write (i := 29) (256-k) (by decide)).write (i := 30) (limit k) (by decide)).write 1 (by decide)
  unfold setup
  refine hoare_cons (assign e F (by decide) (256-k) ?_) ?_
  · have eq : 256-k = (2^256+256-reg F 28)%2^256 := by rw [r.index]; omega
    rw [eq]; rfl
  refine hoare_cons (assign e A (by decide) (limit k) ?_) ?_
  · have eq : limit k = wmul (65535/reg A 29) (reg A 29) := by
      rw [rem,wmul_small lim]; rfl
    rw [eq]; rfl
  refine hoare_cons (assign e B (by decide) 1 rfl) ?_
  refine doneWith (assign e C (by decide) 0 rfl) ?_
  exact .inl ⟨(f.write (i := 31) 1 (by decide)).write 0 (by decide),
    (other _ _ (by decide)).trans (same _ _ (by decide)),n,
    ⟨Nat.le_refl _,fun _ h l => False.elim (Nat.not_lt_of_ge h l)⟩,c.write _ (by decide)⟩

theorem perm_run (e : Env) (s t : Nat) : Exec e (Outer s t) (Chosen s t) permLoop := by
  refine loop (fun f => wlt (reg f 28) 80) (fun _ _ => rfl) ?_ ?_
  · apply C80.start
    intro f ⟨⟨k,a,n,_,r⟩,hc⟩
    rw [wlt_eq,ite01_ne_zero,r.index] at hc
    refine chain (xs := setup) (y := drawLoop) (ys := commitCode) (setup_run e r hc) ?_
    refine hoare_seq (draw_run e hc) ?_
    exact C80.start (fun _ h => commit_pick e r hc h)
  · intro f h hc
    obtain ⟨k,a,n,lt,r⟩ := h
    rw [wlt_eq,ite01_eq_zero,r.index] at hc
    have eq : k = 80 := by omega
    subst k
    exact ⟨a,n,r⟩

def Initing (s t : Nat) (F : Mem) :=
  reg F 32 = s ∧ reg F 33 = t ∧ Roots F ∧ reg F 28 ≤ 256 ∧
  ∀ i, i < reg F 28 → (F (permBase+i)).toNat = i

def Initialized (s t : Nat) (F : Mem) :=
  reg F 32 = s ∧ reg F 33 = t ∧ Layout (tab 256 id) 0 F

def initLoop := whileDo (eLt (getVar 28) (pushNat 256))
  (seqList [mstore8 (eAdd (pushNat permBase) (getVar 28)) (getVar 28),advance])

theorem init_run (e : Env) (s t : Nat) : Exec e (Initing s t) (Initialized s t) initLoop := by
  refine loop (fun f => wlt (reg f 28) 256) (fun _ _ => rfl) ?_ ?_
  · apply C80.start
    intro f ⟨⟨hs,ht,roots,_,prev⟩,hc⟩
    rw [wlt_eq,ite01_ne_zero] at hc
    let i := reg f 28
    let A := byte f (permBase+i) (UInt8.ofNat i)
    let B := put A 28 (i+1)
    have lo (j : Nat) (hj : j < 48) : reg A j = reg f j := reg_byte _ _ (by unfold permBase; omega)
    have step : reg B 28 = i+1 := same _ _ (by unfold i; omega)
    have hh : High A B := high_put _ _ (by decide)
    have rootA : Roots A := by
      intro a h
      unfold A
      rw [after_byte _ _ _ hc _ (by unfold memCosSin memChalItems; omega),roots _ h]
    refine hoare_seq (exactStep (G := A) ?_) ?_
    · have eq : permBase+i = wadd permBase (reg f 28) :=
        (wadd_small (by unfold permBase; omega)).symm
      unfold A byte
      rw [eq]; rfl
    refine doneWith (assign e A (by decide) (i+1) ?_) ?_
    · have eq : i+1 = wadd (reg A 28) 1 := by rw [lo _ (by decide),wadd_small (by omega)]
      rw [eq]; rfl
    · change Initing s t B
      refine ⟨(other _ _ (by decide)).trans ((lo _ (by decide)).trans hs),
        (other _ _ (by decide)).trans ((lo _ (by decide)).trans ht),
        rootA.high hh,by rw [step]; exact hc,?_⟩
      rw [step]
      intro j hj
      rw [hh _ (by omega)]
      unfold A
      by_cases eq : j = i
      · subst j; rw [byte_at,UInt8.toNat_ofNat_of_lt' hc]
      · rw [byte_ne _ _ (by omega)]; exact prev _ (by change j < i; omega)
  · intro f h hc
    obtain ⟨hs,ht,roots,le,prev⟩ := h
    rw [wlt_eq,ite01_eq_zero] at hc
    refine ⟨hs,ht,by simp [tab],?_,fun i hi => by omega,roots⟩
    intro i hi
    rw [prev _ (by omega),tab_get _ _ _ hi]
    rfl

def launchCode := [setVar 28 (pushNat 0),initLoop,setVar 34 (pushNat 0),blockCode,
  setVar 36 (pushNat 0),setVar 28 (pushNat 0)]

theorem launch_run (e : Env) (h32 : reg F 32 = s) (h33 : reg F 33 = t) (roots : Roots F) :
    From e F (Outer s t) (seqList launchCode) := by
  unfold launchCode
  refine hoare_cons (assign e F (by decide) 0 rfl) ?_
  have inv : Initing s t (put F 28 0) :=
    ⟨(other _ _ (by decide)).trans h32,(other _ _ (by decide)).trans h33,
      roots.high (high_put _ _ (by decide)),by rw [same _ _ (by decide)]; decide,
      by rw [same _ _ (by decide)]; intro _ h; omega⟩
  refine hoare_cons (enter inv (init_run e s t)) ?_
  apply C80.start
  intro f ⟨hs,ht,l⟩
  let G := put f 34 0
  have g32 : reg G 32 = s := (other _ _ (by decide)).trans hs
  have g33 : reg G 33 = t := (other _ _ (by decide)).trans ht
  have g34 : reg G 34 = 0 := same _ _ (by decide)
  refine hoare_cons (assign e f (by decide) 0 rfl) ?_
  refine hoare_cons (block_run e G g32 g33 g34) ?_
  apply C80.start
  intro g hg
  let H := put g 36 0
  have p : Position s t 0 0 H :=
    ⟨(other _ _ (by decide)).trans ((hg.low _ (by decide) (by decide)).trans g34),
      (other _ _ (by decide)).trans hg.hash,same _ _ (by decide)⟩
  have hi : High f H := ((high_put f 0 (by decide : 34 < 48)).trans hg.high).trans (high_put _ _ (by decide))
  refine hoare_cons (assign e g (by decide) 0 rfl) ?_
  refine doneWith (assign e H (by decide) 0 rfl) ?_
  refine ⟨0,tab 256 id,0,by decide,?_,?_,l.high (hi.trans (high_put _ _ (by decide))),
    ⟨0,0,by decide,rfl,p.write _ (by decide)⟩,same _ _ (by decide),rfl⟩
  · unfold H; rw [other _ _ (by decide),other _ _ (by decide),
      hg.low _ (by decide) (by decide), g32]
  · unfold H; rw [other _ _ (by decide),other _ _ (by decide),
      hg.low _ (by decide) (by decide), g33]

end Dreggference.Evm.PikkuFoldSeam.Reference.C80

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.launch_run
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.perm_run
