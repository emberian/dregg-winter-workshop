-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTtSelectors
import Dreggference.Evm.PikkuFoldMaskLoop

/-! Read a TT digest pair in little-endian order and clip the selector at the actual core length. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def mask16Op :=
  eOr (eAnd (eShr (getVar 24) (eSub (pushNat 248) (getVar 25))) (pushNat 255))
    (eShl (eAnd (eShr (getVar 24) (eSub (pushNat 240) (getVar 25))) (pushNat 255)) (pushNat 8))
def clipOps := [
  setVar 24 (eMload (eAdd (pushNat 0x4b80) (eShl (getVar 27) (pushNat 5)))),
  setVar 25 (eShl (getVar 22) (pushNat 4)),
  setVar 24 mask16Op,
  setVar 24 (eAnd (getVar 24) (eSub (eShl (pushNat 1) (getVar 26)) (pushNat 1)))]
def OnlyClip (F G : Mem) := ∀ i, i ≠ 24 → i ≠ 25 → reg G i = reg F i

variable {F : Mem} {j seed n s : Nat}

theorem mask16_push (cd : Bytes) (msg : Bytes) (hs : s < 5)
    (u : reg F 24 = digest msg) (v : reg F 25 = 16*s) :
    Pushes cd F mask16Op ((hashLE msg >>> (16*s))%2^16) := by
  have x := regPush (cd := cd) u (by decide)
  have y := regPush (cd := cd) v (by decide)
  have p := orPush (andPush (shrPush x (minusPush (constPush 248 (by decide))
      y (by omega) (by decide))) (constPush 255 (by decide)))
    (leftPush (andPush (shrPush x (minusPush (constPush 240 (by decide))
      y (by omega) (by decide))) (constPush 255 (by decide))) 8 (by decide))
  have a := octet_hash msg (2*s) (by omega)
  have b := octet_hash msg (2*s+1) (by omega)
  rw [octet,show 8*(2*s)=16*s by omega] at a
  rw [octet,show 8*(2*s+1)=16*s+8 by omega,show 248-(16*s+8)=240-16*s by omega] at b
  rw [a,b] at p
  rw [← combine16_eq]
  exact p

theorem clip_run (e : Env) (hs : s < 5) (hn : n ≤ 4) (hj : j < 17)
    (p : Digests false seed 17 F) (q : reg F 22 = s) (l : reg F 26 = 2^n) (r : reg F 27 = j) :
    From e F (fun G => OnlyClip F G ∧
      reg G 24 = maskClip (hashLE (maskMsg false seed j)) s n) (seqList clipOps) := by
  let msg := maskMsg false seed j
  have d := loadAt (cd := e.ctx.calldata) (plusPush (constPush 0x4b80 (by decide))
    (timesPow (regPush r (by decide)) 5 (by decide) (by omega)) (by omega))
    (i := maskBase false+j) (by change 0x4b80+j*2^5 = 32*(604+j);omega)
  rw [p _ hj] at d
  unfold clipOps
  refine hoare_cons (assignP e 24 (by decide) d) ?_
  let A := put F 24 (digest msg)
  let B := put A 25 (16*s)
  have qa : reg A 22 = s := (other _ _ (by decide : 22 ≠ 24)).trans q
  have t := timesPow (cd := e.ctx.calldata) (regPush qa (by decide)) 4 (by decide) (by omega)
  rw [show s*2^4 = 16*s by omega] at t
  refine hoare_cons (assignP e 25 (by decide) t) ?_
  have db : reg B 24 = digest msg := (other _ _ (by decide : 24 ≠ 25)).trans (same _ _ (digest_lt _))
  have sb : reg B 25 = 16*s := same _ _ (by omega)
  refine hoare_cons (assignP e 24 (by decide) (mask16_push _ msg hs db sb)) ?_
  let C := put B 24 ((hashLE msg >>> (16*s))%2^16)
  have len : 2^n ≤ 16 := Nat.pow_le_pow_right (by decide) hn
  have bound : 2^(2^n) ≤ 2^16 := Nat.pow_le_pow_right (by decide) len
  have lc : reg C 26 = 2^n :=
    (other _ _ (by decide : 26 ≠ 24)).trans ((other _ _ (by decide : 26 ≠ 25)).trans
      ((other _ _ (by decide : 26 ≠ 24)).trans l))
  have v : reg C 24 = (hashLE msg >>> (16*s))%2^16 :=
    same _ _ (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2^16)) (by decide))
  have z := shiftPush (cd := e.ctx.calldata) (constPush 1 (by decide)) (regPush lc (by decide))
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt (by omega)] at z
  have a := andPush (regPush v (by decide))
    (minusPush z (constPush 1 (by decide)) (Nat.two_pow_pos _) (by omega))
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 len)] at a
  refine doneWith (assignP e 24 (by decide) a) ?_
  exact ⟨fun i a b => (other _ _ a).trans ((other _ _ a).trans
    ((other _ _ b).trans (other _ _ a))),
    same _ _ (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) (by omega))⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.mask16_push
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.clip_run
