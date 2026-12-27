-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldSampleCursor

/-! Each iteration tests exactly one little-endian u16 and advances the cursor by one. A zero loop flag records the first hit. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {e : Env} {base F G : Mem} {s t k j start b o : Nat}

def readOp (n : Nat) := eAnd (eShr (getVar 35)
  (eSub (pushNat n) (eShl (getVar 36) (pushNat 3)))) (pushNat 0xff)

def testedCode := [
  setVar 38 (readOp 248),
  setVar 39 (readOp 240),
  setVar 38 (eOr (getVar 38) (eShl (getVar 39) (pushNat 8))),
  setVar 36 (eAdd (getVar 36) (pushNat 2))]

def takeOp := whenDo (eLt (getVar 38) (getVar 30)) (seqList [
  setVar 37 (eMod (getVar 38) (getVar 29)),setVar 31 (pushNat 0)])

def drawLoop := whileDo (getVar 31) (seqList (refresh :: (testedCode ++ [takeOp])))

def Tested (base : Mem) (s t k start : Nat) (f : Mem) :=
  Fixed base s t k f ∧ reg f 31 = 1 ∧ ∃ j, Prior s t k start j ∧
    Cursor s t (j+1) f ∧ reg f 38 = c80Candidate s t j

def Found (base : Mem) (s t k start : Nat) (f : Mem) :=
  Fixed base s t k f ∧ reg f 31 = 0 ∧ ∃ x n,
    firstBelow (c80Candidate s t) (limit k) start period = some (x,n) ∧
    Cursor s t n f ∧ reg f 37 = x%(256-k)

def DrawInv (base : Mem) (s t k start : Nat) (f : Mem) :=
  Pending base s t k start f ∨ Found base s t k start f

theorem octet_lt (x i : Nat) : octet x i < 256 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 255 < 256)

theorem read_run (e : Env) (p : Position s t b o F) (ho : o < 16)
    (j : Nat) (hj : j < 2) :
    prun e.ctx.calldata (readOp (248-8*j)) (F,[]) =
      some (F,[octet (digest (packet s t (b%2^256))) (2*o+j)]) := by
  have sh : 248 - 8*(2*o+j) =
      (2^256 + (248-8*j) - ((reg F 36 <<< 3)%2^256)) % 2^256 := by
    rw [p.off,Nat.shiftLeft_eq]; omega
  rw [octet, sh, ← p.hash]
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> rfl

theorem test_run (e : Env) :
    Exec e (Ready base s t k start) (Tested base s t k start) (seqList testedCode) := by
  apply C80.start
  intro f ⟨h,flag,b,o,ho,prior,p⟩
  let v := digest (packet s t (b%2^256))
  let x := octet v (2*o)
  let y := octet v (2*o+1)
  let j := 16*b+o
  let z := c80Candidate s t j
  let A := put f 38 x
  let B := put A 39 y
  let D := put B 38 z
  have a : Position s t b o A := p.write x (by decide)
  have u : Position s t b o B := a.write y (by decide)
  have d : Position s t b o D := u.write z (by decide)
  have bx : reg B 38 = x := (other _ _ (by decide)).trans
    (same _ _ (Nat.lt_trans (octet_lt _ _) (by decide)))
  have by' : reg B 39 = y := same _ _ (Nat.lt_trans (octet_lt _ _) (by decide))
  have dz : reg D 38 = z := same _ _ (Nat.lt_trans
    (show z < 2^16 from Nat.mod_lt _ (by decide)) (by decide))
  have df : Fixed base s t k D :=
    ((h.write (i := 38) x (by decide)).write (i := 39) y (by decide)).write z (by decide)
  have fl : reg D 31 = 1 := by
    unfold D B A
    rw [other _ _ (by decide),other _ _ (by decide),other _ _ (by decide),flag]
  unfold testedCode
  refine hoare_cons (assign e f (by decide) x (read_run e p ho 0 (by decide))) ?_
  refine hoare_cons (assign e A (by decide) y (read_run e a ho 1 (by decide))) ?_
  refine hoare_cons (assign e B (by decide) z ?_) ?_
  · have eq : z = combine16 (reg B 38) (reg B 39) := by rw [bx,by']; exact (candidate_eq _ _ _ _ ho).symm
    rw [eq]; rfl
  refine doneWith (assign e D (by decide) (2*(o+1)) ?_) ?_
  · have eq : 2*(o+1) = wadd (reg D 36) 2 := by rw [d.off,wadd_small (by omega)]; omega
    rw [eq]; rfl
  · refine ⟨df.write _ (by decide), (other _ _ (by decide)).trans fl, j, prior, ?_,
      (other _ _ (by decide)).trans dz⟩
    exact ⟨b,o+1,ho,by unfold j; omega,
      (other _ _ (by decide)).trans d.block,(other _ _ (by decide)).trans d.hash,
      same _ _ (by omega)⟩

theorem Prior.begin_draw (s t k start : Nat) : Prior s t k start start :=
  ⟨Nat.le_refl _,fun _ h l => False.elim (Nat.not_lt_of_ge h l)⟩

theorem Prior.reject (q : Prior s t k start j) (h : ¬ c80Candidate s t j < limit k) :
    Prior s t k start (j+1) := by
  refine ⟨by have := q.1; omega,?_⟩
  intro i h1 h2
  by_cases hij : i = j
  · subst i; omega
  · exact q.2 _ h1 (by omega)

/-- A passing comparison followed by the remainder and flag stores records the first hit. -/
theorem found_after_pick (hk : k < 80) (h : Fixed base s t k F)
    (q : Prior s t k start j) (c : Cursor s t (j+1) F) (ok : c80Candidate s t j < limit k) :
    Found base s t k start (put (put F 37 (c80Candidate s t j % (256-k))) 31 0) := by
  have hit := first_hit (s := s) (t := t) (start := start) (bound := limit k) (j := j)
    ⟨q.1,q.2,ok⟩
  let r := c80Candidate s t j % (256-k)
  have hr : r < 256-k := Nat.mod_lt _ (by omega)
  have z : Fixed base s t k (put F 37 r) := h.write _ (by decide)
  have c' : Cursor s t (j+1) (put F 37 r) := c.write _ (by decide)
  exact ⟨z.write _ (by decide),same _ _ (by decide),_,_,hit,c'.write _ (by decide),
    (other _ _ (by decide)).trans (same _ _ (show r < 2^256 by omega))⟩

theorem take_run (e : Env) (hk : k < 80) :
    Exec e (Tested base s t k start) (DrawInv base s t k start) takeOp := by
  refine branch (fun f => wlt (reg f 38) (reg f 30)) (fun _ _ => rfl) ?_ ?_
  · apply C80.start
    intro f ⟨⟨h,_,j,q,c,x⟩,cond⟩
    rw [wlt_eq,ite01_ne_zero,x,h.threshold] at cond
    let r := c80Candidate s t j % (256-k)
    refine hoare_seq (assign e f (by decide) r ?_) ?_
    · have eq : r = if reg f 29 = 0 then 0 else reg f 38 % reg f 29 := by
        rw [h.rem,x,ite_eq_right (by omega)]
      rw [eq]; rfl
    refine doneWith (assign e (put f 37 r) (by decide) 0 rfl) ?_
    exact .inr (found_after_pick hk h q c cond)
  · intro f ⟨h,flag,j,q,c,x⟩ cond
    rw [wlt_eq,ite01_eq_zero,x,h.threshold] at cond
    exact .inl ⟨h,flag,j+1,q.reject cond,c⟩

theorem draw_run (e : Env) (hk : k < 80) :
    Exec e (DrawInv base s t k start) (Found base s t k start) drawLoop := by
  refine loop (fun f => reg f 31) (fun _ _ => rfl) ?_ ?_
  · have p : Exec e (Pending base s t k start) (DrawInv base s t k start)
        (seqList (refresh :: (testedCode ++ [takeOp]))) :=
      hoare_seq (refresh_spec e) (chain (xs := testedCode) (y := takeOp) (ys := [])
        (test_run e) (take_run e hk))
    refine hoare_weaken (imply ?_) (fun _ h => h) (fun _ h => h) p
    rintro f ⟨h,ne⟩
    exact h.resolve_right (fun done => ne done.2.1)
  · intro f h z
    exact h.resolve_left (fun p => by have := p.flag; omega)

end Dreggference.Evm.PikkuFoldSeam.Reference.C80

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.draw_run
