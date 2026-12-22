-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldSamplePacket

/-! The C80 byte cursor is allowed to rest just past the last u16. Refill is delayed until the next draw. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


def High (F G : Mem) := ∀ a, permBase ≤ a → G a = F a

theorem high_put (F : Mem) {i : Nat} (x : Nat) (h : i < 48) : High F (put F i x) := by
  intro a ha
  unfold permBase at ha
  exact upd_apart _ _ _ (.inr (by rw [word_length]; omega))

theorem High.trans {F G H : Mem} (a : High F G) (b : High G H) : High F H :=
  fun j h => (b j h).trans (a j h)

theorem High.val_eq {F G : Mem} (h : High F G) (a : Nat) (ha : permBase ≤ a) :
    val G a = val F a := val_congr fun k hk _ => h _ (by omega)

structure Fixed (base : Mem) (s t k : Nat) (F : Mem) : Prop where
  index : reg F 28 = k
  rem : reg F 29 = 256-k
  threshold : reg F 30 = limit k
  seed : reg F 32 = s
  nonce : reg F 33 = t
  table : High base F

structure Position (s t b o : Nat) (F : Mem) : Prop where
  block : reg F 34 = b % 2^256
  hash : reg F 35 = digest (packet s t (b % 2^256))
  off : reg F 36 = 2*o

def Cursor (s t j : Nat) (F : Mem) :=
  ∃ b o, o ≤ 16 ∧ j = 16*b+o ∧ Position s t b o F

def Prior (s t k start j : Nat) := start ≤ j ∧
  ∀ i, start ≤ i → i < j → limit k ≤ c80Candidate s t i

structure Pending (base : Mem) (s t k start : Nat) (F : Mem) : Prop extends Fixed base s t k F where
  flag : reg F 31 = 1
  pos : ∃ j, Prior s t k start j ∧ Cursor s t j F

def Ready (base : Mem) (s t k start : Nat) (F : Mem) :=
  Fixed base s t k F ∧ reg F 31 = 1 ∧ ∃ b o, o < 16 ∧
  Prior s t k start (16*b+o) ∧ Position s t b o F

variable {e : Env} {base F G : Mem} {s t k j start b o : Nat}

theorem Fixed.write (h : Fixed base s t k F) {i : Nat} (x : Nat)
    (hi : i = 31 ∨ 34 ≤ i ∧ i < 48) : Fixed base s t k (put F i x) :=
  ⟨(other _ _ (by omega)).trans h.index,(other _ _ (by omega)).trans h.rem,
    (other _ _ (by omega)).trans h.threshold,(other _ _ (by omega)).trans h.seed,
    (other _ _ (by omega)).trans h.nonce,h.table.trans (high_put _ _ (by omega))⟩

theorem Fixed.hashed (h : Fixed base s t k F) {m : Bytes} (g : Hashed F G m) :
    Fixed base s t k G :=
  ⟨(g.low _ (by decide) (by decide)).trans h.index,
    (g.low _ (by decide) (by decide)).trans h.rem,
    (g.low _ (by decide) (by decide)).trans h.threshold,
    (g.low _ (by decide) (by decide)).trans h.seed,
    (g.low _ (by decide) (by decide)).trans h.nonce,h.table.trans g.high⟩

theorem Position.write (h : Position s t b o F) {i : Nat} (x : Nat)
    (hi : i < 34 ∨ 36 < i) : Position s t b o (put F i x) :=
  ⟨(other _ _ (by omega)).trans h.block,(other _ _ (by omega)).trans h.hash,
    (other _ _ (by omega)).trans h.off⟩

theorem Cursor.write (h : Cursor s t j F) {i : Nat} (x : Nat)
    (hi : i < 34 ∨ 36 < i) : Cursor s t j (put F i x) := by
  obtain ⟨b,o,ho,e,p⟩ := h
  exact ⟨b,o,ho,e,p.write x hi⟩

def refresh := whenDo (eGt (eAdd (getVar 36) (pushNat 2)) (pushNat 32))
  (seqList [setVar 34 (eAdd (getVar 34) (pushNat 1)),blockCode,setVar 36 (pushNat 0)])

private theorem refill (e : Env) (h : Fixed base s t k F) (flag : reg F 31 = 1)
    (p : Position s t b 16 F) (q : Prior s t k start (16*b+16)) :
    From e F (Ready base s t k start)
      (seqList [setVar 34 (eAdd (getVar 34) (pushNat 1)),blockCode,setVar 36 (pushNat 0)]) := by
  let x := (b+1) % 2^256
  let A := put F 34 x
  have ha : Fixed base s t k A := h.write x (by decide)
  have e34 : reg A 34 = x := same _ _ (Nat.mod_lt _ (by decide))
  have e31 : reg A 31 = 1 := (other _ _ (by decide)).trans flag
  refine hoare_cons (assign e F (by decide) x ?_) ?_
  · have r : x = wadd (reg F 34) 1 := by rw [p.block]; unfold x wadd; omega
    rw [r]; rfl
  refine hoare_cons (block_run e A ha.seed ha.nonce e34) ?_
  apply C80.start
  intro G hg
  have hf := ha.hashed hg
  refine doneWith (assign e G (by decide) 0 rfl) ?_
  refine ⟨hf.write _ (by decide), (other _ _ (by decide)).trans
    ((hg.low _ (by decide) (by decide)).trans e31), b+1,0,by decide,?_,?_⟩
  · rw [show 16*(b+1)+0 = 16*b+16 by omega]; exact q
  · exact ⟨(other _ _ (by decide)).trans ((hg.low _ (by decide) (by decide)).trans e34),
        (other _ _ (by decide)).trans hg.hash,same _ _ (by decide)⟩

theorem refresh_spec (e : Env) :
    Exec e (Pending base s t k start) (Ready base s t k start) refresh := by
  refine branch (fun f => wgt (wadd (reg f 36) 2) 32) (fun _ _ => rfl) ?_ ?_
  · apply C80.start
    intro f ⟨h,hc⟩
    obtain ⟨j,q,b,o,ho,rfl,p⟩ := h.pos
    rw [wgt_eq,ite01_ne_zero,p.off,wadd_small (by omega)] at hc
    have eo : o = 16 := by omega
    subst o
    exact refill e h.toFixed h.flag p q
  · intro f h hc
    obtain ⟨j,q,b,o,ho,rfl,p⟩ := h.pos
    rw [wgt_eq,ite01_eq_zero,p.off,wadd_small (by omega)] at hc
    exact ⟨h.toFixed,h.flag,b,o,by omega,q,p⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.C80

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.refresh_spec
