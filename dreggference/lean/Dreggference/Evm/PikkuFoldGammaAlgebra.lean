-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldMulArgs

/-! Successive extension challenges are consecutive groups in the same 64-draw reference array. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {s : FsTranscript} {i j l m n : Nat} {a b : Vec} {cd : Bytes} {k : Nat}

theorem collect_join (h : collect s i m = some (a,j)) (g : collect s j n = some (b,l)) :
    collect s i (m+n) = some (a++b,l) := by
  induction n generalizing b l with
  | zero =>
    rw [collect_zero] at g
    cases g
    simpa using h
  | succ n ih =>
    have step : collect s j (n+1) = (collect s j n >>= fun q => record q <$> picked s q.2) := by
      unfold collect
      rw [List.range_succ,List.foldlM_append]
      simp
    rw [step] at g
    cases eq : collect s j n with
    | none => simp [eq] at g
    | some p =>
      obtain ⟨v,u⟩ := p
      cases draw : picked s u with
      | none => simp [eq,draw] at g
      | some r =>
        obtain ⟨x,y⟩ := r
        rw [eq] at g
        change (record (v,u) <$> picked s u) = some (b,l) at g
        rw [draw] at g
        change some (v.push x,y) = some (b,l) at g
        rw [Option.some.injEq,Prod.mk.injEq] at g
        obtain ⟨rfl,rfl⟩ := g
        rw [← Nat.add_assoc,Array.append_push]
        exact collect_step (ih eq) draw

theorem join_small (ha : Small a) (hb : Small b) : Small (a++b) := by
  intro j
  unfold get
  rw [Array.getElem?_append]
  split
  · exact ha _
  · exact hb _

def gammaK (a : Vec) (t : Nat) := tab 8 fun j => get a (8*t+j)
def gammaTerm (cd : Bytes) (k : Nat) (a : Vec) (t : Nat) :=
  Reference.mul (gammaK a t) (msgK cd k t)
def gammaSum (cd : Bytes) (k : Nat) (a : Vec) (n : Nat) :=
  sumK n (gammaTerm cd k a)

theorem gamma_small (ha : Small a) (i : Nat) : Small (gammaK a i) :=
  small_tab _ (fun _ _ => ha _)

theorem sum_step (n : Nat) (f : Nat → Vec) :
    sumK (n+1) f = Reference.add (sumK n f) (f n) := by
  simp only [sumK,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem sum_small (n : Nat) (f : Nat → Vec) : Small (sumK n f) := by
  cases n with
  | zero => exact small_tab _ (fun i _ => by decide)
  | succ n => rw [sum_step];exact add_small _ _

theorem group_old (h : 8*(i+1) ≤ a.size) (b : Vec) : gammaK (a++b) i = gammaK a i := by
  unfold gammaK tab
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  unfold get
  rw [Array.getElem?_append,ite_eq_left (by omega)]

theorem group_new (h : a.size = 8*i) (g : b.size = 8) : gammaK (a++b) i = b := by
  apply Array.ext
  · simp [gammaK,tab,g]
  · intro j h1 h2
    have lt : j < 8 := by omega
    have eq := tab_get 8 j (fun k => get (a++b) (8*i+k)) lt
    change get (gammaK (a++b) i) j = _ at eq
    unfold get at eq
    rw [Array.getElem?_eq_getElem h1,Option.getD_some,Array.getElem?_append,
      ite_eq_right (by omega),show 8*i+j-a.size = j by omega,Array.getElem?_eq_getElem h2,
      Option.getD_some] at eq
    exact eq

theorem sumK_congr (f g : Nat → Vec) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sumK n f = sumK n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_step,sum_step,ih (fun i hi => h _ (by omega)),h n (by omega)]

theorem sum_old (h : 8*n ≤ a.size) (cd : Bytes) (k : Nat) (b : Vec) :
    gammaSum cd k (a++b) n = gammaSum cd k a n := by
  apply sumK_congr
  intro j hj
  unfold gammaTerm
  rw [group_old (i := j) (by omega)]

theorem sum_new (h : a.size = 8*n) (g : b.size = 8) (cd : Bytes) (k : Nat) :
    gammaSum cd k (a++b) (n+1) =
      Reference.add (gammaSum cd k a n) (Reference.mul b (msgK cd k n)) := by
  rw [gammaSum,sum_step]
  have e := sum_old (a := a) (n := n) (by omega) cd k b
  rw [gammaSum] at e
  rw [e,gammaTerm,group_new h g]

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.collect_join
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.group_new
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.sum_new
