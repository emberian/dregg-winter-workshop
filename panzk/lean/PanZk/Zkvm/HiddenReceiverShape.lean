-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.HiddenWordRows
import PanZk.Zkvm.HiddenWiring
import Dsig.Crypto.HiddenRunView

/-! The two hidden_shape counts, independently of all challenges and
messages. These are bank-slot counts before adding the product masks. -/

namespace PanZk.Zkvm.HiddenReceiverShape
open Dsig.Crypto.HiddenRun Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open HiddenQuad HiddenWordRows HiddenWiring HiddenRowAlgebra HiddenRagged HiddenFinals
open Dsig.Verifier.WiringSpec (Wiring)
open Dsig.Verifier.WiringCover (Layout)

set_option autoImplicit false
variable {R : Type}

theorem recv_shape {k : VProg R (List R)} {m p : Nat} (h : Shaped k m p) (n : Nat) :
    Shaped (recvs n k) (n+m) p := by
  induction n with
  | zero => simpa [recvs] using h
  | succ n ih => exact ⟨n+m,by omega,ih⟩

theorem coins_shape {m p : Nat} (n : Nat) (k : List R → VProg R (List R))
    (h : ∀ r, Shaped (k r) m p) : Shaped (coins n k) m p := by
  induction n generalizing k with
  | zero => exact h []
  | succ n ih => exact fun x => ih _ (fun r => h (x::r))

variable [LawfulField R]

theorem quad_shape {m p : Nat} (v n : Nat) (f : Lin R) (pt : List R)
    (k : Nat → List R → Lin R → VProg R (List R)) (h : ∀ i x g, Shaped (k i x g) m p) :
    Shaped (quad v n f pt k) (2*v+m) p := by
  induction v generalizing n f pt with
  | zero => simpa [quad] using h n pt f
  | succ v ih =>
    rw [quad,show 2*(v+1)+m = 2+(2*v+m) by omega]
    apply recv_shape
    rw [Shaped]
    exact fun _ => ih _ _ _

theorem dots_shape (ds : List (Dot R)) (n : Nat) :
    Shaped (dots ds n) (2*draws ds + ds.length) 0 := by
  induction ds generalizing n with
  | nil => exact ⟨rfl,rfl⟩
  | cons d ds ih =>
    rw [dots,show 2*draws (d::ds) + (d::ds).length = 2*d.n + (2*draws ds + ds.length + 1) by
      simp only [draws,List.map_cons,List.sum_cons,List.length_cons]; omega]
    apply quad_shape
    exact fun _ _ _ => ⟨_,rfl,ih _⟩

theorem rounds_shape {m p : Nat} (node : Nat → R) (d v n : Nat) (f : Lin R) (pt : List R)
    (k : Nat → List R → Lin R → VProg R (List R)) (h : ∀ i x g, Shaped (k i x g) m p) :
    Shaped (rounds node d v n f pt k) (d*v+m) p := by
  induction v generalizing n f pt with
  | zero => simpa [rounds] using h n pt f
  | succ v ih =>
    rw [rounds,show d*(v+1)+m = d+(d*v+m) by rw [Nat.mul_succ]; omega]
    apply recv_shape
    rw [Shaped]
    exact fun _ => ih _ _ _

theorem finals_shape {m : Nat} (qs : List Region) (n : Nat)
    (k : Nat → List (Final R) → VProg R (List R))
    (h : ∀ i fs, fs.map Final.q = qs → Shaped (k i fs) m 0) :
    Shaped (finals qs n k) (3*qs.length+m) qs.length := by
  induction qs generalizing n k with
  | nil => simpa [HiddenFinals.finals] using h n [] rfl
  | cons q qs ih =>
    rw [HiddenFinals.finals,List.length_cons,show 3*(qs.length+1)+m = 3+(3*qs.length+m) by omega]
    apply recv_shape
    refine ⟨qs.length,rfl,ih _ _ ?_⟩
    intro i fs e
    apply h
    rw [List.map_cons,e]; rfl

theorem opens_shape (nv : Nat) (r x : List R) (fs : List (Final R)) (j : Nat) :
    Shaped (opens nv r x fs j) 0 0 := by
  induction fs generalizing j with
  | nil => exact ⟨rfl,rfl⟩
  | cons f fs ih => exact ih _

theorem inner_shape (nv : Nat) (r : List R) (γ : R) (n : Nat) (fs : List (Final R)) :
    Shaped (inner nv r γ n fs) (2*width (fs.map Final.q) + fs.length) 0 := by
  apply quad_shape
  intro j x g
  exact recv_shape (m := 0) (show Shaped (.check _ (opens nv r x fs j)) 0 0 from opens_shape nv r x fs j) _

/-- `RaggedSimdWordAndCo::hidden_shape`: three an outer round, three finals and
one value a region, two a round of the one inner sum-check. -/
def rowSends (qs : List Region) := 3*height qs + (3*qs.length + (2*width qs + qs.length))

theorem wordRows_shape (node : Nat → R) (nv : Nat) (qs : List Region) :
    Shaped (wordRowsProg node nv qs) (rowSends qs) qs.length := by
  apply coins_shape
  intro τ
  rw [Shaped]
  intro α
  apply rounds_shape
  intro i r g
  apply finals_shape
  intro j fs e
  unfold tailProg
  rw [Shaped]
  intro γ
  rw [Shaped,← e]
  simpa only [List.length_map] using inner_shape nv r γ j fs

def wireSends (w : Wiring) (l : Layout) :=
  let n := (w.blocks l).length
  n + (2*((List.range n).map fun i => (part w l i).2).sum + n)

theorem wiring_shape (w : Wiring) (l : Layout) :
    Shaped (wiringProg w l : VProg R (List R)) (wireSends w l) 0 := by
  apply coins_shape
  intro r
  apply recv_shape
  rw [Shaped]
  simpa only [bs,draws,List.length_map,List.length_range,List.map_map,Function.comp_def,block] using
    dots_shape (bs w l r) (w.blocks l).length

#assert_std_axioms recv_shape coins_shape quad_shape dots_shape opens_shape inner_shape rounds_shape finals_shape wordRows_shape wiring_shape
end PanZk.Zkvm.HiddenReceiverShape
