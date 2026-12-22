-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.HiddenRagged

/-! Three received sides and one product per region, all before γ.
The outer check forces at least one wrong triple. A single challenge
then batches that triple into its region's transpose sum. -/

namespace PanZk.Zkvm.HiddenFinals

open Dsig.Crypto.HiddenRun Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open HiddenQuad HiddenRowAlgebra HiddenRagged HiddenAligned WordCompile
set_option autoImplicit false

structure Final (R : Type) where
  q : Region
  a : Lin R
  b : Lin R
  c : Lin R
  gate : Lin R

variable {R : Type} [LawfulField R]

structure Received (env : List R) (f : Final R) (v : Triple R) : Prop where
  a : Val env f.a v.a
  b : Val env f.b v.b
  c : Val env f.c v.c
  gate : Val env f.gate v.gate

theorem Received.ext {env : List R} {f : Final R} {v : Triple R} (h : Received env f v) (e : List R) :
    Received (env ++ e) f v := ⟨h.a.ext e,h.b.ext e,h.c.ext e,h.gate.ext e⟩

def Ready (env : List R) (fs : List (Final R)) := ∀ f ∈ fs, ∃ v, Received env f v

def wires (q : Region) (n : Nat) : Final R :=
  ⟨q,Lin.at' n,Lin.at' (n+1),Lin.at' (n+2),(Lin.at' (n+3)).plus (Lin.at' (n+2))⟩

def finals : List Region → Nat → (Nat → List (Final R) → VProg R (List R)) → VProg R (List R)
  | [], n, k => k n []
  | q::qs, n, k => recvs 3 (.mul (Lin.at' n) (Lin.at' (n+1))
      (finals qs (n+4) fun j l => k j (wires q n :: l)))

def outer (τ r : List R) (α : R) : List (Final R) → Lin R
  | [] => Lin.const zero
  | f::fs => (f.gate.smul (mul (mle (eqTab τ) r) (suffix f.q r))).plus ((outer τ r α fs).smul α)

def claims (r : List R) (f : Final R) : List (BClaim R) :=
  [⟨weight f.q WordAndRow.a r, f.a.plus (Lin.const (constant f.q WordAndRow.a r))⟩,
   ⟨weight f.q WordAndRow.b r, f.b.plus (Lin.const (constant f.q WordAndRow.b r))⟩,
   ⟨weight f.q WordAndRow.c r, f.c.plus (Lin.const (constant f.q WordAndRow.c r))⟩]

def adjusted (r : List R) (q : Region) (v : Triple R) : List R :=
  [add v.a (constant q WordAndRow.a r),add v.b (constant q WordAndRow.b r),add v.c (constant q WordAndRow.c r)]

def inner (nv : Nat) (r : List R) (γ : R) (f : Final R) : Dot R :=
  ⟨f.q.h.stride,bTarget γ (claims r f),bWeight γ (claims r f),hostPt nv f.q.h (lanePoint f.q r)⟩

theorem Received.claims_val {env : List R} {f : Final R} {v : Triple R} (h : Received env f v) (r : List R) :
    ClaimVals env (claims r f) (adjusted r f.q v) :=
  .cons (h.a.plus (Val.const _ _)) (.cons (h.b.plus (Val.const _ _)) (.cons (h.c.plus (Val.const _ _)) .nil))

theorem outer_val (nv : Nat) (W : Nat → Nat) (τ r : List R) (α : R) (env : List R) :
    ∀ fs : List (Final R), (∀ f ∈ fs, Received env f (truth nv W f.q r)) →
    Val env (outer τ r α fs) (Dsig.Spine.rlc α ((fs.map Final.q).map (answer nv W τ r)))
  | [], _ => Val.const env _
  | f::fs, h => ((h f List.mem_cons_self).gate.smul _).plus
      ((outer_val nv W τ r α env fs fun g hg => h g (List.mem_cons_of_mem _ hg)).smul α)

theorem different (h2 : Char2 R) (nv : Nat) (W : Nat → Nat) (r : List R) (f : Final R)
    (hr : f.q.v ≤ r.length) (u : Triple R) (ne : u ≠ truth nv W f.q r) :
    adjusted r f.q u ≠ (claims r f).map fun c =>
      sumTo (fun x => mul (c.w x) (folded nv W f.q r x)) (2^f.q.h.stride) := by
  intro eq
  simp only [adjusted,claims,List.map_cons,List.map_nil,List.cons.injEq,and_true] at eq
  obtain ⟨a,b,c⟩ := eq
  apply ne
  cases u
  unfold HiddenRowAlgebra.truth
  congr 1
  all_goals rw [transpose h2 nv W _ _ _ hr]
  all_goals first | rw [← a] | rw [← b] | rw [← c]
  all_goals rw [add_comm _ (add _ _), add_assoc, add_self_char2 h2, add_zero]

variable [DecidableEq R] {Q : List R → R → Bool} {S : List R} {msg : Nat → List R → R}

theorem finals_bound (qs : List Region) (i : Nat) (dr env : List R)
    (k : Nat → List (Final R) → VProg R (List R)) {n X : Nat}
    (h : ∀ ext fs j, fs.map Final.q = qs → Ready (env ++ ext) fs →
      Bound Q msg S (k (env ++ ext).length fs) j dr (env ++ ext) n X) :
    Bound Q msg S (finals qs env.length k) i dr env n X := by
  induction qs generalizing i env k with
  | nil =>
    have := h [] [] i rfl (by simp [Ready])
    simpa [finals] using this
  | cons q qs ih =>
    let m := fun j => msg (i+j) dr
    let ms := (List.range 3).map m
    let prod := mul (m 0) (m 1)
    have va := Val.block env 3 m (j := 0) (by decide)
    have vb := Val.block env 3 m (j := 1) (by decide)
    have vc := Val.block env 3 m (j := 2) (by decide)
    have vl : (env ++ ms).length = env.length + 3 := by simp [ms]
    have vp : Val (env ++ ms ++ [prod]) (Lin.at' (env.length + 3)) prod := by
      rw [← vl]
      simpa [List.getD_eq_getElem?_getD] using
        (Val.at (env := env ++ ms ++ [prod]) (i := (env ++ ms).length) (by simp))
    have vf : Received (env ++ ms ++ [prod]) (wires q env.length) ⟨m 0,m 1,m 2⟩ :=
      ⟨va.ext _,vb.ext _,vc.ext _,vp.plus (vc.ext _)⟩
    rw [finals]
    refine Bound.recvs (Bound.mul ?_)
    rw [Nat.add_zero] at va
    rw [va.here,vb.here]
    have len : env.length + 4 = (env ++ ms ++ [prod]).length := by rw [List.length_append,vl]; simp
    rw [len]
    apply ih
    intro ext fs j he ready
    have e := h (ms ++ [prod] ++ ext) (wires q env.length :: fs) j (by rw [List.map_cons,he]; rfl)
    rw [← List.append_assoc, ← List.append_assoc] at e
    apply e
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨_,vf.ext _⟩
    · exact ready f hf

def tailProg (nv : Nat) (τ r : List R) (α : R) (red : Lin R) (n : Nat) (fs : List (Final R)) :
    VProg R (List R) :=
  .coin fun γ => .check (red.plus (outer τ r α fs)) (dots (fs.map (inner nv r γ)) n)

def innerN (qs : List Region) := (qs.map fun q => q.h.stride).sum

theorem tail_bound (h2 : Char2 R) (hS : S.Nodup) (nv : Nat) (W : Nat → Nat)
    (hq : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e)
    (τ r : List R) (α : R) (i : Nat) (dr env : List R) (fs : List (Final R)) (ready : Ready env fs)
    (hr : height (fs.map Final.q) ≤ r.length)
    {red : Lin R} {c : R} (v : Val env red c)
    (bad : c ≠ Dsig.Spine.rlc α ((fs.map Final.q).map (answer nv W τ r))) :
    Bound Q msg S (tailProg nv τ r α red env.length fs) i dr env (1 + innerN (fs.map Final.q))
      (2 + width (fs.map Final.q) * 2) := by
  by_cases eq : ∀ f ∈ fs, Received env f (truth nv W f.q r)
  · have z := (v.plus (outer_val nv W τ r α env fs eq)).here
    have ne : add c (Dsig.Spine.rlc α ((fs.map Final.q).map (answer nv W τ r))) ≠ zero :=
      fun e => bad (HiddenAdjacent.eq_of_add_char2 h2 e)
    apply Bound.refused
    intro us
    simp only [tailProg,clear,z,decide_eq_false ne,Bool.false_and]
  obtain ⟨f,hf,no⟩ : ∃ f ∈ fs, ¬ Received env f (truth nv W f.q r) := by
    exact Classical.byContradiction fun h => eq fun f hf => Classical.byContradiction fun he => h ⟨f,hf,he⟩
  have lt := Nat.le_trans (fits (List.mem_map.mpr ⟨f,hf,rfl⟩ : f.q ∈ fs.map Final.q)).1 hr
  obtain ⟨u,hu⟩ := ready f hf
  have ne := different h2 nv W r f lt u (fun e => no (e ▸ hu))
  refine Bound.coin _ (Dsig.Spine.batch_bad_challenges_le _ _
    (by rfl) ne S hS) fun γ _ hγ => Bound.check fun _ => ?_
  have cnt : innerN (fs.map Final.q) = draws (fs.map (inner nv r γ)) := by
    simp only [innerN,draws,List.map_map]; rfl
  rw [cnt]
  refine force h2 hS _ _ ?_ _ _ _ ?_ ?_
  · intro d hd
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hd
    exact Nat.mul_le_mul_right _ (fits (List.mem_map.mpr ⟨g,hg,rfl⟩ : g.q ∈ fs.map Final.q)).2
  · intro d hd
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hd
    obtain ⟨v,hv⟩ := ready g hg
    exact ⟨_,bTarget_val γ (hv.claims_val r)⟩
  · refine ⟨_,List.mem_map.mpr ⟨f,hf,rfl⟩,_,folded nv W f.q r,⟨bTarget_val γ (hu.claims_val r),?_⟩,?_⟩
    · intro x hx e he
      exact (hostPt_mle nv f.q.h _ (lane_len lt) hx).symm.trans (hq _ _ he)
    · change _ ≠ sumTo (fun x => mul (bWeight γ (claims r f) x) _) _
      rw [bWeight_sum]
      exact Ne.symm (of_decide_eq_false hγ)

#assert_std_axioms Received.ext Received.claims_val outer_val different finals_bound tail_bound
end PanZk.Zkvm.HiddenFinals
