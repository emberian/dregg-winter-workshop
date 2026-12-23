-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.HiddenBatch
import Dsig.Spine.IntMulSound
import Dsig.Piop.TwistChar2
import Dsig.Tactics.StdAxioms

/-! Coefficient-pair rounds shared by the ragged transpose and the wiring.
Each message is (c₀,c₂). Recover c₁ from the current claim in characteristic two.
A dot product concludes with one value, its public weight check and an opening.
Checks can be emitted immediately since they allocate no wires and draw no coins. -/

namespace PanZk.Zkvm.HiddenQuad
open Dsig.Crypto.HiddenRun Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.IntMulSound (scRunC scStratC scRun_stratC roundCoeffs)
set_option autoImplicit false

variable {R : Type} [LawfulField R]

def step (c : Lin R) (n : Nat) (r : R) : Lin R :=
  (Lin.at' n).plus (((c.plus (Lin.at' (n+1))).plus ((Lin.at' (n+1)).smul r)).smul r)

def quad : Nat → Nat → Lin R → List R →
    (Nat → List R → Lin R → VProg R (List R)) → VProg R (List R)
  | 0, n, f, pt, k => k n pt f
  | v+1, n, f, pt, k => recvs 2 (.coin fun r => quad v (n+2) (step f n r) (pt ++ [r]) k)

theorem step_val (h2 : Char2 R) {env : List R} {c : R} {f : Lin R} (h : Val env f c) (m : Nat → R) (r : R) :
    let ms := (List.range 2).map m
    Val (env ++ ms) (step f env.length r) (UniPoly.eval ⟨roundCoeffs 2 c ms⟩ r) := by
  intro ms
  have h0 := Val.block env 2 m (j := 0) (by decide)
  have h1 := Val.block env 2 m (j := 1) (by decide)
  have v := h0.plus (((h.ext ms).plus h1).plus (h1.smul r) |>.smul r)
  change Val _ _ (add (m 0) (mul r (add (sub (sub (sub c (m 0)) (m 0)) (m 1))
    (mul r (add (m 1) (mul r zero))))))
  rw [LawfulCommRing.mul_zero, add_zero, sub_char2 h2, sub_char2 h2, sub_char2 h2,
    add_assoc c (m 0), add_self_char2 h2, add_zero]
  exact v

variable [DecidableEq R] {Q : List R → R → Bool} {msg : Nat → List R → R} {S : List R}

theorem clear_quad (Q : List R → R → Bool) (msg : Nat → List R → R) (h2 : Char2 R)
    (k : Nat → List R → Lin R → VProg R (List R)) (i : Nat) (dr : List R) :
    ∀ (ρ p env : List R) (f : Lin R) (c : R), Val env f c →
    ∃ ext g, Val (env ++ ext) g (scRunC (roundStrat msg 2 i dr) 2 p c ρ) ∧
    ∀ rest, clear Q msg (quad ρ.length env.length f p k) (i + 2*p.length) (dr ++ p) env (ρ ++ rest) =
      clear Q msg (k (env ++ ext).length (p ++ ρ) g) (i + 2*(p ++ ρ).length)
        (dr ++ (p ++ ρ)) (env ++ ext) rest
  | [], p, env, f, c, h => ⟨[], f, by simpa [scRunC] using h, fun _ => by simp [quad]⟩
  | r::ρ, p, env, f, c, h => by
    let m := fun j => msg (i + 2*p.length + j) (dr ++ p)
    let ms := (List.range 2).map m
    have hl : (env ++ ms).length = env.length + 2 := by simp [ms]
    obtain ⟨ext,g,hg,e⟩ := clear_quad Q msg h2 k i dr ρ (p ++ [r]) (env ++ ms) _ _ (step_val h2 h m r)
    refine ⟨ms ++ ext,g,?_,fun rest => ?_⟩
    · rw [← List.append_assoc,scRunC]
      exact hg
    · show clear Q msg (recvs 2 (.coin _)) _ _ _ _ = _
      rw [clear_recvs]
      change clear Q msg (quad ρ.length (env.length+2) (step f env.length r) (p ++ [r]) k)
        (i + 2*p.length + 2) (dr ++ p ++ [r]) (env ++ ms) (ρ ++ rest) = _
      have e' := e rest
      rw [hl] at e'
      rw [show i + 2*p.length + 2 = i + 2*(p ++ [r]).length by simp; omega, List.append_assoc dr, e']
      simp only [List.append_assoc, List.singleton_append]

/-- **A coefficient-pair sum-check on a false claim.** If the running claim is
not the cube sum of `ts`, the prover gains at most `2 v / |S|` before the
continuation starts from a reduced claim that is not the value of `ts` at the
point. -/
theorem quad_bound (h2 : Char2 R) (hS : S.Nodup) {v : Nat} {k : Nat → List R → Lin R → VProg R (List R)}
    {i : Nat} {dr env : List R} {f : Lin R} {c : R} (hf : Val env f c)
    (ts : List (Term R)) (hv : TermsValid ts) (hd : ∀ t ∈ ts, ∀ i, termDeg t i ≤ 2)
    (bad : c ≠ cubeSum ts v) {n X : Nat}
    (h : ∀ ρ ∈ tuples S v, ∀ ext g c', Val (env ++ ext) g c' → c' ≠ evalMle ts ρ →
      Bound Q msg S (k (env ++ ext).length ρ g) (i + 2*v) (dr ++ ρ) (env ++ ext) n X) :
    Bound Q msg S (quad v env.length f [] k) i dr env (v + n) (v*2 + X) := by
  let P := fun p (_ : Nat) => roundStrat msg 2 i dr p
  have sc := sumcheck_sound_terms S hS v ts hv (fun _ => 2) hd (fun p => ⟨scStratC P 0 2 c p 0⟩) c bad
  rw [degSum_const _ 2 v 0 (fun _ _ => rfl)] at sc
  refine count_compose S v n _ X _ _ sc fun ρ hρ ha => ?_
  obtain ⟨ext,g,hg,e⟩ := clear_quad Q msg h2 k i dr ρ [] env _ _ hf
  have hl := tuples_length S _ ρ hρ
  rw [scRun_stratC P 0 2 (by decide) c ρ [] c rfl] at ha
  have ne : scRunC (fun p => P p 0) 2 [] c ρ ≠ evalMle ts ρ := fun he => by simp [he] at ha
  refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ fun u _ hu => ?_)) (h ρ hρ ext g _ hg ne)
  specialize e u
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.append_nil, List.nil_append, hl] at e
  rwa [e] at hu

/-- One coefficient-pair reduction. The continuation first receives the
segment value and then checks the terminal product. -/
structure Dot (R : Type) where
  n : Nat
  f : Lin R
  w : Nat → R
  pt : List R → List R

def dots : List (Dot R) → Nat → VProg R (List R)
  | [], _ => .done
  | d::ds, n => quad d.n n d.f [] fun j x g =>
    .recv (.check (g.plus ((Lin.at' j).smul (mle d.w x)))
      (.claim (d.pt x) (Lin.at' j) (dots ds (j+1))))

def draws (ds : List (Dot R)) := (ds.map (·.n)).sum

/-- Separate semantic tables for each dot. Kept outside the program. -/
structure Realizes (Q : List R → R → Bool) (env : List R) (d : Dot R) (v : R) (t : Nat → R) : Prop where
  val : Val env d.f v
  opens : ∀ x : List R, x.length = d.n → ∀ e, Q (d.pt x) e = true → mle t x = e

def Stable (env : List R) (ds : List (Dot R)) := ∀ d ∈ ds, ∃ v, Val env d.f v

def Wrong (Q : List R → R → Bool) (env : List R) (ds : List (Dot R)) : Prop :=
  ∃ d ∈ ds, ∃ v t, Realizes Q env d v t ∧ v ≠ sumTo (fun x => mul (d.w x) (t x)) (2^d.n)

theorem force (h2 : Char2 R) (hS : S.Nodup) (ds : List (Dot R)) (X : Nat)
    (cap : ∀ d ∈ ds, d.n * 2 ≤ X) (i : Nat) (dr env : List R) (stable : Stable env ds)
    (wrong : Wrong Q env ds) : Bound Q msg S (dots ds env.length) i dr env (draws ds) X := by
  induction ds generalizing i dr env with
  | nil => obtain ⟨_,h,_⟩ := wrong; cases h
  | cons d ds ih =>
    obtain ⟨v,hv⟩ := stable d List.mem_cons_self
    let k := fun (j : Nat) (x : List R) (g : Lin R) =>
      VProg.recv (.check (g.plus ((Lin.at' j).smul (mle d.w x))) (.claim (d.pt x) (Lin.at' j) (dots ds (j+1))))
    have reduce (ρ : List R) (hρ : ρ ∈ tuples S d.n) := clear_quad Q msg h2 k i dr ρ [] env _ _ hv
    change Bound Q msg S (quad d.n env.length d.f [] k) i dr env (d.n + draws ds) X
    obtain ⟨b,hb,c,t,hh,bad⟩ := wrong
    rcases List.mem_cons.mp hb with rfl | hb
    · have eq := hv.here.symm.trans hh.val.here
      subst c
      let P := fun p (_ : Nat) => roundStrat msg 2 i dr p
      have sc := sumcheck_sound_terms S hS b.n (batchTerms b.w t) (batchTerms_valid _ _) (fun _ => 2)
        (batchTerms_deg _ _) (fun p => ⟨scStratC P 0 2 v p 0⟩) v (by rw [batchTerms_cube]; exact bad)
      rw [degSum_const _ 2 b.n 0 (fun _ _ => rfl)] at sc
      refine Nat.le_trans (count_compose S b.n (draws ds) _ 0 _ _ sc ?_)
        (Nat.mul_le_mul_right _ (by rw [Nat.add_zero]; exact cap _ List.mem_cons_self))
      intro ρ hρ ha
      obtain ⟨ext,g,hg,e⟩ := reduce ρ hρ
      have hl := tuples_length S _ ρ hρ
      rw [scRun_stratC P 0 2 (by decide) v ρ [] v rfl, batchTerms_mle] at ha
      rw [List.filter_eq_nil_iff.mpr (fun u _ hu => ?_)]
      · simp
      specialize e u
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.append_nil, List.nil_append, hl] at e
      rw [e] at hu
      let y := msg (i + 2*b.n) (dr ++ ρ)
      have hy : Val (env ++ ext ++ [y]) (Lin.at' (env ++ ext).length) y := by
        simpa [List.getD_eq_getElem?_getD] using
          (Val.at (env := env ++ ext ++ [y]) (i := (env ++ ext).length) (by simp))
      simp only [k, clear, Bool.and_eq_true, decide_eq_true_iff] at hu
      have ck := ((hg.ext [y]).plus (hy.smul (mle b.w ρ))).here
      have hq := hh.opens ρ hl y (by rw [← hy.here]; exact hu.2.1)
      have z := ck.symm.trans hu.1
      have h : scRunC (fun p => P p 0) 2 [] v ρ = mul (mle b.w ρ) (mle t ρ) := by
        rw [hq, ← zero_add (mul _ y), ← z, add_assoc, add_self_char2 h2, add_zero]
      simp [h] at ha
    · refine Nat.le_trans (count_compose S d.n (draws ds) 0 X (fun _ => false) _
        (by rw [List.filter_eq_nil_iff.mpr (fun _ _ => by decide)]; simp) ?_) (by simp)
      intro ρ hρ _
      obtain ⟨ext,g,hg,e⟩ := reduce ρ hρ
      have hl := tuples_length S _ ρ hρ
      let y := msg (i + 2*d.n) (dr ++ ρ)
      have next := ih (fun a ha => cap a (List.mem_cons_of_mem _ ha)) (i + 2*d.n + 1)
        (dr ++ ρ) (env ++ ext ++ [y]) (fun a ha => by
          obtain ⟨z,hz⟩ := stable a (List.mem_cons_of_mem _ ha)
          exact ⟨z,(hz.ext _).ext _⟩) ⟨b,hb,c,t,⟨(hh.val.ext _).ext _,hh.opens⟩,bad⟩
      refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ fun u _ hu => ?_)) next
      specialize e u
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.append_nil, List.nil_append, hl] at e
      rw [e] at hu
      simp only [k, clear, Bool.and_eq_true] at hu
      rw [show (env ++ ext ++ [y]).length = (env ++ ext).length + 1 by simp; omega]
      exact hu.2.2

#assert_std_axioms step_val clear_quad quad_bound force
end PanZk.Zkvm.HiddenQuad
