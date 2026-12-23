-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.RaggedInner

/-! Three received sides and one product per region, all before γ.
The outer check forces at least one wrong triple. A single challenge γ
then batches every region's triple into one transpose sum over the cube of the
longest region (`RaggedInner`), and after its rounds one value a region is
received, opened at the region's prefix of the one point. -/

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

/-- The inner claims of the regions by powers of `g`. -/
def targets (r : List R) (γ g : R) : List (Final R) → Lin R
  | [] => Lin.const zero
  | f::fs => (bTarget γ (claims r f)).plus ((targets r γ g fs).smul g)

/-- What the regions leave at the inner point `x`, by powers of `g`: region `f`'s
suffix selector and weight times its segment value, the values on the wires from
`j` on. -/
def left (r x : List R) (γ g : R) : List (Final R) → Nat → Lin R
  | [], _ => Lin.const zero
  | f::fs, j => ((Lin.at' j).smul (mul (RaggedInner.suffix f.q.h.stride x)
      (mle (bWeight γ (claims r f)) (x.take f.q.h.stride)))).plus ((left r x γ g fs (j+1)).smul g)

/-- The returned claims: each segment value at its region's prefix of `x`. -/
def opens (nv : Nat) (r x : List R) : List (Final R) → Nat → VProg R (List R)
  | [], _ => .done
  | f::fs, j => .claim (hostPt nv f.q.h (lanePoint f.q r) (x.take f.q.h.stride)) (Lin.at' j) (opens nv r x fs (j+1))

/-- `verify_ragged_inner_in`: one sum-check for all regions, over the variables
of the longest, then one value a region and one check. -/
def inner (nv : Nat) (r : List R) (γ : R) (n : Nat) (fs : List (Final R)) : VProg R (List R) :=
  quad (width (fs.map Final.q)) n (targets r γ (mul (mul γ γ) γ) fs) [] fun j x g =>
    recvs fs.length (.check (g.plus (left r x γ (mul (mul γ γ) γ) fs j)) (opens nv r x fs j))

/-- Region `f` of the inner batch: its step weight and its folded segment. -/
def table (nv : Nat) (W : Nat → Nat) (r : List R) (γ : R) (f : Final R) : RaggedInner.Region R :=
  ⟨f.q.h.stride,bWeight γ (claims r f),folded nv W f.q r⟩

/-- The true sides of region `f` less its constants. -/
def sums (nv : Nat) (W : Nat → Nat) (r : List R) (f : Final R) : List R :=
  (claims r f).map fun c => sumTo (fun x => mul (c.w x) (folded nv W f.q r x)) (2^f.q.h.stride)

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
    adjusted r f.q u ≠ sums nv W r f := by
  intro eq
  simp only [sums,adjusted,claims,List.map_cons,List.map_nil,List.cons.injEq,and_true] at eq
  obtain ⟨a,b,c⟩ := eq
  apply ne
  cases u
  unfold HiddenRowAlgebra.truth
  congr 1
  all_goals rw [transpose h2 nv W _ _ _ hr]
  all_goals first | rw [← a] | rw [← b] | rw [← c]
  all_goals rw [add_comm _ (add _ _), add_assoc, add_self_char2 h2, add_zero]

theorem targets_val {env : List R} (r : List R) (γ g : R) (u : Final R → Triple R) :
    ∀ fs : List (Final R), (∀ f ∈ fs, Received env f (u f)) →
    Val env (targets r γ g fs) (Dsig.Spine.rlc g (fs.map fun f => Dsig.Spine.rlc γ (adjusted r f.q (u f))))
  | [], _ => Val.const env _
  | f::fs, h => (bTarget_val γ ((h f List.mem_cons_self).claims_val r)).plus
      ((targets_val r γ g u fs fun x hx => h x (List.mem_cons_of_mem _ hx)).smul g)

/-- Claims of three sides each by powers of `γ³` are the sides by powers of `γ`. -/
theorem rlc_flat (γ : R) (l : Final R → List R) (hl : ∀ f, ∃ a b c, l f = [a,b,c]) (fs : List (Final R)) :
    Dsig.Spine.rlc (mul (mul γ γ) γ) (fs.map fun f => Dsig.Spine.rlc γ (l f)) =
      Dsig.Spine.rlc γ (fs.flatMap l) := by
  have h := RaggedInner.rlc_sides γ (fs.map fun f => ((l f).getD 0 zero,(l f).getD 1 zero,(l f).getD 2 zero))
  have e : (fs.map fun f => ((l f).getD 0 zero,(l f).getD 1 zero,(l f).getD 2 zero)).flatMap
      (fun t => [t.1,t.2.1,t.2.2]) = fs.flatMap l := by
    rw [List.flatMap_map]
    congr 1
    funext f
    obtain ⟨a,b,c,e⟩ := hl f
    simp [e]
  rw [e,List.map_map] at h
  rw [← h]
  congr 1
  apply List.map_congr_left
  intro f _
  obtain ⟨a,b,c,e⟩ := hl f
  simp only [Function.comp,e,Dsig.Spine.rlc,UniPoly.evalCoeffs,List.getD_cons_zero,List.getD_cons_succ]
  field_alg

omit [LawfulField R] in
theorem flat_ne (l l' : Final R → List R) (hl : ∀ f, (l f).length = (l' f).length) {f : Final R} :
    ∀ {fs : List (Final R)}, f ∈ fs → l f ≠ l' f → fs.flatMap l ≠ fs.flatMap l'
  | g::fs, hf, ne, e => by
    rw [List.flatMap_cons,List.flatMap_cons] at e
    obtain ⟨h,t⟩ := List.append_inj e (hl g)
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ne h
    · exact flat_ne l l' hl hf ne t

theorem own_table (nv : Nat) (W : Nat → Nat) (r : List R) (γ : R) (f : Final R) :
    RaggedInner.own (table nv W r γ f) = Dsig.Spine.rlc γ (sums nv W r f) := by
  unfold RaggedInner.own table sums
  exact bWeight_sum γ _ _ _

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

/-- **The final check.** Where every returned claim is taken, what the regions
leave is the value of the batch's summand at the point. -/
theorem left_val (nv : Nat) (W : Nat → Nat) (hq : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e)
    (r x : List R) (γ g : R) (i : Nat) (dr env us : List R) :
    ∀ (fs : List (Final R)) (j : Nat), j + fs.length ≤ env.length →
    (∀ f ∈ fs, f.q.v ≤ r.length ∧ f.q.h.stride ≤ x.length) →
    clear Q msg (opens nv r x fs j) i dr env us = true →
    Val env (left r x γ g fs j) (Dsig.Spine.rlc g ((fs.map (table nv W r γ)).map (RaggedInner.answer x)))
  | [], _, _, _, _ => Val.const env _
  | f::fs, j, hj, fit, h => by
    rw [List.length_cons] at hj
    obtain ⟨hv,hs⟩ := fit f List.mem_cons_self
    have at' : Val env (Lin.at' j) (env.getD j zero) := Val.at (by omega)
    simp only [opens,clear,Bool.and_eq_true] at h
    have e := hq _ _ h.1
    rw [at'.here,hostPt_mle nv f.q.h _ (lane_len hv) (by simp [Nat.min_eq_left hs])] at e
    have rest := left_val nv W hq r x γ g i dr env us fs (j+1) (by omega)
      (fun a ha => fit a (List.mem_cons_of_mem _ ha)) h.2
    have v := (at'.smul (mul (RaggedInner.suffix f.q.h.stride x)
      (mle (bWeight γ (claims r f)) (x.take f.q.h.stride)))).plus (rest.smul g)
    rw [← e,mul_assoc] at v
    exact v

def tailProg (nv : Nat) (τ r : List R) (α : R) (red : Lin R) (n : Nat) (fs : List (Final R)) :
    VProg R (List R) :=
  .coin fun γ => .check (red.plus (outer τ r α fs)) (inner nv r γ n fs)

theorem tail_bound (h2 : Char2 R) (hS : S.Nodup) (nv : Nat) (W : Nat → Nat)
    (hq : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e)
    (τ r : List R) (α : R) (i : Nat) (dr env : List R) (fs : List (Final R)) (ready : Ready env fs)
    (hr : height (fs.map Final.q) ≤ r.length)
    {red : Lin R} {c : R} (v : Val env red c)
    (bad : c ≠ Dsig.Spine.rlc α ((fs.map Final.q).map (answer nv W τ r))) :
    Bound Q msg S (tailProg nv τ r α red env.length fs) i dr env (1 + width (fs.map Final.q))
      ((3 * fs.length - 1) + width (fs.map Final.q) * 2) := by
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
  -- The received triples, one a region.
  have pick : ∀ g : Final R, ∃ v, g ∈ fs → Received env g v := fun g => by
    by_cases hg : g ∈ fs
    · obtain ⟨v,hv⟩ := ready g hg
      exact ⟨v,fun _ => hv⟩
    · exact ⟨⟨zero,zero,zero⟩,fun h => absurd h hg⟩
  let u := fun g => Classical.choose (pick g)
  have hu : ∀ g ∈ fs, Received env g (u g) := fun g => Classical.choose_spec (pick g)
  have ne : fs.flatMap (fun g => adjusted r g.q (u g)) ≠ fs.flatMap (sums nv W r) :=
    flat_ne (fun g => adjusted r g.q (u g)) (sums nv W r) (fun _ => rfl) hf (different h2 nv W r f lt (u f) (fun e => no (e ▸ hu f hf)))
  have len : ∀ l : Final R → List R, (∀ g, (l g).length = 3) → (fs.flatMap l).length = 3 * fs.length := by
    intro l hl
    rw [List.length_flatMap, List.map_congr_left (fun g _ => hl g), List.map_const', List.sum_replicate_nat,
      Nat.mul_comm]
  have ac := Dsig.Spine.batch_bad_challenges_le _ _
    ((len _ fun _ => rfl).trans (len (sums nv W r) fun _ => rfl).symm) ne S hS
  rw [len _ fun _ => rfl] at ac
  refine Bound.coin _ ac fun γ _ hγ => Bound.check fun _ => ?_
  have hv := targets_val r γ (mul (mul γ γ) γ) u fs hu
  rw [rlc_flat γ (fun g => adjusted r g.q (u g)) (fun g => ⟨_,_,_,rfl⟩) fs] at hv
  have cap : ∀ q ∈ fs.map (table nv W r γ), q.n ≤ width (fs.map Final.q) := by
    intro q hq'
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hq'
    exact (fits (List.mem_map.mpr ⟨g,hg,rfl⟩ : g.q ∈ fs.map Final.q)).2
  have valid := RaggedInner.valid (mul (mul γ γ) γ) one (fs.map (table nv W r γ))
  refine quad_bound (n := 0) (X := 0) h2 hS hv _ valid.1 valid.2 ?_ fun ρ hρ ext g c' hg bad' => ?_
  · rw [RaggedInner.cube _ _ _ _ cap,one_mul,List.map_map,
      show fs.map (RaggedInner.own ∘ table nv W r γ) = fs.map (fun f => Dsig.Spine.rlc γ (sums nv W r f)) from
        List.map_congr_left fun f _ => own_table nv W r γ f,
      rlc_flat γ (sums nv W r) (fun g => ⟨_,_,_,rfl⟩) fs]
    exact Ne.symm (of_decide_eq_false hγ)
  · have hl := tuples_length S _ ρ hρ
    refine Bound.recvs (Bound.refused fun us => Bool.eq_false_iff.mpr fun hc => ?_)
    simp only [clear,Bool.and_eq_true,decide_eq_true_iff] at hc
    have lv := left_val nv W hq r ρ γ (mul (mul γ γ) γ) _ _ _ us fs (env ++ ext).length
      (by simp only [List.length_append,List.length_map,List.length_range,List.length_cons,List.length_nil]; omega)
      (fun a ha => ⟨Nat.le_trans (fits (List.mem_map.mpr ⟨a,ha,rfl⟩ : a.q ∈ fs.map Final.q)).1 hr,
        hl ▸ cap (table nv W r γ a) (List.mem_map.mpr ⟨a,ha,rfl⟩)⟩) hc.2
    have z := ((hg.ext _).plus lv).here.symm.trans hc.1
    apply bad'
    rw [RaggedInner.terminal _ _ _ _ (fun q h => hl ▸ cap q h),one_mul]
    exact HiddenAdjacent.eq_of_add_char2 h2 z

#assert_std_axioms Received.ext Received.claims_val outer_val targets_val rlc_flat flat_ne own_table different
#assert_std_axioms left_val finals_bound tail_bound
end PanZk.Zkvm.HiddenFinals
