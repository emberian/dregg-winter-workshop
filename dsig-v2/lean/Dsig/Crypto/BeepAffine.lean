-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.BeepCounting
import Dsig.Crypto.BeepSamples
import Dsig.Crypto.BeepJohnson
import Dsig.Crypto.BeepParams

/-!
# BEEP with affine Reed–Solomon folding (ePrint 2026/2930, §5)

Use coordinates in which the fold is `u + (σ + τ X) v`. For general invertible
folding weights, these are the constant and linear combinations of the two inputs.
The comparison pair has dimensions `ℓ+1` and `ℓ`, with one position of agreement loss.

For Lemma 5.5 we divide by a linear polynomial at its root, avoiding rational functions.
Only the first `d+2` disagreements are needed. Every pretender matches at least two of
them and two distinct positions determine the affine challenge uniquely.
-/

namespace Dsig.Crypto.Beep.Affine

open Dsig.Piop CommRingOps LawfulCommRing LawfulIntegralDomain
open Dsig.Crypto.LiftWhir
open Classical

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulField F] {ℓ : Nat}

/-- Evaluation functions represented by at most `e` coefficients. -/
def RS (e : Nat) (f : F → F) : Prop :=
  ∃ cs : List F, cs.length ≤ e ∧ ∀ x, UniPoly.evalCoeffs cs x = f x

abbrev Code (F : Type) [LawfulField F] (ℓ : Nat) := { f : F → F // RS (ℓ+1) f }

instance : Nonempty (Code F ℓ) := ⟨⟨fun _ => zero, [], Nat.zero_le _, fun _ => rfl⟩⟩

/-- Affine challenge with intercept and slope sampled independently. -/
def α (a : F × F) (x : F) : F := add (mul x a.2) a.1

def fold (u v : F → F) (a : F × F) (x : F) : F := add (mul (α a x) (v x)) (u x)

private theorem rs_sub {e : Nat} {f g : F → F} (hf : RS e f) (hg : RS e g) :
    RS e (fun x => sub (f x) (g x)) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  refine ⟨_, Nat.le_trans (UniPoly.subCoeffs_length_le p q) (Nat.max_le.mpr ⟨hp,hq⟩), ?_⟩
  intro x
  rw [UniPoly.evalCoeffs_sub, ep, eq]

private theorem rs_aff {e : Nat} {f : F → F} (hf : RS e f) (a : F × F) :
    RS (e+1) (fun x => mul (α a x) (f x)) := by
  obtain ⟨p, hp, ep⟩ := hf
  refine ⟨_, UniPoly.mulCoeffs_length_le (ps := p) (qs := [a.1, a.2]) hp (by simp), ?_⟩
  intro x
  rw [UniPoly.evalCoeffs_mul, ep]
  simp only [α, UniPoly.evalCoeffs, mul_zero, add_zero]
  field_alg

private theorem rs_roots {f : F → F} (hf : RS (ℓ+1) f)
    (hne : ∃ x, f x ≠ zero) {S : List F} (hn : S.Nodup) :
    S.countP (fun x => decide (f x = zero)) ≤ ℓ := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨x, hx⟩ := hne
  have nz : ∃ c ∈ p, c ≠ zero := by
    apply Classical.byContradiction
    intro h
    apply hx
    rw [← ep]
    exact UniPoly.evalCoeffs_eq_zero_of_all_zero x p fun c hc =>
      Classical.byContradiction fun he => h ⟨c,hc,he⟩
  rw [List.countP_eq_length_filter]
  simpa only [UniPoly.eval, ep] using schwartzZippel_roots_le_deg ℓ ⟨p⟩ S hn hp nz

private theorem rs_div {f : F → F} (hf : RS (ℓ+1) f) {r : F} (hr : f r = zero)
    {d : F} (hd : d ≠ zero) :
    ∃ g, RS ℓ g ∧ ∀ x, f x = mul (mul (sub x r) d) (g x) := by
  obtain ⟨p, hp, ep⟩ := hf
  cases p with
  | nil =>
    refine ⟨fun _ => zero, ⟨[], Nat.zero_le _, fun _ => rfl⟩, ?_⟩
    intro x
    rw [mul_zero]
    exact (ep x).symm
  | cons c cs =>
    let q := (divByLinearAux r c cs).1
    let s := LawfulField.inv d
    refine ⟨fun x => mul s (UniPoly.evalCoeffs q x), ⟨q.map (mul s), ?_, ?_⟩, ?_⟩
    · rw [List.length_map, show q.length = cs.length from divByLinearAux_len r c cs]
      simpa using hp
    · exact fun x => UniPoly.evalCoeffs_scale s x q
    intro x
    have rem := (divByLinearAux_rem r c cs).trans ((ep r).trans hr)
    have hq := divByLinearAux_spec r c cs
    rw [rem] at hq
    have eq : f x = mul (sub x r) (UniPoly.evalCoeffs q x) := by
      rw [← ep, ← hq, evalCoeffs_mulLinFactorAux, zero_add]
    rw [eq, mul_assoc (sub x r) d, ← mul_assoc d s, LawfulField.mul_inv_cancel d hd, one_mul]

/-- Evaluation form of the triple determinant in the proof of Theorem 5.3. -/
def det (p q r : (F × F) × Code F ℓ) (x : F) : F :=
  sub (mul (sub (α r.1 x) (α p.1 x)) (sub (q.2.val x) (p.2.val x)))
      (mul (sub (α q.1 x) (α p.1 x)) (sub (r.2.val x) (p.2.val x)))

private theorem det_degree (p q r : (F × F) × Code F ℓ) :
    RS (ℓ + 1 + 1) (det p q r) := by
  have h (a b : F × F) : (fun x => sub (α a x) (α b x)) =
      α (sub a.1 b.1, sub a.2 b.2) := by
    funext x
    simp only [α]
    field_alg
  have e (a b : F × F) (x : F) : sub (α a x) (α b x) =
      α (sub a.1 b.1, sub a.2 b.2) x := congrFun (h a b) x
  unfold det
  simp only [e]
  exact rs_sub (rs_aff (rs_sub q.2.property p.2.property) _)
    (rs_aff (rs_sub r.2.property p.2.property) _)

private theorem pair_unique {a b : F × F} {x y : F} (hne : x ≠ y)
    (hx : α a x = α b x) (hy : α a y = α b y) : a = b := by
  have h : a.2 = b.2 := Classical.byContradiction (fun he => hne (lin_unique he hx hy))
  unfold α at hx
  rw [h] at hx
  exact Prod.ext (add_left_cancel hx) h

private theorem map_le {A : Type} (S : List F) (hall : ∀ x, x ∈ S)
    {xs : List A} (hn : xs.Nodup) (f : A → F)
    (hi : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : xs.length ≤ S.length := by
  have h : (xs.map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hn.imp_of_mem fun {a b} ha hb hne eq => hne (hi a ha b hb eq)
  simpa only [List.length_map] using nodup_sublist_len_le _ S h (fun z _ => hall z)

private theorem rs_extend {S : List F} (hn : S.Nodup) (hq : ℓ+1 < S.length)
    {f g : F → F} (hf : RS (ℓ+1) f) (hg : RS (ℓ+1) g)
    (r : F) (he : ∀ x, x ≠ r → f x = g x) : ∀ x, f x = g x := by
  intro x
  apply Classical.byContradiction
  intro hne
  have cnt := rs_roots (rs_sub hf hg)
    ⟨x, fun hz => hne (eq_of_sub_eq_zero hz)⟩ hn
  have h1 := countP_le_one S hn (fun t => decide (t = r))
    (fun _ _ _ _ ha hb => (of_decide_eq_true ha).trans (of_decide_eq_true hb).symm)
  have hc := countP_or_le S (fun t => decide (t = r)) (fun t => decide (sub (f t) (g t) = zero))
  have eq : S.countP (fun t => decide (t = r) || decide (sub (f t) (g t) = zero)) = S.length := by
    apply List.countP_eq_length.mpr
    intro t _
    by_cases ht : t = r
    · simp [ht]
    · simp [he t ht, sub_self]
  rw [eq] at hc
  omega

/-- If the two anchors have the same slope, replace one by a point with
different slope. The original denominator is then a nonzero constant. -/
private theorem reanchor {S : List F} (hall : ∀ x, x ∈ S)
    {xs : List (F × F)} (hxs : xs.Nodup) (hbig : S.length < xs.length)
    (c : F × F → Code F ℓ) (p q : (F × F) × Code F ℓ) (hpq : p.1 ≠ q.1)
    (h : ∀ a ∈ xs, ∀ x, det p q (a, c a) x = zero) :
    ∃ b : (F × F) × Code F ℓ, b.1.2 ≠ p.1.2 ∧ ∀ a ∈ xs, ∀ x, det p b (a, c a) x = zero := by
  by_cases hsl : q.1.2 = p.1.2
  · have ex : ∃ b ∈ xs, b.2 ≠ p.1.2 := by
      apply Classical.byContradiction
      intro he
      have same : ∀ b ∈ xs, b.2 = p.1.2 :=
        fun b hb => Classical.byContradiction (fun hne => he ⟨b,hb,hne⟩)
      exact Nat.not_le_of_gt hbig (map_le S hall hxs Prod.fst fun a ha b hb hab =>
        Prod.ext hab ((same a ha).trans (same b hb).symm))
    obtain ⟨b,hb,hbp⟩ := ex
    refine ⟨(b, c b), hbp, ?_⟩
    intro a ha x
    have hn : sub (α q.1 x) (α p.1 x) ≠ zero := by
      intro hz
      have he := eq_of_sub_eq_zero hz
      unfold α at he
      rw [hsl] at he
      exact hpq (Prod.ext (add_left_cancel he).symm hsl.symm)
    apply mul_left_cancel hn
    have e : mul (sub (α q.1 x) (α p.1 x)) (det p (b,c b) (a,c a) x) =
        sub (mul (sub (α b x) (α p.1 x)) (det p q (a,c a) x))
          (mul (sub (α a x) (α p.1 x)) (det p q (b,c b) x)) := by
      simp only [det]
      field_alg
    rw [e, h a ha, h b hb, mul_zero, mul_zero, sub_self, mul_zero]
  · exact ⟨q,hsl,h⟩

private theorem line {S : List F} (hn : S.Nodup) (hall : ∀ x, x ∈ S)
    (hq : ℓ + 1 < S.length)
    {xs : List (F × F)} (hxs : xs.Nodup) (hbig : S.length < xs.length)
    (c : F × F → Code F ℓ) (p q : (F × F) × Code F ℓ) (hpq : p.1 ≠ q.1)
    (h : ∀ a ∈ xs, ∀ x, det p q (a, c a) x = zero) :
    ∃ f g, RS (ℓ+1) f ∧ RS ℓ g ∧ ∀ a ∈ xs, ∀ x, (c a).val x = fold f g a x := by
  obtain ⟨b,hb,hcol⟩ := reanchor hall hxs hbig c p q hpq h
  let d := sub b.1.2 p.1.2
  have hd : d ≠ zero := fun he => hb (eq_of_sub_eq_zero he)
  let r := mul (sub p.1.1 b.1.1) (LawfulField.inv d)
  have er : mul r d = sub p.1.1 b.1.1 := by
    unfold r
    rw [mul_assoc, mul_comm (LawfulField.inv d), LawfulField.mul_inv_cancel _ hd, mul_one]
  have fac : ∀ x, sub (α b.1 x) (α p.1 x) = mul (sub x r) d := by
    intro x
    rw [sub_mul, er]
    unfold d α
    field_alg
  have hz : sub (b.2.val r) (p.2.val r) = zero := by
    apply Classical.byContradiction
    intro he
    have same (a : F × F) (ha : a ∈ xs) : α a r = α p.1 r := by
      have e := eq_of_sub_eq_zero (hcol a ha r)
      simp only [fac, sub_self, zero_mul] at e
      exact eq_of_sub_eq_zero ((mul_eq_zero_iff _ _).mp e |>.resolve_right he)
    apply Nat.not_le_of_gt hbig
    apply map_le S hall hxs Prod.snd
    intro a ha a' ha' heq
    have ea := (same a ha).trans (same a' ha').symm
    unfold α at ea
    rw [heq] at ea
    exact Prod.ext (add_left_cancel ea) heq
  obtain ⟨g,hg,eg⟩ := rs_div (rs_sub b.2.property p.2.property) hz hd
  let f := fun x => sub (p.2.val x) (mul (α p.1 x) (g x))
  have hf : RS (ℓ+1) f := rs_sub p.2.property (rs_aff hg p.1)
  refine ⟨f,g,hf,hg,?_⟩
  intro a ha
  have hr : RS (ℓ+1) (fold f g a) := by
    have hneg : RS (ℓ+1) (fun x => sub zero (mul (α a x) (g x))) :=
      rs_sub ⟨[], Nat.zero_le _, fun _ => rfl⟩ (rs_aff hg a)
    have eq : fold f g a = (fun x => sub (f x) (sub zero (mul (α a x) (g x)))) := by
      funext x
      unfold fold
      field_alg
    rw [eq]
    exact rs_sub hf hneg
  apply rs_extend hn hq (c a).property hr r
  intro x hxr
  have e := eq_of_sub_eq_zero (hcol a ha x)
  simp only [fac, eg] at e
  have hh : sub ((c a).val x) (p.2.val x) = mul (sub (α a x) (α p.1 x)) (g x) := by
    apply mul_left_cancel (mul_ne_zero (fun hz : sub x r = zero => hxr (eq_of_sub_eq_zero hz)) hd)
    rw [← e]
    field_alg
  rw [← sub_add_cancel ((c a).val x) (p.2.val x), hh]
  unfold fold f
  field_alg

variable {D : List F} {d L : Nat}

/-- Reed–Solomon list decoding of the folded word, at integer Hamming radius `d`. -/
def ListDecodable (D : List F) (ℓ d L : Nat) : Prop :=
  ∀ w : F → F, ∃ cs : List (Code F ℓ), cs.length ≤ L ∧
    ∀ c : Code F ℓ, D.countP (fun x => decide (w x ≠ c.val x)) ≤ d → c ∈ cs

/-- Disagreements between the original words and a proposed explanation. -/
noncomputable def errors (D : List F) (u v f g : F → F) : List F :=
  D.filter fun x => decide (¬ (u x = f x ∧ v x = g x))

/-- Definition 5.1, with the full agreement set as witness. Even after dropping
one agreement, no pair of the required degrees explains both words. -/
def Pretender (D : List F) (d : Nat) (u v : F → F) (a : F × F) (c : Code F ℓ) : Prop :=
  D.countP (fun x => decide (fold u v a x ≠ c.val x)) ≤ d ∧
  ∀ f g, RS (ℓ+1) f → RS ℓ g →
    2 ≤ (errors D u v f g).countP (fun x => decide (fold u v a x = c.val x))

private theorem two_points {w : List F} (hn : w.Nodup) (P : F → Prop)
    (h : 2 ≤ w.countP (fun x => decide (P x))) :
    ∃ p ∈ pairs w, p.1 ≠ p.2 ∧ P p.1 ∧ P p.2 := by
  let ys := w.filter fun x => decide (P x)
  rw [List.countP_eq_length_filter] at h
  have he : ∃ x ∈ ys, ∃ y ∈ ys, x ≠ y := by
    have hys : ys.Nodup := hn.sublist List.filter_sublist
    change 2 ≤ ys.length at h
    generalize ys = zs at h hys ⊢
    cases zs with
    | nil => simp at h
    | cons x xs =>
      cases xs with
      | nil => simp at h
      | cons y ys' =>
        exact ⟨x, by simp, y, by simp, fun e => (List.nodup_cons.mp hys).1 (by simp [e])⟩
  obtain ⟨x,hx,y,hy,hne⟩ := he
  obtain ⟨hxm,hxp⟩ := List.mem_filter.mp hx
  obtain ⟨hym,hyp⟩ := List.mem_filter.mp hy
  rcases mem_pairs_or w x y hxm hym hne with hxy | hyx
  · exact ⟨(x,y), hxy, hne, of_decide_eq_true hxp, of_decide_eq_true hyp⟩
  · exact ⟨(y,x), hyx, hne.symm, of_decide_eq_true hyp, of_decide_eq_true hxp⟩

/-- Either we took all disagreements, or at most `d` of the first `d+2` can miss. -/
private theorem first_errors {w : List F} (hw : w.Sublist D) (P : F → Prop)
    (hmiss : D.countP (fun x => decide (¬ P x)) ≤ d)
    (hhit : 2 ≤ w.countP (fun x => decide (P x))) :
    2 ≤ (w.take (d+2)).countP (fun x => decide (P x)) := by
  by_cases h : w.length ≤ d + 2
  · rwa [List.take_of_length_le h]
  let t := w.take (d+2)
  have ht : t.Sublist D := (List.take_sublist _ _).trans hw
  have hm : t.countP (fun x => decide (¬ P x)) ≤ d := by
    apply Nat.le_trans _ hmiss
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    exact List.Sublist.length_le (ht.filter _)
  have hb := countP_or_le t (fun x => decide (P x)) (fun x => decide (¬ P x))
  have hlen : t.length = d+2 := by simp only [t, List.length_take]; omega
  have eq : t.countP (fun x => decide (P x) || decide (¬ P x)) = t.length := by
    apply List.countP_eq_length.mpr
    intro x _
    by_cases hx : P x <;> simp [hx]
  rw [eq,hlen] at hb
  change 2 ≤ t.countP (fun x => decide (P x))
  omega

private theorem unique_at {u v f g : F → F} {a b : F × F} {x : F}
    (hx : x ∈ errors D u v f g)
    (ha : fold u v a x = fold f g a x) (hb : fold u v b x = fold f g b x) :
    α a x = α b x := by
  by_cases he : v x = g x
  · unfold fold at ha
    rw [he] at ha
    exact False.elim ((of_decide_eq_true (List.mem_filter.mp hx).2)
      ⟨add_left_cancel ha,he⟩)
  · exact lin_unique he ha hb

private theorem line_count (hnd : D.Nodup) {u v f g : F → F}
    (hf : RS (ℓ+1) f) (hg : RS ℓ g)
    {xs : List (F × F)} (hxs : xs.Nodup) (c : F × F → Code F ℓ)
    (hp : ∀ a ∈ xs, Pretender D d u v a (c a))
    (he : ∀ a ∈ xs, ∀ x, (c a).val x = fold f g a x) :
    xs.length ≤ (d+2)*(d+1)/2 := by
  let w := errors D u v f g
  let t := w.take (d+2)
  have hw : w.Sublist D := List.filter_sublist
  have ht : t.Sublist w := List.take_sublist _ _
  have hn : t.Nodup := (hnd.sublist hw).sublist ht
  let hit (p : F × F) (a : F × F) := decide (p.1 ≠ p.2 ∧
    fold u v a p.1 = fold f g a p.1 ∧ fold u v a p.2 = fold f g a p.2)
  have bound := countP_any_le xs (pairs t) hit 1 1 (by
    intro p hpt
    rw [Nat.mul_one]
    apply countP_le_one xs hxs
    intro a b _ _ ha hb
    obtain ⟨hxy,hx,hy⟩ := of_decide_eq_true ha
    obtain ⟨_,hx',hy'⟩ := of_decide_eq_true hb
    obtain ⟨hm,hm'⟩ := mem_pairs _ _ hpt
    exact pair_unique hxy (unique_at (ht.subset hm) hx hx') (unique_at (ht.subset hm') hy hy'))
  have full : xs.countP (fun a => (pairs t).any (fun p => hit p a)) = xs.length := by
    apply List.countP_eq_length.mpr
    intro a ha
    have hm := (hp a ha).1
    have hx := (hp a ha).2 f g hf hg
    simp only [he a ha] at hm hx
    obtain ⟨p,hp',hh⟩ := two_points hn (fun x => fold u v a x = fold f g a x)
      (first_errors hw _ hm hx)
    exact List.any_eq_true.mpr ⟨p,hp', decide_eq_true hh⟩
  rw [full, Nat.mul_one, Nat.mul_one] at bound
  have htlen : t.length ≤ d+2 := by simp only [t, List.length_take]; omega
  have hprod := Nat.mul_le_mul htlen (show t.length - 1 ≤ d+1 by omega)
  have hpair := two_mul_length_pairs t
  omega

/-- Lemma 5.5, formulated for the determinant through two fixed anchors.
When the root estimate is vacuous, the counting proof will simply charge all triples. -/
theorem pretender_line {S : List F} (hn : S.Nodup) (hall : ∀ x, x ∈ S)
    (hq : ℓ + 1 < S.length) (hnd : D.Nodup) (u v : F → F)
    (p q : (F × F) × Code F ℓ) (hpq : p.1 ≠ q.1)
    (xs : List (F × F)) (c : F × F → Code F ℓ) (hxs : xs.Nodup)
    (hp : ∀ a ∈ xs, Pretender D d u v a (c a))
    (h : ∀ a ∈ xs, ∀ x, det p q (a, c a) x = zero) :
    xs.length ≤ max S.length ((d+2)*(d+1)/2) := by
  by_cases hl : xs.length ≤ S.length
  · omega
  obtain ⟨f,g,hf,hg,he⟩ := line hn hall hq hxs (by omega) c p q hpq h
  have := line_count hnd hf hg hxs c hp he
  omega

/-- All choices of the intercept and slope. -/
def challenges (S : List F) : List (F × F) :=
  S.flatMap fun a => S.map fun b => (a,b)

theorem length_challenges (S : List F) : (challenges S).length = S.length ^ 2 := by
  simp only [challenges, List.length_flatMap, List.length_map, sum_map_const, Nat.pow_two]

private theorem challenges_nodup {S : List F} (hS : S.Nodup) : (challenges S).Nodup := by
  suffices ∀ T : List F, T.Nodup → (T.flatMap fun a => S.map fun b => (a,b)).Nodup from this S hS
  intro T hT
  induction T with
  | nil => exact List.nodup_nil
  | cons t T ih =>
    rw [List.nodup_cons] at hT
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih hT.2, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact hS.imp (fun h e => h (Prod.mk.inj e).2)
    intro x hx y hy he
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hy
    obtain ⟨b',_,rfl⟩ := List.mem_map.mp h
    exact hT.1 ((Prod.mk.inj he).1.symm ▸ ha)

variable {m : Nat}

/-- Definition 5.2. Replies are indexed by position, including for repeated draws. -/
def Consistent (z : List F) (b₁ b₂ : Fin m → F) (a : F × F) (c : Code F ℓ) : Prop :=
  ∀ i : Fin m, c.val (z.getD i.val zero) =
    add (mul (α a (z.getD i.val zero)) (b₂ i)) (b₁ i)

/-- Each challenge is counted once, regardless of how many witnesses it has. -/
noncomputable def foldCount (S D : List F) (ℓ d : Nat) (u v : F → F)
    (z : List F) (b₁ b₂ : Fin m → F) : Nat :=
  (challenges S).countP fun a => decide (∃ c : Code F ℓ,
    Pretender D d u v a c ∧ Consistent z b₁ b₂ a c)

private def charged (S : List F) (p q r : (F × F) × Code F ℓ) : Prop :=
  S.length ≤ ℓ+1 ∨ ∃ x, det p q r x ≠ zero

private theorem freq {S : List F} (hn : S.Nodup) (b₁ b₂ : List F → Fin m → F)
    (p q r : (F × F) × Code F ℓ) (hc : charged S p q r) :
    (tuples S m).countP (fun z => decide (
      Consistent z (b₁ z) (b₂ z) p.1 p.2 ∧ Consistent z (b₁ z) (b₂ z) q.1 q.2 ∧
      Consistent z (b₁ z) (b₂ z) r.1 r.2)) ≤ (ℓ+1)^m := by
  rcases hc with hq | nz
  · apply Nat.le_trans List.countP_le_length
    rw [length_tuples]
    exact Nat.pow_le_pow_left hq m
  refine Nat.le_trans (List.countP_mono_left ?_)
    (samples_bound S m (fun x => det p q r x = zero) (rs_roots (det_degree p q r) nz hn))
  intro z hz hh
  obtain ⟨hp,hq,hr⟩ := of_decide_eq_true hh
  apply decide_eq_true
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  let j : Fin m := ⟨i, by rwa [← sample_length hz]⟩
  have he : z.getD j.val zero = z[i] := by simp [j, List.getD_eq_getElem?_getD, hi]
  rw [← he]
  unfold det
  rw [hp j,hq j,hr j]
  field_alg

/-- Theorem 5.3, equation (10), before division by `q^m`. The threshold has
a nonzero denominator when it exceeds `max q ((d+2)(d+1)/2)`. -/
theorem affine_beep_at (S : List F) (hn : S.Nodup) (hall : ∀ x, x ∈ S)
    (hnd : D.Nodup) (u v : F → F) (hl : ListDecodable D ℓ d L) (m t : Nat) :
    (tuples S m).countP (fun z => decide (∃ b₁ b₂ : Fin m → F,
      t ≤ foldCount S D ℓ d u v z b₁ b₂)) *
      (t * (t-1) * (t - max S.length ((d+2)*(d+1)/2))) ≤
      (S.length^2 * L)^3 * (ℓ+1)^m := by
  letI : Nonempty F := ⟨zero⟩
  obtain ⟨b₁,b₂,hb⟩ := adaptive_replies
    (fun z (x y : Fin m → F) => t ≤ foldCount S D ℓ d u v z x y)
  have h := counting_bound_at (challenges S) (tuples S m)
    (fun a (c : Code F ℓ) => Pretender D d u v a c) (fun z => Consistent z (b₁ z) (b₂ z))
    (charged S) t (K := max S.length ((d+2)*(d+1)/2)) (L := L) (challenges_nodup hn)
    (by
      intro a
      obtain ⟨cs,hlen,hcover⟩ := hl (fold u v a)
      exact ⟨cs,hlen,fun c h => hcover c h.1⟩)
    (by
      intro p q hpq xs c hxs hp hc
      by_cases hq : ℓ+1 < S.length
      · exact pretender_line hn hall hq hnd u v p q hpq xs c hxs hp
          fun a ha x => Classical.byContradiction fun hne => hc a ha (.inr ⟨x,hne⟩)
      · cases xs with
        | nil => exact Nat.zero_le _
        | cons a xs => exact False.elim (hc a List.mem_cons_self (.inl (by omega))))
    (freq hn b₁ b₂)
  rw [length_challenges] at h
  refine Nat.le_trans (Nat.mul_le_mul_right _ (List.countP_mono_left ?_)) h
  intro z _ hz
  exact decide_eq_true ((hb z).mp (of_decide_eq_true hz))

open Dsig.ConcreteSecurity

/-- The list hypothesis follows from the Reed–Solomon root bound, strictly
inside the Johnson radius of the dimension-`ℓ+1` code. -/
theorem johnson (hnd : D.Nodup)
    (hL : BinPcsAffine.johnsonList D.length (D.length - d) ℓ = some L) :
    ListDecodable D ℓ d L := by
  intro w
  refine johnsonCover D (fun x : Code F ℓ => x.val) w hnd ?_ hL
  intro x y hxy
  have hz : ∃ z, sub (x.val z) (y.val z) ≠ zero := by
    apply Classical.byContradiction
    intro hall
    apply hxy
    apply Subtype.ext
    funext z
    exact eq_of_sub_eq_zero (Classical.byContradiction fun h => hall ⟨z,h⟩)
  refine Nat.le_trans (List.countP_mono_left ?_) (rs_roots (rs_sub x.property y.property) hz hnd)
  intro z _ he
  exact decide_eq_true ((sub_eq_zero_iff _ _).mpr (of_decide_eq_true he))

/-- Theorem 5.3 specialized to `t = 2q`, with exact fractions for both draws.
Off the exceptional samples, **all** replies leave a fraction at most `2/q`
of the `q²` affine challenges. -/
theorem affine_beep (S : List F) (hn : S.Nodup) (hall : ∀ x, x ∈ S)
    (hq : 2 ≤ S.length) (hnd : D.Nodup) (u v : F → F)
    (hl : ListDecodable D ℓ d L) (hN : (d+2)*(d+1) ≤ 2*S.length) (m : Nat) :
    let bad := fun z => decide (∃ b₁ b₂ : Fin m → F,
      2*S.length ≤ foldCount S D ℓ d u v z b₁ b₂)
    Frac.ofDiv ((tuples S m).countP bad) (tuples S m).length ≤
      Params.affineDeep S.length L ℓ d m ∧
    ∀ z, bad z = false → ∀ b₁ b₂ : Fin m → F,
      Frac.ofDiv (foldCount S D ℓ d u v z b₁ b₂) (challenges S).length ≤
        Params.affineFold S.length := by
  intro bad
  constructor
  · have h := affine_beep_at S hn hall hnd u v hl m (2*S.length)
    rw [show max S.length ((d+2)*(d+1)/2) = S.length by omega] at h
    rw [length_tuples]
    exact Params.affineDeep_of_count hq hN (Params.affine_count h hq)
  · intro z hz b₁ b₂
    rw [length_challenges]
    apply Params.affineFold_of_count (by omega)
    apply Nat.le_of_not_lt
    intro h
    exact Bool.false_ne_true (hz.symm.trans (decide_eq_true ⟨b₁,b₂,Nat.le_of_lt h⟩))

#assert_std_axioms pretender_line affine_beep_at johnson affine_beep


/-! ## Change of basis for arbitrary folding weights -/

/-- One row of the basis change, applied to either words or DEEP replies. -/
def row {I : Type} (a b : F) (u v : I → F) (i : I) := add (mul a (u i)) (mul b (v i))

theorem normalize_fold (a b r s : F) (u v : F → F) (w : F × F) (x : F) :
    fold (row a b u v) (row r s u v) w x =
    add (mul (add a (mul (α w x) r)) (u x)) (mul (add b (mul (α w x) s)) (v x)) := by
  unfold fold row
  field_alg

theorem normalize_replies (a b r s : F) (u v : Fin m → F) (w : F × F)
    (z : List F) (c : Code F ℓ) :
    Consistent z (row a b u v) (row r s u v) w c ↔
    ∀ i : Fin m, c.val (z.getD i.val zero) =
      add (mul (add a (mul (α w (z.getD i.val zero)) r)) (u i))
          (mul (add b (mul (α w (z.getD i.val zero)) s)) (v i)) := by
  have eq (x : F) (i : Fin m) :
      add (mul (α w x) (row r s u v i)) (row a b u v i) =
      add (mul (add a (mul (α w x) r)) (u i))
          (mul (add b (mul (α w x) s)) (v i)) := by unfold row; field_alg
  simp only [Consistent, eq]

private theorem rs_row {e : Nat} {f g : F → F} (hf : RS e f) (hg : RS e g)
    (a b : F) : RS e (row a b f g) := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  refine ⟨_, Nat.le_trans (UniPoly.addCoeffs_length_le (p.map (mul a)) (q.map (mul b))) ?_, ?_⟩
  · rw [List.length_map,List.length_map]
    exact Nat.max_le.mpr ⟨hp,hq⟩
  · intro x
    rw [UniPoly.evalCoeffs_add, UniPoly.evalCoeffs_scale, UniPoly.evalCoeffs_scale, ep, eq]
    rfl

private theorem errors_row {a b r s : F} (hinv : sub (mul a s) (mul b r) ≠ zero)
    (u v f g : F → F) :
    errors D (row a b u v) (row r s u v) (row a b f g) (row r s f g) = errors D u v f g := by
  have eq (x : F) : (row a b u v x = row a b f g x ∧ row r s u v x = row r s f g x) ↔
      (u x = f x ∧ v x = g x) := by
    constructor
    · rintro ⟨e₁,e₂⟩
      constructor
      · apply mul_left_cancel hinv
        have e (U V : F → F) : mul (sub (mul a s) (mul b r)) (U x) =
            sub (mul s (row a b U V x)) (mul b (row r s U V x)) := by unfold row; field_alg
        rw [e u v, e f g, e₁, e₂]
      · apply mul_left_cancel hinv
        have e (U V : F → F) : mul (sub (mul a s) (mul b r)) (V x) =
            sub (mul a (row r s U V x)) (mul r (row a b U V x)) := by unfold row; field_alg
        rw [e u v, e f g, e₁, e₂]
    · rintro ⟨e₁,e₂⟩
      simp only [row,e₁,e₂,and_self]
  simp only [errors,eq]

/-- In the original coordinates the two explanation words may each have
degree `ℓ`, but their slope combination must have degree strictly below `ℓ`. -/
theorem normalize_pretender {a b r s : F} (hinv : sub (mul a s) (mul b r) ≠ zero)
    (u v : F → F) (w : F × F) (c : Code F ℓ) :
    Pretender D d (row a b u v) (row r s u v) w c ↔
      D.countP (fun x => decide (add (mul (add a (mul (α w x) r)) (u x))
        (mul (add b (mul (α w x) s)) (v x)) ≠ c.val x)) ≤ d ∧
      ∀ f g, RS (ℓ+1) f → RS (ℓ+1) g → RS ℓ (row r s f g) →
        2 ≤ (errors D u v f g).countP (fun x =>
          decide (add (mul (add a (mul (α w x) r)) (u x))
            (mul (add b (mul (α w x) s)) (v x)) = c.val x)) := by
  simp only [Pretender, normalize_fold]
  apply and_congr_right
  intro _
  constructor
  · intro h f g hf hg hr
    have hh := h _ _ (rs_row hf hg a b) hr
    rwa [errors_row hinv] at hh
  · intro h f g hf hg
    let t := LawfulField.inv (sub (mul a s) (mul b r))
    let i := row (mul t s) (mul t (neg b)) f g
    let j := row (mul t (neg r)) (mul t a) f g
    have e₁ : row a b i j = f := by
      funext x
      apply Eq.trans _ (Dsig.Tactics.FieldAlg.mul_inv_mul_cancel_left _ (f x) hinv)
      unfold i j row t
      field_alg
    have e₂ : row r s i j = g := by
      funext x
      apply Eq.trans _ (Dsig.Tactics.FieldAlg.mul_inv_mul_cancel_left _ (g x) hinv)
      unfold i j row t
      field_alg
    have hg' : RS (ℓ+1) g := by
      obtain ⟨p,hp,ep⟩ := hg
      exact ⟨p, by omega,ep⟩
    have hh := h i j (rs_row hf hg' _ _) (rs_row hf hg' _ _) (by rw [e₂]; exact hg)
    rwa [← errors_row hinv, e₁, e₂] at hh

#assert_std_axioms normalize_fold normalize_replies normalize_pretender
/-! ## Witnesses -/

theorem mem_challenges {S : List F} {a b : F} :
    (a,b) ∈ challenges S ↔ a ∈ S ∧ b ∈ S := by
  simp [challenges]

private def constCode (k : F) : Code F 1 :=
  ⟨fun _ => k, [k], by simp, by intro x; simp [UniPoly.evalCoeffs, mul_zero, add_zero]⟩

/-- Even exact agreement of one affine fold with a codeword need not
recover a pair. At challenge zero the second row disappears, whereas
the identity function cannot agree with a constant at two positions. -/
theorem zero_pretender (hnd : D.Nodup) (hlen : 3 ≤ D.length) :
    Pretender D 0 (fun _ => zero) id (zero,zero) (constCode zero) := by
  have hf (x : F) : fold (fun _ => zero) id (zero,zero) x = (constCode zero).val x := by
    simp only [fold, α, constCode, mul_zero, add_zero, zero_mul]
  constructor
  · simp [hf]
  intro f g _ hg
  have he : ∀ x y, g x = g y := by
    obtain ⟨cs,hlen',ev⟩ := hg
    intro x y
    rw [← ev, ← ev]
    match cs, hlen' with
    | [],_ => rfl
    | [_],_ => simp only [UniPoly.evalCoeffs,mul_zero]
  let P := fun x => decide (¬ (zero = f x ∧ x = g x))
  have bound : D.countP (fun x => decide (¬ (P x = true))) ≤ 1 := by
    apply countP_le_one D hnd
    intro x y _ _ hx hy
    simp [P] at hx hy
    exact hx.2.trans ((he x y).trans hy.2.symm)
  have part := List.length_eq_countP_add_countP P (l := D)
  have hh : 2 ≤ (errors D (fun _ => zero) id f g).length := by
    rw [show errors D (fun _ => zero) id f g = D.filter P from rfl, ← List.countP_eq_length_filter]
    omega
  rw [List.countP_eq_length.mpr (fun x _ => decide_eq_true (hf x))]
  exact hh

/-- Three distinct challenges with a nonzero determinant. -/
private theorem charged_example (S : List F) :
    charged S ((zero,zero), constCode zero) ((one,zero), constCode zero)
      ((zero,one), constCode one) := by
  refine .inr ⟨zero, ?_⟩
  simp only [det, α, constCode, mul_zero, zero_mul, zero_add, sub_self, sub_zero, one_mul]
  exact fun h => zero_ne_one (eq_of_sub_eq_zero h)

#tooth zero_fold :
    Pretender [Fp61.zero, Fp61.one, Fp61.ofNat 2] 0 (fun _ => zero) id (zero,zero)
      (constCode zero) := zero_pretender (by decide +kernel) (by decide)

#assert_std_axioms mem_challenges zero_pretender charged_example zero_fold

end Dsig.Crypto.Beep.Affine
