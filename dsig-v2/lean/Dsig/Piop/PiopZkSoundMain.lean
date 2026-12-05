/-
# `Dsig.Piop.PiopZkSoundMain` — end-to-end soundness of `verifyZk` against `Dsig.Ir.SatEval`

Completes the hiding-mode soundness proof started in `Dsig.Piop.PiopZkSound` for arbitrary inverse
grouping `K` and arbitrary validated `evalChecks` (lifting `d.evalChecks = []`):

1. `Term F` multiplication (`mulTerms`) and term representations of `groupDen` and `groupFrac`.
2. Inverse-check soundness (`zk_inv_sound`): off `(G_ti - 1) + m + (1 + m · d_zk)` of `|S|`,
   every group of table `ti` satisfies `D_j(x) · psi_j(x, 0, 0) = 1` on every row `x < 2^n`.
3. Combined channel-check soundness (`zk_channel_sound` and `zk_channel_eval_sound`): replicated
   tables `repHat`, `mle_repHat`, `cubeSum_repHat`, `repEvalWeight`, `chanAllTerms`, and
   `Dsig.Piop.ZkEvalChecks.sum_evalTables_eq_checkSum` reduce the combined bus + eval channel
   sum-check to `B(lam) + Σ_{ci < E} eps^(ci + 1) · E_{ci}(rho) = 0`, bounding an unbalanced bus
   by `(B - 1) + E_active + (1 + (nMax + 2) d_zk)` and a failing eval check `c` by
   `evalCheckDegree d c + E + (1 + (nMax + 2) d_zk)`.
4. Placement inside `verifyZk` (`ZAdv`, `numChallengesZk`, `RunGoodZk`), the main theorems
   `piop_zk_sound` and `piop_zk_extract` against `SatEval`, and the second-phase theorems
   `piop_zk_sound_phase2` and `piop_zk_extract_phase2` against `SatEvalAt`.

Model scope: `Dsig.Piop.ZkVerifier` and this soundness proof model the `n + 2` blinded-column
shape `C^(x, z_0, z_1)` (matching `zk.rs` directly for all tables with `log_rows ≥ 3`; tables
with `log_rows ≤ 2` additionally pad blinding coordinates in Rust to `m = max(n + 2, 5)` for
multi-opening hiding).
-/
import Dsig.Piop.PiopZkSound
import Dsig.Piop.PiopZkGroup
import Dsig.Piop.PiopZkEvalChecks
import Dsig.Piop.PiopSoundSat
import Dsig.Piop.PiopSoundEval
import Dsig.Piop.PiopSoundPhase2
import Dsig.Tactics.FieldAlg

namespace Dsig.Piop.ZkSound

open Dsig.Ir Dsig.Piop.Twist Dsig.Piop.Verifier Dsig.Piop.ZkVerifier Dsig.Piop.ZkGroup
  Dsig.Piop.ZkEvalChecks CommRingOps LawfulCommRing LawfulIntegralDomain

set_option autoImplicit false
set_option linter.unusedSectionVars false

theorem mem_of_mem_zipIdx {α : Type} {l : List α} {a : α} {j : Nat} (h : (a, j) ∈ l.zipIdx) : a ∈ l :=
  List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp h)

/-! ## 1. `Term F` multiplication and algebraic helpers -/

section TermMul

variable {F : Type} [LawfulField F] [DecidableEq F]

theorem prodAt_append (a b : List (Factor F)) (x : Nat) :
    prodAt (a ++ b) x = mul (prodAt a x) (prodAt b x) := by
  induction a with
  | nil => exact (one_mul _).symm
  | cons f a ih =>
    show mul (f.tab x) (prodAt (a ++ b) x) = mul (mul (f.tab x) (prodAt a x)) (prodAt b x)
    rw [ih, mul_assoc]

theorem prodMle_append (a b : List (Factor F)) (rs : List F) :
    prodMle (a ++ b) rs = mul (prodMle a rs) (prodMle b rs) := by
  induction a with
  | nil => exact (one_mul _).symm
  | cons f a ih =>
    show mul (mle f.tab rs) (prodMle (a ++ b) rs) = mul (mul (mle f.tab rs) (prodMle a rs)) (prodMle b rs)
    rw [ih, mul_assoc]

/-- Product of two sums of `Term F`s. -/
def mulTerms (a b : List (Term F)) : List (Term F) :=
  a.flatMap (fun ta => b.map (fun tb => (mul ta.1 tb.1, ta.2 ++ tb.2)))

theorem evalTerms_append' (a b : List (Term F)) (x : Nat) :
    evalTerms (a ++ b) x = add (evalTerms a x) (evalTerms b x) := by
  induction a with
  | nil => exact (zero_add _).symm
  | cons t a ih =>
    show add (mul t.1 (prodAt t.2 x)) (evalTerms (a ++ b) x)
      = add (add (mul t.1 (prodAt t.2 x)) (evalTerms a x)) (evalTerms b x)
    rw [ih, add_assoc]

theorem evalTerms_mulTerms (a b : List (Term F)) (x : Nat) :
    evalTerms (mulTerms a b) x = mul (evalTerms a x) (evalTerms b x) := by
  induction a with
  | nil => exact (zero_mul _).symm
  | cons ta a ih =>
    show evalTerms (b.map (fun tb => (mul ta.1 tb.1, ta.2 ++ tb.2)) ++ mulTerms a b) x = _
    rw [evalTerms_append', ih]
    have hm : ∀ bs : List (Term F),
        evalTerms (bs.map (fun tb => (mul ta.1 tb.1, ta.2 ++ tb.2))) x
          = mul (mul ta.1 (prodAt ta.2 x)) (evalTerms bs x) := by
      intro bs
      induction bs with
      | nil => exact (mul_zero _).symm
      | cons tb bs ihb =>
        show add (mul (mul ta.1 tb.1) (prodAt (ta.2 ++ tb.2) x)) _ = mul _ (add _ _)
        rw [prodAt_append, ihb]
        field_alg
    rw [hm b]
    show add (mul (mul ta.1 (prodAt ta.2 x)) (evalTerms b x)) (mul (evalTerms a x) (evalTerms b x))
      = mul (add (mul ta.1 (prodAt ta.2 x)) (evalTerms a x)) (evalTerms b x)
    field_alg

theorem evalMle_mulTerms (a b : List (Term F)) (rs : List F) :
    evalMle (mulTerms a b) rs = mul (evalMle a rs) (evalMle b rs) := by
  induction a with
  | nil => exact (zero_mul _).symm
  | cons ta a ih =>
    show evalMle (b.map (fun tb => (mul ta.1 tb.1, ta.2 ++ tb.2)) ++ mulTerms a b) rs = _
    rw [evalMle_append, ih]
    have hm : ∀ bs : List (Term F),
        evalMle (bs.map (fun tb => (mul ta.1 tb.1, ta.2 ++ tb.2))) rs
          = mul (mul ta.1 (prodMle ta.2 rs)) (evalMle bs rs) := by
      intro bs
      induction bs with
      | nil => exact (mul_zero _).symm
      | cons tb bs ihb =>
        show add (mul (mul ta.1 tb.1) (prodMle (ta.2 ++ tb.2) rs)) _ = mul _ (add _ _)
        rw [prodMle_append, ihb]
        field_alg
    rw [hm b]
    show add (mul (mul ta.1 (prodMle ta.2 rs)) (evalMle b rs)) (mul (evalMle a rs) (evalMle b rs))
      = mul (add (mul ta.1 (prodMle ta.2 rs)) (evalMle a rs)) (evalMle b rs)
    field_alg

theorem mulTerms_valid {a b : List (Term F)} (ha : TermsValid a) (hb : TermsValid b) :
    TermsValid (mulTerms a b) := by
  intro t ht f hf
  simp only [mulTerms, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨ta, hta, tb, htb, rfl⟩ := ht
  rcases List.mem_append.mp hf with hf | hf
  · exact ha ta hta f hf
  · exact hb tb htb f hf

theorem mulTerms_deg {a b : List (Term F)} {d1 d2 : Nat}
    (ha : ∀ t ∈ a, ∀ i, termDeg t i ≤ d1) (hb : ∀ t ∈ b, ∀ i, termDeg t i ≤ d2) :
    ∀ t ∈ mulTerms a b, ∀ i, termDeg t i ≤ d1 + d2 := by
  intro t ht i
  simp only [mulTerms, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨ta, hta, tb, htb, rfl⟩ := ht
  unfold termDeg
  rw [List.filter_append, List.length_append]
  have h1 := ha ta hta i
  have h2 := hb tb htb i
  unfold termDeg at h1 h2
  omega

theorem prependF_valid (f : Factor F) (hf : f.Valid) {ts : List (Term F)} (h : TermsValid ts) :
    TermsValid (prependF f ts) := by
  intro t ht g hg
  simp only [prependF, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  rcases List.mem_cons.mp hg with rfl | hg
  · exact hf
  · exact h t' ht' g hg

theorem prependF_deg (f : Factor F) {ts : List (Term F)} {D : Nat}
    (h : ∀ t ∈ ts, ∀ i, termDeg t i ≤ D) :
    ∀ t ∈ prependF f ts, ∀ i, termDeg t i ≤ D + 1 := by
  intro t ht i
  simp only [prependF, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  have hi := h t' ht' i
  unfold termDeg at hi ⊢
  simp only [List.filter_cons]
  split <;> simp <;> omega

theorem termsValid_flatMap {α : Type} (f : α → List (Term F)) (l : List α)
    (h : ∀ a ∈ l, TermsValid (f a)) : TermsValid (l.flatMap f) := by
  intro t ht
  obtain ⟨a, ha, hta⟩ := List.mem_flatMap.mp ht
  exact h a ha t hta

theorem deg_flatMap {α : Type} (f : α → List (Term F)) (l : List α) (D : Nat)
    (h : ∀ a ∈ l, ∀ t ∈ f a, ∀ i, termDeg t i ≤ D) :
    ∀ t ∈ l.flatMap f, ∀ i, termDeg t i ≤ D := by
  intro t ht i
  obtain ⟨a, ha, hta⟩ := List.mem_flatMap.mp ht
  exact h a ha t hta i

theorem evalTerms_flatMap {α : Type} (f : α → List (Term F)) (x : Nat) : ∀ l : List α,
    evalTerms (l.flatMap f) x = Dsig.Piop.ZkVerifier.sumF (l.map (fun a => evalTerms (f a) x))
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, evalTerms_append', evalTerms_flatMap f x l]
    rfl

theorem evalMle_flatMap {α : Type} (f : α → List (Term F)) (rs : List F) : ∀ l : List α,
    evalMle (l.flatMap f) rs = Dsig.Piop.ZkVerifier.sumF (l.map (fun a => evalMle (f a) rs))
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, evalMle_append, evalMle_flatMap f rs l]
    rfl

/-- Lift an expression `e` over column tables `tab` to `Term F`s via `expand`. -/
def exprTerms (ι : Fp61 → F) (tab : String → Nat → F) (e : EmitExpr) : List (Term F) :=
  (expand ι e).map (fun (c, ns) => (c, ns.map (fun nm => Factor.full (tab nm))))

theorem prodAt_full_map (tab : String → Nat → F) (x : Nat) : ∀ ns : List String,
    prodAt (ns.map (fun nm => Factor.full (tab nm))) x = lprodF (ns.map (fun nm => tab nm x))
  | [] => rfl
  | nm :: ns => by
    show mul (tab nm x) (prodAt (ns.map _) x) = mul (tab nm x) (lprodF (ns.map _))
    rw [prodAt_full_map tab x ns]

theorem prodMle_full_map (tab : String → Nat → F) (rs : List F) : ∀ ns : List String,
    prodMle (ns.map (fun nm => Factor.full (tab nm))) rs = lprodF (ns.map (fun nm => mle (tab nm) rs))
  | [] => rfl
  | nm :: ns => by
    show mul (mle (tab nm) rs) (prodMle (ns.map _) rs) = mul (mle (tab nm) rs) (lprodF (ns.map _))
    rw [prodMle_full_map tab rs ns]

theorem evalTerms_exprTerms (ι : Fp61 → F) (tab : String → Nat → F) (e : EmitExpr) (x : Nat) :
    evalTerms (exprTerms ι tab e) x = evalF ι (fun nm => tab nm x) e := by
  rw [evalF_expand ι _ e]
  unfold exprTerms
  generalize expand ι e = ms
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    show add (mul m.1 (prodAt (m.2.map _) x)) (evalTerms (ms.map _) x)
      = add (mul m.1 (lprodF (m.2.map _))) (sumMono _ ms)
    rw [prodAt_full_map, ih]

theorem evalMle_exprTerms (ι : Fp61 → F) (tab : String → Nat → F) (e : EmitExpr) (rs : List F) :
    evalMle (exprTerms ι tab e) rs = evalF ι (fun nm => mle (tab nm) rs) e := by
  rw [evalF_expand ι _ e]
  unfold exprTerms
  generalize expand ι e = ms
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    show add (mul m.1 (prodMle (m.2.map _) rs)) (evalMle (ms.map _) rs)
      = add (mul m.1 (lprodF (m.2.map _))) (sumMono _ ms)
    rw [prodMle_full_map, ih]

theorem exprTerms_valid (ι : Fp61 → F) (tab : String → Nat → F) (e : EmitExpr) :
    TermsValid (exprTerms ι tab e) := by
  intro t ht f hf
  simp only [exprTerms, List.mem_map] at ht
  obtain ⟨⟨c, ns⟩, _, rfl⟩ := ht
  simp only [List.mem_map] at hf
  obtain ⟨nm, _, rfl⟩ := hf
  exact Factor.full_valid _

theorem exprTerms_deg (ι : Fp61 → F) (tab : String → Nat → F) (e : EmitExpr) :
    ∀ t ∈ exprTerms ι tab e, ∀ i, termDeg t i ≤ exprDegree e := by
  intro t ht i
  simp only [exprTerms, List.mem_map] at ht
  obtain ⟨⟨c, ns⟩, hm, rfl⟩ := ht
  have h1 := expand_deg ι e (c, ns) hm
  unfold termDeg
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_map]; exact h1)

/-- Terms for a bus term's denominator `alpha - Σ beta^k tuple_k`. -/
def denTerms (ι : Fp61 → F) (tab : String → Nat → F) (tm : Verifier.Term) (alpha : F) (bp : List F) :
    List (Term F) :=
  (alpha, []) :: (tm.tuple.zip bp).flatMap (fun (e, b) => scaleT (neg b) (exprTerms ι tab e))

theorem evalTerms_denTerms (ι : Fp61 → F) (tab : String → Nat → F) (tm : Verifier.Term)
    (alpha : F) (bp : List F) (x : Nat) :
    evalTerms (denTerms ι tab tm alpha bp) x = (leaf ι tm alpha bp (fun nm => tab nm x)).2 := by
  unfold denTerms leaf
  show add (mul alpha one) (evalTerms _ x) = sub alpha _
  rw [mul_one, evalTerms_flatMap, sub_eq_add_neg]
  congr 1
  generalize tm.tuple.zip bp = l
  induction l with
  | nil => exact (neg_zero F).symm
  | cons eb l ih =>
    show add (evalTerms (scaleT (neg eb.2) (exprTerms ι tab eb.1)) x)
        (Dsig.Piop.ZkVerifier.sumF (l.map (fun a => evalTerms (scaleT (neg a.2) (exprTerms ι tab a.1)) x)))
      = neg (add (mul eb.2 (evalF ι (fun nm => tab nm x) eb.1))
        ((l.map (fun (e, b) => mul b (evalF ι (fun nm => tab nm x) e))).foldr add zero))
    rw [evalTerms_scaleT, evalTerms_exprTerms, ih, neg_add, neg_mul]

theorem evalMle_denTerms (ι : Fp61 → F) (tab : String → Nat → F) (tm : Verifier.Term)
    (alpha : F) (bp : List F) (rs : List F) :
    evalMle (denTerms ι tab tm alpha bp) rs
      = (leaf ι tm alpha bp (fun nm => mle (tab nm) rs)).2 := by
  unfold denTerms leaf
  show add (mul alpha one) (evalMle _ rs) = sub alpha _
  rw [mul_one, evalMle_flatMap, sub_eq_add_neg]
  congr 1
  generalize tm.tuple.zip bp = l
  induction l with
  | nil => exact (neg_zero F).symm
  | cons eb l ih =>
    show add (evalMle (scaleT (neg eb.2) (exprTerms ι tab eb.1)) rs)
        (Dsig.Piop.ZkVerifier.sumF (l.map (fun a => evalMle (scaleT (neg a.2) (exprTerms ι tab a.1)) rs)))
      = neg (add (mul eb.2 (evalF ι (fun nm => mle (tab nm) rs) eb.1))
        ((l.map (fun (e, b) => mul b (evalF ι (fun nm => mle (tab nm) rs) e))).foldr add zero))
    rw [evalMle_scaleT, evalMle_exprTerms, ih, neg_add, neg_mul]

theorem denTerms_valid (ι : Fp61 → F) (tab : String → Nat → F) (tm : Verifier.Term)
    (alpha : F) (bp : List F) : TermsValid (denTerms ι tab tm alpha bp) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · intro _ hf; cases hf
  · exact termsValid_flatMap _ _ (fun _ _ => termsValid_scaleT _ (exprTerms_valid ι tab _)) t ht

theorem denTerms_deg (ι : Fp61 → F) (tab : String → Nat → F) (tm : Verifier.Term)
    (alpha : F) (bp : List F) (haff : TermAffine tm) :
    ∀ t ∈ denTerms ι tab tm alpha bp, ∀ i, termDeg t i ≤ 1 := by
  intro t ht i
  rcases List.mem_cons.mp ht with rfl | ht
  · simp [termDeg]
  · refine deg_flatMap _ _ 1 (fun eb heb => scaleT_deg _ (fun t' ht' j =>
      Nat.le_trans (exprTerms_deg ι tab eb.1 t' ht' j) (haff.2 eb.1 (List.of_mem_zip heb).1))) t ht i

/-- Terms for `groupDen`: `Π_{bk ∈ g} den_bk`. -/
def groupDenTerms (ι : Fp61 → F) (d : CanonicalDescriptor) (tab : String → Nat → F)
    (alpha : F) (bp : List F) (g : List (Nat × Nat)) : List (Term F) :=
  g.foldl (fun acc bk => mulTerms acc (denTerms ι tab (termAt d bk) alpha bp)) [(one, [])]

theorem evalTerms_groupDenTerms (ι : Fp61 → F) (d : CanonicalDescriptor) (tab : String → Nat → F)
    (alpha : F) (bp : List F) (g : List (Nat × Nat)) (x : Nat) :
    evalTerms (groupDenTerms ι d tab alpha bp g) x
      = groupDen ι d alpha bp (fun nm => tab nm x) g := by
  have h : ∀ (g : List (Nat × Nat)) (acc : List (Term F)),
      evalTerms (g.foldl (fun a bk => mulTerms a (denTerms ι tab (termAt d bk) alpha bp)) acc) x
        = g.foldl (fun a bk => mul a (leaf ι (termAt d bk) alpha bp (fun nm => tab nm x)).2)
            (evalTerms acc x) := by
    intro g
    induction g with
    | nil => intro _; rfl
    | cons bk g ih =>
      intro acc
      rw [List.foldl_cons, List.foldl_cons, ih, evalTerms_mulTerms, evalTerms_denTerms]
  unfold groupDenTerms groupDen
  rw [h g [(one, [])]]
  have e1 : evalTerms ([(one, [])] : List (Term F)) x = one := by
    show add (mul one one) zero = one; rw [mul_one, add_zero]
  rw [e1]

theorem evalMle_groupDenTerms (ι : Fp61 → F) (d : CanonicalDescriptor) (tab : String → Nat → F)
    (alpha : F) (bp : List F) (g : List (Nat × Nat)) (rs : List F) :
    evalMle (groupDenTerms ι d tab alpha bp g) rs
      = groupDen ι d alpha bp (fun nm => mle (tab nm) rs) g := by
  have h : ∀ (g : List (Nat × Nat)) (acc : List (Term F)),
      evalMle (g.foldl (fun a bk => mulTerms a (denTerms ι tab (termAt d bk) alpha bp)) acc) rs
        = g.foldl (fun a bk => mul a (leaf ι (termAt d bk) alpha bp (fun nm => mle (tab nm) rs)).2)
            (evalMle acc rs) := by
    intro g
    induction g with
    | nil => intro _; rfl
    | cons bk g ih =>
      intro acc
      rw [List.foldl_cons, List.foldl_cons, ih, evalMle_mulTerms, evalMle_denTerms]
  unfold groupDenTerms groupDen
  rw [h g [(one, [])]]
  have e1 : evalMle ([(one, [])] : List (Term F)) rs = one := by
    show add (mul one one) zero = one; rw [mul_one, add_zero]
  rw [e1]

theorem groupDenTerms_valid (ι : Fp61 → F) (d : CanonicalDescriptor) (tab : String → Nat → F)
    (alpha : F) (bp : List F) (g : List (Nat × Nat)) :
    TermsValid (groupDenTerms ι d tab alpha bp g) := by
  have h : ∀ (g : List (Nat × Nat)) (acc : List (Term F)), TermsValid acc →
      TermsValid (g.foldl (fun a bk => mulTerms a (denTerms ι tab (termAt d bk) alpha bp)) acc) := by
    intro g
    induction g with
    | nil => intro _ ha; exact ha
    | cons bk g ih =>
      intro acc ha
      rw [List.foldl_cons]
      exact ih _ (mulTerms_valid ha (denTerms_valid ι tab _ alpha bp))
  exact h g [(one, [])] (fun t ht f hf => by
    simp only [List.mem_singleton] at ht; subst ht; cases hf)

theorem groupDenTerms_deg (ι : Fp61 → F) (d : CanonicalDescriptor) (tab : String → Nat → F)
    (alpha : F) (bp : List F) (g : List (Nat × Nat)) (haff : ∀ bk ∈ g, TermAffine (termAt d bk)) :
    ∀ t ∈ groupDenTerms ι d tab alpha bp g, ∀ i, termDeg t i ≤ g.length := by
  have h : ∀ (g : List (Nat × Nat)) (acc : List (Term F)) (D : Nat),
      (∀ bk ∈ g, TermAffine (termAt d bk)) →
      (∀ t ∈ acc, ∀ i, termDeg t i ≤ D) →
      ∀ t ∈ g.foldl (fun a bk => mulTerms a (denTerms ι tab (termAt d bk) alpha bp)) acc,
        ∀ i, termDeg t i ≤ D + g.length := by
    intro g
    induction g with
    | nil => intro acc D _ ha t ht i; simpa using ha t ht i
    | cons bk g ih =>
      intro acc D haff ha
      rw [List.foldl_cons, List.length_cons]
      have h1 := ih (mulTerms acc (denTerms ι tab (termAt d bk) alpha bp)) (D + 1)
        (fun x hx => haff x (List.mem_cons_of_mem _ hx))
        (mulTerms_deg ha (denTerms_deg ι tab _ alpha bp (haff bk List.mem_cons_self)))
      intro t ht i
      have := h1 t ht i
      omega
  have := h g [(one, [])] 0 haff (fun t ht i => by
    simp only [List.mem_singleton] at ht; subst ht; simp [termDeg])
  unfold groupDenTerms
  simpa only [Nat.zero_add] using this

/-- Terms for `groupFrac`: `(N_terms, D_terms)`. -/
def groupFracTerms (ι : Fp61 → F) (d : CanonicalDescriptor) (tab : String → Nat → F)
    (lp : List F) (alpha : F) (bp : List F) (g : List (Nat × Nat)) : List (Term F) × List (Term F) :=
  g.foldl (fun (nd : List (Term F) × List (Term F)) bk =>
    let nt := exprTerms ι tab (termAt d bk).num
    let dt := denTerms ι tab (termAt d bk) alpha bp
    (mulTerms nd.1 dt ++ mulTerms (scaleT (lp.getD bk.1 zero) nt) nd.2, mulTerms nd.2 dt))
    ([], [(one, [])])

theorem evalTerms_groupFracTerms (ι : Fp61 → F) (d : CanonicalDescriptor) (tab : String → Nat → F)
    (lp : List F) (alpha : F) (bp : List F) (g : List (Nat × Nat)) (x : Nat) :
    (evalTerms (groupFracTerms ι d tab lp alpha bp g).1 x,
     evalTerms (groupFracTerms ι d tab lp alpha bp g).2 x)
      = groupFrac ι d lp alpha bp (fun nm => tab nm x) g := by
  have h : ∀ (g : List (Nat × Nat)) (nd : List (Term F) × List (Term F)),
      let res := g.foldl (fun (nd : List (Term F) × List (Term F)) bk =>
        let nt := exprTerms ι tab (termAt d bk).num
        let dt := denTerms ι tab (termAt d bk) alpha bp
        (mulTerms nd.1 dt ++ mulTerms (scaleT (lp.getD bk.1 zero) nt) nd.2, mulTerms nd.2 dt)) nd
      (evalTerms res.1 x, evalTerms res.2 x)
        = g.foldl (fun (nd : F × F) bk =>
            let (n, den) := leaf ι (termAt d bk) alpha bp (fun nm => tab nm x)
            (add (mul nd.1 den) (mul (mul (lp.getD bk.1 zero) n) nd.2), mul nd.2 den))
            (evalTerms nd.1 x, evalTerms nd.2 x) := by
    intro g
    induction g with
    | nil => intro _; rfl
    | cons bk g ih =>
      intro nd
      dsimp only
      rw [List.foldl_cons, List.foldl_cons, ih]
      congr 1
      apply Prod.ext <;> dsimp only
      · rw [evalTerms_append', evalTerms_mulTerms, evalTerms_mulTerms, evalTerms_scaleT,
          evalTerms_exprTerms, evalTerms_denTerms]; rfl
      · rw [evalTerms_mulTerms, evalTerms_denTerms]
  have e1 : evalTerms ([(one, [])] : List (Term F)) x = one := by
    show add (mul one one) zero = one; rw [mul_one, add_zero]
  have h0 := h g ([], [(one, [])])
  dsimp only at h0
  rw [show evalTerms ([] : List (Term F)) x = zero from rfl, e1] at h0
  exact h0

theorem evalMle_groupFracTerms (ι : Fp61 → F) (d : CanonicalDescriptor) (tab : String → Nat → F)
    (lp : List F) (alpha : F) (bp : List F) (g : List (Nat × Nat)) (rs : List F) :
    (evalMle (groupFracTerms ι d tab lp alpha bp g).1 rs,
     evalMle (groupFracTerms ι d tab lp alpha bp g).2 rs)
      = groupFrac ι d lp alpha bp (fun nm => mle (tab nm) rs) g := by
  have h : ∀ (g : List (Nat × Nat)) (nd : List (Term F) × List (Term F)),
      let res := g.foldl (fun (nd : List (Term F) × List (Term F)) bk =>
        let nt := exprTerms ι tab (termAt d bk).num
        let dt := denTerms ι tab (termAt d bk) alpha bp
        (mulTerms nd.1 dt ++ mulTerms (scaleT (lp.getD bk.1 zero) nt) nd.2, mulTerms nd.2 dt)) nd
      (evalMle res.1 rs, evalMle res.2 rs)
        = g.foldl (fun (nd : F × F) bk =>
            let (n, den) := leaf ι (termAt d bk) alpha bp (fun nm => mle (tab nm) rs)
            (add (mul nd.1 den) (mul (mul (lp.getD bk.1 zero) n) nd.2), mul nd.2 den))
            (evalMle nd.1 rs, evalMle nd.2 rs) := by
    intro g
    induction g with
    | nil => intro _; rfl
    | cons bk g ih =>
      intro nd
      dsimp only
      rw [List.foldl_cons, List.foldl_cons, ih]
      congr 1
      apply Prod.ext <;> dsimp only
      · rw [evalMle_append, evalMle_mulTerms, evalMle_mulTerms, evalMle_scaleT,
          evalMle_exprTerms, evalMle_denTerms]; rfl
      · rw [evalMle_mulTerms, evalMle_denTerms]
  have e1 : evalMle ([(one, [])] : List (Term F)) rs = one := by
    show add (mul one one) zero = one; rw [mul_one, add_zero]
  have h0 := h g ([], [(one, [])])
  dsimp only at h0
  rw [show evalMle ([] : List (Term F)) rs = zero from rfl, e1] at h0
  exact h0

theorem groupFracTerms_valid_deg (ι : Fp61 → F) (d : CanonicalDescriptor) (tab : String → Nat → F)
    (lp : List F) (alpha : F) (bp : List F) (g : List (Nat × Nat))
    (haff : ∀ bk ∈ g, TermAffine (termAt d bk)) :
    TermsValid (groupFracTerms ι d tab lp alpha bp g).1 ∧
    (∀ t ∈ (groupFracTerms ι d tab lp alpha bp g).1, ∀ i, termDeg t i ≤ g.length) := by
  have h : ∀ (g : List (Nat × Nat)) (nd : List (Term F) × List (Term F)) (D : Nat),
      (∀ bk ∈ g, TermAffine (termAt d bk)) →
      TermsValid nd.1 → TermsValid nd.2 →
      (∀ t ∈ nd.1, ∀ i, termDeg t i ≤ D) → (∀ t ∈ nd.2, ∀ i, termDeg t i ≤ D) →
      let res := g.foldl (fun (nd : List (Term F) × List (Term F)) bk =>
        let nt := exprTerms ι tab (termAt d bk).num
        let dt := denTerms ι tab (termAt d bk) alpha bp
        (mulTerms nd.1 dt ++ mulTerms (scaleT (lp.getD bk.1 zero) nt) nd.2, mulTerms nd.2 dt)) nd
      TermsValid res.1 ∧ TermsValid res.2 ∧
      (∀ t ∈ res.1, ∀ i, termDeg t i ≤ D + g.length) ∧
      (∀ t ∈ res.2, ∀ i, termDeg t i ≤ D + g.length) := by
    intro g
    induction g with
    | nil => intro nd D _ hv1 hv2 hd1 hd2; exact ⟨hv1, hv2, by simpa using hd1, by simpa using hd2⟩
    | cons bk g ih =>
      intro nd D haff hv1 hv2 hd1 hd2
      dsimp only
      rw [List.foldl_cons, List.length_cons]
      have hbk := haff bk List.mem_cons_self
      have hntv := termsValid_scaleT (lp.getD bk.1 zero) (exprTerms_valid ι tab (termAt d bk).num)
      have hdtv := denTerms_valid ι tab (termAt d bk) alpha bp
      have hntd : ∀ t ∈ scaleT (lp.getD bk.1 zero) (exprTerms ι tab (termAt d bk).num),
          ∀ i, termDeg t i ≤ 1 :=
        scaleT_deg _ (fun t ht i => Nat.le_trans (exprTerms_deg ι tab _ t ht i) hbk.1)
      have hdtd := denTerms_deg ι tab (termAt d bk) alpha bp hbk
      have h1 := ih (mulTerms nd.1 (denTerms ι tab (termAt d bk) alpha bp) ++
          mulTerms (scaleT (lp.getD bk.1 zero) (exprTerms ι tab (termAt d bk).num)) nd.2,
          mulTerms nd.2 (denTerms ι tab (termAt d bk) alpha bp)) (D + 1)
        (fun x hx => haff x (List.mem_cons_of_mem _ hx))
        (termsValid_append (mulTerms_valid hv1 hdtv) (mulTerms_valid hntv hv2))
        (mulTerms_valid hv2 hdtv)
        (fun t ht i => by
          rcases List.mem_append.mp ht with ht | ht
          · exact mulTerms_deg hd1 hdtd t ht i
          · have := mulTerms_deg hntd hd2 t ht i; omega)
        (mulTerms_deg hd2 hdtd)
      exact ⟨h1.1, h1.2.1, fun t ht i => by have := h1.2.2.1 t ht i; omega,
        fun t ht i => by have := h1.2.2.2 t ht i; omega⟩
  have h0 := h g ([], [(one, [])]) 0 haff (fun _ h => by cases h)
    (fun t ht f hf => by simp only [List.mem_singleton] at ht; subst ht; cases hf)
    (fun _ h => by cases h)
    (fun t ht i => by simp only [List.mem_singleton] at ht; subst ht; simp [termDeg])
  dsimp only at h0
  unfold groupFracTerms
  exact ⟨h0.1, by simpa only [Nat.zero_add] using h0.2.2.1⟩

end TermMul

/-! ## 2. Combined `psi` tables and `readPsi` -/

section PsiTable

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (limb : Nat → F)
  (Psi : Nat → Nat → Nat → Fp61)

/-- The combined blinded inverse table of group `g`: `Σ_{l < 5} limb_l · Psi(g, l, j)`. -/
def psiTab (g : Nat) : Nat → F := fun j =>
  combine limb ((List.range 5).map (fun l => ι (Psi g l j)))

theorem mle_sumF_list {α : Type} (f : α → Nat → F) (pt : List F) : ∀ l : List α,
    mle (fun j => Dsig.Piop.ZkVerifier.sumF (l.map (fun a => f a j))) pt
      = Dsig.Piop.ZkVerifier.sumF (l.map (fun a => mle (f a) pt))
  | [] => mle_const zero pt
  | a :: l => by
    show mle (fun j => add (f a j) (Dsig.Piop.ZkVerifier.sumF (l.map (fun a => f a j)))) pt
      = add (mle (f a) pt) (Dsig.Piop.ZkVerifier.sumF (l.map (fun a => mle (f a) pt)))
    rw [mle_add, mle_sumF_list f pt l]

theorem mle_psiTab (g : Nat) (pt : List F) :
    mle (psiTab ι limb Psi g) pt
      = combine limb ((List.range 5).map (fun l => mle (fun j => ι (Psi g l j)) pt)) := by
  unfold psiTab combine
  have h1 : ∀ j, (List.range 5).map (fun l => mul (limb l)
        (((List.range 5).map (fun l => ι (Psi g l j))).getD l zero))
      = (List.range 5).map (fun l => mul (limb l) (ι (Psi g l j))) := by
    intro j
    apply List.map_congr_left
    intro l hl
    have hlt := List.mem_range.mp hl
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
      Option.map_some, Option.getD_some]
  have h2 : (List.range 5).map (fun l => mul (limb l)
        (((List.range 5).map (fun l => mle (fun j => ι (Psi g l j)) pt)).getD l zero))
      = (List.range 5).map (fun l => mul (limb l) (mle (fun j => ι (Psi g l j)) pt)) := by
    apply List.map_congr_left
    intro l hl
    have hlt := List.mem_range.mp hl
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
      Option.map_some, Option.getD_some]
  simp only [h1, h2]
  rw [mle_sumF_list (fun l j => mul (limb l) (ι (Psi g l j))) pt (List.range 5)]
  congr 1
  apply List.map_congr_left
  intro l _
  exact mle_scale (limb l) (fun j => ι (Psi g l j)) pt

theorem readPsi_true (P : List F → Nat → List F) (G group0 : Nat) (pt : List F)
    (label : List UInt8) (s s' : ISt F) (psi : List F) (pcl : List (PsiClaim F))
    (h : readPsi limb (zInteractive P) G group0 pt label s = .ok ((psi, pcl), s'))
    (hcl : ∀ cl ∈ pcl, cl.value = mle (fun j => ι (Psi cl.group cl.limb j)) cl.point)
    (k : Nat) (hk : k < G) :
    psi.getD k zero = mle (psiTab ι limb Psi (group0 + k)) pt ∧ s' = ⟨s.pre, s.rest, s.k + 1⟩ := by
  unfold readPsi at h
  simp only [zInteractive_recv] at h
  by_cases hl : (P s.pre s.k).length = 5 * G
  · rw [ite_eq_left hl] at h
    simp only [bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨hpsi, hpcl⟩, hs'⟩ := h
    refine ⟨?_, hs'.symm⟩
    rw [← hpsi, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some, mle_psiTab]
    congr 1
    apply List.map_congr_left
    intro l hl'
    have hlt := List.mem_range.mp hl'
    have hmem : (⟨group0 + k, l, pt, (P s.pre s.k).getD (5 * k + l) zero⟩ : PsiClaim F) ∈ pcl := by
      rw [← hpcl]
      exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk,
        List.mem_map.mpr ⟨l, hl', rfl⟩⟩
    exact hcl _ hmem
  · rw [ite_eq_right hl] at h; cases h

end PsiTable

/-! ## 3. One table's masked inverse check (`invZ`) -/

section ZkInverse

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (limb : Nat → F)
  (d : CanonicalDescriptor) (pub Chat : TableAssignment) (Gc Psi : Nat → Nat → Nat → Fp61)
  (P : List F → Nat → List F) (K ti group0 : Nat)

/-- The summand of table `ti`'s masked inverse check:
`slice · eq(tau, ·) · Σ_j iota^j · (groupDen_j(C^) · psi_j - 1)`. -/
def invTerms (alpha : F) (bp tau ip : List F) : List (Term F) :=
  let gs := groupsAt d K ti
  prependF (Factor.full (sliceTab (zkTable d ti).logRows))
    (prependF (Factor.full (eqTab tau))
      (gs.zipIdx.flatMap (fun (g, j) =>
        scaleT (ip.getD j zero)
          (prependF (Factor.full (psiTab ι limb Psi (group0 + j)))
            (groupDenTerms ι d (zkHat ι d pub Chat ti) alpha bp g) ++ [(neg one, [])]))))

/-- The batched inverse residual on the slice, zero off it. -/
def invGTab (alpha : F) (bp ip : List F) : Nat → F :=
  let gs := groupsAt d K ti
  fun x => mul (sliceTab (zkTable d ti).logRows x)
    (Dsig.Piop.ZkVerifier.sumF (gs.zipIdx.map (fun (g, j) =>
      mul (ip.getD j zero)
        (sub (mul (groupDen ι d alpha bp (fun nm => zkHat ι d pub Chat ti nm x) g)
          (psiTab ι limb Psi (group0 + j) x)) one))))

theorem cubeSum_invTerms (alpha : F) (bp tau ip : List F) :
    cubeSum (invTerms ι limb d pub Chat Psi K ti group0 alpha bp tau ip) tau.length
      = mle (invGTab ι limb d pub Chat Psi K ti group0 alpha bp ip) tau := by
  rw [← sum_eq_mul_eq_mle]
  unfold cubeSum
  apply sumTo_congr
  intro x _
  unfold invTerms invGTab
  rw [evalTerms_prependF, evalTerms_prependF, evalTerms_flatMap]
  show mul (sliceTab _ x) (mul (eqTab tau x) _) = mul (eqTab tau x) (mul (sliceTab _ x) _)
  rw [← mul_assoc, ← mul_assoc, mul_comm (sliceTab _ x), mul_assoc, mul_assoc]
  congr 2
  congr 1
  apply List.map_congr_left
  intro gj _
  obtain ⟨g, j⟩ := gj
  rw [evalTerms_scaleT, evalTerms_append', evalTerms_prependF, evalTerms_groupDenTerms]
  dsimp only
  show mul (ip.getD j zero) (add (mul (psiTab ι limb Psi (group0 + j) x) _) (add (mul (neg one) one) zero)) = _
  field_alg

theorem evalMle_invTerms (alpha : F) (bp tau ip rs : List F)
    (htau : tau.length = rs.length) :
    evalMle (invTerms ι limb d pub Chat Psi K ti group0 alpha bp tau ip) rs
      = mul (mul (mle (sliceTab (zkTable d ti).logRows) rs) (eqPt tau rs))
          (Dsig.Piop.ZkVerifier.sumF ((groupsAt d K ti).zipIdx.map (fun (g, j) =>
            mul (ip.getD j zero)
              (sub (mul (groupDen ι d alpha bp (fun nm => mle (zkHat ι d pub Chat ti nm) rs) g)
                (mle (psiTab ι limb Psi (group0 + j)) rs)) one)))) := by
  unfold invTerms
  rw [evalMle_prependF, evalMle_prependF, evalMle_flatMap]
  dsimp only [Factor.full]
  rw [mle_eqTab tau rs htau, eqPt_eq, mul_assoc]
  congr 1
  congr 1
  congr 1
  apply List.map_congr_left
  intro gj _
  obtain ⟨g, j⟩ := gj
  rw [evalMle_scaleT, evalMle_append, evalMle_prependF, evalMle_groupDenTerms]
  dsimp only
  show mul (ip.getD j zero) (add (mul (mle (psiTab ι limb Psi (group0 + j)) rs) _) (add (mul (neg one) one) zero)) = _
  field_alg

theorem invTerms_valid (alpha : F) (bp tau ip : List F) :
    TermsValid (invTerms ι limb d pub Chat Psi K ti group0 alpha bp tau ip) := by
  apply prependF_valid _ (Factor.full_valid _)
  apply prependF_valid _ (Factor.full_valid _)
  apply termsValid_flatMap
  intro ⟨g, j⟩ _
  apply termsValid_scaleT
  apply termsValid_append
  · exact prependF_valid _ (Factor.full_valid _) (groupDenTerms_valid ι d _ alpha bp g)
  · intro t ht f hf; simp only [List.mem_singleton] at ht; subst ht; cases hf

theorem invTerms_deg (alpha : F) (bp tau ip : List F)
    (haff : ∀ bk ∈ termsOf d ti, TermAffine (termAt d bk)) :
    ∀ t ∈ invTerms ι limb d pub Chat Psi K ti group0 alpha bp tau ip,
      ∀ i, termDeg t i ≤ 3 + maxGroup d K ti := by
  have h1 : ∀ t ∈ (groupsAt d K ti).zipIdx.flatMap (fun (g, j) =>
        scaleT (ip.getD j zero)
          (prependF (Factor.full (psiTab ι limb Psi (group0 + j)))
            (groupDenTerms ι d (zkHat ι d pub Chat ti) alpha bp g) ++ [(neg one, [])])),
      ∀ i, termDeg t i ≤ 1 + maxGroup d K ti := by
    apply deg_flatMap
    intro ⟨g, j⟩ hgj
    have hgm : g ∈ groupsAt d K ti := mem_of_mem_zipIdx hgj
    have hgaff : ∀ bk ∈ g, TermAffine (termAt d bk) := fun bk hbk =>
      haff bk (by
        rw [← groupsOf_flatten K (termsOf d ti)]
        exact List.mem_flatten.mpr ⟨g, hgm, hbk⟩)
    have hgl : g.length ≤ maxGroup d K ti := by
      unfold maxGroup
      have hle := le_foldr_max List.length (groupsAt d K ti) g hgm
      have hfold : ∀ (l : List Nat) (a b : Nat), a ≤ b → l.foldr max a ≤ l.foldr max b := by
        intro l; induction l with
        | nil => intro _ _ h; exact h
        | cons x l ih => intro a b h; simp only [List.foldr_cons]; have := ih a b h; omega
      exact Nat.le_trans hle (hfold _ 0 1 (Nat.zero_le 1))
    apply scaleT_deg
    intro t ht i
    rcases List.mem_append.mp ht with ht | ht
    · have := prependF_deg (Factor.full (psiTab ι limb Psi (group0 + j)))
        (groupDenTerms_deg ι d _ alpha bp g hgaff) t ht i
      omega
    · simp only [List.mem_singleton] at ht; subst ht; simp [termDeg]
  have h2 := prependF_deg (Factor.full (eqTab tau)) h1
  have h3 := prependF_deg (Factor.full (sliceTab (zkTable d ti).logRows)) h2
  intro t ht i
  have := h3 t ht i
  omega

/-- Table `ti`'s masked inverse check accepts and its claims hold on `(Chat, Gc, Psi)`. -/
def InvZGood (alpha : F) (bp : List F) (slot0 : Nat) (pre0 : List F) (k0 : Nat)
    (more u : List F) : Bool :=
  match invZ ι limb (zInteractive P) d pub K alpha bp ti slot0 group0 ⟨pre0, u ++ more, k0⟩ with
  | .ok (cls, _) => decide (ZkClaimsOk ι limb d pub Chat Gc Psi cls)
  | .error _ => false

theorem invZGood_masked (alpha : F) (bp : List F) (slot0 : Nat) (pre0 : List F) (k0 : Nat)
    (more : List F) (io : F) (tau : List F) (rho : F) (rs : List F)
    (htau : tau.length = mOf d ti) (hrs : rs.length = mOf d ti)
    (h : InvZGood ι limb d pub Chat Gc Psi P K ti group0 alpha bp slot0 pre0 k0 more
      (io :: (tau ++ rho :: rs)) = true) :
    MaskedGood (node ι) (dzkOf (3 + maxGroup d K ti))
      (invTerms ι limb d pub Chat Psi K ti group0 alpha bp tau (powers io (groupsAt d K ti).length))
      (zkMasks ι limb Gc slot0 (mOf d ti) (ellOf (3 + maxGroup d K ti)))
      ((P (pre0 ++ [io] ++ tau) k0).getD 0 zero)
      (fun rho q => P (pre0 ++ [io] ++ tau ++ [rho] ++ q) (k0 + 1 + q.length)) (rho :: rs) = true := by
  have hD : 0 < dzkOf (3 + maxGroup d K ti) := by
    have := (dzkOf_spec (3 + maxGroup d K ti)).1; omega
  unfold InvZGood invZ at h
  simp only [List.cons_append, List.append_assoc, zInteractive_draw, bind, Except.bind] at h
  rw [← htau, drawN_zInteractive] at h
  simp only at h
  unfold maskedSc at h
  simp only [zInteractive_count, zInteractive_recv, bind, Except.bind] at h
  by_cases h1 : (P (pre0 ++ [io] ++ tau) k0).length = 1
  · rw [ite_eq_left h1] at h
    simp only [zInteractive_draw] at h
    have hsc := scZ_interactive ι P _ hD (pre0 ++ [io] ++ tau ++ [rho]) more (k0 + 1) rs []
      (mul rho ((P (pre0 ++ [io] ++ tau) k0).getD 0 zero))
    simp only [List.append_nil, List.length_nil, Nat.add_zero] at hsc
    rw [htau, ← hrs, hsc] at h
    unfold MaskedGood
    simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
    cases hrun : scRunRust (node ι) (fun q => P (pre0 ++ [io] ++ tau ++ [rho] ++ q) (k0 + 1 + q.length))
        (fun _ => dzkOf (3 + maxGroup d K ti)) [] (mul rho ((P (pre0 ++ [io] ++ tau) k0).getD 0 zero)) rs with
    | none => rw [hrun] at h; simp at h
    | some c =>
      rw [hrun] at h
      simp only at h
      by_cases h2 : (P (pre0 ++ [io] ++ tau ++ [rho] ++ rs) (k0 + 1 + rs.length)).length = rs.length
      · rw [ite_eq_left h2] at h
        simp only [List.nil_append] at h
        generalize hre : readZ ι (zInteractive P) d pub ti _ rs labelInvCol _ = re at h
        rcases re with e | ⟨⟨value, cls⟩, s'⟩
        · simp at h
        · simp only at h
          generalize hrp : readPsi limb (zInteractive P) (groupsAt d K ti).length group0 rs labelInvPsi s' = rp at h
          rcases rp with e | ⟨⟨psi, pcl⟩, s''⟩
          · simp at h
          · simp only at h
            generalize hge : P (pre0 ++ [io] ++ tau ++ [rho] ++ rs) (k0 + 1 + rs.length) = ge at h h2
            by_cases hchk : sub c (mul rho (Dsig.Piop.ZkVerifier.sumF ge)) =
                mul (mul (eqPt tau rs) (sliceMask (zkTable d ti).logRows rs))
                  (Dsig.Piop.ZkVerifier.sumF ((groupsAt d K ti).zipIdx.map (fun (g, j) =>
                    mul ((powers io (groupsAt d K ti).length).getD j zero)
                      (sub (mul (groupDen ι d alpha bp (envOf (zkTable d ti) value) g) (psi.getD j zero)) one))))
            · rw [ite_eq_left hchk] at h
              have hcl : ZkClaimsOk ι limb d pub Chat Gc Psi _ := of_decide_eq_true h
              apply decide_eq_true
              have hmask : maskVal (zkMasks ι limb Gc slot0 (mOf d ti)
                  (ellOf (3 + maxGroup d K ti))) 0 rs = Dsig.Piop.ZkVerifier.sumF ge := by
                unfold zkMasks
                rw [List.range_eq_range', maskVal_range', list_eq_range_getD ge, h2, hrs,
                  ← List.range_eq_range']
                congr 1
                apply List.map_congr_left
                intro i hi
                rw [List.mem_range] at hi
                have hmem := hcl.2.1 ⟨slot0 + i, ellOf (3 + maxGroup d K ti), rs.getD i zero, ge.getD i zero⟩ (by
                  show _ ∈ List.map _ _
                  rw [zipIdx_zip_map rs ge h2.symm (fun r g i =>
                    (⟨slot0 + i, ellOf (3 + maxGroup d K ti), r, g⟩ : LibraClaim F))]
                  exact List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
                have hmem' : ge.getD i zero
                    = libraEval ι limb Gc (slot0 + i) (ellOf (3 + maxGroup d K ti)) (rs.getD i zero) := hmem
                rw [hmem', libraEval_eq]
              have hle : (zkTable d ti).logRows ≤ rs.length := by rw [hrs]; exact logRows_le_mOf d ti
              rw [hmask, hchk, evalMle_invTerms ι limb d pub Chat Psi K ti group0 alpha bp tau _ _ (by rw [htau, hrs])]
              rw [mle_sliceTab_gen _ rs hle, mul_comm (eqPt tau rs) (sliceMask (zkTable d ti).logRows rs)]
              congr 1
              congr 1
              apply List.map_congr_left
              intro ⟨g, j⟩ hgj
              dsimp only
              have hjlt : j < (groupsAt d K ti).length := by
                have := List.mem_zipIdx hgj; omega
              have hgm : g ∈ groupsAt d K ti := mem_of_mem_zipIdx hgj
              have hps := (readPsi_true ι limb Psi P _ group0 _ _ _ _ psi pcl hrp hcl.2.2 j hjlt).1
              rw [hps]
              congr 2
              congr 1
              unfold groupDen
              have hfl : ∀ (l : List (Nat × Nat)) (acc : F), (∀ bk ∈ l, bk ∈ termsOf d ti) →
                  l.foldl (fun a bk => mul a (leaf ι (termAt d bk) alpha bp (envOf (zkTable d ti) value)).2) acc
                  = l.foldl (fun a bk => mul a (leaf ι (termAt d bk) alpha bp
                      (fun nm => mle (zkHat ι d pub Chat ti nm) rs)).2) acc := by
                intro l
                induction l with
                | nil => intro _ _; rfl
                | cons bk l ih =>
                  intro acc hl
                  rw [List.foldl_cons, List.foldl_cons]
                  have heq : leaf ι (termAt d bk) alpha bp (envOf (zkTable d ti) value)
                      = leaf ι (termAt d bk) alpha bp (fun nm => mle (zkHat ι d pub Chat ti nm) rs) := by
                    apply leaf_congr
                    intro nm hnm
                    show value (colIdx _ nm) = _
                    apply (readZ_true ι d pub Chat P ti _ rs hle _ _ _ value cls hre hcl.1 _ _).1
                    by_cases hlt : colIdx (zkTable d ti) nm < (zkTable d ti).columns.length
                    · left
                      simp only [refsOf, List.mem_filter, List.mem_range, hlt, true_and,
                        List.contains_iff_mem, List.mem_map]
                      exact ⟨nm, List.mem_flatMap.mpr ⟨bk, hl bk List.mem_cons_self, hnm⟩, rfl⟩
                    · right; omega
                  rw [heq]
                  exact ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
              exact hfl g one (fun bk hbk => by
                rw [← groupsOf_flatten K (termsOf d ti)]
                exact List.mem_flatten.mpr ⟨g, hgm, hbk⟩)
            · rw [ite_eq_right hchk] at h; simp at h
      · rw [ite_eq_right h2] at h; simp at h
  · rw [ite_eq_right h1] at h; simp at h

/-- **Masked inverse-check soundness.** If some group `j` of table `ti` violates
`D_j(x) · psi_j(x, 0, …, 0) = 1` on some row `x < 2^n`, then `InvZGood` holds on at most
`(G_ti - 1) + m + (1 + m · d_zk)` of `|S|`. -/
theorem zk_inv_sound (hι : NodeEmb ι) (S : List F) (hS : S.Nodup) (alpha : F) (bp : List F)
    (slot0 : Nat) (pre0 : List F) (k0 : Nat) (more : List F)
    (haff : ∀ bk ∈ termsOf d ti, TermAffine (termAt d bk))
    (hdeg : dzkOf (3 + maxGroup d K ti) + 1 ≤ p61)
    (hbad : ∃ j, ∃ hj : j < (groupsAt d K ti).length, ∃ x, x < 2 ^ (zkTable d ti).logRows ∧
      mul (groupDen ι d alpha bp (fun nm => zkHat ι d pub Chat ti nm x) ((groupsAt d K ti)[j]))
        (psiTab ι limb Psi (group0 + j) x) ≠ one) :
    ((tuples S (1 + mOf d ti + (1 + mOf d ti))).filter
        (InvZGood ι limb d pub Chat Gc Psi P K ti group0 alpha bp slot0 pre0 k0 more)).length * S.length
      ≤ ((groupsAt d K ti).length - 1 + mOf d ti
          + (1 + mOf d ti * dzkOf (3 + maxGroup d K ti)))
        * S.length ^ (1 + mOf d ti + (1 + mOf d ti)) := by
  obtain ⟨j0, hj0, x0, hx0, hne⟩ := hbad
  have hslice : sliceTab (F := F) (zkTable d ti).logRows x0 = one := by
    show (if x0 < 2 ^ (zkTable d ti).logRows then (one : F) else zero) = one
    rw [ite_eq_left hx0]
  have hle : (zkTable d ti).logRows ≤ mOf d ti := logRows_le_mOf d ti
  generalize hn : mOf d ti = m at hle ⊢
  have hx0m : x0 < 2 ^ m := by
    have : 2 ^ (zkTable d ti).logRows ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hle
    omega
  let gs := groupsAt d K ti
  let G := gs.length
  let ip : F → List F := fun io => powers io G
  let cs : List F := gs.zipIdx.map (fun (g, j) =>
    sub (mul (groupDen ι d alpha bp (fun nm => zkHat ι d pub Chat ti nm x0) g)
      (psiTab ι limb Psi (group0 + j) x0)) one)
  let D := dzkOf (3 + maxGroup d K ti)
  have hsum_eval : ∀ io : F,
      Dsig.Piop.ZkVerifier.sumF (gs.zipIdx.map (fun (g, j) =>
        mul ((powers io G).getD j zero)
          (sub (mul (groupDen ι d alpha bp (fun nm => zkHat ι d pub Chat ti nm x0) g)
            (psiTab ι limb Psi (group0 + j) x0)) one)))
      = UniPoly.evalCoeffs cs io := by
    intro io
    have hzp : ∀ (l : List F) (k : Nat),
        Dsig.Piop.ZkVerifier.sumF ((l.zipIdx k).map (fun (v, j) => mul ((powers io (k + l.length)).getD j zero) v))
        = mul (ringPow io k) (UniPoly.evalCoeffs l io) := by
      intro l
      induction l with
      | nil => intro k; exact (mul_zero _).symm
      | cons v l ih =>
        intro k
        simp only [List.zipIdx_cons, List.map_cons, List.length_cons]
        show add (mul ((powers io (k + (l.length + 1))).getD k zero) v)
            (Dsig.Piop.ZkVerifier.sumF ((l.zipIdx (k + 1)).map (fun (v, j) => mul ((powers io (k + (l.length + 1))).getD j zero) v)))
          = mul (ringPow io k) (add v (mul io (UniPoly.evalCoeffs l io)))
        have hlen : k + (l.length + 1) = (k + 1) + l.length := by omega
        rw [powers_getD io _ k (by omega), hlen, ih (k + 1), left_distrib]
        congr 1
        rw [show ringPow io (k + 1) = mul (ringPow io k) io by
          rw [ringPow_add_exp]; show mul _ (mul io one) = mul _ io; rw [mul_one], mul_assoc]
    have hmap : gs.zipIdx.map (fun (g, j) =>
          mul ((powers io G).getD j zero)
            (sub (mul (groupDen ι d alpha bp (fun nm => zkHat ι d pub Chat ti nm x0) g)
              (psiTab ι limb Psi (group0 + j) x0)) one))
        = (cs.zipIdx 0).map (fun (v, j) => mul ((powers io (0 + cs.length)).getD j zero) v) := by
      apply List.ext_getElem (by simp [cs])
      intro i h1 h2
      have hi : i < gs.length := by simp at h1; exact h1
      simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, cs, G, List.length_map,
        List.length_zipIdx]
    rw [hmap, hzp cs 0]
    show mul one _ = _
    rw [one_mul]
  let A1 : List F → Bool := fun u =>
    decide (invGTab ι limb d pub Chat Psi K ti group0 alpha bp (ip (u.getD 0 zero)) x0 = zero)
  have hA1 : ((tuples S 1).filter A1).length * S.length ≤ (G - 1) * S.length ^ 1 := by
    rw [tuples_one_filter, Nat.pow_one]
    apply Nat.mul_le_mul_right
    have hne' : sub (mul (groupDen ι d alpha bp (fun nm => zkHat ι d pub Chat ti nm x0) gs[j0])
        (psiTab ι limb Psi (group0 + j0) x0)) one ≠ zero := fun h0 => hne (eq_of_sub_eq_zero h0)
    have hmem_cs : sub (mul (groupDen ι d alpha bp (fun nm => zkHat ι d pub Chat ti nm x0) gs[j0])
        (psiTab ι limb Psi (group0 + j0) x0)) one ∈ cs :=
      List.mem_map.mpr ⟨(gs[j0], j0), List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj0), rfl⟩
    have hroots := schwartzZippel_roots_le_deg (G - 1) ⟨cs⟩ S hS
      (by show cs.length ≤ G - 1 + 1; simp only [cs, List.length_map, List.length_zipIdx, G]; omega)
      ⟨_, hmem_cs, hne'⟩
    refine Nat.le_trans (Nat.le_of_eq ?_) hroots
    congr 1
    apply List.filter_congr
    intro io _
    apply decide_eq_decide.mpr
    show mul (sliceTab (zkTable d ti).logRows x0)
        (Dsig.Piop.ZkVerifier.sumF (gs.zipIdx.map (fun (g, j) =>
          mul ((powers io G).getD j zero)
            (sub (mul (groupDen ι d alpha bp (fun nm => zkHat ι d pub Chat ti nm x0) g)
              (psiTab ι limb Psi (group0 + j) x0)) one)))) = zero
      ↔ UniPoly.evalCoeffs cs io = zero
    rw [hslice, one_mul, hsum_eval io]
  let B : List F → Bool := fun u =>
    A1 (u.take 1) || decide (mle (invGTab ι limb d pub Chat Psi K ti group0 alpha bp (ip (u.getD 0 zero))) (u.drop 1) = zero)
  have hB := count_compose S 1 m (G - 1) m A1 B hA1 (fun p hp hAp => by
    obtain ⟨io, τ, rfl, hτ⟩ := tuples_cons_of_mem S 0 p hp
    simp only [tuples, List.mem_singleton] at hτ
    subst hτ
    have hcongr : (tuples S m).filter (fun s => B ([io] ++ s))
        = (tuples S m).filter (fun s =>
            decide (mle (invGTab ι limb d pub Chat Psi K ti group0 alpha bp (ip io)) s = zero)) := by
      apply List.filter_congr; intro s _; show (A1 [io] || _) = _; rw [hAp]; simp
    rw [hcongr]
    apply mle_zero_count S hS _ m
    refine ⟨x0, hx0m, fun h0 => ?_⟩
    have : A1 [io] = true := decide_eq_true h0
    rw [hAp] at this; cases this)
  have hC := count_compose S (1 + m) (1 + m) (G - 1 + m) (1 + m * D) B
    (InvZGood ι limb d pub Chat Gc Psi P K ti group0 alpha bp slot0 pre0 k0 more) hB (fun p hp hBp => by
      obtain ⟨io, τ, rfl, hτ⟩ := tuples_cons_of_mem S m p (by rwa [Nat.add_comm] at hp)
      have hτl : τ.length = m := tuples_length S m τ hτ
      have hmz : mle (invGTab ι limb d pub Chat Psi K ti group0 alpha bp (ip io)) τ ≠ zero := by
        intro h0
        have : B (io :: τ) = true := by
          show (A1 [io] || _) = true
          simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, h0, decide_true, Bool.or_true]
        rw [hBp] at this; cases this
      have hF : cubeSum (invTerms ι limb d pub Chat Psi K ti group0 alpha bp τ (ip io)) m ≠ zero := by
        rw [← hτl, cubeSum_invTerms]; exact hmz
      have hspec := dzkOf_spec (3 + maxGroup d K ti)
      have hsc := masked_sumcheck_sound S hS (node ι) hι.map_zero hι.map_one m D
        (nodesDistinct_of_emb ι hι _ hdeg)
        (invTerms ι limb d pub Chat Psi K ti group0 alpha bp τ (ip io))
        (invTerms_valid ι limb d pub Chat Psi K ti group0 alpha bp τ (ip io))
        (fun t ht i => Nat.le_trans (invTerms_deg ι limb d pub Chat Psi K ti group0 alpha bp τ (ip io) haff t ht i) hspec.1)
        (zkMasks ι limb Gc slot0 m (ellOf (3 + maxGroup d K ti))) (by simp [zkMasks])
        (fun q hq => by
          simp only [zkMasks, List.mem_map] at hq
          obtain ⟨i, _, rfl⟩ := hq
          have := libraPoly_length ι limb Gc (slot0 + i) (ellOf (3 + maxGroup d K ti))
          omega)
        ((P (pre0 ++ [io] ++ τ) k0).getD 0 zero)
        (fun rho q => P (pre0 ++ [io] ++ τ ++ [rho] ++ q) (k0 + 1 + q.length)) hF
      refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ ?_)) hsc
      intro u hu hgood
      obtain ⟨rho, rs, rfl, hrs⟩ := tuples_cons_of_mem S m u (by rwa [Nat.add_comm] at hu)
      have hrl : rs.length = m := tuples_length S m rs hrs
      have := invZGood_masked ι limb d pub Chat Gc Psi P K ti group0 alpha bp slot0 pre0 k0 more
        io τ rho rs (by rw [hτl, hn]) (by rw [hrl, hn]) (by rw [List.cons_append] at hgood; exact hgood)
      rw [hn] at this
      exact this)
  exact hC

end ZkInverse

/-! ## 4. Replicated tables and the channel check (`channelZ`) -/

section ZkChannel

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (limb : Nat → F)
  (d : CanonicalDescriptor) (pub Chat : TableAssignment) (Gc Psi : Nat → Nat → Nat → Fp61)
  (P : List F → Nat → List F) (K : Nat)

/-- Replicate an `(n_t + 2)`-variable table `f` across the middle `n_max - n_t` variables to an
`(n_max + 2)`-variable table: bit positions `0..n_t` select row `lo`, bits `n_max..n_max+2`
select slice `z`, middle bits are ignored. -/
def repHat (n_t n_max : Nat) (f : Nat → F) : Nat → F :=
  fun j => f (j % 2 ^ n_t + 2 ^ n_t * (j / 2 ^ n_max))

theorem mle_repHat (n_t n_max : Nat) (hle : n_t ≤ n_max) (f : Nat → F)
    (ptb : List F) (hpt : ptb.length = n_max + 2) :
    mle (repHat n_t n_max f) ptb
      = mle f (ptb.take n_t ++ (ptb.drop n_max).take 2) := by
  let xs := ptb.take n_t
  let mid := (ptb.drop n_t).take (n_max - n_t)
  let zs := ptb.drop n_max
  have hxs : xs.length = n_t := by simp [xs]; omega
  have hmid : mid.length = n_max - n_t := by simp [mid]; omega
  have hzs : zs.length = 2 := by simp [zs]; omega
  have hsplit : ptb = xs ++ mid ++ zs := by
    have h1 : ptb = ptb.take n_t ++ ptb.drop n_t := (List.take_append_drop n_t ptb).symm
    have h2 : ptb.drop n_t = (ptb.drop n_t).take (n_max - n_t) ++ (ptb.drop n_t).drop (n_max - n_t) :=
      (List.take_append_drop (n_max - n_t) _).symm
    have h3 : (ptb.drop n_t).drop (n_max - n_t) = ptb.drop n_max := by
      rw [List.drop_drop, Nat.add_sub_cancel' hle]
    rw [h1, h2, h3, List.append_assoc]
  have hzs2 : zs.take 2 = zs := List.take_of_length_le (by omega)
  rw [show (ptb.drop n_max).take 2 = zs from hzs2]
  conv => lhs; rw [hsplit, List.append_assoc, mle_append, hxs]
  conv => rhs; rw [show ptb.take n_t = xs from rfl, mle_append, hxs]
  have hin : (fun hi => mle (fun lo => repHat n_t n_max f (lo + 2 ^ n_t * hi)) xs)
      = fun hi => mle (fun lo => f (lo + 2 ^ n_t * (hi / 2 ^ (n_max - n_t)))) xs := by
    funext hi
    apply mle_congr
    intro lo hlo
    rw [hxs] at hlo
    unfold repHat
    have hp : 0 < 2 ^ n_t := Nat.two_pow_pos n_t
    have hmod : (lo + 2 ^ n_t * hi) % 2 ^ n_t = lo := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
    have hdiv : (lo + 2 ^ n_t * hi) / 2 ^ n_max = hi / 2 ^ (n_max - n_t) := by
      have hpow : 2 ^ n_max = 2 ^ n_t * 2 ^ (n_max - n_t) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' hle]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [hmod, hdiv]
  rw [hin, mle_append, hmid]
  congr 1
  funext z
  rw [← mle_const (mle (fun lo => f (lo + 2 ^ n_t * z)) xs) mid]
  apply mle_congr
  intro m hm
  rw [hmid] at hm
  have hp : 0 < 2 ^ (n_max - n_t) := Nat.two_pow_pos _
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hm, Nat.zero_add]

theorem sumTo_const_two_pow (hι : FpHom ι) (c : F) : ∀ e,
    sumTo (fun _ => c) (2 ^ e) = mul (ringPow (ι (Fp61.ofNat 2)) e) c
  | 0 => by
    show add zero c = mul one c; rw [zero_add, one_mul]
  | e + 1 => by
    rw [Nat.pow_succ, Nat.mul_two, sumTo_add_len, sumTo_const_two_pow hι c e]
    show add (mul (ringPow (ι (Fp61.ofNat 2)) e) c) (mul (ringPow (ι (Fp61.ofNat 2)) e) c)
      = mul (mul (ι (Fp61.ofNat 2)) (ringPow (ι (Fp61.ofNat 2)) e)) c
    have h2 : ι (Fp61.ofNat 2) = add one one := by
      have : Fp61.ofNat 2 = add (one : Fp61) one := by decide
      rw [this, hι.map_add, show ι (one : Fp61) = one from hι.map_one]
    rw [h2, right_distrib, one_mul, right_distrib]

theorem cubeSum_slice_rep (hι : FpHom ι) (n_t n_max : Nat) (hle : n_t ≤ n_max) (g : Nat → F) :
    sumTo (fun j => mul (sliceTab n_max j) (g (j % 2 ^ n_t + 2 ^ n_t * (j / 2 ^ n_max)))) (2 ^ (n_max + 2))
      = mul (ringPow (ι (Fp61.ofNat 2)) (n_max - n_t)) (sumTo g (2 ^ n_t)) := by
  have hsplit : 2 ^ (n_max + 2) = 2 ^ n_max + (3 * 2 ^ n_max) := by
    rw [Nat.pow_add]; omega
  rw [hsplit, sumTo_add_len]
  have hzero : sumTo (fun j => mul (sliceTab n_max (2 ^ n_max + j))
      (g ((2 ^ n_max + j) % 2 ^ n_t + 2 ^ n_t * ((2 ^ n_max + j) / 2 ^ n_max)))) (3 * 2 ^ n_max) = zero := by
    apply sumTo_eq_zero; intro j _
    have hst : sliceTab (F := F) n_max (2 ^ n_max + j) = zero := by
      show (if 2 ^ n_max + j < 2 ^ n_max then (one : F) else zero) = zero
      rw [ite_eq_right (by omega)]
    rw [hst, zero_mul]
  rw [hzero, add_zero]
  have hpow : 2 ^ n_max = 2 ^ n_t * 2 ^ (n_max - n_t) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hle]
  rw [hpow, sumTo_mul_split']
  have hinner : ∀ hi, hi < 2 ^ (n_max - n_t) →
      sumTo (fun lo => mul (sliceTab n_max (lo + 2 ^ n_t * hi))
        (g ((lo + 2 ^ n_t * hi) % 2 ^ n_t + 2 ^ n_t * ((lo + 2 ^ n_t * hi) / 2 ^ n_max)))) (2 ^ n_t)
      = sumTo g (2 ^ n_t) := by
    intro hi hhi
    apply sumTo_congr; intro lo hlo
    have hlt : lo + 2 ^ n_t * hi < 2 ^ n_max := by
      rw [hpow]
      have : 2 ^ n_t * hi + 2 ^ n_t ≤ 2 ^ n_t * 2 ^ (n_max - n_t) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hst : sliceTab (F := F) n_max (lo + 2 ^ n_t * hi) = one := by
      show (if lo + 2 ^ n_t * hi < 2 ^ n_max then (one : F) else zero) = one
      rw [ite_eq_left hlt]
    rw [hst, one_mul, Nat.div_eq_of_lt hlt, Nat.mul_zero, Nat.add_zero,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  have heq : sumTo (fun hi => sumTo (fun lo => mul (sliceTab n_max (lo + 2 ^ n_t * hi))
        (g ((lo + 2 ^ n_t * hi) % 2 ^ n_t + 2 ^ n_t * ((lo + 2 ^ n_t * hi) / 2 ^ n_max)))) (2 ^ n_t))
        (2 ^ (n_max - n_t))
      = sumTo (fun _ => sumTo g (2 ^ n_t)) (2 ^ (n_max - n_t)) :=
    sumTo_congr (2 ^ (n_max - n_t)) hinner
  simp only [← hpow]
  exact heq.trans (sumTo_const_two_pow ι hι _ _)

theorem cubeSum_repSliceTab (hι : FpHom ι) (n_t r_t n_max : Nat)
    (hnr : n_t ≤ r_t) (hrn : r_t ≤ n_max) (g : Nat → F) :
    sumTo (fun j => mul (repHat r_t n_max (sliceTab n_t) j)
      (g (j % 2 ^ r_t + 2 ^ r_t * (j / 2 ^ n_max)))) (2 ^ (n_max + 2))
    = mul (ringPow (ι (Fp61.ofNat 2)) (n_max - r_t)) (sumTo g (2 ^ n_t)) := by
  have hpow_le : 2 ^ n_t ≤ 2 ^ r_t := Nat.pow_le_pow_right (by decide) hnr
  have hcongr : ∀ j, j < 2 ^ (n_max + 2) →
      mul (repHat r_t n_max (sliceTab n_t) j) (g (j % 2 ^ r_t + 2 ^ r_t * (j / 2 ^ n_max)))
      = mul (sliceTab n_max j)
          ((fun r => mul (sliceTab n_t r) (g r)) (j % 2 ^ r_t + 2 ^ r_t * (j / 2 ^ n_max))) := by
    intro j _
    by_cases hj : j < 2 ^ n_max
    · have hst : sliceTab (F := F) n_max j = one := by
        show (if j < 2 ^ n_max then (one : F) else zero) = one; rw [ite_eq_left hj]
      rw [hst, one_mul]; rfl
    · have hst : sliceTab (F := F) n_max j = zero := by
        show (if j < 2 ^ n_max then (one : F) else zero) = zero; rw [ite_eq_right hj]
      have hdiv : 1 ≤ j / 2 ^ n_max := Nat.div_pos (by omega) (Nat.two_pow_pos n_max)
      have hge : ¬ (j % 2 ^ r_t + 2 ^ r_t * (j / 2 ^ n_max) < 2 ^ n_t) := by
        have : 2 ^ r_t ≤ 2 ^ r_t * (j / 2 ^ n_max) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hrep : repHat r_t n_max (sliceTab (F := F) n_t) j = zero := by
        show (if j % 2 ^ r_t + 2 ^ r_t * (j / 2 ^ n_max) < 2 ^ n_t then (one : F) else zero) = zero
        rw [ite_eq_right hge]
      rw [hst, hrep, zero_mul, zero_mul]
  rw [sumTo_congr _ hcongr,
    cubeSum_slice_rep ι hι r_t n_max hrn (fun r => mul (sliceTab n_t r) (g r))]
  congr 1
  have hsp : 2 ^ r_t = 2 ^ n_t + (2 ^ r_t - 2 ^ n_t) := by omega
  rw [hsp, sumTo_add_len]
  have h1 : sumTo (fun r => mul (sliceTab n_t r) (g r)) (2 ^ n_t) = sumTo g (2 ^ n_t) := by
    apply sumTo_congr; intro r hr
    have hst : sliceTab (F := F) n_t r = one := by
      show (if r < 2 ^ n_t then (one : F) else zero) = one; rw [ite_eq_left hr]
    rw [hst, one_mul]
  have h2 : sumTo (fun r => mul (sliceTab n_t (2 ^ n_t + r)) (g (2 ^ n_t + r))) (2 ^ r_t - 2 ^ n_t) = zero := by
    apply sumTo_eq_zero; intro r _
    have hst : sliceTab (F := F) n_t (2 ^ n_t + r) = zero := by
      show (if 2 ^ n_t + r < 2 ^ n_t then (one : F) else zero) = zero; rw [ite_eq_right (by omega)]
    rw [hst, zero_mul]
  rw [h1, h2, add_zero]

/-- Replicated slice selector of table `ti` over `nMax d + 2` variables. -/
def repSliceTab (ti : Nat) : Nat → F :=
  repHat (rOf d ti) (nMax d) (sliceTab (zkTable d ti).logRows)

/-- Replicated column table of table `ti` over `nMax d + 2` variables. -/
def repZkHat (ti : Nat) : String → Nat → F :=
  fun nm => repHat (rOf d ti) (nMax d) (zkHat ι d pub Chat ti nm)

/-- Replicated combined `psi` table of group `g` on table `ti`. -/
def repPsiTab (ti g : Nat) : Nat → F :=
  repHat (rOf d ti) (nMax d) (psiTab ι limb Psi g)

/-- The summand of the channel check (`evalChecks = []`) over `nMax d + 2` variables. -/
def chanTerms (lp : List F) (alpha : F) (bp : List F) : List (Term F) :=
  (groupOffsets d K (gkrTables d) 0).flatMap (fun (ti, group0) =>
    let invRep := LawfulField.inv (ringPow (ι (Fp61.ofNat 2)) (nMax d - rOf d ti))
    prependF (Factor.full (repSliceTab d ti))
      ((groupsAt d K ti).zipIdx.flatMap (fun (g, j) =>
        scaleT invRep
          (prependF (Factor.full (repPsiTab ι limb d Psi ti (group0 + j)))
            (groupFracTerms ι d (repZkHat ι d pub Chat ti) lp alpha bp g).1))))

theorem chanTerms_valid (lp : List F) (alpha : F) (bp : List F)
    (haff : ∀ ti ∈ gkrTables d, ∀ bk ∈ termsOf d ti, TermAffine (termAt d bk)) :
    TermsValid (chanTerms ι limb d pub Chat Psi K lp alpha bp) := by
  have hmem_go : ∀ (ts : List Nat) (o : Nat) (p : Nat × Nat),
      p ∈ groupOffsets d K ts o → p.1 ∈ ts := by
    intro ts; induction ts with
    | nil => intro _ _ h; cases h
    | cons ti ts ih =>
      intro o p h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ h)
  apply termsValid_flatMap
  intro ⟨ti, group0⟩ hgo
  have hti : ti ∈ gkrTables d := hmem_go (gkrTables d) 0 _ hgo
  apply prependF_valid _ (Factor.full_valid _)
  apply termsValid_flatMap
  intro ⟨g, j⟩ hgj
  have hgm : g ∈ groupsAt d K ti := mem_of_mem_zipIdx hgj
  have hgaff : ∀ bk ∈ g, TermAffine (termAt d bk) := fun bk hbk =>
    haff ti hti bk (by rw [← groupsOf_flatten K (termsOf d ti)]; exact List.mem_flatten.mpr ⟨g, hgm, hbk⟩)
  apply termsValid_scaleT
  exact prependF_valid _ (Factor.full_valid _)
    (groupFracTerms_valid_deg ι d _ lp alpha bp g hgaff).1

theorem chanTerms_deg (lp : List F) (alpha : F) (bp : List F)
    (haff : ∀ ti ∈ gkrTables d, ∀ bk ∈ termsOf d ti, TermAffine (termAt d bk)) :
    ∀ t ∈ chanTerms ι limb d pub Chat Psi K lp alpha bp, ∀ i, termDeg t i ≤ chanDeg d K := by
  have hmem_go : ∀ (ts : List Nat) (o : Nat) (p : Nat × Nat),
      p ∈ groupOffsets d K ts o → p.1 ∈ ts := by
    intro ts; induction ts with
    | nil => intro _ _ h; cases h
    | cons ti ts ih =>
      intro o p h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ h)
  have hfold : ∀ (l : List Nat) (a b : Nat), a ≤ b → l.foldr max a ≤ l.foldr max b := by
    intro l; induction l with
    | nil => intro _ _ h; exact h
    | cons x l ih => intro a b h; simp only [List.foldr_cons]; have := ih a b h; omega
  apply deg_flatMap
  intro ⟨ti, group0⟩ hgo
  have hti : ti ∈ gkrTables d := hmem_go (gkrTables d) 0 _ hgo
  have h1 : ∀ t ∈ (groupsAt d K ti).zipIdx.flatMap (fun (g, j) =>
      scaleT (LawfulField.inv (ringPow (ι (Fp61.ofNat 2)) (nMax d - rOf d ti)))
        (prependF (Factor.full (repPsiTab ι limb d Psi ti (group0 + j)))
          (groupFracTerms ι d (repZkHat ι d pub Chat ti) lp alpha bp g).1)),
      ∀ i, termDeg t i ≤ 1 + ((gkrTables d).map (maxGroup d K)).foldr max 1 := by
    apply deg_flatMap
    intro ⟨g, j⟩ hgj
    have hgm : g ∈ groupsAt d K ti := mem_of_mem_zipIdx hgj
    have hgaff : ∀ bk ∈ g, TermAffine (termAt d bk) := fun bk hbk =>
      haff ti hti bk (by rw [← groupsOf_flatten K (termsOf d ti)]; exact List.mem_flatten.mpr ⟨g, hgm, hbk⟩)
    have hgl : g.length ≤ maxGroup d K ti :=
      Nat.le_trans (le_foldr_max List.length (groupsAt d K ti) g hgm) (hfold _ 0 1 (Nat.zero_le 1))
    have hmg : maxGroup d K ti ≤ ((gkrTables d).map (maxGroup d K)).foldr max 1 :=
      Nat.le_trans (le_foldr_max (maxGroup d K) (gkrTables d) ti hti) (hfold _ 0 1 (Nat.zero_le 1))
    apply scaleT_deg
    intro t ht i
    have := prependF_deg (Factor.full (repPsiTab ι limb d Psi ti (group0 + j)))
      (groupFracTerms_valid_deg ι d _ lp alpha bp g hgaff).2 t ht i
    omega
  have h2 := prependF_deg (Factor.full (repSliceTab d ti)) h1
  intro t ht i
  have := h2 t ht i
  unfold chanDeg; omega

theorem logRows_le_nMax (ti : Nat) (hti : ti < d.tables.length) :
    (zkTable d ti).logRows ≤ nMax d := by
  unfold nMax zkTable
  cases hd : d.tables with
  | nil => rw [hd] at hti; simp at hti
  | cons _ _ =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
    rw [← hd]
    exact Nat.le_trans (le_foldr_max (·.logRows) d.tables _ (getD_mem_tables d hti)) (Nat.le_max_left _ _)

theorem rOf_le_nMax (ti : Nat) (hti : ti < d.tables.length) :
    rOf d ti ≤ nMax d := by
  have h1 := logRows_le_nMax d ti hti
  have h2 : minBlindedRowVars ≤ nMax d := by unfold nMax; exact Nat.le_max_right _ _
  unfold rOf rowVars zkTable at *
  omega

/-- All inverse checks hold on the `z = 0` slice of every GKR table. -/
def SliceInvOk (alpha : F) (bp : List F) : Prop :=
  ∀ p ∈ groupOffsets d K (gkrTables d) 0,
    ∀ gj ∈ (groupsAt d K p.1).zipIdx,
      ∀ x, x < 2 ^ (zkTable d p.1).logRows →
        mul (groupDen ι d alpha bp (fun nm => zkHat ι d pub Chat p.1 nm x) gj.1)
          (psiTab ι limb Psi (p.2 + gj.2) x) = one

instance (alpha : F) (bp : List F) : Decidable (SliceInvOk ι limb d pub Chat Psi K alpha bp) := by
  unfold SliceInvOk; exact inferInstance

/-- `2^e ≠ 0` in `F` for `e ≤ 24` (since `2^24 < p61` and `FpHom ι`). -/
theorem two_pow_ne_zero (hι : FpHom ι) (e : Nat) (he : e ≤ 24) :
    ringPow (ι (Fp61.ofNat 2)) e ≠ zero := by
  have hpow : ringPow (ι (Fp61.ofNat 2)) e = ι (Fp61.ofNat (2 ^ e)) := by
    induction e with
    | zero => exact hι.map_one.symm
    | succ e ih =>
      show mul (ι (Fp61.ofNat 2)) (ringPow _ e) = _
      rw [ih (by omega), ← hι.map_mul]
      congr 1
      have hlt : 2 ^ (e + 1) < p61 := by
        have : 2 ^ (e + 1) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by omega)
        unfold p61; omega
      have h2 : 2 < p61 := by unfold p61; omega
      have hlt' : 2 ^ e < p61 := by
        have : 2 ^ e ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
        unfold p61; omega
      have hval : (mul (Fp61.ofNat 2) (Fp61.ofNat (2 ^ e))).val = (Fp61.ofNat (2 ^ (e + 1))).val := by
        show ((2 % p61) * ((2 ^ e) % p61)) % p61 = 2 ^ (e + 1) % p61
        rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt hlt', Nat.pow_succ, Nat.mul_comm]
      cases hA : mul (Fp61.ofNat 2) (Fp61.ofNat (2 ^ e))
      cases hB : Fp61.ofNat (2 ^ (e + 1))
      rw [hA, hB] at hval
      simp only at hval
      subst hval
      rfl
  rw [hpow]
  intro h0
  have hinj := fpHom_injective hι (h0.trans hι.map_zero.symm)
  have hv := congrArg Fp61.val hinj
  have hlt : 2 ^ e < p61 := by
    have : 2 ^ e ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) he
    unfold p61; omega
  have hpos : 0 < 2 ^ e := Nat.two_pow_pos e
  have h1 : (Fp61.ofNat (2 ^ e)).val = 2 ^ e := by simp [Fp61.ofNat, Nat.mod_eq_of_lt hlt]
  have h2 : (Fp61.ofNat 0).val = 0 := rfl
  rw [h1, h2] at hv
  omega

/-- Under `SliceInvOk`, the cube sum of `chanTerms` is `Σ_{b < B} lambda^b · Σ_{rows of b} num / den`. -/
theorem cubeSum_chanTerms_of_sliceInvOk (hι : FpHom ι) (ha : Admissible d)
    (lam alpha beta : F)
    (hinv : SliceInvOk ι limb d pub Chat Psi K alpha (powers beta (maxArity d))) :
    cubeSum (chanTerms ι limb d pub Chat Psi K (powers lam (buses d).length) alpha
        (powers beta (maxArity d))) (nMax d + 2)
      = UniPoly.evalCoeffs ((List.range (buses d).length).map (fun bi =>
          Dsig.Piop.Verifier.sumF ((busRows ι d pub Chat [] bi).map (fun r =>
            mul r.1 (LawfulField.inv (sub alpha (comp r.2 beta))))))) lam := by
  let bp := powers beta (maxArity d)
  let lp := powers lam (buses d).length
  have hmem_go : ∀ (ts : List Nat) (o : Nat) (p : Nat × Nat),
      p ∈ groupOffsets d K ts o → p.1 ∈ ts := by
    intro ts; induction ts with
    | nil => intro _ _ h; cases h
    | cons ti ts ih =>
      intro o p h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ h)
  have hmap_go : ∀ (ts : List Nat) (o : Nat), (groupOffsets d K ts o).map Prod.fst = ts := by
    intro ts; induction ts with
    | nil => intro _; rfl
    | cons ti ts ih => intro o; simp [groupOffsets, ih]
  have hnmax_le : nMax d ≤ 24 := by
    unfold nMax minBlindedRowVars
    cases hd : d.tables with
    | nil => simp
    | cons _ _ =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
      rw [← hd]
      have := foldr_max_le (·.logRows) 24 d.tables (fun t ht => (ha.rows t ht).2)
      omega
  -- Step 1: swap `cubeSum` inside `flatMap` over `groupOffsets` and apply `cubeSum_repSliceTab`.
  have hterm_sum : ∀ p ∈ groupOffsets d K (gkrTables d) 0,
      sumTo (fun j => evalTerms (prependF (Factor.full (repSliceTab d p.1))
        ((groupsAt d K p.1).zipIdx.flatMap (fun (g, jg) =>
          scaleT (LawfulField.inv (ringPow (ι (Fp61.ofNat 2)) (nMax d - rOf d p.1)))
            (prependF (Factor.full (repPsiTab ι limb d Psi p.1 (p.2 + jg)))
              (groupFracTerms ι d (repZkHat ι d pub Chat p.1) lp alpha bp g).1)))) j)
        (2 ^ (nMax d + 2))
      = sumTo (fun x => Dsig.Piop.ZkVerifier.sumF ((termsOf d p.1).map (fun bk =>
          mul (mul (lp.getD bk.1 zero) (leaf ι (termAt d bk) alpha bp (rowEnv ι d pub Chat [] p.1 x)).1)
            (LawfulField.inv (leaf ι (termAt d bk) alpha bp (rowEnv ι d pub Chat [] p.1 x)).2))))
          (2 ^ (zkTable d p.1).logRows) := by
    intro ⟨ti, group0⟩ hgo
    have hti : ti ∈ gkrTables d := hmem_go (gkrTables d) 0 _ hgo
    have hti_lt : ti < d.tables.length := lt_of_mem_gkrTables d hti
    have hnr : (zkTable d ti).logRows ≤ rOf d ti := logRows_le_rOf d ti
    have hrn : rOf d ti ≤ nMax d := rOf_le_nMax d ti hti_lt
    let invRep := LawfulField.inv (ringPow (ι (Fp61.ofNat 2)) (nMax d - rOf d ti))
    let rowVal : Nat → F := fun r =>
      Dsig.Piop.ZkVerifier.sumF ((groupsAt d K ti).zipIdx.map (fun (g, jg) =>
        mul invRep (mul (psiTab ι limb Psi (group0 + jg) r)
          (groupFrac ι d lp alpha bp (fun nm => zkHat ι d pub Chat ti nm r) g).1)))
    have hcongr : ∀ j, j < 2 ^ (nMax d + 2) →
        evalTerms (prependF (Factor.full (repSliceTab d ti))
          ((groupsAt d K ti).zipIdx.flatMap (fun (g, jg) =>
            scaleT invRep (prependF (Factor.full (repPsiTab ι limb d Psi ti (group0 + jg)))
              (groupFracTerms ι d (repZkHat ι d pub Chat ti) lp alpha bp g).1)))) j
        = mul (repHat (rOf d ti) (nMax d) (sliceTab (zkTable d ti).logRows) j)
            (rowVal (j % 2 ^ rOf d ti + 2 ^ rOf d ti * (j / 2 ^ nMax d))) := by
      intro j _
      rw [evalTerms_prependF]
      dsimp only [Factor.full, repSliceTab]
      congr 1
      rw [evalTerms_flatMap]
      congr 1
      apply List.map_congr_left
      intro ⟨g, jg⟩ _
      dsimp only
      rw [evalTerms_scaleT, evalTerms_prependF]
      dsimp only [Factor.full]
      have hgf := congrArg Prod.fst (evalTerms_groupFracTerms ι d (repZkHat ι d pub Chat ti) lp alpha bp g j)
      dsimp only at hgf
      rw [hgf]
      rfl
    rw [sumTo_congr _ hcongr, cubeSum_repSliceTab ι hι _ _ _ hnr hrn rowVal]
    rw [← sumTo_mul_left]
    apply sumTo_congr
    intro x hx
    -- Pull `invRep` out of `sumF` and cancel `2^(nMax - r_t) * invRep = 1`.
    have hpull : ∀ l : List (List (Nat × Nat) × Nat),
        Dsig.Piop.ZkVerifier.sumF (l.map (fun (g, jg) =>
          mul invRep (mul (psiTab ι limb Psi (group0 + jg) x)
            (groupFrac ι d lp alpha bp (fun nm => zkHat ι d pub Chat ti nm x) g).1)))
        = mul invRep (Dsig.Piop.ZkVerifier.sumF (l.map (fun (g, jg) =>
            mul (groupFrac ι d lp alpha bp (fun nm => zkHat ι d pub Chat ti nm x) g).1
              (psiTab ι limb Psi (group0 + jg) x)))) := by
      intro l
      induction l with
      | nil => exact (mul_zero _).symm
      | cons gj l ih =>
        show add (mul invRep (mul (psiTab ι limb Psi (group0 + gj.2) x) _))
            (Dsig.Piop.ZkVerifier.sumF (l.map _))
          = mul invRep (add (mul _ (psiTab ι limb Psi (group0 + gj.2) x))
            (Dsig.Piop.ZkVerifier.sumF (l.map _)))
        rw [ih, left_distrib, mul_comm (psiTab ι limb Psi (group0 + gj.2) x)]
    show mul (ringPow (ι (Fp61.ofNat 2)) (nMax d - rOf d ti)) (rowVal x) = _
    unfold rowVal
    rw [hpull, ← mul_assoc, LawfulField.mul_inv_cancel _ (two_pow_ne_zero ι hι _ (by omega)), one_mul]
    -- Apply `ZkGroup.grouped_row_sum` on row `x`!
    let psis : List F := (List.range (groupsAt d K ti).length).map (fun jg => psiTab ι limb Psi (group0 + jg) x)
    have hzip : ((groupsAt d K ti).zipIdx.map (fun (g, jg) =>
          mul (groupFrac ι d lp alpha bp (fun nm => zkHat ι d pub Chat ti nm x) g).1
            (psiTab ι limb Psi (group0 + jg) x)))
        = ((groupsAt d K ti).zip psis).map (fun p =>
            mul (groupFrac ι d lp alpha bp (fun nm => zkHat ι d pub Chat ti nm x) p.1).1 p.2) := by
      apply List.ext_getElem (by simp [psis])
      intro i h1 h2
      have hi : i < (groupsAt d K ti).length := by simp at h1; exact h1
      simp [psis]
    rw [hzip]
    have hgr := grouped_row_sum ι d lp alpha bp (fun nm => zkHat ι d pub Chat ti nm x) K ti psis
      (fun p hp => by
        obtain ⟨i, hi, hp_eq⟩ := List.mem_iff_getElem.mp hp
        have hi' : i < (groupsAt d K ti).length := by simp [psis] at hi; exact hi
        have hpeq : p = ((groupsAt d K ti)[i], psiTab ι limb Psi (group0 + i) x) := by
          rw [← hp_eq]; simp [psis]
        rw [hpeq]
        exact hinv (ti, group0) hgo ((groupsAt d K ti)[i], i)
          (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi')) x hx)
      (by simp [psis])
    rw [hgr]
    congr 1
    apply List.map_congr_left
    intro bk _
    have hcongr_leaf : leaf ι (termAt d bk) alpha bp (fun nm => zkHat ι d pub Chat ti nm x)
        = leaf ι (termAt d bk) alpha bp (rowEnv ι d pub Chat [] ti x) :=
      leaf_congr ι _ _ _ _ _ (fun nm _ => zkHat_eq_colTab ι d pub Chat ti nm x hx)
    rw [hcongr_leaf]
  -- Step 2: sum over `groupOffsets` = sum over `gkrTables`, regroup by `bi < (buses d).length`.
  unfold cubeSum chanTerms
  have hswap : ∀ {α : Type} (l : List α) (f : α → Nat → F) (M : Nat),
      sumTo (fun j => Dsig.Piop.ZkVerifier.sumF (l.map (fun a => f a j))) M
      = Dsig.Piop.ZkVerifier.sumF (l.map (fun a => sumTo (f a) M)) := by
    intro α l f M
    induction l with
    | nil => exact sumTo_eq_zero M (fun _ _ => rfl)
    | cons a l ih =>
      show sumTo (fun j => add (f a j) (Dsig.Piop.ZkVerifier.sumF (l.map (fun a => f a j)))) M
        = add (sumTo (f a) M) (Dsig.Piop.ZkVerifier.sumF (l.map (fun a => sumTo (f a) M)))
      rw [sumTo_add, ih]
  rw [sumTo_congr _ (fun j _ => by rw [evalTerms_flatMap]), hswap]
  have h1 : Dsig.Piop.ZkVerifier.sumF ((groupOffsets d K (gkrTables d) 0).map (fun p =>
        sumTo (fun j => evalTerms (prependF (Factor.full (repSliceTab d p.1))
          ((groupsAt d K p.1).zipIdx.flatMap (fun (g, jg) =>
            scaleT (LawfulField.inv (ringPow (ι (Fp61.ofNat 2)) (nMax d - rOf d p.1)))
              (prependF (Factor.full (repPsiTab ι limb d Psi p.1 (p.2 + jg)))
                (groupFracTerms ι d (repZkHat ι d pub Chat p.1) lp alpha bp g).1)))) j) (2 ^ (nMax d + 2))))
      = Dsig.Piop.ZkVerifier.sumF ((gkrTables d).map (fun ti =>
          Dsig.Piop.ZkVerifier.sumF ((termsOf d ti).map (fun bk =>
            mul (lp.getD bk.1 zero) (sumTo (fun x =>
              mul (leaf ι (termAt d bk) alpha bp (rowEnv ι d pub Chat [] ti x)).1
                (LawfulField.inv (leaf ι (termAt d bk) alpha bp (rowEnv ι d pub Chat [] ti x)).2))
              (2 ^ (zkTable d ti).logRows)))))) := by
    have hleft : (groupOffsets d K (gkrTables d) 0).map (fun p =>
          sumTo (fun j => evalTerms (prependF (Factor.full (repSliceTab d p.1))
            ((groupsAt d K p.1).zipIdx.flatMap (fun (g, jg) =>
              scaleT (LawfulField.inv (ringPow (ι (Fp61.ofNat 2)) (nMax d - rOf d p.1)))
                (prependF (Factor.full (repPsiTab ι limb d Psi p.1 (p.2 + jg)))
                  (groupFracTerms ι d (repZkHat ι d pub Chat p.1) lp alpha bp g).1)))) j) (2 ^ (nMax d + 2)))
        = (groupOffsets d K (gkrTables d) 0).map (fun p =>
            Dsig.Piop.ZkVerifier.sumF ((termsOf d p.1).map (fun bk =>
              mul (lp.getD bk.1 zero) (sumTo (fun x =>
                mul (leaf ι (termAt d bk) alpha bp (rowEnv ι d pub Chat [] p.1 x)).1
                  (LawfulField.inv (leaf ι (termAt d bk) alpha bp (rowEnv ι d pub Chat [] p.1 x)).2))
                (2 ^ (zkTable d p.1).logRows))))) := by
      apply List.map_congr_left
      intro p hp
      rw [hterm_sum p hp, hswap]
      congr 1
      apply List.map_congr_left
      intro bk _
      rw [← sumTo_mul_left]
      apply sumTo_congr; intro x _; rw [mul_assoc]
    rw [hleft]
    congr 1
    let g_fn : Nat → F := fun ti => Dsig.Piop.ZkVerifier.sumF ((termsOf d ti).map (fun bk =>
      mul (lp.getD bk.1 zero) (sumTo (fun x =>
        mul (leaf ι (termAt d bk) alpha bp (rowEnv ι d pub Chat [] ti x)).1
          (LawfulField.inv (leaf ι (termAt d bk) alpha bp (rowEnv ι d pub Chat [] ti x)).2))
        (2 ^ (zkTable d ti).logRows))))
    show (groupOffsets d K (gkrTables d) 0).map (g_fn ∘ Prod.fst) = (gkrTables d).map g_fn
    rw [← List.map_map, hmap_go (gkrTables d) 0]
  rw [h1]
  -- Swap sum over `ti ∈ gkrTables d` (i.e. `ti < d.tables.length`) and `bi < (buses d).length`!
  let termFrac : Nat → Nat × Nat → F := fun ti bk =>
    sumTo (fun x => mul (leaf ι (termAt d bk) alpha bp (rowEnv ι d pub Chat [] ti x)).1
      (LawfulField.inv (leaf ι (termAt d bk) alpha bp (rowEnv ι d pub Chat [] ti x)).2))
      (2 ^ (zkTable d ti).logRows)
  have hsumF_eq : ∀ l : List F, Dsig.Piop.ZkVerifier.sumF l = Dsig.Piop.Verifier.sumF l := fun _ => rfl
  rw [hsumF_eq]
  have hdrop : Dsig.Piop.Verifier.sumF ((gkrTables d).map (fun ti =>
        Dsig.Piop.ZkVerifier.sumF ((termsOf d ti).map (fun bk => mul (lp.getD bk.1 zero) (termFrac ti bk)))))
      = sumTo (fun ti => Dsig.Piop.Verifier.sumF ((termsOf d ti).map (fun bk =>
          mul (lp.getD bk.1 zero) (termFrac ti bk)))) d.tables.length := by
    rw [← sumTo_range_eq]
    unfold gkrTables
    generalize List.range d.tables.length = l
    induction l with
    | nil => rfl
    | cons ti l ih =>
      simp only [List.filter_cons, List.map_cons]
      cases hem : (termsOf d ti).isEmpty
      · simp only [Bool.not_false, ite_true, List.map_cons]
        show add (Dsig.Piop.Verifier.sumF _) (Dsig.Piop.Verifier.sumF _)
          = add (Dsig.Piop.Verifier.sumF _) (Dsig.Piop.Verifier.sumF _)
        rw [ih]
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        have hnil : termsOf d ti = [] := List.isEmpty_iff.mp hem
        show Dsig.Piop.Verifier.sumF _ = add (Dsig.Piop.Verifier.sumF _) (Dsig.Piop.Verifier.sumF _)
        rw [ih, hnil]
        show _ = add zero _
        rw [zero_add]
  rw [hdrop]
  -- Split each `termsOf d ti` by bus index `bi < (buses d).length`
  have hby_bus : ∀ ti, Dsig.Piop.Verifier.sumF ((termsOf d ti).map (fun bk =>
        mul (lp.getD bk.1 zero) (termFrac ti bk)))
      = sumTo (fun bi => mul (lp.getD bi zero)
          (sumTo (fun k => if (termAt d (bi, k)).table = ti then termFrac ti (bi, k) else zero)
            ((buses d).getD bi []).length)) (buses d).length := by
    intro ti
    have hsplit_ti : ∀ (bs : List (List Verifier.Term)) (base : Nat),
        Dsig.Piop.Verifier.sumF ((((bs.zipIdx base).map (fun (b, bi) =>
            (b.zipIdx.filter (fun (tm, _) => tm.table == ti)).map (fun (_, k) => (bi, k)))).flatten).map
          (fun bk => mul (lp.getD bk.1 zero) (termFrac ti bk)))
        = sumTo (fun j => mul (lp.getD (base + j) zero)
            (sumTo (fun k => if ((bs.getD j []).getD k ⟨0, .const 0, []⟩).table = ti
                then termFrac ti (base + j, k) else zero) (bs.getD j []).length)) bs.length := by
      intro bs
      induction bs with
      | nil => intro _; rfl
      | cons b bs ih =>
        intro base
        rw [List.zipIdx_cons, List.map_cons, List.flatten_cons, List.map_append, sumF_append,
          ih (base + 1)]
        have hhead : Dsig.Piop.Verifier.sumF ((((b.zipIdx.filter (fun (tm, _) => tm.table == ti)).map
              (fun (_, k) => (base, k)))).map (fun bk => mul (lp.getD bk.1 zero) (termFrac ti bk)))
            = mul (lp.getD base zero)
                (sumTo (fun k => if (b.getD k ⟨0, .const 0, []⟩).table = ti
                    then termFrac ti (base, k) else zero) b.length) := by
          have hzip : b.zipIdx = (List.range b.length).map (fun k => (b.getD k ⟨0, .const 0, []⟩, k)) := by
            apply List.ext_getElem (by simp)
            intro i h1 _
            simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_range, Nat.zero_add,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1), Option.getD_some]
          rw [hzip, List.filter_map, List.map_map, List.map_map, ← sumTo_range_eq]
          have hind : ∀ l : List Nat,
              Dsig.Piop.Verifier.sumF ((l.filter (fun k => (b.getD k ⟨0, .const 0, []⟩).table == ti)).map
                (fun k => mul (lp.getD base zero) (termFrac ti (base, k))))
              = mul (lp.getD base zero) (Dsig.Piop.Verifier.sumF (l.map (fun k =>
                  if (b.getD k ⟨0, .const 0, []⟩).table = ti then termFrac ti (base, k) else zero))) := by
            intro l
            induction l with
            | nil => exact (mul_zero _).symm
            | cons k l ihl =>
              simp only [List.filter_cons, List.map_cons]
              by_cases he : (b.getD k ⟨0, .const 0, []⟩).table = ti
              · simp only [he, beq_self_eq_true, ite_true, List.map_cons]
                show add (mul _ _) (Dsig.Piop.Verifier.sumF _) = mul _ (add _ (Dsig.Piop.Verifier.sumF _))
                rw [ihl, left_distrib]
              · simp only [beq_false_of_ne he, Bool.false_eq_true, ite_false, he]
                show Dsig.Piop.Verifier.sumF _ = mul _ (add zero (Dsig.Piop.Verifier.sumF _))
                rw [zero_add, ihl]
          exact hind (List.range b.length)
        rw [hhead]
        show add (mul (lp.getD base zero) _) (sumTo _ bs.length)
          = sumTo (fun j => mul (lp.getD (base + j) zero) _) (bs.length + 1)
        have hshift : ∀ (f : Nat → F) (m : Nat),
            sumTo f (m + 1) = add (f 0) (sumTo (fun j => f (j + 1)) m) := by
          intro f m
          induction m with
          | zero => show add zero (f 0) = add (f 0) zero; rw [zero_add, add_zero]
          | succ m ihm =>
            show add (sumTo f (m + 1)) (f (m + 1)) = add (f 0) (add (sumTo (fun j => f (j + 1)) m) (f (m + 1)))
            rw [ihm, add_assoc]
        rw [hshift]
        congr 1
        apply sumTo_congr; intro j _
        simp only [List.getD_cons_succ, show base + (j + 1) = base + 1 + j by omega]
    have h0 := hsplit_ti (buses d) 0
    unfold termsOf
    rw [h0]
    apply sumTo_congr; intro bi _
    simp only [Nat.zero_add]
    rfl
  rw [sumTo_congr _ (fun ti _ => hby_bus ti), sumTo_comm']
  have hfin : sumTo (fun bi => sumTo (fun ti => mul (lp.getD bi zero)
        (sumTo (fun k => if (termAt d (bi, k)).table = ti then termFrac ti (bi, k) else zero)
          ((buses d).getD bi []).length)) d.tables.length) (buses d).length
      = sumTo (fun bi => mul (ringPow lam bi)
          (Dsig.Piop.Verifier.sumF ((busRows ι d pub Chat [] bi).map (fun r =>
            mul r.1 (LawfulField.inv (sub alpha (comp r.2 beta))))))) (buses d).length := by
    apply sumTo_congr
    intro bi hbi
    rw [sumTo_mul_left, sumTo_comm', powers_getD lam (buses d).length bi hbi]
    congr 1
    have hsingle : sumTo (fun k => sumTo (fun ti =>
          if (termAt d (bi, k)).table = ti then termFrac ti (bi, k) else zero) d.tables.length)
          ((buses d).getD bi []).length
        = sumTo (fun k => termFrac (termAt d (bi, k)).table (bi, k)) ((buses d).getD bi []).length := by
      apply sumTo_congr; intro k hk
      rw [sumTo_single d.tables.length (ha.termTableLt bi k hbi hk)
        (fun ti _ hne => ite_eq_right (fun e => hne e.symm)), ite_eq_left rfl]
    rw [hsingle]
    unfold busRows
    rw [sumF_flatMap, sumTo_range_eq]
    apply sumTo_congr; intro k hk
    rw [List.map_map, sumTo_range_eq]
    unfold termFrac
    apply sumTo_congr; intro x _
    have hle := tuple_le_maxArity d bi k hbi hk
    unfold leaf
    rw [tupleSum_powers _ _ _ _ hle]
    rfl
  rw [hfin, evalCoeffs_range]
  unfold psum
  apply sumTo_congr; intro bi _; rw [mul_comm]

/-- The channel check accepts and its claims hold on `(Chat, Gc, Psi)`. -/
def ChanZGood (alpha : F) (bp : List F) (slot0 : Nat) (pre0 : List F) (k0 : Nat)
    (more u : List F) : Bool :=
  match channelZ ι limb (zInteractive P) d pub K alpha bp slot0 ⟨pre0, u ++ more, k0⟩ with
  | .ok (cls, _) => decide (ZkClaimsOk ι limb d pub Chat Gc Psi cls)
  | .error _ => false

theorem chanTables_true (lp : List F) (alpha : F) (bp ptb : List F) (hpt : ptb.length = nMax d + 2) :
    ∀ (tts : List (Nat × Nat)) (s s' : ISt F) (tot : F) (cls : ZClaims F),
      (∀ p ∈ tts, p.1 < d.tables.length) →
      chanTables ι limb (zInteractive P) d pub K lp alpha bp ptb tts s = .ok ((tot, cls), s') →
      ZkClaimsOk ι limb d pub Chat Gc Psi cls →
      tot = Dsig.Piop.ZkVerifier.sumF (tts.map (fun (ti, group0) =>
        let invRep := LawfulField.inv (ringPow (ι (Fp61.ofNat 2)) (nMax d - rOf d ti))
        mul (mle (repSliceTab d ti) ptb)
          (Dsig.Piop.ZkVerifier.sumF ((groupsAt d K ti).zipIdx.map (fun (g, j) =>
            mul (mul invRep (groupFrac ι d lp alpha bp (fun nm => mle (repZkHat ι d pub Chat ti nm) ptb) g).1)
              (mle (repPsiTab ι limb d Psi ti (group0 + j)) ptb))))))
  | [], s, s', tot, cls, _, h, _ => by cases h; rfl
  | (ti, group0) :: tts, s, s', tot, cls, hlt, h, hcl => by
    unfold chanTables at h
    obtain ⟨⟨⟨a, ca⟩, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨⟨b, cb⟩, s2⟩, h2, h⟩ := bind_ok h
    cases h
    have hca : ZkClaimsOk ι limb d pub Chat Gc Psi ca :=
      ⟨fun c hc => hcl.1 c (List.mem_append_left _ hc),
       fun c hc => hcl.2.1 c (List.mem_append_left _ hc),
       fun c hc => hcl.2.2 c (List.mem_append_left _ hc)⟩
    have hcb : ZkClaimsOk ι limb d pub Chat Gc Psi cb :=
      ⟨fun c hc => hcl.1 c (List.mem_append_right _ hc),
       fun c hc => hcl.2.1 c (List.mem_append_right _ hc),
       fun c hc => hcl.2.2 c (List.mem_append_right _ hc)⟩
    have ih := chanTables_true lp alpha bp ptb hpt tts s1 s' b cb
      (fun p hp => hlt p (List.mem_cons_of_mem _ hp)) h2 hcb
    show add a b = add _ _
    rw [ih]
    congr 1
    unfold chanTable at h1
    obtain ⟨⟨⟨value, c1⟩, s1a⟩, hr1, h1⟩ := bind_ok h1
    obtain ⟨⟨⟨psi, p1⟩, s1b⟩, hr2, h1⟩ := bind_ok h1
    cases h1
    have hti_lt : ti < d.tables.length := hlt (ti, group0) List.mem_cons_self
    have hrn : rOf d ti ≤ nMax d := rOf_le_nMax d ti hti_lt
    have hnr : (zkTable d ti).logRows ≤ rOf d ti := logRows_le_rOf d ti
    let sub' := ptb.take (rOf d ti) ++ (ptb.drop (nMax d)).take 2
    have hsub_len : sub'.length = mOf d ti := by
      simp only [sub', mOf, List.length_append, List.length_take, List.length_drop, hpt]; omega
    have hsub_ge : (zkTable d ti).logRows ≤ sub'.length := by
      rw [hsub_len]; exact logRows_le_mOf d ti
    have hmask : mle (repSliceTab (F := F) d ti) ptb = sliceMask (zkTable d ti).logRows sub' := by
      unfold repSliceTab
      rw [mle_repHat _ _ hrn _ ptb hpt, mle_sliceTab_gen _ sub' hsub_ge]
    dsimp only
    rw [hmask]
    have hpullM : ∀ {α : Type} (m : F) (l : List α) (f : α → F),
        Dsig.Piop.ZkVerifier.sumF (l.map (fun x => mul m (f x))) =
          mul m (Dsig.Piop.ZkVerifier.sumF (l.map f)) := by
      intro α m l f
      induction l with
      | nil => exact (mul_zero _).symm
      | cons x l ih =>
        show add (mul m (f x)) (Dsig.Piop.ZkVerifier.sumF (l.map _)) =
          mul m (add (f x) (Dsig.Piop.ZkVerifier.sumF (l.map f)))
        rw [ih, left_distrib]
    rw [← hpullM]
    congr 1
    apply List.map_congr_left
    intro ⟨g, j⟩ hgj
    dsimp only
    have hjlt : j < (groupsAt d K ti).length := by have := List.mem_zipIdx hgj; omega
    have hgm : g ∈ groupsAt d K ti := mem_of_mem_zipIdx hgj
    have hps := (readPsi_true ι limb Psi P _ group0 _ _ _ _ psi p1 hr2 hca.2.2 j hjlt).1
    rw [hps, show repPsiTab ι limb d Psi ti (group0 + j) = repHat (rOf d ti) (nMax d)
        (psiTab ι limb Psi (group0 + j)) from rfl, mle_repHat _ _ hrn _ ptb hpt]
    have hgfEq : (groupFrac ι d lp alpha bp (envOf (zkTable d ti) value) g).1 =
        (groupFrac ι d lp alpha bp (fun nm => mle (repZkHat ι d pub Chat ti nm) ptb) g).1 := by
      congr 1
      unfold groupFrac
      have hfl : ∀ (l : List (Nat × Nat)) (nd : F × F), (∀ bk ∈ l, bk ∈ termsOf d ti) →
          l.foldl (fun (nd : F × F) bk =>
            let (n, den) := leaf ι (termAt d bk) alpha bp (envOf (zkTable d ti) value)
            (add (mul nd.1 den) (mul (mul (lp.getD bk.1 zero) n) nd.2), mul nd.2 den)) nd
          = l.foldl (fun (nd : F × F) bk =>
            let (n, den) := leaf ι (termAt d bk) alpha bp (fun nm => mle (repZkHat ι d pub Chat ti nm) ptb)
            (add (mul nd.1 den) (mul (mul (lp.getD bk.1 zero) n) nd.2), mul nd.2 den)) nd := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons bk l ihl =>
          intro nd hl
          rw [List.foldl_cons, List.foldl_cons]
          have heq : leaf ι (termAt d bk) alpha bp (envOf (zkTable d ti) value)
              = leaf ι (termAt d bk) alpha bp (fun nm => mle (repZkHat ι d pub Chat ti nm) ptb) := by
            apply leaf_congr
            intro nm hnm
            show value (colIdx _ nm) = mle (repHat _ _ (zkHat ι d pub Chat ti nm)) ptb
            rw [mle_repHat _ _ hrn _ ptb hpt]
            change value (colIdx _ nm) = mle (hatTab ι d pub Chat ti (colIdx _ nm)) sub'
            apply (readZ_true ι d pub Chat P ti _ sub' hsub_ge _ _ _ value c1 hr1 hca.1 _ _).1
            by_cases hcol : colIdx (zkTable d ti) nm < (zkTable d ti).columns.length
            · left
              simp only [refsOf, List.mem_filter, List.mem_range, hcol, true_and,
                List.contains_iff_mem, List.mem_map]
              exact ⟨nm, List.mem_flatMap.mpr ⟨bk, hl bk List.mem_cons_self, hnm⟩, rfl⟩
            · right; omega
          rw [heq]
          exact ihl _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      exact hfl g (zero, one) (fun bk hbk => by
        rw [← groupsOf_flatten K (termsOf d ti)]
        exact List.mem_flatten.mpr ⟨g, hgm, hbk⟩)
    rw [hgfEq]
    field_alg

theorem lt_of_mem_evalTables {ti : Nat} (h : ti ∈ evalTables d) : ti < d.tables.length := by
  simp only [evalTables, List.mem_filter, List.mem_range] at h
  exact h.1

/-- Replicated zero-extended eval weight table of `(ti, ct)` over `nMax d + 2` variables. -/
def repEvalWeight (ti : Nat) (rho : F) (cw : List F) (ct : Nat × EmitEvalTerm) : Nat → F :=
  repHat (rOf d ti) (nMax d)
    (sliceExt (zkTable d ti).logRows (evalWeight ι pub d rho cw ct))

theorem mle_repEvalWeight (ti : Nat) (hle : rOf d ti ≤ nMax d) (rho : F)
    (cw : List F) (ct : Nat × EmitEvalTerm) (ptb : List F) (hpt : ptb.length = nMax d + 2) :
    mle (repEvalWeight ι d pub ti rho cw ct) ptb
      = mul (mle (evalWeight ι pub d rho cw ct) (ptb.take (zkTable d ti).logRows))
          (sliceMask (zkTable d ti).logRows (ptb.take (rOf d ti) ++ (ptb.drop (nMax d)).take 2)) := by
  unfold repEvalWeight
  have hnr : (zkTable d ti).logRows ≤ rOf d ti := logRows_le_rOf d ti
  have hsub_ge : (zkTable d ti).logRows ≤ (ptb.take (rOf d ti) ++ (ptb.drop (nMax d)).take 2).length := by
    simp only [List.length_append, List.length_take, List.length_drop, hpt]; omega
  have htake : (ptb.take (rOf d ti) ++ (ptb.drop (nMax d)).take 2).take (zkTable d ti).logRows
      = ptb.take (zkTable d ti).logRows := by
    rw [List.take_append_of_le_length (by simp only [List.length_take, hpt]; omega),
      List.take_take, Nat.min_eq_left hnr]
  rw [mle_repHat _ _ hle _ ptb hpt, mle_sliceExt_gen _ _ _ hsub_ge, htake, mul_comm]

/-- The eval-check summand of the channel check over `nMax d + 2` variables. -/
def chanEvalTerms (rho : F) (cw : List F) : List (Term F) :=
  (evalTables d).flatMap (fun ti =>
    let invRep := LawfulField.inv (ringPow (ι (Fp61.ofNat 2)) (nMax d - rOf d ti))
    prependF (Factor.full (repSliceTab d ti))
      ((evalTermsOf d ti).flatMap (fun ct =>
        scaleT invRep
          (prependF (Factor.full (repEvalWeight ι d pub ti rho cw ct))
            (exprTerms ι (repZkHat ι d pub Chat ti) ct.2.poly.value)))))

/-- The full summand of the channel check (bus terms + eval-check terms) over `nMax d + 2` variables. -/
def chanAllTerms (lp : List F) (alpha : F) (bp : List F) (rho : F) (cw : List F) : List (Term F) :=
  chanTerms ι limb d pub Chat Psi K lp alpha bp ++ chanEvalTerms ι d pub Chat rho cw

theorem chanEvalTerms_valid (rho : F) (cw : List F) :
    TermsValid (chanEvalTerms ι d pub Chat rho cw) := by
  apply termsValid_flatMap; intro ti _
  apply prependF_valid _ (Factor.full_valid _)
  apply termsValid_flatMap; intro ct _
  apply termsValid_scaleT
  exact prependF_valid _ (Factor.full_valid _) (exprTerms_valid ι _ _)

theorem chanEvalTerms_deg (heva : EvalAdmissible d) (rho : F) (cw : List F) :
    ∀ t ∈ chanEvalTerms ι d pub Chat rho cw, ∀ i, termDeg t i ≤ chanDeg d K := by
  have hfold_ge : ∀ (l : List Nat), 1 ≤ l.foldr max 1 := by
    intro l; induction l with
    | nil => exact Nat.le_refl 1
    | cons x l ih => simp only [List.foldr_cons]; omega
  have hchan3 : 3 ≤ chanDeg d K := by
    unfold chanDeg
    have := hfold_ge ((gkrTables d).map (maxGroup d K))
    omega
  apply deg_flatMap; intro ti _
  have h1 : ∀ t ∈ (evalTermsOf d ti).flatMap (fun ct =>
        scaleT (LawfulField.inv (ringPow (ι (Fp61.ofNat 2)) (nMax d - rOf d ti)))
          (prependF (Factor.full (repEvalWeight ι d pub ti rho cw ct))
            (exprTerms ι (repZkHat ι d pub Chat ti) ct.2.poly.value))),
      ∀ i, termDeg t i ≤ 2 := by
    apply deg_flatMap; intro ct hct
    apply scaleT_deg
    have haff := heva.evalTerm_affine hct
    intro t ht i
    have h2 := prependF_deg (Factor.full (repEvalWeight ι d pub ti rho cw ct))
      (fun t' ht' j => Nat.le_trans (exprTerms_deg ι _ _ t' ht' j) haff) t ht i
    omega
  have h2 := prependF_deg (Factor.full (repSliceTab d ti)) h1
  intro t ht i
  have := h2 t ht i
  omega

theorem chanAllTerms_valid (lp : List F) (alpha : F) (bp : List F) (rho : F) (cw : List F)
    (haff : ∀ ti ∈ gkrTables d, ∀ bk ∈ termsOf d ti, TermAffine (termAt d bk)) :
    TermsValid (chanAllTerms ι limb d pub Chat Psi K lp alpha bp rho cw) :=
  termsValid_append (chanTerms_valid ι limb d pub Chat Psi K lp alpha bp haff)
    (chanEvalTerms_valid ι d pub Chat rho cw)

theorem chanAllTerms_deg (heva : EvalAdmissible d) (lp : List F) (alpha : F) (bp : List F)
    (rho : F) (cw : List F)
    (haff : ∀ ti ∈ gkrTables d, ∀ bk ∈ termsOf d ti, TermAffine (termAt d bk)) :
    ∀ t ∈ chanAllTerms ι limb d pub Chat Psi K lp alpha bp rho cw, ∀ i, termDeg t i ≤ chanDeg d K := by
  intro t ht i
  rcases List.mem_append.mp ht with ht | ht
  · exact chanTerms_deg ι limb d pub Chat Psi K lp alpha bp haff t ht i
  · exact chanEvalTerms_deg ι d pub Chat K heva rho cw t ht i

/-- The hypercube sum of `chanEvalTerms` equals `Σ_{ci < E} cw[ci] · evalCheckAt c_ci rho`. -/
theorem cubeSum_chanEvalTerms (hι : FpHom ι) (ha : Admissible d) (heva : EvalAdmissible d)
    (rho : F) (cw : List F) :
    cubeSum (chanEvalTerms ι d pub Chat rho cw) (nMax d + 2)
      = sumTo (fun ci => mul (cw.getD ci zero)
          (evalCheckAt ι d pub Chat (d.evalChecks.getD ci ⟨"", []⟩) rho)) d.evalChecks.length := by
  have hnmax_le : nMax d ≤ 24 := by
    unfold nMax minBlindedRowVars
    cases hd : d.tables with
    | nil => simp
    | cons _ _ =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
      rw [← hd]
      have := foldr_max_le (·.logRows) 24 d.tables (fun t ht => (ha.rows t ht).2)
      omega
  have hswap : ∀ {α : Type} (l : List α) (f : α → Nat → F) (M : Nat),
      sumTo (fun j => Dsig.Piop.ZkVerifier.sumF (l.map (fun a => f a j))) M
      = Dsig.Piop.ZkVerifier.sumF (l.map (fun a => sumTo (f a) M)) := by
    intro α l f M
    induction l with
    | nil => exact sumTo_eq_zero M (fun _ _ => rfl)
    | cons a l ih =>
      show sumTo (fun j => add (f a j) (Dsig.Piop.ZkVerifier.sumF (l.map (fun a => f a j)))) M
        = add (sumTo (f a) M) (Dsig.Piop.ZkVerifier.sumF (l.map (fun a => sumTo (f a) M)))
      rw [sumTo_add, ih]
  have hti_sum : ∀ ti ∈ evalTables d,
      sumTo (fun j => evalTerms (prependF (Factor.full (repSliceTab d ti))
        ((evalTermsOf d ti).flatMap (fun ct =>
          scaleT (LawfulField.inv (ringPow (ι (Fp61.ofNat 2)) (nMax d - rOf d ti)))
            (prependF (Factor.full (repEvalWeight ι d pub ti rho cw ct))
              (exprTerms ι (repZkHat ι d pub Chat ti) ct.2.poly.value))))) j) (2 ^ (nMax d + 2))
      = Dsig.Piop.Verifier.sumF ((evalTermsOf d ti).map (fun ct =>
          sumTo (fun x => mul (evalWeight ι pub d rho cw ct x)
            (evalF ι (rowEnv ι d pub Chat [] ti x) ct.2.poly.value)) (2 ^ (zkTable d ti).logRows))) := by
    intro ti hti
    have hti_lt : ti < d.tables.length := lt_of_mem_evalTables d hti
    have hnr : (zkTable d ti).logRows ≤ rOf d ti := logRows_le_rOf d ti
    have hrn : rOf d ti ≤ nMax d := rOf_le_nMax d ti hti_lt
    let invRep := LawfulField.inv (ringPow (ι (Fp61.ofNat 2)) (nMax d - rOf d ti))
    let rowVal : Nat → F := fun r =>
      Dsig.Piop.ZkVerifier.sumF ((evalTermsOf d ti).map (fun ct =>
        mul invRep (mul (sliceExt (zkTable d ti).logRows (evalWeight ι pub d rho cw ct) r)
          (evalF ι (fun nm => zkHat ι d pub Chat ti nm r) ct.2.poly.value))))
    have hcongr : ∀ j, j < 2 ^ (nMax d + 2) →
        evalTerms (prependF (Factor.full (repSliceTab d ti))
          ((evalTermsOf d ti).flatMap (fun ct =>
            scaleT invRep (prependF (Factor.full (repEvalWeight ι d pub ti rho cw ct))
              (exprTerms ι (repZkHat ι d pub Chat ti) ct.2.poly.value))))) j
        = mul (repHat (rOf d ti) (nMax d) (sliceTab (zkTable d ti).logRows) j)
            (rowVal (j % 2 ^ rOf d ti + 2 ^ rOf d ti * (j / 2 ^ nMax d))) := by
      intro j _
      rw [evalTerms_prependF]
      dsimp only [Factor.full, repSliceTab]
      congr 1
      rw [evalTerms_flatMap]
      congr 1
      apply List.map_congr_left
      intro ct _
      rw [evalTerms_scaleT, evalTerms_prependF, evalTerms_exprTerms]
      rfl
    rw [sumTo_congr _ hcongr, cubeSum_repSliceTab ι hι _ _ _ hnr hrn rowVal, ← sumTo_mul_left]
    have hpull : ∀ x, x < 2 ^ (zkTable d ti).logRows →
        mul (ringPow (ι (Fp61.ofNat 2)) (nMax d - rOf d ti)) (rowVal x)
        = Dsig.Piop.ZkVerifier.sumF ((evalTermsOf d ti).map (fun ct =>
            mul (evalWeight ι pub d rho cw ct x)
              (evalF ι (rowEnv ι d pub Chat [] ti x) ct.2.poly.value))) := by
      intro x hx
      have hdist : ∀ l : List (Nat × EmitEvalTerm),
          Dsig.Piop.ZkVerifier.sumF (l.map (fun ct =>
            mul invRep (mul (sliceExt (zkTable d ti).logRows (evalWeight ι pub d rho cw ct) x)
              (evalF ι (fun nm => zkHat ι d pub Chat ti nm x) ct.2.poly.value))))
          = mul invRep (Dsig.Piop.ZkVerifier.sumF (l.map (fun ct =>
              mul (evalWeight ι pub d rho cw ct x)
                (evalF ι (rowEnv ι d pub Chat [] ti x) ct.2.poly.value)))) := by
        intro l; induction l with
        | nil => exact (mul_zero _).symm
        | cons ct l ihl =>
          show add (mul invRep _) (Dsig.Piop.ZkVerifier.sumF _)
            = mul invRep (add _ (Dsig.Piop.ZkVerifier.sumF _))
          rw [ihl, left_distrib]
          congr 2
          have hse : sliceExt (zkTable d ti).logRows (evalWeight ι pub d rho cw ct) x
              = evalWeight ι pub d rho cw ct x := ite_eq_left hx
          rw [hse, evalF_congr ι _ _ ct.2.poly.value (fun nm _ => zkHat_eq_colTab ι d pub Chat ti nm x hx)]
          rfl
      unfold rowVal
      rw [hdist, ← mul_assoc, LawfulField.mul_inv_cancel _ (two_pow_ne_zero ι hι _ (by omega)), one_mul]
    rw [sumTo_congr _ hpull, hswap]
    rfl
  unfold cubeSum chanEvalTerms
  rw [sumTo_congr _ (fun j _ => by rw [evalTerms_flatMap]), hswap]
  have hmap_eq : ((evalTables d).map (fun ti =>
        sumTo (fun j => evalTerms (prependF (Factor.full (repSliceTab d ti))
          ((evalTermsOf d ti).flatMap (fun ct =>
            scaleT (LawfulField.inv (ringPow (ι (Fp61.ofNat 2)) (nMax d - rOf d ti)))
              (prependF (Factor.full (repEvalWeight ι d pub ti rho cw ct))
                (exprTerms ι (repZkHat ι d pub Chat ti) ct.2.poly.value))))) j) (2 ^ (nMax d + 2))))
      = (evalTables d).map (fun ti =>
          Dsig.Piop.Verifier.sumF ((evalTermsOf d ti).map (fun ct =>
            sumTo (fun x => mul (evalWeight ι pub d rho cw ct x)
              (evalF ι (rowEnv ι d pub Chat [] ti x) ct.2.poly.value)) (2 ^ (zkTable d ti).logRows)))) :=
    List.map_congr_left hti_sum
  rw [hmap_eq]
  exact sum_evalTables_eq_checkSum ι hι d pub Chat heva rho cw

theorem chanEvalTables_no_libra_psi (rho : F) (cw ptb : List F) :
    ∀ (tis : List Nat) (s0 s1 : ISt F) (t0 : F) (cl0 : ZClaims F),
      chanEvalTables ι (zInteractive P) d pub rho cw ptb tis s0 = .ok ((t0, cl0), s1) →
      cl0.libra = [] ∧ cl0.psi = []
  | [], _, _, _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | ti :: tis, s0, s1, t0, cl0, h => by
    unfold chanEvalTables at h
    obtain ⟨⟨⟨_, c1⟩, s1'⟩, hc1, h⟩ := bind_ok h
    obtain ⟨⟨⟨_, c2⟩, s2'⟩, hc2, h⟩ := bind_ok h
    cases h
    unfold chanEvalTable at hc1
    obtain ⟨⟨_, _⟩, _, hc1⟩ := bind_ok hc1
    obtain ⟨_, _, hc1⟩ := bind_ok hc1
    cases hc1
    obtain ⟨hl, hp⟩ := chanEvalTables_no_libra_psi rho cw ptb tis _ _ _ _ hc2
    exact ⟨by simp [ZClaims.app, hl], by simp [ZClaims.app, hp]⟩

theorem chanEvalTables_true (rho : F) (cw ptb : List F) (hpt : ptb.length = nMax d + 2) :
    ∀ (tis : List Nat) (s s' : ISt F) (tot : F) (cls : ZClaims F),
      (∀ ti ∈ tis, ti < d.tables.length) →
      chanEvalTables ι (zInteractive P) d pub rho cw ptb tis s = .ok ((tot, cls), s') →
      ZkClaimsOk ι limb d pub Chat Gc Psi cls →
      tot = Dsig.Piop.ZkVerifier.sumF (tis.map (fun ti =>
        let invRep := LawfulField.inv (ringPow (ι (Fp61.ofNat 2)) (nMax d - rOf d ti))
        mul (mle (repSliceTab d ti) ptb)
          (Dsig.Piop.ZkVerifier.sumF ((evalTermsOf d ti).map (fun ct =>
            mul invRep (mul (mle (repEvalWeight ι d pub ti rho cw ct) ptb)
              (evalF ι (fun nm => mle (repZkHat ι d pub Chat ti nm) ptb) ct.2.poly.value)))))))
  | [], s, s', tot, cls, _, h, _ => by cases h; rfl
  | ti :: tis, s, s', tot, cls, hlt, h, hcl => by
    unfold chanEvalTables at h
    obtain ⟨⟨⟨a, ca⟩, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨⟨b, cb⟩, s2⟩, h2, h⟩ := bind_ok h
    cases h
    have hca : ZkClaimsOk ι limb d pub Chat Gc Psi ca :=
      ⟨fun c hc => hcl.1 c (List.mem_append_left _ hc),
       fun c hc => hcl.2.1 c (List.mem_append_left _ hc),
       fun c hc => hcl.2.2 c (List.mem_append_left _ hc)⟩
    have hcb : ZkClaimsOk ι limb d pub Chat Gc Psi cb :=
      ⟨fun c hc => hcl.1 c (List.mem_append_right _ hc),
       fun c hc => hcl.2.1 c (List.mem_append_right _ hc),
       fun c hc => hcl.2.2 c (List.mem_append_right _ hc)⟩
    have ih := chanEvalTables_true rho cw ptb hpt tis s1 s' b cb
      (fun t ht => hlt t (List.mem_cons_of_mem _ ht)) h2 hcb
    show add a b = add _ _
    rw [ih]
    congr 1
    unfold chanEvalTable at h1
    obtain ⟨⟨⟨value, c1⟩, s1a⟩, hr1, h1⟩ := bind_ok h1
    obtain ⟨s1b, hc0, h1⟩ := bind_ok h1
    cases h1
    have hti_lt : ti < d.tables.length := hlt ti List.mem_cons_self
    have hrn : rOf d ti ≤ nMax d := rOf_le_nMax d ti hti_lt
    let sub' := ptb.take (rOf d ti) ++ (ptb.drop (nMax d)).take 2
    have hsub_len : sub'.length = mOf d ti := by
      simp only [sub', mOf, List.length_append, List.length_take, List.length_drop, hpt]; omega
    have hsub_ge : (zkTable d ti).logRows ≤ sub'.length := by
      rw [hsub_len]; exact logRows_le_mOf d ti
    have hmask : mle (repSliceTab (F := F) d ti) ptb = sliceMask (zkTable d ti).logRows sub' := by
      unfold repSliceTab
      rw [mle_repHat _ _ hrn _ ptb hpt, mle_sliceTab_gen _ sub' hsub_ge]
    dsimp only
    rw [hmask]
    have hpullM : ∀ {α : Type} (m : F) (l : List α) (f : α → F),
        Dsig.Piop.ZkVerifier.sumF (l.map (fun x => mul m (f x))) =
          mul m (Dsig.Piop.ZkVerifier.sumF (l.map f)) := by
      intro α m l f
      induction l with
      | nil => exact (mul_zero _).symm
      | cons x l ih =>
        show add (mul m (f x)) (Dsig.Piop.ZkVerifier.sumF (l.map _)) =
          mul m (add (f x) (Dsig.Piop.ZkVerifier.sumF (l.map f)))
        rw [ih, left_distrib]
    rw [← hpullM]
    congr 1
    apply List.map_congr_left
    intro ct hct
    rw [mle_repEvalWeight ι d pub ti hrn rho cw ct ptb hpt]
    have heval : evalF ι (envOf (zkTable d ti) value) ct.2.poly.value
        = evalF ι (fun nm => mle (repZkHat ι d pub Chat ti nm) ptb) ct.2.poly.value := by
      apply evalF_congr
      intro nm hnm
      show value (colIdx _ nm) = mle (repHat _ _ (zkHat ι d pub Chat ti nm)) ptb
      rw [mle_repHat _ _ hrn _ ptb hpt]
      change value (colIdx _ nm) = mle (hatTab ι d pub Chat ti (colIdx _ nm)) sub'
      apply (readZ_true ι d pub Chat P ti _ sub' hsub_ge _ _ _ value c1 hr1 hca.1 _ _).1
      by_cases hcol : colIdx (zkTable d ti) nm < (zkTable d ti).columns.length
      · left
        simp only [refsOf, List.mem_filter, List.mem_range, hcol, true_and,
          List.contains_iff_mem, List.mem_map]
        exact ⟨nm, List.mem_flatMap.mpr ⟨ct, hct, hnm⟩, rfl⟩
      · right; omega
    rw [heval]
    field_alg

/-- Post-challenge body of `channelZ`: runs `maskedSc`, `chanTables`, `chanEvalTables`, and the
final check on `u ++ more`, returning `true` iff it accepts with every claim holding on `(Chat, Gc, Psi)`. -/
def ChanBodyGood (lp : List F) (alpha : F) (bp : List F) (rho : F) (cw : List F)
    (slot0 : Nat) (pre1 : List F) (k0 : Nat) (more u : List F) : Bool :=
  let run : Except ZErr (ZClaims F × ISt F) := do
    let s ← (zInteractive P).count ⟨pre1, u ++ more, k0⟩ ((gkrTables d).length + (evalTables d).length)
    let (((ptb, f), lc), s) ← maskedSc ι (zInteractive P) (nMax d + 2) (chanDeg d K) slot0 s
    let ((totB, clsB), s) ← chanTables ι limb (zInteractive P) d pub K lp alpha bp ptb
      (groupOffsets d K (gkrTables d) 0) s
    let ((totE, clsE), s) ← chanEvalTables ι (zInteractive P) d pub rho cw ptb (evalTables d) s
    if f = add totB totE then
      .ok (⟨clsB.cols ++ clsE.cols, lc, clsB.psi ++ clsE.psi⟩, s)
    else .error .channel
  match run with
  | .ok (cls, _) => decide (ZkClaimsOk ι limb d pub Chat Gc Psi cls)
  | .error _ => false

theorem chanBodyGood_masked (lp : List F) (alpha : F) (bp : List F) (rho : F) (cw : List F)
    (slot0 : Nat) (pre1 : List F) (k0 : Nat) (more : List F)
    (rm : F) (ptb : List F) (hpt : ptb.length = nMax d + 2)
    (h : ChanBodyGood ι limb d pub Chat Gc Psi P K lp alpha bp rho cw slot0 pre1 k0 more
      (rm :: ptb) = true) :
    MaskedGood (node ι) (dzkOf (chanDeg d K))
      (chanAllTerms ι limb d pub Chat Psi K lp alpha bp rho cw)
      (zkMasks ι limb Gc slot0 (nMax d + 2) (ellOf (chanDeg d K)))
      ((P pre1 k0).getD 0 zero)
      (fun rm q => P (pre1 ++ [rm] ++ q) (k0 + 1 + q.length)) (rm :: ptb) = true := by
  have hD : 0 < dzkOf (chanDeg d K) := by
    have h1 := (dzkOf_spec (chanDeg d K)).1
    have h2 : 2 ≤ chanDeg d K := Nat.le_add_right 2 _
    omega
  unfold ChanBodyGood at h
  simp only [List.cons_append, zInteractive_count, bind, Except.bind] at h
  unfold maskedSc at h
  simp only [zInteractive_count, zInteractive_recv, bind, Except.bind] at h
  by_cases h1 : (P pre1 k0).length = 1
  · rw [ite_eq_left h1] at h
    simp only [zInteractive_draw] at h
    have hsc := scZ_interactive ι P _ hD (pre1 ++ [rm]) more (k0 + 1) ptb []
      (mul rm ((P pre1 k0).getD 0 zero))
    simp only [List.append_nil, List.length_nil, Nat.add_zero] at hsc
    rw [← hpt, hsc] at h
    unfold MaskedGood
    simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
    cases hrun : scRunRust (node ι) (fun q => P (pre1 ++ [rm] ++ q) (k0 + 1 + q.length))
        (fun _ => dzkOf (chanDeg d K)) [] (mul rm ((P pre1 k0).getD 0 zero)) ptb with
    | none => rw [hrun] at h; simp at h
    | some c =>
      rw [hrun] at h
      simp only at h
      by_cases h2 : (P (pre1 ++ [rm] ++ ptb) (k0 + 1 + ptb.length)).length = ptb.length
      · rw [ite_eq_left h2] at h
        simp only [List.nil_append] at h
        generalize hct : chanTables ι limb (zInteractive P) d pub K lp
          alpha bp ptb (groupOffsets d K (gkrTables d) 0) _ = ct at h
        rcases ct with e | ⟨⟨totB, clsB⟩, s'⟩
        · simp at h
        · simp only at h
          generalize hce : chanEvalTables ι (zInteractive P) d pub rho cw ptb (evalTables d) s' = ce at h
          rcases ce with e | ⟨⟨totE, clsE⟩, s''⟩
          · simp at h
          · simp only at h
            generalize hge : P (pre1 ++ [rm] ++ ptb) (k0 + 1 + ptb.length) = ge at h h2
            by_cases hchk : sub c (mul rm (Dsig.Piop.ZkVerifier.sumF ge)) = add totB totE
            · rw [ite_eq_left hchk] at h
              have hcl : ZkClaimsOk ι limb d pub Chat Gc Psi ⟨clsB.cols ++ clsE.cols, _, clsB.psi ++ clsE.psi⟩ :=
                of_decide_eq_true h
              apply decide_eq_true
              have hmask : maskVal (zkMasks ι limb Gc slot0 (nMax d + 2) (ellOf (chanDeg d K))) 0 ptb
                  = Dsig.Piop.ZkVerifier.sumF ge := by
                unfold zkMasks
                rw [List.range_eq_range', maskVal_range', list_eq_range_getD ge, h2, hpt,
                  ← List.range_eq_range']
                congr 1
                apply List.map_congr_left
                intro i hi
                rw [List.mem_range] at hi
                have hmem := hcl.2.1 ⟨slot0 + i, ellOf (chanDeg d K), ptb.getD i zero, ge.getD i zero⟩ (by
                  show _ ∈ List.map _ _
                  rw [zipIdx_zip_map ptb ge h2.symm (fun r g i =>
                    (⟨slot0 + i, ellOf (chanDeg d K), r, g⟩ : LibraClaim F))]
                  exact List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
                have hmem' : ge.getD i zero
                    = libraEval ι limb Gc (slot0 + i) (ellOf (chanDeg d K)) (ptb.getD i zero) := hmem
                rw [hmem', libraEval_eq]
              have hmem_go : ∀ (ts : List Nat) (o : Nat) (p : Nat × Nat),
                  p ∈ groupOffsets d K ts o → p.1 ∈ ts := by
                intro ts; induction ts with
                | nil => intro _ _ h; cases h
                | cons ti ts ih =>
                  intro o p h
                  rcases List.mem_cons.mp h with rfl | h
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (ih _ _ h)
              have hnol : ∀ (tts : List (Nat × Nat)) (s0 s1 : ISt F) (t0 : F) (cl0 : ZClaims F),
                  chanTables ι limb (zInteractive P) d pub K lp alpha bp
                    ptb tts s0 = .ok ((t0, cl0), s1) → cl0.libra = [] := by
                intro tts; induction tts with
                | nil => intro _ _ _ _ heq; cases heq; rfl
                | cons tt tts iht =>
                  intro s0 s1 t0 cl0 heq
                  unfold chanTables at heq
                  obtain ⟨⟨⟨_, c1⟩, s1'⟩, hc1, heq⟩ := bind_ok heq
                  obtain ⟨⟨⟨_, c2⟩, s2'⟩, hc2, heq⟩ := bind_ok heq
                  cases heq
                  unfold chanTable at hc1
                  obtain ⟨⟨_, _⟩, _, hc1⟩ := bind_ok hc1
                  obtain ⟨⟨_, _⟩, _, hc1⟩ := bind_ok hc1
                  cases hc1
                  simp [ZClaims.app, iht _ _ _ _ hc2]
              have hclsB_ok : ZkClaimsOk ι limb d pub Chat Gc Psi clsB :=
                ⟨(fun cl hcm => hcl.1 cl (List.mem_append_left _ hcm)),
                 (fun cl hclm => by rw [hnol _ _ _ _ _ hct] at hclm; cases hclm),
                 (fun cl hcm => hcl.2.2 cl (List.mem_append_left _ hcm))⟩
              have hclsE_ok : ZkClaimsOk ι limb d pub Chat Gc Psi clsE :=
                ⟨(fun cl hcm => hcl.1 cl (List.mem_append_right _ hcm)),
                 (fun cl hclm => by rw [(chanEvalTables_no_libra_psi ι d pub P rho cw _ _ _ _ _ _ hce).1] at hclm; cases hclm),
                 (fun cl hcm => hcl.2.2 cl (List.mem_append_right _ hcm))⟩
              have htotB := chanTables_true ι limb d pub Chat Gc Psi P K lp
                alpha bp ptb hpt _ _ _ totB clsB
                (fun p hp => lt_of_mem_gkrTables d (hmem_go (gkrTables d) 0 p hp)) hct hclsB_ok
              have htotE := chanEvalTables_true ι limb d pub Chat Gc Psi P rho cw ptb hpt
                (evalTables d) s' s'' totE clsE (fun ti hti => lt_of_mem_evalTables d hti) hce hclsE_ok
              rw [hmask, hchk, htotB, htotE]
              unfold chanAllTerms
              rw [evalMle_append]
              congr 1
              · unfold chanTerms
                rw [evalMle_flatMap]
                congr 1
                apply List.map_congr_left
                intro ⟨ti, group0⟩ _
                rw [evalMle_prependF, evalMle_flatMap]
                dsimp only [Factor.full]
                congr 1; congr 1
                apply List.map_congr_left
                intro ⟨g, j⟩ _
                rw [evalMle_scaleT, evalMle_prependF]
                dsimp only [Factor.full]
                have hgf := congrArg Prod.fst
                  (evalMle_groupFracTerms ι d (repZkHat ι d pub Chat ti) lp alpha bp g ptb)
                dsimp only at hgf
                rw [hgf, mul_comm (mle (repPsiTab ι limb d Psi ti (group0 + j)) ptb), mul_assoc]
              · unfold chanEvalTerms
                rw [evalMle_flatMap]
                congr 1
                apply List.map_congr_left
                intro ti _
                rw [evalMle_prependF, evalMle_flatMap]
                dsimp only [Factor.full]
                congr 1; congr 1
                apply List.map_congr_left
                intro ct _
                rw [evalMle_scaleT, evalMle_prependF, evalMle_exprTerms]
            · rw [ite_eq_right hchk] at h; simp at h
      · rw [ite_eq_right h2] at h; simp at h
  · rw [ite_eq_right h1] at h; simp at h

/-- **Masked channel-check soundness (bus clause, with arbitrary `evalChecks`).** When every
table's inverse check holds on the slice (`SliceInvOk`) while bus `bi` violates `BalEvent` at
`(alpha, beta)`, `ChanZGood` holds on at most
`(B - 1) + (if evalTables = [] then 0 else E) + (1 + (nMax + 2) · d_zk)` of `|S|`. -/
theorem zk_channel_sound (hι : FpHom ι) (ha : Admissible d) (heva : EvalAdmissible d)
    (hne : (gkrTables d).isEmpty = false)
    (S : List F) (hS : S.Nodup) (alpha beta : F) (slot0 : Nat) (pre0 : List F) (k0 : Nat)
    (more : List F) (hdeg : dzkOf (chanDeg d K) + 1 ≤ p61)
    (hinv : SliceInvOk ι limb d pub Chat Psi K alpha (powers beta (maxArity d)))
    (bi : Nat) (hbi : bi < (buses d).length)
    (hnotbal : ¬ BalEvent (busRows ι d pub Chat [] bi) alpha beta) :
    ((tuples S (1 + (if (evalTables d).isEmpty then 0 else 2) + (1 + (nMax d + 2)))).filter
        (ChanZGood ι limb d pub Chat Gc Psi P K alpha (powers beta (maxArity d)) slot0 pre0 k0 more)).length
      * S.length
      ≤ ((buses d).length - 1 + (if (evalTables d).isEmpty then 0 else d.evalChecks.length)
          + (1 + (nMax d + 2) * dzkOf (chanDeg d K)))
        * S.length ^ (1 + (if (evalTables d).isEmpty then 0 else 2) + (1 + (nMax d + 2))) := by
  let bp := powers beta (maxArity d)
  let m := nMax d + 2
  let D := dzkOf (chanDeg d K)
  let B := (buses d).length
  let cs : List F := (List.range B).map (fun b =>
    Dsig.Piop.Verifier.sumF ((busRows ι d pub Chat [] b).map (fun r =>
      mul r.1 (LawfulField.inv (sub alpha (comp r.2 beta))))))
  have hmem_go_of : ∀ (ts : List Nat) (o ti : Nat), ti ∈ ts →
      ∃ g0, (ti, g0) ∈ groupOffsets d K ts o := by
    intro ts; induction ts with
    | nil => intro _ _ h; cases h
    | cons t ts ih =>
      intro o ti h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨o, List.mem_cons_self⟩
      · obtain ⟨g0, hg0⟩ := ih _ ti h
        exact ⟨g0, List.mem_cons_of_mem _ hg0⟩
  have hnopole : ∀ r ∈ busRows ι d pub Chat [] bi, alpha ≠ comp r.2 beta := by
    intro r hr heq
    simp only [busRows, List.mem_flatMap, List.mem_map, List.mem_range] at hr
    obtain ⟨k, hk, x, hx, rfl⟩ := hr
    let ti := (termAt d (bi, k)).table
    have hti_lt : ti < d.tables.length := ha.termTableLt bi k hbi hk
    have hmem_tms : (bi, k) ∈ termsOf d ti := by
      have hf := termsOf_filter_bi d bi ti hbi
      have h1 : (bi, k) ∈ (termsOf d ti).filter (fun bk => bk.1 == bi) := by
        rw [hf]
        exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hk, by simp [ti]⟩, rfl⟩
      exact (List.mem_filter.mp h1).1
    have hti_gkr : ti ∈ gkrTables d := by
      simp only [gkrTables, List.mem_filter, List.mem_range, hti_lt, true_and, Bool.not_eq_true',
        List.isEmpty_eq_false_iff]
      exact List.ne_nil_of_mem hmem_tms
    obtain ⟨g0, hg0⟩ := hmem_go_of (gkrTables d) 0 ti hti_gkr
    let psis : List F := (List.range (groupsAt d K ti).length).map (fun jg => psiTab ι limb Psi (g0 + jg) x)
    have hdens := grouped_dens_ne_zero ι d alpha bp (fun nm => zkHat ι d pub Chat ti nm x) K ti psis
      (fun p hp => by
        obtain ⟨i, hi, hp_eq⟩ := List.mem_iff_getElem.mp hp
        have hi' : i < (groupsAt d K ti).length := by simp [psis] at hi; exact hi
        have hpeq : p = ((groupsAt d K ti)[i], psiTab ι limb Psi (g0 + i) x) := by
          rw [← hp_eq]; simp [psis]
        rw [hpeq]
        exact hinv (ti, g0) hg0 ((groupsAt d K ti)[i], i)
          (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi')) x hx)
      (by simp [psis])
      (bi, k) hmem_tms
    have hcongr_leaf : leaf ι (termAt d (bi, k)) alpha bp (fun nm => zkHat ι d pub Chat ti nm x)
        = leaf ι (termAt d (bi, k)) alpha bp (rowEnv ι d pub Chat [] ti x) :=
      leaf_congr ι _ _ _ _ _ (fun nm _ => zkHat_eq_colTab ι d pub Chat ti nm x hx)
    rw [hcongr_leaf] at hdens
    apply hdens
    unfold leaf
    rw [tupleSum_powers _ _ _ _ (tuple_le_maxArity d bi k hbi hk)]
    show sub alpha _ = zero
    rw [heq, sub_self]
  have hbi_nz : Dsig.Piop.Verifier.sumF ((busRows ι d pub Chat [] bi).map (fun r =>
      mul r.1 (LawfulField.inv (sub alpha (comp r.2 beta))))) ≠ zero :=
    fun hsum => hnotbal ⟨hnopole, hsum⟩
  let A1 : List F → Bool := fun u => decide (UniPoly.evalCoeffs cs (u.getD 0 zero) = zero)
  have hA1 : ((tuples S 1).filter A1).length * S.length ≤ (B - 1) * S.length ^ 1 := by
    rw [tuples_one_filter, Nat.pow_one]
    apply Nat.mul_le_mul_right
    exact schwartzZippel_roots_le_deg (B - 1) ⟨cs⟩ S hS
      (by show cs.length ≤ B - 1 + 1; simp only [cs, List.length_map, List.length_range]; omega)
      ⟨_, List.mem_map.mpr ⟨bi, List.mem_range.mpr hbi, rfl⟩, hbi_nz⟩
  have hspec := dzkOf_spec (chanDeg d K)
  have haff : ∀ ti ∈ gkrTables d, ∀ bk ∈ termsOf d ti, TermAffine (termAt d bk) :=
    fun _ _ bk _ => ha.termAffine bk
  cases hevt : (evalTables d).isEmpty
  · -- Case 1: evalTables d is nonempty (`rho` and `eps` drawn after `lam`).
    simp only [Bool.false_eq_true, ite_false]
    have hN : 1 + 2 + (1 + m) = (1 + 2) + (1 + m) := rfl
    rw [hN]
    let B2 : List F → Bool := fun u =>
      let lam := u.getD 0 zero
      let rho := u.getD 1 zero
      let eps := u.getD 2 zero
      let B0 := UniPoly.evalCoeffs cs lam
      let Es := (List.range d.evalChecks.length).map (fun ci =>
        evalCheckAt ι d pub Chat (d.evalChecks.getD ci ⟨"", []⟩) rho)
      A1 (u.take 1) || decide (UniPoly.evalCoeffs (B0 :: Es) eps = zero)
    have hB2 : ((tuples S (1 + 2)).filter B2).length * S.length
        ≤ ((B - 1) + d.evalChecks.length) * S.length ^ (1 + 2) := by
      refine count_compose S 1 2 (B - 1) d.evalChecks.length A1 B2 hA1 (fun p hp hAp => ?_)
      obtain ⟨lam, τ, rfl, hτ⟩ := tuples_cons_of_mem S 0 p hp
      simp only [tuples, List.mem_singleton] at hτ; subst hτ
      have hB0_nz : UniPoly.evalCoeffs cs lam ≠ zero := by
        intro h0; have : A1 [lam] = true := decide_eq_true h0; rw [hAp] at this; cases this
      have hcongr : (tuples S 2).filter (fun s => B2 ([lam] ++ s))
          = (tuples S 2).filter (fun s =>
              let rho := s.getD 0 zero
              let eps := s.getD 1 zero
              let Es := (List.range d.evalChecks.length).map (fun ci =>
                evalCheckAt ι d pub Chat (d.evalChecks.getD ci ⟨"", []⟩) rho)
              decide (UniPoly.evalCoeffs (UniPoly.evalCoeffs cs lam :: Es) eps = zero)) := by
        apply List.filter_congr; intro s _
        show (A1 [lam] || _) = _
        rw [hAp]; simp
      rw [hcongr]
      have hmid := count_middle S 1 1 0 d.evalChecks.length
        (fun s =>
          let rho := s.getD 0 zero
          let eps := s.getD 1 zero
          let Es := (List.range d.evalChecks.length).map (fun ci =>
            evalCheckAt ι d pub Chat (d.evalChecks.getD ci ⟨"", []⟩) rho)
          decide (UniPoly.evalCoeffs (UniPoly.evalCoeffs cs lam :: Es) eps = zero))
        (fun x _ y =>
          let rho := x.getD 0 zero
          let eps := y.getD 0 zero
          let Es := (List.range d.evalChecks.length).map (fun ci =>
            evalCheckAt ι d pub Chat (d.evalChecks.getD ci ⟨"", []⟩) rho)
          decide (UniPoly.evalCoeffs (UniPoly.evalCoeffs cs lam :: Es) eps = zero))
        (fun x y z hx hy hz hg => by
          have hxl := tuples_length S 1 x hx
          have hyl := tuples_length S 1 y hy
          obtain ⟨rho, r0, rfl, hr0⟩ := tuples_cons_of_mem S 0 x hx
          obtain ⟨eps, e0, rfl, he0⟩ := tuples_cons_of_mem S 0 y hy
          simp only [tuples, List.mem_singleton] at hr0 he0; subst hr0 he0
          simpa using hg)
        (fun x _ => by
          rw [tuples_one_filter, Nat.pow_one]
          apply Nat.mul_le_mul_right
          let Es := (List.range d.evalChecks.length).map (fun ci =>
            evalCheckAt ι d pub Chat (d.evalChecks.getD ci ⟨"", []⟩) (x.getD 0 zero))
          exact schwartzZippel_roots_le_deg d.evalChecks.length ⟨UniPoly.evalCoeffs cs lam :: Es⟩ S hS
            (by simp [Es]) ⟨UniPoly.evalCoeffs cs lam, List.mem_cons_self, hB0_nz⟩)
      simpa using hmid
    exact count_compose S (1 + 2) (1 + m) ((B - 1) + d.evalChecks.length) (1 + m * D) B2
      (ChanZGood ι limb d pub Chat Gc Psi P K alpha bp slot0 pre0 k0 more) hB2 (fun p hp hBp => by
        obtain ⟨lam, rest1, rfl, hrest1⟩ := tuples_cons_of_mem S 2 p hp
        obtain ⟨rho, rest2, rfl, hrest2⟩ := tuples_cons_of_mem S 1 rest1 hrest1
        obtain ⟨eps, rest3, rfl, hrest3⟩ := tuples_cons_of_mem S 0 rest2 hrest2
        simp only [tuples, List.mem_singleton] at hrest3; subst hrest3
        let cw := (powers eps (d.evalChecks.length + 1)).drop 1
        have hF : cubeSum (chanAllTerms ι limb d pub Chat Psi K (powers lam B) alpha bp rho cw) m ≠ zero := by
          unfold chanAllTerms
          rw [Wide.cubeSum_append,
            cubeSum_chanTerms_of_sliceInvOk ι limb d pub Chat Psi K hι ha lam alpha beta hinv,
            cubeSum_chanEvalTerms ι d pub Chat hι ha heva rho cw]
          let Es := (List.range d.evalChecks.length).map (fun ci =>
            evalCheckAt ι d pub Chat (d.evalChecks.getD ci ⟨"", []⟩) rho)
          have heq : sumTo (fun ci => mul (cw.getD ci zero)
                (evalCheckAt ι d pub Chat (d.evalChecks.getD ci ⟨"", []⟩) rho)) d.evalChecks.length
              = sumTo (fun ci => mul (((powers eps (Es.length + 1)).drop 1).getD ci zero)
                  (Es.getD ci zero)) Es.length := by
            have hlen : Es.length = d.evalChecks.length := by simp [Es]
            rw [hlen]
            apply sumTo_congr; intro ci hci
            have hget : Es.getD ci zero = evalCheckAt ι d pub Chat (d.evalChecks.getD ci ⟨"", []⟩) rho := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [Es]; exact hci)]
              simp [Es]
            rw [hget]
          rw [heq, evalCoeffs_cons_evalChecks]
          intro h0
          have : B2 [lam, rho, eps] = true := by
            show (A1 [lam] || decide (UniPoly.evalCoeffs (UniPoly.evalCoeffs cs lam :: Es) eps = zero)) = true
            rw [h0]; simp
          rw [hBp] at this; cases this
        have hsc := masked_sumcheck_sound S hS (node ι) hι.map_zero hι.map_one m D
          (nodesDistinct_of_emb ι hι.toNodeEmb _ hdeg)
          (chanAllTerms ι limb d pub Chat Psi K (powers lam B) alpha bp rho cw)
          (chanAllTerms_valid ι limb d pub Chat Psi K (powers lam B) alpha bp rho cw haff)
          (fun t ht i => Nat.le_trans (chanAllTerms_deg ι limb d pub Chat Psi K heva (powers lam B) alpha bp rho cw haff t ht i) hspec.1)
          (zkMasks ι limb Gc slot0 m (ellOf (chanDeg d K))) (by simp [zkMasks])
          (fun q hq => by
            simp only [zkMasks, List.mem_map] at hq
            obtain ⟨i, _, rfl⟩ := hq
            have := libraPoly_length ι limb Gc (slot0 + i) (ellOf (chanDeg d K))
            omega)
          ((P (pre0 ++ [lam, rho, eps]) k0).getD 0 zero)
          (fun rm q => P (pre0 ++ [lam, rho, eps] ++ [rm] ++ q) (k0 + 1 + q.length)) hF
        refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ ?_)) hsc
        intro u hu hgood
        obtain ⟨rm, ptb, rfl, hptb⟩ := tuples_cons_of_mem S m u (by rwa [Nat.add_comm] at hu)
        have hptl : ptb.length = m := tuples_length S m ptb hptb
        apply chanBodyGood_masked ι limb d pub Chat Gc Psi P K (powers lam B) alpha bp rho cw
          slot0 (pre0 ++ [lam, rho, eps]) k0 more rm ptb hptl
        unfold ChanZGood channelZ at hgood
        simp only [hne, hevt, Bool.false_eq_true, ite_false, List.cons_append, List.append_assoc,
          zInteractive_draw, bind, Except.bind] at hgood
        simpa only [ChanBodyGood, bind, Except.bind, List.append_assoc, List.cons_append, List.nil_append] using hgood)
  · -- Case 2: evalTables d is empty (no `rho`, `eps` drawn).
    simp only [ite_true, Nat.add_zero]
    have hevt_nil : evalTables d = [] := List.isEmpty_iff.mp hevt
    exact count_compose S 1 (1 + m) (B - 1) (1 + m * D) A1
      (ChanZGood ι limb d pub Chat Gc Psi P K alpha bp slot0 pre0 k0 more) hA1 (fun p hp hAp => by
        obtain ⟨lam, τ, rfl, hτ⟩ := tuples_cons_of_mem S 0 p hp
        simp only [tuples, List.mem_singleton] at hτ; subst hτ
        have hF : cubeSum (chanAllTerms ι limb d pub Chat Psi K (powers lam B) alpha bp zero []) m ≠ zero := by
          unfold chanAllTerms chanEvalTerms
          rw [hevt_nil]
          simp only [List.flatMap_nil, prependF, List.map_nil, List.append_nil]
          rw [cubeSum_chanTerms_of_sliceInvOk ι limb d pub Chat Psi K hι ha lam alpha beta hinv]
          intro h0
          have : A1 [lam] = true := decide_eq_true h0
          rw [hAp] at this; cases this
        have hsc := masked_sumcheck_sound S hS (node ι) hι.map_zero hι.map_one m D
          (nodesDistinct_of_emb ι hι.toNodeEmb _ hdeg)
          (chanAllTerms ι limb d pub Chat Psi K (powers lam B) alpha bp zero [])
          (chanAllTerms_valid ι limb d pub Chat Psi K (powers lam B) alpha bp zero [] haff)
          (fun t ht i => Nat.le_trans (chanAllTerms_deg ι limb d pub Chat Psi K heva (powers lam B) alpha bp zero [] haff t ht i) hspec.1)
          (zkMasks ι limb Gc slot0 m (ellOf (chanDeg d K))) (by simp [zkMasks])
          (fun q hq => by
            simp only [zkMasks, List.mem_map] at hq
            obtain ⟨i, _, rfl⟩ := hq
            have := libraPoly_length ι limb Gc (slot0 + i) (ellOf (chanDeg d K))
            omega)
          ((P (pre0 ++ [lam]) k0).getD 0 zero)
          (fun rm q => P (pre0 ++ [lam] ++ [rm] ++ q) (k0 + 1 + q.length)) hF
        refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ ?_)) hsc
        intro u hu hgood
        obtain ⟨rm, ptb, rfl, hptb⟩ := tuples_cons_of_mem S m u (by rwa [Nat.add_comm] at hu)
        have hptl : ptb.length = m := tuples_length S m ptb hptb
        apply chanBodyGood_masked ι limb d pub Chat Gc Psi P K (powers lam B) alpha bp zero []
          slot0 (pre0 ++ [lam]) k0 more rm ptb hptl
        unfold ChanZGood channelZ at hgood
        simp only [hne, hevt, Bool.false_eq_true, ite_false, ite_true, List.cons_append,
          List.append_assoc, zInteractive_draw, bind, Except.bind] at hgood
        simpa only [ChanBodyGood, bind, Except.bind, List.append_assoc, List.cons_append, List.nil_append] using hgood)

/-- Eval-check tail of `channelZ` starting right before drawing `(rho, eps)`: draws `rho` and `eps`,
then runs `ChanBodyGood` on the remaining challenges. -/
def ChanEvalZGood (lp : List F) (alpha : F) (bp : List F) (slot0 : Nat) (pre1 : List F) (k0 : Nat)
    (more u : List F) : Bool :=
  match u with
  | rho :: eps :: rest =>
    ChanBodyGood ι limb d pub Chat Gc Psi P K lp alpha bp rho
      ((powers eps (d.evalChecks.length + 1)).drop 1) slot0 (pre1 ++ [rho, eps]) k0 more rest
  | _ => false

/-- **Masked channel-check soundness (eval-check clause).** For ANY fixed bus weights `lp` (even
without `SliceInvOk`!), if eval check `ci < d.evalChecks.length` fails `evalCheckSat`, then on the
`2 + (1 + (nMax + 2))` challenges `(rho, eps, rm, ptb)`, `ChanEvalZGood` holds on at most
`evalCheckDegree d c + d.evalChecks.length + (1 + (nMax + 2) · d_zk)` of `|S|`. -/
theorem zk_channel_eval_sound (hι : FpHom ι) (ha : Admissible d) (heva : EvalAdmissible d)
    (S : List F) (hS : S.Nodup) (lp : List F) (alpha : F) (bp : List F)
    (slot0 : Nat) (pre1 : List F) (k0 : Nat) (more : List F)
    (hdeg : dzkOf (chanDeg d K) + 1 ≤ p61)
    (ci : Nat) (hci : ci < d.evalChecks.length)
    (hnot : ¬ evalCheckSat d pub Chat d.evalChecks[ci]) :
    ((tuples S (2 + (1 + (nMax d + 2)))).filter
        (ChanEvalZGood ι limb d pub Chat Gc Psi P K lp alpha bp slot0 pre1 k0 more)).length
      * S.length
      ≤ (evalCheckDegree d d.evalChecks[ci] + d.evalChecks.length
          + (1 + (nMax d + 2) * dzkOf (chanDeg d K)))
        * S.length ^ (2 + (1 + (nMax d + 2))) := by
  let m := nMax d + 2
  let D := dzkOf (chanDeg d K)
  let c := d.evalChecks[ci]
  let B0 := cubeSum (chanTerms ι limb d pub Chat Psi K lp alpha bp) m
  have hcmem : c ∈ d.evalChecks := List.getElem_mem hci
  -- Step 1 (`rho`): `evalCheckAt c rho = 0` holds for at most `evalCheckDegree d c` values of `rho`.
  let A1 : List F → Bool := fun u => decide (evalCheckAt ι d pub Chat c (u.getD 0 zero) = zero)
  have hA1 : ((tuples S 1).filter A1).length * S.length ≤ evalCheckDegree d c * S.length ^ 1 := by
    rw [tuples_one_filter, Nat.pow_one]
    apply Nat.mul_le_mul_right
    exact evalCheckAt_roots_le ι hι d pub Chat heva hcmem hnot S hS
  -- Step 2 (`eps`): off `A1`, `B0 + Σ eps^(j+1) E_j(rho)` has nonzero `(ci+1)`-th coeff `E_ci(rho)`.
  let B2 : List F → Bool := fun u =>
    let rho := u.getD 0 zero
    let eps := u.getD 1 zero
    let Es := (List.range d.evalChecks.length).map (fun j =>
      evalCheckAt ι d pub Chat (d.evalChecks.getD j ⟨"", []⟩) rho)
    A1 (u.take 1) || decide (UniPoly.evalCoeffs (B0 :: Es) eps = zero)
  have hB2 : ((tuples S (1 + 1)).filter B2).length * S.length
      ≤ (evalCheckDegree d c + d.evalChecks.length) * S.length ^ (1 + 1) := by
    refine count_compose S 1 1 (evalCheckDegree d c) d.evalChecks.length A1 B2 hA1 (fun p hp hAp => ?_)
    obtain ⟨rho, τ, rfl, hτ⟩ := tuples_cons_of_mem S 0 p hp
    simp only [tuples, List.mem_singleton] at hτ; subst hτ
    have hEc_nz : evalCheckAt ι d pub Chat c rho ≠ zero := by
      intro h0; have : A1 [rho] = true := decide_eq_true h0; rw [hAp] at this; cases this
    let Es := (List.range d.evalChecks.length).map (fun j =>
      evalCheckAt ι d pub Chat (d.evalChecks.getD j ⟨"", []⟩) rho)
    have hcongr : (tuples S 1).filter (fun s => B2 ([rho] ++ s))
        = (tuples S 1).filter (fun s => decide (UniPoly.evalCoeffs (B0 :: Es) (s.getD 0 zero) = zero)) := by
      apply List.filter_congr; intro s _
      show (A1 [rho] || _) = _
      rw [hAp]; simp [Es]
    rw [hcongr, tuples_one_filter, Nat.pow_one]
    apply Nat.mul_le_mul_right
    have hmem_Es : evalCheckAt ι d pub Chat c rho ∈ B0 :: Es := by
      apply List.mem_cons_of_mem
      refine List.mem_map.mpr ⟨ci, List.mem_range.mpr hci, ?_⟩
      simp [c, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci]
    exact schwartzZippel_roots_le_deg d.evalChecks.length ⟨B0 :: Es⟩ S hS (by simp [Es])
      ⟨evalCheckAt ι d pub Chat c rho, hmem_Es, hEc_nz⟩
  -- Step 3 (`rm :: ptb`): off `B2`, `cubeSum (chanAllTerms ...) ≠ 0`, so `masked_sumcheck_sound` applies!
  have hspec := dzkOf_spec (chanDeg d K)
  have haff : ∀ ti ∈ gkrTables d, ∀ bk ∈ termsOf d ti, TermAffine (termAt d bk) :=
    fun _ _ bk _ => ha.termAffine bk
  exact count_compose S 2 (1 + m) (evalCheckDegree d c + d.evalChecks.length) (1 + m * D) B2
    (ChanEvalZGood ι limb d pub Chat Gc Psi P K lp alpha bp slot0 pre1 k0 more) hB2 (fun p hp hBp => by
      obtain ⟨rho, rest1, rfl, hrest1⟩ := tuples_cons_of_mem S 1 p hp
      obtain ⟨eps, rest2, rfl, hrest2⟩ := tuples_cons_of_mem S 0 rest1 hrest1
      simp only [tuples, List.mem_singleton] at hrest2; subst hrest2
      let cw := (powers eps (d.evalChecks.length + 1)).drop 1
      have hF : cubeSum (chanAllTerms ι limb d pub Chat Psi K lp alpha bp rho cw) m ≠ zero := by
        unfold chanAllTerms
        rw [Wide.cubeSum_append, cubeSum_chanEvalTerms ι d pub Chat hι ha heva rho cw]
        let Es := (List.range d.evalChecks.length).map (fun j =>
          evalCheckAt ι d pub Chat (d.evalChecks.getD j ⟨"", []⟩) rho)
        have heq : sumTo (fun j => mul (cw.getD j zero)
              (evalCheckAt ι d pub Chat (d.evalChecks.getD j ⟨"", []⟩) rho)) d.evalChecks.length
            = sumTo (fun j => mul (((powers eps (Es.length + 1)).drop 1).getD j zero)
                (Es.getD j zero)) Es.length := by
          have hlen : Es.length = d.evalChecks.length := by simp [Es]
          rw [hlen]
          apply sumTo_congr; intro j hj
          have hget : Es.getD j zero = evalCheckAt ι d pub Chat (d.evalChecks.getD j ⟨"", []⟩) rho := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [Es]; exact hj)]
            simp [Es]
          rw [hget]
        rw [heq, evalCoeffs_cons_evalChecks]
        intro h0
        have : B2 [rho, eps] = true := by
          show (A1 [rho] || decide (UniPoly.evalCoeffs (B0 :: Es) eps = zero)) = true
          rw [h0]; simp
        rw [hBp] at this; cases this
      have hsc := masked_sumcheck_sound S hS (node ι) hι.map_zero hι.map_one m D
        (nodesDistinct_of_emb ι hι.toNodeEmb _ hdeg)
        (chanAllTerms ι limb d pub Chat Psi K lp alpha bp rho cw)
        (chanAllTerms_valid ι limb d pub Chat Psi K lp alpha bp rho cw haff)
        (fun t ht i => Nat.le_trans (chanAllTerms_deg ι limb d pub Chat Psi K heva lp alpha bp rho cw haff t ht i) hspec.1)
        (zkMasks ι limb Gc slot0 m (ellOf (chanDeg d K))) (by simp [zkMasks])
        (fun q hq => by
          simp only [zkMasks, List.mem_map] at hq
          obtain ⟨i, _, rfl⟩ := hq
          have := libraPoly_length ι limb Gc (slot0 + i) (ellOf (chanDeg d K))
          omega)
        ((P (pre1 ++ [rho, eps]) k0).getD 0 zero)
        (fun rm q => P (pre1 ++ [rho, eps] ++ [rm] ++ q) (k0 + 1 + q.length)) hF
      refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ ?_)) hsc
      intro u hu hgood
      obtain ⟨rm, ptb, rfl, hptb⟩ := tuples_cons_of_mem S m u (by rwa [Nat.add_comm] at hu)
      have hptl : ptb.length = m := tuples_length S m ptb hptb
      exact chanBodyGood_masked ι limb d pub Chat Gc Psi P K lp alpha bp rho cw
        slot0 (pre1 ++ [rho, eps]) k0 more rm ptb hptl hgood)

end ZkChannel

/-! ## 5. Placement inside `verifyZk`, `piop_zk_sound`, `piop_zk_extract`, and Phase 2 -/

section ZkMain

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (limb : Nat → F)
  (d : CanonicalDescriptor) (pub Chat : TableAssignment) (Gc Psi : Nat → Nat → Nat → Fp61)
  (P : List F → Nat → List F) (K : Nat)

/-- Static challenge and message counts for `zInteractive P`. -/
theorem zRecv_adv {s s' : ISt F} {l : List UInt8} {n : Nat} {m : List F}
    (h : (zInteractive P).recv s l n = .ok (m, s')) : Adv 0 1 s s' := by
  rw [zInteractive_recv] at h
  split at h
  · cases h; exact ⟨Nat.zero_le _, by simp⟩
  · cases h

theorem zDraw_adv {s s' : ISt F} {r : F} (h : (zInteractive P).draw s = .ok (r, s')) :
    Adv 1 0 s s' ∧ s.rest.head? = some r := by
  obtain ⟨pre, rest, k⟩ := s
  cases rest with
  | nil => cases h
  | cons r' rs => rw [zInteractive_draw] at h; cases h; exact ⟨⟨by simp, by simp⟩, rfl⟩

theorem zDrawN_adv : ∀ (n : Nat) (s s' : ISt F) (o : List F),
    ZkVerifier.drawN (zInteractive P) n s = .ok (o, s') → Adv n 0 s s'
  | 0, s, s', _, h => by cases h; exact adv_refl s
  | n + 1, s, s', _, h => by
    obtain ⟨⟨_, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨rs, s2⟩, h2, h⟩ := bind_ok h
    cases h
    exact adv_eq (adv_trans (zDraw_adv P h1).1 (zDrawN_adv n s1 s' rs h2)) (by omega) rfl

theorem scZ_adv (deg : Nat) : ∀ (n : Nat) (c : F) (pt : List F) (s s' : ISt F) (o : List F × F),
    scZ ι (zInteractive P) deg n c pt s = .ok (o, s') → Adv n n s s'
  | 0, _, _, s, _, _, h => by cases h; exact adv_refl s
  | n + 1, _, _, s, s', o, h => by
    obtain ⟨⟨_, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨_, s2⟩, h2, h⟩ := bind_ok h
    exact adv_eq (adv_trans (adv_trans (zRecv_adv P h1) (zDraw_adv P h2).1)
      (scZ_adv deg n _ _ s2 s' o h)) (by omega) (by omega)

theorem maskedSc_adv (rounds rawDeg slot0 : Nat) {s s' : ISt F}
    {o : (List F × F) × List (LibraClaim F)}
    (h : maskedSc ι (zInteractive P) rounds rawDeg slot0 s = .ok (o, s')) :
    Adv (1 + rounds) (2 + rounds) s s' := by
  unfold maskedSc at h
  obtain ⟨s0, h0, h⟩ := bind_ok h; cases h0
  obtain ⟨⟨_, s1⟩, h1, h⟩ := bind_ok h
  obtain ⟨⟨_, s2⟩, h2, h⟩ := bind_ok h
  obtain ⟨⟨_, s3⟩, h3, h⟩ := bind_ok h
  obtain ⟨⟨_, s4⟩, h4, h⟩ := bind_ok h
  cases h
  exact adv_eq (adv_trans (adv_trans (adv_trans (zRecv_adv P h1) (zDraw_adv P h2).1)
    (scZ_adv ι P _ _ _ _ _ _ _ h3)) (zRecv_adv P h4)) (by omega) (by omega)

theorem readZ_adv (ti : Nat) (refs : List Nat) (pt : List F) (label : List UInt8)
    {s s' : ISt F} {o : (Nat → F) × List (ColClaim F)}
    (h : readZ ι (zInteractive P) d pub ti refs pt label s = .ok (o, s')) : Adv 0 1 s s' := by
  unfold readZ at h
  obtain ⟨⟨_, s1⟩, h1, h⟩ := bind_ok h
  cases h
  exact zRecv_adv P h1

theorem readPsi_adv (G group0 : Nat) (pt : List F) (label : List UInt8)
    {s s' : ISt F} {o : List F × List (PsiClaim F)}
    (h : readPsi limb (zInteractive P) G group0 pt label s = .ok (o, s')) : Adv 0 1 s s' := by
  unfold readPsi at h
  obtain ⟨⟨_, s1⟩, h1, h⟩ := bind_ok h
  cases h
  exact zRecv_adv P h1

def zcCZ (ti : Nat) : Nat := 1 + mOf d ti + (1 + mOf d ti)
def zcMZ (ti : Nat) : Nat := mOf d ti + 3
def invMZ (ti : Nat) : Nat := mOf d ti + 4

theorem zcZ_adv (ti slot0 : Nat) {s s' : ISt F} {o : ZClaims F}
    (h : zcZ ι (zInteractive P) d pub ti slot0 s = .ok (o, s')) : Adv (zcCZ d ti) (zcMZ d ti) s s' := by
  unfold zcZ at h
  obtain ⟨⟨_, s1⟩, h1, h⟩ := bind_ok h
  obtain ⟨⟨_, s2⟩, h2, h⟩ := bind_ok h
  obtain ⟨⟨_, s3⟩, h3, h⟩ := bind_ok h
  obtain ⟨⟨_, s4⟩, h4, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · cases h
    exact adv_eq (adv_trans (adv_trans (adv_trans (zDraw_adv P h1).1 (zDrawN_adv P _ _ _ _ h2))
      (maskedSc_adv ι P _ _ _ h3)) (readZ_adv ι d pub P ti _ _ _ h4))
      (by unfold zcCZ mOf; omega) (by unfold zcMZ mOf; omega)
  · cases h

theorem invZ_adv (alpha : F) (bp : List F) (ti slot0 group0 : Nat) {s s' : ISt F} {o : ZClaims F}
    (h : invZ ι limb (zInteractive P) d pub K alpha bp ti slot0 group0 s = .ok (o, s')) :
    Adv (zcCZ d ti) (invMZ d ti) s s' := by
  unfold invZ at h
  obtain ⟨⟨_, s1⟩, h1, h⟩ := bind_ok h
  obtain ⟨⟨_, s2⟩, h2, h⟩ := bind_ok h
  obtain ⟨⟨_, s3⟩, h3, h⟩ := bind_ok h
  obtain ⟨⟨_, s4⟩, h4, h⟩ := bind_ok h
  obtain ⟨⟨_, s5⟩, h5, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · cases h
    exact adv_eq (adv_trans (adv_trans (adv_trans (adv_trans (zDraw_adv P h1).1 (zDrawN_adv P _ _ _ _ h2))
      (maskedSc_adv ι P _ _ _ h3)) (readZ_adv ι d pub P ti _ _ _ h4)) (readPsi_adv limb P _ _ _ _ h5))
      (by unfold zcCZ mOf; omega) (by unfold invMZ mOf; omega)
  · cases h

theorem mapZ_adv {α : Type} (f : α → ISt F → Except ZErr (ZClaims F × ISt F)) (cf mf : α → Nat)
    (hf : ∀ x s s' o, f x s = .ok (o, s') → Adv (cf x) (mf x) s s') :
    ∀ (l : List α) (s s' : ISt F) (o : ZClaims F), mapZ f l s = .ok (o, s') →
      Adv (l.map cf).sum (l.map mf).sum s s'
  | [], s, _, _, h => by cases h; exact adv_refl s
  | x :: l, s, s', _, h => by
    unfold mapZ at h
    obtain ⟨⟨a, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨b, s2⟩, h2, h⟩ := bind_ok h
    cases h
    exact adv_eq (adv_trans (hf x s s1 a h1) (mapZ_adv f cf mf hf l s1 s' b h2)) (by simp) (by simp)

theorem zkClaimsOk_app_left {a b : ZClaims F} (h : ZkClaimsOk ι limb d pub Chat Gc Psi (a.app b)) :
    ZkClaimsOk ι limb d pub Chat Gc Psi a :=
  ⟨fun c hc => h.1 c (List.mem_append_left _ hc),
   fun c hc => h.2.1 c (List.mem_append_left _ hc),
   fun c hc => h.2.2 c (List.mem_append_left _ hc)⟩

theorem zkClaimsOk_app_right {a b : ZClaims F} (h : ZkClaimsOk ι limb d pub Chat Gc Psi (a.app b)) :
    ZkClaimsOk ι limb d pub Chat Gc Psi b :=
  ⟨fun c hc => h.1 c (List.mem_append_right _ hc),
   fun c hc => h.2.1 c (List.mem_append_right _ hc),
   fun c hc => h.2.2 c (List.mem_append_right _ hc)⟩

theorem mapZ_mid {α : Type} (f : α → ISt F → Except ZErr (ZClaims F × ISt F)) (cf mf : α → Nat)
    (hf : ∀ x s s' o, f x s = .ok (o, s') → Adv (cf x) (mf x) s s') (x : α) :
    ∀ (l1 l2 : List α) (s s' : ISt F) (o : ZClaims F), mapZ f (l1 ++ x :: l2) s = .ok (o, s') →
      ∃ s1 s2 ox, Adv (l1.map cf).sum (l1.map mf).sum s s1 ∧ f x s1 = .ok (ox, s2) ∧
        (ZkClaimsOk ι limb d pub Chat Gc Psi o → ZkClaimsOk ι limb d pub Chat Gc Psi ox)
  | [], l2, s, s', o, h => by
    unfold mapZ at h
    obtain ⟨⟨a, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨b, s2⟩, h2, h⟩ := bind_ok h
    cases h
    exact ⟨s, s1, a, adv_refl s, h1, zkClaimsOk_app_left ι limb d pub Chat Gc Psi⟩
  | z :: l1, l2, s, s', o, h => by
    simp only [List.cons_append] at h
    unfold mapZ at h
    obtain ⟨⟨a, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨b, s2⟩, h2, h⟩ := bind_ok h
    cases h
    obtain ⟨t1, t2, ox, hadv, hx, hsub⟩ := mapZ_mid f cf mf hf x l1 l2 s1 s' b h2
    exact ⟨t1, t2, ox, adv_eq (adv_trans (hf z s s1 a h1) hadv) (by simp) (by simp), hx,
      fun ho => hsub (zkClaimsOk_app_right ι limb d pub Chat Gc Psi ho)⟩

/-- Total challenges of `channelZ` (buses and/or eval checks). -/
def chanCZ (d : CanonicalDescriptor) : Nat :=
  if (gkrTables d).isEmpty && (evalTables d).isEmpty then 0
  else (if (gkrTables d).isEmpty then 0 else 1)
     + (if (evalTables d).isEmpty then 0 else 2)
     + (1 + (nMax d + 2))

/-- Total challenges of `verifyZk` (no second phase), covering gates, buses, and eval checks. -/
def numChallengesZk : Nat :=
  2 + ((zcTables d).map (zcCZ d)).sum + ((gkrTables d).map (zcCZ d)).sum + chanCZ d

/-- `verifyZk` on `zInteractive P` accepts and every output claim holds on `(Chat, Gc, Psi)`. -/
def RunGoodZk (u : List F) : Bool :=
  match verifyZk ι limb (zInteractive P) d pub K (fun _ => pub) ⟨[], u, 0⟩ with
  | .ok cls => decide (ZkClaimsOk ι limb d pub Chat Gc Psi cls)
  | .error _ => false

theorem offsets_fst : ∀ (ts : List Nat) (o : Nat), (offsets d ts o).map Prod.fst = ts
  | [], _ => rfl
  | ti :: ts, o => by simp [offsets, offsets_fst ts]

theorem groupOffsets_fst : ∀ (ts : List Nat) (o : Nat), (groupOffsets d K ts o).map Prod.fst = ts
  | [], _ => rfl
  | ti :: ts, o => by simp [groupOffsets, groupOffsets_fst ts]

theorem offsets_length : ∀ (ts : List Nat) (o : Nat), (offsets d ts o).length = ts.length
  | [], _ => rfl
  | _ :: ts, o => by simp [offsets, offsets_length ts]

theorem groupOffsets_length : ∀ (ts : List Nat) (o : Nat), (groupOffsets d K ts o).length = ts.length
  | [], _ => rfl
  | _ :: ts, o => by simp [groupOffsets, groupOffsets_length ts]

theorem verifyZk_gate_sound (hι : NodeEmb ι) (hp2 : d.secondPhase = none)
    (S : List F) (hS : S.Nodup) (ti : Nat) (hti : ti ∈ zcTables d)
    (hdeg : dzkOf (zkRaw d ti) + 1 ≤ p61)
    (hbad : ∃ g ∈ gatesOf d ti, ∃ x, x < 2 ^ (zkTable d ti).logRows ∧
      evalF ι (fun nm => zkHat ι d pub Chat ti nm x) g.expr ≠ zero) :
    ((tuples S (numChallengesZk d)).filter (RunGoodZk ι limb d pub Chat Gc Psi P K)).length * S.length
      ≤ ((gatesOf d ti).length - 1 + mOf d ti
          + (1 + mOf d ti * dzkOf (zkRaw d ti)))
        * S.length ^ numChallengesZk d := by
  have hmem : ∃ o, (ti, o) ∈ offsets d (zcTables d) 0 := by
    have : ti ∈ (offsets d (zcTables d) 0).map Prod.fst := by rw [offsets_fst]; exact hti
    obtain ⟨⟨t', o⟩, hm, heq⟩ := List.mem_map.mp this
    cases heq; exact ⟨o, hm⟩
  obtain ⟨slot0, hmem⟩ := hmem
  obtain ⟨l1, l2, hz⟩ := List.append_of_mem hmem
  let off := 2 + (l1.map (fun p => zcCZ d p.1)).sum
  let k0 := (l1.map (fun p => zcMZ d p.1)).sum
  have hsum_zc : ((offsets d (zcTables d) 0).map (fun p => zcCZ d p.1)).sum
      = ((zcTables d).map (zcCZ d)).sum := by
    show ((offsets d (zcTables d) 0).map ((zcCZ d) ∘ Prod.fst)).sum = _
    rw [← List.map_map, offsets_fst]
  have hle : off + zcCZ d ti ≤ numChallengesZk d := by
    unfold numChallengesZk off
    rw [← hsum_zc, hz]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  have hN : numChallengesZk d = off + zcCZ d ti + (numChallengesZk d - (off + zcCZ d ti)) := by omega
  rw [hN]
  apply count_middle S off (zcCZ d ti) _ _ _
    (fun x z y => ZcZGood ι limb d pub Chat Gc Psi P ti slot0 x k0 z y)
  · intro x y z hx hy _ hg
    have hxl := tuples_length S _ x hx
    have hyl := tuples_length S _ y hy
    unfold RunGoodZk at hg
    generalize hv : verifyZk ι limb (zInteractive P) d pub K (fun _ => pub) ⟨[], x ++ y ++ z, 0⟩ = v at hg
    rcases v with _ | cls
    · cases hg
    have hcl := of_decide_eq_true hg
    have hblob : ∀ s l, (zInteractive P).blob s l = .ok s := fun _ _ => rfl
    unfold verifyZk at hv
    simp only [phase2Z, hp2, hblob, bind, Except.bind] at hv
    obtain ⟨⟨alpha, s1⟩, h1, hv⟩ := bind_ok hv
    obtain ⟨⟨beta, s2⟩, h2, hv⟩ := bind_ok hv
    have hv' : (do
        let (zc, s) ← mapZ (fun (p : Nat × Nat) s => zcZ ι (zInteractive P) d pub p.1 p.2 s) (offsets d (zcTables d) 0) s2
        let (ic, s) ← mapZ (fun (p : (Nat × Nat) × (Nat × Nat)) s =>
          invZ ι limb (zInteractive P) d pub K alpha (powers beta (maxArity d)) p.1.1 p.1.2 p.2.2 s)
          ((offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)) s
        if ((gkrTables d).isEmpty && (evalTables d).isEmpty) then pure (zc.app ic)
        else do
          let (cc, _) ← channelZ ι limb (zInteractive P) d pub K alpha (powers beta (maxArity d)) (zcRounds d + invRounds d) s
          pure ((zc.app ic).app cc)) = .ok cls := by
      cases hgkr : (gkrTables d).isEmpty <;>
        simpa only [hgkr, Bool.false_eq_true, Bool.false_and, Bool.true_and, ite_true, ite_false,
          pure, Except.pure, bind, Except.bind] using hv
    obtain ⟨⟨zc, s3⟩, h3, hv'⟩ := bind_ok hv'
    obtain ⟨⟨ic, s4⟩, h4, hv'⟩ := bind_ok hv'
    have hzc_ok : ZkClaimsOk ι limb d pub Chat Gc Psi zc := by
      cases hch : ((gkrTables d).isEmpty && (evalTables d).isEmpty)
      · simp only [hch, Bool.false_eq_true, ite_false] at hv'
        obtain ⟨⟨cc, _⟩, _, hv'⟩ := bind_ok hv'; cases hv'
        exact zkClaimsOk_app_left ι limb d pub Chat Gc Psi
          (zkClaimsOk_app_left ι limb d pub Chat Gc Psi hcl)
      · simp only [hch, ite_true] at hv'; cases hv'
        exact zkClaimsOk_app_left ι limb d pub Chat Gc Psi hcl
    rw [hz] at h3
    obtain ⟨t1, t2, ox, hadv, hti_run, hsub⟩ := mapZ_mid ι limb d pub Chat Gc Psi
      (fun (p : Nat × Nat) s => zcZ ι (zInteractive P) d pub p.1 p.2 s)
      (fun p => zcCZ d p.1) (fun p => zcMZ d p.1)
      (fun p _ _ _ h => zcZ_adv ι d pub P p.1 p.2 h) (ti, slot0) l1 l2 s2 s3 zc h3
    have ha := adv_trans (adv_trans (zDraw_adv P h1).1 (zDraw_adv P h2).1) hadv
    obtain ⟨_, rfl⟩ := ha
    simp only [List.nil_append, Nat.zero_add] at hti_run
    have htake : (x ++ y ++ z).take (1 + 1 + (l1.map (fun p => zcCZ d p.1)).sum) = x := by
      rw [show 1 + 1 + (l1.map (fun p => zcCZ d p.1)).sum = x.length by omega,
        List.append_assoc, List.take_left]
    have hdrop : (x ++ y ++ z).drop (1 + 1 + (l1.map (fun p => zcCZ d p.1)).sum) = y ++ z := by
      rw [show 1 + 1 + (l1.map (fun p => zcCZ d p.1)).sum = x.length by omega,
        List.append_assoc, List.drop_left]
    rw [htake, hdrop] at hti_run
    unfold ZcZGood
    rw [hti_run]
    exact decide_eq_true (hsub hzc_ok)
  · intro x z
    exact zk_zerocheck_sound ι limb d pub Chat Gc Psi P ti hι S hS slot0 x k0 z hdeg hbad

/-- Placement of table `ti`'s inverse check inside `verifyZk`. -/
theorem verifyZk_inv_sound (hι : NodeEmb ι) (hp2 : d.secondPhase = none)
    (S : List F) (hS : S.Nodup) (l1 l2 : List ((Nat × Nat) × (Nat × Nat)))
    (ti slot0 group0 : Nat)
    (hzip : (offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)
      = l1 ++ ((ti, slot0), (ti, group0)) :: l2)
    (haff : ∀ bk ∈ termsOf d ti, TermAffine (termAt d bk))
    (hdeg : dzkOf (3 + maxGroup d K ti) + 1 ≤ p61) :
    ((tuples S (numChallengesZk d)).filter (fun u =>
        RunGoodZk ι limb d pub Chat Gc Psi P K u &&
        decide (∃ j, ∃ hj : j < (groupsAt d K ti).length, ∃ x, x < 2 ^ (zkTable d ti).logRows ∧
          mul (groupDen ι d (u.getD 0 zero) (powers (u.getD 1 zero) (maxArity d))
              (fun nm => zkHat ι d pub Chat ti nm x) ((groupsAt d K ti)[j]))
            (psiTab ι limb Psi (group0 + j) x) ≠ one))).length * S.length
      ≤ ((groupsAt d K ti).length - 1 + mOf d ti
          + (1 + mOf d ti * dzkOf (3 + maxGroup d K ti)))
        * S.length ^ numChallengesZk d := by
  let off := 2 + ((zcTables d).map (zcCZ d)).sum + (l1.map (fun p => zcCZ d p.1.1)).sum
  let k0 := ((zcTables d).map (zcMZ d)).sum + (l1.map (fun p => invMZ d p.1.1)).sum
  have hsum_inv : (((offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)).map
      (fun p => zcCZ d p.1.1)).sum = ((gkrTables d).map (zcCZ d)).sum := by
    have h1 : ∀ {α β : Type} (xs : List α) (ys : List β), xs.length = ys.length →
        (xs.zip ys).map Prod.fst = xs := by
      intro α β xs; induction xs with
      | nil => intro ys h; cases ys <;> simp at h ⊢
      | cons x xs ih =>
        intro ys h; cases ys with | nil => simp at h | cons y ys => simp [ih ys (by simpa using h)]
    have hlen : (offsets d (gkrTables d) (zcRounds d)).length = (groupOffsets d K (gkrTables d) 0).length := by
      rw [offsets_length, groupOffsets_length]
    rw [show (fun p : (Nat × Nat) × (Nat × Nat) => zcCZ d p.1.1) = ((zcCZ d) ∘ Prod.fst) ∘ Prod.fst from rfl,
      ← List.map_map, h1 _ _ hlen, ← List.map_map, offsets_fst]
  have hle : off + zcCZ d ti ≤ numChallengesZk d := by
    unfold numChallengesZk off
    rw [← hsum_inv, hzip]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  have ho2 : 2 ≤ off := by unfold off; omega
  have hN : numChallengesZk d = off + zcCZ d ti + (numChallengesZk d - (off + zcCZ d ti)) := by omega
  rw [hN]
  apply count_middle S off (zcCZ d ti) _ _ _
    (fun x z y =>
      decide (∃ j, ∃ hj : j < (groupsAt d K ti).length, ∃ row, row < 2 ^ (zkTable d ti).logRows ∧
        mul (groupDen ι d (x.getD 0 zero) (powers (x.getD 1 zero) (maxArity d))
            (fun nm => zkHat ι d pub Chat ti nm row) ((groupsAt d K ti)[j]))
          (psiTab ι limb Psi (group0 + j) row) ≠ one) &&
      InvZGood ι limb d pub Chat Gc Psi P K ti group0 (x.getD 0 zero)
        (powers (x.getD 1 zero) (maxArity d)) slot0 x k0 z y)
  · intro x y z hx hy _ hg
    have hxl := tuples_length S _ x hx
    have hyl := tuples_length S _ y hy
    simp only [Bool.and_eq_true] at hg ⊢
    obtain ⟨hrun, hbad⟩ := hg
    have h0 : (x ++ y ++ z).getD 0 zero = x.getD 0 zero := by
      rw [List.append_assoc, getD_append_left' x _ 0 zero (by omega)]
    have h1 : (x ++ y ++ z).getD 1 zero = x.getD 1 zero := by
      rw [List.append_assoc, getD_append_left' x _ 1 zero (by omega)]
    rw [h0, h1] at hbad
    refine ⟨hbad, ?_⟩
    unfold RunGoodZk at hrun
    generalize hv : verifyZk ι limb (zInteractive P) d pub K (fun _ => pub) ⟨[], x ++ y ++ z, 0⟩ = v at hrun
    rcases v with _ | cls
    · cases hrun
    have hcl := of_decide_eq_true hrun
    have hblob : ∀ s l, (zInteractive P).blob s l = .ok s := fun _ _ => rfl
    unfold verifyZk at hv
    simp only [phase2Z, hp2, hblob, bind, Except.bind] at hv
    obtain ⟨⟨alpha, s1⟩, ha1, hv⟩ := bind_ok hv
    obtain ⟨⟨beta, s2⟩, ha2, hv⟩ := bind_ok hv
    have hv' : (do
        let (zc, s) ← mapZ (fun (p : Nat × Nat) s => zcZ ι (zInteractive P) d pub p.1 p.2 s) (offsets d (zcTables d) 0) s2
        let (ic, s) ← mapZ (fun (p : (Nat × Nat) × (Nat × Nat)) s =>
          invZ ι limb (zInteractive P) d pub K alpha (powers beta (maxArity d)) p.1.1 p.1.2 p.2.2 s)
          ((offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)) s
        if ((gkrTables d).isEmpty && (evalTables d).isEmpty) then pure (zc.app ic)
        else do
          let (cc, _) ← channelZ ι limb (zInteractive P) d pub K alpha (powers beta (maxArity d)) (zcRounds d + invRounds d) s
          pure ((zc.app ic).app cc)) = .ok cls := by
      cases hgkr : (gkrTables d).isEmpty <;>
        simpa only [hgkr, Bool.false_eq_true, Bool.false_and, Bool.true_and, ite_true, ite_false,
          pure, Except.pure, bind, Except.bind] using hv
    obtain ⟨⟨zc, s3⟩, h3, hv'⟩ := bind_ok hv'
    obtain ⟨⟨ic, s4⟩, h4, hv'⟩ := bind_ok hv'
    have hic_ok : ZkClaimsOk ι limb d pub Chat Gc Psi ic := by
      cases hch : ((gkrTables d).isEmpty && (evalTables d).isEmpty)
      · simp only [hch, Bool.false_eq_true, ite_false] at hv'
        obtain ⟨⟨cc, _⟩, _, hv'⟩ := bind_ok hv'; cases hv'
        exact zkClaimsOk_app_right ι limb d pub Chat Gc Psi
          (zkClaimsOk_app_left ι limb d pub Chat Gc Psi hcl)
      · simp only [hch, ite_true] at hv'; cases hv'
        exact zkClaimsOk_app_right ι limb d pub Chat Gc Psi hcl
    have hzc_adv := mapZ_adv (fun (p : Nat × Nat) s => zcZ ι (zInteractive P) d pub p.1 p.2 s)
      (fun p => zcCZ d p.1) (fun p => zcMZ d p.1)
      (fun p _ _ _ h => zcZ_adv ι d pub P p.1 p.2 h) _ _ _ _ h3
    rw [hzip] at h4
    obtain ⟨t1, t2, ox, hadv, hinv_run, hsub⟩ := mapZ_mid ι limb d pub Chat Gc Psi
      (fun (p : (Nat × Nat) × (Nat × Nat)) s =>
        invZ ι limb (zInteractive P) d pub K alpha (powers beta (maxArity d)) p.1.1 p.1.2 p.2.2 s)
      (fun p => zcCZ d p.1.1) (fun p => invMZ d p.1.1)
      (fun p _ _ _ h => invZ_adv ι limb d pub P K _ _ p.1.1 p.1.2 p.2.2 h)
      ((ti, slot0), (ti, group0)) l1 l2 s3 s4 ic h4
    obtain ⟨hd1, hhead1⟩ := zDraw_adv P ha1
    obtain ⟨hd2, hhead2⟩ := zDraw_adv P ha2
    have hall := adv_trans (adv_trans (adv_trans hd1 hd2) hzc_adv) hadv
    obtain ⟨_, rfl⟩ := hd1
    obtain ⟨_, rfl⟩ := hd2
    have hxa : x.getD 0 zero = alpha := by
      rw [← h0]; cases hxy : x ++ y ++ z with
      | nil => rw [hxy] at hhead1; simp at hhead1
      | cons a rest => rw [hxy] at hhead1; simp at hhead1; simp [hhead1]
    have hxb : x.getD 1 zero = beta := by
      rw [← h1]; cases hxy : x ++ y ++ z with
      | nil => rw [hxy] at hhead1; simp at hhead1
      | cons a rest =>
        rw [hxy] at hhead1 hhead2
        cases rest with
        | nil => simp at hhead2
        | cons b rest => simp at hhead2; simp [hhead2]
    rw [hxa, hxb]
    obtain ⟨_, rfl⟩ := hall
    simp only [List.nil_append, Nat.zero_add] at hinv_run
    have hzc_c : ((offsets d (zcTables d) 0).map (fun p => zcCZ d p.1)).sum
        = ((zcTables d).map (zcCZ d)).sum := by
      show ((offsets d (zcTables d) 0).map ((zcCZ d) ∘ Prod.fst)).sum = _
      rw [← List.map_map, offsets_fst]
    have hzc_m : ((offsets d (zcTables d) 0).map (fun p => zcMZ d p.1)).sum
        = ((zcTables d).map (zcMZ d)).sum := by
      show ((offsets d (zcTables d) 0).map ((zcMZ d) ∘ Prod.fst)).sum = _
      rw [← List.map_map, offsets_fst]
    have hoff_eq : 1 + 1 + ((offsets d (zcTables d) 0).map (fun p => zcCZ d p.1)).sum
        + (l1.map (fun p => zcCZ d p.1.1)).sum = x.length := by rw [hzc_c]; unfold off at hxl; omega
    have hk_eq : ((offsets d (zcTables d) 0).map (fun p => zcMZ d p.1)).sum
        + (l1.map (fun p => invMZ d p.1.1)).sum = k0 := by rw [hzc_m]
    rw [hoff_eq, hk_eq, List.append_assoc, List.take_left, List.drop_left] at hinv_run
    unfold InvZGood
    rw [hinv_run]
    exact decide_eq_true (hsub hic_ok)
  · intro x z
    by_cases hb : (∃ j, ∃ hj : j < (groupsAt d K ti).length, ∃ row, row < 2 ^ (zkTable d ti).logRows ∧
        mul (groupDen ι d (x.getD 0 zero) (powers (x.getD 1 zero) (maxArity d))
            (fun nm => zkHat ι d pub Chat ti nm row) ((groupsAt d K ti)[j]))
          (psiTab ι limb Psi (group0 + j) row) ≠ one)
    · refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun y _ h => by
        simp only [Bool.and_eq_true] at h; exact h.2)))
        (zk_inv_sound ι limb d pub Chat Gc Psi P K ti group0 hι S hS (x.getD 0 zero)
          (powers (x.getD 1 zero) (maxArity d)) slot0 x k0 z haff hdeg hb)
    · rw [List.filter_eq_nil_iff.mpr (fun y _ h => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hb h.1)]
      simp

/-- Placement of the channel check (bus clause) inside `verifyZk`, with arbitrary `evalChecks`. -/
theorem verifyZk_channel_sound (hι : FpHom ι) (ha : Admissible d) (heva : EvalAdmissible d)
    (hp2 : d.secondPhase = none) (hne : (gkrTables d).isEmpty = false)
    (S : List F) (hS : S.Nodup) (hdeg : dzkOf (chanDeg d K) + 1 ≤ p61)
    (bi : Nat) (hbi : bi < (buses d).length) :
    ((tuples S (numChallengesZk d)).filter (fun u =>
        RunGoodZk ι limb d pub Chat Gc Psi P K u &&
        decide (SliceInvOk ι limb d pub Chat Psi K (u.getD 0 zero) (powers (u.getD 1 zero) (maxArity d))) &&
        decide (¬ BalEvent (busRows ι d pub Chat [] bi) (u.getD 0 zero) (u.getD 1 zero)))).length * S.length
      ≤ ((buses d).length - 1 + (if (evalTables d).isEmpty then 0 else d.evalChecks.length)
          + (1 + (nMax d + 2) * dzkOf (chanDeg d K)))
        * S.length ^ numChallengesZk d := by
  let off := 2 + ((zcTables d).map (zcCZ d)).sum + ((gkrTables d).map (zcCZ d)).sum
  let k0 := ((zcTables d).map (zcMZ d)).sum + ((gkrTables d).map (invMZ d)).sum
  have hN : numChallengesZk d = off + (1 + (if (evalTables d).isEmpty then 0 else 2) + (1 + (nMax d + 2))) + 0 := by
    unfold numChallengesZk chanCZ off; rw [hne]; simp
  have ho2 : 2 ≤ off := by unfold off; omega
  rw [hN]
  apply count_middle S off (1 + (if (evalTables d).isEmpty then 0 else 2) + (1 + (nMax d + 2))) 0 _ _
    (fun x z y =>
      decide (SliceInvOk ι limb d pub Chat Psi K (x.getD 0 zero) (powers (x.getD 1 zero) (maxArity d))) &&
      decide (¬ BalEvent (busRows ι d pub Chat [] bi) (x.getD 0 zero) (x.getD 1 zero)) &&
      ChanZGood ι limb d pub Chat Gc Psi P K (x.getD 0 zero)
        (powers (x.getD 1 zero) (maxArity d)) (zcRounds d + invRounds d) x k0 z y)
  · intro x y z hx hy _ hg
    have hxl := tuples_length S _ x hx
    simp only [Bool.and_eq_true] at hg ⊢
    obtain ⟨⟨hrun, hinv⟩, hnb⟩ := hg
    have h0 : (x ++ y ++ z).getD 0 zero = x.getD 0 zero := by
      rw [List.append_assoc, getD_append_left' x _ 0 zero (by omega)]
    have h1 : (x ++ y ++ z).getD 1 zero = x.getD 1 zero := by
      rw [List.append_assoc, getD_append_left' x _ 1 zero (by omega)]
    rw [h0, h1] at hinv hnb
    refine ⟨⟨hinv, hnb⟩, ?_⟩
    unfold RunGoodZk at hrun
    generalize hv : verifyZk ι limb (zInteractive P) d pub K (fun _ => pub) ⟨[], x ++ y ++ z, 0⟩ = v at hrun
    rcases v with _ | cls
    · cases hrun
    have hcl := of_decide_eq_true hrun
    have hblob : ∀ s l, (zInteractive P).blob s l = .ok s := fun _ _ => rfl
    unfold verifyZk at hv
    simp only [phase2Z, hp2, hne, Bool.false_and, Bool.false_eq_true, ite_false, hblob,
      bind, Except.bind] at hv
    obtain ⟨⟨alpha, s1⟩, ha1, hv⟩ := bind_ok hv
    obtain ⟨⟨beta, s2⟩, ha2, hv⟩ := bind_ok hv
    obtain ⟨⟨zc, s3⟩, h3, hv⟩ := bind_ok hv
    obtain ⟨⟨ic, s4⟩, h4, hv⟩ := bind_ok hv
    obtain ⟨⟨cc, s5⟩, h5, hv⟩ := bind_ok hv
    cases hv
    have hcc_ok := zkClaimsOk_app_right ι limb d pub Chat Gc Psi hcl
    have hzc_adv := mapZ_adv (fun (p : Nat × Nat) s => zcZ ι (zInteractive P) d pub p.1 p.2 s)
      (fun p => zcCZ d p.1) (fun p => zcMZ d p.1)
      (fun p _ _ _ h => zcZ_adv ι d pub P p.1 p.2 h) _ _ _ _ h3
    have hic_adv := mapZ_adv (fun (p : (Nat × Nat) × (Nat × Nat)) s =>
        invZ ι limb (zInteractive P) d pub K alpha (powers beta (maxArity d)) p.1.1 p.1.2 p.2.2 s)
      (fun p => zcCZ d p.1.1) (fun p => invMZ d p.1.1)
      (fun p _ _ _ h => invZ_adv ι limb d pub P K _ _ p.1.1 p.1.2 p.2.2 h) _ _ _ _ h4
    obtain ⟨hd1, hhead1⟩ := zDraw_adv P ha1
    obtain ⟨hd2, hhead2⟩ := zDraw_adv P ha2
    have hall := adv_trans (adv_trans (adv_trans hd1 hd2) hzc_adv) hic_adv
    obtain ⟨_, rfl⟩ := hd1
    obtain ⟨_, rfl⟩ := hd2
    have hxa : x.getD 0 zero = alpha := by
      rw [← h0]; cases hxy : x ++ y ++ z with
      | nil => rw [hxy] at hhead1; simp at hhead1
      | cons a rest => rw [hxy] at hhead1; simp at hhead1; simp [hhead1]
    have hxb : x.getD 1 zero = beta := by
      rw [← h1]; cases hxy : x ++ y ++ z with
      | nil => rw [hxy] at hhead1; simp at hhead1
      | cons a rest =>
        rw [hxy] at hhead1 hhead2
        cases rest with
        | nil => simp at hhead2
        | cons b rest => simp at hhead2; simp [hhead2]
    rw [hxa, hxb]
    obtain ⟨_, rfl⟩ := hall
    simp only [List.nil_append, Nat.zero_add] at h5
    have hzip_fst : ∀ {α β : Type} (xs : List α) (ys : List β), xs.length = ys.length →
        (xs.zip ys).map Prod.fst = xs := by
      intro α β xs; induction xs with
      | nil => intro ys h; cases ys <;> simp at h ⊢
      | cons x xs ih => intro ys h; cases ys with | nil => simp at h | cons y ys => simp [ih ys (by simpa using h)]
    have hlen_z : (offsets d (gkrTables d) (zcRounds d)).length = (groupOffsets d K (gkrTables d) 0).length := by
      rw [offsets_length, groupOffsets_length]
    have hzc_c : ((offsets d (zcTables d) 0).map (fun p => zcCZ d p.1)).sum = ((zcTables d).map (zcCZ d)).sum := by
      show ((offsets d (zcTables d) 0).map ((zcCZ d) ∘ Prod.fst)).sum = _
      rw [← List.map_map, offsets_fst]
    have hzc_m : ((offsets d (zcTables d) 0).map (fun p => zcMZ d p.1)).sum = ((zcTables d).map (zcMZ d)).sum := by
      show ((offsets d (zcTables d) 0).map ((zcMZ d) ∘ Prod.fst)).sum = _
      rw [← List.map_map, offsets_fst]
    have hic_c : (((offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)).map
        (fun p => zcCZ d p.1.1)).sum = ((gkrTables d).map (zcCZ d)).sum := by
      rw [show (fun p : (Nat × Nat) × (Nat × Nat) => zcCZ d p.1.1) = ((zcCZ d) ∘ Prod.fst) ∘ Prod.fst from rfl,
        ← List.map_map, hzip_fst _ _ hlen_z, ← List.map_map, offsets_fst]
    have hic_m : (((offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)).map
        (fun p => invMZ d p.1.1)).sum = ((gkrTables d).map (invMZ d)).sum := by
      rw [show (fun p : (Nat × Nat) × (Nat × Nat) => invMZ d p.1.1) = ((invMZ d) ∘ Prod.fst) ∘ Prod.fst from rfl,
        ← List.map_map, hzip_fst _ _ hlen_z, ← List.map_map, offsets_fst]
    have hoff_eq : 1 + 1 + ((offsets d (zcTables d) 0).map (fun p => zcCZ d p.1)).sum
        + (((offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)).map
            (fun p => zcCZ d p.1.1)).sum = x.length := by rw [hzc_c, hic_c]; unfold off at hxl; omega
    have hk_eq : ((offsets d (zcTables d) 0).map (fun p => zcMZ d p.1)).sum
        + (((offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)).map
            (fun p => invMZ d p.1.1)).sum = k0 := by rw [hzc_m, hic_m]
    rw [hoff_eq, hk_eq, List.append_assoc, List.take_left, List.drop_left] at h5
    unfold ChanZGood
    rw [h5]
    exact decide_eq_true hcc_ok
  · intro x z
    by_cases hcond : SliceInvOk ι limb d pub Chat Psi K (x.getD 0 zero) (powers (x.getD 1 zero) (maxArity d)) ∧
        ¬ BalEvent (busRows ι d pub Chat [] bi) (x.getD 0 zero) (x.getD 1 zero)
    · refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun y _ h => by
        simp only [Bool.and_eq_true] at h; exact h.2)))
        (zk_channel_sound ι limb d pub Chat Gc Psi P K hι ha heva hne S hS (x.getD 0 zero)
          (x.getD 1 zero) (zcRounds d + invRounds d) x k0 z hdeg hcond.1 bi hbi hcond.2)
    · rw [List.filter_eq_nil_iff.mpr (fun y _ h => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hcond h.1)]
      simp

/-- Placement of a failing eval check (`ci < d.evalChecks.length`) inside `verifyZk`. Works
whether `gkrTables d` is empty or nonempty, without requiring `SliceInvOk`. -/
theorem verifyZk_eval_sound (hι : FpHom ι) (ha : Admissible d) (heva : EvalAdmissible d)
    (hp2 : d.secondPhase = none) (S : List F) (hS : S.Nodup)
    (hdeg : dzkOf (chanDeg d K) + 1 ≤ p61)
    (ci : Nat) (hci : ci < d.evalChecks.length)
    (hnot : ¬ evalCheckSat d pub Chat d.evalChecks[ci]) :
    ((tuples S (numChallengesZk d)).filter (RunGoodZk ι limb d pub Chat Gc Psi P K)).length * S.length
      ≤ (evalCheckDegree d d.evalChecks[ci] + d.evalChecks.length
          + (1 + (nMax d + 2) * dzkOf (chanDeg d K)))
        * S.length ^ numChallengesZk d := by
  have hevt : (evalTables d).isEmpty = false := heva.evalTables_nonempty (List.getElem_mem hci)
  let baseOff := 2 + ((zcTables d).map (zcCZ d)).sum + ((gkrTables d).map (zcCZ d)).sum
  let off := baseOff + (if (gkrTables d).isEmpty then 0 else 1)
  let k0 := ((zcTables d).map (zcMZ d)).sum + ((gkrTables d).map (invMZ d)).sum
  have hN : numChallengesZk d = off + (2 + (1 + (nMax d + 2))) + 0 := by
    unfold numChallengesZk chanCZ off baseOff
    rw [hevt, Bool.and_false]
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
    omega
  have ho2 : 2 ≤ off := by unfold off baseOff; omega
  let lpOf : List F → List F := fun x =>
    if (gkrTables d).isEmpty then [] else powers (x.getD baseOff zero) (buses d).length
  rw [hN]
  apply count_middle S off (2 + (1 + (nMax d + 2))) 0 _ _
    (fun x z y =>
      ChanEvalZGood ι limb d pub Chat Gc Psi P K (lpOf x) (x.getD 0 zero)
        (powers (x.getD 1 zero) (maxArity d)) (zcRounds d + invRounds d) x k0 z y)
  · intro x y z hx hy _ hg
    have hxl := tuples_length S _ x hx
    have hyl := tuples_length S _ y hy
    unfold RunGoodZk at hg
    generalize hv : verifyZk ι limb (zInteractive P) d pub K (fun _ => pub) ⟨[], x ++ y ++ z, 0⟩ = v at hg
    rcases v with _ | cls
    · cases hg
    have hcl := of_decide_eq_true hg
    have hblob : ∀ s l, (zInteractive P).blob s l = .ok s := fun _ _ => rfl
    unfold verifyZk at hv
    simp only [phase2Z, hp2, hevt, Bool.and_false, Bool.false_eq_true, ite_false, hblob,
      bind, Except.bind] at hv
    obtain ⟨⟨alpha, s1⟩, ha1, hv⟩ := bind_ok hv
    obtain ⟨⟨beta, s2⟩, ha2, hv⟩ := bind_ok hv
    have hv' : (do
        let (zc, s) ← mapZ (fun (p : Nat × Nat) s => zcZ ι (zInteractive P) d pub p.1 p.2 s) (offsets d (zcTables d) 0) s2
        let (ic, s) ← mapZ (fun (p : (Nat × Nat) × (Nat × Nat)) s =>
          invZ ι limb (zInteractive P) d pub K alpha (powers beta (maxArity d)) p.1.1 p.1.2 p.2.2 s)
          ((offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)) s
        let (cc, _) ← channelZ ι limb (zInteractive P) d pub K alpha (powers beta (maxArity d)) (zcRounds d + invRounds d) s
        pure ((zc.app ic).app cc)) = .ok cls := by
      cases hgkr : (gkrTables d).isEmpty <;>
        simpa only [hgkr, Bool.false_eq_true, ite_true, ite_false, pure, Except.pure, bind, Except.bind] using hv
    obtain ⟨⟨zc, s3⟩, h3, hv'⟩ := bind_ok hv'
    obtain ⟨⟨ic, s4⟩, h4, hv'⟩ := bind_ok hv'
    obtain ⟨⟨cc, s5⟩, h5, hv'⟩ := bind_ok hv'
    cases hv'
    have hcc_ok := zkClaimsOk_app_right ι limb d pub Chat Gc Psi hcl
    have hzc_adv := mapZ_adv (fun (p : Nat × Nat) s => zcZ ι (zInteractive P) d pub p.1 p.2 s)
      (fun p => zcCZ d p.1) (fun p => zcMZ d p.1)
      (fun p _ _ _ h => zcZ_adv ι d pub P p.1 p.2 h) _ _ _ _ h3
    have hic_adv := mapZ_adv (fun (p : (Nat × Nat) × (Nat × Nat)) s =>
        invZ ι limb (zInteractive P) d pub K alpha (powers beta (maxArity d)) p.1.1 p.1.2 p.2.2 s)
      (fun p => zcCZ d p.1.1) (fun p => invMZ d p.1.1)
      (fun p _ _ _ h => invZ_adv ι limb d pub P K _ _ p.1.1 p.1.2 p.2.2 h) _ _ _ _ h4
    obtain ⟨hd1, hhead1⟩ := zDraw_adv P ha1
    obtain ⟨hd2, hhead2⟩ := zDraw_adv P ha2
    have hall := adv_trans (adv_trans (adv_trans hd1 hd2) hzc_adv) hic_adv
    obtain ⟨_, rfl⟩ := hd1
    obtain ⟨_, rfl⟩ := hd2
    have h0 : (x ++ y ++ z).getD 0 zero = x.getD 0 zero := by
      rw [List.append_assoc, getD_append_left' x _ 0 zero (by omega)]
    have h1 : (x ++ y ++ z).getD 1 zero = x.getD 1 zero := by
      rw [List.append_assoc, getD_append_left' x _ 1 zero (by omega)]
    have hxa : x.getD 0 zero = alpha := by
      rw [← h0]; cases hxy : x ++ y ++ z with
      | nil => rw [hxy] at hhead1; simp at hhead1
      | cons a rest => rw [hxy] at hhead1; simp at hhead1; simp [hhead1]
    have hxb : x.getD 1 zero = beta := by
      rw [← h1]; cases hxy : x ++ y ++ z with
      | nil => rw [hxy] at hhead1; simp at hhead1
      | cons a rest =>
        rw [hxy] at hhead1 hhead2
        cases rest with
        | nil => simp at hhead2
        | cons b rest => simp at hhead2; simp [hhead2]
    rw [hxa, hxb]
    obtain ⟨_, rfl⟩ := hall
    simp only [List.nil_append, Nat.zero_add] at h5
    have hzip_fst : ∀ {α β : Type} (xs : List α) (ys : List β), xs.length = ys.length →
        (xs.zip ys).map Prod.fst = xs := by
      intro α β xs; induction xs with
      | nil => intro ys h; cases ys <;> simp at h ⊢
      | cons x xs ih => intro ys h; cases ys with | nil => simp at h | cons y ys => simp [ih ys (by simpa using h)]
    have hlen_z : (offsets d (gkrTables d) (zcRounds d)).length = (groupOffsets d K (gkrTables d) 0).length := by
      rw [offsets_length, groupOffsets_length]
    have hzc_c : ((offsets d (zcTables d) 0).map (fun p => zcCZ d p.1)).sum = ((zcTables d).map (zcCZ d)).sum := by
      show ((offsets d (zcTables d) 0).map ((zcCZ d) ∘ Prod.fst)).sum = _
      rw [← List.map_map, offsets_fst]
    have hzc_m : ((offsets d (zcTables d) 0).map (fun p => zcMZ d p.1)).sum = ((zcTables d).map (zcMZ d)).sum := by
      show ((offsets d (zcTables d) 0).map ((zcMZ d) ∘ Prod.fst)).sum = _
      rw [← List.map_map, offsets_fst]
    have hic_c : (((offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)).map
        (fun p => zcCZ d p.1.1)).sum = ((gkrTables d).map (zcCZ d)).sum := by
      rw [show (fun p : (Nat × Nat) × (Nat × Nat) => zcCZ d p.1.1) = ((zcCZ d) ∘ Prod.fst) ∘ Prod.fst from rfl,
        ← List.map_map, hzip_fst _ _ hlen_z, ← List.map_map, offsets_fst]
    have hic_m : (((offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)).map
        (fun p => invMZ d p.1.1)).sum = ((gkrTables d).map (invMZ d)).sum := by
      rw [show (fun p : (Nat × Nat) × (Nat × Nat) => invMZ d p.1.1) = ((invMZ d) ∘ Prod.fst) ∘ Prod.fst from rfl,
        ← List.map_map, hzip_fst _ _ hlen_z, ← List.map_map, offsets_fst]
    have hbase_eq : 1 + 1 + ((offsets d (zcTables d) 0).map (fun p => zcCZ d p.1)).sum
        + (((offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)).map
            (fun p => zcCZ d p.1.1)).sum = baseOff := by rw [hzc_c, hic_c]
    have hk_eq : ((offsets d (zcTables d) 0).map (fun p => zcMZ d p.1)).sum
        + (((offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)).map
            (fun p => invMZ d p.1.1)).sum = k0 := by rw [hzc_m, hic_m]
    rw [hbase_eq, hk_eq] at h5
    obtain ⟨rho, rest1, rfl, hrest1⟩ := tuples_cons_of_mem S (1 + (1 + (nMax d + 2))) y
      (by rwa [show 2 + (1 + (nMax d + 2)) = (1 + (1 + (nMax d + 2))) + 1 by omega] at hy)
    obtain ⟨eps, rest2, rfl, hrest2⟩ := tuples_cons_of_mem S (1 + (nMax d + 2)) rest1
      (by rwa [show 1 + (1 + (nMax d + 2)) = (1 + (nMax d + 2)) + 1 by omega] at hrest1)
    unfold channelZ at h5
    cases hgkr : (gkrTables d).isEmpty
    · -- `gkrTables` nonempty: `x` has length `baseOff + 1`, its last element is `lam`.
      have hxl_eq : x.length = baseOff + 1 := by unfold off at hxl; rw [hgkr] at hxl; simpa using hxl
      have hxsplit : x = x.take baseOff ++ [x.getD baseOff zero] := by
        have hlt : baseOff < x.length := by omega
        have h1' : x = x.take baseOff ++ x.drop baseOff := (List.take_append_drop baseOff x).symm
        have h2' : x.drop baseOff = [x[baseOff]] := by
          apply List.ext_getElem (by simp; omega)
          intro i hi1 hi2
          simp only [List.length_cons, List.length_nil] at hi2
          obtain rfl : i = 0 := by omega
          simp [List.getElem_drop]
        have hget : x.getD baseOff zero = x[baseOff] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
        rw [hget, ← h2']
        exact h1'
      have htake_b : (x ++ (rho :: eps :: rest2) ++ z).take baseOff = x.take baseOff := by
        rw [List.append_assoc, List.take_append_of_le_length (by omega)]
      have hdrop_b : (x ++ (rho :: eps :: rest2) ++ z).drop baseOff =
          x.getD baseOff zero :: rho :: eps :: (rest2 ++ z) := by
        conv => lhs; rw [hxsplit]
        rw [List.append_assoc, List.append_assoc, List.drop_append_of_le_length (by simp; omega)]
        simp [hxl_eq]
      rw [htake_b, hdrop_b] at h5
      simp only [hgkr, hevt, Bool.false_eq_true, ite_false, zInteractive_draw, bind, Except.bind] at h5
      have hx_app : x.take baseOff ++ [x.getD baseOff zero] = x := hxsplit.symm
      rw [hx_app] at h5
      unfold ChanEvalZGood ChanBodyGood
      simp only [lpOf, hgkr, Bool.false_eq_true, ite_false, bind, Except.bind]
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h5 ⊢
      rw [h5]
      exact decide_eq_true hcc_ok
    · -- `gkrTables` empty: `x` has length `baseOff`, `lpOf x = []`.
      have hxl_eq : x.length = baseOff := by unfold off at hxl; rw [hgkr] at hxl; simpa using hxl
      rw [← hxl_eq, List.append_assoc, List.take_left, List.drop_left] at h5
      simp only [hgkr, hevt, Bool.false_eq_true, ite_true, ite_false, List.cons_append,
        zInteractive_draw, List.append_assoc, List.nil_append, bind, Except.bind] at h5
      unfold ChanEvalZGood ChanBodyGood
      simp only [lpOf, hgkr, ite_true, bind, Except.bind]
      rw [h5]
      exact decide_eq_true hcc_ok
  · intro x z
    exact zk_channel_eval_sound ι limb d pub Chat Gc Psi P K hι ha heva S hS (lpOf x)
      (x.getD 0 zero) (powers (x.getD 1 zero) (maxArity d)) (zcRounds d + invRounds d)
      x k0 z hdeg ci hci hnot

/-- Per-table masked zerocheck error numerator. -/
def zkGateErr (ti : Nat) : Nat :=
  (gatesOf d ti).length - 1 + mOf d ti + (1 + mOf d ti * dzkOf (zkRaw d ti))

/-- Per-table masked inverse-check error numerator. -/
def zkInvErr (ti : Nat) : Nat :=
  (groupsAt d K ti).length - 1 + mOf d ti + (1 + mOf d ti * dzkOf (3 + maxGroup d K ti))

/-- Channel-check error numerator (bus clause, accounting for eval-check `eps` polynomial if present). -/
def zkChanErr : Nat :=
  (buses d).length - 1
    + (if (evalTables d).isEmpty then 0 else d.evalChecks.length)
    + (1 + (nMax d + 2) * dzkOf (chanDeg d K))

/-- Per-eval-check error numerator (`rho` degree + `eps` count + masked channel sum-check). -/
def zkEvalErr (ci : Nat) : Nat :=
  evalCheckDegree d (d.evalChecks.getD ci ⟨"", []⟩) + d.evalChecks.length
    + (1 + (nMax d + 2) * dzkOf (chanDeg d K))

/-- Per-bus row count `Σ_terms 2^n`. -/
def zkBusN (bi : Nat) : Nat :=
  ((List.range ((buses d).getD bi []).length).map (fun k =>
    2 ^ (d.tables.getD (termAt d (bi, k)).table ⟨"", 0, []⟩).logRows)).sum

/-- Per-bus error numerator: all inverse checks + channel check + LogUp collision/pole count. -/
def zkBusErr (bi : Nat) : Nat :=
  ((gkrTables d).map (zkInvErr d K)).sum + zkChanErr d K
    + (zkBusN d bi * ((termAt d (bi, 0)).tuple.length - 1) + (zkBusN d bi - 1))

/-- **The error numerator of `piop_zk_sound`**: the largest of the worst masked zerocheck, the
worst bus clause, and the worst eval-check clause. -/
def zkErr : Nat :=
  max (max (((zcTables d).map (zkGateErr d)).foldr max 0)
        (((List.range (buses d).length).map (zkBusErr d K)).foldr max 0))
      (((List.range d.evalChecks.length).map (zkEvalErr d K)).foldr max 0)

theorem dzkOf_mono {a b : Nat} (h : a ≤ b) : dzkOf a ≤ dzkOf b := by
  obtain ⟨ka, hka⟩ := Nat.isPowerOfTwo_nextPowerOfTwo (a + 1)
  obtain ⟨kb, hkb⟩ := Nat.isPowerOfTwo_nextPowerOfTwo (b + 1)
  have hba : a + 1 ≤ 2 ^ kb := by
    have := Nat.le_nextPowerOfTwo (b + 1); rw [hkb] at this; omega
  have hle : (a + 1).nextPowerOfTwo ≤ 2 ^ kb :=
    Nat.nextPowerOfTwo_le hba ⟨kb, rfl⟩
  rw [hka] at hle
  unfold dzkOf ellOf
  rw [hka, hkb, Nat.log2_two_pow, Nat.log2_two_pow]
  omega

theorem maxGroup_le (ti : Nat) : maxGroup d K ti ≤ max K 1 := by
  unfold maxGroup
  have hfold : ∀ (l : List (List (Nat × Nat))), (∀ g ∈ l, g.length ≤ max K 1) →
      (l.map List.length).foldr max 1 ≤ max K 1 := by
    intro l
    induction l with
    | nil => intro _; simp only [List.map_nil, List.foldr_nil]; omega
    | cons g l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact Nat.max_le.mpr ⟨h g List.mem_cons_self, ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))⟩
  exact hfold (groupsAt d K ti) (fun g hg => (groupsOf_group_length K (termsOf d ti) g hg).2)

theorem chanDeg_le : chanDeg d K ≤ 3 + max K 1 := by
  unfold chanDeg
  have hfold : ∀ (l : List Nat), (∀ ti ∈ l, maxGroup d K ti ≤ max K 1) →
      (l.map (maxGroup d K)).foldr max 1 ≤ max K 1 := by
    intro l
    induction l with
    | nil => intro _; simp only [List.map_nil, List.foldr_nil]; omega
    | cons ti l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact Nat.max_le.mpr ⟨h ti List.mem_cons_self, ih (fun t ht => h t (List.mem_cons_of_mem _ ht))⟩
  have := hfold (gkrTables d) (fun ti _ => maxGroup_le d K ti)
  omega

/-- A bus clause of `piop_zk_sound` (with arbitrary validated `evalChecks`). -/
theorem zk_bus_le_zkErr (hι : FpHom ι) (ha : Admissible d) (heva : EvalAdmissible d)
    (hp2 : d.secondPhase = none)
    (hK : dzkOf (3 + max K 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup) (bi : Nat)
    (hbi : bi < (buses d).length) (hpos : 0 < ((buses d).getD bi []).length) (A : Nat)
    (hA : ∀ r ∈ busRows ι d pub Chat [] bi, r.2.length = A)
    (t : List F) (ht : t.length = A) (hW : tupleW (busRows ι d pub Chat [] bi) t ≠ zero) :
    ((tuples S (numChallengesZk d)).filter (RunGoodZk ι limb d pub Chat Gc Psi P K)).length * S.length
      ≤ zkErr d K * S.length ^ numChallengesZk d := by
  -- Since bus `bi` has at least one term whose table is in range, `gkrTables d` is nonempty.
  have hti0 : (termAt d (bi, 0)).table < d.tables.length := ha.termTableLt bi 0 hbi hpos
  have hmem_tms0 : (bi, 0) ∈ termsOf d (termAt d (bi, 0)).table := by
    have hf := termsOf_filter_bi d bi (termAt d (bi, 0)).table hbi
    have h1 : (bi, 0) ∈ (termsOf d (termAt d (bi, 0)).table).filter (fun bk => bk.1 == bi) := by
      rw [hf]
      exact List.mem_map.mpr ⟨0, List.mem_filter.mpr ⟨List.mem_range.mpr hpos, by simp⟩, rfl⟩
    exact (List.mem_filter.mp h1).1
  have hne : (gkrTables d).isEmpty = false := by
    have hm : (termAt d (bi, 0)).table ∈ gkrTables d := by
      simp only [gkrTables, List.mem_filter, List.mem_range, hti0, true_and, Bool.not_eq_true',
        List.isEmpty_eq_false_iff]
      exact List.ne_nil_of_mem hmem_tms0
    cases hg : gkrTables d with
    | nil => rw [hg] at hm; cases hm
    | cons _ _ => rfl
  let T := tuples S (numChallengesZk d)
  let G := RunGoodZk ι limb d pub Chat Gc Psi P K
  let InvOk : List F → Bool := fun u =>
    decide (SliceInvOk ι limb d pub Chat Psi K (u.getD 0 zero) (powers (u.getD 1 zero) (maxArity d)))
  let Bal : List F → Bool := fun u =>
    decide (BalEvent (busRows ι d pub Chat [] bi) (u.getD 0 zero) (u.getD 1 zero))
  -- Split `G` into: (1) `G ∧ ¬ InvOk`, (2) `G ∧ InvOk ∧ ¬ Bal`, (3) `G ∧ InvOk ∧ Bal`.
  have hsplit1 := filter_split_le T G (fun u => !InvOk u)
  have hsplit2 := filter_split_le T (fun u => G u && !(!InvOk u)) Bal
  -- (1) Union over `gkrTables` of `verifyZk_inv_sound`
  let Z := (offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)
  have hZlen : Z.length = (gkrTables d).length := by
    simp [Z, offsets_length, groupOffsets_length]
  have hZpair : ∀ i, i < Z.length → (Z.getD i ((0, 0), (0, 0))).1.1 = (gkrTables d).getD i 0 ∧
      (Z.getD i ((0, 0), (0, 0))).2.1 = (gkrTables d).getD i 0 := by
    intro i hi
    have hi' : i < (gkrTables d).length := by rwa [hZlen] at hi
    have hlen1 : (offsets d (gkrTables d) (zcRounds d)).length = (gkrTables d).length := offsets_length _ _ _
    have hlen2 : (groupOffsets d K (gkrTables d) 0).length = (gkrTables d).length := groupOffsets_length _ _ _ _
    have hf1 : ((offsets d (gkrTables d) (zcRounds d))[i]'(by omega)).1 = (gkrTables d)[i] := by
      have := congrArg (fun l => l[i]?) (offsets_fst d (gkrTables d) (zcRounds d))
      simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : i < (offsets d (gkrTables d) (zcRounds d)).length),
        List.getElem?_eq_getElem hi', Option.map_some, Option.some.injEq] at this
      exact this
    have hf2 : ((groupOffsets d K (gkrTables d) 0)[i]'(by omega)).1 = (gkrTables d)[i] := by
      have := congrArg (fun l => l[i]?) (groupOffsets_fst d K (gkrTables d) 0)
      simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : i < (groupOffsets d K (gkrTables d) 0).length),
        List.getElem?_eq_getElem hi', Option.map_some, Option.some.injEq] at this
      exact this
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      Option.getD_some, Z, List.getElem_zip]
    exact ⟨hf1, hf2⟩
  let Bi : Nat → List F → Bool := fun i u =>
    let p := Z.getD i ((0, 0), (0, 0))
    G u && decide (∃ j, ∃ hj : j < (groupsAt d K p.1.1).length, ∃ row, row < 2 ^ (zkTable d p.1.1).logRows ∧
      mul (groupDen ι d (u.getD 0 zero) (powers (u.getD 1 zero) (maxArity d))
          (fun nm => zkHat ι d pub Chat p.1.1 nm row) ((groupsAt d K p.1.1)[j]))
        (psiTab ι limb Psi (p.2.2 + j) row) ≠ one)
  have hinv_union : (T.filter (fun u => G u && !InvOk u)).length
      ≤ ((List.range Z.length).map (fun i => (T.filter (Bi i)).length)).sum := by
    refine Nat.le_trans (length_filter_mono _ _ _ ?_) (filter_any_le T Bi (List.range Z.length))
    intro u _ hu
    simp only [Bool.and_eq_true, Bool.not_eq_true', InvOk, decide_eq_false_iff_not] at hu
    obtain ⟨hg, hni⟩ := hu
    have hex : ∃ p ∈ groupOffsets d K (gkrTables d) 0,
        ∃ gj ∈ (groupsAt d K p.1).zipIdx, ∃ x, x < 2 ^ (zkTable d p.1).logRows ∧
        mul (groupDen ι d (u.getD 0 zero) (powers (u.getD 1 zero) (maxArity d))
            (fun nm => zkHat ι d pub Chat p.1 nm x) gj.1)
          (psiTab ι limb Psi (p.2 + gj.2) x) ≠ one :=
      Classical.byContradiction (fun hall => hni (fun p hp gj hgj x hx =>
        Classical.byContradiction (fun hne => hall ⟨p, hp, gj, hgj, x, hx, hne⟩)))
    obtain ⟨p, hp, ⟨g, j⟩, hgj, x, hx, hne'⟩ := hex
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hiZ : i < Z.length := by rw [hZlen, ← groupOffsets_length d K (gkrTables d) 0]; exact hi
    have hjlt : j < (groupsAt d K (groupOffsets d K (gkrTables d) 0)[i].1).length := by
      have := List.mem_zipIdx hgj; omega
    have hgeq : g = (groupsAt d K (groupOffsets d K (gkrTables d) 0)[i].1)[j] := by
      have := List.mk_mem_zipIdx_iff_getElem?.mp hgj
      rw [List.getElem?_eq_getElem hjlt] at this
      exact (Option.some.inj this).symm
    have hzp : (Z.getD i ((0, 0), (0, 0))).2 = (groupOffsets d K (gkrTables d) 0)[i] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiZ, Option.getD_some, Z, List.getElem_zip]
    have hti_eq : (Z.getD i ((0, 0), (0, 0))).1.1 = (groupOffsets d K (gkrTables d) 0)[i].1 := by
      have h1 := (hZpair i hiZ).1; have h2 := (hZpair i hiZ).2; rw [← hzp]; omega
    refine List.any_eq_true.mpr ⟨i, List.mem_range.mpr hiZ, ?_⟩
    simp only [Bi, hg, Bool.true_and, decide_eq_true_eq]
    generalize Z.getD i ((0, 0), (0, 0)) = p at hti_eq hzp ⊢
    obtain ⟨⟨t1, s1⟩, ⟨t2, g2⟩⟩ := p
    dsimp only at hti_eq hzp ⊢
    subst hti_eq
    have hg2 : g2 = (groupOffsets d K (gkrTables d) 0)[i].2 := congrArg Prod.snd hzp
    rw [hg2]
    exact ⟨j, hjlt, x, hx, hgeq ▸ hne'⟩
  have hinv_bound : ((List.range Z.length).map (fun i => (T.filter (Bi i)).length)).sum * S.length
      ≤ ((gkrTables d).map (zkInvErr d K)).sum * S.length ^ numChallengesZk d := by
    rw [← sum_range_getD (gkrTables d) (zkInvErr d K), ← hZlen]
    apply sum_mul_le_sum
    intro i hi
    have hiZ := List.mem_range.mp hi
    have hsplitZ : Z = Z.take i ++ Z.getD i ((0, 0), (0, 0)) :: Z.drop (i + 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiZ, Option.getD_some, List.getElem_cons_drop]
      exact (List.take_append_drop i Z).symm
    obtain ⟨hf1, hf2⟩ := hZpair i hiZ
    generalize hp : Z.getD i ((0, 0), (0, 0)) = p at hf1 hf2 hsplitZ ⊢
    obtain ⟨⟨t1, slot0⟩, ⟨t2, group0⟩⟩ := p
    dsimp only at hf1 hf2
    subst hf1
    have ht2 : t2 = (gkrTables d).getD i 0 := hf2
    subst ht2
    have hdeg_ti : dzkOf (3 + maxGroup d K ((gkrTables d).getD i 0)) + 1 ≤ p61 := by
      have := dzkOf_mono (Nat.add_le_add_left (maxGroup_le d K ((gkrTables d).getD i 0)) 3)
      omega
    have hres := verifyZk_inv_sound ι limb d pub Chat Gc Psi P K hι.toNodeEmb hp2 S hS
      (Z.take i) (Z.drop (i + 1)) ((gkrTables d).getD i 0) slot0 group0 hsplitZ
      (fun bk _ => ha.termAffine bk) hdeg_ti
    refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun u _ hu => by
      simp only [Bi, hp] at hu; exact hu))) hres
  -- (2) Channel check
  have hchan_deg : dzkOf (chanDeg d K) + 1 ≤ p61 :=
    Nat.le_trans (Nat.add_le_add_right (dzkOf_mono (chanDeg_le d K)) 1) hK
  have hchan_bound : (T.filter (fun u => (G u && !(!InvOk u)) && !Bal u)).length * S.length
      ≤ zkChanErr d K * S.length ^ numChallengesZk d := by
    have hsub := verifyZk_channel_sound ι limb d pub Chat Gc Psi P K hι ha heva hp2 hne S hS hchan_deg bi hbi
    refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun u _ hu => ?_))) hsub
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_false', InvOk, Bal,
      decide_eq_true_eq, decide_eq_false_iff_not] at hu ⊢
    exact hu
  -- (3) LogUp balance event on `(alpha, beta)`
  have hn2 : 2 ≤ numChallengesZk d := by unfold numChallengesZk; omega
  have hbal_bound : (T.filter (fun u => (G u && !(!InvOk u)) && Bal u)).length * S.length
      ≤ (zkBusN d bi * ((termAt d (bi, 0)).tuple.length - 1) + (zkBusN d bi - 1))
        * S.length ^ numChallengesZk d := by
    have hbl := bal_count S hS (busRows ι d pub Chat [] bi) A hA t ht hW (numChallengesZk d) hn2
    have hlen_br : (busRows ι d pub Chat [] bi).length = zkBusN d bi := by
      unfold busRows zkBusN; rw [List.length_flatMap]; congr 1
      apply List.map_congr_left; intro k _; simp
    rw [hlen_br, arity_eq ι d pub Chat [] bi A hA hpos] at hbl
    refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun u _ hu => ?_))) hbl
    simp only [Bool.and_eq_true] at hu; exact hu.2
  -- Combine all three bounds and dominate by `zkErr d K`.
  have hcomb : (T.filter G).length * S.length
      ≤ zkBusErr d K bi * S.length ^ numChallengesZk d := by
    have h1 := Nat.mul_le_mul_right S.length hsplit1
    have h2 := Nat.mul_le_mul_right S.length hsplit2
    unfold zkBusErr
    rw [Nat.add_mul] at h1 h2
    rw [Nat.add_mul, Nat.add_mul]
    have hinv_m := Nat.le_trans (Nat.mul_le_mul_right _ hinv_union) hinv_bound
    omega
  refine Nat.le_trans hcomb (Nat.mul_le_mul_right _ ?_)
  exact Nat.le_trans (le_foldr_max' (zkBusErr d K) (List.mem_range.mpr hbi) _ (Nat.le_refl _))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))

/-- **Soundness of the hiding-mode PIOP verifier (`verifyZk`) against `Dsig.Ir.SatEval`.**
For ANY validated descriptor (`validateDescriptor d = .ok ()`, `validateEvalChecks d = .ok ()`,
without a second phase — including flagship descriptors with `evalChecks` such as `mldsa65_residue`,
`p256_link_r3`, and `p256_ecdsa_a_linked`), any ring embedding `ι`, any inverse group size `K` with
`dzkOf (3 + max K 1) + 1 ≤ p61`, and any committed oracles `(Chat, Gc, Psi)`: if the `z = 0` slice
of `Chat` does not satisfy `SatEval d pub Chat`, then for any prover `P` the runs of `verifyZk` on
`numChallengesZk d` challenges from `S` that accept with every WHIR claim holding on `(Chat, Gc, Psi)`
number at most `zkErr d K` in `|S|`. -/
theorem piop_zk_sound (hι : FpHom ι) (hval : validateDescriptor d = .ok ())
    (hvalEv : validateEvalChecks d = .ok ()) (hp2 : d.secondPhase = none)
    (hK : dzkOf (3 + max K 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup) (hnot : ¬ SatEval d pub Chat) :
    ((tuples S (numChallengesZk d)).filter (RunGoodZk ι limb d pub Chat Gc Psi P K)).length * S.length
      ≤ zkErr d K * S.length ^ numChallengesZk d := by
  have ha := admissible_of_validate d hval
  have heva := evalAdmissible_of_validate d hvalEv
  by_cases hsat : Sat d pub Chat
  · -- `Sat` holds, so some eval check `ci` fails `evalCheckSat`!
    have hex : ∃ ci, ∃ hci : ci < d.evalChecks.length, ¬ evalCheckSat d pub Chat d.evalChecks[ci] := by
      refine Classical.byContradiction (fun hn => hnot ⟨hsat, fun c hc => ?_⟩)
      obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hc
      exact Classical.byContradiction (fun h => hn ⟨ci, hci, h⟩)
    obtain ⟨ci, hci, hnotc⟩ := hex
    have hchan_deg : dzkOf (chanDeg d K) + 1 ≤ p61 :=
      Nat.le_trans (Nat.add_le_add_right (dzkOf_mono (chanDeg_le d K)) 1) hK
    have h := verifyZk_eval_sound ι limb d pub Chat Gc Psi P K hι ha heva hp2 S hS hchan_deg ci hci hnotc
    refine Nat.le_trans h (Nat.mul_le_mul_right _ ?_)
    have hget : d.evalChecks.getD ci ⟨"", []⟩ = d.evalChecks[ci] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci]
    have hle_ev : evalCheckDegree d d.evalChecks[ci] + d.evalChecks.length
        + (1 + (nMax d + 2) * dzkOf (chanDeg d K)) ≤ zkEvalErr d K ci := by
      unfold zkEvalErr; rw [hget]; exact Nat.le_refl _
    exact Nat.le_trans (le_foldr_max' (zkEvalErr d K) (List.mem_range.mpr hci) _ hle_ev)
      (Nat.le_max_right _ _)
  · by_cases hg : ∀ g ∈ d.polyGates, polyGateSat d pub Chat g = true
    · have hb : (∃ j, ∃ hj : j < d.logupPulls.length, logupPullSat d pub Chat d.logupPulls[j] = false) ∨
          (∃ j, ∃ hj : j < d.linmemBuses.length, linmemBusSat d pub Chat d.linmemBuses[j] = false) ∨
          (∃ j, ∃ hj : j < d.beforeBounds.length, beforeBoundSat d pub Chat d.beforeBounds[j] = false) := by
        refine Classical.byContradiction (fun hn => hsat ⟨hg, ?_, ?_, ?_⟩)
        · intro p hp; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
          exact Classical.byContradiction (fun h => hn (Or.inl ⟨j, hj, by simpa using h⟩))
        · intro b hb; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
          exact Classical.byContradiction (fun h => hn (Or.inr (Or.inl ⟨j, hj, by simpa using h⟩)))
        · intro bb hbb; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbb
          exact Classical.byContradiction (fun h => hn (Or.inr (Or.inr ⟨j, hj, by simpa using h⟩)))
      rcases hb with ⟨j, hj, hsat'⟩ | ⟨j, hj, hsat'⟩ | ⟨j, hj, hsat'⟩
      · obtain ⟨A, hA, t, ht, hW⟩ := logup_hyps ι d pub Chat hι ha hg j hj hsat'
        exact zk_bus_le_zkErr ι limb d pub Chat Gc Psi P K hι ha heva hp2 hK S hS j
          (by rw [buses_length]; omega) (by rw [buses_getD_left d j hj]; simp [pullTerms]) A hA t ht hW
      · obtain ⟨A, hA, t, ht, hW⟩ := linmem_hyps ι d pub Chat hι ha hg j hj hsat'
        obtain ⟨_, first, rest, hterms, _⟩ := ha.linmem _ (List.getElem_mem hj)
        exact zk_bus_le_zkErr ι limb d pub Chat Gc Psi P K hι ha heva hp2 hK S hS _
          (by rw [buses_length]; omega) (by rw [buses_getD_mid d j hj, List.length_map, hterms]; simp) A hA t ht hW
      · obtain ⟨hA, t, ht, hW⟩ := before_hyps ι d pub Chat hι ha hg j hj hsat'
        exact zk_bus_le_zkErr ι limb d pub Chat Gc Psi P K hι ha heva hp2 hK S hS _
          (by rw [buses_length]; omega) (by rw [buses_getD_right d j hj]; simp) _ hA t ht hW
    · obtain ⟨g, hgm, hgf⟩ : ∃ g ∈ d.polyGates, polyGateSat d pub Chat g = false := by
        refine Classical.byContradiction (fun hn => hg (fun g hgm => ?_))
        exact Classical.byContradiction (fun h => hn ⟨g, hgm, by simpa using h⟩)
      have hdeg_g : dzkOf (zkRaw d (tableIdx d g.table)) + 1 ≤ p61 := by
        have hmax : ((gatesOf d (tableIdx d g.table)).map (fun g => exprDegree g.expr)).foldr max 0 ≤ 8 :=
          foldr_max_le _ 8 _ (fun g' hg' => (ha.gates g' (List.mem_filter.mp hg').1).2)
        have hle : dzkOf (zkRaw d (tableIdx d g.table)) ≤ dzkOf 10 :=
          dzkOf_mono (by unfold zkRaw; omega)
        have hp : dzkOf 10 + 1 ≤ p61 := by decide +kernel
        omega
      have h := verifyZk_gate_sound ι limb d pub Chat Gc Psi P K hι.toNodeEmb hp2 S hS _
        (tableIdx_mem_zcTables d g hgm (ha.gates g hgm).1) hdeg_g
        (zk_hbad_of_not_polyGateSat ι d pub Chat hι g hgm (ha.gates g hgm).1 hgf)
      refine Nat.le_trans h (Nat.mul_le_mul_right _ ?_)
      exact Nat.le_trans (le_foldr_max' (zkGateErr d)
        (tableIdx_mem_zcTables d g hgm (ha.gates g hgm).1) _ (Nat.le_refl _))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))

/-- **The knowledge form of `piop_zk_sound`.** If more than a `zkErr d K / |S|` fraction of runs
of `verifyZk` accept with every claim holding on `(Chat, Gc, Psi)`, then `Chat`'s `z = 0` slice
satisfies `SatEval d pub Chat` (all gates, all buses, and all `evalChecks`). -/
theorem piop_zk_extract (hι : FpHom ι) (hval : validateDescriptor d = .ok ())
    (hvalEv : validateEvalChecks d = .ok ()) (hp2 : d.secondPhase = none)
    (hK : dzkOf (3 + max K 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup)
    (hmany : zkErr d K * S.length ^ numChallengesZk d
      < ((tuples S (numChallengesZk d)).filter (RunGoodZk ι limb d pub Chat Gc Psi P K)).length * S.length) :
    SatEval d pub Chat :=
  Classical.byContradiction (fun h => Nat.not_le.mpr hmany
    (piop_zk_sound ι limb d pub Chat Gc Psi P K hι hval hvalEv hp2 hK S hS h))

end ZkMain

section ZkPhase2

variable {F : Type} [LawfulField F] [DecidableEq F]
  (ι : Fp61 → F) (limb : Nat → F) (d : CanonicalDescriptor)
  (pub C1 : TableAssignment) (pub2 C2 : F → TableAssignment)
  (Gc Psi : F → Nat → Nat → Nat → Fp61) (P : List F → Nat → List F) (K : Nat)

/-- **A two-phase hiding-mode run.** The first challenge is the second-phase challenge `c`; the
rest is a run of `verifyZk` on `d` with `pub2` (which draws `c` inside `phase2Z`, merges `pub`
with `pub2 c`, and runs the remaining `numChallengesZk d` challenges) whose claims hold on the
merged committed columns `phaseMerge d C1 (C2 c)` and `(Gc c, Psi c)`. -/
def RunGoodZk2 : List F → Bool
  | [] => false
  | c :: u =>
    match verifyZk ι limb (zInteractive P) d pub K pub2 ⟨[], c :: u, 0⟩ with
    | .ok cls => decide (ZkClaimsOk ι limb d (phaseMerge d pub (pub2 c))
        (phaseMerge d C1 (C2 c)) (Gc c) (Psi c) cls)
    | .error _ => false

/-- Simulation between two `ZChan`s along a state map `sh`: every channel operation on `ch2` at
`sh s` is the image of the corresponding operation on `ch1` at `s`. -/
structure ZChanSim {σ₁ σ₂ : Type} (ch1 : ZChan F σ₁) (ch2 : ZChan F σ₂) (sh : σ₁ → σ₂) : Prop where
  recv  : ∀ s l n, ch2.recv (sh s) l n = (ch1.recv s l n).map (fun p => (p.1, sh p.2))
  count : ∀ s n, ch2.count (sh s) n = (ch1.count s n).map sh
  blob  : ∀ s l, ch2.blob (sh s) l = (ch1.blob s l).map sh
  draw  : ∀ s, ch2.draw (sh s) = (ch1.draw s).map (fun p => (p.1, sh p.2))
  pubs  : ∀ s l ps, ch2.pubs (sh s) l ps = (ch1.pubs s l ps).map sh

private theorem ex_bind_sim {ε α β γ δ : Type} {e1 : Except ε α} {e2 : Except ε β} {f : α → β}
    {k1 : α → Except ε γ} {k2 : β → Except ε δ} {g : γ → δ}
    (he : e2 = e1.map f) (hk : ∀ a, k2 (f a) = (k1 a).map g) :
    (e2 >>= k2) = (e1 >>= k1).map g := by
  subst he; cases e1 with
  | error _ => rfl
  | ok a => exact hk a

private theorem ex_bind_eq {ε α β γ : Type} {e1 : Except ε α} {e2 : Except ε β} {f : α → β}
    {k1 : α → Except ε γ} {k2 : β → Except ε γ}
    (he : e2 = e1.map f) (hk : ∀ a, k2 (f a) = k1 a) :
    (e2 >>= k2) = (e1 >>= k1) := by
  subst he; cases e1 with
  | error _ => rfl
  | ok a => exact hk a

private theorem sim_drawN {σ₁ σ₂ : Type} {ch1 : ZChan F σ₁} {ch2 : ZChan F σ₂} {sh : σ₁ → σ₂}
    (h : ZChanSim ch1 ch2 sh) : ∀ n s,
    drawN ch2 n (sh s) = (drawN ch1 n s).map (fun p => (p.1, sh p.2))
  | 0, _ => rfl
  | n + 1, s => by
    unfold drawN
    exact ex_bind_sim (h.draw s) (fun ⟨r, s'⟩ =>
      ex_bind_sim (sim_drawN h n s') (fun ⟨rs, s''⟩ => rfl))

private theorem sim_scZ {σ₁ σ₂ : Type} {ch1 : ZChan F σ₁} {ch2 : ZChan F σ₂} {sh : σ₁ → σ₂}
    (h : ZChanSim ch1 ch2 sh) (D : Nat) : ∀ n claim pt s,
    scZ ι ch2 D n claim pt (sh s) = (scZ ι ch1 D n claim pt s).map (fun p => (p.1, sh p.2))
  | 0, _, _, _ => rfl
  | n + 1, claim, pt, s => by
    unfold scZ
    exact ex_bind_sim (h.recv s _ _) (fun ⟨poly, s'⟩ =>
      ex_bind_sim (h.draw s') (fun ⟨r, s''⟩ => sim_scZ h D n _ _ s''))

private theorem sim_maskedSc {σ₁ σ₂ : Type} {ch1 : ZChan F σ₁} {ch2 : ZChan F σ₂} {sh : σ₁ → σ₂}
    (h : ZChanSim ch1 ch2 sh) (n rawDeg slot0 : Nat) (s : σ₁) :
    maskedSc ι ch2 n rawDeg slot0 (sh s)
      = (maskedSc ι ch1 n rawDeg slot0 s).map (fun p => (p.1, sh p.2)) := by
  unfold maskedSc
  exact ex_bind_sim (h.count s n) (fun s0 =>
    ex_bind_sim (h.recv s0 _ _) (fun ⟨ms, s1⟩ =>
      ex_bind_sim (h.draw s1) (fun ⟨rho, s2⟩ =>
        ex_bind_sim (sim_scZ ι h _ n _ [] s2) (fun ⟨⟨pt, claim⟩, s3⟩ =>
          ex_bind_sim (h.recv s3 _ _) (fun ⟨ge, s4⟩ => rfl)))))

private theorem sim_readZ {σ₁ σ₂ : Type} {ch1 : ZChan F σ₁} {ch2 : ZChan F σ₂} {sh : σ₁ → σ₂}
    (h : ZChanSim ch1 ch2 sh) (d' : CanonicalDescriptor) (pub' : TableAssignment)
    (ti : Nat) (refs : List Nat) (pt : List F) (lab : List UInt8) (s : σ₁) :
    readZ ι ch2 d' pub' ti refs pt lab (sh s)
      = (readZ ι ch1 d' pub' ti refs pt lab s).map (fun p => (p.1, sh p.2)) := by
  unfold readZ
  exact ex_bind_sim (h.recv s _ _) (fun ⟨ce, s1⟩ => rfl)

private theorem sim_readPsi {σ₁ σ₂ : Type} {ch1 : ZChan F σ₁} {ch2 : ZChan F σ₂} {sh : σ₁ → σ₂}
    (h : ZChanSim ch1 ch2 sh) (ng g0 : Nat) (pt : List F) (lab : List UInt8) (s : σ₁) :
    readPsi limb ch2 ng g0 pt lab (sh s)
      = (readPsi limb ch1 ng g0 pt lab s).map (fun p => (p.1, sh p.2)) := by
  unfold readPsi
  exact ex_bind_sim (h.recv s _ _) (fun ⟨pe, s1⟩ => rfl)

private theorem sim_mapZ {α σ₁ σ₂ : Type} {sh : σ₁ → σ₂}
    (f1 : α → σ₁ → Except ZErr (ZClaims F × σ₁)) (f2 : α → σ₂ → Except ZErr (ZClaims F × σ₂))
    (hf : ∀ a s, f2 a (sh s) = (f1 a s).map (fun p => (p.1, sh p.2))) :
    ∀ xs s, mapZ f2 xs (sh s) = (mapZ f1 xs s).map (fun p => (p.1, sh p.2))
  | [], _ => rfl
  | x :: xs, s => by
    unfold mapZ
    exact ex_bind_sim (hf x s) (fun ⟨c1, s1⟩ =>
      ex_bind_sim (sim_mapZ f1 f2 hf xs s1) (fun ⟨c2, s2⟩ => rfl))

private theorem sim_zcZ {σ₁ σ₂ : Type} {ch1 : ZChan F σ₁} {ch2 : ZChan F σ₂} {sh : σ₁ → σ₂}
    (h : ZChanSim ch1 ch2 sh) (d' : CanonicalDescriptor) (pub' : TableAssignment)
    (ti o : Nat) (s : σ₁) :
    zcZ ι ch2 d' pub' ti o (sh s)
      = (zcZ ι ch1 d' pub' ti o s).map (fun p => (p.1, sh p.2)) := by
  unfold zcZ
  refine ex_bind_sim (h.draw s) (fun ⟨gam, s1⟩ =>
    ex_bind_sim (sim_drawN h _ s1) (fun ⟨tau, s2⟩ =>
      ex_bind_sim (sim_maskedSc ι h _ _ o s2) (fun ⟨⟨⟨pt, f⟩, lc⟩, s3⟩ =>
        ex_bind_sim (sim_readZ ι h d' pub' ti _ pt labelZcEvals s3) (fun ⟨⟨vals, cls⟩, s4⟩ => ?_))))
  dsimp only; split <;> rfl

private theorem sim_invZ {σ₁ σ₂ : Type} {ch1 : ZChan F σ₁} {ch2 : ZChan F σ₂} {sh : σ₁ → σ₂}
    (h : ZChanSim ch1 ch2 sh) (d' : CanonicalDescriptor) (pub' : TableAssignment)
    (alpha : F) (bp : List F) (ti o g0 : Nat) (s : σ₁) :
    invZ ι limb ch2 d' pub' K alpha bp ti o g0 (sh s)
      = (invZ ι limb ch1 d' pub' K alpha bp ti o g0 s).map (fun p => (p.1, sh p.2)) := by
  unfold invZ
  refine ex_bind_sim (h.draw s) (fun ⟨gam, s1⟩ =>
    ex_bind_sim (sim_drawN h _ s1) (fun ⟨tau, s2⟩ =>
      ex_bind_sim (sim_maskedSc ι h _ _ o s2) (fun ⟨⟨⟨pt, f⟩, lc⟩, s3⟩ =>
        ex_bind_sim (sim_readZ ι h d' pub' ti _ pt labelInvCol s3) (fun ⟨⟨vals, cls⟩, s4⟩ =>
          ex_bind_sim (sim_readPsi limb h _ g0 pt labelInvPsi s4) (fun ⟨⟨psi, pcl⟩, s5⟩ => ?_)))))
  dsimp only; split <;> rfl

private theorem sim_chanTable {σ₁ σ₂ : Type} {ch1 : ZChan F σ₁} {ch2 : ZChan F σ₂} {sh : σ₁ → σ₂}
    (h : ZChanSim ch1 ch2 sh) (d' : CanonicalDescriptor) (pub' : TableAssignment)
    (lp : List F) (alpha : F) (bp ptb : List F) (tt : Nat × Nat) (s : σ₁) :
    chanTable ι limb ch2 d' pub' K lp alpha bp ptb tt (sh s)
      = (chanTable ι limb ch1 d' pub' K lp alpha bp ptb tt s).map (fun p => (p.1, sh p.2)) := by
  rcases tt with ⟨ti, g0⟩
  unfold chanTable
  exact ex_bind_sim (sim_readZ ι h d' pub' ti _ _ labelBusCol s) (fun ⟨⟨vals, cls⟩, s1⟩ =>
    ex_bind_sim (sim_readPsi limb h _ g0 _ labelBusPsi s1) (fun ⟨⟨psi, pcl⟩, s2⟩ => rfl))

private theorem sim_chanTables {σ₁ σ₂ : Type} {ch1 : ZChan F σ₁} {ch2 : ZChan F σ₂} {sh : σ₁ → σ₂}
    (h : ZChanSim ch1 ch2 sh) (d' : CanonicalDescriptor) (pub' : TableAssignment)
    (lp : List F) (alpha : F) (bp ptb : List F) :
    ∀ tts s, chanTables ι limb ch2 d' pub' K lp alpha bp ptb tts (sh s)
      = (chanTables ι limb ch1 d' pub' K lp alpha bp ptb tts s).map (fun p => (p.1, sh p.2))
  | [], _ => rfl
  | tt :: tts, s => by
    unfold chanTables
    exact ex_bind_sim (sim_chanTable ι limb K h d' pub' lp alpha bp ptb tt s) (fun ⟨⟨a, ca⟩, s1⟩ =>
      ex_bind_sim (sim_chanTables h d' pub' lp alpha bp ptb tts s1) (fun ⟨⟨b, cb⟩, s2⟩ => rfl))

private theorem sim_chanEvalTable {σ₁ σ₂ : Type} {ch1 : ZChan F σ₁} {ch2 : ZChan F σ₂} {sh : σ₁ → σ₂}
    (h : ZChanSim ch1 ch2 sh) (d' : CanonicalDescriptor) (pub' : TableAssignment)
    (rho : F) (cw ptb : List F) (ti : Nat) (s : σ₁) :
    chanEvalTable ι ch2 d' pub' rho cw ptb ti (sh s)
      = (chanEvalTable ι ch1 d' pub' rho cw ptb ti s).map (fun p => (p.1, sh p.2)) := by
  unfold chanEvalTable
  exact ex_bind_sim (sim_readZ ι h d' pub' ti _ _ labelEvalCol s) (fun ⟨⟨vals, cls⟩, s1⟩ =>
    ex_bind_sim (h.count s1 0) (fun s2 => rfl))

private theorem sim_chanEvalTables {σ₁ σ₂ : Type} {ch1 : ZChan F σ₁} {ch2 : ZChan F σ₂} {sh : σ₁ → σ₂}
    (h : ZChanSim ch1 ch2 sh) (d' : CanonicalDescriptor) (pub' : TableAssignment)
    (rho : F) (cw ptb : List F) :
    ∀ tis s, chanEvalTables ι ch2 d' pub' rho cw ptb tis (sh s)
      = (chanEvalTables ι ch1 d' pub' rho cw ptb tis s).map (fun p => (p.1, sh p.2))
  | [], _ => rfl
  | ti :: tis, s => by
    unfold chanEvalTables
    exact ex_bind_sim (sim_chanEvalTable ι h d' pub' rho cw ptb ti s) (fun ⟨⟨a, ca⟩, s1⟩ =>
      ex_bind_sim (sim_chanEvalTables h d' pub' rho cw ptb tis s1) (fun ⟨⟨b, cb⟩, s2⟩ => rfl))

private theorem sim_channelZ {σ₁ σ₂ : Type} {ch1 : ZChan F σ₁} {ch2 : ZChan F σ₂} {sh : σ₁ → σ₂}
    (h : ZChanSim ch1 ch2 sh) (d' : CanonicalDescriptor) (pub' : TableAssignment)
    (alpha : F) (bp : List F) (slot0 : Nat) (s : σ₁) :
    channelZ ι limb ch2 d' pub' K alpha bp slot0 (sh s)
      = (channelZ ι limb ch1 d' pub' K alpha bp slot0 s).map (fun p => (p.1, sh p.2)) := by
  have hpart2 : ∀ (lp : List F) (rho : F) (cw : List F) (s2 : σ₁),
      (ch2.count (sh s2) ((gkrTables d').length + (evalTables d').length) >>= fun s3 =>
        maskedSc ι ch2 (nMax d' + 2) (chanDeg d' K) slot0 s3 >>= fun ⟨⟨⟨ptb, f⟩, lc⟩, s4⟩ =>
        chanTables ι limb ch2 d' pub' K lp alpha bp ptb (groupOffsets d' K (gkrTables d') 0) s4 >>= fun ⟨⟨totB, clsB⟩, s5⟩ =>
        chanEvalTables ι ch2 d' pub' rho cw ptb (evalTables d') s5 >>= fun ⟨⟨totE, clsE⟩, s6⟩ =>
        if f = add totB totE then
          .ok (ZClaims.mk (clsB.cols ++ clsE.cols) lc (clsB.psi ++ clsE.psi), s6)
        else .error .channel)
      = (ch1.count s2 ((gkrTables d').length + (evalTables d').length) >>= fun s3 =>
        maskedSc ι ch1 (nMax d' + 2) (chanDeg d' K) slot0 s3 >>= fun ⟨⟨⟨ptb, f⟩, lc⟩, s4⟩ =>
        chanTables ι limb ch1 d' pub' K lp alpha bp ptb (groupOffsets d' K (gkrTables d') 0) s4 >>= fun ⟨⟨totB, clsB⟩, s5⟩ =>
        chanEvalTables ι ch1 d' pub' rho cw ptb (evalTables d') s5 >>= fun ⟨⟨totE, clsE⟩, s6⟩ =>
        if f = add totB totE then
          .ok (ZClaims.mk (clsB.cols ++ clsE.cols) lc (clsB.psi ++ clsE.psi), s6)
        else .error .channel).map (fun p => (p.1, sh p.2)) := by
    intro lp rho cw s2
    refine ex_bind_sim (h.count s2 _) (fun s3 =>
      ex_bind_sim (sim_maskedSc ι h _ _ slot0 s3) (fun ⟨⟨⟨ptb, f⟩, lc⟩, s4⟩ =>
        ex_bind_sim (sim_chanTables ι limb K h d' pub' lp alpha bp ptb _ s4) (fun ⟨⟨totB, clsB⟩, s5⟩ =>
          ex_bind_sim (sim_chanEvalTables ι h d' pub' rho cw ptb _ s5) (fun ⟨⟨totE, clsE⟩, s6⟩ => ?_))))
    dsimp only; split <;> rfl
  unfold channelZ
  cases hgkr : (gkrTables d').isEmpty <;> cases hevt : (evalTables d').isEmpty
  · simp only [Bool.false_eq_true, ite_false]
    refine ex_bind_sim (h.draw s) (fun ⟨lam, s1⟩ => ?_)
    dsimp only [bind, Except.bind]
    refine ex_bind_sim (h.draw s1) (fun ⟨rho, s'⟩ => ?_)
    refine ex_bind_sim (h.draw s') (fun ⟨eps, s''⟩ => ?_)
    dsimp only [bind, Except.bind]
    exact hpart2 (powers lam (buses d').length) rho _ s''
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    refine ex_bind_sim (h.draw s) (fun ⟨lam, s1⟩ => ?_)
    dsimp only [bind, Except.bind]
    exact hpart2 (powers lam (buses d').length) zero [] s1
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    dsimp only [bind, Except.bind]
    refine ex_bind_sim (h.draw s) (fun ⟨rho, s'⟩ => ?_)
    refine ex_bind_sim (h.draw s') (fun ⟨eps, s''⟩ => ?_)
    dsimp only [bind, Except.bind]
    exact hpart2 [] rho _ s''
  · simp only [ite_true]
    dsimp only [bind, Except.bind]
    exact hpart2 [] zero [] s

private theorem zInteractive_shift_sim (c : F) :
    ZChanSim (zInteractive (fun pre k => P (c :: pre) k)) (zInteractive P)
      (fun s => ⟨c :: s.pre, s.rest, s.k⟩) where
  recv := fun s _ n => by simp only [zInteractive]; split <;> rfl
  count := fun _ _ => rfl
  blob := fun _ _ => rfl
  draw := fun s => by cases s with | mk pre rest k => cases rest <;> rfl
  pubs := fun _ _ _ => rfl

private theorem offsets_with_phase2 (ts : List Nat) (o : Nat) :
    offsets { d with secondPhase := none } ts o = offsets d ts o := by
  induction ts generalizing o with
  | nil => rfl
  | cons ti ts ih => exact congrArg ((ti, o) :: ·) (ih _)

private theorem groupOffsets_with_phase2 (ts : List Nat) (o : Nat) :
    groupOffsets { d with secondPhase := none } K ts o = groupOffsets d K ts o := by
  induction ts generalizing o with
  | nil => rfl
  | cons ti ts ih => exact congrArg ((ti, o) :: ·) (ih _)

private theorem pullSourcesEntries_with_phase2 (pub' C' : TableAssignment) :
    ∀ ss, pullSourcesEntries { d with secondPhase := none } pub' C' ss = pullSourcesEntries d pub' C' ss
  | [] => rfl
  | s :: ss => by
    rw [pullSourcesEntries_cons, pullSourcesEntries_cons, pullSourcesEntries_with_phase2 pub' C' ss]; rfl

private theorem collectLinMemOp_with_phase2 (pub' C' : TableAssignment) (op : String) :
    ∀ tms, collectLinMemOp { d with secondPhase := none } pub' C' op tms = collectLinMemOp d pub' C' op tms
  | [] => rfl
  | tm :: tms => by
    unfold collectLinMemOp
    rw [collectLinMemOp_with_phase2 pub' C' op tms]; rfl

private theorem sat_with_phase2 (pub' C' : TableAssignment) :
    Sat { d with secondPhase := none } pub' C' ↔ Sat d pub' C' := by
  simp only [Sat, polyGateSat, logupPullSat, linmemBusSat, beforeBoundSat,
    pullSourcesEntries_with_phase2, collectLinMemOp_with_phase2]; rfl

private theorem chanTables_with_phase2 {σ : Type} (ch : ZChan F σ) (pub' : TableAssignment)
    (lp : List F) (alpha : F) (bp ptb : List F) :
    ∀ tts s, chanTables ι limb ch { d with secondPhase := none } pub' K lp alpha bp ptb tts s
      = chanTables ι limb ch d pub' K lp alpha bp ptb tts s
  | [], _ => rfl
  | tt :: tts, s => by
    unfold chanTables
    have h1 : chanTable ι limb ch { d with secondPhase := none } pub' K lp alpha bp ptb tt s
        = chanTable ι limb ch d pub' K lp alpha bp ptb tt s := rfl
    rw [h1]
    congr 1; funext ⟨⟨a, ca⟩, s1⟩; dsimp only
    rw [chanTables_with_phase2 ch pub' lp alpha bp ptb tts s1]

private theorem chanEvalTables_with_phase2 {σ : Type} (ch : ZChan F σ) (pub' : TableAssignment)
    (rho : F) (cw ptb : List F) :
    ∀ tis s, chanEvalTables ι ch { d with secondPhase := none } pub' rho cw ptb tis s
      = chanEvalTables ι ch d pub' rho cw ptb tis s
  | [], _ => rfl
  | ti :: tis, s => by
    unfold chanEvalTables
    have h1 : chanEvalTable ι ch { d with secondPhase := none } pub' rho cw ptb ti s
        = chanEvalTable ι ch d pub' rho cw ptb ti s := rfl
    rw [h1]
    congr 1; funext ⟨⟨a, ca⟩, s1⟩; dsimp only
    rw [chanEvalTables_with_phase2 ch pub' rho cw ptb tis s1]

private theorem zcZ_with_phase2 {σ : Type} (ch : ZChan F σ) (pub' : TableAssignment)
    (ti o : Nat) (s : σ) :
    zcZ ι ch { d with secondPhase := none } pub' ti o s = zcZ ι ch d pub' ti o s := rfl

private theorem invZ_with_phase2 {σ : Type} (ch : ZChan F σ) (pub' : TableAssignment)
    (alpha : F) (bp : List F) (ti o g0 : Nat) (s : σ) :
    invZ ι limb ch { d with secondPhase := none } pub' K alpha bp ti o g0 s
      = invZ ι limb ch d pub' K alpha bp ti o g0 s := rfl

private theorem channelZ_with_phase2 {σ : Type} (ch : ZChan F σ) (pub' : TableAssignment)
    (alpha : F) (bp : List F) (slot0 : Nat) (s : σ) :
    channelZ ι limb ch { d with secondPhase := none } pub' K alpha bp slot0 s
      = channelZ ι limb ch d pub' K alpha bp slot0 s := by
  have hg : groupOffsets { d with secondPhase := none } K (gkrTables { d with secondPhase := none }) 0
      = groupOffsets d K (gkrTables d) 0 := groupOffsets_with_phase2 d K _ 0
  unfold channelZ
  simp only [hg, chanTables_with_phase2, chanEvalTables_with_phase2]
  rfl

theorem verifyZk_some_phase2_eq (sp : SecondPhase) (hsp : d.secondPhase = some sp)
    (c : F) (u : List F) :
    verifyZk ι limb (zInteractive P) d pub K pub2 ⟨[], c :: u, 0⟩
      = verifyZk ι limb (zInteractive (fun pre k => P (c :: pre) k))
          { d with secondPhase := none } (phaseMerge d pub (pub2 c)) K
          (fun _ => phaseMerge d pub (pub2 c)) ⟨[], u, 0⟩ := by
  let d0 : CanonicalDescriptor := { d with secondPhase := none }
  let pubC := phaseMerge d pub (pub2 c)
  let ch1 := zInteractive (fun pre k => P (c :: pre) k)
  let ch2 := zInteractive P
  let sh : ISt F → ISt F := fun s => ⟨c :: s.pre, s.rest, s.k⟩
  have hsim : ZChanSim ch1 ch2 sh := zInteractive_shift_sim P c
  have hph2 : phase2Z ch2 d pub pub2 ⟨[], c :: u, 0⟩ = .ok (pubC, sh ⟨[], u, 0⟩) := by
    unfold phase2Z
    rw [hsp]
    have hb1 : ch2.blob ⟨[], c :: u, 0⟩ labelPhase2External = .ok ⟨[], c :: u, 0⟩ := rfl
    have hd1 : ch2.draw ⟨[], c :: u, 0⟩ = .ok (c, ⟨[c], u, 0⟩) := rfl
    simp only [hb1, hd1, bind, Except.bind]
    have hp1 : ch2.pubs ⟨[c], u, 0⟩ labelPhase2Public (secondPublicRows d pubC) = .ok ⟨[c], u, 0⟩ := rfl
    rw [hp1]; dsimp only
    cases (secondColumns d isCommittedCol).isEmpty <;> rfl
  unfold verifyZk
  have hb0 : ch2.blob ⟨[], c :: u, 0⟩ labelBatch = .ok ⟨[], c :: u, 0⟩ := rfl
  have hb0' : ch1.blob ⟨[], u, 0⟩ labelBatch = .ok ⟨[], u, 0⟩ := rfl
  have hph2' : phase2Z ch1 d0 pubC (fun _ => pubC) ⟨[], u, 0⟩ = .ok (pubC, ⟨[], u, 0⟩) := rfl
  rw [hb0, hb0']
  dsimp only [bind, Except.bind]
  rw [hph2, hph2']
  dsimp only [bind, Except.bind]
  refine ex_bind_eq (hsim.draw ⟨[], u, 0⟩) (fun ⟨alpha, s1⟩ =>
    ex_bind_eq (hsim.draw s1) (fun ⟨beta, s2⟩ => ?_))
  have hpsi2 : ch2.blob (sh s2) labelPsiCommit = .ok (sh s2) := rfl
  have hpsi1 : ch1.blob s2 labelPsiCommit = .ok s2 := rfl
  dsimp only
  cases hgkr : (gkrTables d).isEmpty
  · have hgkr0 : (gkrTables d0).isEmpty = false := hgkr
    rw [hgkr0]
    simp only [Bool.false_eq_true, ite_false]
    rw [hpsi2, hpsi1]
    dsimp only [bind, Except.bind]
    have hzc_f : (fun (x : Nat × Nat) (s : ISt F) => zcZ ι ch1 d0 pubC x.fst x.snd s)
        = (fun x s => zcZ ι ch1 d pubC x.fst x.snd s) :=
      funext (fun x => funext (fun s => zcZ_with_phase2 ι d ch1 pubC x.fst x.snd s))
    have hinv_f : (fun (x : (Nat × Nat) × (Nat × Nat)) (s : ISt F) =>
          invZ ι limb ch1 d0 pubC K alpha (powers beta (maxArity d0)) x.1.fst x.1.snd x.2.snd s)
        = (fun x s => invZ ι limb ch1 d pubC K alpha (powers beta (maxArity d)) x.1.fst x.1.snd x.2.snd s) :=
      funext (fun x => funext (fun s => invZ_with_phase2 ι limb d K ch1 pubC alpha (powers beta (maxArity d)) x.1.fst x.1.snd x.2.snd s))
    have hoff1 : offsets d0 (zcTables d0) 0 = offsets d (zcTables d) 0 :=
      offsets_with_phase2 d (zcTables d) 0
    have hoff2 : offsets d0 (gkrTables d0) (zcRounds d0) = offsets d (gkrTables d) (zcRounds d) :=
      offsets_with_phase2 d (gkrTables d) (zcRounds d)
    have hgoff : groupOffsets d0 K (gkrTables d0) 0 = groupOffsets d K (gkrTables d) 0 :=
      groupOffsets_with_phase2 d K (gkrTables d) 0
    have h1 := sim_mapZ (sh := sh) (fun (x : Nat × Nat) s => zcZ ι ch1 d pubC x.fst x.snd s)
        (fun (x : Nat × Nat) s => zcZ ι ch2 d pubC x.fst x.snd s)
        (fun (x : Nat × Nat) s' => sim_zcZ ι hsim d pubC x.fst x.snd s') (offsets d (zcTables d) 0) s2
    rw [hoff1, hoff2, hgoff, hzc_f, hinv_f, h1]
    cases mapZ (fun (x : Nat × Nat) s => zcZ ι ch1 d pubC x.fst x.snd s) (offsets d (zcTables d) 0) s2 with
    | error _ => rfl
    | ok v =>
      dsimp only [Except.map]
      have h2 := sim_mapZ (sh := sh) (fun (x : (Nat × Nat) × (Nat × Nat)) s =>
            invZ ι limb ch1 d pubC K alpha (powers beta (maxArity d)) x.1.fst x.1.snd x.2.snd s)
          (fun (x : (Nat × Nat) × (Nat × Nat)) s =>
            invZ ι limb ch2 d pubC K alpha (powers beta (maxArity d)) x.1.fst x.1.snd x.2.snd s)
          (fun (x : (Nat × Nat) × (Nat × Nat)) s' =>
            sim_invZ ι limb K hsim d pubC alpha (powers beta (maxArity d)) x.1.fst x.1.snd x.2.snd s')
          ((offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)) v.snd
      rw [h2]
      cases mapZ (fun (x : (Nat × Nat) × (Nat × Nat)) s =>
            invZ ι limb ch1 d pubC K alpha (powers beta (maxArity d)) x.1.fst x.1.snd x.2.snd s)
          ((offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)) v.snd with
      | error _ => rfl
      | ok v1 =>
        dsimp only [Except.map]
        simp only [Bool.false_and, Bool.false_eq_true, ite_false]
        have hma : maxArity d0 = maxArity d := rfl
        have hzr : zcRounds d0 = zcRounds d := rfl
        have hir : invRounds d0 = invRounds d := rfl
        rw [hma, hzr, hir, channelZ_with_phase2 ι limb d K ch1,
          sim_channelZ ι limb K hsim d pubC alpha (powers beta (maxArity d)) (zcRounds d + invRounds d) v1.snd]
        cases channelZ ι limb ch1 d pubC K alpha (powers beta (maxArity d)) (zcRounds d + invRounds d) v1.snd <;> rfl
  · have hgkr0 : (gkrTables d0).isEmpty = true := hgkr
    rw [hgkr0]
    simp only [ite_true]
    dsimp only [pure, Except.pure, bind, Except.bind]
    have hzc_f : (fun (x : Nat × Nat) (s : ISt F) => zcZ ι ch1 d0 pubC x.fst x.snd s)
        = (fun x s => zcZ ι ch1 d pubC x.fst x.snd s) :=
      funext (fun x => funext (fun s => zcZ_with_phase2 ι d ch1 pubC x.fst x.snd s))
    have hinv_f : (fun (x : (Nat × Nat) × (Nat × Nat)) (s : ISt F) =>
          invZ ι limb ch1 d0 pubC K alpha (powers beta (maxArity d0)) x.1.fst x.1.snd x.2.snd s)
        = (fun x s => invZ ι limb ch1 d pubC K alpha (powers beta (maxArity d)) x.1.fst x.1.snd x.2.snd s) :=
      funext (fun x => funext (fun s => invZ_with_phase2 ι limb d K ch1 pubC alpha (powers beta (maxArity d)) x.1.fst x.1.snd x.2.snd s))
    have hoff1 : offsets d0 (zcTables d0) 0 = offsets d (zcTables d) 0 :=
      offsets_with_phase2 d (zcTables d) 0
    have hoff2 : offsets d0 (gkrTables d0) (zcRounds d0) = offsets d (gkrTables d) (zcRounds d) :=
      offsets_with_phase2 d (gkrTables d) (zcRounds d)
    have hgoff : groupOffsets d0 K (gkrTables d0) 0 = groupOffsets d K (gkrTables d) 0 :=
      groupOffsets_with_phase2 d K (gkrTables d) 0
    have h1 := sim_mapZ (sh := sh) (fun (x : Nat × Nat) s => zcZ ι ch1 d pubC x.fst x.snd s)
        (fun (x : Nat × Nat) s => zcZ ι ch2 d pubC x.fst x.snd s)
        (fun (x : Nat × Nat) s' => sim_zcZ ι hsim d pubC x.fst x.snd s') (offsets d (zcTables d) 0) s2
    rw [hoff1, hoff2, hgoff, hzc_f, hinv_f, h1]
    cases mapZ (fun (x : Nat × Nat) s => zcZ ι ch1 d pubC x.fst x.snd s) (offsets d (zcTables d) 0) s2 with
    | error _ => rfl
    | ok v =>
      dsimp only [Except.map]
      have h2 := sim_mapZ (sh := sh) (fun (x : (Nat × Nat) × (Nat × Nat)) s =>
            invZ ι limb ch1 d pubC K alpha (powers beta (maxArity d)) x.1.fst x.1.snd x.2.snd s)
          (fun (x : (Nat × Nat) × (Nat × Nat)) s =>
            invZ ι limb ch2 d pubC K alpha (powers beta (maxArity d)) x.1.fst x.1.snd x.2.snd s)
          (fun (x : (Nat × Nat) × (Nat × Nat)) s' =>
            sim_invZ ι limb K hsim d pubC alpha (powers beta (maxArity d)) x.1.fst x.1.snd x.2.snd s')
          ((offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)) v.snd
      rw [h2]
      cases mapZ (fun (x : (Nat × Nat) × (Nat × Nat)) s =>
            invZ ι limb ch1 d pubC K alpha (powers beta (maxArity d)) x.1.fst x.1.snd x.2.snd s)
          ((offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)) v.snd with
      | error _ => rfl
      | ok v1 =>
        dsimp only [Except.map]
        cases hce : (evalTables d).isEmpty
        · have hce0 : (evalTables d0).isEmpty = false := hce
          rw [hce0]
          simp only [Bool.true_and, Bool.false_eq_true, ite_false]
          have hma : maxArity d0 = maxArity d := rfl
          have hzr : zcRounds d0 = zcRounds d := rfl
          have hir : invRounds d0 = invRounds d := rfl
          rw [hma, hzr, hir, channelZ_with_phase2 ι limb d K ch1,
            sim_channelZ ι limb K hsim d pubC alpha (powers beta (maxArity d)) (zcRounds d + invRounds d) v1.snd]
          cases channelZ ι limb ch1 d pubC K alpha (powers beta (maxArity d)) (zcRounds d + invRounds d) v1.snd <;> rfl
        · have hce0 : (evalTables d0).isEmpty = true := hce
          rw [hce0]
          simp only [Bool.true_and, ite_true]

private theorem satEval_with_phase2 (pub' C' : TableAssignment) :
    SatEval { d with secondPhase := none } pub' C' ↔ SatEval d pub' C' := by
  unfold SatEval
  constructor
  · rintro ⟨hs, hev⟩; exact ⟨(sat_with_phase2 d pub' C').mp hs, hev⟩
  · rintro ⟨hs, hev⟩; exact ⟨(sat_with_phase2 d pub' C').mpr hs, hev⟩

/-- **Soundness of a two-phase hiding-mode run against `SatEvalAt`.** For ANY validated descriptor
with a second phase (`d.secondPhase = some sp`, `validateEvalChecks d = .ok ()` — including
`p256_ecdsa_a_linked` and `p256_link_r3`), fixed first-phase committed columns `C1`, second-phase
columns `C2 c`, masks `Gc c`, and inverse limbs `Psi c` depending arbitrarily on the challenge `c`:
the runs of `verifyZk` on `1 + numChallengesZk d` challenges from `S` that accept with every claim
holding on `(phaseMerge d C1 (C2 c), Gc c, Psi c)` number at most
`zkErr d K / |S| + #{c ∈ S | SatEvalAt d pub pub2 C1 C2 c} / |S|`. -/
theorem piop_zk_sound_phase2 (hι : FpHom ι) (hval : validateDescriptor d = .ok ())
    (hvalEv : validateEvalChecks d = .ok ()) (sp : SecondPhase) (hsp : d.secondPhase = some sp)
    (hK : dzkOf (3 + max K 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup) :
    ((tuples S (numChallengesZk d + 1)).filter
        (RunGoodZk2 ι limb d pub C1 pub2 C2 Gc Psi P K)).length * S.length
      ≤ zkErr d K * S.length ^ (numChallengesZk d + 1)
        + (S.filter (fun c => checkSatEvalBool d (phaseMerge d pub (pub2 c)) (phaseMerge d C1 (C2 c)))).length
          * S.length ^ (numChallengesZk d + 1) := by
  let d0 : CanonicalDescriptor := { d with secondPhase := none }
  have hval0 : validateDescriptor d0 = .ok () := hval
  have hvalEv0 : validateEvalChecks d0 = .ok () := hvalEv
  have hsplit : ((tuples S (numChallengesZk d + 1)).filter
        (RunGoodZk2 ι limb d pub C1 pub2 C2 Gc Psi P K)).length
      = (S.map (fun c => ((tuples S (numChallengesZk d0)).filter
          (RunGoodZk ι limb d0 (phaseMerge d pub (pub2 c)) (phaseMerge d C1 (C2 c)) (Gc c) (Psi c)
            (fun pre k => P (c :: pre) k) K)).length)).sum := by
    show ((S.flatMap (fun r => (tuples S (numChallengesZk d)).map (fun rs => r :: rs))).filter _).length = _
    rw [length_filter_flatMap]
    congr 1
    apply List.map_congr_left
    intro c _
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro u _
    show RunGoodZk2 ι limb d pub C1 pub2 C2 Gc Psi P K (c :: u)
      = RunGoodZk ι limb d0 (phaseMerge d pub (pub2 c)) (phaseMerge d C1 (C2 c)) (Gc c) (Psi c)
          (fun pre k => P (c :: pre) k) K u
    unfold RunGoodZk2 RunGoodZk
    dsimp only
    rw [verifyZk_some_phase2_eq ι limb d pub pub2 P K sp hsp c u]
    rfl
  have hbound : ∀ c ∈ S,
      ((tuples S (numChallengesZk d0)).filter
          (RunGoodZk ι limb d0 (phaseMerge d pub (pub2 c)) (phaseMerge d C1 (C2 c)) (Gc c) (Psi c)
            (fun pre k => P (c :: pre) k) K)).length * S.length
        ≤ if checkSatEvalBool d (phaseMerge d pub (pub2 c)) (phaseMerge d C1 (C2 c)) then S.length ^ (numChallengesZk d0 + 1)
          else zkErr d0 K * S.length ^ numChallengesZk d0 := by
    intro c _
    cases hsatb : checkSatEvalBool d (phaseMerge d pub (pub2 c)) (phaseMerge d C1 (C2 c))
    · simp only [Bool.false_eq_true, ite_false]
      have hnsat : ¬ SatEval d0 (phaseMerge d pub (pub2 c)) (phaseMerge d C1 (C2 c)) := by
        intro h
        have h1 : SatEval d (phaseMerge d pub (pub2 c)) (phaseMerge d C1 (C2 c)) :=
          (satEval_with_phase2 d _ _).mp h
        have h2 := (checkSatEvalBool_iff hvalEv _ _).mpr h1
        rw [hsatb] at h2; cases h2
      exact piop_zk_sound ι limb d0 (phaseMerge d pub (pub2 c)) (phaseMerge d C1 (C2 c))
        (Gc c) (Psi c) (fun pre k => P (c :: pre) k) K hι hval0 hvalEv0 rfl hK S hS hnsat
    · simp only [ite_true, Nat.pow_succ]
      exact Nat.mul_le_mul_right _ (filter_tuples_le S _ (numChallengesZk d0))
  rw [hsplit, sum_map_mul_right]
  refine Nat.le_trans (sum_le_split S _ (fun c => checkSatEvalBool d (phaseMerge d pub (pub2 c)) (phaseMerge d C1 (C2 c))) _ _ hbound) ?_
  refine Nat.le_of_eq ?_
  show S.length * (zkErr d K * S.length ^ numChallengesZk d)
      + (S.filter (fun c => checkSatEvalBool d (phaseMerge d pub (pub2 c)) (phaseMerge d C1 (C2 c)))).length * S.length ^ (numChallengesZk d + 1)
    = zkErr d K * S.length ^ (numChallengesZk d + 1)
      + (S.filter (fun c => checkSatEvalBool d (phaseMerge d pub (pub2 c)) (phaseMerge d C1 (C2 c)))).length * S.length ^ (numChallengesZk d + 1)
  rw [Nat.pow_succ]
  ac_rfl

/-- **The knowledge form of `piop_zk_sound_phase2`.** If accepting runs exceed
`(zkErr d K + M) / |S|`, then strictly more than `M` challenges `c ∈ S` extend `C1` to a
satisfying `SatEvalAt d pub pub2 C1 C2 c` assignment (including all `evalChecks`). -/
theorem piop_zk_extract_phase2 (hι : FpHom ι) (hval : validateDescriptor d = .ok ())
    (hvalEv : validateEvalChecks d = .ok ()) (sp : SecondPhase) (hsp : d.secondPhase = some sp)
    (hK : dzkOf (3 + max K 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup) (M : Nat)
    (hmany : (zkErr d K + M) * S.length ^ (numChallengesZk d + 1)
      < ((tuples S (numChallengesZk d + 1)).filter
          (RunGoodZk2 ι limb d pub C1 pub2 C2 Gc Psi P K)).length * S.length) :
    M < (S.filter (fun c => checkSatEvalBool d (phaseMerge d pub (pub2 c)) (phaseMerge d C1 (C2 c)))).length := by
  have h := piop_zk_sound_phase2 ι limb d pub C1 pub2 C2 Gc Psi P K hι hval hvalEv sp hsp hK S hS
  refine Nat.lt_of_not_le (fun hle => Nat.not_le.mpr hmany (Nat.le_trans h ?_))
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _

/-- **Existential extraction form of `piop_zk_extract_phase2`.** If accepting runs exceed
`zkErr d K / |S|`, there exists a challenge `c ∈ S` at which `SatEvalAt d pub pub2 C1 C2 c` holds. -/
theorem piop_zk_extract_phase2_exists (hι : FpHom ι) (hval : validateDescriptor d = .ok ())
    (hvalEv : validateEvalChecks d = .ok ()) (sp : SecondPhase) (hsp : d.secondPhase = some sp)
    (hK : dzkOf (3 + max K 1) + 1 ≤ p61) (S : List F) (hS : S.Nodup)
    (hmany : zkErr d K * S.length ^ (numChallengesZk d + 1)
      < ((tuples S (numChallengesZk d + 1)).filter
          (RunGoodZk2 ι limb d pub C1 pub2 C2 Gc Psi P K)).length * S.length) :
    ∃ c ∈ S, SatEvalAt d pub pub2 C1 C2 c := by
  have hpos := piop_zk_extract_phase2 ι limb d pub C1 pub2 C2 Gc Psi P K hι hval hvalEv sp hsp hK S hS 0
    (by simpa using hmany)
  cases hf : S.filter (fun c => checkSatEvalBool d (phaseMerge d pub (pub2 c)) (phaseMerge d C1 (C2 c))) with
  | nil => rw [hf] at hpos; simp at hpos
  | cons c rest =>
    have hmem : c ∈ S.filter (fun c => checkSatEvalBool d (phaseMerge d pub (pub2 c)) (phaseMerge d C1 (C2 c))) := by
      rw [hf]; exact List.mem_cons_self
    obtain ⟨hcS, hcb⟩ := List.mem_filter.mp hmem
    exact ⟨c, hcS, (checkSatEvalBool_phase2_iff hvalEv pub C1 pub2 C2 c).mp hcb⟩

end ZkPhase2

/-! ## 6. Axiom audit -/

/-- info: 'Dsig.Piop.ZkSound.piop_zk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms piop_zk_sound

/-- info: 'Dsig.Piop.ZkSound.piop_zk_extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms piop_zk_extract

/-- info: 'Dsig.Piop.ZkSound.piop_zk_sound_phase2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms piop_zk_sound_phase2

/-- info: 'Dsig.Piop.ZkSound.piop_zk_extract_phase2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms piop_zk_extract_phase2

/-- info: 'Dsig.Piop.ZkSound.piop_zk_extract_phase2_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms piop_zk_extract_phase2_exists

end Dsig.Piop.ZkSound
