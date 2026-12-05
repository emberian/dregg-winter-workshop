/-
# `Dsig.Piop.PiopSound` — soundness of the PIOP verifier's zerochecks against `Sat`

The verifier is `Dsig.Piop.Verifier.verify` on the interactive channel: every prover message is
any function of the challenges drawn before it. The extracted witness is the committed columns
`C` (a `TableAssignment`, the type `Sat` takes); the verifier's output claims are evaluation
claims on them, and `ClaimsHold` says each holds on `C`'s multilinear extensions.

1. `expand`: a gate expression as a sum of monomials in its columns, with `evalF_expand` (the
   expansion evaluates to the expression under any column valuation) and `expand_deg`.
2. `zcTerms`: one table's zerocheck summand `eq(tau, x) · Σ_j gamma^j gate_j(x)` as sum-check
   terms: its cube sum is the batched gate table's extension at `tau` (`cubeSum_zcTerms`), and
   its value on the columns' extensions is what the verifier compares against
   (`evalMle_zcTerms`).
3. `zerocheck_sound`: on one table, if some gate is nonzero on some row of `C`, the zerocheck
   accepts with its claims holding on at most `(G - 1) + n + n · deg` of `|S|` choices of its
   `1 + 2n` challenges, for any prefix and any prover.
-/
import Dsig.Piop.PiopVerifier
import Dsig.Piop.TwistClosedForms
import Dsig.Piop.TwistZeroCheck
import Dsig.Piop.TwistEndToEnd

namespace Dsig.Piop.Verifier

open Dsig.Ir Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## 1. Gate expressions as sums of monomials -/

section Expand

variable {F : Type} [LawfulField F] (ι : Fp61 → F)

/-- A monomial: a coefficient and the names of its column factors. -/
abbrev Mono (F : Type) := F × List String

def monoMul (a b : List (Mono F)) : List (Mono F) :=
  a.flatMap (fun x => b.map (fun y => (mul x.1 y.1, x.2 ++ y.2)))

def monoScale (c : F) (a : List (Mono F)) : List (Mono F) := a.map (fun x => (mul c x.1, x.2))

def monoPow (a : List (Mono F)) : Nat → List (Mono F)
  | 0 => [(one, [])]
  | k + 1 => monoMul a (monoPow a k)

mutual
def expand : EmitExpr → List (Mono F)
  | .col n => [(one, [n])]
  | .const v => [(ι (Fp61.ofNat v), [])]
  | .add xs => expandAdd xs
  | .mul xs => expandMul xs
  | .sub a b => expand a ++ monoScale (neg one) (expand b)
  | .neg a => monoScale (neg one) (expand a)
  | .pow a k => monoPow (expand a) k

def expandAdd : List EmitExpr → List (Mono F)
  | [] => []
  | e :: es => expand e ++ expandAdd es

def expandMul : List EmitExpr → List (Mono F)
  | [] => [(one, [])]
  | e :: es => monoMul (expand e) (expandMul es)
end

def lprodF (xs : List F) : F := xs.foldr mul one

def evalMono (val : String → F) (m : Mono F) : F := mul m.1 (lprodF (m.2.map val))

def sumF (xs : List F) : F := xs.foldr add zero

def sumMono (val : String → F) (a : List (Mono F)) : F := sumF (a.map (evalMono val))

theorem sumF_append (xs ys : List F) : sumF (xs ++ ys) = add (sumF xs) (sumF ys) := by
  induction xs with
  | nil => exact (zero_add _).symm
  | cons x xs ih =>
    show add x (sumF (xs ++ ys)) = add (add x (sumF xs)) (sumF ys)
    rw [ih, add_assoc]

theorem lprodF_append (xs ys : List F) : lprodF (xs ++ ys) = mul (lprodF xs) (lprodF ys) := by
  induction xs with
  | nil => exact (one_mul _).symm
  | cons x xs ih =>
    show mul x (lprodF (xs ++ ys)) = mul (mul x (lprodF xs)) (lprodF ys)
    rw [ih, mul_assoc]

theorem sumMono_append (val : String → F) (a b : List (Mono F)) :
    sumMono val (a ++ b) = add (sumMono val a) (sumMono val b) := by
  unfold sumMono; rw [List.map_append, sumF_append]

theorem sumMono_scale (val : String → F) (c : F) (a : List (Mono F)) :
    sumMono val (monoScale c a) = mul c (sumMono val a) := by
  induction a with
  | nil => exact (mul_zero c).symm
  | cons x a ih =>
    show add (mul (mul c x.1) (lprodF (x.2.map val))) (sumMono val (monoScale c a))
      = mul c (add (mul x.1 (lprodF (x.2.map val))) (sumMono val a))
    rw [ih, left_distrib, mul_assoc]

theorem sumMono_map_mul (val : String → F) (x : Mono F) (b : List (Mono F)) :
    sumMono val (b.map (fun y => (mul x.1 y.1, x.2 ++ y.2))) = mul (evalMono val x) (sumMono val b) := by
  induction b with
  | nil => exact (mul_zero _).symm
  | cons y b ih =>
    show add (mul (mul x.1 y.1) (lprodF ((x.2 ++ y.2).map val))) (sumMono val (b.map _))
      = mul (mul x.1 (lprodF (x.2.map val))) (add (mul y.1 (lprodF (y.2.map val))) (sumMono val b))
    rw [ih, left_distrib, List.map_append, lprodF_append]
    congr 1
    rw [mul_assoc, mul_assoc, ← mul_assoc y.1, mul_comm y.1 (lprodF (x.2.map val)), mul_assoc]

theorem sumMono_mul (val : String → F) (a b : List (Mono F)) :
    sumMono val (monoMul a b) = mul (sumMono val a) (sumMono val b) := by
  induction a with
  | nil => exact (zero_mul _).symm
  | cons x a ih =>
    show sumMono val (b.map _ ++ monoMul a b) = mul (add (evalMono val x) (sumMono val a)) _
    rw [sumMono_append, sumMono_map_mul, ih, right_distrib]

theorem sumMono_one (val : String → F) : sumMono val [(one, [])] = one := by
  show add (mul one one) zero = one
  rw [add_zero, one_mul]

theorem sumMono_pow (val : String → F) (a : List (Mono F)) :
    ∀ k, sumMono val (monoPow a k) = ringPow (sumMono val a) k
  | 0 => sumMono_one val
  | k + 1 => by
    show sumMono val (monoMul a (monoPow a k)) = mul _ _
    rw [sumMono_mul, sumMono_pow val a k]

theorem neg_one_mul' (x : F) : mul (neg one) x = neg x := by rw [neg_mul, one_mul]

mutual
/-- **The expansion evaluates to the expression**, under any valuation of the columns. -/
theorem evalF_expand (val : String → F) : ∀ e : EmitExpr, evalF ι val e = sumMono val (expand ι e)
  | .col n => by
    show val n = add (mul one (mul (val n) one)) zero
    rw [add_zero, one_mul, mul_one]
  | .const v => by
    show ι (Fp61.ofNat v) = add (mul (ι (Fp61.ofNat v)) one) zero
    rw [add_zero, mul_one]
  | .add xs => evalF_expandAdd val xs
  | .mul xs => evalF_expandMul val xs
  | .sub a b => by
    show sub (evalF ι val a) (evalF ι val b) = sumMono val (expand ι a ++ monoScale (neg one) (expand ι b))
    rw [sumMono_append, sumMono_scale, ← evalF_expand val a, ← evalF_expand val b, neg_one_mul',
      sub_eq_add_neg]
  | .neg a => by
    show neg (evalF ι val a) = sumMono val (monoScale (neg one) (expand ι a))
    rw [sumMono_scale, ← evalF_expand val a, neg_one_mul']
  | .pow a k => by
    show ringPow (evalF ι val a) k = sumMono val (monoPow (expand ι a) k)
    rw [sumMono_pow, ← evalF_expand val a]

theorem evalF_expandAdd (val : String → F) :
    ∀ xs : List EmitExpr, evalFAdd ι val xs = sumMono val (expandAdd ι xs)
  | [] => rfl
  | e :: es => by
    show add (evalF ι val e) (evalFAdd ι val es) = sumMono val (expand ι e ++ expandAdd ι es)
    rw [sumMono_append, evalF_expand val e, evalF_expandAdd val es]

theorem evalF_expandMul (val : String → F) :
    ∀ xs : List EmitExpr, evalFMul ι val xs = sumMono val (expandMul ι xs)
  | [] => (sumMono_one val).symm
  | e :: es => by
    show mul (evalF ι val e) (evalFMul ι val es) = sumMono val (monoMul (expand ι e) (expandMul ι es))
    rw [sumMono_mul, evalF_expand val e, evalF_expandMul val es]
end

theorem monoMul_deg {a b : List (Mono F)} {da db : Nat} (ha : ∀ m ∈ a, m.2.length ≤ da)
    (hb : ∀ m ∈ b, m.2.length ≤ db) : ∀ m ∈ monoMul a b, m.2.length ≤ da + db := by
  intro m hm
  simp only [monoMul, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨x, hx, y, hy, rfl⟩ := hm
  simp only [List.length_append]
  exact Nat.add_le_add (ha x hx) (hb y hy)

theorem monoPow_deg {a : List (Mono F)} {da : Nat} (ha : ∀ m ∈ a, m.2.length ≤ da) :
    ∀ k, ∀ m ∈ monoPow a k, m.2.length ≤ da * k
  | 0 => by intro m hm; simp only [monoPow, List.mem_singleton] at hm; subst hm; simp
  | k + 1 => by
    intro m hm
    have := monoMul_deg ha (monoPow_deg ha k) m hm
    rw [Nat.mul_succ, Nat.add_comm]; exact this

theorem monoScale_deg {a : List (Mono F)} {da : Nat} (c : F) (ha : ∀ m ∈ a, m.2.length ≤ da) :
    ∀ m ∈ monoScale c a, m.2.length ≤ da := by
  intro m hm
  simp only [monoScale, List.mem_map] at hm
  obtain ⟨x, hx, rfl⟩ := hm
  exact ha x hx

mutual
/-- Every monomial of the expansion has at most `exprDegree e` factors. -/
theorem expand_deg : ∀ e : EmitExpr, ∀ m ∈ expand ι e, m.2.length ≤ exprDegree e
  | .col n => by intro m hm; simp only [expand, List.mem_singleton] at hm; subst hm; simp [exprDegree]
  | .const v => by intro m hm; simp only [expand, List.mem_singleton] at hm; subst hm; simp [exprDegree]
  | .add xs => by intro m hm; exact expandAdd_deg xs m hm
  | .mul xs => by intro m hm; exact expandMul_deg xs m hm
  | .sub a b => by
    intro m hm
    simp only [expand, List.mem_append] at hm
    show m.2.length ≤ max (exprDegree a) (exprDegree b)
    rcases hm with hm | hm
    · exact Nat.le_trans (expand_deg a m hm) (Nat.le_max_left _ _)
    · exact Nat.le_trans (monoScale_deg _ (expand_deg b) m hm) (Nat.le_max_right _ _)
  | .neg a => by intro m hm; exact monoScale_deg _ (expand_deg a) m hm
  | .pow a k => by intro m hm; exact monoPow_deg (expand_deg a) k m hm

theorem expandAdd_deg : ∀ xs : List EmitExpr, ∀ m ∈ expandAdd ι xs, m.2.length ≤ exprMaxDegree xs
  | [] => by intro m hm; simp [expandAdd] at hm
  | e :: es => by
    intro m hm
    simp only [expandAdd, List.mem_append] at hm
    show m.2.length ≤ max (exprDegree e) (exprMaxDegree es)
    rcases hm with hm | hm
    · exact Nat.le_trans (expand_deg e m hm) (Nat.le_max_left _ _)
    · exact Nat.le_trans (expandAdd_deg es m hm) (Nat.le_max_right _ _)

theorem expandMul_deg : ∀ xs : List EmitExpr, ∀ m ∈ expandMul ι xs, m.2.length ≤ exprSumDegree xs
  | [] => by intro m hm; simp only [expandMul, List.mem_singleton] at hm; subst hm; simp [exprSumDegree]
  | e :: es => by
    intro m hm
    exact monoMul_deg (expand_deg e) (expandMul_deg es) m hm
end

end Expand

/-! ## 2. The zerocheck summand as sum-check terms -/

section ZcTerms

variable {F : Type} [LawfulField F] (ι : Fp61 → F)

/-- A sum-check summand valued by `V` on factor tables: `Σ_t c_t · Π_f V f.tab`. -/
def evalTermsV (V : (Nat → F) → F) : List (Twist.Term F) → F
  | [] => zero
  | t :: ts => add (mul t.1 (lprodF (t.2.map (fun f => V f.tab)))) (evalTermsV V ts)

theorem prodAt_eq (x : Nat) : ∀ fs : List (Factor F), prodAt fs x = lprodF (fs.map (fun f => f.tab x))
  | [] => rfl
  | f :: fs => by show mul _ (prodAt fs x) = mul _ _; rw [prodAt_eq x fs]; rfl

theorem prodMle_eq (rs : List F) : ∀ fs : List (Factor F),
    prodMle fs rs = lprodF (fs.map (fun f => mle f.tab rs))
  | [] => rfl
  | f :: fs => by show mul _ (prodMle fs rs) = mul _ _; rw [prodMle_eq rs fs]; rfl

theorem evalTerms_eq (x : Nat) : ∀ ts : List (Twist.Term F), evalTerms ts x = evalTermsV (fun v => v x) ts
  | [] => rfl
  | t :: ts => by
    show add (mul t.1 (prodAt t.2 x)) (evalTerms ts x) = _
    rw [prodAt_eq, evalTerms_eq x ts]; rfl

theorem evalMle_eq (rs : List F) : ∀ ts : List (Twist.Term F), evalMle ts rs = evalTermsV (fun v => mle v rs) ts
  | [] => rfl
  | t :: ts => by
    show add (mul t.1 (prodMle t.2 rs)) (evalMle ts rs) = _
    rw [prodMle_eq, evalMle_eq rs ts]; rfl

theorem evalTermsV_append (V : (Nat → F) → F) (a b : List (Twist.Term F)) :
    evalTermsV V (a ++ b) = add (evalTermsV V a) (evalTermsV V b) := by
  induction a with
  | nil => exact (zero_add _).symm
  | cons t a ih => show add _ (evalTermsV V (a ++ b)) = add (add _ (evalTermsV V a)) _; rw [ih, add_assoc]

/-- The terms of one gate monomial list, scaled by `p` and multiplied by the factor `e`. -/
def monoTerms (e : Nat → F) (tab : String → Nat → F) (p : F) (ms : List (Mono F)) : List (Twist.Term F) :=
  ms.map (fun m => (mul p m.1, Factor.full e :: m.2.map (fun n => Factor.full (tab n))))

theorem evalTermsV_monoTerms (V : (Nat → F) → F) (e : Nat → F) (tab : String → Nat → F) (p : F) :
    ∀ ms : List (Mono F), evalTermsV V (monoTerms e tab p ms)
      = mul (V e) (mul p (sumMono (fun n => V (tab n)) ms))
  | [] => by show zero = mul _ (mul p zero); rw [mul_zero, mul_zero]
  | m :: ms => by
    show add (mul (mul p m.1) (mul (V e) (lprodF ((m.2.map (fun n => Factor.full (tab n))).map
        (fun f => V f.tab))))) (evalTermsV V (monoTerms e tab p ms))
      = mul (V e) (mul p (add (mul m.1 (lprodF (m.2.map (fun n => V (tab n))))) (sumMono _ ms)))
    rw [evalTermsV_monoTerms V e tab p ms, List.map_map]
    have hf : ((fun f : Factor F => V f.tab) ∘ fun n => Factor.full (tab n)) = fun n => V (tab n) := rfl
    rw [hf, left_distrib, left_distrib]
    congr 1
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_comm (mul p m.1) (V e), mul_assoc (V e) p]

/-- **The zerocheck summand** `eq(tau, x) · Σ_j gamma^j gate_j(cols(x))` as terms. -/
def zcTerms (e : Nat → F) (tab : String → Nat → F) (gs : List EmitPolyGate) (gp : List F) :
    List (Twist.Term F) :=
  (gs.zip gp).flatMap (fun (g, p) => monoTerms e tab p (expand ι g.expr))

theorem evalTermsV_zcTerms (V : (Nat → F) → F) (e : Nat → F) (tab : String → Nat → F) :
    ∀ (gs : List EmitPolyGate) (gp : List F),
      evalTermsV V (zcTerms ι e tab gs gp) = mul (V e) (gateComb ι gs gp (fun n => V (tab n)))
  | [], _ => (mul_zero _).symm
  | _ :: _, [] => (mul_zero _).symm
  | g :: gs, p :: gp => by
    show evalTermsV V (monoTerms e tab p (expand ι g.expr) ++ zcTerms ι e tab gs gp)
      = mul (V e) (add (mul p (evalF ι (fun n => V (tab n)) g.expr)) (gateComb ι gs gp _))
    rw [evalTermsV_append, evalTermsV_monoTerms, evalTermsV_zcTerms V e tab gs gp, left_distrib,
      evalF_expand]

theorem zcTerms_valid (e : Nat → F) (tab : String → Nat → F) (gs : List EmitPolyGate) (gp : List F) :
    TermsValid (zcTerms ι e tab gs gp) := by
  intro t ht f hf
  simp only [zcTerms, monoTerms, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨_, _, m, _, rfl⟩ := ht
  simp only [List.mem_cons, List.mem_map] at hf
  rcases hf with rfl | ⟨n, _, rfl⟩ <;> exact Factor.full_valid _

theorem zcTerms_deg (e : Nat → F) (tab : String → Nat → F) (gs : List EmitPolyGate) (gp : List F)
    (deg : Nat) (hdeg : ∀ g ∈ gs, exprDegree g.expr + 1 ≤ deg) :
    ∀ t ∈ zcTerms ι e tab gs gp, ∀ i, termDeg t i ≤ deg := by
  intro t ht i
  simp only [zcTerms, monoTerms, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨⟨g, p⟩, hgp, m, hm, rfl⟩ := ht
  have hg : g ∈ gs := (List.of_mem_zip hgp).1
  have hlen := expand_deg ι g.expr m hm
  have hfil : ((Factor.full e :: m.2.map (fun n => Factor.full (tab n))).filter
      (fun f => f.dep i)).length ≤ m.2.length + 1 := by
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    simp
  exact Nat.le_trans hfil (Nat.le_trans (Nat.add_le_add_right hlen 1) (hdeg g hg))

/-- The batched gate table `G(x) = Σ_j gamma^j gate_j(cols(x))`. -/
def gTab (tab : String → Nat → F) (gs : List EmitPolyGate) (gp : List F) : Nat → F :=
  fun x => gateComb ι gs gp (fun n => tab n x)

/-- **The zerocheck's true sum** is the batched gate table's extension at `tau`. -/
theorem cubeSum_zcTerms (tau : List F) (tab : String → Nat → F) (gs : List EmitPolyGate)
    (gp : List F) :
    cubeSum (zcTerms ι (eqTab tau) tab gs gp) tau.length = mle (gTab ι tab gs gp) tau := by
  rw [← sum_eq_mul_eq_mle]
  unfold cubeSum
  congr 1
  funext x
  rw [evalTerms_eq, evalTermsV_zcTerms]
  rfl

/-- **The value the verifier compares against**: the terms on the columns' extensions. -/
theorem evalMle_zcTerms (tau rs : List F) (h : tau.length = rs.length) (tab : String → Nat → F)
    (gs : List EmitPolyGate) (gp : List F) :
    evalMle (zcTerms ι (eqTab tau) tab gs gp) rs
      = mul (eqPoints tau rs) (gateComb ι gs gp (fun n => mle (tab n) rs)) := by
  rw [evalMle_eq, evalTermsV_zcTerms, mle_eqTab tau rs h]

end ZcTerms

/-! ## 3. The interactive channel, phase by phase -/

section Interactive

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (P : List F → Nat → List F)

theorem interactive_recv (s : ISt F) (l : List UInt8) (n : Nat) :
    (interactive P).recv s l n = if (P s.pre s.k).length = n
      then .ok (P s.pre s.k, { s with k := s.k + 1 }) else .error (.parse "length") := rfl

theorem interactive_draw (pre : List F) (r : F) (rs : List F) (k : Nat) :
    (interactive P).draw ⟨pre, r :: rs, k⟩ = .ok (r, ⟨pre ++ [r], rs, k⟩) := rfl

/-- **A sum-check on the interactive channel is `scRunRust`** against the prover strategy
`pref ↦ P (pre ++ pref) (k + |pref|)`. -/
theorem sumcheckV_interactive (deg : Nat) (hd : 0 < deg) (pre0 rest : List F) (k0 : Nat) :
    ∀ (rs pref : List F) (c : F),
      sumcheckV ι (interactive P) deg rs.length c pref ⟨pre0 ++ pref, rs ++ rest, k0 + pref.length⟩
        = match scRunRust (node ι) (fun q => P (pre0 ++ q) (k0 + q.length)) (fun _ => deg) pref c rs with
          | some c' => .ok ((pref ++ rs, c'), ⟨pre0 ++ pref ++ rs, rest, k0 + pref.length + rs.length⟩)
          | none => .error (.parse "length")
  | [], pref, c => by simp [sumcheckV, scRunRust]
  | r :: rs, pref, c => by
    have ih := sumcheckV_interactive deg hd pre0 rest k0 rs (pref ++ [r])
    simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
      List.singleton_append] at ih
    by_cases hlen : (P (pre0 ++ pref) (k0 + pref.length)).length = deg
    · have hsc : scRunRust (node ι) (fun q => P (pre0 ++ q) (k0 + q.length)) (fun _ => deg) pref c
          (r :: rs) = scRunRust (node ι) (fun q => P (pre0 ++ q) (k0 + q.length)) (fun _ => deg)
            (pref ++ [r]) (nodeNextRust (node ι) c (P (pre0 ++ pref) (k0 + pref.length)) r) rs := by
        simp only [scRunRust, hlen, hd, and_self, ite_true]
      rw [hsc]
      have e1 : k0 + (pref.length + 1) = k0 + pref.length + 1 := by omega
      rw [e1] at ih
      simp only [List.length_cons, sumcheckV, interactive_recv, hlen, ite_true, bind, Except.bind,
        List.cons_append, interactive_draw]
      rw [show pre0 ++ pref ++ [r] = pre0 ++ (pref ++ [r]) by simp, ih]
      cases scRunRust (node ι) (fun q => P (pre0 ++ q) (k0 + q.length)) (fun _ => deg) (pref ++ [r])
          (nodeNextRust (node ι) c (P (pre0 ++ pref) (k0 + pref.length)) r) rs with
      | none => rfl
      | some c' =>
        simp only [List.append_assoc, List.singleton_append, List.length_cons]
        congr 3
        omega
    · have hsc : scRunRust (node ι) (fun q => P (pre0 ++ q) (k0 + q.length)) (fun _ => deg) pref c
          (r :: rs) = none := by
        simp only [scRunRust, hlen, false_and, ite_false]
      rw [hsc]
      simp only [List.length_cons, sumcheckV, interactive_recv, hlen, ite_false, bind, Except.bind]

theorem sumcheckV_interactive0 (deg : Nat) (hd : 0 < deg) (pre0 rest : List F) (k0 : Nat)
    (rs : List F) (c : F) :
    sumcheckV ι (interactive P) deg rs.length c [] ⟨pre0, rs ++ rest, k0⟩
      = match scRunRust (node ι) (fun q => P (pre0 ++ q) (k0 + q.length)) (fun _ => deg) [] c rs with
        | some c' => .ok ((rs, c'), ⟨pre0 ++ rs, rest, k0 + rs.length⟩)
        | none => .error (.parse "length") := by
  have h := sumcheckV_interactive ι P deg hd pre0 rest k0 rs [] c
  simpa using h

theorem drawN_interactive (rest : List F) :
    ∀ (tau pre : List F) (k : Nat),
      zerocheckV.drawN (interactive P) tau.length ⟨pre, tau ++ rest, k⟩ = .ok (tau, ⟨pre ++ tau, rest, k⟩)
  | [], pre, k => by simp [zerocheckV.drawN]
  | r :: tau, pre, k => by
    simp only [List.length_cons, zerocheckV.drawN, List.cons_append, interactive_draw, bind,
      Except.bind]
    rw [drawN_interactive rest tau (pre ++ [r]) k]
    simp

end Interactive

/-! ## 4. One table's zerocheck -/

section Zerocheck

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F)

/-- The true table of column `c` of table `ti`: committed and deferred columns from the
extracted witness `C`, public ones from `pub`, preprocessed ones from the descriptor. -/
def colTab (d : CanonicalDescriptor) (pub C : TableAssignment) (deferred : List (Nat × Nat))
    (ti c : Nat) : Nat → F :=
  let t := d.tables.getD ti ⟨"", 0, []⟩
  match t.columns[c]? with
  | some (.committed nm) => fun j => ι (C t.name nm j)
  | some (.pubCol nm) =>
    if deferred.contains (ti, c) then fun j => ι (C t.name nm j) else fun j => ι (pub t.name nm j)
  | some col => fixedTable ι pub t col
  | none => fun _ => zero

/-- Every claim holds on the true columns' multilinear extensions. Acceptance alone is not
bounded (`falsifier_zerocheck_claims`): the soundness statements count runs that accept and whose
claims hold, and `ClaimsHold` is discharged by the commitment scheme. -/
def ClaimsOk (d : CanonicalDescriptor) (pub C : TableAssignment) (deferred : List (Nat × Nat))
    (cls : List (Claim F)) : Prop :=
  ∀ cl ∈ cls, cl.value = mle (colTab ι d pub C deferred cl.table cl.column) cl.point

instance (d : CanonicalDescriptor) (pub C : TableAssignment) (deferred : List (Nat × Nat))
    (cls : List (Claim F)) : Decidable (ClaimsOk ι d pub C deferred cls) := by
  unfold ClaimsOk; exact inferInstance

mutual
theorem evalF_congr (env₁ env₂ : String → F) :
    ∀ e : EmitExpr, (∀ n ∈ exprNames e, env₁ n = env₂ n) → evalF ι env₁ e = evalF ι env₂ e
  | .col n, h => h n (by simp [exprNames])
  | .const _, _ => rfl
  | .add xs, h => evalFAdd_congr env₁ env₂ xs h
  | .mul xs, h => evalFMul_congr env₁ env₂ xs h
  | .sub a b, h => by
    show sub _ _ = sub _ _
    rw [evalF_congr env₁ env₂ a (fun n hn => h n (by simp [exprNames, hn])),
      evalF_congr env₁ env₂ b (fun n hn => h n (by simp [exprNames, hn]))]
  | .neg a, h => by
    show neg _ = neg _
    rw [evalF_congr env₁ env₂ a h]
  | .pow a k, h => by
    show ringPow _ k = ringPow _ k
    rw [evalF_congr env₁ env₂ a h]

theorem evalFAdd_congr (env₁ env₂ : String → F) :
    ∀ xs : List EmitExpr, (∀ n ∈ exprListNames xs, env₁ n = env₂ n) → evalFAdd ι env₁ xs = evalFAdd ι env₂ xs
  | [], _ => rfl
  | e :: es, h => by
    show add _ _ = add _ _
    rw [evalF_congr env₁ env₂ e (fun n hn => h n (by simp [exprListNames, hn])),
      evalFAdd_congr env₁ env₂ es (fun n hn => h n (by simp [exprListNames, hn]))]

theorem evalFMul_congr (env₁ env₂ : String → F) :
    ∀ xs : List EmitExpr, (∀ n ∈ exprListNames xs, env₁ n = env₂ n) → evalFMul ι env₁ xs = evalFMul ι env₂ xs
  | [], _ => rfl
  | e :: es, h => by
    show mul _ _ = mul _ _
    rw [evalF_congr env₁ env₂ e (fun n hn => h n (by simp [exprListNames, hn])),
      evalFMul_congr env₁ env₂ es (fun n hn => h n (by simp [exprListNames, hn]))]
end

theorem gateComb_congr (env₁ env₂ : String → F) :
    ∀ (gs : List EmitPolyGate) (gp : List F), (∀ g ∈ gs, ∀ n ∈ exprNames g.expr, env₁ n = env₂ n) →
      gateComb ι gs gp env₁ = gateComb ι gs gp env₂
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | g :: gs, p :: gp, h => by
    show add (mul p (evalF ι env₁ g.expr)) (gateComb ι gs gp env₁)
      = add (mul p (evalF ι env₂ g.expr)) (gateComb ι gs gp env₂)
    rw [evalF_congr ι env₁ env₂ g.expr (h g (List.mem_cons_self ..)),
      gateComb_congr env₁ env₂ gs gp (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]

/-- `read_evals` on the interactive channel: on success the values are the received ones on
sent columns and the fixed extensions elsewhere, and if the claims hold every value in `refs`
(and every index past the table's columns) is the true column's extension. -/
theorem readEvals_true (d : CanonicalDescriptor) (pub C : TableAssignment) (deferred : List (Nat × Nat))
    (P : List F → Nat → List F) (ti : Nat) (refs : List Nat) (pt : List F) (s s' : ISt F)
    (value : Nat → F) (cls : List (Claim F))
    (h : readEvals ι (interactive P) d pub deferred ti refs pt s = .ok ((value, cls), s'))
    (hcl : ClaimsOk ι d pub C deferred cls) (c : Nat)
    (hc : c ∈ refs ∨ (d.tables.getD ti ⟨"", 0, []⟩).columns.length ≤ c) :
    value c = mle (colTab ι d pub C deferred ti c) pt ∧ s' = ⟨s.pre, s.rest, s.k + 1⟩ := by
  unfold readEvals at h
  simp only [interactive_recv] at h
  by_cases hl : (P s.pre s.k).length
      = (refs.filter (fun c => isSent (d.tables.getD ti ⟨"", 0, []⟩) deferred ti c)).length
  · simp only [hl, ite_true, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨hv, hcls⟩, hs'⟩ := h
    refine ⟨?_, hs'.symm⟩
    subst hv
    dsimp only
    unfold colTab
    generalize ht : d.tables.getD ti ⟨"", 0, []⟩ = t at *
    by_cases hsent : isSent t deferred ti c = true
    · rw [ite_eq_left hsent]
      have hin : c ∈ refs := by
        rcases hc with hc | hc
        · exact hc
        · exfalso
          have : t.columns[c]? = none := List.getElem?_eq_none hc
          simp [isSent, this] at hsent
      have hmem : (⟨ti, c, pt, (P s.pre s.k).getD
          ((refs.filter (fun c => isSent t deferred ti c)).idxOf c) zero⟩ : Claim F) ∈ cls := by
        rw [← hcls]
        exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hin, hsent⟩, rfl⟩
      have := hcl _ hmem
      unfold colTab at this
      rw [ht] at this
      exact this
    · rw [ite_eq_right hsent]
      congr 1
      cases hcol : t.columns[c]? with
      | none =>
        simp only [List.getD_eq_getElem?_getD, hcol, Option.getD_none]
        rfl
      | some col =>
        simp only [List.getD_eq_getElem?_getD, hcol, Option.getD_some]
        cases col with
        | committed nm => simp [isSent, hcol] at hsent
        | pubCol nm =>
          have hdef : deferred.contains (ti, c) = false := by simpa [isSent, hcol] using hsent
          simp only [hdef]
          rfl
        | preprocessedIndex nm => rfl
        | preprocessedValues nm vs => rfl
  · simp only [hl, ite_false, bind, Except.bind] at h
    cases h

theorem eqPt_eq : ∀ (a b : List F), eqPt a b = eqPoints a b
  | _ :: as, _ :: bs => by show mul _ (eqPt as bs) = mul _ (eqPoints as bs); rw [eqPt_eq as bs]; rfl
  | [], _ => rfl
  | _ :: _, [] => rfl

variable (d : CanonicalDescriptor) (pub C : TableAssignment) (deferred : List (Nat × Nat))
  (P : List F → Nat → List F) (ti : Nat)

/-- The zerocheck table's gates, their degree bound, and the true column tables by name. -/
abbrev zcTable : EmitTable := d.tables.getD ti ⟨"", 0, []⟩
abbrev zcDeg : Nat := ((gatesOf d ti).map (fun g => exprDegree g.expr)).foldr max 0 + 1
abbrev zcTab : String → Nat → F := fun nm => colTab ι d pub C deferred ti (colIdx (zcTable d ti) nm)

/-- The zerocheck of table `ti` run from challenges `pre0` and message count `k0` on the
challenges `u ++ more` accepts and its claims hold on `C`. -/
def ZcGood (pre0 : List F) (k0 : Nat) (more : List F) (u : List F) : Bool :=
  match zerocheckV ι (interactive P) d pub deferred ti ⟨pre0, u ++ more, k0⟩ with
  | .ok (cls, _) => decide (ClaimsOk ι d pub C deferred cls)
  | .error _ => false

theorem zcGood_sumcheck (pre0 : List F) (k0 : Nat) (more : List F) (g : F) (tau rs : List F)
    (htau : tau.length = (zcTable d ti).logRows) (hrs : rs.length = (zcTable d ti).logRows)
    (h : ZcGood ι d pub C deferred P ti pre0 k0 more (g :: (tau ++ rs)) = true) :
    scRunRust (node ι) (fun q => P (pre0 ++ [g] ++ tau ++ q) (k0 + q.length)) (fun _ => zcDeg d ti) []
        zero rs
      = some (evalMle (zcTerms ι (eqTab tau) (zcTab ι d pub C deferred ti) (gatesOf d ti)
          (powers g (gatesOf d ti).length)) rs) := by
  unfold ZcGood zerocheckV at h
  simp only [List.cons_append, interactive_draw, bind, Except.bind] at h
  rw [← htau, List.append_assoc, drawN_interactive] at h
  simp only at h
  rw [htau, ← hrs, sumcheckV_interactive0 ι P _ (Nat.succ_pos _)] at h
  show _ = some _
  cases hsc : scRunRust (node ι) (fun q => P (pre0 ++ [g] ++ tau ++ q) (k0 + q.length))
      (fun _ => zcDeg d ti) [] zero rs with
  | none => rw [hsc] at h; simp at h
  | some c' =>
    rw [hsc] at h
    simp only at h
    generalize hre : readEvals ι (interactive P) d pub deferred ti _ rs _ = re at h
    rcases re with e | ⟨⟨value, cls⟩, s'⟩
    · simp at h
    · simp only at h
      by_cases hchk : c' = mul (eqPt tau rs) (gateComb ι (gatesOf d ti)
          (powers g (gatesOf d ti).length) (envOf (d.tables.getD ti ⟨"", 0, []⟩) value))
      · rw [ite_eq_left hchk] at h
        have hcl : ClaimsOk ι d pub C deferred cls := of_decide_eq_true h
        rw [hchk, evalMle_zcTerms ι tau rs (by rw [htau, hrs]), eqPt_eq]
        congr 2
        apply gateComb_congr
        intro gt hgt nm hnm
        show value (colIdx _ nm) = _
        apply (readEvals_true ι d pub C deferred P ti _ rs _ s' value cls hre hcl _ _).1
        by_cases hlt : colIdx (d.tables.getD ti ⟨"", 0, []⟩) nm
            < (d.tables.getD ti ⟨"", 0, []⟩).columns.length
        · left
          simp only [refsOf, List.mem_filter, List.mem_range, hlt, true_and, List.contains_iff_mem,
            List.mem_map, decide_eq_true_eq]
          exact ⟨nm, List.mem_flatMap.mpr ⟨gt, hgt, hnm⟩, rfl⟩
        · right; omega
      · rw [ite_eq_right hchk] at h
        simp at h

theorem gateComb_map_mul (env : String → F) (x : F) :
    ∀ (gs : List EmitPolyGate) (gp : List F),
      gateComb ι gs (gp.map (mul x)) env = mul x (gateComb ι gs gp env)
  | [], _ => (mul_zero x).symm
  | _ :: _, [] => (mul_zero x).symm
  | g :: gs, p :: gp => by
    show add (mul (mul x p) (evalF ι env g.expr)) (gateComb ι gs (gp.map (mul x)) env)
      = mul x (add (mul p (evalF ι env g.expr)) (gateComb ι gs gp env))
    rw [gateComb_map_mul env x gs gp, left_distrib, mul_assoc]

/-- The batched gate value is a polynomial in `gamma` whose coefficients are the gates' values. -/
theorem gateComb_powers (env : String → F) (x : F) : ∀ gs : List EmitPolyGate,
    gateComb ι gs (powers x gs.length) env
      = UniPoly.evalCoeffs (gs.map (fun g => evalF ι env g.expr)) x
  | [] => rfl
  | g :: gs => by
    show add (mul one (evalF ι env g.expr)) (gateComb ι gs ((powers x gs.length).map (mul x)) env)
      = add (evalF ι env g.expr) (mul x _)
    rw [one_mul, gateComb_map_mul, gateComb_powers env x gs]

/-- `0`, `1` and injectivity: what the sum-check nodes and the extension need of `ι`. -/
structure NodeEmb (ι : Fp61 → F) : Prop where
  map_zero : ι (Fp61.ofNat 0) = zero
  map_one : ι (Fp61.ofNat 1) = one
  inj : ∀ a b, ι a = ι b → a = b

theorem nodesDistinct_of_emb (hι : NodeEmb ι) (m : Nat) (hm : m ≤ p61) :
    NodesDistinct (node ι) m := by
  intro i j hi hj h
  have := congrArg Fp61.val (hι.inj _ _ h)
  simp only [Fp61.ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hm),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hj hm)] at this
  exact this

theorem tuples_cons_of_mem {α : Type} (S : List α) (n : Nat) (p : List α)
    (hp : p ∈ tuples S (n + 1)) : ∃ g τ, p = g :: τ ∧ τ ∈ tuples S n := by
  simp only [tuples, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨g, _, τ, hτ, rfl⟩ := hp
  exact ⟨g, τ, rfl, hτ⟩

theorem le_foldr_max {α : Type} (f : α → Nat) : ∀ (l : List α) (a : α), a ∈ l →
    f a ≤ (l.map f).foldr max 0
  | [], _, h => by cases h
  | b :: l, a, h => by
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max f l a h) (Nat.le_max_right _ _)

/-- **Zerocheck soundness.** If some gate of table `ti` is nonzero on some row of the true
columns, then for any prover and any prefix, the zerocheck's `1 + 2n` challenges
`(gamma, tau, sum-check rounds)` on which it accepts with its claims holding on `C` number at
most `(G - 1) + n + n · deg` in `|S|`: `G - 1` from `gamma` (the batched row value is a nonzero
polynomial of degree `G - 1`), `n` from `tau` (multilinear Schwartz-Zippel on the batched gate
table), `n · deg` from the sum-check against the false claim `0`. -/
theorem zerocheck_sound (hι : NodeEmb ι) (S : List F) (hS : S.Nodup) (pre0 : List F) (k0 : Nat)
    (more : List F) (hdeg : zcDeg d ti + 1 ≤ p61)
    (hbad : ∃ g ∈ gatesOf d ti, ∃ x, x < 2 ^ (zcTable d ti).logRows ∧
      evalF ι (fun nm => zcTab ι d pub C deferred ti nm x) g.expr ≠ zero) :
    ((tuples S (1 + (zcTable d ti).logRows + (zcTable d ti).logRows)).filter
        (ZcGood ι d pub C deferred P ti pre0 k0 more)).length * S.length
      ≤ ((gatesOf d ti).length - 1 + (zcTable d ti).logRows
          + (zcTable d ti).logRows * zcDeg d ti)
        * S.length ^ (1 + (zcTable d ti).logRows + (zcTable d ti).logRows) := by
  obtain ⟨g0, hg0, x0, hx0, hne⟩ := hbad
  generalize hn : (zcTable d ti).logRows = n at hx0 ⊢
  generalize hgs : gatesOf d ti = gs at hg0 ⊢
  let tab := zcTab ι d pub C deferred ti
  let G := gs.length
  let gp : F → List F := fun γ => powers γ G
  let cs : List F := gs.map (fun g => evalF ι (fun nm => tab nm x0) g.expr)
  -- gamma
  let A1 : List F → Bool := fun u => decide (gTab ι tab gs (gp (u.getD 0 zero)) x0 = zero)
  have hA1 : ((tuples S 1).filter A1).length * S.length ≤ (G - 1) * S.length ^ 1 := by
    rw [tuples_one_filter, Nat.pow_one]
    apply Nat.mul_le_mul_right
    have hG : 1 ≤ G := List.length_pos_of_mem hg0
    have hroots := schwartzZippel_roots_le_deg (G - 1) ⟨cs⟩ S hS
      (by show cs.length ≤ G - 1 + 1; simp only [cs, List.length_map]; omega)
      ⟨_, List.mem_map.mpr ⟨g0, hg0, rfl⟩, hne⟩
    refine Nat.le_trans (Nat.le_of_eq ?_) hroots
    congr 1
    apply List.filter_congr
    intro γ _
    show decide (gateComb ι gs (powers γ gs.length) (fun nm => tab nm x0) = zero) = _
    rw [gateComb_powers]
    rfl
  -- tau
  let B : List F → Bool := fun u => A1 (u.take 1) || decide (mle (gTab ι tab gs (gp (u.getD 0 zero))) (u.drop 1) = zero)
  have hB := count_compose S 1 n (G - 1) n A1 B hA1 (fun p hp hAp => by
    obtain ⟨γ, τ, rfl, hτ⟩ := tuples_cons_of_mem S 0 p hp
    simp only [tuples, List.mem_singleton] at hτ
    subst hτ
    have hcongr : (tuples S n).filter (fun s => B ([γ] ++ s))
        = (tuples S n).filter (fun s => decide (mle (gTab ι tab gs (gp γ)) s = zero)) := by
      apply List.filter_congr
      intro s _
      show (A1 [γ] || _) = _
      rw [hAp]
      simp
    rw [hcongr]
    apply mle_zero_count S hS _ n
    refine ⟨x0, hx0, fun h0 => ?_⟩
    have : A1 [γ] = true := decide_eq_true h0
    rw [hAp] at this
    cases this)
  -- the sum-check
  have hC := count_compose S (1 + n) n (G - 1 + n) (n * zcDeg d ti) B
    (ZcGood ι d pub C deferred P ti pre0 k0 more) hB (fun p hp hBp => by
      obtain ⟨γ, τ, rfl, hτ⟩ := tuples_cons_of_mem S n p (by rwa [Nat.add_comm] at hp)
      have hτl : τ.length = n := tuples_length S n τ hτ
      have hm : mle (gTab ι tab gs (gp γ)) τ ≠ zero := by
        intro h0
        have : B (γ :: τ) = true := by
          show (A1 [γ] || _) = true
          simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, h0, decide_true,
            Bool.or_true]
        rw [hBp] at this
        cases this
      let ts := zcTerms ι (eqTab τ) tab gs (gp γ)
      have hfalse : zero ≠ cubeSum ts n := by
        rw [← hτl, cubeSum_zcTerms]
        exact fun h => hm h.symm
      have hsc := sumcheck_sound_terms_rust S hS (node ι) hι.map_zero hι.map_one n ts
        (zcTerms_valid ι _ _ _ _) (fun _ => zcDeg d ti)
        (fun _ => nodesDistinct_of_emb ι hι _ hdeg)
        (zcTerms_deg ι _ _ _ _ _ (fun g hg => by
          rw [← hgs] at hg
          exact Nat.succ_le_succ (le_foldr_max (fun g : EmitPolyGate => exprDegree g.expr) _ g hg)))
        (fun q => P (pre0 ++ [γ] ++ τ ++ q) (k0 + q.length)) zero hfalse
      rw [degSum_const (fun _ => zcDeg d ti) (zcDeg d ti) n 0 (fun _ _ => rfl)] at hsc
      refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ ?_)) hsc
      intro rs hrs hgood
      have hrl : rs.length = n := tuples_length S n rs hrs
      apply decide_eq_true
      have := zcGood_sumcheck ι d pub C deferred P ti pre0 k0 more γ τ rs (by rw [hτl, hn])
        (by rw [hrl, hn]) (by rw [← List.cons_append]; exact hgood)
      rw [hgs] at this
      exact this)
  have e : 1 + n + n = 1 + n + n := rfl
  rw [show G - 1 + n + n * zcDeg d ti = G - 1 + n + n * zcDeg d ti from rfl] at hC
  exact hC

end Zerocheck

/-! ## 5. The gate clause of `Sat` -/

section SatGates

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F)

/-- A ring embedding of `Fp61`. -/
structure FpHom (ι : Fp61 → F) : Prop extends NodeEmb ι where
  map_zero' : ι CommRingOps.zero = zero
  map_one' : ι CommRingOps.one = one
  map_add : ∀ a b, ι (CommRingOps.add a b) = add (ι a) (ι b)
  map_mul : ∀ a b, ι (CommRingOps.mul a b) = mul (ι a) (ι b)
  map_neg : ∀ a, ι (CommRingOps.neg a) = neg (ι a)
  map_sub : ∀ a b, ι (CommRingOps.sub a b) = sub (ι a) (ι b)

theorem ringPow_hom (hι : FpHom ι) (a : Fp61) : ∀ k, ι (ringPow a k) = ringPow (ι a) k
  | 0 => hι.map_one'
  | k + 1 => by
    show ι (CommRingOps.mul a (ringPow a k)) = mul (ι a) (ringPow (ι a) k)
    rw [hι.map_mul, ringPow_hom hι a k]

mutual
/-- **`ι` commutes with expression evaluation**: `Sat`'s base-field gate value, embedded, is the
verifier's. -/
theorem evalEmitExpr_hom (hι : FpHom ι) (env : String → Fp61) :
    ∀ e : EmitExpr, ι (evalEmitExpr env e) = evalF ι (fun n => ι (env n)) e
  | .col _ => rfl
  | .const _ => rfl
  | .add xs => evalEmitAdd_hom hι env xs
  | .mul xs => evalEmitMul_hom hι env xs
  | .sub a b => by
    show ι (CommRingOps.sub _ _) = sub _ _
    rw [hι.map_sub, evalEmitExpr_hom hι env a, evalEmitExpr_hom hι env b]
  | .neg a => by
    show ι (CommRingOps.neg _) = neg _
    rw [hι.map_neg, evalEmitExpr_hom hι env a]
  | .pow a k => by
    show ι (ringPow _ k) = ringPow _ k
    rw [ringPow_hom ι hι, evalEmitExpr_hom hι env a]

theorem evalEmitAdd_hom (hι : FpHom ι) (env : String → Fp61) :
    ∀ xs : List EmitExpr, ι (evalEmitAdd env xs) = evalFAdd ι (fun n => ι (env n)) xs
  | [] => hι.map_zero'
  | e :: es => by
    show ι (CommRingOps.add _ _) = add _ _
    rw [hι.map_add, evalEmitExpr_hom hι env e, evalEmitAdd_hom hι env es]

theorem evalEmitMul_hom (hι : FpHom ι) (env : String → Fp61) :
    ∀ xs : List EmitExpr, ι (evalEmitMul env xs) = evalFMul ι (fun n => ι (env n)) xs
  | [] => hι.map_one'
  | e :: es => by
    show ι (CommRingOps.mul _ _) = mul _ _
    rw [hι.map_mul, evalEmitExpr_hom hι env e, evalEmitMul_hom hι env es]
end

/-- With no deferred columns, the verifier's true column table is `Sat`'s column reading. -/
theorem colTab_evalEmitColAt (hι : FpHom ι) (d : CanonicalDescriptor) (pub C : TableAssignment)
    (ti : Nat) (nm : String) (r : Nat) :
    colTab ι d pub C [] ti (colIdx (d.tables.getD ti ⟨"", 0, []⟩) nm) r
      = ι (evalEmitColAt (d := d) pub C (d.tables.getD ti ⟨"", 0, []⟩) r nm) := by
  unfold colTab evalEmitColAt colIdx
  generalize d.tables.getD ti ⟨"", 0, []⟩ = t
  rw [← List.find?_eq_getElem?_findIdx]
  cases t.columns.find? (fun c => c.name == nm) with
  | none => exact hι.map_zero.symm
  | some col =>
    cases col with
    | committed _ => rfl
    | pubCol _ => rfl
    | preprocessedIndex _ => rfl
    | preprocessedValues _ vs => show ι (Fp61.ofNat (vs.getD r 0)) = ι (Fp61.ofNat (vs[r]?.getD 0)); rw [List.getD_eq_getElem?_getD]

/-- **A gate `Sat` rejects is a gate the zerocheck sees fail.** If `polyGateSat` is false for a
gate whose table exists, the zerocheck of that table has a gate that is nonzero on a row of
the true columns: the hypothesis of `zerocheck_sound`. -/
theorem zerocheck_hbad_of_not_polyGateSat (hι : FpHom ι) (d : CanonicalDescriptor)
    (pub C : TableAssignment) (g : EmitPolyGate) (hg : g ∈ d.polyGates)
    (ht : (findTable d g.table).isSome) (hsat : polyGateSat d pub C g = false) :
    ∃ g' ∈ gatesOf d (tableIdx d g.table), ∃ x, x < 2 ^ (zcTable d (tableIdx d g.table)).logRows ∧
      evalF ι (fun nm => zcTab ι d pub C [] (tableIdx d g.table) nm x) g'.expr ≠ zero := by
  obtain ⟨t, hft⟩ := Option.isSome_iff_exists.mp ht
  have htab : d.tables.getD (tableIdx d g.table) ⟨"", 0, []⟩ = t := by
    unfold findTable at hft
    rw [List.find?_eq_getElem?_findIdx] at hft
    rw [List.getD_eq_getElem?_getD]
    unfold tableIdx
    rw [hft]; rfl
  unfold polyGateSat at hsat
  unfold findTable at hft
  rw [hft] at hsat
  simp only [List.all_eq_false, List.mem_range, beq_iff_eq] at hsat
  obtain ⟨x, hx, hne⟩ := hsat
  refine ⟨g, ?_, x, ?_, ?_⟩
  · simp only [gatesOf, List.mem_filter, hg, true_and, beq_iff_eq]
  · show x < 2 ^ (d.tables.getD (tableIdx d g.table) ⟨"", 0, []⟩).logRows
    rw [htab]
    rwa [Nat.shiftLeft_eq, Nat.one_mul] at hx
  · intro h0
    apply hne
    apply hι.inj
    rw [hι.map_zero, ← h0, evalEmitExpr_hom ι hι]
    apply evalF_congr
    intro nm _
    show ι (evalEmitColAt (d := d) pub C t x nm) = colTab ι d pub C [] (tableIdx d g.table)
      (colIdx (d.tables.getD (tableIdx d g.table) ⟨"", 0, []⟩) nm) x
    rw [colTab_evalEmitColAt ι hι, htab]

end SatGates

end Dsig.Piop.Verifier
