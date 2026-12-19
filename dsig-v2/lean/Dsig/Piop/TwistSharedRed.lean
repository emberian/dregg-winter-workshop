-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSharedTerms

/-!
# `Dsig.Piop.TwistSharedRed` — the reduction's summand as sums of products of tables

`redTerms` lays `reduction_summand` out as a sum of scalar multiples of products of tables over
the cycles (`Dsig.Piop.TwistMultilinear.Term`): every factor is a table read off the rows (one
digit's factor, the increment at `ρ_5`, the link form) or an `eq` table. `evalWith_redTerms`:
evaluated factor by factor, by any evaluation, the terms are `summandV` of the evaluated factors;
so the terms at a cycle are the summand on that cycle's row, and at a point they are the summand
on the factors' extensions, which `fin3` computes from the true row at `r_6` (`mle_facOf`, ...).
Every term has at most `max(d + 1, 3)` factors (`redTerms_len`).
-/

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

namespace Shared

section Builders

variable {R : Type} [LawfulCommRing R]

/-- A product of factors, each evaluated by `φ`. -/
def prodWith (φ : Factor R → R) : List (Factor R) → R
  | [] => one
  | f :: fs => mul (φ f) (prodWith φ fs)

/-- A sum of terms, each factor evaluated by `φ`. -/
def evalWith (φ : Factor R → R) : List (Term R) → R
  | [] => zero
  | t :: ts => add (mul t.1 (prodWith φ t.2)) (evalWith φ ts)

theorem prodAt_eq : ∀ (fs : List (Factor R)) (x : Nat), prodAt fs x = prodWith (fun f => f.tab x) fs
  | [], _ => rfl
  | f :: fs, x => by show mul _ (prodAt fs x) = mul _ _; rw [prodAt_eq fs x]

theorem evalTerms_eq : ∀ (ts : List (Term R)) (x : Nat), evalTerms ts x = evalWith (fun f => f.tab x) ts
  | [], _ => rfl
  | t :: ts, x => by show add (mul _ (prodAt _ x)) _ = add (mul _ _) _; rw [prodAt_eq, evalTerms_eq ts x]

theorem prodMle_eq : ∀ (fs : List (Factor R)) (rs : List R), prodMle fs rs = prodWith (fun f => mle f.tab rs) fs
  | [], _ => rfl
  | f :: fs, rs => by show mul _ (prodMle fs rs) = mul _ _; rw [prodMle_eq fs rs]

theorem evalMle_eq : ∀ (ts : List (Term R)) (rs : List R), evalMle ts rs = evalWith (fun f => mle f.tab rs) ts
  | [], _ => rfl
  | t :: ts, rs => by show add (mul _ (prodMle _ rs)) _ = add (mul _ _) _; rw [prodMle_eq, evalMle_eq ts rs]

theorem evalWith_append (φ : Factor R → R) : ∀ (ts ts' : List (Term R)),
    evalWith φ (ts ++ ts') = add (evalWith φ ts) (evalWith φ ts')
  | [], ts' => (zero_add _).symm
  | t :: ts, ts' => by
    show add _ (evalWith φ (ts ++ ts')) = add (add _ (evalWith φ ts)) _
    rw [evalWith_append φ ts ts', add_assoc]

theorem evalWith_range (φ : Factor R → R) (g : Nat → Term R) : ∀ n,
    evalWith φ ((List.range n).map g) = sumTo (fun p => mul (g p).1 (prodWith φ (g p).2)) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, evalWith_append, evalWith_range φ g n]
    show add _ (add (mul _ _) zero) = add _ _
    rw [add_zero]

/-- Multiply every term by one more factor. -/
def mulF (ts : List (Term R)) (F : Factor R) : List (Term R) := ts.map (fun t => (t.1, F :: t.2))

theorem evalWith_mulF (φ : Factor R → R) (F : Factor R) : ∀ ts : List (Term R),
    evalWith φ (mulF ts F) = mul (evalWith φ ts) (φ F)
  | [] => (LawfulCommRing.zero_mul _).symm
  | t :: ts => by
    show add (mul t.1 (mul (φ F) (prodWith φ t.2))) (evalWith φ (mulF ts F)) = mul (add (mul t.1 (prodWith φ t.2)) _) _
    rw [evalWith_mulF φ F ts, right_distrib]
    congr 1
    ac_rfl

/-- The Rust fold, on terms. -/
def rustFoldT : List (Term R) × List (Term R) → List (Factor R × Factor R × Factor R) → List (Term R) × List (Term R)
  | s, [] => s
  | (S0, S1), (A, P, Q) :: ms => rustFoldT (mulF S0 A ++ mulF S1 P, mulF S1 Q) ms

theorem evalWith_rustFoldT (φ : Factor R → R) : ∀ (ms : List (Factor R × Factor R × Factor R)) (S0 S1 : List (Term R)),
    (evalWith φ (rustFoldT (S0, S1) ms).1, evalWith φ (rustFoldT (S0, S1) ms).2)
      = rustFold (evalWith φ S0, evalWith φ S1) (ms.map (fun m => (φ m.1, φ m.2.1, φ m.2.2)))
  | [], _, _ => rfl
  | (A, P, Q) :: ms, S0, S1 => by
    calc _ = rustFold (evalWith φ (mulF S0 A ++ mulF S1 P), evalWith φ (mulF S1 Q)) (ms.map (fun m => (φ m.1, φ m.2.1, φ m.2.2))) :=
          evalWith_rustFoldT φ ms _ _
      _ = _ := by rw [evalWith_append, evalWith_mulF, evalWith_mulF, evalWith_mulF]; rfl

/-- Multiply by a list of factors in turn. -/
def foldMulT (ts : List (Term R)) (Fs : List (Factor R)) : List (Term R) := Fs.foldl mulF ts

theorem evalWith_foldMulT (φ : Factor R → R) : ∀ (Fs : List (Factor R)) (ts : List (Term R)),
    evalWith φ (foldMulT ts Fs) = Fs.foldl (fun a F => mul a (φ F)) (evalWith φ ts)
  | [], _ => rfl
  | F :: Fs, ts => by
    show evalWith φ (foldMulT (mulF ts F) Fs) = _
    rw [evalWith_foldMulT φ Fs, evalWith_mulF]
    rfl

/-! ### Lengths and validity -/

/-- Every term has at most `K` factors. -/
def TLen (K : Nat) (ts : List (Term R)) : Prop := ∀ t, t ∈ ts → t.2.length ≤ K

theorem tlen_mulF {K : Nat} {ts : List (Term R)} (h : TLen K ts) (F : Factor R) : TLen (K + 1) (mulF ts F) := by
  intro t ht
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
  show (F :: t'.2).length ≤ K + 1
  rw [List.length_cons]; exact Nat.succ_le_succ (h t' ht')

theorem tlen_append {K : Nat} {ts ts' : List (Term R)} (h : TLen K ts) (h' : TLen K ts') : TLen K (ts ++ ts') := by
  intro t ht
  rcases List.mem_append.mp ht with h1 | h1
  · exact h t h1
  · exact h' t h1

theorem tlen_mono {K K' : Nat} {ts : List (Term R)} (h : TLen K ts) (hK : K ≤ K') : TLen K' ts :=
  fun t ht => Nat.le_trans (h t ht) hK

theorem tlen_rustFoldT : ∀ (ms : List (Factor R × Factor R × Factor R)) (K : Nat) (S0 S1 : List (Term R)),
    TLen K S0 → TLen K S1 → TLen (K + ms.length) (rustFoldT (S0, S1) ms).1 ∧ TLen (K + ms.length) (rustFoldT (S0, S1) ms).2
  | [], K, _, _, h0, h1 => ⟨h0, h1⟩
  | (A, P, Q) :: ms, K, S0, S1, h0, h1 => by
    have := tlen_rustFoldT ms (K + 1) (mulF S0 A ++ mulF S1 P) (mulF S1 Q)
      (tlen_append (tlen_mulF h0 A) (tlen_mulF h1 P)) (tlen_mulF h1 Q)
    rw [List.length_cons, show K + (ms.length + 1) = K + 1 + ms.length by omega]
    exact this

theorem tlen_foldMulT : ∀ (Fs : List (Factor R)) (K : Nat) (ts : List (Term R)), TLen K ts → TLen (K + Fs.length) (foldMulT ts Fs)
  | [], _, _, h => h
  | F :: Fs, K, ts, h => by
    have := tlen_foldMulT Fs (K + 1) (mulF ts F) (tlen_mulF h F)
    rw [List.length_cons, show K + (Fs.length + 1) = K + 1 + Fs.length by omega]
    exact this

/-- Every factor is a full table. -/
def TFull (ts : List (Term R)) : Prop := ∀ t, t ∈ ts → ∀ f, f ∈ t.2 → f.dep = fun _ => true

theorem tfull_mulF {ts : List (Term R)} (h : TFull ts) (F : Factor R) (hF : F.dep = fun _ => true) : TFull (mulF ts F) := by
  intro t ht f hf
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hF
  · exact h t' ht' f hf

theorem tfull_append {ts ts' : List (Term R)} (h : TFull ts) (h' : TFull ts') : TFull (ts ++ ts') := by
  intro t ht
  rcases List.mem_append.mp ht with h1 | h1
  · exact h t h1
  · exact h' t h1

theorem tfull_rustFoldT : ∀ (ms : List (Factor R × Factor R × Factor R)) (S0 S1 : List (Term R)),
    (∀ m, m ∈ ms → m.1.dep = (fun _ => true) ∧ m.2.1.dep = (fun _ => true) ∧ m.2.2.dep = (fun _ => true)) →
    TFull S0 → TFull S1 → TFull (rustFoldT (S0, S1) ms).1
  | [], _, _, _, h0, _ => h0
  | (A, P, Q) :: ms, S0, S1, hm, h0, h1 => by
    obtain ⟨hA, hP, hQ⟩ := hm (A, P, Q) List.mem_cons_self
    exact tfull_rustFoldT ms _ _ (fun m hm' => hm m (List.mem_cons_of_mem _ hm'))
      (tfull_append (tfull_mulF h0 A hA) (tfull_mulF h1 P hP)) (tfull_mulF h1 Q hQ)

theorem tfull_foldMulT : ∀ (Fs : List (Factor R)) (ts : List (Term R)), (∀ F, F ∈ Fs → F.dep = fun _ => true) →
    TFull ts → TFull (foldMulT ts Fs)
  | [], _, _, h => h
  | F :: Fs, ts, hF, h => tfull_foldMulT Fs (mulF ts F) (fun F' h' => hF F' (List.mem_cons_of_mem _ h'))
      (tfull_mulF h F (hF F List.mem_cons_self))

theorem tfull_valid {ts : List (Term R)} (h : TFull ts) : TermsValid ts := by
  intro t ht f hf i hi
  rw [h t ht f hf] at hi
  simp at hi

theorem termDeg_le_len (t : Term R) (i : Nat) : termDeg t i ≤ t.2.length := List.length_filter_le _ _

end Builders

/-! ## The reduction's terms -/

namespace SInst

variable {R : Type} [LawfulCommRing R] (I : SInst R)

/-- Digit `i`'s factor `k` over the cycles. -/
def facF (x rho rho5 : List R) (i k : Nat) : Factor R :=
  Factor.full (fun j => I.facOf (fun e => I.row e j) i (I.wt x rho rho5 i k))
/-- The increment at `ρ_5` over the cycles. -/
def incF (rho5 : List R) : Factor R := Factor.full (fun j => I.incAt (fun e => I.row e j) rho5)
/-- The link form over the cycles. -/
def linkF (lam : Nat → R) : Factor R := Factor.full (fun j => I.linkOf (fun e => I.row e j) lam)

/-- **The reduction's summand as terms**, laid out as `reduction_summand` computes it. -/
def redTerms (wh5 wlink winc wovf : R) (mu lam : Nat → R) (x rho rho5 y r5 r' : List R) : List (Term R) :=
  let F := I.facF x rho rho5
  let ms := (List.range (I.d - 1)).map (fun i => (F (i + 1) 0, F (i + 1) 1, F (i + 1) 2))
  let chain : List (Term R) :=
    if I.ν = 0 then foldMulT [(one, [Factor.full (eqTab y)]), (wh5, [Factor.full (eqTab r5)])] ((List.range I.d).map (fun i => F i 0))
    else (rustFoldT ([(one, [F 0 3, Factor.full (eqTab y)]), (wh5, [F 0 5, Factor.full (eqTab r5)])],
      [(one, [F 0 4, Factor.full (eqTab y)]), (wh5, [F 0 6, Factor.full (eqTab r5)])]) ms).1
  let ovfT : List (Term R) :=
    if I.ν = 0 then [] else foldMulT [(wovf, [F 0 7, Factor.full (eqTab r')])] (ms.map (fun m => m.2.2))
  let mirT := (List.range I.nw).map (fun p => (mu p, [F (I.wc p) 8, F (I.wc p) 0, Factor.full (eqTab y)]))
  chain ++ mirT ++ [(winc, [I.incF rho5, Factor.full (eqTab r5)])] ++ [(wlink, [I.linkF lam, Factor.full (eqTab r')])] ++ ovfT

/-- **The terms are the summand**, factor by factor, for any evaluation `φ` of the factors. -/
theorem evalWith_redTerms (φ : Factor R → R) (wh5 wlink winc wovf : R) (mu lam : Nat → R) (x rho rho5 y r5 r' : List R) :
    evalWith φ (I.redTerms wh5 wlink winc wovf mu lam x rho rho5 y r5 r')
      = I.summandV wh5 wlink winc wovf mu (φ (Factor.full (eqTab y))) (φ (Factor.full (eqTab r5)))
          (φ (Factor.full (eqTab r'))) (φ (I.incF rho5)) (φ (I.linkF lam)) (fun i k => φ (I.facF x rho rho5 i k)) := by
  unfold redTerms summandV
  simp only [evalWith_append]
  have hmir : evalWith φ ((List.range I.nw).map (fun p => (mu p, [I.facF x rho rho5 (I.wc p) 8,
        I.facF x rho rho5 (I.wc p) 0, Factor.full (eqTab y)])))
      = mul (φ (Factor.full (eqTab y))) (sumTo (fun p => mul (mul (mu p) (φ (I.facF x rho rho5 (I.wc p) 0)))
          (φ (I.facF x rho rho5 (I.wc p) 8))) I.nw) := by
    rw [evalWith_range, ← sumTo_scale]
    apply sumTo_congr
    intro p _
    simp only [prodWith, mul_one]
    ac_rfl
  rw [hmir]
  have hinc : evalWith φ [(winc, [I.incF rho5, Factor.full (eqTab r5)])]
      = mul (mul winc (φ (Factor.full (eqTab r5)))) (φ (I.incF rho5)) := by
    simp only [evalWith, prodWith, mul_one, add_zero]; ac_rfl
  have hlink : evalWith φ [(wlink, [I.linkF lam, Factor.full (eqTab r')])]
      = mul (φ (Factor.full (eqTab r'))) (mul wlink (φ (I.linkF lam))) := by
    simp only [evalWith, prodWith, mul_one, add_zero]; ac_rfl
  rw [hinc, hlink]
  by_cases hν : I.ν = 0
  · simp only [hν, ↓reduceIte]
    rw [evalWith_foldMulT, List.foldl_map]
    have hs : evalWith φ [(one, [Factor.full (eqTab y)]), (wh5, [Factor.full (eqTab r5)])]
        = add (φ (Factor.full (eqTab y))) (mul wh5 (φ (Factor.full (eqTab r5)))) := by
      simp only [evalWith, prodWith, mul_one, one_mul, add_zero]
    rw [hs, show evalWith φ ([] : List (Term R)) = zero from rfl, add_zero, LawfulCommRing.mul_zero, add_zero]
  · simp only [hν, ↓reduceIte]
    have h1 := congrArg Prod.fst (evalWith_rustFoldT φ ((List.range (I.d - 1)).map (fun i =>
      (I.facF x rho rho5 (i + 1) 0, I.facF x rho rho5 (i + 1) 1, I.facF x rho rho5 (i + 1) 2)))
      [(one, [I.facF x rho rho5 0 3, Factor.full (eqTab y)]), (wh5, [I.facF x rho rho5 0 5, Factor.full (eqTab r5)])]
      [(one, [I.facF x rho rho5 0 4, Factor.full (eqTab y)]), (wh5, [I.facF x rho rho5 0 6, Factor.full (eqTab r5)])])
    simp only at h1
    rw [h1, List.map_map]
    have hs0 : evalWith φ [(one, [I.facF x rho rho5 0 3, Factor.full (eqTab y)]), (wh5, [I.facF x rho rho5 0 5, Factor.full (eqTab r5)])]
        = add (mul (φ (Factor.full (eqTab y))) (φ (I.facF x rho rho5 0 3)))
          (mul (mul wh5 (φ (Factor.full (eqTab r5)))) (φ (I.facF x rho rho5 0 5))) := by
      simp only [evalWith, prodWith, mul_one, one_mul, add_zero]; ac_rfl
    have hs1 : evalWith φ [(one, [I.facF x rho rho5 0 4, Factor.full (eqTab y)]), (wh5, [I.facF x rho rho5 0 6, Factor.full (eqTab r5)])]
        = add (mul (φ (Factor.full (eqTab y))) (φ (I.facF x rho rho5 0 4)))
          (mul (mul wh5 (φ (Factor.full (eqTab r5)))) (φ (I.facF x rho rho5 0 6))) := by
      simp only [evalWith, prodWith, mul_one, one_mul, add_zero]; ac_rfl
    rw [hs0, hs1, evalWith_foldMulT, List.foldl_map, List.foldl_map]
    have hov : evalWith φ [(wovf, [I.facF x rho rho5 0 7, Factor.full (eqTab r')])]
        = mul (mul wovf (φ (Factor.full (eqTab r')))) (φ (I.facF x rho rho5 0 7)) := by
      simp only [evalWith, prodWith, mul_one, add_zero]; ac_rfl
    rw [hov, foldl_mul_scale]
    simp only [Function.comp]
    rw [left_distrib]
    ac_rfl

theorem redTerms_full (wh5 wlink winc wovf : R) (mu lam : Nat → R) (x rho rho5 y r5 r' : List R) :
    TFull (I.redTerms wh5 wlink winc wovf mu lam x rho rho5 y r5 r') := by
  have hF : ∀ i k, (I.facF x rho rho5 i k).dep = fun _ => true := fun _ _ => rfl
  have hfull : ∀ (c : R) (fs : List (Factor R)), (∀ f, f ∈ fs → f.dep = fun _ => true) → TFull [(c, fs)] := by
    intro c fs h t ht f hf
    rw [List.mem_singleton.mp ht] at hf
    exact h f hf
  unfold redTerms
  refine tfull_append (tfull_append (tfull_append (tfull_append ?_ ?_) ?_) ?_) ?_
  · split
    · exact tfull_foldMulT _ _ (fun F hF' => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hF'; rfl)
        (fun t ht f hf => by
          rcases List.mem_cons.mp ht with rfl | ht
          · rw [List.mem_singleton.mp hf]; rfl
          · rw [List.mem_singleton.mp ht] at hf; rw [List.mem_singleton.mp hf]; rfl)
    · exact tfull_rustFoldT _ _ _ (fun m hm => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm; exact ⟨rfl, rfl, rfl⟩)
        (fun t ht f hf => by
          rcases List.mem_cons.mp ht with rfl | ht
          · rcases List.mem_cons.mp hf with rfl | hf
            · rfl
            · rw [List.mem_singleton.mp hf]; rfl
          · rw [List.mem_singleton.mp ht] at hf
            rcases List.mem_cons.mp hf with rfl | hf
            · rfl
            · rw [List.mem_singleton.mp hf]; rfl)
        (fun t ht f hf => by
          rcases List.mem_cons.mp ht with rfl | ht
          · rcases List.mem_cons.mp hf with rfl | hf
            · rfl
            · rw [List.mem_singleton.mp hf]; rfl
          · rw [List.mem_singleton.mp ht] at hf
            rcases List.mem_cons.mp hf with rfl | hf
            · rfl
            · rw [List.mem_singleton.mp hf]; rfl)
  · intro t ht f hf
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> rfl
  · exact hfull _ _ (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl <;> rfl)
  · exact hfull _ _ (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl <;> rfl)
  · split
    · intro t ht; simp at ht
    · exact tfull_foldMulT _ _ (fun F hF' => by
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hF'
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm; rfl)
        (hfull _ _ (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl <;> rfl))

/-- Every term of the reduction has at most `max(d + 1, 3)` factors. -/
theorem redTerms_len (hd : 0 < I.d) (wh5 wlink winc wovf : R) (mu lam : Nat → R) (x rho rho5 y r5 r' : List R) :
    TLen I.redDeg (I.redTerms wh5 wlink winc wovf mu lam x rho rho5 y r5 r') := by
  have hK : I.d + 1 ≤ I.redDeg := Nat.le_max_left _ _
  have h3 : 3 ≤ I.redDeg := Nat.le_max_right _ _
  have hsingle : ∀ (c : R) (fs : List (Factor R)), fs.length ≤ I.redDeg → TLen I.redDeg [(c, fs)] := by
    intro c fs h t ht; rw [List.mem_singleton.mp ht]; exact h
  unfold redTerms
  refine tlen_append (tlen_append (tlen_append (tlen_append ?_ ?_) ?_) ?_) ?_
  · split
    · have := tlen_foldMulT ((List.range I.d).map (fun i => I.facF x rho rho5 i 0)) 1
        [(one, [Factor.full (eqTab y)]), (wh5, [Factor.full (eqTab r5)])]
        (fun t ht => by rcases List.mem_cons.mp ht with rfl | ht
                        · exact Nat.le_refl _
                        · rw [List.mem_singleton.mp ht]; exact Nat.le_refl _)
      rw [List.length_map, List.length_range] at this
      exact tlen_mono this (by omega)
    · have := (tlen_rustFoldT ((List.range (I.d - 1)).map (fun i =>
          (I.facF x rho rho5 (i + 1) 0, I.facF x rho rho5 (i + 1) 1, I.facF x rho rho5 (i + 1) 2))) 2
        [(one, [I.facF x rho rho5 0 3, Factor.full (eqTab y)]), (wh5, [I.facF x rho rho5 0 5, Factor.full (eqTab r5)])]
        [(one, [I.facF x rho rho5 0 4, Factor.full (eqTab y)]), (wh5, [I.facF x rho rho5 0 6, Factor.full (eqTab r5)])]
        (fun t ht => by rcases List.mem_cons.mp ht with rfl | ht
                        · exact Nat.le_refl _
                        · rw [List.mem_singleton.mp ht]; exact Nat.le_refl _)
        (fun t ht => by rcases List.mem_cons.mp ht with rfl | ht
                        · exact Nat.le_refl _
                        · rw [List.mem_singleton.mp ht]; exact Nat.le_refl _)).1
      rw [List.length_map, List.length_range] at this
      exact tlen_mono this (by omega)
  · intro t ht
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
    exact h3
  · exact hsingle _ _ (by show 2 ≤ _; omega)
  · exact hsingle _ _ (by show 2 ≤ _; omega)
  · split
    · intro t ht; simp at ht
    · have := tlen_foldMulT (((List.range (I.d - 1)).map (fun i =>
          (I.facF x rho rho5 (i + 1) 0, I.facF x rho rho5 (i + 1) 1, I.facF x rho rho5 (i + 1) 2))).map (fun m => m.2.2)) 2
        [(wovf, [I.facF x rho rho5 0 7, Factor.full (eqTab r')])]
        (fun t ht => by rw [List.mem_singleton.mp ht]; exact Nat.le_refl _)
      rw [List.length_map, List.length_map, List.length_range] at this
      exact tlen_mono this (by omega)

end SInst

end Shared

end Dsig.Piop.Twist
