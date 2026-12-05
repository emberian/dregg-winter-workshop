/-
# `Dsig.Piop.TwistFirstCycle` — the cycle rounds of the first Twist sum-check

After the `kappa` address rounds have bound the address to `r_addr`, the first sum-check of
`notes/twist.md` section 4.2 continues over the cycle `j` with the summand

    eq(r', j) · [ (read · Π_i ra_i(j) + write · Π_i wa_i(j)) · Val(j)
                  + Σ_i (linR_i · ra_i(j) + linW_i · wa_i(j)) ]

where `ra_i`, `wa_i` are the digit tables at `r_addr_i`, `Val` the memory at `r_addr`, and
`linR_i`, `linW_i` the one-hot coefficients the verifier computes (`wide_coefficients`):
`Z_i(r_addr) · (g₁ + g₂ q_i(r_addr_i) + Σ_t λ_t r_addr_(off+t))` for a one-hot digit, zero for
a one-bit digit (`wideCoef`).

`twist_first_cycle_sumcheck_sound` is sum-check soundness for these rounds at degree `d + 2`,
with the final check written as `verify_mode` computes it:
`eq_points(r', r_cycle) · (rw · val_eval + linear)`.
-/
import Dsig.Piop.TwistClosedForms

namespace Dsig.Piop.Twist

set_option autoImplicit false

open CommRingOps LawfulCommRing

section Terms

variable {R : Type} [LawfulCommRing R]

/-- `Σ_t λ_t x_t`. -/
def linkSum : List R → List R → R
  | l :: ls, x :: xs => add (mul l x) (linkSum ls xs)
  | _, _ => zero

/-- `Π_b (1 - r_b)`: the selector of address bits outside the digit being zero. -/
def zSel : List R → R
  | [] => one
  | r :: rs => mul (sub one r) (zSel rs)

/-- The verifier's one-hot coefficient of a digit table in the cycle rounds,
`Z · (g₁ + g₂ q + Σ_t λ_t x_t)`, with `q = eq(rho_i, x) · eq(sigma_i, x)` and `x = r_addr_i`. -/
def wideCoef (others x rho sigma lambdas : List R) (g₁ g₂ : R) : R :=
  mul (zSel others) (add (add g₁ (mul g₂ (mul (eqPoints rho x) (eqPoints sigma x))))
    (linkSum lambdas x))

/-- `Σ_i c_i v_i`. -/
def dotList : List R → List R → R
  | c :: cs, v :: vs => add (mul c v) (dotList cs vs)
  | _, _ => zero

/-- The one-hot terms `c_i · eq · t_i`. -/
def linTerms (eqT : Nat → R) : List R → List (Nat → R) → List (Term R)
  | c :: cs, t :: ts => (c, [Factor.full eqT, Factor.full t]) :: linTerms eqT cs ts
  | _, _ => []

/-- The summand of the cycle rounds of the first sum-check. -/
def firstCycleTerms (eqT valT : Nat → R) (read write : R) (ras was : List (Nat → R))
    (linR linW : List R) : List (Term R) :=
  (read, Factor.full eqT :: Factor.full valT :: ras.map Factor.full)
    :: (write, Factor.full eqT :: Factor.full valT :: was.map Factor.full)
    :: (linTerms eqT linR ras ++ linTerms eqT linW was)

theorem evalTerms_append : ∀ (a b : List (Term R)) (x : Nat),
    evalTerms (a ++ b) x = add (evalTerms a x) (evalTerms b x)
  | [], _, _ => (zero_add _).symm
  | t :: a, b, x => by
    show add _ (evalTerms (a ++ b) x) = add (add _ (evalTerms a x)) (evalTerms b x)
    rw [evalTerms_append a b x, add_assoc]

theorem evalMle_append : ∀ (a b : List (Term R)) (rs : List R),
    evalMle (a ++ b) rs = add (evalMle a rs) (evalMle b rs)
  | [], _, _ => (zero_add _).symm
  | t :: a, b, rs => by
    show add _ (evalMle (a ++ b) rs) = add (add _ (evalMle a rs)) (evalMle b rs)
    rw [evalMle_append a b rs, add_assoc]

theorem evalTerms_linTerms (eqT : Nat → R) :
    ∀ (cs : List R) (ts : List (Nat → R)) (x : Nat),
      evalTerms (linTerms eqT cs ts) x = mul (eqT x) (dotList cs (ts.map (fun t => t x)))
  | [], _, _ => (LawfulCommRing.mul_zero _).symm
  | _ :: _, [], _ => (LawfulCommRing.mul_zero _).symm
  | c :: cs, t :: ts, x => by
    show add (mul c (mul (eqT x) (mul (t x) one))) (evalTerms (linTerms eqT cs ts) x)
      = mul (eqT x) (add (mul c (t x)) (dotList cs (ts.map (fun t => t x))))
    rw [evalTerms_linTerms eqT cs ts x, mul_one, left_distrib, mul_left_comm' c]

theorem evalMle_linTerms (eqT : Nat → R) :
    ∀ (cs : List R) (ts : List (Nat → R)) (rs : List R),
      evalMle (linTerms eqT cs ts) rs = mul (mle eqT rs) (dotList cs (ts.map (fun t => mle t rs)))
  | [], _, _ => (LawfulCommRing.mul_zero _).symm
  | _ :: _, [], _ => (LawfulCommRing.mul_zero _).symm
  | c :: cs, t :: ts, rs => by
    show add (mul c (mul (mle eqT rs) (mul (mle t rs) one))) (evalMle (linTerms eqT cs ts) rs)
      = mul (mle eqT rs) (add (mul c (mle t rs)) (dotList cs (ts.map (fun t => mle t rs))))
    rw [evalMle_linTerms eqT cs ts rs, mul_one, left_distrib, mul_left_comm' c]

theorem first_rearrange (e r p v : R) : mul r (mul e (mul v p)) = mul e (mul (mul r p) v) := by
  rw [mul_comm (mul r p) v, mul_left_comm' v r p, mul_left_comm' e r]

/-- The algebra shared by the table and the extension forms. -/
theorem first_combine (e v read write pr pw d₁ d₂ : R) :
    add (mul read (mul e (mul v pr))) (add (mul write (mul e (mul v pw)))
        (add (mul e d₁) (mul e d₂)))
      = mul e (add (mul (add (mul read pr) (mul write pw)) v) (add d₁ d₂)) := by
  rw [first_rearrange, first_rearrange, ← add_assoc, ← left_distrib, ← left_distrib,
    ← left_distrib, ← right_distrib]

/-- The summand at cycle `x`. -/
theorem firstCycleTerms_eval (eqT valT : Nat → R) (read write : R) (ras was : List (Nat → R))
    (linR linW : List R) (x : Nat) :
    evalTerms (firstCycleTerms eqT valT read write ras was linR linW) x
      = mul (eqT x) (add (mul (add (mul read (prodTabs ras x)) (mul write (prodTabs was x)))
          (valT x)) (add (dotList linR (ras.map (fun t => t x)))
            (dotList linW (was.map (fun t => t x))))) := by
  show add (mul read (mul (eqT x) (mul (valT x) (prodAt (ras.map Factor.full) x))))
      (add (mul write (mul (eqT x) (mul (valT x) (prodAt (was.map Factor.full) x))))
        (evalTerms (linTerms eqT linR ras ++ linTerms eqT linW was) x)) = _
  rw [evalTerms_append, evalTerms_linTerms, evalTerms_linTerms, prodAt_full, prodAt_full]
  exact first_combine (R := R) _ _ _ _ _ _ _ _

/-- **The final check**: on the extensions of its tables the summand is the verifier's
`eq_points(r', rs) · (rw · val_eval + linear)`, with `rw = read · Π ra_evals + write · Π wa_evals`
and `linear = Σ_i linR_i · ra_evals_i + linW_i · wa_evals_i`. -/
theorem firstCycleTerms_evalMle (rprime : List R) (valT : Nat → R) (read write : R)
    (ras was : List (Nat → R)) (linR linW : List R) (rs : List R)
    (hlen : rprime.length = rs.length) :
    evalMle (firstCycleTerms (eqTab rprime) valT read write ras was linR linW) rs
      = mul (eqPoints rprime rs)
          (add (mul (add (mul read (prodMles ras rs)) (mul write (prodMles was rs))) (mle valT rs))
            (add (dotList linR (ras.map (fun t => mle t rs)))
              (dotList linW (was.map (fun t => mle t rs))))) := by
  show add (mul read (mul (mle (eqTab rprime) rs)
        (mul (mle valT rs) (prodMle (ras.map Factor.full) rs))))
      (add (mul write (mul (mle (eqTab rprime) rs)
        (mul (mle valT rs) (prodMle (was.map Factor.full) rs))))
        (evalMle (linTerms (eqTab rprime) linR ras ++ linTerms (eqTab rprime) linW was) rs)) = _
  rw [evalMle_append, evalMle_linTerms, evalMle_linTerms, prodMle_full, prodMle_full,
    mle_eqTab rprime rs hlen]
  exact first_combine (R := R) _ _ _ _ _ _ _ _

omit [LawfulCommRing R] in
theorem linTerms_mem (eqT : Nat → R) :
    ∀ (cs : List R) (ts : List (Nat → R)) (t : Term R), t ∈ linTerms eqT cs ts →
      ∃ c tab, t = (c, [Factor.full eqT, Factor.full tab])
  | [], _, _, h => by simp [linTerms] at h
  | _ :: _, [], _, h => by simp [linTerms] at h
  | c :: cs, tab :: ts, t, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨c, tab, rfl⟩
    · exact linTerms_mem eqT cs ts t h

omit [LawfulCommRing R] in
theorem firstCycleTerms_valid (eqT valT : Nat → R) (read write : R) (ras was : List (Nat → R))
    (linR linW : List R) : TermsValid (firstCycleTerms eqT valT read write ras was linR linW) := by
  intro t ht f hf
  have hfull : ∀ (fs : List (Factor R)), (∀ f, f ∈ fs → ∃ tab, f = Factor.full tab) →
      f ∈ fs → f.Valid := fun fs h hf => by
    obtain ⟨tab, rfl⟩ := h f hf
    exact Factor.full_valid tab
  have hmain : ∀ (ws : List (Nat → R)) (f : Factor R),
      f ∈ Factor.full eqT :: Factor.full valT :: ws.map Factor.full → ∃ tab, f = Factor.full tab :=
    fun ws f hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨eqT, rfl⟩
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨valT, rfl⟩
        · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hf
          exact ⟨w, rfl⟩
  rcases List.mem_cons.mp ht with rfl | ht
  · exact hfull _ (hmain ras) hf
  · rcases List.mem_cons.mp ht with rfl | ht
    · exact hfull _ (hmain was) hf
    · rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨c, tab, rfl⟩ := linTerms_mem eqT linR ras t ht
        exact hfull _ (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf
          · exact ⟨eqT, rfl⟩
          · rcases List.mem_singleton.mp hf with rfl
            exact ⟨tab, rfl⟩) hf
      · obtain ⟨c, tab, rfl⟩ := linTerms_mem eqT linW was t ht
        exact hfull _ (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf
          · exact ⟨eqT, rfl⟩
          · rcases List.mem_singleton.mp hf with rfl
            exact ⟨tab, rfl⟩) hf

omit [LawfulCommRing R] in
theorem firstCycleTerms_deg (eqT valT : Nat → R) (read write : R) (ras was : List (Nat → R))
    (linR linW : List R) (hlen : was.length = ras.length) :
    ∀ t, t ∈ firstCycleTerms eqT valT read write ras was linR linW → ∀ i : Nat,
      termDeg t i ≤ ras.length + 2 := by
  intro t ht i
  have hbound : ∀ fs : List (Factor R), termDeg (⟨t.1, fs⟩ : Term R) i ≤ fs.length :=
    fun fs => List.length_filter_le _ _
  rcases List.mem_cons.mp ht with rfl | ht
  · have := hbound (Factor.full eqT :: Factor.full valT :: ras.map Factor.full)
    simpa using this
  · rcases List.mem_cons.mp ht with rfl | ht
    · have := hbound (Factor.full eqT :: Factor.full valT :: was.map Factor.full)
      simp only [List.length_cons, List.length_map, hlen] at this
      exact this
    · rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨c, tab, rfl⟩ := linTerms_mem eqT linR ras t ht
        have := hbound [Factor.full eqT, Factor.full tab]
        simp only [List.length_cons, List.length_nil] at this
        omega
      · obtain ⟨c, tab, rfl⟩ := linTerms_mem eqT linW was t ht
        have := hbound [Factor.full eqT, Factor.full tab]
        simp only [List.length_cons, List.length_nil] at this
        omega

end Terms

section Sound

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **Soundness of the cycle rounds of the first Twist sum-check.**  For tables `valT`, `ras`,
`was` on `tau` variables (`d = ras.length = was.length` digits), any scalars `read`, `write`,
`linR`, `linW` fixed before these rounds (in the verifier, `linR_i` and `linW_i` are
`wideCoef …` for one-hot digits and zero otherwise), any prover strategy and any claim
different from `Σ_j eq(r', j) · ((read Π ra_i(j) + write Π wa_i(j)) Val(j) + Σ_i …)`, the round
checks at degree `d + 2` and the final check
`eq_points(r', r_cycle) · (rw · val_eval + linear)` on the tables' extensions pass on at most
`tau (d + 2) |S|^(tau - 1)` challenge tuples. -/
theorem twist_first_cycle_sumcheck_sound (S : List R) (hS : S.Nodup) (tau : Nat)
    (rprime : List R) (hrp : rprime.length = tau) (valT : Nat → R) (read write : R)
    (ras was : List (Nat → R)) (hlen : was.length = ras.length) (linR linW : List R)
    (P : List R → UniPoly R) (claim : R)
    (hfalse : claim ≠ sumTo (fun x => mul (eqTab rprime x)
        (add (mul (add (mul read (prodTabs ras x)) (mul write (prodTabs was x))) (valT x))
          (add (dotList linR (ras.map (fun t => t x)))
            (dotList linW (was.map (fun t => t x)))))) (2 ^ tau)) :
    ((tuples S tau).filter (fun rs => decide
        (scRun P (fun _ => ras.length + 2) [] claim rs
          = some (mul (eqPoints rprime rs)
              (add (mul (add (mul read (prodMles ras rs)) (mul write (prodMles was rs)))
                  (mle valT rs))
                (add (dotList linR (ras.map (fun t => mle t rs)))
                  (dotList linW (was.map (fun t => mle t rs))))))))).length * S.length
      ≤ tau * (ras.length + 2) * S.length ^ tau := by
  have hsum : cubeSum (firstCycleTerms (eqTab rprime) valT read write ras was linR linW) tau
      = sumTo (fun x => mul (eqTab rprime x)
        (add (mul (add (mul read (prodTabs ras x)) (mul write (prodTabs was x))) (valT x))
          (add (dotList linR (ras.map (fun t => t x)))
            (dotList linW (was.map (fun t => t x)))))) (2 ^ tau) :=
    sumTo_congr _ (fun x _ => firstCycleTerms_eval _ valT read write ras was linR linW x)
  have h := sumcheck_sound_terms S hS tau
    (firstCycleTerms (eqTab rprime) valT read write ras was linR linW)
    (firstCycleTerms_valid _ valT read write ras was linR linW) (fun _ => ras.length + 2)
    (firstCycleTerms_deg _ valT read write ras was linR linW hlen) P claim
    (by rw [hsum]; exact hfalse)
  rw [degSum_const _ (ras.length + 2) tau 0 (fun _ _ => rfl)] at h
  have hcongr : (tuples S tau).filter (fun rs => decide
        (scRun P (fun _ => ras.length + 2) [] claim rs
          = some (evalMle (firstCycleTerms (eqTab rprime) valT read write ras was linR linW) rs)))
      = (tuples S tau).filter (fun rs => decide
        (scRun P (fun _ => ras.length + 2) [] claim rs
          = some (mul (eqPoints rprime rs)
              (add (mul (add (mul read (prodMles ras rs)) (mul write (prodMles was rs)))
                  (mle valT rs))
                (add (dotList linR (ras.map (fun t => mle t rs)))
                  (dotList linW (was.map (fun t => mle t rs)))))))) := by
    apply List.filter_congr
    intro rs hrs
    rw [firstCycleTerms_evalMle rprime valT read write ras was linR linW rs
      (by rw [hrp, tuples_length S tau rs hrs])]
  rw [hcongr] at h
  exact h

end Sound

end Dsig.Piop.Twist
