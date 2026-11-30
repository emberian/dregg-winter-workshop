/-
# `Dsig.Piop.PiopZkGroup` — one committed inverse for a group of bus terms

The hiding mode (`Dsig.Piop.ZkVerifier`, Rust `zk::PsiGroups`) cuts the bus terms of a table into
consecutive groups of at most `K` (`groupsOf`) and commits one blinded inverse `psi_j` per group
instead of one per term. On a row, the inverse check of group `j` is `D_j psi_j = 1` with
`D_j = Π_{i ∈ j} d_i` (`groupDen`), and the channel reads the group as `N_j psi_j` with
`N_j = Σ_{i ∈ j} w_i n_i Π_{i' ≠ i} d_i'` (`groupFrac`, `w_i = lambda^bus_i`). This file proves
that on a row where every group's inverse check holds:

* no denominator of any term vanishes (`grouped_dens_ne_zero`), and
* the channel's grouped summand `Σ_j N_j psi_j` is the per-term LogUp summand
  `Σ_i w_i n_i / d_i` over all the table's terms (`grouped_row_sum`),

so grouping changes neither what the inverse check enforces on a row nor the sum the channel
balances. `groupsOf` loses and reorders no term (`groupsOf_flatten`) and every group has between
`1` and `max K 1` terms (`groupsOf_group_length`).

Not proved here: that the masked inverse check accepts only when `D_j psi_j = 1` on every row
except for a small set of challenges (the sum-check count for the inverse and channel checks,
`notes/piop-soundness.md` "The hiding mode", steps (d)-(e)), for any `K`, including `K = 1`.
-/
import Dsig.Piop.PiopZkVerifier

namespace Dsig.Piop.ZkGroup

open Dsig.Ir Dsig.Piop.Verifier Dsig.Piop.ZkVerifier CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## 1. The grouping -/

theorem groupsOf_flatten {α : Type} (K : Nat) (xs : List α) : (groupsOf K xs).flatten = xs := by
  unfold groupsOf
  split
  · cases xs with
    | nil => rfl
    | cons x xs => simp
  · rw [List.flatten_cons, groupsOf_flatten K (xs.drop (max K 1)), List.take_append_drop]
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

theorem groupsOf_group_length {α : Type} (K : Nat) (xs : List α) :
    ∀ g ∈ groupsOf K xs, 0 < g.length ∧ g.length ≤ max K 1 := by
  intro g hg
  unfold groupsOf at hg
  split at hg
  · cases xs with
    | nil => simp at hg
    | cons x xs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.mem_singleton] at hg
      subst hg
      refine ⟨by simp, ?_⟩
      assumption
  · rcases List.mem_cons.mp hg with rfl | hg
    · simp only [List.length_take]
      omega
    · exact groupsOf_group_length K (xs.drop (max K 1)) g hg
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

/-! ## 2. One group on one row

A term is `(w, n, d)`. `fracStep` is the fold step of `groupFrac` and of Rust's
`group_fraction`: `(N, D)` and `(w, n, d)` give `(N d + w n D, D d)`. -/

section Algebra

variable {F : Type} [LawfulField F]

def fracStep (nd : F × F) (t : F × F × F) : F × F :=
  (add (mul nd.1 t.2.2) (mul (mul t.1 t.2.1) nd.2), mul nd.2 t.2.2)

/-- `Π_i d_i`. -/
def denOf (ts : List (F × F × F)) : F := ts.foldr (fun t acc => mul t.2.2 acc) one

/-- `Σ_i w_i n_i / d_i`, the per-term summand. -/
def fracSum (ts : List (F × F × F)) : F := sumF (ts.map (fun t => mul (mul t.1 t.2.1) (LawfulField.inv t.2.2)))

theorem mul_left_comm' (a b c : F) : mul a (mul b c) = mul b (mul a c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem sumF_nil : sumF ([] : List F) = zero := rfl

theorem sumF_cons (x : F) (xs : List F) : sumF (x :: xs) = add x (sumF xs) := rfl

theorem sumF_append' (xs ys : List F) : sumF (xs ++ ys) = add (sumF xs) (sumF ys) := by
  induction xs with
  | nil => rw [List.nil_append, sumF_nil, zero_add]
  | cons x xs ih => rw [List.cons_append, sumF_cons, sumF_cons, ih, add_assoc]

/-- The fold's denominator is the starting one times `Π_i d_i`. -/
theorem fracFold_snd : ∀ (ts : List (F × F × F)) (nd : F × F),
    (ts.foldl fracStep nd).2 = mul nd.2 (denOf ts)
  | [], nd => (mul_one _).symm
  | t :: ts, nd => by
    rw [List.foldl_cons, fracFold_snd ts]
    show mul (mul nd.2 t.2.2) (denOf ts) = mul nd.2 (mul t.2.2 (denOf ts))
    rw [mul_assoc]

/-- **The fold's numerator.** If no `d_i` vanishes, folding from `(N0, D0)` ends at
`N = N0 Π d + D Σ_i w_i n_i / d_i`. -/
theorem fracFold_fst : ∀ (ts : List (F × F × F)) (nd : F × F), (∀ t ∈ ts, t.2.2 ≠ zero) →
    (ts.foldl fracStep nd).1
      = add (mul nd.1 (denOf ts)) (mul (ts.foldl fracStep nd).2 (fracSum ts))
  | [], nd, _ => by
    show nd.1 = add (mul nd.1 one) (mul nd.2 zero)
    rw [mul_one, mul_zero, add_zero]
  | t :: ts, nd, hne => by
    have hd : t.2.2 ≠ zero := hne t (List.mem_cons_self ..)
    have ih := fracFold_fst ts (fracStep nd t) (fun u hu => hne u (List.mem_cons_of_mem _ hu))
    rw [List.foldl_cons, ih, fracFold_snd]
    show add (mul (add (mul nd.1 t.2.2) (mul (mul t.1 t.2.1) nd.2)) (denOf ts))
        (mul (mul (mul nd.2 t.2.2) (denOf ts)) (fracSum ts))
      = add (mul nd.1 (mul t.2.2 (denOf ts)))
        (mul (mul (mul nd.2 t.2.2) (denOf ts))
          (add (mul (mul t.1 t.2.1) (LawfulField.inv t.2.2)) (fracSum ts)))
    generalize mul t.1 t.2.1 = wn
    generalize hP : denOf ts = P
    generalize fracSum ts = S
    -- `D0 d P (wn / d) = D0 P wn`
    have hcancel : mul (mul (mul nd.2 t.2.2) P) (mul wn (LawfulField.inv t.2.2)) = mul (mul wn nd.2) P := by
      have e : mul (mul (mul nd.2 t.2.2) P) (mul wn (LawfulField.inv t.2.2))
          = mul (mul (mul wn nd.2) P) (mul t.2.2 (LawfulField.inv t.2.2)) := by
        simp only [mul_assoc, mul_left_comm', mul_comm]
      rw [e, LawfulField.mul_inv_cancel _ hd, mul_one]
    rw [left_distrib (mul (mul nd.2 t.2.2) P), hcancel, right_distrib, mul_assoc nd.1, ← add_assoc]

/-- A vanishing denominator makes the product vanish. -/
theorem denOf_eq_zero : ∀ (ts : List (F × F × F)) (t : F × F × F), t ∈ ts → t.2.2 = zero →
    denOf ts = zero
  | [], _, ht, _ => by cases ht
  | u :: us, t, ht, h0 => by
    show mul u.2.2 (denOf us) = zero
    rcases List.mem_cons.mp ht with rfl | hu
    · rw [h0, zero_mul]
    · rw [denOf_eq_zero us t hu h0, mul_zero]

/-- On a row where a group's inverse check `D psi = 1` holds, none of its denominators vanishes. -/
theorem dens_ne_zero_of_check (ts : List (F × F × F)) (psi : F) (h : mul (denOf ts) psi = one) :
    ∀ t ∈ ts, t.2.2 ≠ zero := by
  intro t ht h0
  rw [denOf_eq_zero ts t ht h0, zero_mul] at h
  exact LawfulIntegralDomain.zero_ne_one h

/-- **One group on one row.** If `D psi = 1`, the group's channel summand `N psi` is
`Σ_i w_i n_i / d_i`. -/
theorem group_num_mul_psi (ts : List (F × F × F)) (psi : F) (h : mul (denOf ts) psi = one) :
    mul (ts.foldl fracStep (zero, one)).1 psi = fracSum ts := by
  have hne := dens_ne_zero_of_check ts psi h
  rw [fracFold_fst ts _ hne, fracFold_snd]
  show mul (add (mul zero (denOf ts)) (mul (mul one (denOf ts)) (fracSum ts))) psi = fracSum ts
  rw [zero_mul, zero_add, one_mul, mul_assoc, mul_comm (fracSum ts), ← mul_assoc, h, one_mul]

theorem fracSum_append (a b : List (F × F × F)) : fracSum (a ++ b) = add (fracSum a) (fracSum b) := by
  unfold fracSum
  rw [List.map_append, sumF_append']

/-- **Groups on one row.** If every group's inverse check holds, the sum of the groups' channel
summands is the per-term summand over all their terms. -/
theorem groups_num_mul_psi : ∀ (gs : List (List (F × F × F))) (psis : List F),
    psis.length = gs.length → (∀ p ∈ gs.zip psis, mul (denOf p.1) p.2 = one) →
    sumF ((gs.zip psis).map (fun p => mul (p.1.foldl fracStep (zero, one)).1 p.2)) = fracSum gs.flatten
  | [], [], _, _ => rfl
  | g :: gs, psi :: psis, hl, h => by
    rw [List.zip_cons_cons, List.map_cons, sumF_cons, List.flatten_cons, fracSum_append,
      group_num_mul_psi g psi (h _ (List.mem_cons_self ..)),
      groups_num_mul_psi gs psis (by simpa using hl) (fun p hp => h p (List.mem_cons_of_mem _ hp))]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem foldl_mul_den (ts : List (F × F × F)) : ∀ a : F,
    ts.foldl (fun acc t => mul acc t.2.2) a = mul a (denOf ts) := by
  induction ts with
  | nil => intro a; exact (mul_one a).symm
  | cons t ts ih =>
    intro a
    rw [List.foldl_cons, ih]
    show mul (mul a t.2.2) (denOf ts) = mul a (mul t.2.2 (denOf ts))
    rw [mul_assoc]

end Algebra

/-! ## 3. The verifier model's groups

`groupDen` and `groupFrac` of `Dsig.Piop.ZkVerifier` are `denOf` and the `fracStep` fold of the
group's terms `(lambda^bus, leaf)`. -/

section Model

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (d : CanonicalDescriptor)
  (lp : List F) (alpha : F) (bp : List F) (env : String → F)

/-- Term `(b, k)` as `(w, n, d)`: its bus weight and its leaf. -/
def termTriple (bk : Nat × Nat) : F × F × F := (lp.getD bk.1 zero, leaf ι (termAt d bk) alpha bp env)

omit [DecidableEq F] in
theorem groupDen_eq (g : List (Nat × Nat)) :
    groupDen ι d alpha bp env g = denOf (g.map (termTriple ι d lp alpha bp env)) := by
  unfold groupDen
  rw [← one_mul (denOf _), ← foldl_mul_den, List.foldl_map]
  rfl

omit [DecidableEq F] in
theorem groupFrac_eq (g : List (Nat × Nat)) :
    groupFrac ι d lp alpha bp env g = (g.map (termTriple ι d lp alpha bp env)).foldl fracStep (zero, one) := by
  unfold groupFrac
  rw [List.foldl_map]
  rfl

/-- **Grouped inverse check, on a row: no denominator vanishes.** If every group of table `ti`'s
bus terms (`groupsAt d K ti`) has `D_j psi_j = 1` at the row's column values `env`, then the
denominator of every bus term of the table is nonzero there. -/
theorem grouped_dens_ne_zero (K ti : Nat) (psis : List F)
    (h : ∀ p ∈ (groupsAt d K ti).zip psis, mul (groupDen ι d alpha bp env p.1) p.2 = one)
    (hl : psis.length = (groupsAt d K ti).length) :
    ∀ bk ∈ termsOf d ti, (leaf ι (termAt d bk) alpha bp env).2 ≠ zero := by
  intro bk hbk
  unfold groupsAt at h hl
  rw [← groupsOf_flatten K (termsOf d ti)] at hbk
  obtain ⟨g, hg, hbg⟩ := List.mem_flatten.mp hbk
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  have hp := h ((groupsOf K (termsOf d ti))[j], psis[j]'(by rw [hl]; exact hj))
    (List.mem_iff_getElem.mpr ⟨j, by simp [hl, hj], by simp⟩)
  rw [groupDen_eq ι d []] at hp
  exact dens_ne_zero_of_check _ _ hp (termTriple ι d [] alpha bp env bk) (List.mem_map_of_mem hbg)

/-- **Grouped channel, on a row: the per-term LogUp summand.** If every group of table `ti`'s bus
terms has `D_j psi_j = 1` at the row's column values `env`, the channel's grouped summand
`Σ_j N_j psi_j` is `Σ_i lambda^bus_i n_i / d_i` over every bus term of the table, the summand of
one inverse per term. -/
theorem grouped_row_sum (K ti : Nat) (psis : List F)
    (h : ∀ p ∈ (groupsAt d K ti).zip psis, mul (groupDen ι d alpha bp env p.1) p.2 = one)
    (hl : psis.length = (groupsAt d K ti).length) :
    sumF (((groupsAt d K ti).zip psis).map (fun p => mul (groupFrac ι d lp alpha bp env p.1).1 p.2))
      = sumF ((termsOf d ti).map (fun bk =>
          mul (mul (lp.getD bk.1 zero) (leaf ι (termAt d bk) alpha bp env).1)
            (LawfulField.inv (leaf ι (termAt d bk) alpha bp env).2))) := by
  let T := termTriple ι d lp alpha bp env
  calc _ = sumF ((((groupsAt d K ti).map (List.map T)).zip psis).map
          (fun p => mul (p.1.foldl fracStep (zero, one)).1 p.2)) := by
        rw [List.zip_map_left, List.map_map]
        congr 1
        apply List.map_congr_left
        intro p _
        simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id]
        rw [groupFrac_eq ι d lp]
    _ = fracSum ((groupsAt d K ti).map (List.map T)).flatten :=
        groups_num_mul_psi _ psis (by rw [hl, List.length_map]) (fun p hp => by
          rw [List.zip_map_left, List.mem_map] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          have := h q hq
          rw [groupDen_eq ι d lp] at this
          exact this)
    _ = _ := by
        rw [← List.map_flatten, groupsAt, groupsOf_flatten]
        unfold fracSum
        rw [List.map_map]
        rfl

end Model

end Dsig.Piop.ZkGroup
