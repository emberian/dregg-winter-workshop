/-
# `Dsig.Piop.TwistInterp` — the Rust evaluation of a round polynomial is the Lagrange formula

`dsig_field::poly::interpolate_at` evaluates the interpolant through `(xs[i], evals[i])`,
`i < n`, at `r` with prefix products `pref[i] = Π_{j<i} (r - xs[j])`, denominators
`dens[i] = Π_{j≠i} (xs[i] - xs[j])`, their prefix products `d_pref`, a single `inverse()` of
`d_pref[n-1]`, and a backward loop that recovers each `dens[i]⁻¹` from the running inverse and
accumulates `evals[i] · dens[i]⁻¹ · (pref[i] · suff)` with a running suffix product `suff`.
`interpAt` (`Dsig.Piop.TwistNodes`) is the Lagrange formula itself.

1. `interpRust`: the Rust function, loop for loop; the vectors `pref`, `dens`, `d_pref` are their
   index functions and the backward loop is `backLoop`, recursion on the number of indices left.
2. `interpRust_eq_interpAt`: for distinct nodes the two agree at every `r`, nodes included.
   Only denominators are inverted, so a zero prefix or suffix product does not disturb the
   batched inversion.
3. `interpRust_eq_zero_of_dup` and `interpRust_dup_falsifier`: with two equal nodes `d_pref[n-1]` is
   zero, `inverse` sends it to zero, every recovered `d_inv` is zero and the result is zero
   whatever the values; over `Fp61` the nodes `0, 1, 1` with values `1, 2, 3` give `0`.
4. `sumcheck_sound_terms_rust`: `sumcheck_sound_terms_nodes` for the verifier whose next claim is
   computed by `interpRust`.
-/
import Dsig.Piop.TwistNodes

namespace Dsig.Piop.Twist

set_option autoImplicit false

open CommRingOps LawfulCommRing

/-! ## 1. The Rust function -/

section Rust

variable {F : Type} [LawfulField F]

/-- `pref[i] = pref[i-1] * (r - xs[i-1])`, `pref[0] = 1`. -/
def prefRust (node : Nat → F) (r : F) : Nat → F
  | 0 => one
  | i + 1 => mul (prefRust node r i) (sub r (node i))

/-- The inner loop `for j in 0..m { if i != j { d *= xs[i] - xs[j] } }` from `d = 1`. -/
def denLoop (node : Nat → F) (i : Nat) : Nat → F
  | 0 => one
  | j + 1 => if i ≠ j then mul (denLoop node i j) (sub (node i) (node j)) else denLoop node i j

/-- `dens[i]`: the inner loop run over `j in 0..n`. -/
def densRust (node : Nat → F) (n i : Nat) : F := denLoop node i n

/-- `d_pref[0] = dens[0]`, `d_pref[i] = d_pref[i-1] * dens[i]`. -/
def dPrefRust (node : Nat → F) (n : Nat) : Nat → F
  | 0 => densRust node n 0
  | i + 1 => mul (dPrefRust node n i) (densRust node n (i + 1))

/-- The backward loop `for i in (0..k).rev()` with state `(inv_acc, suff, total)`. -/
def backLoop (node ys : Nat → F) (n : Nat) (r : F) : Nat → F → F → F → F
  | 0, _, _, total => total
  | i + 1, invAcc, suff, total =>
    let dInv := if i > 0 then mul invAcc (dPrefRust node n (i - 1)) else invAcc
    let invAcc' := mul invAcc (densRust node n i)
    let total' := add total (mul (mul (ys i) dInv) (mul (prefRust node r i) suff))
    let suff' := mul suff (sub r (node i))
    backLoop node ys n r i invAcc' suff' total'

/-- `interpolate_at` with `xs[i] = node i` and `evals[i] = ys i`, `i < n`. -/
def interpRust (node ys : Nat → F) (n : Nat) (r : F) : F :=
  if n = 0 then zero
  else if n = 1 then ys 0
  else backLoop node ys n r n (LawfulField.inv (dPrefRust node n (n - 1))) one zero

end Rust

/-! ## 2. Agreement with the Lagrange formula -/

section Agree

variable {F : Type} [LawfulField F]

theorem inv_one : LawfulField.inv (one : F) = one := by
  have h := LawfulField.mul_inv_cancel (one : F) (fun h => LawfulIntegralDomain.zero_ne_one h.symm)
  rw [one_mul] at h
  exact h

theorem inv_mul {a b : F} (ha : a ≠ zero) (hb : b ≠ zero) :
    LawfulField.inv (mul a b) = mul (LawfulField.inv a) (LawfulField.inv b) := by
  have hab := LawfulIntegralDomain.mul_ne_zero ha hb
  apply LawfulIntegralDomain.mul_left_cancel hab
  rw [LawfulField.mul_inv_cancel _ hab, mul_assoc, ← mul_assoc b, mul_comm b,
    mul_assoc (LawfulField.inv a), LawfulField.mul_inv_cancel _ hb, mul_one,
    LawfulField.mul_inv_cancel _ ha]

private theorem sumTo_mul_left_aux (c : F) (f : Nat → F) : ∀ n,
    mul c (sumTo f n) = sumTo (fun i => mul c (f i)) n
  | 0 => LawfulCommRing.mul_zero c
  | n + 1 => by
    show mul c (add (sumTo f n) (f n)) = add (sumTo _ n) (mul c (f n))
    rw [left_distrib, sumTo_mul_left_aux c f n]

theorem denLoop_eq_prodSkip (node : Nat → F) (i : Nat) :
    ∀ m, denLoop node i m = prodSkip (fun j => sub (node i) (node j)) i m
  | 0 => rfl
  | m + 1 => by
    show (if i ≠ m then mul (denLoop node i m) _ else denLoop node i m)
      = mul (prodSkip _ i m) (if m = i then one else _)
    rw [denLoop_eq_prodSkip node i m]
    by_cases h : m = i
    · rw [ite_eq_right (fun hne => hne h.symm), ite_eq_left h, mul_one]
    · rw [ite_eq_left (fun he => h he.symm), ite_eq_right h]

theorem densRust_ne_zero (node : Nat → F) (n : Nat) (hd : NodesDistinct node n) (i : Nat)
    (hi : i < n) : densRust node n i ≠ zero := by
  unfold densRust
  rw [denLoop_eq_prodSkip]
  exact prodSkip_ne_zero n (fun j hj hji hz =>
    hji (hd j i hj hi (LawfulCommRing.eq_of_sub_eq_zero hz).symm))

theorem dPrefRust_ne_zero (node : Nat → F) (n : Nat) (hd : NodesDistinct node n) :
    ∀ i, i < n → dPrefRust node n i ≠ zero
  | 0, h => densRust_ne_zero node n hd 0 h
  | i + 1, h => LawfulIntegralDomain.mul_ne_zero
      (dPrefRust_ne_zero node n hd i (Nat.lt_of_succ_lt h)) (densRust_ne_zero node n hd (i + 1) h)

/-- The prefix product is the numerator product with the skipped index at or past the end. -/
theorem prefRust_eq_prodSkip (node : Nat → F) (r : F) (i : Nat) :
    ∀ m, m ≤ i → prefRust node r m = prodSkip (fun j => sub r (node j)) i m
  | 0, _ => rfl
  | m + 1, h => by
    show mul (prefRust node r m) (sub r (node m)) = mul (prodSkip _ i m) (if m = i then one else _)
    rw [prefRust_eq_prodSkip node r i m (Nat.le_of_succ_le h), ite_eq_right (by omega)]

/-- What `backLoop` adds per unit of `suff`: the partial interpolant over the first `k` nodes,
with the denominators taken over all `n`. -/
def backSum (node ys : Nat → F) (n : Nat) (r : F) (k : Nat) : F :=
  sumTo (fun i => mul (mul (ys i) (LawfulField.inv (densRust node n i)))
    (prodSkip (fun j => sub r (node j)) i k)) k

theorem backSum_succ (node ys : Nat → F) (n : Nat) (r : F) (k : Nat) :
    backSum node ys n r (k + 1)
      = add (mul (mul (ys k) (LawfulField.inv (densRust node n k))) (prefRust node r k))
          (mul (sub r (node k)) (backSum node ys n r k)) := by
  unfold backSum
  show add (sumTo _ k) _ = _
  rw [add_comm]
  congr 1
  · show mul _ (mul (prodSkip _ k k) (if k = k then one else _)) = _
    rw [ite_eq_left rfl, mul_one, prefRust_eq_prodSkip node r k k (Nat.le_refl k)]
  · rw [sumTo_mul_left_aux]
    apply sumTo_congr
    intro i hi
    show mul _ (mul (prodSkip _ i k) (if k = i then one else _)) = _
    rw [ite_eq_right (by omega), mul_comm (prodSkip _ i k), ← mul_assoc,
      mul_comm _ (sub r (node k)), mul_assoc]

/-- **The backward loop is affine in `(suff, total)`**: with the running inverse equal to
`d_pref[k-1]⁻¹` on entry, `backLoop` returns `total + suff · backSum k`. -/
theorem backLoop_eq (node ys : Nat → F) (n : Nat) (r : F) (hd : NodesDistinct node n) :
    ∀ k invAcc suff total, k ≤ n →
      (∀ m, k = m + 1 → invAcc = LawfulField.inv (dPrefRust node n m)) →
      backLoop node ys n r k invAcc suff total = add total (mul suff (backSum node ys n r k))
  | 0, _, suff, total, _, _ => by
    show total = add total (mul suff zero)
    rw [LawfulCommRing.mul_zero, add_zero]
  | m + 1, invAcc, suff, total, hk, hacc => by
    have hacc := hacc m rfl
    have hm : m < n := hk
    have hdInv : (if m > 0 then mul invAcc (dPrefRust node n (m - 1)) else invAcc)
        = LawfulField.inv (densRust node n m) := by
      cases m with
      | zero => rw [ite_eq_right (Nat.lt_irrefl 0), hacc]; rfl
      | succ m' =>
        rw [ite_eq_left (Nat.succ_pos m'), hacc, Nat.add_sub_cancel]
        show mul (LawfulField.inv (mul (dPrefRust node n m') (densRust node n (m' + 1)))) _ = _
        rw [inv_mul (dPrefRust_ne_zero node n hd m' (by omega)) (densRust_ne_zero node n hd _ hm),
          mul_comm, ← mul_assoc,
          LawfulField.mul_inv_cancel _ (dPrefRust_ne_zero node n hd m' (by omega)), one_mul]
    have hacc' : ∀ m', m = m' + 1 →
        mul invAcc (densRust node n m) = LawfulField.inv (dPrefRust node n m') := by
      intro m' he
      subst he
      rw [hacc]
      show mul (LawfulField.inv (mul (dPrefRust node n m') (densRust node n (m' + 1)))) _ = _
      rw [inv_mul (dPrefRust_ne_zero node n hd m' (by omega)) (densRust_ne_zero node n hd _ hm),
        mul_assoc, mul_comm (LawfulField.inv (densRust node n (m' + 1))) (densRust node n (m' + 1)),
        LawfulField.mul_inv_cancel _ (densRust_ne_zero node n hd _ hm), mul_one]
    show backLoop node ys n r m _ _ _ = _
    rw [backLoop_eq node ys n r hd m _ _ _ (Nat.le_of_lt hm) hacc', hdInv, backSum_succ,
      add_assoc]
    congr 1
    rw [left_distrib, mul_comm (prefRust node r m) suff, ← mul_assoc, mul_comm _ suff,
      mul_assoc suff (sub r (node m)), mul_assoc suff]

/-- **The Rust evaluation is the Lagrange formula** for distinct nodes, at every `r`. -/
theorem interpRust_eq_interpAt (node ys : Nat → F) (n : Nat) (hd : NodesDistinct node n)
    (r : F) : interpRust node ys n r = interpAt node ys n r := by
  unfold interpRust
  by_cases h0 : n = 0
  · subst h0
    rfl
  rw [ite_eq_right h0]
  by_cases h1 : n = 1
  · subst h1
    rw [ite_eq_left rfl]
    show ys 0 = add zero (mul (ys 0) (mul (mul one one) (LawfulField.inv (mul one one))))
    rw [mul_one, inv_one, mul_one, mul_one, zero_add]
  rw [ite_eq_right h1, backLoop_eq node ys n r hd n _ one zero (Nat.le_refl n)
    (fun m hm => by rw [hm, Nat.add_sub_cancel]), zero_add, one_mul]
  unfold backSum interpAt
  apply sumTo_congr
  intro i _
  unfold densRust
  rw [denLoop_eq_prodSkip, mul_assoc, mul_comm (LawfulField.inv _)]

end Agree

/-! ## 3. Equal nodes: the batched inversion inverts zero -/

section Dup

variable {F : Type} [LawfulField F]

theorem backLoop_zero_acc (node ys : Nat → F) (n : Nat) (r : F) :
    ∀ k suff total, backLoop node ys n r k zero suff total = total
  | 0, _, _ => rfl
  | k + 1, suff, total => by
    show backLoop node ys n r k _ _ _ = total
    rw [LawfulCommRing.zero_mul, backLoop_zero_acc node ys n r k]
    by_cases hk : k > 0
    · rw [ite_eq_left hk, LawfulCommRing.zero_mul, LawfulCommRing.mul_zero,
        LawfulCommRing.zero_mul, add_zero]
    · rw [ite_eq_right hk, LawfulCommRing.mul_zero, LawfulCommRing.zero_mul, add_zero]

theorem dPrefRust_eq_zero (node : Nat → F) (n i : Nat) (hz : densRust node n i = zero) :
    ∀ m, i ≤ m → dPrefRust node n m = zero
  | 0, h => by
    rw [Nat.le_zero.mp h] at hz
    exact hz
  | m + 1, h => by
    show mul (dPrefRust node n m) (densRust node n (m + 1)) = zero
    by_cases him : i = m + 1
    · rw [← him, hz, LawfulCommRing.mul_zero]
    · rw [dPrefRust_eq_zero node n i hz m (by omega), LawfulCommRing.zero_mul]

/-- **Without distinct nodes the Rust evaluation collapses**: if `node i = node j` for `i ≠ j`
below `n`, `dens[i]` is zero, so is `d_pref[n-1]`, `inverse` sends it to zero and every
recovered `d_inv` is zero. -/
theorem interpRust_eq_zero_of_dup (node ys : Nat → F) (n : Nat) (r : F) (i j : Nat)
    (hi : i < n) (hj : j < n) (hij : i ≠ j) (he : node i = node j) :
    interpRust node ys n r = zero := by
  have hdens : densRust node n i = zero := by
    unfold densRust
    rw [denLoop_eq_prodSkip]
    exact prodSkip_eq_zero (fun e => hij e.symm) (by rw [he]; exact LawfulCommRing.sub_self _) n hj
  unfold interpRust
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    dPrefRust_eq_zero node n i hdens (n - 1) (by omega), LawfulField.inv_zero,
    backLoop_zero_acc]

/-- The nodes `0, 1, 1` over `Fp61`: values `1, 2, 3`, all nonzero, evaluate to `0` at `5`. -/
theorem interpRust_dup_falsifier :
    interpRust (F := Fp61) (fun i => if i = 0 then Fp61.zero else Fp61.one)
      (fun i => Fp61.ofNat (i + 1)) 3 (Fp61.ofNat 5) = Fp61.zero := by
  decide

end Dup

/-! ## 4. Sum-check soundness with the Rust evaluation -/

section Runs

variable {F : Type} [LawfulField F] [DecidableEq F]

/-- `reduce_round` with the Rust evaluation. -/
def nodeNextRust (node : Nat → F) (c : F) (msg : List F) (r : F) : F :=
  interpRust node (decodeRound c msg) (msg.length + 1) r

/-- The node-value verifier whose next claim is computed by `interpRust`. -/
def scRunRust (node : Nat → F) (Q : List F → List F) (degAt : Nat → Nat) :
    List F → F → List F → Option F
  | _, c, [] => some c
  | pref, c, r :: rs =>
    if (Q pref).length = degAt pref.length ∧ 0 < (Q pref).length
    then scRunRust node Q degAt (pref ++ [r]) (nodeNextRust node c (Q pref) r) rs
    else none

omit [DecidableEq F] in
theorem scRunRust_eq_scRunNodes (node : Nat → F) (Q : List F → List F) (degAt : Nat → Nat)
    (hd : ∀ m, NodesDistinct node (degAt m + 1)) :
    ∀ (rs pref : List F) (c : F),
      scRunRust node Q degAt pref c rs = scRunNodes node Q degAt pref c rs
  | [], _, _ => rfl
  | r :: rs, pref, c => by
    simp only [scRunRust, scRunNodes]
    by_cases hshape : (Q pref).length = degAt pref.length ∧ 0 < (Q pref).length
    · have hd' : NodesDistinct node ((Q pref).length + 1) := by
        rw [hshape.1]; exact hd pref.length
      rw [ite_eq_left hshape, ite_eq_left hshape, nodeNextRust,
        interpRust_eq_interpAt node _ _ hd' r]
      exact scRunRust_eq_scRunNodes node Q degAt hd rs (pref ++ [r]) _
    · rw [ite_eq_right hshape, ite_eq_right hshape]

/-- **Sum-check soundness for node-value messages, Rust evaluation.**
`sumcheck_sound_terms_nodes` for the verifier that computes each next claim by `interpRust`. -/
theorem sumcheck_sound_terms_rust (S : List F) (hS : S.Nodup) (node : Nat → F)
    (h0 : node 0 = zero) (h1 : node 1 = one) (N : Nat) (ts : List (Term F))
    (hvalid : TermsValid ts) (D : Nat → Nat) (hdist : ∀ m, NodesDistinct node (D m + 1))
    (hD : ∀ t, t ∈ ts → ∀ i, termDeg t i ≤ D i)
    (Q : List F → List F) (claim : F) (hfalse : claim ≠ cubeSum ts N) :
    ((tuples S N).filter
        (fun rs => decide (scRunRust node Q D [] claim rs = some (evalMle ts rs)))).length
        * S.length
      ≤ degSum D 0 N * S.length ^ N := by
  have hcongr : (tuples S N).filter
        (fun rs => decide (scRunRust node Q D [] claim rs = some (evalMle ts rs)))
      = (tuples S N).filter
        (fun rs => decide (scRunNodes node Q D [] claim rs = some (evalMle ts rs))) := by
    apply List.filter_congr
    intro rs _
    rw [scRunRust_eq_scRunNodes node Q D hdist rs [] claim]
  rw [hcongr]
  exact sumcheck_sound_terms_nodes S hS node h0 h1 N ts hvalid D hdist hD Q claim hfalse

end Runs

end Dsig.Piop.Twist
