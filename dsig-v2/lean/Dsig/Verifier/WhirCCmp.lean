-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WhirCFibers

/-! # The compiled WHIR verifier's recovered leaves

In the last round a leaf of `2^k` values may be sent without one of them; the verifier solves for the
missing value from the value the leaf folds to.

* `wdot`, `foldWts`: a weighted sum, and the weights with which the fold of a fiber is one.
  `foldLeaf_wdot`: the fold of a fiber is the weighted sum of its values. `foldWts_sum`: the weights
  add up to one.
* `pivotOf`, `recoverL`: the position whose value is left out, and the leaf with that value solved
  for. `wdot_recoverL`: the recovered leaf has the weighted sum it was solved for.
* `cmpCheck_frame`: `cmpCheck`, when it ends live, found the opening's lengths to be the round's and
  only appended to the scratch lists.
* `wGo_model`, `pivotGo_model`, `recoverLeaf_model`: the code's loops compute `foldWts`, `pivotOf`
  and `recoverL`.
-/

namespace Dsig.Verifier.WhirCModel

set_option autoImplicit false

open Dsig.Verifier.WhirC
open Dsig.Piop CommRingOps
open Dsig.Crypto

section model

variable {F Dg S : Type} [LawfulField F] [DecidableEq F] [DecidableEq Dg]
variable (W : World F Dg S) (words : List UInt64) (claims : List (List F × F)) (pf : Proof F Dg)

/-- `Σ_s w_s a_s` over the common length. -/
def wdot : List F → List F → F
  | w :: ws, a :: as => add (mul w a) (wdot ws as)
  | _, _ => zero

/-- The weights of the fold of a fiber of `2^n` values by `rs` (`fold_fiber_weights_into`): the
fold is their weighted sum of the fiber's values. `xi`, `zi` are the inverses of the fiber's first
point and of its generator. -/
def foldWts : List F → F → F → List F
  | [], _, _ => [one]
  | r :: rs, xi, zi =>
    (List.range (foldWts rs (mul xi xi) (mul zi zi)).length).map (fun s =>
        mul ((foldWts rs (mul xi xi) (mul zi zi)).getD s zero)
          (add Whir.inv2 (mul r (mul (mul xi Whir.inv2) (ringPow zi s)))))
      ++ (List.range (foldWts rs (mul xi xi) (mul zi zi)).length).map (fun s =>
        mul ((foldWts rs (mul xi xi) (mul zi zi)).getD s zero)
          (sub Whir.inv2 (mul r (mul (mul xi Whir.inv2) (ringPow zi s)))))

omit [DecidableEq F] in
theorem foldWts_length (rs : List F) (xi zi : F) : (foldWts rs xi zi).length = 2 ^ rs.length := by
  induction rs generalizing xi zi with
  | nil => rfl
  | cons r rs ih =>
    simp only [foldWts, List.length_append, List.length_map, List.length_range, ih, List.length_cons,
      Nat.pow_succ]
    omega

/-! ## Weighted sums -/

/-- `Σ_{s < n} f s`. -/
def cmp_sum (f : Nat → F) : Nat → F
  | 0 => zero
  | n + 1 => add (cmp_sum f n) (f n)

omit [DecidableEq F] in
theorem cmp_sum_congr (f g : Nat → F) : ∀ n : Nat, (∀ s, s < n → f s = g s) → cmp_sum f n = cmp_sum g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [cmp_sum]
    rw [cmp_sum_congr f g n (fun s hs => h s (by omega)), h n (by omega)]

omit [DecidableEq F] in
theorem cmp_sum_add (f g : Nat → F) : ∀ n : Nat,
    cmp_sum (fun s => add (f s) (g s)) n = add (cmp_sum f n) (cmp_sum g n)
  | 0 => (LawfulCommRing.add_zero _).symm
  | n + 1 => by
    simp only [cmp_sum]
    rw [cmp_sum_add f g n, LawfulCommRing.add_add_add_comm]

omit [DecidableEq F] in
theorem cmp_sum_zero : ∀ n : Nat, cmp_sum (fun _ => (zero : F)) n = zero
  | 0 => rfl
  | n + 1 => by simp only [cmp_sum]; rw [cmp_sum_zero n, LawfulCommRing.add_zero]

omit [DecidableEq F] in
/-- A sum with one term taken out. -/
theorem cmp_sum_split (f : Nat → F) (p : Nat) : ∀ n : Nat, p < n →
    cmp_sum f n = add (cmp_sum (fun s => if s = p then zero else f s) n) (f p)
  | 0, h => absurd h (by omega)
  | n + 1, h => by
    simp only [cmp_sum]
    by_cases hp : n = p
    · subst hp
      rw [ite_eq_left rfl, LawfulCommRing.add_zero]
      congr 1
      exact cmp_sum_congr _ _ n (fun s hs => (ite_eq_right (by omega)).symm)
    · rw [ite_eq_right hp, cmp_sum_split f p n (by omega), LawfulCommRing.add_assoc, LawfulCommRing.add_assoc,
        LawfulCommRing.add_comm (f p)]

omit [DecidableEq F] in
theorem cmp_foldl_filter (f : Nat → F) (p : Nat) : ∀ n : Nat,
    ((List.range n).filter fun s => decide (s ≠ p)).foldl (fun acc s => add acc (f s)) zero
      = cmp_sum (fun s => if s = p then zero else f s) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.foldl_append, cmp_foldl_filter f p n]
    simp only [cmp_sum]
    by_cases hp : n = p
    · simp [hp, LawfulCommRing.add_zero]
    · simp [hp]

omit [DecidableEq F] in
theorem cmp_wdot_append : ∀ (u a v b : List F), u.length = a.length →
    wdot (u ++ v) (a ++ b) = add (wdot u a) (wdot v b)
  | [], [], v, b, _ => by simp only [List.nil_append, wdot]; rw [LawfulCommRing.zero_add]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | w :: u, x :: a, v, b, h => by
    simp only [List.cons_append, wdot]
    rw [cmp_wdot_append u a v b (by simpa using h), LawfulCommRing.add_assoc]

omit [DecidableEq F] in
theorem cmp_wdot_range (g h : Nat → F) : ∀ n : Nat,
    wdot ((List.range n).map g) ((List.range n).map h) = cmp_sum (fun s => mul (g s) (h s)) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, cmp_wdot_append _ _ _ _ (by simp),
      cmp_wdot_range g h n]
    simp only [List.map_cons, List.map_nil, wdot, cmp_sum]
    rw [LawfulCommRing.add_zero]

omit [DecidableEq F] in
theorem cmp_eq_map (l : List F) (n : Nat) (hn : l.length = n) :
    l = (List.range n).map (fun s => l.getD s zero) := by
  subst hn
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact (getD_lt l i zero h1).symm

omit [DecidableEq F] in
theorem cmp_wdot_sum (u a : List F) (n : Nat) (hu : u.length = n) (ha : a.length = n) :
    wdot u a = cmp_sum (fun s => mul (u.getD s zero) (a.getD s zero)) n := by
  conv => lhs; rw [cmp_eq_map u n hu, cmp_eq_map a n ha]
  exact cmp_wdot_range _ _ n

omit [DecidableEq F] in
/-- **The fold of a fiber is the weighted sum of its values.** -/
theorem foldLeaf_wdot (rs : List F) (xi zi : F) (l : List F) (hl : l.length = 2 ^ rs.length) :
    foldLeaf rs xi zi l = [wdot (foldWts rs xi zi) l] := by
  induction rs generalizing xi zi l with
  | nil =>
    match l, hl with
    | [a], _ =>
      simp only [foldLeaf, foldWts, wdot]
      rw [LawfulCommRing.one_mul, LawfulCommRing.add_zero]
  | cons r rs ih =>
    have hw := foldWts_length rs (mul xi xi) (mul zi zi)
    have hl2 : l.length = 2 ^ rs.length + 2 ^ rs.length := by
      rw [hl, List.length_cons, Nat.pow_succ]; omega
    have hh : l.length / 2 = 2 ^ rs.length := by omega
    simp only [foldLeaf]
    rw [ih _ _ _ (by rw [foldLeaf1_length, hh])]
    simp only [foldWts]
    rw [hw]
    generalize foldWts rs (mul xi xi) (mul zi zi) = w at hw ⊢
    generalize 2 ^ rs.length = m at hw hl2 hh ⊢
    have hsplit : l = (List.range m).map (fun s => l.getD s zero)
        ++ (List.range m).map (fun s => l.getD (m + s) zero) := by
      conv => lhs; rw [cmp_eq_map l _ hl2, List.range_add, List.map_append, List.map_map]
      rfl
    congr 1
    conv => rhs; rw [hsplit]
    rw [cmp_wdot_append _ _ _ _ (by simp), cmp_wdot_range, cmp_wdot_range, ← cmp_sum_add,
      cmp_wdot_sum _ _ m hw (by rw [foldLeaf1_length, hh])]
    apply cmp_sum_congr
    intro s hs
    unfold foldLeaf1
    rw [hh, getD_map_range _ _ _ _ hs, Nat.add_comm s m]
    generalize w.getD s zero = c
    generalize l.getD s zero = a
    generalize l.getD (m + s) zero = b
    generalize mul (mul xi Whir.inv2) (ringPow zi s) = d
    generalize (Whir.inv2 : F) = i
    field_alg

omit [DecidableEq F] in
theorem cmp_getD_replicate (n s : Nat) (h : s < n) : (List.replicate n (one : F)).getD s zero = one := by
  rw [getD_lt _ _ _ (by simpa using h)]; simp

omit [DecidableEq F] in
/-- The fold of the constant `1` is `1`. -/
theorem cmp_foldLeaf_one (h2 : (add one one : F) ≠ zero) (rs : List F) (xi zi : F) :
    foldLeaf rs xi zi (List.replicate (2 ^ rs.length) one) = [one] := by
  induction rs generalizing xi zi with
  | nil => rfl
  | cons r rs ih =>
    have hh : (List.replicate (2 ^ (r :: rs).length) (one : F)).length / 2 = 2 ^ rs.length := by
      rw [List.length_replicate, List.length_cons, Nat.pow_succ]; omega
    have hone : foldLeaf1 r xi zi (List.replicate (2 ^ (r :: rs).length) one)
        = List.replicate (2 ^ rs.length) one := by
      unfold foldLeaf1
      rw [hh]
      apply List.ext_getElem
      · simp
      · intro s h1 _
        have hs : s < 2 ^ rs.length := by simpa using h1
        have hm : 2 ^ (r :: rs).length = 2 ^ rs.length + 2 ^ rs.length := by
          rw [List.length_cons, Nat.pow_succ]; omega
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        rw [cmp_getD_replicate _ _ (by omega), cmp_getD_replicate _ _ (by omega), LawfulCommRing.sub_self,
          LawfulCommRing.zero_mul, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
        exact LawfulField.mul_inv_cancel _ h2
    simp only [foldLeaf]
    rw [hone]
    exact ih _ _

omit [DecidableEq F] in
/-- **The weights add up to one** (the fold of the constant `1` is `1`), in odd characteristic. -/
theorem foldWts_sum (h2 : (add one one : F) ≠ zero) (rs : List F) (xi zi : F) :
    wdot (foldWts rs xi zi) (List.replicate (2 ^ rs.length) one) = one := by
  have h := foldLeaf_wdot rs xi zi (List.replicate (2 ^ rs.length) one) (by simp)
  rw [cmp_foldLeaf_one h2] at h
  exact (List.cons.inj h).1.symm

/-! ## A leaf sent without one value -/

/-- The largest `p < n` whose weight is not zero, `0` when no `p ≥ 1` has one (`fold_fiber_pivot`). -/
def pivotOf (ws : List F) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => if ws.getD (n + 1) zero = zero then pivotOf ws (n + 1) else n + 1

/-- Value `s` of a leaf sent without its value at `pv`: the `s`-th sent value before the pivot, the
`(s - 1)`-th after it. -/
def reducedL (red : Nat → F) (pv s : Nat) : F := red (if s < pv then s else s - 1)

/-- **A leaf sent without its pivot value, recovered** (`recover_folded_leaf`): the leaf of
`ws.length` values that has the sent values `red` off the pivot and, at the pivot, the value that
makes the weighted sum `e`. -/
def recoverL (ws : List F) (red : Nat → F) (e : F) : List F :=
  (List.range ws.length).map fun s =>
    if s = pivotOf ws ws.length then
      mul (sub e (((List.range ws.length).filter fun s' => decide (s' ≠ pivotOf ws ws.length)).foldl
          (fun acc s' => add acc (mul (ws.getD s' zero) (reducedL red (pivotOf ws ws.length) s'))) zero))
        (LawfulField.inv (ws.getD (pivotOf ws ws.length) zero))
    else reducedL red (pivotOf ws ws.length) s

theorem recoverL_length (ws : List F) (red : Nat → F) (e : F) : (recoverL ws red e).length = ws.length := by
  simp [recoverL]

theorem cmp_pivotOf_lt (ws : List F) : ∀ n : Nat, 0 < n → pivotOf ws n < n
  | 0, h => h
  | 1, _ => by simp [pivotOf]
  | n + 2, _ => by
    have ih := cmp_pivotOf_lt ws (n + 1) (by omega)
    simp only [pivotOf]
    split <;> omega

/-- A pivot of weight zero leaves no weight that is not zero. -/
theorem cmp_pivotOf_zero (ws : List F) : ∀ n : Nat, ws.getD (pivotOf ws n) zero = zero →
    ∀ s, s < n → ws.getD s zero = zero
  | 0, _, s, hs => absurd hs (by omega)
  | 1, h, s, hs => by
    obtain rfl : s = 0 := by omega
    exact h
  | n + 2, h, s, hs => by
    simp only [pivotOf] at h
    by_cases hz : ws.getD (n + 1) zero = zero
    · rw [ite_eq_left hz] at h
      by_cases hsn : s = n + 1
      · rw [hsn]; exact hz
      · exact cmp_pivotOf_zero ws (n + 1) h s (by omega)
    · rw [ite_eq_right hz] at h
      exact absurd h hz

/-- **The recovered leaf has the weighted sum it was solved for**, when the weights do not add up
to zero. -/
theorem wdot_recoverL (ws : List F) (red : Nat → F) (e : F)
    (hne : wdot ws (List.replicate ws.length one) ≠ zero) : wdot ws (recoverL ws red e) = e := by
  have hpos : 0 < ws.length := by
    cases ws with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hlt := cmp_pivotOf_lt ws ws.length hpos
  have hpv : ws.getD (pivotOf ws ws.length) zero ≠ zero := by
    intro h0
    apply hne
    have hall := cmp_pivotOf_zero ws ws.length h0
    rw [cmp_wdot_sum _ _ ws.length rfl (by simp)]
    refine Eq.trans (cmp_sum_congr (F := F) _ (fun _ => zero) _ ?_) (cmp_sum_zero (F := F) _)
    intro s hs
    rw [hall s hs, LawfulCommRing.zero_mul]
  rw [cmp_wdot_sum _ _ ws.length rfl (recoverL_length ws red e), cmp_sum_split _ _ _ hlt]
  unfold recoverL
  rw [getD_map_range _ _ _ _ hlt, ite_eq_left rfl, cmp_foldl_filter]
  have hsum : cmp_sum (fun s => if s = pivotOf ws ws.length then zero else
        mul (ws.getD s zero) (((List.range ws.length).map fun s =>
          if s = pivotOf ws ws.length then
            mul (sub e (cmp_sum (fun s => if s = pivotOf ws ws.length then zero
                else mul (ws.getD s zero) (reducedL red (pivotOf ws ws.length) s)) ws.length))
              (LawfulField.inv (ws.getD (pivotOf ws ws.length) zero))
          else reducedL red (pivotOf ws ws.length) s).getD s zero)) ws.length
      = cmp_sum (fun s => if s = pivotOf ws ws.length then zero
          else mul (ws.getD s zero) (reducedL red (pivotOf ws ws.length) s)) ws.length := by
    apply cmp_sum_congr
    intro s hs
    by_cases hp : s = pivotOf ws ws.length
    · rw [ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp, ite_eq_right hp, getD_map_range _ _ _ _ hs, ite_eq_right hp]
  rw [hsum]
  generalize cmp_sum (F := F) _ ws.length = part
  generalize ws.getD (pivotOf ws ws.length) zero = c at hpv ⊢
  have ha : mul c (mul (sub e part) (LawfulField.inv c)) = mul (mul c (LawfulField.inv c)) (sub e part) := by
    field_alg
  rw [ha, LawfulField.mul_inv_cancel c hpv, LawfulCommRing.one_mul, LawfulCommRing.add_sub_cancel_left]

/-! ## The frame of `cmpCheck` -/

/-- `t` is live and `t'`'s lists are `t`'s with entries appended, as many digests as words. -/
def cmp_Grew (t t' : Tok F Dg S) : Prop :=
  t.err = 0 ∧ ∃ (xs : List F) (ys : List UInt64) (zs : List Dg),
    t'.s = t.s ++ xs ∧ t'.ws = t.ws ++ ys ∧ t'.ds = t.ds ++ zs ∧ ys.length = zs.length
      ∧ (t'.ws.length < cap ∨ ys = [])

omit [LawfulField F] [DecidableEq F] [DecidableEq Dg] in
theorem cmp_Grew.refl {t : Tok F Dg S} (h : t.err = 0) : cmp_Grew t t :=
  ⟨h, [], [], [], by simp, by simp, by simp, rfl, Or.inr rfl⟩

omit [LawfulField F] [DecidableEq F] [DecidableEq Dg] in
theorem cmp_Grew.trans {t t' t'' : Tok F Dg S} (h1 : cmp_Grew t t') (h2 : cmp_Grew t' t'') : cmp_Grew t t'' := by
  obtain ⟨h0, xs, ys, zs, hs, hw, hd, hz, hc⟩ := h1
  obtain ⟨_, xs', ys', zs', hs', hw', hd', hz', hc'⟩ := h2
  refine ⟨h0, xs ++ xs', ys ++ ys', zs ++ zs', by rw [hs', hs, List.append_assoc],
    by rw [hw', hw, List.append_assoc], by rw [hd', hd, List.append_assoc], by simp [hz, hz'], ?_⟩
  rcases hc' with h | h
  · exact Or.inl h
  · subst h
    rcases hc with h | h
    · left; rw [hw']; simpa using h
    · right; simp [h]

omit [LawfulField F] [DecidableEq F] [DecidableEq Dg] in
theorem cmp_Grew.of_pushed {t t' : Tok F Dg S} {xs : List F} (h : Pushed t t' xs) (h0 : t.err = 0) :
    cmp_Grew t t' :=
  ⟨h0, xs, [], [], h.s, by rw [h.ws]; simp, by rw [h.ds]; simp, rfl, Or.inr rfl⟩

omit [LawfulField F] [DecidableEq F] [DecidableEq Dg] in
theorem cmp_Grew.of_pushedWD {t t' : Tok F Dg S} {ys : List UInt64} {zs : List Dg} (h : PushedWD t t' ys zs) :
    cmp_Grew t t' :=
  ⟨h.live, [], ys, zs, by rw [h.s]; simp, h.ws, h.ds, h.len, h.cap⟩

omit [LawfulField F] [DecidableEq F] [DecidableEq Dg] in
theorem cmp_forN_grew (f : UInt64 → Tok F Dg S → Tok F Dg S)
    (hf : ∀ j t, (f j t).err = 0 → cmp_Grew t (f j t)) (i n : UInt64) (t : Tok F Dg S)
    (hl : (forN f i n t).err = 0) : cmp_Grew t (forN f i n t) := by
  generalize hk : n.toNat = k
  induction k generalizing i n t with
  | zero =>
    rw [forN_zero f i n t hk] at hl ⊢
    exact cmp_Grew.refl hl
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    rw [forN] at hl ⊢
    simp only [hn, ↓reduceDIte] at hl ⊢
    have h := ih (i + 1) (n - 1) (f i t) hl (by rw [toNat_pred hn]; omega)
    exact (hf i t h.1).trans h

/-- A `wLayer` that ends live only pushed elements onto a live token, and kept its room. -/
theorem cmp_wLayer_grew (t0 : Tok F Dg S) (src : UInt64) (r : V W words claims pf)
    (sign scale zinv s n : UInt64) (t : Tok F Dg S)
    (hl : (wLayer t0 src r sign scale zinv s n t).err = 0) :
    (∃ xs, Pushed t (wLayer t0 src r sign scale zinv s n t) xs) ∧ t.err = 0
      ∧ (t.s.length < cap → (wLayer t0 src r sign scale zinv s n t).s.length < cap) := by
  generalize hk : n.toNat = k
  induction k generalizing scale s n t with
  | zero =>
    rw [wLayer] at hl ⊢
    simp only [not_pos_of_toNat_zero hk, ↓reduceDIte] at hl ⊢
    exact ⟨⟨_, Pushed.refl t⟩, hl, id⟩
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    rw [wLayer] at hl ⊢
    simp only [hn, ↓reduceDIte] at hl ⊢
    obtain ⟨⟨xs, hp⟩, h0, hcap⟩ := ih _ _ _ _ hl (by rw [toNat_pred hn]; omega)
    obtain ⟨hp1, h01, hcap1⟩ := pushM_pushed h0
    exact ⟨⟨_, hp1.trans hp⟩, h01, fun _ => hcap hcap1⟩

/-- A `wGo` that ends live only pushed elements onto a live token, and kept its room. -/
theorem cmp_wGo_grew (rb xinv zinv u n src : UInt64) (t : Tok F Dg S)
    (hl : (wGo (H := V W words claims pf) rb xinv zinv u n src t).err = 0) :
    (∃ xs, Pushed t (wGo (H := V W words claims pf) rb xinv zinv u n src t) xs) ∧ t.err = 0
      ∧ (t.s.length < cap → (wGo (H := V W words claims pf) rb xinv zinv u n src t).s.length < cap) := by
  generalize hk : n.toNat = k
  induction k generalizing u n src t with
  | zero =>
    rw [wGo] at hl ⊢
    simp only [not_pos_of_toNat_zero hk, ↓reduceDIte] at hl ⊢
    exact ⟨⟨_, Pushed.refl t⟩, hl, id⟩
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    rw [wGo] at hl ⊢
    simp only [hn, ↓reduceDIte] at hl ⊢
    obtain ⟨⟨xs, hp⟩, h2, hcap⟩ := ih _ _ _ _ hl (by rw [toNat_pred hn]; omega)
    obtain ⟨⟨xs2, hp2⟩, h1, hcap2⟩ := cmp_wLayer_grew W words claims pf _ _ _ _ _ _ _ _ _ h2
    obtain ⟨⟨xs1, hp1⟩, h0, hcap1⟩ := cmp_wLayer_grew W words claims pf _ _ _ _ _ _ _ _ _ h1
    exact ⟨⟨_, (hp1.trans hp2).trans hp⟩, h0, fun h => hcap (hcap2 (hcap1 h))⟩

theorem cmp_recoverLeaf_grew (r rbase wb width : UInt64) (e : V W words claims pf) (t : Tok F Dg S)
    (hl : (recoverLeaf r rbase wb width e t).err = 0) : cmp_Grew t (recoverLeaf r rbase wb width e t) := by
  unfold recoverLeaf at hl ⊢
  exact cmp_forN_grew _ (fun _ _ h => by
    obtain ⟨hp, h0, _⟩ := pushM_pushed h
    exact cmp_Grew.of_pushed hp h0) _ _ _ hl

/-- **An opening of leaves without their pivot values, checked.** When `cmpCheck` ends live, it
started live, the lengths of the opening are the round's (`cmpShapeOk`), and the lists only grew. -/
theorem cmpCheck_frame (hrf : RootFrame W words claims pf) (fb i cb qb nq : UInt64) (t : Tok F Dg S)
    (hl : (cmpCheck (H := V W words claims pf) fb i cb qb nq t).err = 0) :
    t.err = 0 ∧ cmpShapeOk (V W words claims pf) i nq = true
      ∧ (∃ xs, (cmpCheck (H := V W words claims pf) fb i cb qb nq t).s = t.s ++ xs)
      ∧ (∃ ys zs, (cmpCheck (H := V W words claims pf) fb i cb qb nq t).ws = t.ws ++ ys
          ∧ (cmpCheck (H := V W words claims pf) fb i cb qb nq t).ds = t.ds ++ zs ∧ ys.length = zs.length)
      ∧ ((cmpCheck (H := V W words claims pf) fb i cb qb nq t).ws.length < cap
          ∨ (cmpCheck (H := V W words claims pf) fb i cb qb nq t).ws = t.ws) := by
  by_cases hs : cmpShapeOk (V W words claims pf) i nq = true
  · have hg : cmp_Grew t (cmpCheck (H := V W words claims pf) fb i cb qb nq t) := by
      unfold cmpCheck at hl ⊢
      rw [ite_eq_left hs] at hl ⊢
      dsimp only at hl ⊢
      obtain ⟨ys, zs, h2⟩ := hrf _ _ _ _ _ hl
      refine (cmp_forN_grew _ (fun j t' h => ?_) _ _ _ h2.live).trans (cmp_Grew.of_pushedWD h2)
      have h4 := pushDM_pushedWD h
      have h3 := cmp_recoverLeaf_grew W words claims pf _ _ _ _ _ _ h4.live
      obtain ⟨⟨_, hp2⟩, h1, _⟩ := cmp_wGo_grew W words claims pf _ _ _ _ _ _ _ h3.1
      obtain ⟨hp1, h0, _⟩ := pushM_pushed h1
      exact ((cmp_Grew.of_pushed (hp1.trans hp2) h0).trans h3).trans (cmp_Grew.of_pushedWD h4)
    obtain ⟨h0, xs, ys, zs, h1, h2, h3, h4, h5⟩ := hg
    refine ⟨h0, hs, ⟨xs, h1⟩, ⟨ys, zs, h2, h3, h4⟩, ?_⟩
    rcases h5 with h | h
    · exact Or.inl h
    · right; rw [h2, h]; simp
  · unfold cmpCheck at hl
    rw [ite_eq_right hs] at hl
    exact absurd hl (failM_dead _ _)

/-! ## The code computes the weights, the pivot and the recovered leaf -/

/-- **A half step of the weights**: when it ends live, `wLayer` pushed the `n` weights from `src + s`
times `1/2 + r c_i` (`sign = 0`) or `1/2 - r c_i`, `c_i = scale zinv^i`. -/
theorem cmp_wLayer_pushed (hW : EmbHom W) (t0 : Tok F Dg S) (src : UInt64) (r : V W words claims pf)
    (sign scale zinv s n : UInt64) (t : Tok F Dg S)
    (hsrc : src.toNat + s.toNat + n.toNat ≤ t0.s.length) (hcap0 : t0.s.length < cap)
    (hl : (wLayer t0 src r sign scale zinv s n t).err = 0) :
    Pushed t (wLayer t0 src r sign scale zinv s n t)
      ((List.range n.toNat).map fun i =>
        mul (t0.s.getD (src.toNat + (s.toNat + i)) zero)
          (if sign = 0 then add Whir.inv2 (mul (toF r) (mul (W.emb scale) (ringPow (W.emb zinv) i)))
            else sub Whir.inv2 (mul (toF r) (mul (W.emb scale) (ringPow (W.emb zinv) i))))) := by
  have hc : cap < 2 ^ 33 := by decide
  generalize hk : n.toNat = k
  rw [hk] at hsrc
  induction k generalizing scale s n t with
  | zero =>
    rw [wLayer]
    simp only [not_pos_of_toNat_zero hk, ↓reduceDIte]
    exact Pushed.refl t
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    have hs1 : (s + 1).toNat = s.toNat + 1 := by
      rw [toNat_add_lt _ _ (by rw [toNat_one]; omega), toNat_one]
    rw [wLayer] at hl ⊢
    simp only [hn, ↓reduceDIte] at hl ⊢
    obtain ⟨_, h0, _⟩ := cmp_wLayer_grew W words claims pf _ _ _ _ _ _ _ _ _ hl
    have hp := ih _ (s + 1) (n - 1) _ hl (by rw [hs1]; omega) (by rw [toNat_pred hn]; omega)
    obtain ⟨hp1, _, _⟩ := pushM_pushed h0
    have hgoal := hp1.trans hp
    have hss : (src + s).toNat = src.toNat + s.toNat := toNat_add_lt _ _ (by omega)
    have ha : getM t0 (src + s) = t0.s.getD (src.toNat + (s.toNat + 0)) zero := by
      unfold getM; rw [hss, Nat.add_zero]
    have hhead : (Ops.mul (Ops.get (H := V W words claims pf) t0 (src + s))
          (if (sign == 0) = true then
            Ops.add (Ops.mulF (Ops.one : V W words claims pf) inv2W) (Ops.mulF r scale)
          else Ops.sub (Ops.mulF (Ops.one : V W words claims pf) inv2W) (Ops.mulF r scale)) : V W words claims pf)
        = (mul (t0.s.getD (src.toNat + (s.toNat + 0)) zero)
          (if sign = 0 then add Whir.inv2 (mul (toF r) (mul (W.emb scale) (ringPow (W.emb zinv) 0)))
            else sub Whir.inv2 (mul (toF r) (mul (W.emb scale) (ringPow (W.emb zinv) 0)))) : F) := by
      rw [← ha]
      simp only [ringPow, LawfulCommRing.mul_one]
      have h1 : (Whir.inv2 : F) = mul one (W.emb inv2W) := by rw [hW.inv2, LawfulCommRing.one_mul]
      rw [h1]
      by_cases hsg : sign = 0
      · rw [ite_eq_left hsg, ite_eq_left (beq_iff_eq.2 hsg)]; rfl
      · rw [ite_eq_right hsg, ite_eq_right (fun h => hsg (beq_iff_eq.1 h))]; rfl
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, ← hhead]
    refine Eq.mp (congrArg (Pushed t _) ?_) hgoal
    refine congrArg (List.cons _) ?_
    apply List.map_congr_left
    intro i _
    have e : s.toNat + 1 + i = s.toNat + Nat.succ i := by omega
    have hm : W.emb (Ops.fmul (V W words claims pf) scale zinv) = mul (W.emb scale) (W.emb zinv) := hW.mul _ _
    simp only [Function.comp, hs1, e, hm, ringPow, LawfulCommRing.mul_assoc]

/-- **`wGo` computes `foldWts`.** On a token whose scratch list ends with the `2^u` weights (at
`src`) of the `u` challenges from `rb + n`, when `wGo` ends live it only pushed elements onto a live
token, and the scratch list ends with the weights of the `n + u` challenges from `rb`. -/
theorem wGo_model (hW : EmbHom W) (rb xinv zinv u n src : UInt64) (t : Tok F Dg S)
    (hun : u.toNat + n.toNat ≤ 16) (hrb : rb.toNat + n.toNat + u.toNat ≤ t.s.length)
    (hcap : t.s.length < cap) (hsrc : src.toNat + 2 ^ u.toNat = t.s.length)
    (hws : sl t.s src.toNat (2 ^ u.toNat) = foldWts (sl t.s (rb.toNat + n.toNat) u.toNat)
      (ringPow (W.emb xinv) (2 ^ n.toNat)) (ringPow (W.emb zinv) (2 ^ n.toNat)))
    (hl : (wGo (H := V W words claims pf) rb xinv zinv u n src t).err = 0) :
    (∃ xs, Pushed t (wGo (H := V W words claims pf) rb xinv zinv u n src t) xs) ∧ t.err = 0
      ∧ (wGo (H := V W words claims pf) rb xinv zinv u n src t).s.length < cap
      ∧ 2 ^ (n.toNat + u.toNat) ≤ (wGo (H := V W words claims pf) rb xinv zinv u n src t).s.length
      ∧ sl (wGo (H := V W words claims pf) rb xinv zinv u n src t).s
          ((wGo (H := V W words claims pf) rb xinv zinv u n src t).s.length - 2 ^ (n.toNat + u.toNat))
          (2 ^ (n.toNat + u.toNat))
        = foldWts (sl t.s rb.toNat (n.toNat + u.toNat)) (W.emb xinv) (W.emb zinv) := by
  have hc : cap < 2 ^ 33 := by decide
  obtain ⟨hgr, hlive, hroom⟩ := cmp_wGo_grew W words claims pf _ _ _ _ _ _ _ hl
  refine ⟨hgr, hlive, hroom hcap, ?_⟩
  clear hgr hroom
  generalize hk : n.toNat = k
  rw [hk] at hun hrb hws
  induction k generalizing u n src t with
  | zero =>
    rw [wGo]
    simp only [not_pos_of_toNat_zero hk, ↓reduceDIte, Nat.zero_add]
    refine ⟨by omega, ?_⟩
    have e : t.s.length - 2 ^ u.toNat = src.toNat := by omega
    rw [e, hws]
    simp only [Nat.add_zero, Nat.pow_zero, ringPow, LawfulCommRing.mul_one]
  | succ k ih =>
    have hn : 0 < n := pos_of_toNat_succ hk
    have hn1 : (n - 1).toNat = k := by rw [toNat_pred hn]; omega
    have hu1 : (u + 1).toNat = u.toNat + 1 := by
      rw [toNat_add_lt _ _ (by rw [toNat_one]; omega), toNat_one]
    have hz : (0 : UInt64).toNat = 0 := rfl
    have hhalf := fib_shl u (by omega)
    have hlen : (Ops.len (H := V W words claims pf) t).toNat = t.s.length :=
      UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
    have hri : (rb + (n - 1)).toNat = rb.toNat + k := by rw [toNat_add_lt _ _ (by omega), hn1]
    rw [wGo] at hl ⊢
    simp only [hn, ↓reduceDIte] at hl ⊢
    obtain ⟨_, h2, _⟩ := cmp_wGo_grew W words claims pf _ _ _ _ _ _ _ hl
    obtain ⟨_, h1, hroom2⟩ := cmp_wLayer_grew W words claims pf _ _ _ _ _ _ _ _ _ h2
    obtain ⟨_, h0, hroom1⟩ := cmp_wLayer_grew W words claims pf _ _ _ _ _ _ _ _ _ h1
    have hcap1 := hroom1 hcap
    have hcap2 := hroom2 hcap1
    have hp1 := cmp_wLayer_pushed W words claims pf hW _ _ _ _ _ _ _ _ _ (by rw [hz, hhalf]; omega) hcap h1
    have hp2 := cmp_wLayer_pushed W words claims pf hW _ _ _ _ _ _ _ _ _
      (by rw [hz, hhalf, hp1.s, List.length_append]; omega) hcap1 h2
    have hp := hp1.trans hp2
    -- the challenge and the two powers this step uses
    have hr : toF (Ops.get (H := V W words claims pf) t (rb + (n - 1))) = t.s.getD (rb.toNat + k) zero := by
      show getM t (rb + (n - 1)) = _
      unfold getM; rw [hri]
    have hsc : W.emb (Ops.fmul (V W words claims pf) (fsqN (V W words claims pf) xinv (n - 1)) inv2W)
        = mul (ringPow (W.emb xinv) (2 ^ k)) Whir.inv2 := by
      show W.emb (W.fmul _ _) = _
      rw [hW.mul, hW.inv2, emb_fsqN W words claims pf hW, hn1]
    have hzi : W.emb (fsqN (V W words claims pf) zinv (n - 1)) = ringPow (W.emb zinv) (2 ^ k) := by
      rw [emb_fsqN W words claims pf hW, hn1]
    have hsq : ∀ x : F, mul (ringPow x (2 ^ k)) (ringPow x (2 ^ k)) = ringPow x (2 ^ (k + 1)) := by
      intro x; rw [← Whir.ringPow_sq, Whir.ringPow_sq_pow]
    have hchal : sl t.s (rb.toNat + k) (u.toNat + 1)
        = t.s.getD (rb.toNat + k) zero :: sl t.s (rb.toNat + (k + 1)) u.toNat := by
      rw [sl_succ _ _ _ (by omega), getD_lt _ _ _ (by omega)]; rfl
    have hentry : ∀ j, j < 2 ^ u.toNat → t.s.getD (src.toNat + (0 + j)) zero
        = (foldWts (sl t.s (rb.toNat + (k + 1)) u.toNat) (ringPow (W.emb xinv) (2 ^ (k + 1)))
            (ringPow (W.emb zinv) (2 ^ (k + 1)))).getD j zero := by
      intro j hj
      rw [← hws, sl_getD _ _ _ _ _ hj, Nat.zero_add]
    have hsll : (sl t.s (rb.toNat + (k + 1)) u.toNat).length = u.toNat := sl_length _ _ _ (by omega)
    have hlist : (List.range ((1 : UInt64) <<< u).toNat).map (fun i =>
            mul (t.s.getD (src.toNat + ((0 : UInt64).toNat + i)) zero)
              (if (0 : UInt64) = 0 then
                add Whir.inv2 (mul (toF (Ops.get (H := V W words claims pf) t (rb + (n - 1))))
                  (mul (W.emb (Ops.fmul (V W words claims pf) (fsqN (V W words claims pf) xinv (n - 1)) inv2W))
                    (ringPow (W.emb (fsqN (V W words claims pf) zinv (n - 1))) i)))
              else sub Whir.inv2 (mul (toF (Ops.get (H := V W words claims pf) t (rb + (n - 1))))
                  (mul (W.emb (Ops.fmul (V W words claims pf) (fsqN (V W words claims pf) xinv (n - 1)) inv2W))
                    (ringPow (W.emb (fsqN (V W words claims pf) zinv (n - 1))) i)))))
          ++ (List.range ((1 : UInt64) <<< u).toNat).map (fun i =>
            mul ((wLayer t src (Ops.get (H := V W words claims pf) t (rb + (n - 1))) 0
                (Ops.fmul (V W words claims pf) (fsqN (V W words claims pf) xinv (n - 1)) inv2W)
                (fsqN (V W words claims pf) zinv (n - 1)) 0 ((1 : UInt64) <<< u) t).s.getD
                  (src.toNat + ((0 : UInt64).toNat + i)) zero)
              (if (1 : UInt64) = 0 then
                add Whir.inv2 (mul (toF (Ops.get (H := V W words claims pf) t (rb + (n - 1))))
                  (mul (W.emb (Ops.fmul (V W words claims pf) (fsqN (V W words claims pf) xinv (n - 1)) inv2W))
                    (ringPow (W.emb (fsqN (V W words claims pf) zinv (n - 1))) i)))
              else sub Whir.inv2 (mul (toF (Ops.get (H := V W words claims pf) t (rb + (n - 1))))
                  (mul (W.emb (Ops.fmul (V W words claims pf) (fsqN (V W words claims pf) xinv (n - 1)) inv2W))
                    (ringPow (W.emb (fsqN (V W words claims pf) zinv (n - 1))) i)))))
        = foldWts (sl t.s (rb.toNat + k) (u.toNat + 1)) (ringPow (W.emb xinv) (2 ^ k))
            (ringPow (W.emb zinv) (2 ^ k)) := by
      rw [hchal]
      have h10 : ¬ (1 : UInt64) = 0 := by decide
      simp only [foldWts, foldWts_length, hsq, hsll, hhalf, h10, ↓reduceIte]
      congr 1
      · apply List.map_congr_left
        intro j hj
        rw [hz, hentry j (List.mem_range.1 hj), hr, hsc, hzi]
      · apply List.map_congr_left
        intro j hj
        have hj' := List.mem_range.1 hj
        rw [hz, hp1.s, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD, hentry j hj', hr, hsc, hzi]
    rw [hlist] at hp
    clear hp1 hp2 hlist hentry
    revert hl h2 hcap2 hp
    generalize wLayer (H := V W words claims pf) _ src _ 1 _ _ 0 _ _ = t2
    intro hl h2 hcap2 hp
    have hfl : (foldWts (sl t.s (rb.toNat + k) (u.toNat + 1)) (ringPow (W.emb xinv) (2 ^ k))
        (ringPow (W.emb zinv) (2 ^ k))).length = 2 ^ (u.toNat + 1) := by
      rw [foldWts_length, sl_length _ _ _ (by omega)]
    have hlen2 : t2.s.length = t.s.length + 2 ^ (u.toNat + 1) := by
      rw [hp.s, List.length_append, hfl]
    have hsl2 : sl t2.s t.s.length (2 ^ (u.toNat + 1))
        = foldWts (sl t.s (rb.toNat + k) (u.toNat + 1)) (ringPow (W.emb xinv) (2 ^ k))
            (ringPow (W.emb zinv) (2 ^ k)) := by
      rw [hp.s, ← hfl]; exact sl_append_right _ _
    have h := ih (u + 1) (n - 1) (Ops.len (H := V W words claims pf) t) t2 hcap2
      (by rw [hlen, hu1, hlen2]) hl h2
      (by rw [hlen, hu1, hsl2, hp.s, sl_append_left _ _ _ _ (by omega)])
      (by rw [hu1, hlen2]; omega) (by rw [hu1]; omega) hn1
    have ek : k + (u + 1).toNat = k + 1 + u.toNat := by rw [hu1]; omega
    rw [ek] at h
    have hsl3 : sl t2.s rb.toNat (k + 1 + u.toNat) = sl t.s rb.toNat (k + 1 + u.toNat) := by
      rw [hp.s, sl_append_left _ _ _ _ (by omega)]
    rw [hsl3] at h
    exact h

/-- **`pivotGo` computes `pivotOf`**, for a first part of the `N` weights at `wb`. -/
theorem cmp_pivotGo (t : Tok F Dg S) (wb n : UInt64) (N : Nat) (hnN : n.toNat ≤ N)
    (hwb : wb.toNat + N ≤ t.s.length) (hcap : t.s.length < cap) :
    (pivotGo (H := V W words claims pf) t wb n).toNat = pivotOf (sl t.s wb.toNat N) n.toNat := by
  have hc : cap < 2 ^ 33 := by decide
  generalize hk : n.toNat = k
  induction k generalizing n with
  | zero =>
    have h1 : ¬ 1 < n := fun h => by have := UInt64.lt_iff_toNat_lt.1 h; rw [toNat_one] at this; omega
    rw [pivotGo]
    simp only [h1, ↓reduceDIte]
    rfl
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : ¬ 1 < n := fun h => by have := UInt64.lt_iff_toNat_lt.1 h; rw [toNat_one] at this; omega
      rw [pivotGo]
      simp only [h1, ↓reduceDIte]
      rfl
    | succ k =>
      have h1 : 1 < n := UInt64.lt_iff_toNat_lt.2 (by rw [toNat_one]; omega)
      have hn1 : (n - 1).toNat = k + 1 := by rw [toNat_pred (pos_of_toNat_succ hk)]; omega
      have hg : getM t (wb + (n - 1)) = (sl t.s wb.toNat N).getD (k + 1) zero := by
        unfold getM
        rw [toNat_add_lt _ _ (by omega), hn1, sl_getD _ _ _ _ _ (by omega)]
      rw [pivotGo]
      simp only [h1, ↓reduceDIte, pivotOf]
      have hcond : (Ops.isZero (Ops.get (H := V W words claims pf) t (wb + (n - 1))) == 1) = true
          ↔ (sl t.s wb.toNat N).getD (k + 1) zero = zero := by
        show ((if getM t (wb + (n - 1)) = zero then (1 : UInt64) else 0) == 1) = true ↔ _
        rw [hg]
        by_cases h : (sl t.s wb.toNat N).getD (k + 1) zero = zero
        · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
        · rw [ite_eq_right h]; exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩
      by_cases h : (sl t.s wb.toNat N).getD (k + 1) zero = zero
      · rw [ite_eq_left h, ite_eq_left (hcond.2 h)]
        exact ih (n - 1) (by omega) hn1
      · rw [ite_eq_right h, ite_eq_right (mt hcond.1 h)]
        exact hn1

/-- **`pivotGo` computes `pivotOf`** of the `n` weights at `wb`. -/
theorem pivotGo_model (t : Tok F Dg S) (wb n : UInt64) (hwb : wb.toNat + n.toNat ≤ t.s.length)
    (hcap : t.s.length < cap) :
    (pivotGo (H := V W words claims pf) t wb n).toNat = pivotOf (sl t.s wb.toNat n.toNat) n.toNat :=
  cmp_pivotGo W words claims pf t wb n n.toNat (Nat.le_refl _) hwb hcap

/-- A sent value read by the code, off the pivot. -/
theorem cmp_reducedAt (r rbase pv s : UInt64) (hrb : rbase.toNat + s.toNat < 2 ^ 64) (hs : s.toNat ≠ pv.toNat) :
    toF (reducedAt (H := V W words claims pf) r rbase pv s)
      = reducedL (fun j => pextM W pf 5 r (UInt64.ofNat (rbase.toNat + j))) pv.toNat s.toNat := by
  show pextM W pf 5 r (rbase + (if s < pv then s else s - 1))
    = pextM W pf 5 r (UInt64.ofNat (rbase.toNat + (if s.toNat < pv.toNat then s.toNat else s.toNat - 1)))
  congr 1
  apply UInt64.toNat_inj.1
  by_cases h : s < pv
  · have h' := UInt64.lt_iff_toNat_lt.1 h
    rw [ite_eq_left h, ite_eq_left h', toNat_add_lt _ _ hrb,
      UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]
  · have h' : ¬ s.toNat < pv.toNat := fun h1 => h (UInt64.lt_iff_toNat_lt.2 h1)
    have hp : (s - 1).toNat = s.toNat - 1 :=
      toNat_pred (UInt64.lt_iff_toNat_lt.2 (by rw [show (0 : UInt64).toNat = 0 from rfl]; omega))
    rw [ite_eq_right h, ite_eq_right h', toNat_add_lt _ _ (by omega), hp,
      UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]

/-- **`recoverLeaf` computes `recoverL`**: when it ends live it pushed, onto a live token, the leaf
recovered from the `width` weights at `wb`, the opening's extension values from `rbase` and the
fold's value `e`. -/
theorem recoverLeaf_model (r rbase wb width : UInt64) (e : V W words claims pf) (t : Tok F Dg S)
    (hwb : wb.toNat + width.toNat ≤ t.s.length) (hcap : t.s.length < cap)
    (hrb : rbase.toNat + width.toNat < 2 ^ 64)
    (hl : (recoverLeaf r rbase wb width e t).err = 0) :
    Pushed t (recoverLeaf r rbase wb width e t)
        (recoverL (sl t.s wb.toNat width.toNat)
          (fun s => pextM W pf 5 r (UInt64.ofNat (rbase.toNat + s))) (toF e))
      ∧ t.err = 0 := by
  have hc : cap < 2 ^ 33 := by decide
  have hz : (0 : UInt64).toNat = 0 := rfl
  have hpv := pivotGo_model W words claims pf t wb width hwb hcap
  unfold recoverLeaf at hl ⊢
  dsimp only at hl ⊢
  generalize pivotGo (H := V W words claims pf) t wb width = pv at hpv hl ⊢
  have hbeq : ∀ s : UInt64, (s == pv) = true ↔ s.toNat = pv.toNat := fun s => by
    rw [beq_iff_eq]; exact UInt64.toNat_inj.symm
  have hpart : toF (forN (fun s (acc : V W words claims pf) =>
        if s == pv then acc else
          Ops.add acc (Ops.mul (Ops.get t (wb + s)) (reducedAt (H := V W words claims pf) r rbase pv s)))
        0 width (Ops.zero : V W words claims pf))
      = ((List.range width.toNat).filter fun s' => decide (s' ≠ pv.toNat)).foldl
          (fun acc s' => add acc (mul ((sl t.s wb.toNat width.toNat).getD s' zero)
            (reducedL (fun s => pextM W pf 5 r (UInt64.ofNat (rbase.toNat + s))) pv.toNat s'))) zero := by
    rw [forN_nat _ (fun s (acc : V W words claims pf) =>
        (if decide (s ≠ pv.toNat) then add (toF acc) (mul ((sl t.s wb.toNat width.toNat).getD s zero)
          (reducedL (fun s => pextM W pf 5 r (UInt64.ofNat (rbase.toNat + s))) pv.toNat s)) else toF acc : F))
      0 width _ (by rw [hz]; have := width.toNat_lt; omega)]
    · rw [hz, List.foldl_filter, List.range_eq_range']
      rfl
    · intro s _ hs acc
      rw [hz] at hs
      by_cases h : s.toNat = pv.toNat
      · rw [ite_eq_left ((hbeq s).2 h), ite_eq_right (by simpa using h)]; rfl
      · rw [ite_eq_right (mt (hbeq s).1 h), ite_eq_left (by simpa using h),
          ← cmp_reducedAt W words claims pf r rbase pv s (by omega) h, sl_getD _ _ _ _ _ (by omega)]
        show add (toF acc) (mul (getM t (wb + s)) _) = _
        unfold getM
        rw [toNat_add_lt _ _ (by omega)]
        rfl
  have hget : Ops.get (H := V W words claims pf) t (wb + pv) = t.s.getD (wb + pv).toNat zero := rfl
  obtain ⟨hp, h0⟩ := forN_pushed (fun s => toF (if s == pv then
      Ops.mul (Ops.sub e (forN (fun s (acc : V W words claims pf) =>
        if s == pv then acc else
          Ops.add acc (Ops.mul (Ops.get t (wb + s)) (reducedAt (H := V W words claims pf) r rbase pv s)))
        0 width (Ops.zero : V W words claims pf))) (Ops.inv (Ops.get (H := V W words claims pf) t (wb + pv)))
      else reducedAt (H := V W words claims pf) r rbase pv s)) _ (fun _ _ => rfl) 0 width t hl
  refine ⟨Eq.mp (congrArg (Pushed t _) ?_) hp, h0⟩
  unfold recoverL
  rw [sl_length _ _ _ hwb, ← hpv, ← hpart]
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.1 hj
  have hjn : ((0 : UInt64) + UInt64.ofNat j).toNat = j := toNat_zero_add_ofNat j (by omega)
  by_cases h : j = pv.toNat
  · rw [ite_eq_left ((hbeq _).2 (by rw [hjn]; exact h)), ite_eq_left h, sl_getD _ _ _ _ _ (by omega),
      ← toNat_add_lt _ _ (by omega), ← hget]
    rfl
  · rw [ite_eq_right (mt (hbeq _).1 (by rw [hjn]; exact h)), ite_eq_right h,
      cmp_reducedAt W words claims pf _ _ _ _ (by rw [hjn]; omega) (by rw [hjn]; exact h), hjn]

end model

#assert_std_axioms foldLeaf_wdot foldWts_sum wdot_recoverL cmpCheck_frame wGo_model pivotGo_model
  recoverLeaf_model

end Dsig.Verifier.WhirCModel
