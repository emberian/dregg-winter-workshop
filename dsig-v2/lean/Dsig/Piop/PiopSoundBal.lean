/-
# `Dsig.Piop.PiopSoundBal` — the balance check on true folded roots, and a bus clause of the run

In an accepting run of `verify` each GKR table outputs the single root of its term-folded
fractional-sum tree (`log_rows + termVars K` variables, bus `b` separated by `alpha - beta^A b`),
and `balance` folds those table roots into one cleared fraction `(N, D)` requiring `D ≠ 0` and
`N = 0`. If no GKR table has a top message with a root other than its true folded tree's
(`AllGkrBad` false), the balance passing is `BalEvent` on `allBusRows` (every bus's rows with
tuples padded to `maxArity d` and tagged with `ι (Fp61.ofNat bi)` at coordinate `maxArity d`) at
the first two challenges (`runGood_bal`).

`verify_bus_sound` is the union of the two ways a run with an unbalanced bus `bi` can pass:
some GKR table has a false root (`verify_gkr_sound`) or every GKR table has its true root and the
balance event holds on `allBusRows` (`logup_count`), since `bi`'s imbalanced tuple padded and
tagged with `bi` keeps the same nonzero weight in `allBusRows`.
-/
import Dsig.Piop.PiopSoundBus

namespace Dsig.Piop.Verifier

open Dsig.Ir Dsig.Piop.Twist CommRingOps LawfulCommRing LawfulIntegralDomain

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## 1. Arithmetic & polynomial helpers -/

section Helpers

variable {F : Type} [LawfulField F] [DecidableEq F]

theorem termVars_le (k : Nat) : k ≤ 2 ^ termVars k := by
  obtain ⟨m, hm⟩ := Nat.isPowerOfTwo_nextPowerOfTwo k
  have hle := Nat.le_nextPowerOfTwo k
  unfold termVars
  rw [hm, Nat.log2_two_pow]
  omega

theorem sumTo_mul_split' (f : Nat → F) (A : Nat) : ∀ B,
    sumTo f (A * B) = sumTo (fun hi => sumTo (fun lo => f (lo + A * hi)) A) B
  | 0 => by simp [sumTo]
  | B + 1 => by
    rw [Nat.mul_succ, sumTo_add_len, sumTo_mul_split' f A B]
    show add _ (sumTo (fun lo => f (A * B + lo)) A) = add _ (sumTo (fun lo => f (lo + A * B)) A)
    congr 1
    apply sumTo_congr; intro lo _; rw [Nat.add_comm]

theorem sumTo_range_eq (f : Nat → F) : ∀ n, sumF ((List.range n).map f) = sumTo f n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, sumF_append, sumTo_range_eq f n]
    show add (sumTo f n) (add (f n) zero) = add (sumTo f n) (f n)
    rw [add_zero]

theorem sumF_flatMap {α β : Type} (g : β → F) (f : α → List β) : ∀ l : List α,
    sumF ((l.flatMap f).map g) = sumF (l.map (fun a => sumF ((f a).map g)))
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.map_append, sumF_append, sumF_flatMap g f l]
    rfl

theorem sumTo_comm' (f : Nat → Nat → F) (a : Nat) : ∀ b,
    sumTo (fun i => sumTo (fun j => f i j) b) a = sumTo (fun j => sumTo (fun i => f i j) a) b
  | 0 => sumTo_eq_zero a (fun _ _ => rfl)
  | b + 1 => by
    show sumTo (fun i => add (sumTo (fun j => f i j) b) (f i b)) a
      = add (sumTo (fun j => sumTo (fun i => f i j) a) b) (sumTo (fun i => f i b) a)
    rw [sumTo_add, sumTo_comm' f a b]

theorem evalCoeffs_snoc' (x c : F) : ∀ l : List F,
    UniPoly.evalCoeffs (l ++ [c]) x = add (UniPoly.evalCoeffs l x) (mul c (ringPow x l.length))
  | [] => by
    show add c (mul x zero) = add zero (mul c one)
    rw [mul_zero, add_zero, zero_add, mul_one]
  | y :: l => by
    show add y (mul x (UniPoly.evalCoeffs (l ++ [c]) x))
      = add (add y (mul x (UniPoly.evalCoeffs l x))) (mul c (mul x (ringPow x l.length)))
    rw [evalCoeffs_snoc' x c l, left_distrib, add_assoc]
    congr 2
    rw [← mul_assoc, ← mul_assoc, mul_comm x c]

theorem evalCoeffs_append_zeros' (x : F) : ∀ (l : List F) (k : Nat),
    UniPoly.evalCoeffs (l ++ List.replicate k zero) x = UniPoly.evalCoeffs l x
  | [], 0 => rfl
  | [], k + 1 => by
    show add zero (mul x (UniPoly.evalCoeffs (List.replicate k zero) x)) = zero
    have := evalCoeffs_append_zeros' x [] k
    simp only [List.nil_append] at this
    rw [this]
    show add zero (mul x zero) = zero
    rw [mul_zero, add_zero]
  | y :: l, k => by
    show add y (mul x (UniPoly.evalCoeffs (l ++ List.replicate k zero) x))
      = add y (mul x (UniPoly.evalCoeffs l x))
    rw [evalCoeffs_append_zeros' x l k]

/-- Pad a tuple with zeros to length `A`. -/
def padTuple (A : Nat) (tup : List F) : List F := tup ++ List.replicate (A - tup.length) zero

theorem padTuple_length (A : Nat) (tup : List F) (h : tup.length ≤ A) :
    (padTuple A tup).length = A := by
  unfold padTuple; simp; omega

theorem comp_padTuple_snoc (A : Nat) (tup : List F) (b beta : F) (h : tup.length ≤ A) :
    comp (padTuple A tup ++ [b]) beta = add (comp tup beta) (mul (ringPow beta A) b) := by
  unfold comp
  rw [evalCoeffs_snoc', padTuple_length A tup h, padTuple, evalCoeffs_append_zeros', mul_comm b]

/-- Every ring homomorphism from `Fp61` into a field is injective. -/
theorem fpHom_injective {ι : Fp61 → F} (hι : FpHom ι) {a b : Fp61} (h : ι a = ι b) : a = b := by
  refine Classical.byContradiction (fun hne => ?_)
  have hsub : sub a b ≠ zero := fun hs => hne (eq_of_sub_eq_zero hs)
  have h1 : mul (sub a b) (LawfulField.inv (sub a b)) = one :=
    LawfulField.mul_inv_cancel _ hsub
  have h2 : ι (sub a b) = zero := by
    have : add (ι (sub a b)) (ι b) = ι a := by
      rw [← hι.map_add, sub_add_cancel]
    rw [h] at this
    have := congrArg (fun z => sub z (ι b)) this
    simpa [sub_eq_add_neg, add_assoc, add_right_neg, add_zero] using this
  have h3 := congrArg ι h1
  rw [hι.map_mul, h2, zero_mul] at h3
  rw [show ι (one : Fp61) = one from hι.map_one] at h3
  exact LawfulIntegralDomain.zero_ne_one h3

private theorem fp61_ofNat_inj' {a b : Nat} (ha : a < p61) (hb : b < p61)
    (h : Fp61.ofNat a = Fp61.ofNat b) : a = b := by
  have hv := congrArg Fp61.val h
  simp only [Fp61.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hv

end Helpers

/-! ## 2. The root a GKR step outputs, and the balance check -/

section Roots

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (P : List F → Nat → List F)
  (d : CanonicalDescriptor) (pub C : TableAssignment) (deferred : List (Nat × Nat))

/-- A GKR step outputs the root of the first message it receives. -/
theorem gkrV_r (alpha busPow : F) (bp : List F) (ti : Nat) {s s' : ISt F}
    {r : F × F} {cls : List (Claim F)}
    (h : gkrV ι (interactive P) d pub deferred alpha busPow bp ti s = .ok ((r, cls), s')) :
    r = (roots (P s.pre s.k) 1).getD 0 (zero, zero) := by
  unfold gkrV at h
  obtain ⟨⟨top, s1⟩, h1, h⟩ := bind_ok h
  rw [interactive_recv] at h1
  by_cases hl : (P s.pre s.k).length = 4
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hl)] at h1
    cases h1
    obtain ⟨⟨mu, s2⟩, h2, h⟩ := bind_ok h
    obtain ⟨⟨⟨leaves, pt⟩, s3⟩, h3, h⟩ := bind_ok h
    obtain ⟨⟨⟨value, cls'⟩, s4⟩, h4, h⟩ := bind_ok h
    dsimp only at h
    split at h
    · injection h with h
      injection h with h _
      injection h with h _
      exact h.symm
    · cases h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hl)] at h1
    cases h1

theorem mem_termsOf {ti bi k : Nat} (h : (bi, k) ∈ termsOf d ti) :
    bi < (buses d).length ∧ k < ((buses d).getD bi []).length ∧ (termAt d (bi, k)).table = ti := by
  simp only [termsOf, List.mem_flatten, List.mem_map] at h
  obtain ⟨_, ⟨⟨b, bi'⟩, hb, rfl⟩, hbk⟩ := h
  simp only [List.mem_map, List.mem_filter] at hbk
  obtain ⟨⟨tm, k'⟩, ⟨htm, hti⟩, he⟩ := hbk
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [List.mk_mem_zipIdx_iff_getElem?] at hb htm
  simp only [beq_iff_eq] at hti
  have hbi : bi' < (buses d).length :=
    Nat.lt_of_not_le (fun hge => by rw [List.getElem?_eq_none hge] at hb; cases hb)
  have hbg : (buses d).getD bi' [] = b := by rw [List.getD_eq_getElem?_getD, hb]; rfl
  have hk : k' < b.length :=
    Nat.lt_of_not_le (fun hge => by rw [List.getElem?_eq_none hge] at htm; cases htm)
  refine ⟨hbi, hbg ▸ hk, ?_⟩
  unfold termAt
  simp only [List.getD_eq_getElem?_getD, hb, Option.getD_some, htm]
  exact hti

/-- **What a passing balance check says**: the folded total has a nonzero denominator and a zero
numerator. -/
theorem balance_ok {tot : F × F} (h : balance tot = .ok ()) : tot.2 ≠ zero ∧ tot.1 = zero := by
  unfold balance at h
  by_cases h2 : tot.2 = zero
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at h; cases h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at h
    by_cases h1 : tot.1 ≠ zero
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at h; cases h
    · exact ⟨h2, Classical.byContradiction h1⟩

end Roots

/-! ## 3. True folded roots and the tagged bus rows -/

section Rows

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F)
  (d : CanonicalDescriptor) (pub C : TableAssignment) (deferred : List (Nat × Nat))

theorem tupleSum_scale (v : EmitExpr → F) (x : F) : ∀ (es : List EmitExpr) (pw : List F),
    ((es.zip (pw.map (mul x))).map (fun (e, b) => mul b (v e))).foldr add zero
      = mul x (((es.zip pw).map (fun (e, b) => mul b (v e))).foldr add zero)
  | [], _ => (mul_zero _).symm
  | _ :: _, [] => (mul_zero _).symm
  | e :: es, b :: pw => by
    simp only [List.map_cons, List.zip_cons_cons, List.foldr_cons]
    rw [tupleSum_scale v x es pw, left_distrib, mul_assoc]

/-- The leaf's denominator sum over `powers beta n` is the compressed tuple, for a tuple of at
most `n` entries. -/
theorem tupleSum_powers (v : EmitExpr → F) (x : F) : ∀ (es : List EmitExpr) (n : Nat),
    es.length ≤ n →
    ((es.zip (powers x n)).map (fun (e, b) => mul b (v e))).foldr add zero = comp (es.map v) x
  | [], _, _ => rfl
  | e :: es, 0, h => absurd h (by simp)
  | e :: es, n + 1, h => by
    simp only [powers, List.zip_cons_cons, List.map_cons, List.foldr_cons]
    rw [one_mul, tupleSum_scale, tupleSum_powers v x es n (by simp at h; omega)]
    rfl

theorem termAt_mem (bi k : Nat) (hbi : bi < (buses d).length)
    (hk : k < ((buses d).getD bi []).length) : termAt d (bi, k) ∈ (buses d).flatten := by
  unfold termAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbi, Option.getD_some] at hk ⊢
  rw [List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.mem_flatten.mpr ⟨_, List.getElem_mem hbi, List.getElem_mem hk⟩

theorem tuple_le_maxArity (bi k : Nat) (hbi : bi < (buses d).length)
    (hk : k < ((buses d).getD bi []).length) : (termAt d (bi, k)).tuple.length ≤ maxArity d :=
  le_foldr_max (fun tm => tm.tuple.length) _ _ (termAt_mem d bi k hbi hk)

/-- Row `x` of table `ti`'s true columns, by column name. -/
def rowEnv (ti x : Nat) : String → F := fun nm =>
  colTab ι d pub C deferred ti (colIdx (d.tables.getD ti ⟨"", 0, []⟩) nm) x

/-- The rows of bus `bi`: for each term, on each row of its table, the numerator and the tuple
read on the true columns. -/
def busRows (bi : Nat) : List (F × List F) :=
  (List.range ((buses d).getD bi []).length).flatMap (fun k =>
    (List.range (2 ^ (d.tables.getD (termAt d (bi, k)).table ⟨"", 0, []⟩).logRows)).map (fun x =>
      (evalF ι (rowEnv ι d pub C deferred (termAt d (bi, k)).table x) (termAt d (bi, k)).num,
       (termAt d (bi, k)).tuple.map (evalF ι (rowEnv ι d pub C deferred (termAt d (bi, k)).table x)))))

/-- The rows of term `bk` on table `ti`, with each tuple padded to `maxArity d` and tagged with
`ι (Fp61.ofNat bk.1)` at index `maxArity d`. -/
def taggedTermRows (ti : Nat) (bk : Nat × Nat) : List (F × List F) :=
  (List.range (2 ^ (d.tables.getD ti ⟨"", 0, []⟩).logRows)).map (fun x =>
    (evalF ι (rowEnv ι d pub C deferred ti x) (termAt d bk).num,
     padTuple (maxArity d) ((termAt d bk).tuple.map (evalF ι (rowEnv ι d pub C deferred ti x)))
       ++ [ι (Fp61.ofNat bk.1)]))

/-- All tagged bus rows across every GKR table, in table and term order. -/
def allBusRows : List (F × List F) :=
  (gkrTables d).flatMap (fun ti => (termsOf d ti).flatMap (taggedTermRows ι d pub C deferred ti))

theorem allBusRows_arity : ∀ r ∈ allBusRows ι d pub C deferred, r.2.length = maxArity d + 1 := by
  intro r hr
  simp only [allBusRows, taggedTermRows, List.mem_flatMap, List.mem_map, List.mem_range] at hr
  obtain ⟨ti, _, bk, hbk, x, _, rfl⟩ := hr
  obtain ⟨hbi, hk, _⟩ := mem_termsOf d hbk
  have hle := tuple_le_maxArity d bk.1 bk.2 hbi hk
  simp only [List.length_append, List.length_singleton]
  rw [padTuple_length (maxArity d) _ (by rw [List.length_map]; exact hle)]

/-- The true root of table `ti`'s term-folded fractional-sum tree. -/
def trueTableRoot (alpha beta : F) (ti : Nat) : F × F :=
  upN (foldedLeafTab ι d pub C deferred alpha (ringPow beta (maxArity d))
      (powers beta (maxArity d)) ti) (gkrDepth d ti) 0

/-- **Balance on true folded table roots is the balance event on `allBusRows`.** -/
theorem bal_of_fold (alpha beta : F)
    (hden : (fracFold ((gkrTables d).map (trueTableRoot ι d pub C deferred alpha beta))).2 ≠ zero)
    (hnum : (fracFold ((gkrTables d).map (trueTableRoot ι d pub C deferred alpha beta))).1 = zero) :
    BalEvent (allBusRows ι d pub C deferred) alpha beta := by
  obtain ⟨hall, hfv⟩ := fracFold_frac _ hden
  have hfv0 : fv (fracFold ((gkrTables d).map (trueTableRoot ι d pub C deferred alpha beta))) = zero := by
    unfold fv; rw [hnum, zero_mul]
  have hleaf : ∀ ti bk, bk ∈ termsOf d ti → ∀ x,
      leaf ι (termAt d bk) (busAlpha ι alpha (ringPow beta (maxArity d)) bk.1)
        (powers beta (maxArity d)) (rowEnv ι d pub C deferred ti x)
      = (evalF ι (rowEnv ι d pub C deferred ti x) (termAt d bk).num,
         sub alpha (comp (padTuple (maxArity d)
           ((termAt d bk).tuple.map (evalF ι (rowEnv ι d pub C deferred ti x)))
           ++ [ι (Fp61.ofNat bk.1)]) beta)) := by
    intro ti bk hbk x
    obtain ⟨hbi, hk, _⟩ := mem_termsOf d hbk
    have hle := tuple_le_maxArity d bk.1 bk.2 hbi hk
    unfold leaf busAlpha
    rw [tupleSum_powers _ _ _ _ hle, comp_padTuple_snoc _ _ _ _ (by rw [List.length_map]; exact hle)]
    congr 1
    simp only [sub_eq_add_neg, neg_add, add_assoc]
    rw [add_comm (neg (mul (ringPow beta (maxArity d)) (ι (Fp61.ofNat bk.1))))]
  have hti : ∀ ti ∈ gkrTables d,
      (∀ bk ∈ termsOf d ti, ∀ x, x < 2 ^ (d.tables.getD ti ⟨"", 0, []⟩).logRows →
        (leaf ι (termAt d bk) (busAlpha ι alpha (ringPow beta (maxArity d)) bk.1)
          (powers beta (maxArity d)) (rowEnv ι d pub C deferred ti x)).2 ≠ zero) ∧
      fv (trueTableRoot ι d pub C deferred alpha beta ti)
        = sumF (((termsOf d ti).flatMap (taggedTermRows ι d pub C deferred ti)).map
            (fun r => mul r.1 (LawfulField.inv (sub alpha (comp r.2 beta))))) := by
    intro ti htim
    have hd := hall _ (List.mem_map.mpr ⟨ti, htim, rfl⟩)
    have hup := upN_frac _ _ 0 hd
    simp only [Nat.zero_mul, Nat.zero_add] at hup
    let N := (d.tables.getD ti ⟨"", 0, []⟩).logRows
    let tms := termsOf d ti
    let tv := termVars tms.length
    have hdiv : ∀ hi lo, lo < 2 ^ N →
        (lo + 2 ^ N * hi) / 2 ^ N = hi ∧ (lo + 2 ^ N * hi) % 2 ^ N = lo := by
      intro hi lo hlo
      have hp : 0 < 2 ^ N := Nat.two_pow_pos N
      exact ⟨by rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlo, Nat.zero_add],
             by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]⟩
    have hlt_tv : tms.length ≤ 2 ^ tv := termVars_le tms.length
    refine ⟨?_, ?_⟩
    · intro bk hbk x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hbk
      have hi_lt : i < tms.length := hi
      have hx_lt : x < 2 ^ N := hx
      have hidx : x + 2 ^ N * i < 2 ^ (gkrDepth d ti) := by
        show x + 2 ^ N * i < 2 ^ (N + tv)
        rw [Nat.pow_add]
        have : 2 ^ N * i + 2 ^ N ≤ 2 ^ N * 2 ^ tv := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      have hnz := hup.1 (x + 2 ^ N * i) hidx
      unfold foldedLeafTab at hnz
      have hd1 := (hdiv i x hx_lt).1
      have hd2 := (hdiv i x hx_lt).2
      change (match tms[(x + 2 ^ N * i) / 2 ^ N]? with
        | some bk => leaf ι (termAt d bk) (busAlpha ι alpha (ringPow beta (maxArity d)) bk.1)
            (powers beta (maxArity d)) (rowEnv ι d pub C deferred ti ((x + 2 ^ N * i) % 2 ^ N))
        | none => (zero, one)).2 ≠ zero at hnz
      rw [hd1, hd2, List.getElem?_eq_getElem hi_lt] at hnz
      exact hnz
    · show fv (upN _ (gkrDepth d ti) 0) = _
      rw [hup.2]
      show sumTo _ (2 ^ (N + tv)) = _
      rw [Nat.pow_add, sumTo_mul_split' _ (2 ^ N) (2 ^ tv)]
      have hpad : sumTo (fun hi => sumTo (fun lo => fv (foldedLeafTab ι d pub C deferred alpha
            (ringPow beta (maxArity d)) (powers beta (maxArity d)) ti (lo + 2 ^ N * hi))) (2 ^ N))
          (2 ^ tv)
        = sumTo (fun hi => sumTo (fun lo => fv (foldedLeafTab ι d pub C deferred alpha
            (ringPow beta (maxArity d)) (powers beta (maxArity d)) ti (lo + 2 ^ N * hi))) (2 ^ N))
          tms.length := by
        obtain ⟨e, he⟩ : ∃ e, 2 ^ tv = tms.length + e := ⟨2 ^ tv - tms.length, by omega⟩
        rw [he]
        exact sumTo_extend tms.length (fun hi hhi => by
          apply sumTo_eq_zero; intro lo hlo
          unfold foldedLeafTab
          change fv (match tms[(lo + 2 ^ N * hi) / 2 ^ N]? with | some _ => _ | none => (zero, one)) = zero
          rw [(hdiv hi lo hlo).1, List.getElem?_eq_none hhi]
          unfold fv; exact zero_mul _) e
      rw [hpad, sumF_flatMap]
      have hmap : termsOf d ti = (List.range tms.length).map (fun i => tms.getD i (0, 0)) := by
        apply List.ext_getElem (by simp [tms])
        intro i h1 _
        simp [tms, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
      conv => rhs; rw [hmap, List.map_map, sumTo_range_eq]
      apply sumTo_congr
      intro i hi
      dsimp only [Function.comp]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      show sumTo _ (2 ^ N) = sumF ((taggedTermRows ι d pub C deferred ti tms[i]).map _)
      unfold taggedTermRows
      rw [List.map_map, sumTo_range_eq]
      apply sumTo_congr
      intro x hx
      unfold foldedLeafTab
      change fv (match tms[(x + 2 ^ N * i) / 2 ^ N]? with
        | some bk => leaf ι (termAt d bk) (busAlpha ι alpha (ringPow beta (maxArity d)) bk.1)
            (powers beta (maxArity d)) (rowEnv ι d pub C deferred ti ((x + 2 ^ N * i) % 2 ^ N))
        | none => (zero, one)) = _
      rw [(hdiv i x hx).1, (hdiv i x hx).2, List.getElem?_eq_getElem hi]
      dsimp only [Function.comp]
      rw [hleaf ti tms[i] (List.getElem_mem hi) x]
      rfl
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [allBusRows, taggedTermRows, List.mem_flatMap, List.mem_map, List.mem_range] at hr
    obtain ⟨ti, htim, bk, hbk, x, hx, rfl⟩ := hr
    intro e
    have hnz := (hti ti htim).1 bk hbk x hx
    rw [hleaf ti bk hbk x] at hnz
    apply hnz
    show sub alpha _ = zero
    rw [← e]
    exact sub_self _
  · unfold allBusRows
    rw [sumF_flatMap, ← hfv0, hfv, List.map_map]
    congr 1
    apply List.map_congr_left
    intro ti htim
    exact (hti ti htim).2.symm

end Rows

/-! ## 4. The balance check in the whole run -/

section RunBal

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (P : List F → Nat → List F)
  (d : CanonicalDescriptor) (pub C : TableAssignment) (deferred : List (Nat × Nat))

/-- Some GKR table has a top message whose root differs from its true folded tree's root. -/
def AllGkrBad (u : List F) : Bool :=
  (List.range (gkrTables d).length).any (fun i =>
    GkrBad ι P d pub C deferred ((gkrTables d).take i) ((gkrTables d).getD i 0)
      (u.take (gkrOff d ((gkrTables d).take i))))

theorem take_getD_of_split (L l1 l2 : List Nat) (x : Nat) (h : L = l1 ++ x :: l2) :
    L.take l1.length = l1 ∧ L.getD l1.length 0 = x ∧ l1.length < L.length := by
  subst h
  refine ⟨List.take_left, ?_, by simp⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- Walking `mapM' gkrStep` across `l2` (after prefix `l1`) with `GkrBad` false on every table
outputs the true folded roots `l2.map (trueTableRoot alpha beta)`. -/
theorem mapM'_gkr_true_roots (alpha beta : F) (u : List F)
    (hu0 : u.getD 0 zero = alpha) (hu1 : u.getD 1 zero = beta) :
    ∀ (l1 l2 : List Nat) (s s' : ISt F) (gk : List ((F × F) × List (Claim F))),
      Adv (gkrOff d l1) (gkrK d l1) ⟨[], u, 0⟩ s →
      mapM' (gkrStep ι P d pub deferred alpha (ringPow beta (maxArity d))
        (powers beta (maxArity d))) l2 s = .ok (gk, s') →
      (∀ i, i < l2.length → GkrBad ι P d pub C deferred (l1 ++ l2.take i) (l2.getD i 0)
        (u.take (gkrOff d (l1 ++ l2.take i))) = false) →
      gk.map Prod.fst = l2.map (trueTableRoot ι d pub C deferred alpha beta)
  | _, [], _, _, _, _, hmap, _ => by cases hmap; rfl
  | l1, ti :: l2, s, s', gk, hadv, hmap, hgood => by
    unfold mapM' at hmap
    obtain ⟨⟨a, s1⟩, h1, hmap⟩ := bind_ok hmap
    obtain ⟨⟨b, s2⟩, h2, hmap⟩ := bind_ok hmap
    cases hmap
    have hstep := gkrStep_adv ι P d pub deferred _ _ _ ti s s1 a h1
    unfold gkrStep at h1
    obtain ⟨⟨⟨r, cls⟩, s1'⟩, hgkr, h1⟩ := bind_ok h1
    cases h1
    have hr := gkrV_r ι P d pub deferred _ _ _ ti hgkr
    have h0 := hgood 0 (by simp)
    simp only [List.take_zero, List.append_nil, List.getD_cons_zero] at h0
    have hgb := of_decide_eq_false h0
    simp only [ne_eq, Decidable.not_not] at hgb
    have hadv1 : Adv (gkrOff d (l1 ++ [ti])) (gkrK d (l1 ++ [ti])) ⟨[], u, 0⟩ s1 :=
      adv_eq (adv_trans hadv hstep)
        (by unfold gkrOff; simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
              List.sum_cons, List.sum_nil]; omega)
        (by unfold gkrK; simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
              List.sum_cons, List.sum_nil]; omega)
    obtain ⟨hal, rfl⟩ := hadv
    simp only [List.nil_append, Nat.zero_add] at hr hal
    have ho : 2 ≤ gkrOff d l1 := by unfold gkrOff; omega
    have hg0 : (u.take (gkrOff d l1)).getD 0 zero = alpha := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
        ← List.getD_eq_getElem?_getD, hu0]
    have hg1 : (u.take (gkrOff d l1)).getD 1 zero = beta := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
        ← List.getD_eq_getElem?_getD, hu1]
    rw [hg0, hg1] at hgb
    have hr_eq : r = trueTableRoot ι d pub C deferred alpha beta ti := by
      rw [hr, hgb]; rfl
    have hgood' : ∀ i, i < l2.length → GkrBad ι P d pub C deferred ((l1 ++ [ti]) ++ l2.take i)
        (l2.getD i 0) (u.take (gkrOff d ((l1 ++ [ti]) ++ l2.take i))) = false := by
      intro i hi
      have hgi := hgood (i + 1) (by simp; omega)
      simpa only [List.take_succ_cons, List.getD_cons_succ, List.append_assoc, List.singleton_append]
        using hgi
    have ih := mapM'_gkr_true_roots alpha beta u hu0 hu1 (l1 ++ [ti]) l2 s1 s' b hadv1 h2 hgood'
    simp only [List.map_cons, List.singleton_append, hr_eq, ih]

/-- **Balance on true folded roots in a run.** In an accepting run whose claims hold on `C`,
`(buses d).length ≤ maxBuses` and if every GKR table has its true root (`AllGkrBad` false),
`allBusRows` satisfies `BalEvent` at the first two challenges. -/
theorem runGood_bal (u : List F)
    (h : RunGood ι P d pub C deferred u = true) (hb : AllGkrBad ι P d pub C deferred u = false) :
    (buses d).length ≤ maxBuses ∧
    BalEvent (allBusRows ι d pub C deferred) (u.getD 0 zero) (u.getD 1 zero) := by
  unfold RunGood at h
  generalize hv : verify ι (interactive P) d pub deferred ⟨[], u, 0⟩ = v at h
  rcases v with e | cls
  · cases h
  unfold verify at hv
  dsimp only at hv
  split at hv
  · obtain ⟨_, h, _⟩ := bind_ok hv; cases h
  split at hv
  · obtain ⟨_, h, _⟩ := bind_ok hv; cases h
  rename_i hmb
  have hmb' : (buses d).length ≤ maxBuses := by omega
  obtain ⟨s0, h0, hv⟩ := bind_ok hv
  rw [blobs_interactive] at h0
  cases h0
  obtain ⟨⟨alpha, s1⟩, h1, hv⟩ := bind_ok hv
  obtain ⟨⟨beta, s2⟩, h2, hv⟩ := bind_ok hv
  dsimp only at hv
  obtain ⟨⟨zcl, s3⟩, h3, hv⟩ := bind_ok hv
  obtain ⟨⟨gk, s4⟩, h4, hv⟩ := bind_ok hv
  obtain ⟨⟨⟨_, _⟩, _⟩, _, hv⟩ := bind_ok hv
  obtain ⟨_, _, hv⟩ := bind_ok hv
  obtain ⟨_, _, hv⟩ := bind_ok hv
  obtain ⟨_, hbal, _⟩ := bind_ok hv
  have hzc := mapM'_adv (zerocheckV ι (interactive P) d pub deferred) (zcC d) (zcM d)
    (fun x s s' o h => zerocheckV_adv ι P d pub deferred x h) _ _ _ _ h3
  obtain ⟨ha1, hs1⟩ := draw_adv P h1
  obtain ⟨ha2, hs2⟩ := draw_adv P h2
  have h12 := adv_trans ha1 ha2
  obtain ⟨_, rfl⟩ := ha1
  obtain ⟨_, rfl⟩ := ha2
  have hu0 : u.getD 0 zero = alpha := by
    cases u with
    | nil => simp at hs1
    | cons a u => simp at hs1; simp [hs1]
  have hu1 : u.getD 1 zero = beta := by
    cases u with
    | nil => simp at hs1
    | cons a u =>
      cases u with
      | nil => simp at hs2
      | cons b u => simp at hs2; simp [hs2]
  have hadv0 : Adv (gkrOff d []) (gkrK d []) ⟨[], u, 0⟩ s3 :=
    adv_eq (adv_trans h12 hzc)
      (by unfold gkrOff; simp) (by unfold gkrK; simp)
  have hgood : ∀ i, i < (gkrTables d).length → GkrBad ι P d pub C deferred ([] ++ (gkrTables d).take i)
      ((gkrTables d).getD i 0) (u.take (gkrOff d ([] ++ (gkrTables d).take i))) = false := by
    intro i hi
    exact Bool.eq_false_iff.mpr (by simpa only [List.nil_append] using List.any_eq_false.mp hb i (List.mem_range.mpr hi))
  have hroots := mapM'_gkr_true_roots ι P d pub C deferred alpha beta u hu0 hu1 [] (gkrTables d)
    s3 s4 gk hadv0 h4 hgood
  rw [hroots] at hbal
  obtain ⟨hden, hnum⟩ := balance_ok hbal
  rw [hu0, hu1]
  exact ⟨hmb', bal_of_fold ι d pub C deferred alpha beta hden hnum⟩

end RunBal

/-! ## 5. Weight preservation from one bus to `allBusRows` -/

section WeightTransfer

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F)
  (d : CanonicalDescriptor) (pub C : TableAssignment) (deferred : List (Nat × Nat))

theorem sumF_filter_flatMap {α : Type} (p : α → Bool) (w : α → F) {β : Type} (f : β → List α) :
    ∀ l : List β, sumF (((l.flatMap f).filter p).map w)
      = sumF (l.map (fun b => sumF (((f b).filter p).map w)))
  | [] => rfl
  | b :: l => by
    rw [List.flatMap_cons, List.filter_append, List.map_append, sumF_append,
      sumF_filter_flatMap p w f l]
    rfl

theorem sumF_filter_map_eq_zero {α : Type} (p : α → Bool) (w : α → F) (l : List α)
    (h : ∀ x ∈ l, p x = false) : sumF ((l.filter p).map w) = zero := by
  rw [List.filter_eq_nil_iff.mpr (fun x hx hp => by rw [h x hx] at hp; cases hp)]
  rfl

theorem termsOf_filter_bi (bi ti : Nat) (hbi : bi < (buses d).length) :
    (termsOf d ti).filter (fun bk => bk.1 == bi)
      = ((List.range ((buses d).getD bi []).length).filter
          (fun k => (termAt d (bi, k)).table == ti)).map (fun k => (bi, k)) := by
  have hfl : ∀ {α : Type} (p : α → Bool) (ls : List (List α)),
      ls.flatten.filter p = (ls.map (List.filter p)).flatten := by
    intro α p ls; induction ls with | nil => rfl | cons x xs ih => simp [List.filter_append, ih]
  unfold termsOf
  rw [hfl, List.map_map]
  have hsingle : ∀ (bs : List (List Term)) (base : Nat),
      (bs.zipIdx base).map (fun x =>
        (((x.1.zipIdx.filter (fun p => p.1.table == ti)).map (fun p => (x.2, p.2))).filter
          (fun bk => bk.1 == bi)))
      = (bs.zipIdx base).map (fun x =>
          if x.2 == bi then ((x.1.zipIdx.filter (fun p => p.1.table == ti)).map (fun p => (x.2, p.2)))
          else []) := by
    intro bs base
    apply List.map_congr_left
    intro ⟨b, bi'⟩ _
    by_cases he : bi' = bi
    · subst he; simp [List.filter_map]
    · simp only [beq_false_of_ne he, Bool.false_eq_true, ite_false, List.filter_eq_nil_iff,
        List.mem_map, List.mem_filter, forall_exists_index, and_imp]
      intro ⟨a, _⟩ _ _ _ heq
      cases heq
      simp [he]
  have hnorm : ((buses d).zipIdx.map ((List.filter (fun bk => bk.1 == bi)) ∘
        fun x => (x.1.zipIdx.filter (fun p => p.1.table == ti)).map (fun p => (x.2, p.2))))
      = (buses d).zipIdx.map (fun x =>
        (((x.1.zipIdx.filter (fun p => p.1.table == ti)).map (fun p => (x.2, p.2))).filter
          (fun bk => bk.1 == bi))) := rfl
  rw [hnorm, hsingle]
  have hbi_eq : ∀ (bs : List (List Term)) (base : Nat), base ≤ bi → bi < base + bs.length →
      ((bs.zipIdx base).map (fun x =>
        if x.2 == bi then ((x.1.zipIdx.filter (fun p => p.1.table == ti)).map (fun p => (x.2, p.2)))
        else [])).flatten
      = (((bs.getD (bi - base) []).zipIdx.filter (fun p => p.1.table == ti)).map (fun p => (bi, p.2))) := by
    intro bs
    induction bs with
    | nil => intro base _ hlt; simp at hlt; omega
    | cons b bs ih =>
      intro base hle hlt
      simp only [List.zipIdx_cons, List.map_cons, List.flatten_cons]
      by_cases he : base = bi
      · subst he
        have hnil : ((bs.zipIdx (base + 1)).map (fun x =>
            if x.2 == base then ((x.1.zipIdx.filter (fun p => p.1.table == ti)).map (fun p => (x.2, p.2)))
            else [])).flatten = [] := by
          rw [List.flatten_eq_nil_iff]
          intro l hl
          obtain ⟨⟨_, j⟩, hj, rfl⟩ := List.mem_map.mp hl
          have hge : base + 1 ≤ j := by
            have := List.mem_zipIdx hj; omega
          have hne : (j == base) = false := beq_false_of_ne (by omega)
          simp [hne]
        rw [hnil]; simp
      · have hne : (base == bi) = false := beq_false_of_ne he
        simp only [hne, Bool.false_eq_true, ite_false, List.nil_append]
        have := ih (base + 1) (by omega) (by simp at hlt; omega)
        rw [this]
        have hsub : bi - base = (bi - (base + 1)) + 1 := by omega
        rw [hsub]
        rfl
  rw [hbi_eq (buses d) 0 (Nat.zero_le _) (by omega), Nat.sub_zero]
  generalize hb : (buses d).getD bi [] = b
  have hzip : b.zipIdx = (List.range b.length).map (fun k => (b.getD k ⟨0, .const 0, []⟩, k)) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_range, Nat.zero_add,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1), Option.getD_some]
  rw [hzip, List.filter_map, List.map_map]
  have hta : ∀ k, k < b.length → (b.getD k ⟨0, .const 0, []⟩).table = (termAt d (bi, k)).table := by
    intro k _
    unfold termAt; rw [hb]
  have hfc : (List.range b.length).filter (fun k => (b.getD k ⟨0, .const 0, []⟩).table == ti)
      = (List.range b.length).filter (fun k => (termAt d (bi, k)).table == ti) :=
    List.filter_congr (fun k hk => by rw [hta k (List.mem_range.mp hk)])
  exact congrArg (List.map (fun k => (bi, k))) hfc

theorem padTuple_inj (A : Nat) {t1 t2 : List F} (h1 : t1.length = t2.length)
    (he : padTuple A t1 = padTuple A t2) : t1 = t2 := by
  unfold padTuple at he
  have := congrArg (List.take t1.length) he
  rwa [List.take_left, h1, List.take_left] at this

/-- **Weight preservation.** A tuple `t` of bus `bi` (padded to `maxArity d` and tagged with `bi`)
has the exact same total weight in `allBusRows` as `t` has in `busRows bi`. -/
theorem tupleW_allBusRows (hι : FpHom ι) (bi : Nat) (hbi : bi < (buses d).length)
    (hmb : (buses d).length ≤ maxBuses)
    (htab : ∀ k, k < ((buses d).getD bi []).length → (termAt d (bi, k)).table < d.tables.length)
    (A : Nat) (hA : ∀ r ∈ busRows ι d pub C deferred bi, r.2.length = A)
    (t : List F) (ht : t.length = A) (hAle : A ≤ maxArity d) :
    tupleW (allBusRows ι d pub C deferred) (padTuple (maxArity d) t ++ [ι (Fp61.ofNat bi)])
      = tupleW (busRows ι d pub C deferred bi) t := by
  let t' := padTuple (maxArity d) t ++ [ι (Fp61.ofNat bi)]
  let tagRow : Nat → Nat × Nat → F := fun ti bk =>
    sumF (((taggedTermRows ι d pub C deferred ti bk).filter (fun r => decide (r.2 = t'))).map Prod.fst)
  -- Non-`bi` terms have zero weight for `t'` because the bus tag differs.
  have hother : ∀ ti bk, bk ∈ termsOf d ti → bk.1 ≠ bi → tagRow ti bk = zero := by
    intro ti bk hbk hne
    apply sumF_filter_map_eq_zero
    intro r hr
    simp only [taggedTermRows, List.mem_map, List.mem_range] at hr
    obtain ⟨x, _, rfl⟩ := hr
    apply decide_eq_false
    intro heq
    obtain ⟨hb1, hk1, _⟩ := mem_termsOf d hbk
    have hle1 := tuple_le_maxArity d bk.1 bk.2 hb1 hk1
    have hpl1 : (padTuple (maxArity d) ((termAt d bk).tuple.map
        (evalF ι (rowEnv ι d pub C deferred ti x)))).length = maxArity d :=
      padTuple_length (maxArity d) _ (by rw [List.length_map]; exact hle1)
    have hpl2 : (padTuple (maxArity d) t).length = maxArity d :=
      padTuple_length (maxArity d) t (by omega)
    have hlast := congrArg (fun l => l.getD (maxArity d) zero) heq
    simp only [t', List.getD_eq_getElem?_getD] at hlast
    rw [List.getElem?_append_right (by omega), hpl1, Nat.sub_self,
      List.getElem?_append_right (by omega), hpl2, Nat.sub_self] at hlast
    simp only [List.getElem?_cons_zero, Option.getD_some] at hlast
    have hlt1 : bk.1 < p61 := by unfold maxBuses p61 at *; omega
    have hlt2 : bi < p61 := by unfold maxBuses p61 at *; omega
    exact hne (fp61_ofNat_inj' hlt1 hlt2 (fpHom_injective hι hlast))
  -- For `bi`, `tagRow` matches the term's contribution to `tupleW (busRows bi) t`.
  have hsame : ∀ k, k < ((buses d).getD bi []).length →
      tagRow (termAt d (bi, k)).table (bi, k)
      = sumF ((((List.range (2 ^ (d.tables.getD (termAt d (bi, k)).table ⟨"", 0, []⟩).logRows)).map
          (fun x => (evalF ι (rowEnv ι d pub C deferred (termAt d (bi, k)).table x) (termAt d (bi, k)).num,
            (termAt d (bi, k)).tuple.map (evalF ι (rowEnv ι d pub C deferred (termAt d (bi, k)).table x))))).filter
          (fun r => decide (r.2 = t))).map Prod.fst) := by
    intro k hk
    unfold tagRow taggedTermRows
    rw [List.filter_map, List.filter_map, List.map_map, List.map_map]
    congr 2
    apply List.filter_congr
    intro x hx
    simp only [Function.comp, decide_eq_decide]
    have hmem : (evalF ι (rowEnv ι d pub C deferred (termAt d (bi, k)).table x) (termAt d (bi, k)).num,
        (termAt d (bi, k)).tuple.map (evalF ι (rowEnv ι d pub C deferred (termAt d (bi, k)).table x)))
        ∈ busRows ι d pub C deferred bi :=
      List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_map.mpr ⟨x, hx, rfl⟩⟩
    have hlen : ((termAt d (bi, k)).tuple.map
        (evalF ι (rowEnv ι d pub C deferred (termAt d (bi, k)).table x))).length = A := hA _ hmem
    constructor
    · intro heq
      have hp := (List.append_inj_left' heq rfl)
      exact padTuple_inj (maxArity d) (by omega) hp
    · intro heq; simp only [t', heq]
  -- Rewrite `tupleW (allBusRows)` as a sum over `ti < d.tables.length` of filtered `termsOf d ti`.
  have h1 : tupleW (allBusRows ι d pub C deferred) t'
      = sumTo (fun ti => sumF (((termsOf d ti).filter (fun bk => bk.1 == bi)).map (tagRow ti)))
          d.tables.length := by
    unfold tupleW allBusRows
    rw [sumF_filter_flatMap]
    have hgt : sumF ((gkrTables d).map (fun ti =>
          sumF ((((termsOf d ti).flatMap (taggedTermRows ι d pub C deferred ti)).filter
            (fun r => decide (r.2 = t'))).map Prod.fst)))
        = sumF ((List.range d.tables.length).map (fun ti =>
            sumF (((termsOf d ti).filter (fun bk => bk.1 == bi)).map (tagRow ti)))) := by
      have hfilt : ∀ ti,
          sumF ((((termsOf d ti).flatMap (taggedTermRows ι d pub C deferred ti)).filter
            (fun r => decide (r.2 = t'))).map Prod.fst)
          = sumF (((termsOf d ti).filter (fun bk => bk.1 == bi)).map (tagRow ti)) := by
        intro ti
        rw [sumF_filter_flatMap]
        have hkeep : ∀ l : List (Nat × Nat), (∀ bk ∈ l, bk ∈ termsOf d ti) →
            sumF (l.map (tagRow ti)) = sumF ((l.filter (fun bk => bk.1 == bi)).map (tagRow ti)) := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons bk l ih =>
            intro hl
            have ih' := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            by_cases hbi' : bk.1 = bi
            · simp only [List.filter_cons, hbi', beq_self_eq_true, ite_true, List.map_cons]
              show add (tagRow ti bk) (sumF (l.map (tagRow ti)))
                = add (tagRow ti bk) (sumF ((l.filter (fun bk => bk.1 == bi)).map (tagRow ti)))
              rw [ih']
            · simp only [List.filter_cons, beq_false_of_ne hbi', Bool.false_eq_true, ite_false,
                List.map_cons]
              show add (tagRow ti bk) (sumF (l.map (tagRow ti)))
                = sumF ((l.filter (fun bk => bk.1 == bi)).map (tagRow ti))
              rw [hother ti bk (hl bk List.mem_cons_self) hbi', zero_add, ih']
        exact hkeep (termsOf d ti) (fun _ h => h)
      unfold gkrTables
      have hdrop : ∀ l : List Nat,
          sumF ((l.filter (fun ti => !(termsOf d ti).isEmpty)).map (fun ti =>
            sumF ((((termsOf d ti).flatMap (taggedTermRows ι d pub C deferred ti)).filter
              (fun r => decide (r.2 = t'))).map Prod.fst)))
          = sumF (l.map (fun ti => sumF (((termsOf d ti).filter (fun bk => bk.1 == bi)).map (tagRow ti)))) := by
        intro l
        induction l with
        | nil => rfl
        | cons ti l ih =>
          simp only [List.filter_cons, List.map_cons]
          cases hem : (termsOf d ti).isEmpty
          · simp only [Bool.not_false, ite_true, List.map_cons]
            show add (sumF ((((termsOf d ti).flatMap (taggedTermRows ι d pub C deferred ti)).filter
                (fun r => decide (r.2 = t'))).map Prod.fst))
              (sumF ((l.filter (fun ti => !(termsOf d ti).isEmpty)).map (fun ti =>
                sumF ((((termsOf d ti).flatMap (taggedTermRows ι d pub C deferred ti)).filter
                  (fun r => decide (r.2 = t'))).map Prod.fst))))
              = add (sumF (((termsOf d ti).filter (fun bk => bk.1 == bi)).map (tagRow ti)))
                  (sumF (l.map (fun ti => sumF (((termsOf d ti).filter (fun bk => bk.1 == bi)).map (tagRow ti)))))
            rw [hfilt ti, ih]
          · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
            have hnil : termsOf d ti = [] := List.isEmpty_iff.mp hem
            show sumF ((l.filter (fun ti => !(termsOf d ti).isEmpty)).map (fun ti =>
                sumF ((((termsOf d ti).flatMap (taggedTermRows ι d pub C deferred ti)).filter
                  (fun r => decide (r.2 = t'))).map Prod.fst)))
              = add (sumF (((termsOf d ti).filter (fun bk => bk.1 == bi)).map (tagRow ti)))
                  (sumF (l.map (fun ti => sumF (((termsOf d ti).filter (fun bk => bk.1 == bi)).map (tagRow ti)))))
            rw [ih, hnil]
            show _ = add zero _
            rw [zero_add]
      exact hdrop (List.range d.tables.length)
    rw [hgt, sumTo_range_eq]
  rw [h1]
  -- Swap sums over `ti < d.tables.length` and `k < ((buses d).getD bi []).length`.
  have h2 : sumTo (fun ti => sumF (((termsOf d ti).filter (fun bk => bk.1 == bi)).map (tagRow ti)))
        d.tables.length
      = sumTo (fun ti => sumTo (fun k =>
          if (termAt d (bi, k)).table = ti then tagRow ti (bi, k) else zero)
          ((buses d).getD bi []).length) d.tables.length := by
    apply sumTo_congr; intro ti _
    rw [termsOf_filter_bi d bi ti hbi, List.map_map, ← sumTo_range_eq]
    have hind : ∀ l : List Nat,
        sumF ((l.filter (fun k => (termAt d (bi, k)).table == ti)).map (fun k => tagRow ti (bi, k)))
        = sumF (l.map (fun k => if (termAt d (bi, k)).table = ti then tagRow ti (bi, k) else zero)) := by
      intro l
      induction l with
      | nil => rfl
      | cons k l ih =>
        simp only [List.filter_cons, List.map_cons]
        by_cases he : (termAt d (bi, k)).table = ti
        · simp only [he, beq_self_eq_true, ite_true, List.map_cons]
          show add (tagRow ti (bi, k))
              (sumF ((l.filter (fun k => (termAt d (bi, k)).table == ti)).map (fun k => tagRow ti (bi, k))))
            = add (tagRow ti (bi, k))
              (sumF (l.map (fun k => if (termAt d (bi, k)).table = ti then tagRow ti (bi, k) else zero)))
          rw [ih]
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ite_false, he]
          show sumF ((l.filter (fun k => (termAt d (bi, k)).table == ti)).map (fun k => tagRow ti (bi, k)))
            = add zero (sumF (l.map (fun k => if (termAt d (bi, k)).table = ti then tagRow ti (bi, k) else zero)))
          rw [zero_add, ih]
    exact hind (List.range ((buses d).getD bi []).length)
  rw [h2, sumTo_comm']
  have h3 : sumTo (fun k => sumTo (fun ti =>
        if (termAt d (bi, k)).table = ti then tagRow ti (bi, k) else zero) d.tables.length)
        ((buses d).getD bi []).length
      = sumTo (fun k => tagRow (termAt d (bi, k)).table (bi, k)) ((buses d).getD bi []).length := by
    apply sumTo_congr; intro k hk
    rw [sumTo_single d.tables.length (htab k hk) (fun ti _ hne => ite_eq_right (fun e => hne e.symm)),
      ite_eq_left rfl]
  rw [h3]
  unfold tupleW busRows
  rw [sumF_filter_flatMap, sumTo_range_eq]
  exact sumTo_congr _ hsame

end WeightTransfer

/-! ## 6. The bus clause of the run -/

section BusClause

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (P : List F → Nat → List F)
  (d : CanonicalDescriptor) (pub C : TableAssignment) (deferred : List (Nat × Nat))

theorem flatMap_single_map {α : Type} (a : α) : ∀ T : List α,
    (T.flatMap (fun r => [[r]])).map (fun rs => a :: rs) = T.map (fun b => [a, b])
  | [] => rfl
  | b :: T => by simp only [List.flatMap_cons, List.map_append, List.map_cons, flatMap_single_map a T]; rfl

theorem tuples_two {α : Type} (S : List α) :
    tuples S 2 = S.flatMap (fun a => S.map (fun b => [a, b])) := by
  show S.flatMap (fun r => (S.flatMap (fun r' => [[r']])).map (fun rs => r :: rs)) = _
  congr 1
  funext a
  exact flatMap_single_map a S

/-- **The balance event on the first two challenges of a run.** -/
theorem bal_count (S : List F) (hS : S.Nodup) (rows : List (F × List F)) (A : Nat)
    (hA : ∀ r ∈ rows, r.2.length = A) (t : List F) (ht : t.length = A) (hW : tupleW rows t ≠ zero)
    (n : Nat) (hn : 2 ≤ n) :
    ((tuples S n).filter (fun u => decide (BalEvent rows (u.getD 0 zero) (u.getD 1 zero)))).length
        * S.length
      ≤ (rows.length * (A - 1) + (rows.length - 1)) * S.length ^ n := by
  have hn' : n = 0 + 2 + (n - 2) := by omega
  rw [hn']
  apply count_middle S 0 2 (n - 2) _ _
    (fun _ _ y => decide (BalEvent rows (y.getD 0 zero) (y.getD 1 zero)))
  · intro x y z hx hy _ hg
    have hyl := tuples_length S 2 y hy
    have hx0 : x = [] := by simpa [tuples] using hx
    subst hx0
    simp only [decide_eq_true_eq] at hg ⊢
    rw [List.nil_append,
      getD_append_left' y z 0 zero (by omega), getD_append_left' y z 1 zero (by omega)] at hg
    exact hg
  · intro _ _
    rw [tuples_two]
    have := logup_count S hS rows A hA t ht hW
    have := Nat.mul_le_mul_right S.length this
    rw [Nat.mul_assoc, ← Nat.pow_two] at this
    exact this

theorem filter_split_le {α : Type} (S : List α) (p q : α → Bool) :
    (S.filter p).length
      ≤ (S.filter (fun x => p x && q x)).length + (S.filter (fun x => p x && !q x)).length := by
  induction S with
  | nil => simp
  | cons x S ih => simp only [List.filter_cons]; cases p x <;> cases q x <;> simp <;> omega

theorem sum_mul_le_sum {β : Type} (f g : β → Nat) (m M : Nat) : ∀ l : List β,
    (∀ x ∈ l, f x * m ≤ g x * M) → (l.map f).sum * m ≤ (l.map g).sum * M
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (sum_mul_le_sum f g m M l (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem sum_range_getD (L : List Nat) (f : Nat → Nat) :
    ((List.range L.length).map (fun i => f (L.getD i 0))).sum = (L.map f).sum := by
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using h1), Option.getD_some]

/-- The GKR error of table `ti`'s term-folded tree: `1 + Σ_{m=1}^{depth-1} (2 + 3m)`. -/
def gkrErr (ti : Nat) : Nat :=
  1 + gkrLE 1 (gkrDepth d ti - 1) 1

/-- The GKR error summed over all GKR tables. -/
def allBusGkrErr : Nat := ((gkrTables d).map (gkrErr d)).sum

/-- Total bus rows across all GKR tables. -/
def allBusN : Nat :=
  ((gkrTables d).map (fun ti =>
    (termsOf d ti).length * 2 ^ (d.tables.getD ti ⟨"", 0, []⟩).logRows)).sum

theorem allBusRows_length : (allBusRows ι d pub C deferred).length = allBusN d := by
  unfold allBusRows allBusN
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro ti _
  rw [List.length_flatMap]
  have : ∀ l : List (Nat × Nat),
      (l.map (fun bk => (taggedTermRows ι d pub C deferred ti bk).length)).sum
      = l.length * 2 ^ (d.tables.getD ti ⟨"", 0, []⟩).logRows := by
    intro l
    induction l with
    | nil => simp
    | cons _ l ih =>
      rw [List.map_cons, List.sum_cons, ih]
      simp only [taggedTermRows, List.length_map, List.length_range, List.length_cons, Nat.succ_mul]
      omega
  exact this (termsOf d ti)

/-- **The bus clause of `piop_sound`.** If the rows of bus `bi` (one arity `A ≤ maxArity d`,
every term's table in range) have a tuple `t` whose total weight is nonzero, then for any prover
the runs of `verify` that accept with every output claim holding on `C` number at most
`allBusGkrErr d + allBusN d * maxArity d + (allBusN d - 1)` of `|S|`. -/
theorem verify_bus_sound (hι : FpHom ι) (S : List F) (hS : S.Nodup) (bi : Nat)
    (hbi : bi < (buses d).length)
    (htab : ∀ k, k < ((buses d).getD bi []).length → (termAt d (bi, k)).table < d.tables.length)
    (hN : ∀ ti ∈ gkrTables d, 1 ≤ (d.tables.getD ti ⟨"", 0, []⟩).logRows)
    (haff : ∀ ti ∈ gkrTables d, ∀ bk ∈ termsOf d ti, TermAffine (termAt d bk))
    (A : Nat) (hA : ∀ r ∈ busRows ι d pub C deferred bi, r.2.length = A)
    (hAle : A ≤ maxArity d) (t : List F) (ht : t.length = A)
    (hW : tupleW (busRows ι d pub C deferred bi) t ≠ zero) :
    ((tuples S (numChallenges d)).filter (RunGood ι P d pub C deferred)).length * S.length
      ≤ (allBusGkrErr d + (allBusN d * maxArity d + (allBusN d - 1))) * S.length ^ numChallenges d := by
  by_cases hmb : (buses d).length ≤ maxBuses
  · let L := gkrTables d
    let T := tuples S (numChallenges d)
    let G := RunGood ι P d pub C deferred
    let Bd := AllGkrBad ι P d pub C deferred
    let Bi : Nat → List F → Bool := fun i u =>
      G u && GkrBad ι P d pub C deferred (L.take i) (L.getD i 0) (u.take (gkrOff d (L.take i)))
    have hsplit := filter_split_le T G Bd
    have hbad : (T.filter (fun u => G u && Bd u)).length
        ≤ ((List.range L.length).map (fun i => (T.filter (Bi i)).length)).sum := by
      refine Nat.le_trans (length_filter_mono _ _ _ ?_) (filter_any_le T Bi (List.range L.length))
      intro u _ hu
      simp only [Bool.and_eq_true] at hu
      obtain ⟨hg, hb⟩ := hu
      obtain ⟨i, hi, hbi'⟩ := List.any_eq_true.mp hb
      exact List.any_eq_true.mpr ⟨i, hi, by simp only [Bi, hg, Bool.true_and]; exact hbi'⟩
    have hbadB : ((List.range L.length).map (fun i => (T.filter (Bi i)).length)).sum * S.length
        ≤ allBusGkrErr d * S.length ^ numChallenges d := by
      unfold allBusGkrErr
      rw [← sum_range_getD (gkrTables d) (gkrErr d)]
      apply sum_mul_le_sum
      intro i hi
      have hi := List.mem_range.mp hi
      have hL : L = L.take i ++ L.getD i 0 :: L.drop (i + 1) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
          List.getElem_cons_drop]
        exact (List.take_append_drop i L).symm
      have hmem : L.getD i 0 ∈ gkrTables d := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      exact verify_gkr_sound ι P d pub C deferred hι.toNodeEmb S hS (L.take i) (L.drop (i + 1))
        (L.getD i 0) hL (hN _ hmem) (haff _ hmem)
    have hgood : (T.filter (fun u => G u && !Bd u)).length
        ≤ (T.filter (fun u => decide (BalEvent (allBusRows ι d pub C deferred)
            (u.getD 0 zero) (u.getD 1 zero)))).length := by
      refine length_filter_mono _ _ _ (fun u _ hu => ?_)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu
      exact decide_eq_true (runGood_bal ι P d pub C deferred u hu.1 hu.2).2
    have hn2 : 2 ≤ numChallenges d := by unfold numChallenges; omega
    let t' := padTuple (maxArity d) t ++ [ι (Fp61.ofNat bi)]
    have ht' : t'.length = maxArity d + 1 := by
      simp only [t', List.length_append, List.length_singleton]
      rw [padTuple_length (maxArity d) t (by omega)]
    have hW' : tupleW (allBusRows ι d pub C deferred) t' ≠ zero := by
      rw [tupleW_allBusRows ι d pub C deferred hι bi hbi hmb htab A hA t ht hAle]
      exact hW
    have hgoodB := bal_count S hS (allBusRows ι d pub C deferred) (maxArity d + 1)
      (allBusRows_arity ι d pub C deferred) t' ht' hW' _ hn2
    rw [allBusRows_length, Nat.add_sub_cancel] at hgoodB
    have := Nat.mul_le_mul_right S.length hsplit
    rw [Nat.add_mul] at this ⊢
    refine Nat.le_trans this (Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_right _ hbad) hbadB)
      (Nat.le_trans (Nat.mul_le_mul_right _ hgood) hgoodB))
  · have : (tuples S (numChallenges d)).filter (RunGood ι P d pub C deferred) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro u _ hg
      unfold RunGood at hg
      generalize hv : verify ι (interactive P) d pub deferred ⟨[], u, 0⟩ = v at hg
      rcases v with _ | cls
      · cases hg
      unfold verify at hv
      dsimp only at hv
      split at hv
      · obtain ⟨_, h, _⟩ := bind_ok hv; cases h
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (show (buses d).length > maxBuses by omega))] at hv
        obtain ⟨_, h, _⟩ := bind_ok hv; cases h
    rw [this]; simp

end BusClause

end Dsig.Piop.Verifier
