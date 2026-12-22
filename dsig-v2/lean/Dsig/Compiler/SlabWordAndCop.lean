import Dsig.Spine.CoinRed
import Dsig.Compiler.SlabPiopSound

/-!
# `Dsig.Compiler.SlabWordAndCop` — `WordAndZkCo` as a coprocessor with coins

The AND rows of a lowered `SlabCircuit` (its `allAndRows`, then the defining row of every
projection word, `andRowsOf`) checked on the word segment `s`: bit `β` of word `idx` at
`64 idx + β`, `k` variables. Row `r`'s bit `i` is row-bit `x = i + 64 r` of `n` variables. Each
operand of a row is affine in the segment's table `Q` (`linBit`: the constant's bit plus, for every
term, the bit of its word that its shift selects, `SlabShiftOp.src`); the row-bit's defect is
`A(x) B(x) + C(x)` (`andDefect`).

The receiver (`wordAndRed`): the zero-check point `τ` (`n` challenges), the degree-3 sum-check of
`Σ_x eq(τ, x) (A(x) B(x) + C(x)) = 0` (message tag `1`), the prover's values `a, b, c` for
`A~(ρ), B~(ρ), C~(ρ)` checked against `eq~(τ, ρ) (a b + c)` (tag `2`), which leave three linear
claims on `Q` (`colWeight`: the weight `Σ_x eq(ρ, x) coef_x(q)` of each operand), reduced to one
point of the segment by `Dsig.Spine.CoinRed.linRed` (tags `3`, `4`). The length of `τ` is checked
once, by `andStart`; the sum-check and the check of `a, b, c` carry no side condition on it.

* `wordAndCop`, `wordAndCop_sound`: the receiver as a `CoinCop` on its `n + n + 1 + k` challenges,
  relation "every row-bit's defect is zero", error `(4n + 2 + 2k) / |S|`.
* `wordAndCop_fits`: one claim, on segment `s`, at a point of `k` coordinates.
* `wordAnd_holds_of_relation`: on a word segment whose table is the committed bits at
  `P.wordPos` (`hlay`), in characteristic 2, the relation gives `WordAndHolds c P wTable`;
  `wordAnd_relation_of_holds` is the converse.
-/

namespace Dsig.Compiler.SlabWordAndCop

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabPiopSound
open Dsig.Piop Dsig.Category Dsig.Spine Dsig.BinField
open Dsig.Piop.Twist hiding mle
open Dsig.Spine.DeployedSpineSound Dsig.Spine.IntMulSound Dsig.Spine.CoinRed
open CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## The rows and their operands on the word segment -/

/-- The rows `WordAndZkCo` checks: the circuit's AND rows, then the defining row
`(0 &&& 0) ^^^ (lin ^^^ word (numWords + k)) = 0` of every projection word. -/
def andRowsOf (c : SlabCircuit) (P : SlabPlan) : List SlabAndRow :=
  c.allAndRows ++ (List.range P.projections.length).map fun k =>
    SlabAndRow.eqLin (P.projections.getD k SlabLin.zero) (SlabLin.word (c.numWords + k))

/-- The zero row, read past the end of the rows. -/
def zeroRow : SlabAndRow := ⟨SlabLin.zero, SlabLin.zero, SlabLin.zero⟩

section Operands

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- Bit `i` of an operand on the segment's table `Q`: the constant's bit plus the selected bit of
every term (`64 idx + src`). -/
def linBit (lin : SlabLin) (i : Nat) (Q : Nat → R) : R :=
  add (bitVal (lin.constWord.getLsbD i))
    ((lin.terms.map fun t => match t.2.src i with
      | some s => Q (64 * t.1 + s)
      | none => zero).foldr add zero)

/-- The coefficient of segment position `q` in bit `i` of `lin` (its linear part). -/
def linCoef (lin : SlabLin) (i q : Nat) : R :=
  (lin.terms.map fun t => match t.2.src i with
    | some s => if 64 * t.1 + s = q then one else zero
    | none => zero).foldr add zero

/-- The operand `sel` of the row of row-bit `x`. -/
def opOf (rows : List SlabAndRow) (sel : SlabAndRow → SlabLin) (x : Nat) : SlabLin :=
  sel (rows.getD (x / 64) zeroRow)

/-- The operand column: row-bit `x` of operand `sel`. -/
def colTab (rows : List SlabAndRow) (sel : SlabAndRow → SlabLin) (Q : Nat → R) : Nat → R :=
  fun x => linBit (opOf rows sel x) (x % 64) Q

/-- The constant part of the operand column. -/
def cstTab (rows : List SlabAndRow) (sel : SlabAndRow → SlabLin) : Nat → R :=
  fun x => bitVal ((opOf rows sel x).constWord.getLsbD (x % 64))

/-- The weight of the operand column's linear part at `ρ` (`n` coordinates):
`K(q) = Σ_{x < 2^n} eq(ρ, x) coef_x(q)`, so that `⟨K, Q⟩ = A~(ρ) - cst~(ρ)`. -/
def colWeight (n : Nat) (rows : List SlabAndRow) (sel : SlabAndRow → SlabLin) (ρ : List R) :
    Nat → R :=
  fun q => sumTo (fun x => mul (eqTab ρ x) (linCoef (opOf rows sel x) (x % 64) q)) (2 ^ n)

/-- The defect of row-bit `x`: `A(x) B(x) + C(x)`. -/
def andDefect (rows : List SlabAndRow) (Q : Nat → R) : Nat → R :=
  fun x => add (mul (colTab rows SlabAndRow.a Q x) (colTab rows SlabAndRow.b Q x))
    (colTab rows SlabAndRow.c Q x)

/-- The summand of the sum-check at the zero-check point `τ`: `eq(τ, x) A(x) B(x) + eq(τ, x) C(x)`. -/
def andTerms (rows : List SlabAndRow) (Q : Nat → R) (τ : List R) : List (Term R) :=
  [(one, [Factor.full (eqTab τ), Factor.full (colTab rows SlabAndRow.a Q),
      Factor.full (colTab rows SlabAndRow.b Q)]),
   (one, [Factor.full (eqTab τ), Factor.full (colTab rows SlabAndRow.c Q)])]

/-! ## The receiver -/

/-- After the zero-check: the sum-check's claim `0` at the point `τ`, if it has `n` coordinates. -/
def andStart (n : Nat) (o : Unit × List R) (_ : List R) : Option (List R × R) :=
  if o.2.length = n then some (o.2, zero) else none

/-- The check of the prover's values `a, b, c` (message tag `2`) against the sum-check's last
claim, and the three linear claims they leave on the segment. -/
def andFin (n : Nat) (rows : List SlabAndRow) (o : List R × List R × R) (msg : List R) :
    Option (LinClaims R) :=
  let va := msg.getD 0 zero
  let vb := msg.getD 1 zero
  let vc := msg.getD 2 zero
  if decide (o.2.2 = mul (Twist.mle (eqTab o.1) o.2.1) (add (mul va vb) vc)) &&
      decide (o.2.1.length = n)
  then some fun j =>
    if j = 0 then (colWeight n rows SlabAndRow.a o.2.1, sub va (Twist.mle (cstTab rows SlabAndRow.a) o.2.1))
    else if j = 1 then (colWeight n rows SlabAndRow.b o.2.1, sub vb (Twist.mle (cstTab rows SlabAndRow.b) o.2.1))
    else (colWeight n rows SlabAndRow.c o.2.1, sub vc (Twist.mle (cstTab rows SlabAndRow.c) o.2.1))
  else none

/-- **The `WordAndZkCo` receiver** on the segment's table `Q` (which only its round-by-round state
reads). The sum-check carries no side condition on `τ`: `andStart` has checked its length, and
`andFin` does not read it again. -/
def wordAndRed (n k : Nat) (rows : List SlabAndRow) (Q : Nat → R) : Red R Unit (List R × R) :=
  ((((zeroRed n (fun _ => andDefect rows Q) (fun _ => true)).comp
    (Red.step 0 (andStart n)
      (fun o => true && decide (o.2.length = n) && decide (Twist.mle (andDefect rows Q) o.2 = zero)))).comp
    (scRed 1 n (fun _ => 3) (andTerms rows Q) (fun _ => true))).comp
    (Red.step 2 (andFin n rows) (scOut n (andTerms rows Q) (fun _ => true)))).comp
    (linRed k 3 3 4 Q)

/-- The number of challenges: `τ`, `ρ`, `η`, `ρ'`. -/
def wordAndN (n k : Nat) : Nat := n + 0 + n + 0 + (1 + 0 + k + 0)

/-- The relation: every row-bit's defect is zero on the segment's table. -/
def WordAndRel (n k s : Nat) (rows : List SlabAndRow) (V : Nat → List Bool → R) : Prop :=
  ∀ x, x < 2 ^ n → andDefect rows (segTab k (V s)) x = zero

/-- **`WordAndZkCo` as a coprocessor with coins**, against the prover strategy `Pr`. -/
def wordAndCop (S : List R) (n k s : Nat) (rows : List SlabAndRow) (Pr : Strat R) :
    CoinCop R (List R) :=
  redCop S (wordAndN n k) ((wordAndRed n k rows (fun _ => zero)).run Pr ())
    (fun b => decide (b.1.length = k)) (fun b => [(s, (fitLen k b.1, b.2))])
    [(s, (List.replicate k zero, zero))] (WordAndRel n k s rows)

/-- Every term of every operand of every row reads a word of the segment. -/
def TermsIn (k : Nat) (rows : List SlabAndRow) : Prop :=
  ∀ r ∈ rows, ∀ lin ∈ [r.a, r.b, r.c], ∀ t ∈ lin.terms, 64 * t.1 + 64 ≤ 2 ^ k

/-! ## The operand columns are affine in the table -/

/-- Bit `i` of one term of an operand on the table `Q`. -/
def wTermBit (Q : Nat → R) (i : Nat) (t : Nat × SlabShiftOp) : R :=
  match t.2.src i with
  | some s => Q (64 * t.1 + s)
  | none => zero

/-- The coefficient of segment position `q` in bit `i` of one term. -/
def wTermCoef (i q : Nat) (t : Nat × SlabShiftOp) : R :=
  match t.2.src i with
  | some s => if 64 * t.1 + s = q then one else zero
  | none => zero

omit [DecidableEq R] in
theorem wa_sumTo_ind_mul (f : Nat → R) (a : Nat) : ∀ N,
    sumTo (fun q => mul (if a = q then one else zero) (f q)) N = if a < N then f a else zero
  | 0 => by rw [ite_eq_right (Nat.not_lt_zero a)]; rfl
  | N + 1 => by
    show add (sumTo _ N) (mul (if a = N then one else zero) (f N)) = _
    rw [wa_sumTo_ind_mul f a N]
    by_cases h : a = N
    · subst h
      rw [ite_eq_right (Nat.lt_irrefl a), ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self a), one_mul, zero_add]
    · rw [ite_eq_right h, LawfulCommRing.zero_mul, add_zero]
      by_cases hl : a < N
      · rw [ite_eq_left hl, ite_eq_left (Nat.lt_succ_of_lt hl)]
      · rw [ite_eq_right hl, ite_eq_right (by omega)]

omit [DecidableEq R] in
/-- The terms' bits are the linear form `Σ_q coef(q) Q(q)` when every term reads the segment. -/
theorem wa_foldr_termBit (Q : Nat → R) (i k : Nat) (hi : i < 64) :
    ∀ ts : List (Nat × SlabShiftOp), (∀ t ∈ ts, 64 * t.1 + 64 ≤ 2 ^ k) →
      (ts.map (wTermBit Q i)).foldr add zero =
        sumTo (fun q => mul ((ts.map (wTermCoef i q)).foldr add zero) (Q q)) (2 ^ k)
  | [], _ => (sumTo_eq_zero _ fun q _ => LawfulCommRing.zero_mul (Q q)).symm
  | t :: ts, h => by
    simp only [List.map_cons, List.foldr_cons]
    rw [wa_foldr_termBit Q i k hi ts (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))]
    have e : ∀ q, mul (add (wTermCoef i q t) ((ts.map (wTermCoef i q)).foldr add zero)) (Q q) =
        add (mul (wTermCoef i q t) (Q q)) (mul ((ts.map (wTermCoef i q)).foldr add zero) (Q q)) :=
      fun q => right_distrib _ _ _
    rw [sumTo_congr _ (fun q _ => e q), sumTo_add]
    congr 1
    unfold wTermBit wTermCoef
    cases hs : t.2.src i with
    | none => exact (sumTo_eq_zero _ fun q _ => LawfulCommRing.zero_mul (Q q)).symm
    | some β =>
      have hβ := SlabShiftOp.src_lt t.2 i hi β hs
      have hb := h t List.mem_cons_self
      show Q (64 * t.1 + β) = sumTo (fun q => mul (if 64 * t.1 + β = q then one else zero) (Q q)) (2 ^ k)
      rw [wa_sumTo_ind_mul, ite_eq_left (by omega)]

omit [DecidableEq R] in
theorem wa_colTab_split (rows : List SlabAndRow) (sel : SlabAndRow → SlabLin) (Q : Nat → R) (k : Nat)
    (hsel : ∀ x, ∀ t ∈ (opOf rows sel x).terms, 64 * t.1 + 64 ≤ 2 ^ k) (x : Nat) :
    colTab rows sel Q x = add (cstTab rows sel x)
      (sumTo (fun q => mul (linCoef (opOf rows sel x) (x % 64) q) (Q q)) (2 ^ k)) :=
  congrArg (add _) (wa_foldr_termBit Q (x % 64) k (Nat.mod_lt _ (by decide)) _ (hsel x))

omit [DecidableEq R] in
/-- **The operand column's extension is its constant part's plus a linear form in the table.** -/
theorem wa_mle_colTab (n k : Nat) (rows : List SlabAndRow) (sel : SlabAndRow → SlabLin) (Q : Nat → R)
    (hsel : ∀ x, ∀ t ∈ (opOf rows sel x).terms, 64 * t.1 + 64 ≤ 2 ^ k) (ρ : List R)
    (hρ : ρ.length = n) :
    Twist.mle (colTab rows sel Q) ρ =
      add (Twist.mle (cstTab rows sel) ρ) (ipk k (colWeight n rows sel ρ) Q) := by
  rw [← sum_eq_mul_eq_mle ρ (colTab rows sel Q), ← sum_eq_mul_eq_mle ρ (cstTab rows sel), hρ]
  have e1 : ∀ x, mul (eqTab ρ x) (colTab rows sel Q x) =
      add (mul (eqTab ρ x) (cstTab rows sel x))
        (mul (eqTab ρ x) (sumTo (fun q => mul (linCoef (opOf rows sel x) (x % 64) q) (Q q)) (2 ^ k))) :=
    fun x => by rw [wa_colTab_split rows sel Q k hsel x, left_distrib]
  rw [sumTo_congr _ (fun x _ => e1 x), sumTo_add]
  congr 1
  have e2 : ∀ x, mul (eqTab ρ x) (sumTo (fun q => mul (linCoef (opOf rows sel x) (x % 64) q) (Q q)) (2 ^ k)) =
      sumTo (fun q => mul (mul (eqTab ρ x) (linCoef (opOf rows sel x) (x % 64) q)) (Q q)) (2 ^ k) :=
    fun x => by
      rw [← sumTo_mul_left']
      exact sumTo_congr _ fun q _ => (mul_assoc _ _ _).symm
  rw [sumTo_congr _ (fun x _ => e2 x), sumTo_comm]
  unfold ipk colWeight
  exact sumTo_congr _ fun q _ => (sumTo_mul_right' (Q q) _ (2 ^ n)).symm

/-- The operands `a`, `b`, `c` of every row, and of the zero row past them, read the segment. -/
theorem wa_opOf_terms (k : Nat) (rows : List SlabAndRow) (hterms : TermsIn k rows)
    (sel : SlabAndRow → SlabLin) (hsel : ∀ r : SlabAndRow, sel r ∈ [r.a, r.b, r.c])
    (hz : sel zeroRow = SlabLin.zero) (x : Nat) :
    ∀ t ∈ (opOf rows sel x).terms, 64 * t.1 + 64 ≤ 2 ^ k := by
  intro t ht
  unfold opOf at ht
  rw [List.getD_eq_getElem?_getD] at ht
  cases h : rows[x / 64]? with
  | none =>
    rw [h, Option.getD_none, hz] at ht
    simp [SlabLin.zero] at ht
  | some r =>
    rw [h, Option.getD_some] at ht
    exact hterms r (List.mem_of_getElem? h) (sel r) (hsel r) t ht

theorem wa_terms_a (k : Nat) (rows : List SlabAndRow) (hterms : TermsIn k rows) (x : Nat) :
    ∀ t ∈ (opOf rows SlabAndRow.a x).terms, 64 * t.1 + 64 ≤ 2 ^ k :=
  wa_opOf_terms k rows hterms _ (fun _ => List.mem_cons_self) rfl x

theorem wa_terms_b (k : Nat) (rows : List SlabAndRow) (hterms : TermsIn k rows) (x : Nat) :
    ∀ t ∈ (opOf rows SlabAndRow.b x).terms, 64 * t.1 + 64 ≤ 2 ^ k :=
  wa_opOf_terms k rows hterms _ (fun _ => List.mem_cons_of_mem _ List.mem_cons_self) rfl x

theorem wa_terms_c (k : Nat) (rows : List SlabAndRow) (hterms : TermsIn k rows) (x : Nat) :
    ∀ t ∈ (opOf rows SlabAndRow.c x).terms, 64 * t.1 + 64 ≤ 2 ^ k :=
  wa_opOf_terms k rows hterms _
    (fun _ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl x

/-! ## The sum-check's summand -/

omit [DecidableEq R] in
theorem cubeSum_andTerms (n : Nat) (rows : List SlabAndRow) (Q : Nat → R) (τ : List R)
    (h : τ.length = n) : cubeSum (andTerms rows Q τ) n = Twist.mle (andDefect rows Q) τ := by
  rw [← sum_eq_mul_eq_mle τ (andDefect rows Q), h]
  unfold cubeSum
  apply sumTo_congr
  intro x _
  show add (mul one (mul (eqTab τ x) (mul (colTab rows SlabAndRow.a Q x)
      (mul (colTab rows SlabAndRow.b Q x) one))))
      (add (mul one (mul (eqTab τ x) (mul (colTab rows SlabAndRow.c Q x) one))) zero) =
    mul (eqTab τ x) (add (mul (colTab rows SlabAndRow.a Q x) (colTab rows SlabAndRow.b Q x))
      (colTab rows SlabAndRow.c Q x))
  field_alg

omit [DecidableEq R] in
theorem evalMle_andTerms (rows : List SlabAndRow) (Q : Nat → R) (τ ρ : List R) :
    evalMle (andTerms rows Q τ) ρ =
      mul (Twist.mle (eqTab τ) ρ) (add (mul (Twist.mle (colTab rows SlabAndRow.a Q) ρ)
        (Twist.mle (colTab rows SlabAndRow.b Q) ρ)) (Twist.mle (colTab rows SlabAndRow.c Q) ρ)) := by
  show add (mul one (mul (Twist.mle (eqTab τ) ρ) (mul (Twist.mle (colTab rows SlabAndRow.a Q) ρ)
      (mul (Twist.mle (colTab rows SlabAndRow.b Q) ρ) one))))
      (add (mul one (mul (Twist.mle (eqTab τ) ρ) (mul (Twist.mle (colTab rows SlabAndRow.c Q) ρ) one)))
        zero) = _
  field_alg

omit [DecidableEq R] in
theorem andTerms_valid (rows : List SlabAndRow) (Q : Nat → R) (τ : List R) :
    TermsValid (andTerms rows Q τ) := by
  intro t ht f hf
  simp only [andTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf <;>
    rcases hf with rfl | rfl | rfl <;> exact Factor.full_valid _

omit [DecidableEq R] in
theorem andTerms_deg (rows : List SlabAndRow) (Q : Nat → R) (τ : List R) :
    ∀ t, t ∈ andTerms rows Q τ → ∀ i, termDeg t i ≤ 3 := by
  intro t ht i
  simp only [andTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> simp [termDeg, Factor.full]

theorem wa_linDefects_all (k : Nat) (Q : Nat → R) (cl : LinClaims R)
    (h : (true && (linDefects k 3 Q cl).all fun c => decide (c = zero)) = true) (j : Nat)
    (hj : j < 3) : ipk k (cl j).1 Q = (cl j).2 := by
  simp only [Bool.true_and, List.all_eq_true, decide_eq_true_eq] at h
  have hm : sub (ipk k (cl j).1 Q) (cl j).2 ∈ linDefects k 3 Q cl :=
    List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
  exact eq_of_sub_eq_zero (h _ hm)

/-! ## Soundness of the receiver -/

theorem wordAndRed_sound (n k : Nat) (rows : List SlabAndRow) (Q : Nat → R)
    (hterms : TermsIn k rows) :
    (wordAndRed n k rows Q).Sound (fun _ => true && allZero (andDefect rows Q) n)
      (fun o => decide (o.1.length = k) && decide (o.2 = Twist.mle Q o.1)) := by
  have s0 := zeroRed_sound (R := R) n (fun _ : Unit => andDefect rows Q) (fun _ => true)
  have s1 := Red.step_sound (R := R) 0 (andStart n)
    (fun o : Unit × List R =>
      true && decide (o.2.length = n) && decide (Twist.mle (andDefect rows Q) o.2 = zero))
    (scIn n (andTerms rows Q) (fun _ => true)) (fun o _ b hb hout => by
      unfold andStart at hb
      split at hb
      · rename_i hl
        cases hb
        simp only [scIn, Bool.true_and, decide_eq_true_eq] at hout
        simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hl, (cubeSum_andTerms n rows Q o.2 hl).symm.trans hout.symm⟩
      · cases hb)
  have s2 := scRed_sound (R := R) 1 n (fun _ => 3) (andTerms rows Q) (fun _ => true)
    (andTerms_valid rows Q) (andTerms_deg rows Q)
  have s3 := Red.step_sound (R := R) 2 (andFin n rows) (scOut n (andTerms rows Q) (fun _ => true))
    (fun cl => true && (linDefects k 3 Q cl).all fun c => decide (c = zero))
    (fun o msg cl hb hout => by
      simp only [andFin] at hb
      split at hb
      · rename_i hc
        cases hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hA : ipk k (colWeight n rows SlabAndRow.a o.2.1) Q =
            sub (msg.getD 0 zero) (Twist.mle (cstTab rows SlabAndRow.a) o.2.1) :=
          wa_linDefects_all k Q _ hout 0 (by decide)
        have hB : ipk k (colWeight n rows SlabAndRow.b o.2.1) Q =
            sub (msg.getD 1 zero) (Twist.mle (cstTab rows SlabAndRow.b) o.2.1) :=
          wa_linDefects_all k Q _ hout 1 (by decide)
        have hC : ipk k (colWeight n rows SlabAndRow.c o.2.1) Q =
            sub (msg.getD 2 zero) (Twist.mle (cstTab rows SlabAndRow.c) o.2.1) :=
          wa_linDefects_all k Q _ hout 2 (by decide)
        simp only [scOut, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hc.2, ?_⟩
        rw [hc.1, evalMle_andTerms,
          wa_mle_colTab n k rows SlabAndRow.a Q (wa_terms_a k rows hterms) o.2.1 hc.2,
          wa_mle_colTab n k rows SlabAndRow.b Q (wa_terms_b k rows hterms) o.2.1 hc.2,
          wa_mle_colTab n k rows SlabAndRow.c Q (wa_terms_c k rows hterms) o.2.1 hc.2,
          hA, hB, hC, add_sub_cancel_left, add_sub_cancel_left, add_sub_cancel_left]
      · cases hb)
  have s4 := linRed_sound (R := R) k 3 3 4 Q
  exact Red.comp_sound (Red.comp_sound (Red.comp_sound (Red.comp_sound s0 s1) s2) s3) s4

theorem wordAndRed_degSum (n k : Nat) (rows : List SlabAndRow) (Q : Nat → R) :
    degSum (wordAndRed n k rows Q).deg 0 (wordAndRed n k rows Q).N ≤ 4 * n + 2 + 2 * k := by
  have hS : ∀ {A B : Type} (t : Nat) (f : A → List R → Option B) (inA : A → Bool),
      degSum (Red.step (R := R) t f inA).deg 0 (Red.step (R := R) t f inA).N = 0 := fun _ _ _ => rfl
  have hz : degSum (zeroRed (R := R) n (fun _ : Unit => andDefect rows Q) (fun _ => true)).deg 0
      (zeroRed (R := R) n (fun _ : Unit => andDefect rows Q) (fun _ => true)).N = n := by
    show degSum (fun _ => 1) 0 n = n
    rw [degSum_const (fun _ => 1) 1 n 0 (fun _ _ => rfl), Nat.mul_one]
  have hsc : degSum (scRed (R := R) 1 n (fun _ => 3) (andTerms rows Q) (fun _ => true)).deg 0
      (scRed (R := R) 1 n (fun _ => 3) (andTerms rows Q) (fun _ => true)).N = 3 * n := by
    show degSum (fun _ => 3) 0 n = 3 * n
    rw [degSum_const (fun _ => 3) 3 n 0 (fun _ _ => rfl), Nat.mul_comm]
  have hl := linRed_degSum (R := R) k 3 3 4 Q
  unfold wordAndRed
  rw [Red.comp_degSum, Red.comp_degSum, Red.comp_degSum, Red.comp_degSum, hz, hS, hsc, hS, hl]
  omega

/-- **`WordAndZkCo` is sound**, error `(4n + 2 + 2k) / |S|`: `n` for the zero-check, `3n` for the
degree-3 sum-check, `2 + 2k` for the three linear claims to one point. -/
theorem wordAndCop_sound (S : List R) (hS : S.Nodup) (n k s : Nat) (rows : List SlabAndRow)
    (Pr : Strat R) (hterms : TermsIn k rows) :
    (wordAndCop S n k s rows Pr).Sound (4 * n + 2 + 2 * k) S.length := by
  unfold wordAndCop
  refine redCop_sound S hS _ _ _ _ _ _ _ Pr fun V hV => ?_
  refine ⟨wordAndRed n k rows (segTab k (V s)),
    fun _ => true && allZero (andDefect rows (segTab k (V s))) n, rfl, fun _ => rfl, ?_, ?_,
    wordAndRed_degSum n k rows _⟩
  · show (true && allZero (andDefect rows (segTab k (V s))) n) = false
    cases h : allZero (andDefect rows (segTab k (V s))) n
    · rfl
    · exact (hV fun x hx => (allZero_iff _ _).1 h x hx).elim
  · refine (wordAndRed_sound n k rows (segTab k (V s)) hterms).weaken (fun _ h => h)
      (fun b hb => ?_)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
    obtain ⟨hl, hseg⟩ := hb
    rw [segTrue_single V s k (fitLen k b.1) b.2 (fitLen_length k b.1), fitLen_of_length hl] at hseg
    exact ⟨hl, (of_decide_eq_true hseg).symm⟩

theorem wordAndCop_fits (S : List R) (n k s : Nat) (rows : List SlabAndRow) (Pr : Strat R)
    (vars : Nat → Nat) (hv : vars s = k) :
    (wordAndCop S n k s rows Pr).Fits vars 1 := by
  unfold wordAndCop
  refine redCop_fits _ _ _ _ _ _ _ vars 1 (fun b => ⟨rfl, fun sc hsc => ?_⟩) ⟨rfl, fun sc hsc => ?_⟩
  · simp only [List.mem_singleton] at hsc
    subst hsc
    rw [hv]
    exact fitLen_length k b.1
  · simp only [List.mem_singleton] at hsc
    subst hsc
    rw [hv]
    exact List.length_replicate

end Operands

/-! ## The relation on the committed bits -/

section Bits

variable {R : Type} [LawfulIntegralDomain R]

theorem wa_bitVal_xor (h2 : Char2 R) (a b : Bool) :
    (bitVal (a ^^ b) : R) = add (bitVal a) (bitVal b) := by
  cases a <;> cases b
  · exact (add_zero _).symm
  · exact (zero_add _).symm
  · exact (add_zero _).symm
  · exact h2.symm

theorem wa_bitVal_eq_zero (hne : (one : R) ≠ zero) {b : Bool} (h : (bitVal b : R) = zero) :
    b = false := by
  cases b
  · rfl
  · exact (hne h).elim

theorem wa_termBit_eval (Q : Nat → R) (w : Nat → BitVec 64) (i : Nat) (hi : i < 64)
    (t : Nat × SlabShiftOp)
    (h : ∀ β, t.2.src i = some β → Q (64 * t.1 + β) = bitVal ((w t.1).getLsbD β)) :
    wTermBit Q i t = bitVal ((t.2.eval (w t.1)).getLsbD i) := by
  rw [SlabShiftOp.getLsbD_eval _ _ i hi]
  unfold wTermBit
  cases hs : t.2.src i with
  | none => rfl
  | some β => exact h β hs

theorem wa_foldl_bit (h2 : Char2 R) (Q : Nat → R) (w : Nat → BitVec 64) (i : Nat) (hi : i < 64) :
    ∀ (ts : List (Nat × SlabShiftOp)) (acc : BitVec 64),
      (∀ t ∈ ts, ∀ β, t.2.src i = some β → Q (64 * t.1 + β) = bitVal ((w t.1).getLsbD β)) →
      bitVal ((ts.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) acc).getLsbD i) =
        add (bitVal (acc.getLsbD i)) ((ts.map (wTermBit Q i)).foldr add zero)
  | [], acc, _ => (add_zero _).symm
  | t :: ts, acc, h => by
    rw [List.foldl_cons, wa_foldl_bit h2 Q w i hi ts _ (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')),
      BitVec.getLsbD_xor, wa_bitVal_xor h2, List.map_cons, List.foldr_cons, add_assoc,
      wa_termBit_eval Q w i hi t (h t List.mem_cons_self)]

/-- **An operand's bit on the table is its bit on the words**, when the table holds the words'
bits at the positions the terms read. -/
theorem wa_linBit_eval (h2 : Char2 R) (Q : Nat → R) (w : Nat → BitVec 64) (i : Nat) (hi : i < 64)
    (lin : SlabLin)
    (h : ∀ t ∈ lin.terms, ∀ β, t.2.src i = some β → Q (64 * t.1 + β) = bitVal ((w t.1).getLsbD β)) :
    linBit lin i Q = bitVal ((lin.eval w).getLsbD i) :=
  (wa_foldl_bit h2 Q w i hi lin.terms lin.constWord h).symm

end Bits

theorem wa_testBit_natOfBits (f : Nat → Bool) :
    ∀ (n β : Nat), β < n → (natOfBits n f).testBit β = f β
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, β, h => by
    have hlt := natOfBits_lt n f
    show (natOfBits n f + (if f n then 2 ^ n else 0)).testBit β = f β
    by_cases hβ : β < n
    · have ih := wa_testBit_natOfBits f n β hβ
      cases hf : f n
      · rw [ite_eq_right Bool.false_ne_true, Nat.add_zero, ih]
      · rw [ite_eq_left rfl, Nat.add_comm, Nat.testBit_two_pow_add_gt hβ, ih]
    · have hβn : β = n := by omega
      rw [hβn]
      cases hf : f n
      · rw [ite_eq_right Bool.false_ne_true, Nat.add_zero, Nat.testBit_lt_two_pow hlt]
      · rw [ite_eq_left rfl, Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt,
          Bool.not_false]

/-- Bit `β < 64` of word `idx` of the trace is the table bit at `P.wordPos idx β`. -/
theorem wa_getLsbD_slabTrace (P : SlabPlan) (wTable : Nat → GF2_64) (idx β : Nat) (hβ : β < 64) :
    (slabTrace P wTable idx).getLsbD β = tableBit wTable (P.wordPos idx β) := by
  show (slabTrace P wTable idx).toNat.testBit β = _
  rw [slabTrace_toNat]
  exact wa_testBit_natOfBits _ 64 β hβ

/-- **The relation gives `WordAndHolds`.** In characteristic 2, on a word segment whose table holds
bit `β` of word `idx` of the committed table at `64 idx + β` (`hlay`, for the words the rows read),
with every row inside the `2^n` row-bits (`hrows`), every operand inside the segment (`hterms`):
the circuit's AND rows and the projection rows hold of the trace read off the table. -/
theorem wordAnd_holds_of_relation {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (h2 : Char2 R) (hne : (one : R) ≠ zero)
    (c : SlabCircuit) (P : SlabPlan) (wTable : Nat → GF2_64) (n k s : Nat)
    (V : Nat → List Bool → R)
    (hrows : (andRowsOf c P).length * 64 ≤ 2 ^ n)
    (hterms : TermsIn k (andRowsOf c P))
    (hlay : ∀ idx β, β < 64 → 64 * idx + 64 ≤ 2 ^ k →
      segTab k (V s) (64 * idx + β) = bitVal (tableBit wTable (P.wordPos idx β)))
    (hrel : WordAndRel n k s (andRowsOf c P) V) :
    WordAndHolds c P wTable := by
  have hrowSat : ∀ r ∈ andRowsOf c P, r.Sat (slabTrace P wTable) := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    have hcol : ∀ (sel : SlabAndRow → SlabLin),
        (∀ t ∈ (sel (andRowsOf c P)[j]).terms, 64 * t.1 + 64 ≤ 2 ^ k) → ∀ i, i < 64 →
        colTab (andRowsOf c P) sel (segTab k (V s)) (i + 64 * j) =
          bitVal (((sel (andRowsOf c P)[j]).eval (slabTrace P wTable)).getLsbD i) := by
      intro sel hsel i hi
      have hd : (i + 64 * j) / 64 = j := by omega
      have hm : (i + 64 * j) % 64 = i := by omega
      unfold colTab opOf
      rw [hd, hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      apply wa_linBit_eval h2 _ _ i hi
      intro t ht β hβ
      have hβ64 := SlabShiftOp.src_lt t.2 i hi β hβ
      rw [hlay t.1 β hβ64 (hsel t ht), wa_getLsbD_slabTrace P wTable t.1 β hβ64]
    have hmem := List.getElem_mem hj
    have hA := hcol SlabAndRow.a (hterms _ hmem _ List.mem_cons_self)
    have hB := hcol SlabAndRow.b (hterms _ hmem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hC := hcol SlabAndRow.c
      (hterms _ hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hx : i + 64 * j < 2 ^ n := by omega
    have hdef := hrel (i + 64 * j) hx
    unfold andDefect at hdef
    rw [hA i hi, hB i hi, hC i hi, bitVal_mul, ← wa_bitVal_xor h2] at hdef
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    exact wa_bitVal_eq_zero hne hdef
  refine ⟨fun r hr => hrowSat r (List.mem_append_left _ hr), fun kk lin hk => ?_⟩
  have hlt : kk < P.projections.length := (List.getElem?_eq_some_iff.1 hk).1
  have hget : P.projections.getD kk SlabLin.zero = lin := by
    rw [List.getD_eq_getElem?_getD, hk, Option.getD_some]
  have := hrowSat (SlabAndRow.eqLin (P.projections.getD kk SlabLin.zero)
      (SlabLin.word (c.numWords + kk)))
    (List.mem_append_right _ (List.mem_map.2 ⟨kk, List.mem_range.2 hlt, rfl⟩))
  rwa [hget] at this

/-- Every row `WordAndZkCo` checks holds when `WordAndHolds` does. -/
theorem wa_andRowsOf_sat (c : SlabCircuit) (P : SlabPlan) (wTable : Nat → GF2_64)
    (hholds : WordAndHolds c P wTable) : ∀ r ∈ andRowsOf c P, r.Sat (slabTrace P wTable) := by
  intro r hr
  rcases List.mem_append.1 hr with h | h
  · exact hholds.1 r h
  · obtain ⟨kk, hkk, rfl⟩ := List.mem_map.1 h
    have hlt := List.mem_range.1 hkk
    have hsome : P.projections[kk]? = some (P.projections.getD kk SlabLin.zero) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact hholds.2 kk _ hsome

/-- **On a word segment holding the committed bits, `WordAndHolds` gives the relation.** -/
theorem wordAnd_relation_of_holds {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (h2 : Char2 R) (c : SlabCircuit) (P : SlabPlan) (wTable : Nat → GF2_64) (n k s : Nat)
    (V : Nat → List Bool → R)
    (hterms : TermsIn k (andRowsOf c P))
    (hlay : ∀ idx β, β < 64 → 64 * idx + 64 ≤ 2 ^ k →
      segTab k (V s) (64 * idx + β) = bitVal (tableBit wTable (P.wordPos idx β)))
    (hholds : WordAndHolds c P wTable) :
    WordAndRel n k s (andRowsOf c P) V := by
  intro x _
  unfold andDefect colTab opOf
  generalize hr : (andRowsOf c P).getD (x / 64) zeroRow = r
  have hrow : r.Sat (slabTrace P wTable) ∧
      ∀ lin ∈ [r.a, r.b, r.c], ∀ t ∈ lin.terms, 64 * t.1 + 64 ≤ 2 ^ k := by
    rw [List.getD_eq_getElem?_getD] at hr
    cases h : (andRowsOf c P)[x / 64]? with
    | none =>
      rw [h, Option.getD_none] at hr
      subst hr
      refine ⟨?_, ?_⟩
      · simp [SlabAndRow.Sat, zeroRow, SlabLin.eval, SlabLin.zero]
      · simp [zeroRow, SlabLin.zero]
    | some r' =>
      rw [h, Option.getD_some] at hr
      subst hr
      exact ⟨wa_andRowsOf_sat c P wTable hholds r' (List.mem_of_getElem? h),
        hterms r' (List.mem_of_getElem? h)⟩
  obtain ⟨hsat, hb⟩ := hrow
  have hi : x % 64 < 64 := Nat.mod_lt _ (by decide)
  have hcol : ∀ lin ∈ [r.a, r.b, r.c], linBit lin (x % 64) (segTab k (V s)) =
      bitVal ((lin.eval (slabTrace P wTable)).getLsbD (x % 64)) := fun lin hlin =>
    wa_linBit_eval h2 _ _ _ hi lin fun t ht β hβ => by
      have hβ64 := SlabShiftOp.src_lt t.2 _ hi β hβ
      rw [hlay t.1 β hβ64 (hb lin hlin t ht), wa_getLsbD_slabTrace P wTable t.1 β hβ64]
  rw [hcol r.a List.mem_cons_self, hcol r.b (List.mem_cons_of_mem _ List.mem_cons_self),
    hcol r.c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), bitVal_mul,
    ← wa_bitVal_xor h2]
  have hsat' : (r.a.eval (slabTrace P wTable) &&& r.b.eval (slabTrace P wTable)) ^^^
      r.c.eval (slabTrace P wTable) = 0#64 := hsat
  have hbit := congrArg (fun v => v.getLsbD (x % 64)) hsat'
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hbit
  exact (congrArg bitVal hbit).trans rfl

#assert_std_axioms wa_sumTo_ind_mul wa_foldr_termBit wa_colTab_split wa_mle_colTab wa_opOf_terms
#assert_std_axioms cubeSum_andTerms evalMle_andTerms andTerms_valid andTerms_deg wa_linDefects_all
#assert_std_axioms wordAndRed_sound wordAndRed_degSum wordAndCop_sound wordAndCop_fits
#assert_std_axioms wa_bitVal_xor wa_bitVal_eq_zero wa_termBit_eval wa_foldl_bit wa_linBit_eval
#assert_std_axioms wa_testBit_natOfBits wa_getLsbD_slabTrace wordAnd_holds_of_relation
#assert_std_axioms wa_andRowsOf_sat wordAnd_relation_of_holds

end Dsig.Compiler.SlabWordAndCop
