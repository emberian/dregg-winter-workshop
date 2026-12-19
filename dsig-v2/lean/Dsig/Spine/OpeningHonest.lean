import Dsig.Spine.BinPcsVerifySound
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.OpeningHonest` — the honest list member of every word

`BinPcsMember.Honest` (`Dsig.Spine.Batch`) asks for the true sum-check of a committed word: partial
sums `Tsum`, round polynomials `(Q, E)` and folds `trueFinal` related by the verifier's round rule.
`BinPcsVerifySound.constMember_honest` built one for constant words only. This module builds it for
every word, as `pcs::open` computes it, and proves it honest.

* The word `w` (`2^wordVars` packed `GF2_64` words, the table `pcs::commit` takes) has the multilinear
  monomial (novel-basis) coefficients `mob wordVars w` (`mobius_gf64`; `evalM_mob`: they evaluate to
  `w` on the cube).
* A round with coin `(a, b)` folds the coefficients (`fold_round`): `p_e + a p_o + b t` in a fold
  round, `t = ty i p` the round's `β` operator, `p_e + a p_o` in a tail round (`foldStep`). The
  high coefficient past the folded `2^m` accumulates `b · tyH i p` (`highFrom`).
* `honestMember ty tyH`: `Tsum pref = Σ_y P_pref(y) W_pref(y)` over the cube of the rounds left
  (`P_pref` the folded polynomial, `W_pref` the ring-switching weight's multilinear extension at the
  coins so far), `(Q, E)` the true round polynomials (`roundQ`, `roundE`), `trueFinal` the folded
  coefficients and the high one.
* `honestMember_honest`: it is `Honest` for the verifier's own `finalEvalOf` and `wEvalOf`, for
  **every** operator `ty`: the round rule holds for any `β` term, because the weight does not
  depend on `β`.
* The deployed operator is `low(Y p_o)` (`times_y_ext` on the odd half, scales from
  `Subspaces::times_y_scales`): `yOp`, `yHigh`, from the subspace leading constants `leading`.
  `deployedMember r`, `deployedFold r` are the instance; `honestMembers_deployed` is
  `OpeningFs`'s former hypothesis `HonestMembers` for it, at every row of valid shape.
-/

namespace Dsig.Spine.OpeningHonest

set_option autoImplicit false

open Dsig.BinField Dsig.Piop CommRingOps LawfulCommRing Dsig.Crypto.RingSwitchSubfield
open Dsig.Spine Dsig.Spine.BinPcsVerify Dsig.Spine.BinPcsVerifyEval Dsig.Spine.BinPcsVerifySound
open Dsig.Category (mle bit mle_bits)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

abbrev E := BinExt320

/-! ## Multilinear polynomials by their monomial coefficients -/

/-- The multilinear polynomial with monomial coefficients `p` (variable `0` the low bit of the
index) at the point `xs`: bind variable `0` to `a`, `p' = p_e + a p_o`, and go on. -/
def evalM : (Nat → E) → List E → E
  | p, [] => p 0
  | p, a :: as => evalM (fun j => add (p (2 * j)) (mul a (p (2 * j + 1)))) as

theorem evalM_add : ∀ (xs : List E) (f g : Nat → E),
    evalM (fun j => add (f j) (g j)) xs = add (evalM f xs) (evalM g xs)
  | [], _, _ => rfl
  | a :: as, f, g => by
    show evalM (fun j => add (add (f (2 * j)) (g (2 * j))) (mul a (add (f (2 * j + 1)) (g (2 * j + 1))))) as =
      add (evalM (fun j => add (f (2 * j)) (mul a (f (2 * j + 1)))) as)
        (evalM (fun j => add (g (2 * j)) (mul a (g (2 * j + 1)))) as)
    rw [← evalM_add as]
    congr 1
    funext j
    field_alg

theorem evalM_mul : ∀ (xs : List E) (c : E) (f : Nat → E),
    evalM (fun j => mul c (f j)) xs = mul c (evalM f xs)
  | [], _, _ => rfl
  | a :: as, c, f => by
    show evalM (fun j => add (mul c (f (2 * j))) (mul a (mul c (f (2 * j + 1))))) as =
      mul c (evalM (fun j => add (f (2 * j)) (mul a (f (2 * j + 1)))) as)
    rw [← evalM_mul as]
    congr 1
    funext j
    field_alg

/-- The hypercube point `y` of `k` variables, variable `0` the low bit. -/
def cube (k y : Nat) : List E := (lsbBits k y).map bit

theorem evalM_even (p : Nat → E) (k y : Nat) :
    evalM p (cube (k + 1) (2 * y)) = evalM (fun j => p (2 * j)) (cube k y) := by
  unfold cube
  rw [lsbBits_even]
  show evalM (fun j => add (p (2 * j)) (mul zero (p (2 * j + 1)))) _ = _
  congr 1
  funext j
  field_alg

theorem evalM_odd (p : Nat → E) (k y : Nat) :
    evalM p (cube (k + 1) (2 * y + 1)) =
      add (evalM (fun j => p (2 * j)) (cube k y)) (evalM (fun j => p (2 * j + 1)) (cube k y)) := by
  unfold cube
  rw [lsbBits_odd, ← evalM_add]
  show evalM (fun j => add (p (2 * j)) (mul one (p (2 * j + 1)))) _ = _
  congr 1
  funext j
  field_alg

/-- The Möbius transform on `2^k` values, variable `0` first (`mobius_gf64`): the monomial
coefficients of the multilinear polynomial whose values on the cube are `f`. -/
def mob : Nat → (Nat → E) → Nat → E
  | 0, f => f
  | k + 1, f => fun j =>
    if j % 2 = 0 then mob k (fun i => f (2 * i)) (j / 2)
    else mob k (fun i => sub (f (2 * i + 1)) (f (2 * i))) (j / 2)

/-- **The Möbius coefficients evaluate to the table on the cube.** -/
theorem evalM_mob : ∀ (k : Nat) (f : Nat → E) (y : Nat), y < 2 ^ k → evalM (mob k f) (cube k y) = f y
  | 0, f, y, hy => by
    have : y = 0 := by simpa using hy
    subst this; rfl
  | k + 1, f, y, hy => by
    have hy2 : y / 2 < 2 ^ k := by rw [Nat.pow_succ] at hy; omega
    let b : E := bit (decide (y % 2 = 1))
    have hfun : (fun j => add (mob (k + 1) f (2 * j)) (mul b (mob (k + 1) f (2 * j + 1)))) =
        fun j => add (mob k (fun i => f (2 * i)) j)
          (mul b (mob k (fun i => sub (f (2 * i + 1)) (f (2 * i))) j)) := by
      funext j
      have h1 : (2 * j) % 2 = 0 := by omega
      have h2 : (2 * j + 1) % 2 = 1 := by omega
      have h3 : (2 * j) / 2 = j := by omega
      have h4 : (2 * j + 1) / 2 = j := by omega
      simp only [mob, h1, h2, h3, h4, ↓reduceIte, Nat.one_ne_zero]
    show evalM (fun j => add (mob (k + 1) f (2 * j)) (mul b (mob (k + 1) f (2 * j + 1)))) (cube k (y / 2)) = f y
    rw [hfun, evalM_add, evalM_mul, evalM_mob k _ _ hy2, evalM_mob k _ _ hy2]
    by_cases h : y % 2 = 1
    · have hb : b = one := by simp only [b, h, decide_true]; rfl
      rw [hb, show 2 * (y / 2) + 1 = y by omega]
      field_alg
    · have hb : b = zero := by simp only [b, h, decide_false]; rfl
      rw [hb, show 2 * (y / 2) = y by omega]
      field_alg

/-! ## The monomial sum the verifier's final evaluation computes -/

theorem rsum_mono (p : Nat → E) : ∀ rs : List E,
    rsum (2 ^ rs.length) (fun y => mul (p y) (mono rs y)) = evalM p rs
  | [] => by
    show add zero (mul (p 0) one) = p 0
    field_alg
  | r :: rs => by
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, rsum_even_odd]
    have h1 : ∀ y, mono (r :: rs) (2 * y) = mono rs y := fun y => by
      show mul (if (2 * y) % 2 = 1 then r else one) (mono rs ((2 * y) / 2)) = _
      rw [show (2 * y) % 2 = 0 by omega, show (2 * y) / 2 = y by omega]
      simp only [Nat.zero_ne_one, ↓reduceIte]
      field_alg
    have h2 : ∀ y, mono (r :: rs) (2 * y + 1) = mul r (mono rs y) := fun y => by
      show mul (if (2 * y + 1) % 2 = 1 then r else one) (mono rs ((2 * y + 1) / 2)) = _
      rw [show (2 * y + 1) % 2 = 1 by omega, show (2 * y + 1) / 2 = y by omega]
      simp only [↓reduceIte]
    simp only [h1, h2]
    show _ = evalM (fun j => add (p (2 * j)) (mul r (p (2 * j + 1)))) rs
    rw [← rsum_add', ← rsum_mono (fun j => add (p (2 * j)) (mul r (p (2 * j + 1)))) rs]
    exact rsum_congr' _ fun y _ => by field_alg

theorem monoSum_map_range (p : Nat → E) (rs : List E) :
    monoSum ((List.range (2 ^ rs.length)).map p) rs = evalM p rs := by
  rw [← rsum_mono]
  unfold monoSum
  refine rsum_congr' _ fun y hy => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hy]
  rfl

/-! ## The honest prover's folds -/

/-- One round's fold of the coefficients (`fold_round`): `p_e + a p_o + b (ty i p)` in fold round
`i < tf`, `p_e + a p_o` in a tail round. -/
def foldStep (ty : Nat → (Nat → E) → Nat → E) (tf i : Nat) (p : Nat → E) (x : E × E) : Nat → E :=
  if i < tf then fun j => add (add (p (2 * j)) (mul x.1 (p (2 * j + 1)))) (mul x.2 (ty i p j))
  else fun j => add (p (2 * j)) (mul x.1 (p (2 * j + 1)))

/-- The folds along the coins `xs`, from round `i`. -/
def foldFrom (ty : Nat → (Nat → E) → Nat → E) (tf : Nat) : Nat → (Nat → E) → List (E × E) → Nat → E
  | _, p, [] => p
  | i, p, x :: xs => foldFrom ty tf (i + 1) (foldStep ty tf i p x) xs

/-- The high coefficient past the folded ones: `Σ` over the fold rounds of `b · tyH i p`
(`high ^= beta * top.mul_gf64(scales[m])`). -/
def highFrom (ty : Nat → (Nat → E) → Nat → E) (tyH : Nat → (Nat → E) → E) (tf : Nat) :
    Nat → (Nat → E) → List (E × E) → E
  | _, _, [] => zero
  | i, p, x :: xs =>
    add (if i < tf then mul x.2 (tyH i p) else zero) (highFrom ty tyH tf (i + 1) (foldStep ty tf i p x) xs)

theorem foldFrom_append (ty : Nat → (Nat → E) → Nat → E) (tf : Nat) :
    ∀ (xs ys : List (E × E)) (i : Nat) (p : Nat → E),
      foldFrom ty tf i p (xs ++ ys) = foldFrom ty tf (i + xs.length) (foldFrom ty tf i p xs) ys
  | [], _, i, _ => by simp [foldFrom]
  | x :: xs, ys, i, p => by
    simp only [List.cons_append, foldFrom, List.length_cons]
    rw [foldFrom_append ty tf xs ys (i + 1), show i + 1 + xs.length = i + (xs.length + 1) by omega]

theorem foldFrom_snoc (ty : Nat → (Nat → E) → Nat → E) (tf : Nat) (xs : List (E × E)) (x : E × E)
    (p : Nat → E) : foldFrom ty tf 0 p (xs ++ [x]) = foldStep ty tf xs.length (foldFrom ty tf 0 p xs) x := by
  rw [foldFrom_append, Nat.zero_add]
  rfl

/-- After the fold rounds, the tail rounds' folds evaluate the polynomial at their coins. -/
theorem foldFrom_tail (ty : Nat → (Nat → E) → Nat → E) (tf : Nat) :
    ∀ (xs : List (E × E)) (i : Nat) (p : Nat → E), tf ≤ i →
      foldFrom ty tf i p xs 0 = evalM p (xs.map Prod.fst)
  | [], _, _, _ => rfl
  | x :: xs, i, p, h => by
    simp only [foldFrom, List.map_cons, evalM]
    rw [foldFrom_tail ty tf xs (i + 1) _ (by omega)]
    unfold foldStep
    simp only [show ¬ i < tf by omega, ↓reduceIte]

/-! ## The member -/

/-- The word's monomial coefficients, in the extension's first limb. -/
def coeffs0 (wv : Nat) (w : Nat → GF2_64) : Nat → E := mob wv fun y => ofLimb0 (w y)

/-- The multilinear extension of a weight table `t` (the ring-switching weight `wf`, with a word
claim's terms batched in or not) at the coins `pref`, at the hypercube point `y` of the rounds
left. -/
def wAt (wv : Nat) (t : List Bool → E) (pref : List (E × E)) (y : Nat) : E :=
  mle (pref.map Prod.fst ++ cube (wv - pref.length) y) t

/-- The parts of a round polynomial `q(X) = Σ_y (F0 + X G)(W0 + X (W1 - W0))`, coefficient by
coefficient, at the point `y`. -/
def qParts (F0 G W0 W1 : Nat → E) : List (Nat → E) :=
  [fun y => mul (F0 y) (W0 y), fun y => add (mul (F0 y) (sub (W1 y) (W0 y))) (mul (G y) (W0 y)),
    fun y => mul (G y) (sub (W1 y) (W0 y))]

/-- The parts of a fold round's `β` term `e(X) = Σ_y T (W0 + X (W1 - W0))`. -/
def eParts (T W0 W1 : Nat → E) : List (Nat → E) :=
  [fun y => mul (T y) (W0 y), fun y => mul (T y) (sub (W1 y) (W0 y))]

/-- A polynomial whose coefficients are sums over `n` points. -/
def sumPoly (n : Nat) (parts : List (Nat → E)) : UniPoly E := ⟨parts.map fun c => rsum n c⟩

theorem eval_sumPoly (n : Nat) (a : E) : ∀ parts : List (Nat → E),
    (sumPoly n parts).eval a = rsum n fun y => UniPoly.evalCoeffs (parts.map fun c => c y) a
  | [] => (rsum_zero' n).symm
  | c :: cs => by
    have ih := eval_sumPoly n a cs
    simp only [sumPoly, UniPoly.eval, List.map_cons, UniPoly.evalCoeffs] at ih ⊢
    rw [ih, rsum_add', rsum_mul']

/-- **The honest member of the word `w`** for the round operator `ty` and its high coefficient
`tyH`, at `wv` word variables, `tf` fold rounds and `fv` final variables, against the weight table
`wt η α` (`wf` for evaluation claims; `claimWeight` with a word claim). -/
def honestMember (ty : Nat → (Nat → E) → Nat → E) (tyH : Nat → (Nat → E) → E) (wv tf fv : Nat)
    (wt : E → E → List Bool → E) (w : Nat → GF2_64) : (BinPcsMember bin320) :=
  let P := fun pref => foldFrom ty tf 0 (coeffs0 wv w) pref
  let k := fun (pref : List (E × E)) => wv - (pref.length + 1)
  let F0 := fun (pref : List (E × E)) y => evalM (fun j => P pref (2 * j)) (cube (k pref) y)
  let G := fun (pref : List (E × E)) y => evalM (fun j => P pref (2 * j + 1)) (cube (k pref) y)
  let T := fun (pref : List (E × E)) y => evalM (ty pref.length (P pref)) (cube (k pref) y)
  let W0 := fun η α (pref : List (E × E)) y => wAt wv (wt η α) pref (2 * y)
  let W1 := fun η α (pref : List (E × E)) y => wAt wv (wt η α) pref (2 * y + 1)
  { wTable := w
    Tsum := fun η α pref => rsum (2 ^ (wv - pref.length)) fun y =>
      mul (evalM (P pref) (cube (wv - pref.length) y)) (wAt wv (wt η α) pref y)
    Q := fun η α pref => sumPoly (2 ^ k pref) (qParts (F0 pref) (G pref) (W0 η α pref) (W1 η α pref))
    E := fun η α pref => sumPoly (2 ^ k pref) (eParts (T pref) (W0 η α pref) (W1 η α pref))
    trueP := fun rs => P rs 0
    trueFinal := fun rFold =>
      (List.range (2 ^ fv)).map (P rFold) ++ [highFrom ty tyH tf 0 (coeffs0 wv w) rFold] }

/-! ## It is honest -/

theorem wAt_nil (wv : Nat) (t : List Bool → E) (y : Nat) :
    wAt wv t [] y = t (lsbBits wv y) := by
  unfold wAt cube
  simp only [List.map_nil, List.nil_append, List.length_nil, Nat.sub_zero]
  rw [mle_bits]

theorem wAt_full (wv : Nat) (t : List Bool → E) (rs : List (E × E))
    (h : rs.length = wv) : wAt wv t rs 0 = mle (rs.map Prod.fst) t := by
  unfold wAt
  rw [h, Nat.sub_self]
  show mle (rs.map Prod.fst ++ []) _ = _
  rw [List.append_nil]

theorem wAt_split (wv : Nat) (t : List Bool → E) (pref : List (E × E)) (y : Nat)
    (h : pref.length < wv) (b : Bool) :
    wAt wv t pref (2 * y + (if b then 1 else 0)) =
      mle ((pref.map Prod.fst ++ [bit b]) ++ cube (wv - (pref.length + 1)) y) t := by
  unfold wAt cube
  rw [show wv - pref.length = (wv - (pref.length + 1)) + 1 by omega]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [lsbBits_even]
    simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
  · simp only [↓reduceIte]
    rw [lsbBits_odd]
    simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append]

theorem wAt_snoc (wv : Nat) (t : List Bool → E) (pref : List (E × E)) (x : E × E)
    (y : Nat) (h : pref.length < wv) :
    wAt wv t (pref ++ [x]) y =
      add (wAt wv t pref (2 * y))
        (mul x.1 (sub (wAt wv t pref (2 * y + 1)) (wAt wv t pref (2 * y)))) := by
  have h0 := wAt_split wv t pref y h false
  have h1 := wAt_split wv t pref y h true
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h0 h1
  rw [h0, h1]
  unfold wAt
  simp only [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_singleton]
  exact mle_interp t x.1 (pref.map Prod.fst) _

/-- **Every word's member is honest against any weight table, for every round operator.** At a
shape with `finalVars ≤ wordVars`, the member of any word `w` with any `β` operator `ty` and high
term `tyH`, against a weight table `wt` whose sum against the word is the batch the verifier starts
from (`hstart`) and whose multilinear extension is the verifier's `wEval` (`hend`), is `Honest`
for `finalEvalOf` and `wEval`. -/
theorem honestMember_honest_of (p : BinPcsShape) (hfv : p.finalVars ≤ p.wordVars)
    (claims : List (Claim E)) (wc : Option (WordClaimOn E)) (wt : E → E → List Bool → E)
    (wEval : E → E → List E → E) (w : Nat → GF2_64)
    (hstart : ∀ η α, rsum (2 ^ p.wordVars) (fun y => mul (ofLimb0 (w y)) (wt η α (lsbBits p.wordVars y))) =
      withWord claims.length η
        (query 320 (2 ^ p.wordVars) (fun k y => extBit (combinedHiWeight p.wordVars claims η y) k)
          (fun y => ofLimb0 (w y)) α) (wc.map fun x => wordTrue w x.1))
    (hend : ∀ η α (rs : List (E × E)), rs.length = p.wordVars →
      mle (rs.map Prod.fst) (wt η α) = wEval η α (rs.map Prod.fst))
    (ty : Nat → (Nat → E) → Nat → E) (tyH : Nat → (Nat → E) → E) :
    (honestMember ty tyH p.wordVars p.totalFolds p.finalVars wt w).Honest p claims wc
      (finalEvalOf p.finalVars) wEval := by
  have htf : p.totalFolds + p.finalVars = p.wordVars := by unfold BinPcsShape.totalFolds; omega
  let wv := p.wordVars
  let P := fun pref => foldFrom ty p.totalFolds 0 (coeffs0 wv w) pref
  refine ⟨fun η α => ?_, fun η α rs hrs => ?_, fun _ _ _ _ => by simp [honestMember, sumPoly, qParts],
    fun _ _ _ _ => by simp [honestMember, sumPoly, eParts], fun η α pref hp => ?_,
    fun η α pref x hp => ?_, fun rs hrs => ?_⟩
  · -- The sum-check starts at the batch.
    show rsum (2 ^ (wv - 0)) _ = _
    rw [Nat.sub_zero]
    refine Eq.trans ?_ (hstart η α)
    refine rsum_congr' _ fun y hy => ?_
    show mul (evalM (coeffs0 wv w) (cube wv y)) (wAt wv (wt η α) [] y) = _
    rw [wAt_nil]
    unfold coeffs0
    rw [evalM_mob _ _ _ hy]
  · -- It ends at `trueP · wEval`.
    show rsum (2 ^ (wv - rs.length)) _ = _
    rw [hrs, Nat.sub_self]
    show add zero (mul (evalM (P rs) (cube 0 0)) (wAt wv (wt η α) rs 0)) = _
    rw [wAt_full _ _ _ hrs, hend η α rs hrs, zero_add]
    rfl
  · -- `q(0) + q(1)` is the current partial sum.
    show add ((sumPoly _ _).eval zero) ((sumPoly _ _).eval one) =
      rsum (2 ^ (wv - pref.length)) fun y =>
        mul (evalM (P pref) (cube (wv - pref.length) y)) (wAt wv (wt η α) pref y)
    rw [eval_sumPoly, eval_sumPoly, ← rsum_add']
    rw [show wv - pref.length = (wv - (pref.length + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm,
      rsum_even_odd, ← rsum_add']
    refine rsum_congr' _ fun y _ => ?_
    rw [evalM_even, evalM_odd]
    simp only [qParts, List.map_cons, List.map_nil, UniPoly.evalCoeffs]
    field_alg
  · -- The round rule.
    have hl : (pref ++ [x]).length = pref.length + 1 := by simp
    show rsum (2 ^ (wv - (pref ++ [x]).length)) (fun y =>
        mul (evalM (P (pref ++ [x])) (cube (wv - (pref ++ [x]).length) y))
          (wAt wv (wt η α) (pref ++ [x]) y)) = affNext _ (sumPoly _ _) (sumPoly _ _) x.1 x.2
    rw [hl]
    have hP : P (pref ++ [x]) = foldStep ty p.totalFolds pref.length (P pref) x :=
      foldFrom_snoc ty p.totalFolds pref x _
    rw [hP]
    unfold affNext foldStep
    by_cases hf : pref.length < p.totalFolds
    · simp only [hf, decide_true, ↓reduceIte]
      rw [eval_sumPoly, eval_sumPoly, ← rsum_mul', ← rsum_add']
      refine rsum_congr' _ fun y _ => ?_
      rw [evalM_add, evalM_add, evalM_mul, evalM_mul, wAt_snoc _ _ _ _ _ hp]
      simp only [qParts, eParts, List.map_cons, List.map_nil, UniPoly.evalCoeffs]
      field_alg
    · simp only [hf, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [eval_sumPoly]
      refine rsum_congr' _ fun y _ => ?_
      rw [evalM_add, evalM_mul, wAt_snoc _ _ _ _ _ hp]
      simp only [qParts, List.map_cons, List.map_nil, UniPoly.evalCoeffs]
      field_alg
  · -- The final polynomial's low coefficients evaluate to `trueP`.
    show finalEvalOf p.finalVars ((List.range (2 ^ p.finalVars)).map (P (rs.take p.totalFolds)) ++ _)
      ((rs.map Prod.fst).drop p.totalFolds) = P rs 0
    have hlen : ((rs.map Prod.fst).drop p.totalFolds).length = p.finalVars := by
      rw [List.length_drop, List.length_map, hrs]; omega
    rw [finalEvalOf_eq_monoSum _ _ _ (by simp) hlen, List.take_left' (by simp), ← hlen,
      monoSum_map_range]
    have hsplit : P rs = foldFrom ty p.totalFolds p.totalFolds (P (rs.take p.totalFolds))
        (rs.drop p.totalFolds) := by
      show foldFrom ty p.totalFolds 0 (coeffs0 wv w) rs = _
      conv => lhs; rw [← List.take_append_drop p.totalFolds rs]
      rw [foldFrom_append, Nat.zero_add, List.length_take, Nat.min_eq_left (by omega)]
    rw [hsplit, foldFrom_tail ty _ _ _ _ (Nat.le_refl _), List.map_drop]

/-- **Every word's member is honest, for every round operator.** At a shape with
`finalVars ≤ wordVars`, for claims on `6 + wordVars` variables, the member of any word `w` with any
`β` operator `ty` and high term `tyH` is `Honest` for the verifier's `finalEvalOf` and `wEvalOf`:
`honestMember_honest_of` at the weight `wf`. -/
theorem honestMember_honest (p : BinPcsShape) (hfv : p.finalVars ≤ p.wordVars)
    (claims : List (Claim E)) (hcl : ∀ cl ∈ claims, cl.1.length = 6 + p.wordVars)
    (ty : Nat → (Nat → E) → Nat → E) (tyH : Nat → (Nat → E) → E) (w : Nat → GF2_64) :
    (honestMember ty tyH p.wordVars p.totalFolds p.finalVars (wf p.wordVars claims) w).Honest p claims
      none (finalEvalOf p.finalVars) (wEvalOf claims) := by
  refine honestMember_honest_of p hfv claims none (wf p.wordVars claims) (wEvalOf claims) w
    (fun η α => ?_) (fun η α rs hrs => ?_) ty tyH
  · show _ = query 320 _ _ _ α
    rw [query_eq_rsum_trueWeight]
    refine rsum_congr' _ fun y hy => ?_
    unfold wf
    rw [bitsNat_lsbBits _ y hy]
  · rw [wEvalOf_eq_mle claims η α _ (by
      intro cl hc; rw [List.length_map, hrs]; exact hcl cl hc), List.length_map, hrs]
    rfl

/-! ## With a word claim

The word claim's terms are a second weight: `Σ_j w_j [y = idx_j]` on the cube (`wordInd`). Its sum
against the word is `wordTrue`, so the member against `claimWeight` (the ring-switching weight
with the word's terms batched in at `η^K`) starts where the verifier with the word claim does. -/

/-- The word claim's terms as a weight table: `Σ_j w_j [bitsNat bs = idx_j]`. -/
def wordInd (terms : List (Nat × E)) (bs : List Bool) : E :=
  terms.foldl (fun acc t => add acc (mul t.2 (ind (decide (bitsNat bs = t.1))))) zero

/-- The weight table with an optional word claim batched in: `wf + η^K Σ_j w_j [· = idx_j]`. -/
def claimWeight (wv : Nat) (claims : List (Claim E)) (wc : Option (WordClaimOn E)) (η α : E)
    (bs : List Bool) : E :=
  withWord claims.length η (wf wv claims η α bs) (wc.map fun x => wordInd x.1 bs)

theorem rsum_mul_ind (P : Nat → E) (i : Nat) :
    ∀ n, i < n → rsum n (fun y => mul (P y) (ind (decide (y = i)))) = P i
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    show add (rsum n _) (mul (P n) (ind (decide (n = i)))) = P i
    by_cases hi : i = n
    · subst hi
      have h0 : rsum i (fun y => mul (P y) (ind (decide (y = i)))) = zero := by
        rw [rsum_congr' (g := fun _ => zero) i fun y hy => by
          rw [show decide (y = i) = false from decide_eq_false (by omega)]
          exact mul_zero _]
        exact rsum_zero' i
      rw [h0, decide_eq_true rfl]
      show add zero (mul (P i) one) = P i
      rw [zero_add, mul_one]
    · rw [rsum_mul_ind P i n (by omega), decide_eq_false (Ne.symm hi)]
      show add (P i) (mul (P n) zero) = P i
      rw [mul_zero, add_zero]

theorem rsum_wordInd (P : Nat → E) (n : Nat) :
    ∀ (terms : List (Nat × E)) (A : Nat → E), (∀ t ∈ terms, t.1 < n) →
      rsum n (fun y => mul (P y)
          (terms.foldl (fun acc t => add acc (mul t.2 (ind (decide (y = t.1))))) (A y))) =
        terms.foldl (fun acc t => add acc (mul t.2 (P t.1))) (rsum n fun y => mul (P y) (A y))
  | [], _, _ => rfl
  | t :: ts, A, h => by
    simp only [List.foldl_cons]
    rw [rsum_wordInd P n ts (fun y => add (A y) (mul t.2 (ind (decide (y = t.1)))))
      (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))]
    congr 1
    have hsplit : (fun y => mul (P y) (add (A y) (mul t.2 (ind (decide (y = t.1)))))) =
        fun y => add (mul (P y) (A y)) (mul t.2 (mul (P y) (ind (decide (y = t.1))))) :=
      funext fun y => by field_alg
    rw [hsplit, rsum_add', rsum_mul', rsum_mul_ind P t.1 n (h t List.mem_cons_self)]

/-- **The weight with a word claim starts at the verifier's batch.** For indices on the cube, the
sum of the word against `claimWeight` is the ring-switched claim with `η^K wordTrue` batched in. -/
theorem claimWeight_start (wv : Nat) (claims : List (Claim E)) (wc : Option (WordClaimOn E))
    (hidx : ∀ x ∈ wc, ∀ t ∈ x.1, t.1 < 2 ^ wv) (w : Nat → GF2_64) (η α : E) :
    rsum (2 ^ wv) (fun y => mul (ofLimb0 (w y)) (claimWeight wv claims wc η α (lsbBits wv y))) =
      withWord claims.length η
        (query 320 (2 ^ wv) (fun k y => extBit (combinedHiWeight wv claims η y) k)
          (fun y => ofLimb0 (w y)) α) (wc.map fun x => wordTrue w x.1) := by
  rw [query_eq_rsum_trueWeight]
  have hwf : ∀ y, y < 2 ^ wv → wf wv claims η α (lsbBits wv y) = trueWeight wv claims η α y := fun y hy => by
    unfold wf; rw [bitsNat_lsbBits _ y hy]
  cases wc with
  | none =>
    exact rsum_congr' _ fun y hy => by
      show mul _ (wf wv claims η α (lsbBits wv y)) = _
      rw [hwf y hy]
  | some x =>
    have hi : ∀ y, y < 2 ^ wv → wordInd x.1 (lsbBits wv y) =
        x.1.foldl (fun acc t => add acc (mul t.2 (ind (decide (y = t.1))))) zero := fun y hy => by
      unfold wordInd; rw [bitsNat_lsbBits _ y hy]
    rw [rsum_congr' (g := fun y => add (mul (ofLimb0 (w y)) (trueWeight wv claims η α y))
        (mul (etaPow η claims.length) (mul (ofLimb0 (w y))
          (x.1.foldl (fun acc t => add acc (mul t.2 (ind (decide (y = t.1))))) (zero : E))))) _
      fun y hy => by
        show mul _ (add (wf wv claims η α (lsbBits wv y)) (mul _ (wordInd x.1 (lsbBits wv y)))) = _
        rw [hwf y hy, hi y hy]
        field_alg]
    rw [rsum_add', rsum_mul', rsum_wordInd (fun y => ofLimb0 (w y)) _ x.1 (fun _ => zero)
      (hidx x rfl)]
    have h0 : (rsum (2 ^ wv) fun y => mul (ofLimb0 (w y)) (zero : E)) = zero := by
      rw [rsum_congr' (g := fun _ => zero) _ fun y _ => mul_zero _]; exact rsum_zero' _
    rw [h0]
    rfl

/-- **The member with a word claim is honest.** At a shape with `finalVars ≤ wordVars`, for a word
claim whose indices are on the cube (what `WordClaim.valid` checks), the member of any word `w`
against `claimWeight` is `Honest` for `finalEvalOf` and any `wEval` that is the multilinear
extension of `claimWeight` (`hend`: `BinPcsCWcVerify.mle_claimWeight` for the verifier's
`wEvalOfWords`). -/
theorem claimWeight_honest (p : BinPcsShape) (hfv : p.finalVars ≤ p.wordVars)
    (claims : List (Claim E)) (wc : Option (WordClaimOn E))
    (hidx : ∀ x ∈ wc, ∀ t ∈ x.1, t.1 < 2 ^ p.wordVars) (wEval : E → E → List E → E)
    (hend : ∀ η α (rs : List (E × E)), rs.length = p.wordVars →
      mle (rs.map Prod.fst) (claimWeight p.wordVars claims wc η α) = wEval η α (rs.map Prod.fst))
    (ty : Nat → (Nat → E) → Nat → E) (tyH : Nat → (Nat → E) → E) (w : Nat → GF2_64) :
    (honestMember ty tyH p.wordVars p.totalFolds p.finalVars (claimWeight p.wordVars claims wc) w).Honest
      p claims wc (finalEvalOf p.finalVars) wEval :=
  honestMember_honest_of p hfv claims wc _ wEval w
    (fun η α => claimWeight_start p.wordVars claims wc hidx w η α) hend ty tyH

/-! ## The deployed operator: `low(Y p_o)` -/

/-- The leading constants `a_s = b^(s)_0` of `Subspaces::on_coset` before normalization, steps
`0 .. n - 1` (the recursion of `twBasesGo`). -/
def leadingGo : Nat → List GF2_64 → List GF2_64
  | 0, _ => []
  | n + 1, basis =>
    let g := GF2_64.inv (basis.headD zero)
    let tw := basis.tail.map fun b => mul b g
    basis.headD zero :: leadingGo n (tw.map fun w => add (mul w w) w)

/-- `Subspaces::leading` of `params.subspaces(word_vars + 1)`, the subspaces the opening folds on
(independent of the domain offset). -/
def leading (r : Row) : List GF2_64 := leadingGo (wordVars r + 1) ((List.range (d0 r)).map xPow)

/-- `times_y_scales(step + 1, ·)[k]`: `A_k = a_(step+2) ⋯ a_(step+k+1)`. -/
def yScale (lead : List GF2_64) (step k : Nat) : GF2_64 :=
  ((List.range k).map fun i => lead.getD (step + 2 + i) zero).foldl mul one

/-- The trailing zero bits of `x` (below `2^64`). -/
def tzGo : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, x => if x % 2 = 1 then 0 else tzGo f (x / 2) + 1

/-- `times_y_ext`: coefficient `x` of `low(Y q)` at fold round `step`: `0` at `x = 0`, else
`A_r (q[x - 1] + q[x + 2^r - 1])`, `r` the trailing zeros of `x` (`A_0 = 1`). -/
def timesY (lead : List GF2_64) (step : Nat) (q : Nat → E) (x : Nat) : E :=
  if x = 0 then zero else
  let r := tzGo 64 x
  let s := add (q (x - 1)) (q (x + 2 ^ r - 1))
  if r = 0 then s else mulG s (yScale lead step r)

/-- The deployed `β` operator of fold round `step`: `low(Y p_o)` (`times_y_odd_ext`). -/
def yOp (lead : List GF2_64) (step : Nat) (p : Nat → E) : Nat → E :=
  timesY lead step fun j => p (2 * j + 1)

/-- The deployed high term of fold round `step`: `A_m p[2^(m+1) - 1]`, `m = wordVars - step - 1`
(`times_y_high` of the odd half). -/
def yHigh (wv : Nat) (lead : List GF2_64) (step : Nat) (p : Nat → E) : E :=
  mulG (p (2 * (2 ^ (wv - step - 1) - 1) + 1)) (yScale lead step (wv - step - 1))

/-- **The member `pcs::open` folds**: every word's honest member with the deployed operator. -/
def deployedMember (r : Row) (w : Nat → GF2_64) (claims : List (Claim E)) : (BinPcsMember bin320) :=
  honestMember (yOp (leading r)) (yHigh (wordVars r) (leading r)) r.shape.wordVars r.shape.totalFolds
    r.finalVars (wf r.shape.wordVars claims) w

/-- **The final polynomial `pcs::open` sends** at the fold coins `rFold`: the folded coefficients
and the high one (claim-independent). -/
def deployedFold (r : Row) (w : Nat → GF2_64) (rFold : List (E × E)) : List E :=
  (deployedMember r w []).trueFinal rFold

/-- The members the verifier's own evaluations make honest: each word's member is `Honest` for
`finalEvalOf` and `wEvalOf`, has the word as its table, and folds by `fold` (claim-independent). -/
def HonestMembers (r : Row) (mem : (Nat → GF2_64) → List (Claim E) → (BinPcsMember bin320))
    (fold : (Nat → GF2_64) → List (E × E) → List E) : Prop :=
  ∀ w claims, (∀ cl ∈ claims, cl.1.length = 6 + r.shape.wordVars) →
    (mem w claims).Honest r.shape claims none (finalEvalOf r.finalVars) (wEvalOf claims) ∧
    (mem w claims).wTable = w ∧ (mem w claims).trueFinal = fold w

/-- **The deployed members are honest**, at every row whose final polynomial has at most as many
variables as the word. -/
theorem honestMembers_deployed (r : Row) (hfv : r.finalVars ≤ r.shape.wordVars) :
    HonestMembers r (deployedMember r) (deployedFold r) :=
  fun w claims hcl => ⟨honestMember_honest r.shape hfv claims hcl _ _ w, rfl, rfl⟩

#assert_std_axioms evalM_mob monoSum_map_range foldFrom_tail honestMember_honest_of honestMember_honest
  honestMembers_deployed rsum_mul_ind rsum_wordInd claimWeight_start claimWeight_honest

end Dsig.Spine.OpeningHonest
