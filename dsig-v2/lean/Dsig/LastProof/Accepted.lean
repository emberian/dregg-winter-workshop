import Dsig.LastProof.Hashed

/-!
# `Dsig.LastProof.Accepted` — what an accepted last proof is of, off the counted coins

`accepted_hashed` says that where the verifier's checks pass, the opening taken as true of a table
`T`, either the table is what the circuit asks (`Cells`, `WiredOn`, the hashing's equations, the
columns) or the coins fell in one of the fifteen cases it lists, each bounded by its own theorem
(the table in `accepted_hashed`'s documentation). `Escaped` is those fifteen cases as one
proposition, and `accepted_of_not_escaped` the first side when the coins fell in none of them:
the rows that are on hold and the public rows are the public values (`WiredOn`), the table is of
digits, every cell satisfies the hashing's equations and the named columns are the rows exchanged.
`PanZk.Zkvm.LastProofSteps.accepted_whole` reads the same disjunction for a circuit's table.
-/

namespace Dsig.LastProof

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.Twist.Shared Dsig.BinField Dsig.Crypto.DovetailBitLift
open CommRingOps LawfulCommRing

section

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-- **The fifteen cases of the coins** that `accepted_hashed` counts, for a table `T`, coins `c` and
messages `p`. -/
def Escaped (k nch : Nat) (G : Nat → Gate) (pub : Nat → Limbs) (cols : Option (Nat × Nat)) (T : Nat → E)
    (c : CoinsH E) (p : SentH E) : Prop :=
  (valuesH nch pub cols c p ≠ truthsH k nch T cols c ∧
    combine c.gamma (valuesH nch pub cols c p) = combine c.gamma (truthsH k nch T cols c)) ∨
  (¬ Cells T (11 + k) ∧ mle (cellDefect T) c.tau = zero) ∨
  (mle (cellDefect T) c.tau ≠ zero ∧ scRun p.cells (fun _ => 6) [] zero c.z = some (evalMle (cellTerms T c.tau) c.z)) ∨
  ((List.range 4).map p.w ≠ wireTruths G k c.toCoinsW ∧
    combine c.nu ((List.range 4).map p.w) = combine c.nu (wireTruths G k c.toCoinsW)) ∨
  (combine c.nu ((List.range 4).map p.w) ≠ combine c.nu (wireTruths G k c.toCoinsW) ∧
    scRun p.wires (fun _ => nch + 1) [] (combine c.nu ((List.range 4).map p.w)) c.r2 =
      some (evalMle (wireTerms nch T c.toCoinsW) c.r2)) ∨
  ((List.range 12).map (fun j => p.rd (j / 3) (j % 3)) ≠ readTruths T G c.toCoinsW ∧
    combine c.mu ((List.range 12).map fun j => p.rd (j / 3) (j % 3)) = combine c.mu (readTruths T G c.toCoinsW)) ∨
  (combine c.mu ((List.range 12).map fun j => p.rd (j / 3) (j % 3)) ≠ combine c.mu (readTruths T G c.toCoinsW) ∧
    scRun p.reads (fun _ => 2) [] (combine c.mu ((List.range 12).map fun j => p.rd (j / 3) (j % 3))) c.s =
      some (evalMle (readTerms T G k c.toCoinsW) c.s)) ∨
  ((∃ r, r < 2 ^ k ∧ rowDefectR T G c.beta r ≠ zero) ∧ mle (rowDefectR T G c.beta) c.rho = zero) ∨
  (mle (rowDefectR T G c.beta) c.rho ≠ zero ∧
    scRun p.rows (fun _ => 4) [] zero c.r = some (evalMle (rowTermsR T G c.beta c.rho) c.r)) ∨
  ((∃ j, j < 16 ∧ pubDefect T c.beta pub j ≠ zero) ∧ pubRowsE T c.beta c.xi = pubE c.beta c.xi pub) ∨
  (¬ WiredOn k G pub T ∧ Cells T (11 + k) ∧ (∀ r, r < 2 ^ k → rowDefectR T G c.beta r = zero) ∧
    ∀ j, j < 16 → pubDefect T c.beta pub j = zero) ∨
  ((∃ x, x < 2 ^ (11 + k) ∧ hashDefectL T c.lambda x ≠ zero) ∧
    mle (fun y => hashDefectL T c.lambda (hCell k y)) c.tauh = zero) ∨
  (mle (fun y => hashDefectL T c.lambda (hCell k y)) c.tauh ≠ zero ∧
    scRun p.hash (hashDeg k) [] zero c.zh = some (evalMle (hashTerms k T c.tauh c.lambda) c.zh)) ∨
  ((∃ x, x < 2 ^ (11 + k) ∧ (hashDefect T x ≠ zero ∨ hashBit T x ≠ zero)) ∧
    ∀ x, x < 2 ^ (11 + k) → hashDefectL T c.lambda x = zero) ∨
  (∃ D R, cols = some (D, R) ∧ ¬ Cols D R T ∧ mle (colsDefect D R T) c.kappa = zero)

/-- **An accepted last proof, off the counted coins**: the table is of digits, every row of it that is
on holds and the public rows are the public values (`WiredOn`), every cell satisfies the hashing's
two equations, and the columns the circuit names are their rows exchanged. -/
theorem accepted_of_not_escaped (k nch : Nat) (G : Nat → Gate) (pub : Nat → Limbs) (cols : Option (Nat × Nat))
    (T : Nat → E) (c : CoinsH E) (p : SentH E) (h : AcceptsH k nch pub cols T c p)
    (hno : ¬ Escaped k nch G pub cols T c p) :
    Cells T (11 + k) ∧ WiredOn k G pub T ∧ (∀ x, x < 2 ^ (11 + k) → hashDefect T x = zero ∧ hashBit T x = zero) ∧
      ∀ D R, cols = some (D, R) → Cols D R T :=
  (accepted_hashed k nch G pub cols T c p h).resolve_right hno

end

#assert_std_axioms accepted_of_not_escaped

end Dsig.LastProof
