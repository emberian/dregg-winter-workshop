import Dsig.ConcreteSecurity.BinZkPlan
import Dsig.ConcreteSecurity.QuarterRowBound

/-! Conditional arithmetic only. Use the same five folds, 64 challenge allowance,
degree check, sampling credit and QROM envelope as QuarterRowBound.
Vary the domain size and pay one extra pad column per extra query.
Neither the hiding rank nor the cryptographic reductions are proved here. -/
namespace Dsig.ConcreteSecurity.RowHeadroom
set_option exponentiation.threshold 8192

open Dsig.Spine (qromEnvelopeAt)
open QuarterRowBound (projected credit height Plan)

def width (q : Nat) := 384 + q + 16
def cost (n : Nat) (p : Plan) : Frac :=
  let list := n * (p.threshold - p.degree) / (p.threshold^2 - n * p.degree)
  let ex := Frac.ofDiv (height * (2*p.multiplicity+1)^3 * n^2) (3*p.degree)
  ex * Frac.twoNeg 320 + Frac.ofDiv (list * (2+319+2*height)) (2^320) +
    (Frac.ofDiv (p.threshold - 1) n)^p.queries * Frac.twoNeg credit

def valid (n : Nat) (p : Plan) : Prop :=
  let suff := fun m : Nat => (2*m+1)^2*p.degree*n ≤ (2*m*p.threshold)^2
  p.degree + 1 = width p.queries ∧ width p.queries ≤ 512 ∧
  1 ≤ p.degree ∧ p.degree+2 ≤ n ∧ p.degree+1 ≤ p.threshold ∧ p.threshold ≤ n ∧
  n*p.degree < p.threshold^2 ∧ 3 ≤ p.multiplicity ∧
  suff p.multiplicity ∧ ¬suff (p.multiplicity-1)

def half : Plan := ⟨471, 8840, 4, 72⟩
def quarterSize : Plan := ⟨480, 6077, 6, 81⟩

theorem control : cost (2^18) projected = projected.budget credit := by rfl

theorem headroom :
    valid (2^17) half ∧ valid (2^16) quarterSize ∧
    qromEnvelopeAt 64 64 384 (cost (2^17) half) ≤ Frac.twoNeg 148 ∧
    qromEnvelopeAt 64 64 384 (cost (2^16) quarterSize) ≤ Frac.twoNeg 148 ∧
    ((2^20 : Nat) : Frac) * Frac.twoNeg 148 ≤ Frac.twoNeg 128 := by
  unfold valid
  decide +kernel

-- Even the smallest multiplicity in this accounting, omitting sampling
-- and all remaining checks, misses the per-node target at the old degree.
theorem old_fold_term :
    Frac.twoNeg 148 < qromEnvelopeAt 64 64 384
      ({ projected with multiplicity := 3 } : Plan).foldError := by decide +kernel

-- With 2^80 queries the digest term alone prevents this much headroom.
theorem digest_term :
    Frac.twoNeg 148 < qromEnvelopeAt 80 64 384 0 ∧
    Frac.twoNeg 148 < qromEnvelopeAt 80 64 400 0 ∧
    qromEnvelopeAt 80 64 408 0 ≤ Frac.twoNeg 148 := by decide +kernel

#assert_std_axioms control headroom old_fold_term digest_term
end Dsig.ConcreteSecurity.RowHeadroom
