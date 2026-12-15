import PanZk.Zkvm.FpRaggedCore
import Dsig.Tactics.StdAxioms

namespace PanZk.Zkvm.FpBank
open PanZk.Zkvm.SemVmRegionsEmit Dsig.BinField

/-- The three freshly padded send coefficients in the final cubic round
sum to one. Even for a challenge equal to an interpolation node, some
fresh pad remains, hence the outer zero equation consumes a bank query. -/
theorem cubicFreshSum (r : BinExt320) :
    scK2 * ((r + scX) * (r + scX + 1)) +
    (scK2 * (r * (r + 1))) * (r + scX + 1) +
    (scK2 * (r * (r + 1))) * (r + scX) = 1 := by
  have char2 : (1 : BinExt320) + 1 = 0 := by decide +kernel
  have inverse := scK2_spec
  grind

/-- Reverse quadratic recurrence, including annihilating challenges. -/
theorem quadraticPullback (s r m0 m2 x : BinExt320) :
    s * (m0 + (x + m2 + m2*r) * r) =
    s*m0 + (s*r + s*r*r)*m2 + s*r*x := by
  grind

/-- Transposing the product seal's two equations onto the five pads.
Here a,b,p,x are the public sends and da,db,dp,dt are the pads. -/
theorem sealPullback (a b p x z e da db dp alpha dt u v : BinExt320) :
    u * (e * (a + da) + alpha + z) +
    v * (z * (b + db) + e * (p + dp) + (x + dt)) =
    (u * (e*a + z) + v * (z*b + e*p + x)) +
    (u*e)*da + (v*z)*db + (v*e)*dp + u*alpha + v*dt := by
  grind

/-- The segment pad appears once in the inner query and once in the
initial ClaimBatch reduction. The outer public factors depend on the
same two sends but never enter a fresh pad. -/
theorem segmentPullback (l w g b x : BinExt320) :
    l*(w*x) + b*(g*x) = (l*w + b*g)*x := by
  grind

#assert_std_axioms sealPullback
#assert_std_axioms segmentPullback
#assert_std_axioms cubicFreshSum
#assert_std_axioms quadraticPullback

end PanZk.Zkvm.FpBank
