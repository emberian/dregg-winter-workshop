import Dsig.Crypto.HiddenAlgebra

/-!
# `Dsig.Spine.Sumcheck`: the sum-check round verifiers of `dsig-field`

The verifier side of `dsig_field::sumcheck` and of the degree-two rounds
of `dsig-sheetpan` (`structured.rs`), over any commutative ring `F` with
interpolation nodes `node` (`Field::domain_node`) and an inverse `inv`
(`Field::inverse`). At `F = BinExt320` they are the Rust functions.

* `decodeRoundEvals`, `interpolateAt` and `reduceRound` are
  `decode_round_evals`, `poly::interpolate_at` (with its batch inversion:
  one inverse of the product of the denominators) and `reduce_round`;
* `verifyRounds` is `verify_rounds`, the challenges taken from a stream
  `ch` from position `pos` on (the transcript draws one per round, after
  absorbing the round's message);
* `verifyQuad` is `structured::verify_quad_inner`, whose rounds are
  `[c0, c2]` with `quad_next_claim` (`HiddenAlgebra.quadNext`);
* `eqEval` is `poly::eq_eval` and `eqAt` an entry of `poly::eq_table`.

Users: `Dsig.Spine.BinExtShout`, `Dsig.Spine.Radix4FftGkr`.
-/

namespace Dsig.Spine.Sumcheck

open Lean.Grind

set_option autoImplicit false

variable {F : Type} [CommRing F]

/-- `Π_{j < n, j ≠ i} f j`, `j` ascending. -/
def prodExcept (n i : Nat) (f : Nat → F) : F :=
  ((List.range n).filter (· ≠ i)).foldl (fun acc j => acc * f j) 1

/-- `decode_round_evals`: `[p(0), claim - p(0), p(node 2), …]`. -/
def decodeRoundEvals (claim : F) (msg : List F) (degree : Nat) : Option (List F) :=
  if msg.length ≠ degree ∨ degree = 0 then none
  else some (msg.headD 0 :: (claim - msg.headD 0) :: msg.tail)

variable (node : Nat → F) (inv : F → F)

/-- `poly::interpolate_at`: the polynomial through `(node i, evals[i])` at `r`,
    `Σ_i evals[i] · (inv D · Π_{j ≠ i} den_j) · Π_{j ≠ i} (r - node j)` with
    `den_i = Π_{j ≠ i} (node i - node j)` and `D = Π den_i`. -/
def interpolateAt (evals : List F) (r : F) : F :=
  match evals with
  | [] => 0
  | [e] => e
  | _ =>
    let n := evals.length
    let den := fun i => prodExcept n i fun j => node i - node j
    let dInv := inv ((List.range n).foldl (fun acc i => acc * den i) 1)
    (List.range n).foldl (fun acc i =>
      acc + evals.getD i 0 * (dInv * prodExcept n i den) * prodExcept n i fun j => r - node j) 0

/-- `reduce_round`. -/
def reduceRound (claim : F) (msg : List F) (degree : Nat) (r : F) : Option F :=
  (decodeRoundEvals claim msg degree).map fun evals => interpolateAt node inv evals r

/-- The rounds `msgs` from `claim`, the `i`-th with challenge `ch (pos + i)`. -/
def rounds (degree : Nat) (ch : Nat → F) : Nat → F → List (List F) → Option F
  | _, claim, [] => some claim
  | pos, claim, msg :: rest => do
    let next ← reduceRound node inv claim msg degree (ch pos)
    rounds degree ch (pos + 1) next rest

/-- `verify_rounds`: the point and the reduced claim. -/
def verifyRounds (claim : F) (msgs : List (List F)) (vars degree : Nat) (ch : Nat → F) (pos : Nat) :
    Option (List F × F) :=
  if msgs.length ≠ vars then none
  else (rounds node inv degree ch pos claim msgs).map fun c => ((List.range vars).map fun i => ch (pos + i), c)

/-- The degree-two rounds `[c0, c2]` from `claim`. -/
def quadRounds (ch : Nat → F) : Nat → F → List (F × F) → F
  | _, claim, [] => claim
  | pos, claim, (c0, c2) :: rest => quadRounds ch (pos + 1) (Dsig.Crypto.HiddenAlgebra.quadNext claim c0 c2 (ch pos)) rest

/-- The degree-two rounds read only the challenges at their own positions. -/
theorem quadRounds_congr (ch ch' : Nat → F) : ∀ (msgs : List (F × F)) (pos pos' : Nat) (claim : F),
    (∀ i, i < msgs.length → ch (pos + i) = ch' (pos' + i)) →
    quadRounds ch pos claim msgs = quadRounds ch' pos' claim msgs
  | [], _, _, _, _ => rfl
  | (c0, c2) :: rest, pos, pos', claim, h => by
    simp only [quadRounds]
    rw [show ch pos = ch' pos' from by simpa using h 0 (by simp)]
    exact quadRounds_congr ch ch' rest (pos + 1) (pos' + 1) _ fun i hi => by
      simpa [Nat.add_assoc, Nat.add_comm 1] using h (i + 1) (by simp; omega)

/-- `structured::verify_quad_inner`. -/
def verifyQuad (claim : F) (msgs : List (F × F)) (vars : Nat) (ch : Nat → F) (pos : Nat) : Option (List F × F) :=
  if msgs.length ≠ vars then none
  else some ((List.range vars).map fun i => ch (pos + i), quadRounds ch pos claim msgs)

theorem verifyRounds_point {claim c : F} {msgs : List (List F)} {vars degree : Nat} {ch : Nat → F} {pos : Nat}
    (h : (verifyRounds node inv claim msgs vars degree ch pos).map (·.2) = some c) :
    verifyRounds node inv claim msgs vars degree ch pos = some ((List.range vars).map fun i => ch (pos + i), c) := by
  revert h; unfold verifyRounds; split
  · simp
  · cases rounds node inv degree ch pos claim msgs <;> simp

theorem verifyQuad_point {claim c : F} {msgs : List (F × F)} {vars : Nat} {ch : Nat → F} {pos : Nat}
    (h : (verifyQuad claim msgs vars ch pos).map (·.2) = some c) :
    verifyQuad claim msgs vars ch pos = some ((List.range vars).map fun i => ch (pos + i), c) := by
  revert h; unfold verifyQuad; split <;> simp

/-- `poly::eq_eval`: `Π (1 - x - y + 2 x y)`. -/
def eqEval : List F → List F → F
  | x :: xs, y :: ys => (1 - x - y + x * y + x * y) * eqEval xs ys
  | _, _ => 1

/-- Entry `idx` of `poly::eq_table(point)`: `Π_i (point_i if bit i of idx else 1 - point_i)`. -/
def eqAt (point : List F) (idx : Nat) : F :=
  point.zipIdx.foldl (fun acc (x, i) => acc * if idx.testBit i then x else 1 - x) 1

end Dsig.Spine.Sumcheck
