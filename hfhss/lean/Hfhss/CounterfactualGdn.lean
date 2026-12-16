import Std

/-!
# Carrying a single removable Gated DeltaNet write

The earlier DarkB61 recurrence reads S k before decay. The idealized
recurrence in Hfhss.GdnChunk reads γ S k instead. Here each operation names
its convention, and the same proof works when conventions are mixed.

Removing a write means retaining its decay and setting β to zero. Store the
write as u wᵀ and update only w for each subsequent operation. This works for
overlapping keys. The cost per retained write is two vectors, one dot product
and a vector update per later step, plus subtraction at removal.

Scope: exact commutative-ring arithmetic, fixed later keys, values and gates.
The vectors are Nat-indexed, using the first n coordinates on the key axis.
The identity does not model rounding, deletion of past copies, or re-deriving
later operations from a counterfactual generated sequence. The vectors can
contain private data. Keep them under the same protection as the state.
-/

namespace Hfhss.CounterfactualGdn

open Lean.Grind

variable {R : Type} [CommRing R]
abbrev Vec (α : Type) := Nat → α
abbrev Mat (α : Type) := Nat → Vec α

structure Op (α : Type) where
  gamma : α
  beta : α
  k : Vec α
  v : Vec α
  decayFirst : Bool

def dot (a b : Vec R) : Nat → R
  | 0 => 0
  | n + 1 => dot a b n + a n * b n

def addRankOne (S : Mat R) (u w : Vec R) : Mat R :=
  fun i j => S i j + u i * w j

def readFactor (op : Op R) : R :=
  if op.decayFirst then op.gamma else 1

def write (n : Nat) (S : Mat R) (op : Op R) : Vec R := fun i =>
  op.beta * (op.v i - readFactor op * dot (S i) op.k n)

def step (n : Nat) (S : Mat R) (op : Op R) : Mat R := fun i j =>
  op.gamma * S i j + write n S op i * op.k j

def transport (n : Nat) (w : Vec R) (op : Op R) : Vec R := fun j =>
  op.gamma * w j - op.beta * readFactor op * dot w op.k n * op.k j

theorem read (S : Mat R) (u w k : Vec R) (i n : Nat) :
    dot ((addRankOne S u w) i) k n = dot (S i) k n + u i * dot w k n := by
  induction n with
  | zero => simp [dot]; grind
  | succ n ih => simp only [dot, ih]; unfold addRankOne; grind

theorem advance (S : Mat R) (u w : Vec R) (op : Op R) (n : Nat) :
    step n (addRankOne S u w) op = addRankOne (step n S op) u (transport n w op) := by
  funext i j
  unfold step write
  rw [read]
  unfold transport addRankOne
  grind

theorem suffix (n : Nat) (ops : List (Op R)) (S : Mat R) (u w : Vec R) :
    ops.foldl (step n) (addRankOne S u w) =
    addRankOne (ops.foldl (step n) S) u (ops.foldl (transport n) w) := by
  induction ops generalizing S w with
  | nil => rfl
  | cons op rest ih => simp only [List.foldl_cons, advance]; exact ih _ _

/-- Subtraction recovers the exact state with the specified write disabled.
No inverses, orthogonality or stored prefix states are needed. -/
theorem remove_write (n : Nat) (S : Mat R) (ep : Op R) (ops : List (Op R)) :
    let actual := ops.foldl (step n) (step n S ep)
    let u := write n S ep
    let w := ops.foldl (transport n) ep.k
    (fun i j => actual i j - u i * w j) =
      ops.foldl (step n) (step n S {ep with beta := 0}) := by
  have split : step n S ep =
      addRankOne (step n S {ep with beta := 0}) (write n S ep) ep.k := by
    funext i j
    simp [step, write, addRankOne] <;> grind
  dsimp only
  rw [split, suffix]
  funext i j
  unfold addRankOne
  grind

/-- A minimal overlapping-key case. Merely decaying the correction gives 2.
The correct propagated correction depends on which state the read saw. -/
example :
    let op : Op Int := ⟨2, 1, fun _ => 1, fun _ => 0, false⟩
    let w : Vec Int := fun _ => 1
    transport 1 w op 0 = 1 ∧ transport 1 w {op with decayFirst := true} 0 = 0 ∧
      op.gamma * w 0 = 2 := by decide

/-- Why the exact-arithmetic premise matters. Start with the 2×2 identity
and add the rank-one all-ones matrix. After halving and truncating entries,
the difference is the rank-two identity. -/
theorem rounding_breaks_rank_one :
    let delta := fun i j : Nat =>
      ((if i = j then 1 else 0 : Int) + 1) / 2 - (if i = j then 1 else 0 : Int) / 2
    ¬ ∃ u w : Vec Int, ∀ i j, i < 2 → j < 2 → delta i j = u i * w j := by
  dsimp only
  rintro ⟨u, w, h⟩
  have h00 : 1 = u 0 * w 0 := h 0 0 (by decide) (by decide)
  have h01 : 0 = u 0 * w 1 := h 0 1 (by decide) (by decide)
  have h10 : 0 = u 1 * w 0 := h 1 0 (by decide) (by decide)
  have h11 : 1 = u 1 * w 1 := h 1 1 (by decide) (by decide)
  have det : u 0 * w 0 * (u 1 * w 1) = u 0 * w 1 * (u 1 * w 0) := by grind
  rw [← h00, ← h11, ← h01, ← h10] at det
  contradiction

#print axioms rounding_breaks_rank_one
#print axioms suffix
#print axioms remove_write
end Hfhss.CounterfactualGdn
