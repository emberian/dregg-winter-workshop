/-! # Boolean gate circuits

The compiler's target before the descriptor: a list of gates, where gate `r` defines wire `r`
from wires below `r`. `inp` wires are read from the public input; the last `nOut` gates of a
`Circuit` are its public outputs. -/

namespace PanZk.Compile

set_option autoImplicit false

inductive Gate where
  | inp
  | const (b : Bool)
  | and (x y : Nat)
  | xor (x y : Nat)
  | or (x y : Nat)
  | not (x : Nat)
  deriving DecidableEq, Repr

/-- The value of a gate given the values `acc` of the wires before it. An `inp` gate at wire
`r` reads `pin r`. -/
def Gate.val (pin : Nat → Bool) (acc : List Bool) : Gate → Bool
  | .inp => pin acc.length
  | .const b => b
  | .and x y => acc.getD x false && acc.getD y false
  | .xor x y => acc.getD x false ^^ acc.getD y false
  | .or x y => acc.getD x false || acc.getD y false
  | .not x => !acc.getD x false

/-- The values of all wires, in order. -/
def evalGates (pin : Nat → Bool) (gs : List Gate) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.val pin acc]) []

/-- The operands of a gate at wire `r` are wires below `r`. -/
def Gate.WFAt (r : Nat) : Gate → Prop
  | .inp | .const _ => True
  | .and x y | .xor x y | .or x y => x < r ∧ y < r
  | .not x => x < r

def GatesWF (gs : List Gate) : Prop :=
  ∀ (r : Nat) (h : r < gs.length), (gs[r]).WFAt r

structure Circuit where
  gates : List Gate
  nOut : Nat
  deriving Repr

def Circuit.eval (c : Circuit) (pin : Nat → Bool) : List Bool := evalGates pin c.gates

/-- Wire `r` is public: an input, or one of the last `nOut` wires. -/
def Circuit.isPub (c : Circuit) (r : Nat) : Bool :=
  decide (r < c.gates.length) &&
    (c.gates[r]? == some Gate.inp || decide (c.gates.length - c.nOut ≤ r))

theorem evalGates_append_singleton (pin : Nat → Bool) (gs : List Gate) (g : Gate) :
    evalGates pin (gs ++ [g]) = evalGates pin gs ++ [g.val pin (evalGates pin gs)] := by
  simp [evalGates, List.foldl_append]

theorem evalGates_length (pin : Nat → Bool) (gs : List Gate) :
    (evalGates pin gs).length = gs.length := by
  have h : ∀ (gs : List Gate) (acc : List Bool),
      (gs.foldl (fun acc g => acc ++ [g.val pin acc]) acc).length = acc.length + gs.length := by
    intro gs
    induction gs with
    | nil => intro acc; rfl
    | cons g gs ih => intro acc; simp [List.foldl_cons, ih]; omega
  simpa [evalGates] using h gs []

end PanZk.Compile
