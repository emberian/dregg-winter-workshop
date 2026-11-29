import Dsig.Tooth

/-! # `Dsig.Compiler.RegionDescriptor.Circuit` — boolean gate circuits

The target of the region lowering before the descriptor: a list of gates, where gate `r`
defines wire `r` from wires below `r`. `inp` wires are read from the public input; the last
`nOut` gates of a `Circuit` are its public outputs. -/

namespace Dsig.Compiler.RegionDescriptor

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


/-! ## Wire values as a list -/

theorem evalGates_append (pin : Nat → Bool) (a b : List Gate) :
    evalGates pin (a ++ b) =
      b.foldl (fun acc g => acc ++ [g.val pin acc]) (evalGates pin a) := by
  simp [evalGates, List.foldl_append]

theorem foldl_gate_prefix (pin : Nat → Bool) : ∀ (gs : List Gate) (acc : List Bool),
    ∃ ext, gs.foldl (fun acc g => acc ++ [g.val pin acc]) acc = acc ++ ext
  | [], acc => ⟨[], by simp⟩
  | g :: gs, acc => by
    obtain ⟨ext, h⟩ := foldl_gate_prefix pin gs (acc ++ [g.val pin acc])
    exact ⟨g.val pin acc :: ext, by simp [List.foldl_cons, h]⟩

theorem evalGates_take (pin : Nat → Bool) (gs : List Gate) (r : Nat) (h : r ≤ gs.length) :
    (evalGates pin gs).take r = evalGates pin (gs.take r) := by
  obtain ⟨ext, he⟩ := foldl_gate_prefix pin (gs.drop r) (evalGates pin (gs.take r))
  have hsplit : evalGates pin gs = evalGates pin (gs.take r) ++ ext := by
    rw [← he, ← evalGates_append, List.take_append_drop]
  have hlen : (evalGates pin (gs.take r)).length = r := by
    rw [evalGates_length, List.length_take]; omega
  rw [hsplit, List.take_left' hlen]

/-- Wire `r` is the value of gate `r` on the wires before it. -/
theorem evalGates_getD (pin : Nat → Bool) (gs : List Gate) (r : Nat) (h : r < gs.length) :
    (evalGates pin gs).getD r false = (gs[r]).val pin ((evalGates pin gs).take r) := by
  have h1 := evalGates_take pin gs (r + 1) (by omega)
  have h2 := evalGates_take pin gs r (by omega)
  have hsucc : gs.take (r + 1) = gs.take r ++ [gs[r]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
  rw [hsucc, evalGates_append_singleton, ← h2] at h1
  have hlen : ((evalGates pin gs).take r).length = r := by
    rw [List.length_take, evalGates_length]; omega
  have hget : ((evalGates pin gs).take (r + 1))[r]? =
      some ((gs[r]).val pin ((evalGates pin gs).take r)) := by
    rw [h1, List.getElem?_append_right (by omega), hlen]; simp
  rw [List.getElem?_take_of_lt (by omega)] at hget
  simp [List.getD_eq_getElem?_getD, hget]

theorem take_getD (vals : List Bool) {x r : Nat} (h : x < r) :
    (vals.take r).getD x false = vals.getD x false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

/-! ## Evaluation into an array -/

/-- `Gate.val` reading the earlier wires from an array. -/
def Gate.valA (pin : Nat → Bool) (acc : Array Bool) : Gate → Bool
  | .inp => pin acc.size
  | .const b => b
  | .and x y => acc[x]?.getD false && acc[y]?.getD false
  | .xor x y => acc[x]?.getD false ^^ acc[y]?.getD false
  | .or x y => acc[x]?.getD false || acc[y]?.getD false
  | .not x => !acc[x]?.getD false

/-- `evalGates` in one pass with constant-time wire reads. -/
def evalGatesA (pin : Nat → Bool) (gs : List Gate) : Array Bool :=
  gs.foldl (fun acc g => acc.push (g.valA pin acc)) #[]

theorem Gate.valA_eq (pin : Nat → Bool) (acc : Array Bool) (g : Gate) :
    g.valA pin acc = g.val pin acc.toList := by
  cases g <;> simp [Gate.valA, Gate.val, List.getD_eq_getElem?_getD]

theorem evalGatesA_toList (pin : Nat → Bool) (gs : List Gate) :
    (evalGatesA pin gs).toList = evalGates pin gs := by
  have h : ∀ (gs : List Gate) (acc : Array Bool),
      (gs.foldl (fun acc g => acc.push (g.valA pin acc)) acc).toList =
        gs.foldl (fun acc g => acc ++ [g.val pin acc]) acc.toList := by
    intro gs
    induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
      intro acc
      rw [List.foldl_cons, List.foldl_cons, ih, Array.toList_push, Gate.valA_eq]
  exact h gs #[]

theorem evalGatesA_getD (pin : Nat → Bool) (gs : List Gate) (r : Nat) :
    (evalGatesA pin gs)[r]?.getD false = (evalGates pin gs).getD r false := by
  rw [← evalGatesA_toList, List.getD_eq_getElem?_getD, Array.getElem?_toList]

end Dsig.Compiler.RegionDescriptor
