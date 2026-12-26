import Dsig.Compiler.PanCatenaWeld

/-! # `Dsig.Compiler.RegionDescriptor.WordCircuit` — word gate circuits

The target of the word-level region lowering: a list of gates in which gate `r` defines wire `r`,
a 64-bit word, from wires below `r`. `inp` wires read the public input (reduced modulo `2^64`),
`add`, `sub`, `ltu`, `mul`, `and`, `or` and `xor` are `evalBOp`, `mulh` is the high word of the
128-bit product (`mulHi`), and `mux z x y` is `x` when wire `z` is nonzero and `y`
otherwise. Every wire value is below `W64` (`evalW_lt`). -/

namespace Dsig.Compiler.RegionDescriptor

open Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

inductive WGate where
  | inp
  | const (c : Nat)
  | add (x y : Nat)
  | sub (x y : Nat)
  | ltu (x y : Nat)
  | mul (x y : Nat)
  | mulh (x y : Nat)
  | and (x y : Nat)
  | or (x y : Nat)
  | xor (x y : Nat)
  | mux (z x y : Nat)
  deriving DecidableEq, Repr

/-- The high 64 bits of the 128-bit product of two words. -/
def mulHi (a b : Nat) : Nat := a % W64 * (b % W64) / W64

theorem mulHi_lt (a b : Nat) : mulHi a b < W64 := by
  unfold mulHi
  have ha := Nat.mod_lt a (show 0 < W64 by decide)
  have hb := Nat.mod_lt b (show 0 < W64 by decide)
  have : a % W64 * (b % W64) < W64 * W64 := Nat.mul_lt_mul'' ha hb
  exact (Nat.div_lt_iff_lt_mul (by decide)).mpr this

/-- The value of a gate given the values `acc` of the wires before it. An `inp` gate at wire
`r` reads `pin r`. -/
def WGate.val (pin : Nat → Nat) (acc : List Nat) : WGate → Nat
  | .inp => pin acc.length % W64
  | .const c => c % W64
  | .add x y => evalBOp .add (acc.getD x 0) (acc.getD y 0)
  | .sub x y => evalBOp .sub (acc.getD x 0) (acc.getD y 0)
  | .ltu x y => evalBOp .ltu (acc.getD x 0) (acc.getD y 0)
  | .mul x y => evalBOp .mul (acc.getD x 0) (acc.getD y 0)
  | .mulh x y => mulHi (acc.getD x 0) (acc.getD y 0)
  | .and x y => evalBOp .and (acc.getD x 0) (acc.getD y 0)
  | .or x y => evalBOp .or (acc.getD x 0) (acc.getD y 0)
  | .xor x y => evalBOp .xor (acc.getD x 0) (acc.getD y 0)
  | .mux z x y => if acc.getD z 0 ≠ 0 then acc.getD x 0 else acc.getD y 0

/-- The values of all wires, in order. -/
def evalW (pin : Nat → Nat) (gs : List WGate) : List Nat :=
  gs.foldl (fun acc g => acc ++ [g.val pin acc]) []

/-- The operands of a gate at wire `r` are wires below `r`. -/
def WGate.WFAt (r : Nat) : WGate → Prop
  | .inp | .const _ => True
  | .add x y | .sub x y | .ltu x y | .mul x y | .mulh x y | .and x y | .or x y | .xor x y =>
    x < r ∧ y < r
  | .mux z x y => z < r ∧ x < r ∧ y < r

def WGatesWF (gs : List WGate) : Prop :=
  ∀ (r : Nat) (h : r < gs.length), (gs[r]).WFAt r

structure WCircuit where
  gates : List WGate
  nOut : Nat
  deriving Repr

def WCircuit.eval (c : WCircuit) (pin : Nat → Nat) : List Nat := evalW pin c.gates

/-- Wire `r` is public: an input, or one of the last `nOut` wires. -/
def WCircuit.isPub (c : WCircuit) (r : Nat) : Bool :=
  decide (r < c.gates.length) &&
    (c.gates[r]? == some WGate.inp || decide (c.gates.length - c.nOut ≤ r))

theorem evalW_append_singleton (pin : Nat → Nat) (gs : List WGate) (g : WGate) :
    evalW pin (gs ++ [g]) = evalW pin gs ++ [g.val pin (evalW pin gs)] := by
  simp [evalW, List.foldl_append]

theorem evalW_length (pin : Nat → Nat) (gs : List WGate) :
    (evalW pin gs).length = gs.length := by
  have h : ∀ (gs : List WGate) (acc : List Nat),
      (gs.foldl (fun acc g => acc ++ [g.val pin acc]) acc).length = acc.length + gs.length := by
    intro gs
    induction gs with
    | nil => intro acc; rfl
    | cons g gs ih => intro acc; simp [List.foldl_cons, ih]; omega
  simpa [evalW] using h gs []


/-! ## Wire values as a list -/

theorem evalW_append (pin : Nat → Nat) (a b : List WGate) :
    evalW pin (a ++ b) =
      b.foldl (fun acc g => acc ++ [g.val pin acc]) (evalW pin a) := by
  simp [evalW, List.foldl_append]

theorem foldl_wgate_prefix (pin : Nat → Nat) : ∀ (gs : List WGate) (acc : List Nat),
    ∃ ext, gs.foldl (fun acc g => acc ++ [g.val pin acc]) acc = acc ++ ext
  | [], acc => ⟨[], by simp⟩
  | g :: gs, acc => by
    obtain ⟨ext, h⟩ := foldl_wgate_prefix pin gs (acc ++ [g.val pin acc])
    exact ⟨g.val pin acc :: ext, by simp [List.foldl_cons, h]⟩

theorem evalW_take (pin : Nat → Nat) (gs : List WGate) (r : Nat) (h : r ≤ gs.length) :
    (evalW pin gs).take r = evalW pin (gs.take r) := by
  obtain ⟨ext, he⟩ := foldl_wgate_prefix pin (gs.drop r) (evalW pin (gs.take r))
  have hsplit : evalW pin gs = evalW pin (gs.take r) ++ ext := by
    rw [← he, ← evalW_append, List.take_append_drop]
  have hlen : (evalW pin (gs.take r)).length = r := by
    rw [evalW_length, List.length_take]; omega
  rw [hsplit, List.take_left' hlen]

/-- Wire `r` is the value of wgate `r` on the wires before it. -/
theorem evalW_getD (pin : Nat → Nat) (gs : List WGate) (r : Nat) (h : r < gs.length) :
    (evalW pin gs).getD r 0 = (gs[r]).val pin ((evalW pin gs).take r) := by
  have h1 := evalW_take pin gs (r + 1) (by omega)
  have h2 := evalW_take pin gs r (by omega)
  have hsucc : gs.take (r + 1) = gs.take r ++ [gs[r]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
  rw [hsucc, evalW_append_singleton, ← h2] at h1
  have hlen : ((evalW pin gs).take r).length = r := by
    rw [List.length_take, evalW_length]; omega
  have hget : ((evalW pin gs).take (r + 1))[r]? =
      some ((gs[r]).val pin ((evalW pin gs).take r)) := by
    rw [h1, List.getElem?_append_right (by omega), hlen]; simp
  rw [List.getElem?_take_of_lt (by omega)] at hget
  simp [List.getD_eq_getElem?_getD, hget]

theorem take_getD_w (vals : List Nat) {x r : Nat} (h : x < r) :
    (vals.take r).getD x 0 = vals.getD x 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]
theorem take_getD_ge (vals : List Nat) {x r : Nat} (h : r ≤ x) : (vals.take r).getD x 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, Nat.not_lt.mpr h]

/-- Every wire carries a word. -/
theorem evalW_lt (pin : Nat → Nat) (gs : List WGate) (r : Nat) : (evalW pin gs).getD r 0 < W64 := by
  induction r using Nat.strongRecOn with
  | _ r ih =>
    by_cases hr : r < gs.length
    · have hop : ∀ x, ((evalW pin gs).take r).getD x 0 < W64 := by
        intro x
        by_cases hx : x < r
        · rw [take_getD_w _ hx]; exact ih x hx
        · rw [take_getD_ge _ (Nat.le_of_not_lt hx)]; decide
      rw [evalW_getD pin gs r hr]
      cases gs[r] with
      | inp => exact Nat.mod_lt _ (by decide)
      | const c => exact Nat.mod_lt _ (by decide)
      | add x y => simp only [WGate.val]; exact evalBOp_lt _ _ _
      | sub x y => simp only [WGate.val]; exact evalBOp_lt _ _ _
      | ltu x y => simp only [WGate.val]; exact evalBOp_lt _ _ _
      | mul x y => simp only [WGate.val]; exact evalBOp_lt _ _ _
      | mulh x y => simp only [WGate.val]; exact mulHi_lt _ _
      | and x y => simp only [WGate.val]; exact evalBOp_lt _ _ _
      | or x y => simp only [WGate.val]; exact evalBOp_lt _ _ _
      | xor x y => simp only [WGate.val]; exact evalBOp_lt _ _ _
      | mux z x y => simp only [WGate.val]; split <;> exact hop _
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [evalW_length]; omega)]
      decide

/-! ## Evaluation into an array -/

/-- `WGate.val` reading the earlier wires from an array. -/
def WGate.valA (pin : Nat → Nat) (acc : Array Nat) : WGate → Nat
  | .inp => pin acc.size % W64
  | .const c => c % W64
  | .add x y => evalBOp .add (acc[x]?.getD 0) (acc[y]?.getD 0)
  | .sub x y => evalBOp .sub (acc[x]?.getD 0) (acc[y]?.getD 0)
  | .ltu x y => evalBOp .ltu (acc[x]?.getD 0) (acc[y]?.getD 0)
  | .mul x y => evalBOp .mul (acc[x]?.getD 0) (acc[y]?.getD 0)
  | .mulh x y => mulHi (acc[x]?.getD 0) (acc[y]?.getD 0)
  | .and x y => evalBOp .and (acc[x]?.getD 0) (acc[y]?.getD 0)
  | .or x y => evalBOp .or (acc[x]?.getD 0) (acc[y]?.getD 0)
  | .xor x y => evalBOp .xor (acc[x]?.getD 0) (acc[y]?.getD 0)
  | .mux z x y => if acc[z]?.getD 0 ≠ 0 then acc[x]?.getD 0 else acc[y]?.getD 0

/-- `evalW` in one pass with constant-time wire reads. -/
def evalWA (pin : Nat → Nat) (gs : List WGate) : Array Nat :=
  gs.foldl (fun acc g => acc.push (g.valA pin acc)) #[]

theorem WGate.valA_eq (pin : Nat → Nat) (acc : Array Nat) (g : WGate) :
    g.valA pin acc = g.val pin acc.toList := by
  cases g <;> simp [WGate.valA, WGate.val, List.getD_eq_getElem?_getD]

theorem evalWA_toList (pin : Nat → Nat) (gs : List WGate) :
    (evalWA pin gs).toList = evalW pin gs := by
  have h : ∀ (gs : List WGate) (acc : Array Nat),
      (gs.foldl (fun acc g => acc.push (g.valA pin acc)) acc).toList =
        gs.foldl (fun acc g => acc ++ [g.val pin acc]) acc.toList := by
    intro gs
    induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
      intro acc
      rw [List.foldl_cons, List.foldl_cons, ih, Array.toList_push, WGate.valA_eq]
  exact h gs #[]

theorem evalWA_getD (pin : Nat → Nat) (gs : List WGate) (r : Nat) :
    (evalWA pin gs)[r]?.getD 0 = (evalW pin gs).getD r 0 := by
  rw [← evalWA_toList, List.getD_eq_getElem?_getD, Array.getElem?_toList]

/-! ## Appending gates -/

abbrev Ws := List WGate

/-- The value of wire `x`. -/
def wv (pin : Nat → Nat) (gs : Ws) (x : Nat) : Nat := (evalW pin gs).getD x 0

theorem evalW_prefix (pin : Nat → Nat) (gs e : Ws) :
    ∃ t, evalW pin (gs ++ e) = evalW pin gs ++ t := by
  have h : ∀ (e : Ws) (acc : List Nat),
      ∃ t, e.foldl (fun acc g => acc ++ [g.val pin acc]) acc = acc ++ t := by
    intro e
    induction e with
    | nil => intro acc; exact ⟨[], by simp⟩
    | cons g e ih =>
      intro acc
      obtain ⟨t, ht⟩ := ih (acc ++ [g.val pin acc])
      exact ⟨g.val pin acc :: t, by simp [List.foldl_cons, ht]⟩
  simpa [evalW, List.foldl_append] using h e _

theorem wv_append (pin : Nat → Nat) (gs e : Ws) (x : Nat) (hx : x < gs.length) :
    wv pin (gs ++ e) x = wv pin gs x := by
  obtain ⟨t, ht⟩ := evalW_prefix pin gs e
  have hl : x < (evalW pin gs).length := by rw [evalW_length]; exact hx
  simp [wv, ht, List.getD_eq_getElem?_getD, List.getElem?_append_left hl]

/-- `gs'` is `gs` followed by gates that are not inputs, and is well formed if `gs` is. -/
structure WStep (gs gs' : Ws) : Prop where
  ext : ∃ e, gs' = gs ++ e ∧ ∀ g ∈ e, g ≠ WGate.inp
  wf : WGatesWF gs → WGatesWF gs'

theorem WStep.refl (gs : Ws) : WStep gs gs :=
  ⟨⟨[], by simp⟩, id⟩

theorem WStep.trans {a b c : Ws} (h1 : WStep a b) (h2 : WStep b c) : WStep a c := by
  obtain ⟨e1, rfl, n1⟩ := h1.ext
  obtain ⟨e2, rfl, n2⟩ := h2.ext
  refine ⟨⟨e1 ++ e2, by simp, ?_⟩, fun h => h2.wf (h1.wf h)⟩
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact n1 g h
  · exact n2 g h

theorem WStep.length_le {a b : Ws} (h : WStep a b) : a.length ≤ b.length := by
  obtain ⟨e, rfl, _⟩ := h.ext
  simp

/-- Wire `x` exists and has value `b`. -/
def WireR (pin : Nat → Nat) (gs : Ws) (x : Nat) (b : Nat) : Prop :=
  x < gs.length ∧ wv pin gs x = b

theorem WireR.mono {pin : Nat → Nat} {gs gs' : Ws} {x : Nat} {b : Nat} (h : WireR pin gs x b)
    (s : WStep gs gs') : WireR pin gs' x b := by
  obtain ⟨e, rfl, _⟩ := s.ext
  exact ⟨by simp; have := h.1; omega, by rw [wv_append pin gs e x h.1]; exact h.2⟩

theorem WireR.cast {pin : Nat → Nat} {gs : Ws} {x : Nat} {b b' : Nat} (h : WireR pin gs x b)
    (e : b = b') : WireR pin gs x b' := e ▸ h

/-! ## Single gates -/

def wgate (g : WGate) (gs : Ws) : Nat × Ws := (gs.length, gs ++ [g])

/-- Executable accumulator. The new wire is the old length, even at a capacity change. -/
def wgateA (g : WGate) (gs : Array WGate) : Nat × Array WGate := (gs.size, gs.push g)

theorem wgateA_spec (g : WGate) (gs : Array WGate) :
    wgate g gs.toList = ((wgateA g gs).1, (wgateA g gs).2.toList) := by
  simp [wgate, wgateA]

theorem wgate_step {g : WGate} {gs : Ws} (hg : g.WFAt gs.length) (hn : g ≠ WGate.inp) :
    WStep gs (wgate g gs).2 := by
  refine ⟨⟨[g], rfl, by simpa using hn⟩, fun hwf r hr => ?_⟩
  simp only [wgate, List.length_append, List.length_cons, List.length_nil] at hr
  by_cases h : r < gs.length
  · simp only [wgate, List.getElem_append_left h]
    exact hwf r h
  · have : r = gs.length := by omega
    subst this
    simpa [wgate] using hg

theorem wgate_wireR (pin : Nat → Nat) (g : WGate) (gs : Ws) :
    WireR pin (wgate g gs).2 (wgate g gs).1 (g.val pin (evalW pin gs)) := by
  refine ⟨by simp [wgate], ?_⟩
  have hl := evalW_length pin gs
  simp [wv, wgate, evalW_append_singleton, List.getD_eq_getElem?_getD, ← hl]

end Dsig.Compiler.RegionDescriptor
